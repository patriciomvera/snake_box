import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2475536 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (lf 1053937981860438178) (lf 14027448525) (lf 140203907735759)) (node (node (lf 12013756563) (lf 102264782405656) (lf 12013756563) (lf 12013756563)) (lf 12148170915) (lf 68725718605909) (lf 1153058410315186360)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 15369789603) (lf 3416479)) (node (lf 55528894341157) (lf 12685025441) (lf 1630370142566047786) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 15704563818) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 1531274456747122708) (lf 13577312605488510795824)) (node (node (lf 117110136316053) (lf 128654135607336) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163571364) (lf 14832804045) (lf 1711436586065690716)) (node (lf 14832345237) (lf 11658617006051033448476) (lf 1062977070778040516) (lf 3211535)) (node (lf 8412526040113757855876) (lf 125908377247941) (lf 68726792478821) (lf 3490139))) (node (node (node (lf 1679533) (lf 16107233392) (lf 1679533) (lf 1679533)) (lf 91277957943850287122169894) (lf 66526426865689) (lf 9445818464107210014896)) (node (node (lf 86871553228934) (lf 116560715481146) (lf 86871553228934) (lf 86871553228934)) (lf 8120639541) (lf 14967070879) (lf 1720444884831944766)) (node (lf 14966595743) (lf 139100905971885) (lf 135255903977638) (lf 3309863)) (node (lf 89464347826477860678582280) (lf 120410416455883) (lf 139104127639781) (lf 3309933))) (node (node (node (lf 1187857) (lf 14630469649) (lf 1187857) (lf 1187857)) (lf 11216124826914795126800) (lf 12765696389844770185242) (lf 2089207)) (node (node (lf 1269787) (lf 119860995244116) (lf 1269787) (lf 1269787)) (lf 16711622809) (lf 14832836817) (lf 17249067257)) (node (lf 10805813401) (lf 140200551866543) (lf 15638012073) (lf 3506485)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 9298226494919463764140) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 14027432137) (lf 16040943791)) (node (node (lf 29139004497941) (lf 125354526933016) (lf 29139004497941) (lf 29139004497941)) (lf 837768498751226002) (lf 68725718556701) (lf 8523849851)) (node (node (lf 6241394717) (lf 138554169589866) (lf 6241394717) (lf 6241394717)) (lf 855787295844221082) (lf 1876069) (lf 3547567)) (node (lf 125905424130211) (lf 17248493745) (lf 130307900334251) (lf 3375445))) (node (node (node (lf 237585) (lf 17046741118) (lf 237585) (lf 237585)) (lf 15906218149) (lf 121510330671253) (lf 141303419363565)) (node (node (lf 7822230218758660702340) (lf 139649252048936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 846777897163456660) (lf 16980353181) (lf 14020088513050138345532)) (node (lf 2214846487) (lf 12685107357) (lf 1062977070777794724) (lf 3326223)) (node (lf 96218610196643) (lf 1026937276964839556) (lf 68726792478765) (lf 3162463))) (node (node (node (lf 385055) (lf 10200743953) (lf 385055) (lf 385055)) (lf 16040468655) (lf 136903762026697) (lf 9445818463007429755056)) (node (node (lf 84628054252200188107210760) (lf 131953878499386) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339638497305) (lf 140202699612319) (lf 140203773386943)) (node (lf 12819095703) (lf 4228341807) (lf 66527500738601) (lf 3162411)) (node (lf 97318121824393) (lf 119860593524939) (lf 139104127639725) (lf 3408241))) (node (node (node (lf 663569) (lf 15704342545) (lf 663569) (lf 663569)) (lf 132503030849705) (lf 121510733439131) (lf 206716307046456)) (node (node (lf 87421711769747) (lf 136353669906516) (lf 87421711769747) (lf 87421711769747)) (lf 34638710399019) (lf 14832771233) (lf 141304224751857)) (node (lf 11476967587) (lf 12819341489) (lf 136904835899593) (lf 3424567)) (node (lf 1342130966160048171) (lf 15906611405) (lf 62129856929839) (lf 3506553)))) (node (node (node (node (lf 1351813) (lf 10201636888) (lf 1351813) (lf 1351813)) (lf 4094009381) (lf 8855378520966094717072) (lf 17114718383)) (node (node (lf 86321931657363) (lf 138548666662936) (lf 86321931657363) (lf 86321931657363)) (lf 11363464596172608782372) (lf 14832853197) (lf 8523833451)) (node (node (lf 10805813403) (lf 139654083887216) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 195720049893412) (lf 3227913)) (node (lf 99517413531813) (lf 1153025970829459632) (lf 1071986469458690250) (lf 3539285))) (node (node (node (lf 1207006484530167824) (lf 11275395112) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 3288719399) (lf 990909030104334484) (lf 132507191877809)) (node (node (lf 2080579607) (lf 119858847760436) (lf 2080579607) (lf 2080579607)) (lf 1396149973103820838) (lf 1826911) (lf 140754468831420)) (node (lf 4228112411) (lf 139100906021045) (lf 16040927399) (lf 3162395)) (node (lf 783718705347707014) (lf 128107668906181) (lf 68727060930605) (lf 3391845))) (node (node (node (lf 1695889) (lf 12080021521) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 14564270233) (lf 2023635)) (node (node (lf 88520954912905) (lf 14228717652) (lf 88520954912905) (lf 88520954912905)) (lf 12416622761) (lf 17248805085) (lf 1153061708313116862)) (node (lf 1318945) (lf 69823216705567) (lf 16712016101) (lf 3522863)) (node (lf 97318121808009) (lf 6241787981) (lf 139104396091597) (lf 3359091))) (node (node (node (lf 1712273) (lf 16643981329) (lf 1712273) (lf 1712273)) (lf 16174686381) (lf 122610245001371) (lf 141303956300009)) (node (node (lf 120407060603027) (lf 128657491050586) (lf 120407060603027) (lf 120407060603027)) (lf 94905178115550791936065562) (lf 1153043565163249872) (lf 17249050865)) (node (lf 12013854883) (lf 12819308705) (lf 132506789159081) (lf 3391803)) (node (lf 102815948431523) (lf 16040730831) (lf 1648386740300103726) (lf 3375485)))) (node (node (node (node (lf 1368199) (lf 1638533) (lf 1368199) (lf 1368199)) (lf 11879686315) (lf 1744981) (lf 62129856913457)) (node (node (lf 117108525670547) (lf 13423149096) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608667668) (lf 139103053766869) (lf 8255266875)) (node (lf 10805813397) (lf 68723570860077) (lf 130307766132933) (lf 3260685)) (node (lf 6641602578041397330052) (lf 1153024871049330848) (lf 1071985919098699946) (lf 3490135))) (node (node (node (lf 1417349) (lf 14228185172) (lf 1417349) (lf 1417349)) (lf 7449468971) (lf 1777753) (lf 132507057660081)) (node (node (lf 87421443301523) (lf 136351522422836) (lf 87421443301523) (lf 87421443301523)) (lf 1396149972701069334) (lf 8523603999) (lf 2089087)) (node (lf 6375858207) (lf 12685058205) (lf 1108016365787955366) (lf 3277089)) (node (lf 89462576903014139050622984) (lf 1044949476249731208) (lf 132507057873125) (lf 3359083))) (node (node (node (lf 1433759) (lf 1638417) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 1794139) (lf 1728691)) (node (node (lf 7969822190145161576596) (lf 16107765872) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280873) (lf 14967054497) (lf 17249067261)) (node (lf 10805829785) (lf 12819325087) (lf 16175145161) (lf 3375413)) (node (lf 6789194545579406164104) (lf 13758980293) (lf 9298240007368016167116) (lf 3506547))) (node (node (node (lf 14161191059) (lf 17046683665) (lf 14161191059) (lf 14161191059)) (lf 434227) (lf 999920078253801626) (lf 141303956185305)) (node (node (lf 120409073901723) (lf 139652607492186) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648923) (lf 1153043564894748832) (lf 2105593)) (node (lf 1351717) (lf 17248542881) (lf 61030211084331) (lf 3178813)) (node (lf 129204361715875) (lf 1071978771065200842) (lf 132507192090799) (lf 3473789))))) (node (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (lf 1053944579064430763) (lf 14027448521) (lf 140203907735727)) (node (node (lf 14161240211) (lf 13423018008) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 68725718605901) (lf 1153058410315055288)) (node (node (lf 1946378261) (lf 139653278580836) (lf 1946378261) (lf 1946378261)) (lf 102816351084699) (lf 1925347) (lf 3449251)) (node (lf 1315079681447624741) (lf 17248526513) (lf 131407546245323) (lf 3178833))) (node (node (node (lf 6198790635083801870468) (lf 16107217008) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12685025453) (lf 186922882998292) (lf 13577312605488242360368)) (node (node (lf 117110136348821) (lf 131952670539816) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163571348) (lf 16980353237) (lf 1711436586065690684)) (node (lf 14832607389) (lf 11658900734477227884572) (lf 1062977070778040484) (lf 3244303)) (node (lf 1368103) (lf 954875284611965060) (lf 59930565189709) (lf 3195229))) (node (node (node (lf 918828892453732484) (lf 16644104312) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702699) (lf 14564368585) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (lf 3825541145) (lf 17114587343) (lf 14093884496544365527102)) (node (lf 10671579287) (lf 139100905971869) (lf 1908841) (lf 3408169)) (node (lf 89464347826477860678565896) (lf 129206509478091) (lf 130307900350669) (lf 3285391))) (node (node (node (lf 139273) (lf 14630920282) (lf 139273) (lf 139273)) (lf 11216124826914660876304) (lf 1558312547454246938) (lf 2039929)) (node (node (lf 50031738740763) (lf 125358553464916) (lf 50031738740763) (lf 50031738740763)) (lf 136901614182553) (lf 17248788697) (lf 17249067249)) (node (lf 1319069) (lf 140200551866527) (lf 136905372803301) (lf 3522869)) (node (lf 8560118009301034107016) (lf 15906513101) (lf 9298240007367613317292) (lf 3424633)))) (node (node (node (node (lf 89070240841860) (lf 1106053) (lf 89070240841860) (lf 89070240841860)) (lf 4094009387) (lf 132505178579145) (lf 140203773485263)) (node (node (lf 46731190542357) (lf 128653061865496) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 12839352759550854397980) (lf 8389615723)) (node (node (lf 4093878293) (lf 139653681234026) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 195720318353509) (lf 3383707)) (node (lf 99517413499043) (lf 17248493729) (lf 130307900137643) (lf 3391829))) (node (node (node (lf 368657) (lf 1105937) (lf 368657) (lf 368657)) (lf 15906349229) (lf 990910679573217476) (lf 132507192107217)) (node (node (lf 7822230220957683957892) (lf 102266661453876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228325399) (lf 139103053717709) (lf 1711436585126035516)) (node (lf 4228128799) (lf 16980091067) (lf 16040927459) (lf 3424537)) (node (lf 11342766243) (lf 8412670172896167501956) (lf 68727060930661) (lf 3318163))) (node (node (node (lf 148437157003280) (lf 10201735192) (lf 148437157003280) (lf 148437157003280)) (lf 11745452199) (lf 119311307448473) (lf 1007667)) (node (node (lf 84628054252200188107194376) (lf 136351925076026) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279119913) (lf 1144036915530023070) (lf 1153061708850118878)) (node (lf 14966579351) (lf 4228341791) (lf 66528037642281) (lf 3195179)) (node (lf 128104984289447) (lf 128656686547147) (lf 139104396091621) (lf 3441009))) (node (node (node (lf 1187977) (lf 15704662122) (lf 1187977) (lf 1187977)) (lf 16174686383) (lf 121510733373595) (lf 206716306915384)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 33539064487979) (lf 17248755921) (lf 17249050873)) (node (lf 12013838499) (lf 12819341473) (lf 136904835899561) (lf 3506487)) (node (lf 1342130966965354539) (lf 8707854109071898132676) (lf 69826572574767) (lf 3539321)))) (node (node (node (node (lf 1613957) (lf 11275378728) (lf 1613957) (lf 1613957)) (lf 7315234853) (lf 14698586323) (lf 9372026984762365821102)) (node (node (lf 99516071190675) (lf 139648178307096) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608782356) (lf 16980353243) (lf 8523833435)) (node (node (lf 10537361557) (lf 138555109113976) (lf 10537361557) (lf 10537361557)) (lf 33539064504365) (lf 195720318328868) (lf 3178765)) (node (lf 125905692598437) (lf 1153025970829459616) (lf 1071986469458690218) (lf 3359063))) (node (node (node (lf 1286289) (lf 12080701492) (lf 1286289) (lf 1286289)) (lf 4228259887) (lf 990910679573102740) (lf 141303419347177)) (node (node (lf 2080579607) (lf 125356405981236) (lf 2080579607) (lf 2080579607)) (lf 1396149973103820822) (lf 8523604059) (lf 140754468700348)) (node (lf 6375596059) (lf 139100906021037) (lf 16577798311) (lf 3195163)) (node (lf 1384489) (lf 128106595131529) (lf 68726792429645) (lf 3424613))) (node (node (node (lf 1302663) (lf 12080783412) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 16711884953) (lf 2023603)) (node (node (lf 119309428007061) (lf 14631370842) (lf 119309428007061) (lf 119309428007061)) (lf 12416622745) (lf 14967087265) (lf 1148553160883421374)) (node (lf 1297054836638056464) (lf 8523341871) (lf 15638241481) (lf 3178801)) (node (lf 128104984289445) (lf 7315529805) (lf 139104396091565) (lf 3391859))) (node (node (node (lf 10134659219) (lf 16644186232) (lf 10134659219) (lf 10134659219)) (lf 16174686377) (lf 120410684874907) (lf 141303956299993)) (node (node (lf 120409073885339) (lf 131956025983066) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124557991190806554) (lf 999920078052524192) (lf 2105597)) (node (lf 12013887651) (lf 17248542905) (lf 136904835670185) (lf 3440955)) (node (lf 129204227498147) (lf 14966972619) (lf 16175194347) (lf 3391869)))) (node (node (node (node (lf 1122313) (lf 14228168788) (lf 1122313) (lf 1122313)) (lf 11611234469) (lf 51133264076821) (lf 13577312605488510992464)) (node (node (lf 117110136283283) (lf 116559507521576) (lf 117110136283283) (lf 117110136283283)) (lf 103915996995749) (lf 121510733455517) (lf 8255135803)) (node (lf 12684894365) (lf 68723570860061) (lf 130307766132901) (lf 3293453)) (node (lf 8412490009117514285188) (lf 117111747322053) (lf 1941613) (lf 3359067))) (node (node (node (lf 1679493) (lf 14630838362) (lf 1679493) (lf 1679493)) (lf 4228243495) (lf 8120901717) (lf 141303419314353)) (node (node (lf 711652314142883974) (lf 138550545711156) (lf 711652314142883974) (lf 711652314142883974)) (lf 1515577) (lf 1576329145188302878) (lf 69826438225983)) (node (lf 10805829787) (lf 16980091061) (lf 130857454813350) (lf 3227941)) (node (lf 89464347826477860678582308) (lf 1044953874296242312) (lf 139104396091627) (lf 3391851))) (node (node (node (lf 1695903) (lf 1638545) (lf 1695903) (lf 1695903)) (lf 62125695688745) (lf 52233044189211) (lf 135255098540210)) (node (node (lf 7969822186296669536392) (lf 16644636792) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 17248805073) (lf 17249067261)) (node (lf 10805829785) (lf 17114325179) (lf 16175145129) (lf 3391797)) (node (lf 8560118009301034123428) (lf 14832738507) (lf 9298240007368016167084) (lf 3539315))) (node (node (node (lf 10403111059) (lf 17046839422) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 990912328639266970) (lf 141303956185273)) (node (node (lf 120409073868947) (lf 128658162139236) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 1153042465383121056) (lf 2105585)) (node (lf 29140078370853) (lf 12685090993) (lf 1630370142700273771) (lf 3195197)) (node (lf 129205167055019) (lf 1712209) (lf 17114734831) (lf 3539325))))) (node (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (lf 1053944578930204834) (lf 132505178595529) (lf 17114718443)) (node (node (lf 7748434236364146507923) (lf 116558433779736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824099) (lf 68725718605853) (lf 1121531562716496056)) (node (node (lf 4093878299) (lf 131957099724906) (lf 4093878299) (lf 4093878299)) (lf 7010609527555859234970) (lf 1859747) (lf 3482023)) (node (lf 95119098552483) (lf 17248526497) (lf 131407546245291) (lf 3211601))) (node (node (node (lf 7379382255801213173892) (lf 16644087928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906250925) (lf 117112149942421) (lf 13577312604388730732592)) (node (node (lf 6641530511650192507012) (lf 136350717116456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 828761849185206420) (lf 14832803997) (lf 1711436586065559612)) (node (lf 8117414157133615939732) (lf 12685107381) (lf 1044961022799544484) (lf 3260687)) (node (lf 3154452519) (lf 1026932878649892996) (lf 59930565189677) (lf 3277149))) (node (node (node (lf 253969) (lf 16912539772) (lf 253969) (lf 253969)) (lf 11879702695) (lf 16711885013) (lf 9445818464107209818288)) (node (node (lf 84628054252200188107210772) (lf 125356808634426) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8120639529) (lf 17114587295) (lf 141304358887647)) (node (lf 12819095707) (lf 9298010295745849426076) (lf 66528037642341) (lf 3424553)) (node (lf 97318121824421) (lf 129207314784459) (lf 130307900350637) (lf 3309935))) (node (node (node (lf 270353) (lf 15301640209) (lf 270353) (lf 270353)) (lf 11879702701) (lf 1558312547588464666) (lf 66527500640313)) (node (node (lf 1270046982769180699) (lf 128657088397396) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1116994424494424216) (lf 14832836769) (lf 17249067249)) (node (lf 1319065) (lf 1144019321196232862) (lf 132506789388489) (lf 3359031)) (node (lf 1400875) (lf 14832738501) (lf 1957999) (lf 3449251)))) (node (node (node (node (lf 1122437) (lf 1089553) (lf 1122437) (lf 1122437)) (lf 7315234859) (lf 16174948557) (lf 140203773485231)) (node (node (lf 46732801155093) (lf 131951596797976) (lf 46732801155093) (lf 46732801155093)) (lf 33538661834789) (lf 12839492372788972978204) (lf 8389615707)) (node (node (lf 6241361941) (lf 136355548954736) (lf 6241361941) (lf 6241361941)) (lf 846779546229620890) (lf 1603340847951945764) (lf 3178761)) (node (lf 125905692565667) (lf 17248428193) (lf 131407411765419) (lf 3424597))) (node (node (node (lf 630801) (lf 1187975) (lf 630801) (lf 630801)) (lf 8707709976289488486564) (lf 990910679573217428) (lf 132507192107185)) (node (node (lf 7822230220957885309060) (lf 13423247412) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4228276247) (lf 139103053717661) (lf 139104127525053)) (node (lf 6375612447) (lf 103916399665325) (lf 15638225063) (lf 3490073)) (node (lf 11745435815) (lf 119311039013061) (lf 62129722662989) (lf 3514795))) (node (node (node (lf 1302673) (lf 11274616849) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 136903762026649) (lf 24831279154)) (node (node (lf 84122774184073) (lf 138550948364346) (lf 84122774184073) (lf 84122774184073)) (lf 66524279119897) (lf 14967087321) (lf 1153061708850118846)) (node (lf 14966841503) (lf 8523341883) (lf 1621361843598295080) (lf 3309867)) (node (lf 128105521160359) (lf 128657491869899) (lf 132507057823949) (lf 3457393))) (node (node (node (lf 1319057) (lf 16107044881) (lf 1319057) (lf 1319057)) (lf 11879686313) (lf 122610245066955) (lf 1693419987324829752)) (node (node (lf 120407194837147) (lf 139652204838996) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124558541550665770) (lf 17248755873) (lf 17249050873)) (node (lf 15235063971) (lf 17248542909) (lf 128108474212521) (lf 3522871)) (node (lf 102816082665643) (lf 14027448523) (lf 69826438324271) (lf 3187075)))) (node (node (node (node (lf 1122439) (lf 12080685108) (lf 1122439) (lf 1122439)) (lf 7315365933) (lf 14295916691) (lf 1974385)) (node (node (lf 117108257235091) (lf 98967321215016) (lf 117108257235091) (lf 117108257235091)) (lf 11363446580124630417428) (lf 14832853149) (lf 8523833403)) (node (node (lf 12684861595) (lf 139654620758136) (lf 12684861595) (lf 12684861595)) (lf 33539064504349) (lf 128108474425541) (lf 3195149)) (node (lf 125906229469349) (lf 1153025970829394080) (lf 1071986469458493610) (lf 3408215))) (node (node (node (lf 1679505) (lf 12483354682) (lf 1679505) (lf 1679505)) (lf 7449485359) (lf 6376071191) (lf 132507057856689)) (node (node (lf 204823) (lf 128654940913716) (lf 204823) (lf 204823)) (lf 1396146674166186006) (lf 6376087583) (lf 1153060608667254972)) (node (lf 4228112407) (lf 139100906021021) (lf 16577847463) (lf 3277083)) (node (lf 26940786663433) (lf 1044953874766045380) (lf 68726792429613) (lf 3457381))) (node (node (node (lf 1433735) (lf 12482723857) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 136903761928345) (lf 1859795)) (node (node (lf 6789122479188201341064) (lf 15302459492) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622837) (lf 14967054545) (lf 141304359002361)) (node (lf 10805829789) (lf 8523341855) (lf 15638241449) (lf 3211569)) (node (lf 101716168319113) (lf 7315628109) (lf 139104127590605) (lf 3424627))) (node (node (node (lf 10403094675) (lf 16912449553) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 999920078253867210) (lf 136905775456473)) (node (node (lf 102815008776339) (lf 136354072559706) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559979) (lf 1153043565163249824) (lf 17249018097)) (node (lf 15235113123) (lf 12819243169) (lf 9150666052578913616040) (lf 3506491)) (node (lf 129205167038635) (lf 16040714443) (lf 140203907735787) (lf 3416479)))) (node (node (node (node (lf 145137145610249) (lf 14630821978) (lf 145137145610249) (lf 145137145610249)) (lf 12684992683) (lf 186923151458389) (lf 13577312605488510992432)) (node (node (lf 99516339658901) (lf 119858042454056) (lf 99516339658901) (lf 99516339658901)) (lf 103915996995733) (lf 139103053766861) (lf 2072701)) (node (lf 14832378013) (lf 68723570810925) (lf 128108474179749) (lf 3326221)) (node (lf 8412526037914533249156) (lf 125907840344261) (lf 62129722712165) (lf 3391835))) (node (node (node (lf 1417373) (lf 15301927012) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 5973385241) (lf 132506789224625)) (node (node (lf 83573018345606) (lf 139650057355316) (lf 83573018345606) (lf 83573018345606)) (lf 3825639465) (lf 14967070927) (lf 1720444884832075870)) (node (lf 10805829783) (lf 16980091053) (lf 135255501324454) (lf 3211559)) (node (lf 89464347790445215167578120) (lf 1044953874766045320) (lf 132507057873101) (lf 3441003))) (node (node (node (lf 1695919) (lf 14227767313) (lf 1695919) (lf 1695919)) (lf 62125695672361) (lf 1558312547588472923) (lf 17114800375)) (node (node (lf 7969822190145161576584) (lf 16913072252) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416524441) (lf 14966988961) (lf 141304358969585)) (node (lf 1319071) (lf 17114325167) (lf 16712016073) (lf 3424565)) (node (lf 8560081976655523119240) (lf 15906480331) (lf 8855504637150434525356) (lf 3252619))) (node (node (node (lf 12013723795) (lf 92369177608216) (lf 12013723795) (lf 12013723795)) (lf 483379) (lf 999919527894007962) (lf 136904835801273)) (node (node (lf 837756402579759250) (lf 131956697071716) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276715) (lf 1876195) (lf 3219847)) (node (lf 55528357437477) (lf 12685090977) (lf 13355992209000642732074) (lf 3277117)) (node (lf 129205167022243) (lf 184723389906960) (lf 16175194319) (lf 3359103))))) (node (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 16174948559) (lf 16040943823)) (node (node (lf 1220629) (lf 119856968712216) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 68725718556749) (lf 1153058409375531192)) (node (node (lf 6241361947) (lf 136355146301546) (lf 6241361947) (lf 6241361947)) (lf 855787295844221098) (lf 15772442787) (lf 3514795)) (node (lf 99517145063587) (lf 12416589985) (lf 130307900334283) (lf 3342673))) (node (node (node (lf 7379454313395251101828) (lf 16912523388) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992677) (lf 119311307415701) (lf 132507192107241)) (node (node (lf 7822122132367603810436) (lf 138549740404776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846776247694688404) (lf 16980353229) (lf 14020088513050138345532)) (node (lf 1302559) (lf 12685107373) (lf 1062975421309026468) (lf 3293455)) (node (lf 161631296618535) (lf 1026937276696404100) (lf 68726792478797) (lf 3342685))) (node (node (node (lf 385041) (lf 17046757502) (lf 385041) (lf 385041)) (lf 12819243183) (lf 14564368537) (lf 9445818464106941382832)) (node (node (lf 84628054252196339615170568) (lf 128655343566906) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8120639513) (lf 140202699612367) (lf 141304358756543)) (node (lf 14966579355) (lf 1564735) (lf 62129454227497) (lf 3457321)) (node (lf 101716705222823) (lf 129207314800843) (lf 139104127639757) (lf 3342703))) (node (node (node (lf 401425) (lf 15302008932) (lf 401425) (lf 401425)) (lf 11879702697) (lf 121510733439179) (lf 206716307046488)) (node (node (lf 1270064574955225115) (lf 131955623329876) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 1531963) (lf 17248788689) (lf 2105599)) (node (lf 11208532131) (lf 12819341497) (lf 132506789388457) (lf 3408183)) (node (lf 1342104577880981547) (lf 15906480325) (lf 69826572574827) (lf 3473785)))) (node (node (node (node (lf 1220741) (lf 1187973) (lf 1220741) (lf 1220741)) (lf 4094042157) (lf 16174948553) (lf 17114718415)) (node (node (lf 46732801187861) (lf 136349643374616) (lf 46732801187861) (lf 46732801187861)) (lf 33538930286629) (lf 14832853205) (lf 8389615675)) (node (node (lf 6241624093) (lf 138554572243056) (lf 6241624093) (lf 6241624093)) (lf 855786745484361882) (lf 1603340847951945764) (lf 3211529)) (node (lf 125906229436579) (lf 855787295642878112) (lf 129207851638955) (lf 3490133))) (node (node (node (lf 630829) (lf 10201653272) (lf 630829) (lf 630829)) (lf 1433647) (lf 972894631594852500) (lf 141303419363537)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (lf 4228177943) (lf 9298154428528259072156) (lf 140754468831452)) (node (lf 2080595991) (lf 103916399665309) (lf 16577847529) (lf 3522841)) (node (lf 11745419427) (lf 128107132035269) (lf 68727060930637) (lf 3375461))) (node (node (node (lf 1433745) (lf 11275477032) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 16711885001) (lf 2023651)) (node (node (lf 101715094462613) (lf 139650460008506) (lf 101715094462613) (lf 101715094462613)) (lf 66524279021593) (lf 14967087313) (lf 1153061708849987774)) (node (lf 8191210140627843104918) (lf 69823216705583) (lf 16175145189) (lf 3522861)) (node (lf 101716705222821) (lf 1679437) (lf 132507057823917) (lf 3482023))) (node (node (node (lf 1450129) (lf 16107315312) (lf 1450129) (lf 1450129)) (lf 132503030833321) (lf 122610245066907) (lf 1693419987324829752)) (node (node (lf 102814874558611) (lf 125358956118106) (lf 102814874558611) (lf 102814874558611)) (lf 94905178124558541550665754) (lf 17248690337) (lf 17249050865)) (node (lf 11476983971) (lf 12819308721) (lf 136905372803273) (lf 3359035)) (node (lf 129204361732267) (lf 14966989007) (lf 1648379043718709294) (lf 3219847)))) (node (node (node (node (lf 1237127) (lf 12483338298) (lf 1237127) (lf 1237127)) (lf 90673421238059478307651620) (lf 14698569875) (lf 62129856946281)) (node (node (lf 99516339626131) (lf 102265856147496) (lf 99516339626131) (lf 99516339626131)) (lf 11363464594523139899412) (lf 121510733455565) (lf 8255266907)) (node (node (lf 14832345243) (lf 139654889193596) (lf 14832345243) (lf 14832345243)) (lf 68723570860085) (lf 125909316706469) (lf 3244301)) (node (lf 125906229502117) (lf 1153025970560958624) (lf 1062978719843958954) (lf 3424599))) (node (node (node (lf 1286277) (lf 1638535) (lf 1286277) (lf 1286277)) (lf 4228243499) (lf 188022797303830) (lf 141303419347153)) (node (node (lf 253975) (lf 131953475846196) (lf 253975) (lf 253975)) (lf 1396149973103722518) (lf 69825364451359) (lf 139104060407996)) (node (lf 6375596055) (lf 12685058221) (lf 135255904026850) (lf 3178785)) (node (lf 57727112241161) (lf 972891882211803272) (lf 110016382146554406048989228) (lf 3178857))) (node (node (node (lf 1695879) (lf 12483436602) (lf 1695879) (lf 1695879)) (lf 8781505959783715651750) (lf 1117012018828214424) (lf 1859763)) (node (node (lf 7969714099905612644488) (lf 15705112682) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 17248805081) (lf 141304359002353)) (node (lf 10805829789) (lf 12819325103) (lf 16712081641) (lf 3309873)) (node (lf 128105521160357) (lf 14027432139) (lf 139104127590573) (lf 3473779))) (node (node (node (lf 12013707411) (lf 16912621692) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 999920078253867162) (lf 136905775456441)) (node (node (lf 120407194820755) (lf 138553095848026) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559963) (lf 1153043565163184288) (lf 17249018097)) (node (lf 8338730055520019054755) (lf 17248542897) (lf 1925227) (lf 3522875)) (node (lf 102816082649251) (lf 16040845519) (lf 132507192090831) (lf 3441021)))) (node (node (node (node (lf 145138219352073) (lf 15301910628) (lf 145138219352073) (lf 145138219352073)) (lf 15906218155) (lf 1531274456747122708) (lf 111225344864161882050265136)) (node (node (lf 117108525703317) (lf 125355600674856) (lf 117108525703317) (lf 117108525703317)) (lf 101716973625493) (lf 139103053766813) (lf 68726792364093)) (node (lf 12684861589) (lf 68723570810909) (lf 130307497435301) (lf 3162383)) (node (lf 8412526040113556504708) (lf 125908377215173) (lf 68727060930667) (lf 3440987))) (node (node (node (lf 1679517) (lf 15704580202) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 8120901657) (lf 9445818464107210014928)) (node (node (lf 86871620378758) (lf 13423296570) (lf 86871620378758) (lf 86871620378758)) (lf 3825639449) (lf 17114587355) (lf 1720444884832075838)) (node (lf 12819112095) (lf 16980091037) (lf 135255904026790) (lf 3227943)) (node (lf 89464347826474012186542088) (lf 8560262142083443753096) (lf 132507057873069) (lf 3457387))) (node (node (node (lf 927837191354318982) (lf 14228267092) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215841098488869093392) (lf 12765696389844770185242) (lf 2040055)) (node (node (lf 7969822190145161560200) (lf 17047289982) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622825) (lf 17248805025) (lf 17249067257)) (node (lf 10805813401) (lf 17114325151) (lf 16712016041) (lf 3473717)) (node (lf 8560118005452542083208) (lf 14027432133) (lf 9298240007368015970476) (lf 3375481))) (node (node (node (lf 14161207443) (lf 98966247473176) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 1810525) (lf 1153058410315186392)) (node (node (lf 981871590655615122) (lf 136354743648356) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276699) (lf 15772459235) (lf 3350935)) (node (lf 55528894308389) (lf 17248526521) (lf 1630363545496281130) (lf 3350935)) (node (lf 837765199746654370) (lf 114912858317001) (lf 16175194287) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2475536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc2584c4a309992c1e2668051009a123c2654b058bca166c3224b03923216ac48f4b01932a216a57fc7fb135e0a4257ec27f06112bee50986a495f310a41db4af78c3a17943664af581360a9a579c17f0a211ed634887b495e3166c2854aef811a0a52576c2b115d7200c574c7e50ed1201e4038ae38e0e1072535c441011a29ac3364ab78d262ada3c5c7990f5a1daa266c4cd0f152b7e4a4866a8f17217c571887308762b7c258847f0f162b9e42582c70cd62b3e56787de8f1710ec038806d00d6037406b82bb010e10843c587010fc219b42a18ad295cb0c443524ae389a22b84038806b006a203c57183a9076e216a571c56910b52b8632f867e95bf02bc42f84b108fe2b8456f887295c301c40358035101e216c1de856907520eda56fc43b0f1210da56ec43715b728443ef4ad98e161e4c56bc4b115892abe2108aaf0f151e263c9870b0f12107256ac43d15892b4e1de885a95a31e24567c0b50e161e4c21b4acd88fe13da565c56f10b51ed62f386bc8e0b1c143da85129593105c07e4ac78f12108a562c0b5086d29e653c8666958728942864ac192ba143255fc6610cb52af626686ca9577124c3594ab98e162ade3cd845c956b0b1c3354ab3879611f236bc6d70d612ac63ad8aaf8e022a22556c7af0a252aae13e82b2923b24743d94aa98aba216a553c5490ccd2a96225885a95471bbc3574aa192620aca54fc5a30a152a7634585a10d452a6e2ce85450a1524d649a804a953302d415a4a9784f20aca54ac59d0a152a4e3368a918fbe2a3e38587d10c991c4e3898030951b12c427b47b98f721f7a545c3cb08e92a263f0866a950f2704335491f923e1f8a542c08d08412a0e166866a950316842854a7f811a108a53ec347060d29ee532887294f31f84380878b084529de221885a94eb0d1c188839494e7212c538c45110b529be2d086a094db10743c587010fc2199a535c7e90e0e1082534c08d0525299e35087038fee1c0c3c6841c94cb113c42d4a63809617bc39387ab0f892986046817f05920a5252fc3d9075129762098476938b1bc452e89ad0ba2271252ec6b30d6212b44f449fb881a27ea52dc07d017526b619f89ac94b30f8c1ef852094af17fc0d7853894a7294c52ac4a70baa1aba529c9cd149d29460b184a909e9293e35786b1095226b2526c3e9008612a42f04a4b87ca0e8a524c3e50751291e46c88990a8e2352522c5ff0c8d28ee51b85d50bae28ea521c81910b628f2520c81f147f13f42924a3d946e174c2e88a3b927e010c51cc33f0d6528de35786b1067a24fa51ac13d02920e5249fc49f127d1ee638587b90af528ce16e8a3182ca0372517c45109f128b619d82a2945709ac1b249758bfe25d2514c5590a71289e050844701b11c263b187090cd128964ae8666944713a42194a2193ba199a50fc1a30a8128764d287e09437089c0214a198d661ac415181211251285e2818536942b1a84509c99f0fe11e5e3f2879694231ffc3c94a0f88020faa3bdc7ef0ef5283627f865a93670b444d947098e121faa3d4c7ed0f511ca613f832505411bfe02586ff0e51282e07d847c941303ec1874a078b9a010a502c33b0d651d163f287449407267c3d74a0193f21a924ffc7af0a2127f61cf852093f7173432449e98ba227a24fcc91d0eb927de4f5874293eb183c36549f384a2017a4f8c5570cfd27be16a868293db1fd43ad49eb8fea1ec24f4c5d30085279e06589e58fd2278e3d6872c93c312844efc39b0855277638187e28e631fb439849d5896227524edc04b01ce1c84399c7ef0e65276633589d793421b024eac70b0ffa1b024e9c273072d27461d080428e8f1c143a349cf8c9a1d643ff87d0939b175c02149cb8abe272616f8680938f17ec36649c589561aba4e1c6a513831f844dfc7f50fe526f637c867e93770b5434049b9925e1d624dbc35b124926d620784f89337266c3a349b384e60e624d8c413091e11da4d7c7090ec526b619e80429357268433549a98fc21fd43ad82948e0f1c1c3c749a78f1e1d863d68760934b1fd43c549a3929a1d7a4d0c7df133f1ffc3fe499d8fc61f943e5499b8f9e1f9a4ccc7dd0e7d265e176876f8e161dba4cac39f077d264e3f3866c93231704358498f8f2e1f94401498d85aa1bdc340498b89fa26262a9853c92b7256c3ad498786761ac24c2c27b062e0a424c1c5af0b6200c24c0c09b085925fe1d08427054e0ce419b804292c30f6c4b0497d8a4a148c1f385cf008525ee292852307ce0e8a4bcc1fd0b3125de2ce857c92eb17f402f49738be616624b8c65f0cb525be2d0857a92db1ffc3dc496b83fa002a4b4c3dd043e010a4b3c16f0a81259633086cc92c70f7423d496187ba1aba4afc65905f211da4aec7b112b71fd43f0495981d60c224abc08705292556184814d08ed254e07d847692a30d64184494f925a19b24a6c7050f69252e05a82b292931f844a3c7010f1610724a2c5030b21250e33085030cb5250620b800a927f1274021493d866a24a249dc285050e002a49cc5930b3208ac1ee8042926f140c2c949358e4224ce01886fd8dfa1c52498c7df125f1ffc3b2492d8fc21c043d8850a92571c7c3f68782925317242e38042924f0f1c2638474924b09fc192830892470d3435f49218e42012a48fc6a1123b1c0c3fb491b835614f248cc5450cd1) (ReplayFast.packedGroup 6 0xa4415a81790346076a5c3c8e30ac204f41c781510df223a45b086670fd21eb4396867303c605e45c1c6670f631f84288c7f50f6214425bec6070a6d255e4c78ac48ce7006c0108885016a0b1c064413d9072255c09e86530ce60e0c01a8b7c8ce7193c5b588af04f215b441c885f10362e1c4758b8506220ca41938043073a296429085250b36170c0bc88e50d161a8c3fb87e50eba0a4416082bf11d222143398021077d04f64ab8b6b115e09e42b680af1072206c09e8383006a02f40108b8111d20b0433487df0ffe1d9415a81a316be077a09ec95716d622bc13c856d015e20e437c88e9058219a43f087df0fea1ffc3ad8765056a068c0f08b6700420e3c09e80be92af20e45c18383006a03040a189570ca60c224abcb83070620e401a80c10286249445780bd004215840578b8111d211444ab4b8391c6158437388ed1712197c5c14b8997122e3637d88e6971323a44768839170e23ac344881b0b562e2444280bf087e04f4333838f0fc20c445c5c7f50fe61a8a5c4c02108a2059406f838f16b701cc5ad4b8786562e161c78035027a03025c1c8e3015e20e440d86f70dda239c47586890b562e0444280bd017e002403d813d124a0e3c4578311064e09e415f86a3033e1fdc0ed87e503461da415a4b8188aa1a125bfc21b060d2df6060814306112dee2f285e7142e23925bcc85f10360c441958329064e0a44475804302f21a241ce86a30b3614a25bbc8ed10ba23ac34486bd0d7e0ff409c835312552dd620484f296e70c441958329064e23ac021868908161a8c2cd8648925724ac0254b7183fa0c1a5b7c07506112db60bc829092af0b0433482790fc21f7c3fa87ff0eb61d9415a81a303c2077c1c6817912ae037a5b3c31107062d9a5b5c1950e512da634485ab0c3a1a8c12c831107212d9e148817903b502ee09e8385017500d6143803496cb068c0ec4b638042059422880dc96c323a421c843f110a00845194b5f8312002a5aec56b0d012d6e192832901552d6636686cf07ee052c02f4b578df6103c3234b558786010c005832916a703bc1844b51873a14825a7c30f060e045449c4b4d85760b044578325071d2d2e2cd8624940f166c2c945db8b9e281a2ecc5d90082176a5a4c27d069a0bba5a3c03f007a17725a2c41309321acc52e8b4388ea08ac08a896100852d0627e853c967f0d5425c86c0967b256c1484b3b895a12ac0214b39894e12a402141d783ae07541df4b378cba1b7433f4b35854a0a8408f80a692f725ec599c0130a491f4e3e9864c93e700644f94b318c060d84366426984d2180c3234b2f801e004c2174b2d879611e2595c00f023e27a2435c00f002610c2019c86b00662aa4439847f091e217c594c43b14d92c9e2fd8a678dc61b2a435c86b10f6219c554887300e201bc2a1854510de17ec372864690d72c9443b8aa910e6219c019847f0d12123c42f843b14da150c2a2886f10d6299a592c49300652c8e13d82909643037406f807301812c7e13c894a94df1a2c5374b1d8d121a8258dc44f07791e363f2878c95a718143654aa9955229945694b198fca1eca395c7e50e552c5e37086828edb1e043b64b15868e0e5253dc6910d7d29ce04080fc94b717942c940bb8176296c01ac07b061100ce266807100da00cc01a8a7314f612bc37984f894f7128c53d4ad380e22b4a57cc07100d60ef255bc9a10d7927c632f89f094f729ec5398863099a01c4036847f09f22adc58a8872956f29ec4338a73099a01c403684f9156e1bec437854510ee11fc431868d0b561a843fb87e50fc60aec0358667087e216c4258af901bd2ade55b854300e229cc569c06b15a521ae038806f0b36168432185f310d52ade266807114e601b427c886310ee1a3453d886708fe2c544398669160621bc3718ab710f52c5643b868d10ce1bd436f886f10f616ac2598b1395721a82588c1ab0a712c3e2f286be961b26843344ab789661f7c3ff8ab6932b01c40358994961720143118b098f9e1f3253dca7300e201ac569855310b51e3e27e81950aaa14923b0c78f0ec20a4a539ca7b08fe29dc42f8a7308722b7a583c5650c912c06391804a95cb247c3334ad98a9e1482539c2c714e52b2e3fa879d08b92ace1a3838e95571a2c2cf86a0954b03ec55947018b3a1432355c5ab0a151a9e05a80c4899b1334353887300e201ac554885b08920ef2353c4cd0d4e21bc380870b154a212c3558ad90fbd1aae16386aa954b1c04266806d00d602841698aa501bd1c2e036806b087210fc42580a105a6037a380c853160e11fc58488770e161f8438087f30fa2215c1ad84cd00de01b424784d110c60e543468ae48fa31a3c18b86a48e171a9c43784cd05821aae038806b0cd62464334843910ce150c58046a789a211fc5838b0910ee01c4037806d16161aac1cb83990d920d6c18886470c8a215c2cd868f0d4e1fcc38087e10e162b2c439470b8a8619a4162885b0ae2213a355c06f00da0aec16a82d310e6212c3e8843f016a1aac33583110fbe0e54385834706b61d945558856961721dc038806f10a62c2c364835b0c8a215c2cd868f062e1f443544b0b90ee01bc036839506221f44355c07100de1a94355868b0b3621ac2fa86448fa312c43f8870b0fa212fc43147d18d1a1e6c3e8845f0c9a038413c827d10a626dc42b4ab99572)) (q (ReplayFast.packedGroup 6 0x1874107825e973704842794b938d162e1e2cf86a296ef19041f1864696e72dac45749e582820e5a3c9c7b514262aaa09ec1b310ba04f415d82df05ba0b444748885115e09e44f2879311da10fc05a866d0fbe1fa43ff87ad0eca1cb4159835306aa1c7e02587250e3e1f0c3f687390e1a007c06380c90112054a5b7c5030a0a2e525b4c85f10362dca5aec16307292bde34486a28f2710fc33687df0ffe1e4c3308ad70d9d279609e82d1115e09e416f88e905ba221415d81b310ba19a43f087e70fc61f7c3fa87cf0fca1ffc3f987cd10061d9457b88e30ada02d415a82b304761b9c476835516ba1bec379804b11ce23ac38f89e50fda16c42d7875316ee097c3114b5d834617945b3853e93cb23b447586890c3627943504af7827a0aec16f88e905a222bc33487df0ffe1d943f187e510061f9c3e787cd04f20b744428b5d016a0ad45b3866115ed2d9e0d1864f0ac22e925aec13d05760b7c47482d1115e19a43ef87ff0eca1f8c3f288030fce1f3c3e6827905ba22142b080b5056a2d743738af78df61bcc57b88e68dfb097c01886fd0ea92d760d18b8695ef23b447488eb0b561a2430d8b0313cb0f445bb4673846608c4158457383f60c1a09ec85f103615cc2b68b6b115e09e45b38885057e27941368af70c9e197c474843f0cda1f843fa875b027a0c441948291008605e41ce8524827b2d9c44280b50ae62dac45782bf04f204f42b689e504da2bdc32f88e9087e19b43ef87ff0eca0ad40d186530c9e099c42f881b07260c241838151022219cc02181df073a062429085c304012bde4f2827311ce09b412c857316d622bc5b38885057e09e42b6813d10be206c5ae88e9087e19b43f087e70fea1f3c3f9875b0f9a2da40e8867302a20e4c1948043073a2de429488ed0b362bda5b4cb67110a15cc09e8b5d11d210fc5b588af057e19b405a82790fc21fd43ad856d0fbe1ffc3b282b50346077c0bc8291062227941368267173927962b98b6b115e2d9c44282bf016a15b409e8391072e0c440a88b930ce623a422786868ce710fc33689e50ce52d961ff83b88e472ce43594573827a238c5b48573110a02d45b788e9087e0b1c33687e10fea1d6c3ef87ff0eca1fa43d6872d16ca09cc4738b9b04b21e4c3f387cf0f9a06cc42e861d0cc223b42f5843709721aec02582b70e461cfe3ee873f034d2d961c8839706220c940a888af0ce609e41488b6505692dbe32f8b688ae7238c09e857311d22dbc13988e717362eac5b1c92d0ccd2d6e0108b5b16c52eae010881b16b62d825cdc59b0b5623ac5c8c32b0d612dbe09e8165072d15ce2b984550d0d2da6471813d10be206c5b3888517220964139826d11ce2e6c474843f058e19b43f087e70fea1f3c3f987cd0ac22dbc4768b7b16d21874475859b06562ce435a4b9b827a2e025c8cb67110a02d409e8391072e0c441928151115e09e415f8b8111d210fc33687e10fbe1fa43fa87ff0f5a1d6c3b2872d05220ad43398b6582f22d925c0c5730d012d9e5b38b6296df1b342f286050c3a16744724b67827a008440d8b5b88a2059406f8b5b072504f640d813d1702193c3298b9b11d22d8433387e70fc61f7c3e787e50ffe1f34401876516ce0964139838d0706239c1848b6f0ada2dac457827905822ea45cf8885016a0ad40d186610de623ac5d28b90975301d408980aa96df2e043298b6707060c1c1c6826d173623a409e8b610cce1fa43d6872d0fbe1ffc3b2885d10362dbc15188af04f20b045cf8885016a0acc15a823b0346198447683550ac22e8c0ef801b0ce6031c04481530e6e2e9e3f6871f00952e962f2853a974705a40cf4b9f804203525b7cb810ca62d9c1c183091072206c03a811301561ca40c38b6e96cf2e6c474813d16c2199c3f487ad0e5a1f7c3ff87650fc21fd43ad8b810ca6193c42f881b173e238c2b68b6b115e09e41608ba3110a02d415a81a303c22d9c3398151071d2e8e2b6802103c607840bc818903260a54148808706220354183815f049608045d0c0430b862d425cfcb9b11d204f45b086670fd21eb439687e10fea1fcc5cf8b8d0ac223b447486f311d61a242d586a306220e3c0a884ed09de19cc1de4b9f8cc22e025cdc65f17012e4630e86230b5e2dda5c0c13d17022e44471826704da0e0c37c88e916c2199c3ef87ff0eca1f843fa875b16d622bc1608279071a2e6c44280b5173a0ad2393c7ab0e4e012a5cec1a3172e15b429e4b9b915e09e42b688391036008406a8087052a05e40ef8b6f173305c40b78306972f195c27f8501172b08041834b91970209cc4738259027a217437c88e916c2199c3f387e30f9e1f943e688031722221416386e711da1bcc47585ab0d122c0c312861d167e0f441fe85eb12552e4609e8b6296df24ec5b7800a971f140c29e4b81827a2e042b68b6b115e09e45c88311070a1be45c74b9384f2078c0f0817903460a444dc82b497232e045b588af04f215b409e838f02a21be44748b610582199c3ef87e90ffe1eb43b2872d0ce607840d182b5016a2d8c4424b878bca14fa5c0c13d0ac22e1c188832506560e1445788eb04f22e045c7c8e916c22d3433387e10fbe1fd43ff875b0eca0a445b381790346078c15a8021171302d44424b8184f2238c37086f7170223b447388850d1216ac05a82bf0d461fdc3f2875d0ed2) (q (ReplayFast.packedGroup 6 0x18443308b5911ce23945b0868b0b3e073e5c2866a806b02ec0e3813d0a8620e442f881b16be23a4396803504e6099c13681cf11ce1514471872312d500d642f813d01762d7c474872d05a222bc16e88850576071c3b2883910360e5438f88e70a8a238c0b1838511da294c01a87638d1223aa1c2c61107091c7e41c885f0bf617cc4ba88ed11ca28d4348871e8e5b217c09e80bb16be23a40e387651072206c1c8839304e6099c473854511c625a45b588af070a23b45ad815d00be181c47286910e410e16307866100be050436740bb81760ca442f881b064e010c09e876506220e0c19588eb0df223a41c28b4d1276238c1ce8325115e09e42a186e7081223b457f87810ec62de43fb83b50fca10e43964aff8d121fec3f588090d4a19ac35e847f08722b7625884f2927723a42a28b8c8e5b1f8c33540bb8df602ea390c88510722b7205dc6f911d204f4473854511c613f40e385431072217c40d86e70de623b44758689006a02ec133826d1276194c390896b060e1cb40c48bb4927724ec4b5c4fd0e421cb44b5403591da23a409e88e70a8a238c4b4876510720b741688885115e1c7c01a80bc95bb02fc38f472d8b8a16142e1860716ce0c2a05dc6e711da1bcc47586890df223a44b4876510722dac1c788af02ca221405d871f91d206cc42e8b61016a19ac3f187e915ba1f943d684b910061cb438f83530d7d25ae27e872112d628fa49dc4fd038a14f23fec02101bd1d6e0d1853c8e4314842918b53073a064c02141d78b0a148a0e3c8d10ffa1d9442e881b038e0c44192832b115e23ac0eb827306f6239c4b288ed0d122d7c47482c116b6221421f866b0fc21f8c3fa87e50fe61d6c40187210d45075e0e3832b11d60c944578279064e217c40d832900860c443fe813d0a862ddc473896511da1a245c088e90a8a0b0447184fd073a148451f859b15fd071e3fe813d0a8620e442f881b03ae09cc133826d11ce24ec1838b5f11d2151447184fd038e08040d5853a96cf017c075804296bf197c4e541d78ffa04f42a1883910be206c1c8839505760b7c16e88e9110a25944768b5702c6239c2a288e309fa2e8429b80430ca20e7452c8521147e02d421f83dd07d2075c33584d915ba11d45e347fd8ffa23424b5c39d0bbd1ff65b388e90ffa09cc473813d0a8a238c27e881b1072150c49d838304da099c42f8309060e1bcc4b5820116be06241ce8a3e92d713f44b54b67903620e409e854312761ff41c1826d04ce197c5b7853696a7148c0c4893b16a6002a3fec7fd11a125a615d82c116e51ff637c88e90eca04f442f881b16ce25a4192832b06520e1419388af169a010c37d87fc95ff1a8c0bc8afe8ebb1f943ae47fd91d223b4475868904f20c442a188e70a8a1024471839d16aa23942cf86a30fee1fc43f287ff0eba1f8c3fe82910cd61af40bc8439096214a41f484f296ab13f45c549698df61be44748b5505ba221415d813d11ce151447184fd103620e42a1893b16ce23b442f8309060e1bcc5df8ba10a6e194405a8b5f087e19ac56e803f073a12c4259852111c20fa44b4847496bf010c2ef80ef16be148a5d0c93b060e087c5d04bbf92760c1c18484fd03fa07d45c5804301de002a5aac6f911d204f4473854511c60e3c27e881b1072150c49d885f06120c1c08886f309be13b42778b551782087c5df85de978f12cc4704bc19742010c5dfc39d07692e8627e8b6d8326148a5aac93b060e07f40fd81f517822d541fc47bb8fea1eea5b3c6e5177e239a3b2c13d0a8620e442f881b0bca2d9c3b2827304da239c5b688e90a8a259446888e311da13f42f388e5038e0ca45d041c789fa24ec1368309178e14ec2e181c700862f16088839296db179409e8543178a23b42f388e50cbe285a3b2c8d1027a2d9c2f285430eca0ca442f881b064e010c5bb88e70c2e0c94457832b11d609e41888b8111d20b042a288e3073a259447686890bce1a8c47287f70b861f94294875d16d92e0616f865f17012f1632e86cc8ecb234409e85430bca1d945ab88e68ecb04f45b3839105be23a416e82d1115e09e444282bb0a86151447184fd087e19ac05a87df0ffe1d9415a81a317492d9e5b38b8c978314dc02f865317812d9e2f2813d0a8620e442f881b16ce09b41c18bbf11da179c4728503178a23a42a288e312d72f1c2e180430a6e194c184830701de25aa5e3c5030a46071429d4b67827a185c2f2854310be206c5b38311064a0cac1948385064e22bc475804304f22efc47685e70d12239435187f70fca1d745e38545169a0a4446888e302f2170c1ce8528978f1be44744b8b8b8616441ec8520970b2e2c3f04b678bca04f42a18bbf11da1be447488d1170a0aec16e82d1110a22bc21f8a83016a09e45b34b85827a17945df88ed0df223a42a288e311a2150c41c838f16d62e140b288af16c2221413c82c1150602d45b3c7df0ffe1d945bd8b6705692f162a18bc38cbe14da5e0c13b06112efe09e85430dc223a42a2866111c62ef627e85369777051c184413d827a23425dcc40d09ed2eb62de85bf0085260e0fa83068e430b0413c86890d7e0d4c1aa804b0e421fbc38a8bad13052ede1e18590976b087c1004bb3863e1a925d8c23f047a0ac25d7c089063e0a4a5d6c31f0d4a2eae08682928f5705a4183471b80621eac38d4b9d8d46) (ReplayFast.packedGroup 6 0x1f8e00887e2804f00340134023801a008a012c00d00490076031801c803f018c00f405f9016017a003c00700bd0016002805e8017210400547f59072002a3f7c84500151fb6421800a8fcb211c00547dd907e002a3edc83700151f66419800a8faf20bc00547d5907a002a3e9c83100151f0e41a800a8f5b20ec00547a3905a002a3bfc82b0015015602a800a80a7014c00540198032002a00ac0150015015e02b800a802f005c00540318efe00c2025c7c300951c663e187188e771f7439d47118fba1c423d0c7ef0f451d2e3f7874a8e931fb43a447258fca1c923cec7f50fa51e6e3fa879c8ee31fd43b847818ffe1e6a120c7810481085e3c082168eef1e043bb472f8f021cba3ccc7ad0f411d463d687988c9b1f6c326474f8fb21932392c7d50c991c763eb864c84831d4412042178e9e085a025c725009500c638e80308e2f1c5c01847198e3200c24bcc50712f1286634c845c92ff004c4bf49c98de2290a4bac2cd14d525ce20b8aa492df1bc451e456b8ad627224b5c50514ad25a63798a5084c3019c13049418a0625ca131c06704c5054e032815292471a54491425f80ce097a1fec06907f924ee34486be8fe71a2c4b747e384362e8a3e7c6ed17211f3616a87288f7f0b445b547b38026292a3b4c01314910e9e00983a6804f0054013441180e21042052c00f014902a600780a8814f003c05340ab801e02aa13ac06f04e9008e00a8022804b005401240bf802e02fa05ec017017906c600c81b08183005c06043a380260e8a056c00f0159068600881a08753004c1d443a580260e921d5c0130755067e008819e833700440cd419d802206720ccc01103311d8e0078ba88e5b0f641e547158026297a09ec43f158900d609e8273006a20e442f835706b2017c4ba855b0e2a101c32347158df604f20e6c02101b904f60e688e9006a0d1c09e82bb05ba0b4444288af04f210fc05a8aa10cd504f63b188e7039a23a401a835b11da217c1ac8347103604f4475832b12821acc35888af05821da459c866b0b921f8c47287e50bce200c53d413d839a23a4473813d0ca2193c01a835b11da20e442f835706b2017c1a3872d0fca1f8c3b487b30e2a19aa3b4c43f0ed20594442472d8d121cb23b1c8e7039a23a409e86510c9e00d41ad88ed1072217c1ab835900be0d1c1b983790de623ac34487690f66238c4b4866b0fc61f94396c8030ec61b0435f859b0b3e12cc2f2872d11c91ece2a285ab0cce27743b14769907210e421f88d1110a008459047638d121fdc40186a10d821afc23f84b10966179c47088e50e3f0f1c23a4385878e165a0e8c32b1575073632f813d806a20e442f835706b2017c0e8813d04e625d42ad8647080a234209ec8e7006a0d6c476883910be0d5c1ac805f068e04f415d82dd05a222144578279039a1ecc3f288030d7e25ac3b141cd8bca179c472850316f607342a0413d91ce074401a835b11da20e442f835706b2017c1a3881b0f7e23a409e832b128222bc13c82c1070a1da438f4385868e20e442f881b0bca179c472850312762dec47085430d2619a43f187e51006071e25986c0827b23a40e8803506b623b441c885f06ae0d6402f834711d61a2409e86bf1006200440287e50fea1f3c3f187f30f9a071c471855509fa2dac4b488af04f20e120e3c5450b56246433386a10c360b1c21c847f07f622140b284fa827b00d41ad88ed11d61a24474883910be0d5c1ac805f068e17942f388e5027a22bc1608b7b0a86155433488e30fc62c0c3f2847f1006071c360413d806a0d6c47688eb11d20d1c1738b6b027a238a4e5c4f709e2059422b476990061f943b487e30562246433481a311c6150c5a0496b868e20e442f881b0d7e29ec34988e511c2140c303893a92830cac5b589410d621acc3948b4707d20644021494184fe286249dc3c70b2216644bc89290602250424f847a8f7f07444e547b38ed2252a3b2c16307311cb647083c70b211c8e1fb83ef0c8d1c8632083f10c911c7e35f86931576238238ac96911c5074637d803506e61be4474835b11da20e442f835706b2017c1a388e703a2155427e8b6b12d222bc13c8b7b070b14dc29e8607034623941588aeb14f5074647380350df223a41ad88ed068e0b9c47186f311d604f609e88d0838f12c42818839103615040d584b311c20f1c0e3413d8b561a242a281b310ba15845bd86bf1006200440287e50fea1f3c3d987690fe61f34350813d07a2186a0e4c3c70a06181c2c841c7928211d20e2c091024904f62d586a10d46043c30e820f00621c6438a87c30fde1df43aa8321173a143413c828f0ce502ee01083bc806b234409e854310be206c01a8329064e010c0e3827311ce02ec32f88e90a8a238c204839d0772074451f40bb806a071c193885f10360ca4021813d0a8602ec471839d09fa14f40e481c50e4102ee0e3827311ce02ec09e8545139623a20eac7cf0f7d071e01a832b11d602ec0e38765027a150c5c088e9070a23b434481d511c6151447385f316d223943fc87cf0f7e25ba0eac035064e217c40d8329008604f42a184fd073a1c7c51f8a5903aa0ee2390c52907c60ee238fc0bb17020e5c01a832b11d60e144768689064a22bc47482c1103602ec3b28b5b02ba1c821c2c035064a22bc47482c1065623ac18880bb038e20e442f85fb0c0a)))) (q (q (ReplayFast.packedGroup 6 0x10cc2ea85d7013e010a662c15d0729330e2238413091e11d427983c7078a104263bc99f02f60bbc63b82ec998312cc21d88f3197a239a65dc6f3190632ea65fc443197b123c2098c5e9977244c48782cb106132e62a985368b5b05fc2d64a07940e1892585c5eb04b62c2a65bc5b1196b09743124cb3863232c62d886a296172c2c35f48278cbe209a657c3d9074932b60be850c99572c6460d4c6d926631b2654c5510a45329e13d8699151d32962098499085932562c985511929328e1fe862098d71c6c3a6831704f631aa63bc6bf026608e449085e718ed32861ec847a94d30b2453449f993f20a4a615cc2b0fed31ae6358c56993f09742d8861c993b1fc44cf8c78926f07942f285eb03d21d3438d893710d1326e58c850c904f11544134c2b8d2a30aa415c65f1055326640186950e49325e1cf83ba9913322423a4c959016148a649c54f09fa172c2914c918d2a2f6a647c34d12953236283865a99172a443344bbd8a9e2ef2644c14708f5321e5488a82990b044c03a80a498f709ec63d4c838fc21a545e04c8184f62f8621d8be093b709ec17782ed0266276a63fc5c10d6d31f6383842298f70c545d54c798d2a297a63bc74b03d12ac61658ab0841b0c64351820d05d92fce2f58bf297eb09f45fa4c7590a6001400387d898e71f843ef8771133e0bbc22d86c098e313f44fe4c6f873e28fa097c12f01cd31b609c892098d704c460447a584f60c5c3e886a307aa265c2458107021a0bbc149875d0ee5122e24587190f4931a600387d298cf001c3f6499784f6265a632c2710c91144e0bf851298c7088c080834498c323a4209842c98bf0e7c2154c0982f61c6439a80e695632ac46044c5d84f60c5c0258ba70e6a31743e886a3090e1224389899782f608344cb875898bb09ec3fb87f10eba1dbc62e82ee852f023c14b4c5d985a039a62dc7250fed31663e88c37986e1fc262bc1e905e1305e24c86af0d66104c60b8b4298ab197c2a04c53916a179c45b4c5189fa148a627c7df0d2a2a3a626c16f03fd312e2a8865f0d0131264e78294988f1d842104c45951e1ebc2864c4381ce0bba620c54517fd30fe21b879d0f2908f60318067038508d611a823d037530f64128873147623fa4e4c9c918772a3c3d749c98b36272261cc55d103130de13d8a8e986b23f42f388fa9867127c51c49c98a1a14242a38c33139225bc408845513e130ce523888d186311545ef4c2f8a0e07cc2c94c2d84f60c540478292985709ec3924c2982820e52613c005003116b62d6850e8627149429081670625308627e85b91841309627f85c50a4d308e27e8c218a9e148a60fc17f0a921c245914c1d93d6306e0bf850e982f0cfc4d6896107ce11ec60b843093b708e44ed4b438d661abc5a18476949f2f5c24e849f149d305649486b0968b126435986af0456104c4358b45182a17042ea8043022a047c23d843118330fcc3964c0d981a0bba60ac4990d661abc115841310d62d1460a811f0086258423d8c1780ea2baa60ac413093210b4218844918270f9c1d24c118be614da607c5e7124530363bb8808981709643114c09859605ee13d817a980f19fc34182e10aa22222602cab70cd1300e165866a980314942908313845206620bdc31302f60a425ffca910ccd28662f388d68f3f1e7c50c4bfd8362059c4bd4bfb931e1af25fcc55115c12fde170868697eb0d341594bc389fa15445e14bf384b6188a5f8c351069e24d25f7c82510e612b44834bed8aae1a025efc65f17bd2fae562889297d311345ee4be7905221ec48584ad97ae12b42558a4f9252293a5f2c2790f391ec63d8866a97c7218c00280070f592f861658bd097bf157433f4ae395c61d3a5eec2e10d052f6e13d8bc89797197436740e5979603925ecc6950d3623e25ebc6af0d660cfc4944bd58f3e11725e9cbc11002297a5e8ca910cd52f3e33086ce979b0c444e78b2297971ccc4904bc98e4a200a5e0c27b0f392efe16282c111292ea634a869311852e8e13e82b0974307bc2ca4b9d87de0ef25c6c1fd169d2e2e4e08a9c970b028c19c82a296f70b1c162887c96f3240c2a488a896e7093c129817696df06bc2a04b6b9196297c48a4b6983fa2eb42c94b67975a16425b0c05d07e6166440781fe96b7156429b4b598d1e1a2c4634b53829602fa5a6ca5f11010f361f983cc96671a3434588f096432a9457fc90b0b42240a575c14701f92a9628589029543142c3ea4a3d947a24142d088fc94d700445994a5f869a1b0252bc5070502196a529c68f0d12233a528c39b076d292e0a580c09493151c2a588fe94870a8c15482810335009e0358026947b167c2d588fa946b00040018288930b02d44434847885e048421548458506105432d48438d1a1a3c461484184ea089441fc2190b2520f605080d890770c5c34785ab105e27e43514839807e03f241bc011001e0aa241ac0190a8120ce2c8880f0bc5202e0b4880a9063152c334482f82fe2612416c2a50546089c0cd482b8892209e2ae8684901f164410f85989017086c0cc47ff8de6294a005c82300151fd640d87f48fdf209c3f747ed904a1fb23f2c8290fc91f7641087dc8fb720643ed47d9902a1f623ebc8110fad1f5640f87d48fa7204c3e947c3902e1f0a3d6c81d0f59017e407805e8f47203c3d1477f901a1dfa00ac00d0029) (q (ReplayFast.packedGroup 6 0x122a3d2c83b062e1a5413d89970f4a2f843ac8bd297c31f442408c2a97a71e943e88489090e120460447a58f4a20ee41d886516171be45fc47a5862e1a5413d87a5132f1fdc3f8875d0ede31da3e0c6f917d116de4e4886d069a1f042298445111a239c16485b68f8321b42588695161616dc164888d0df2059427a847f18b116de34a827b18b60c5c34a827b0fa21a8c2438489132e1c6c49987c117a616dc41787590ede267c17682ef0d7e04cc11c892097a71a5413d872516d71a543b9880319752c2e15e869504f6316c43687a58d2a12cc3d24ab18902234249bc2c911051d260bd89c915621d2449b84b319321d245b5887117a61fc46158b0a97a71d2462b8b6b862e09ec5b587f70eba2f4c4748a6917c12dae4388b6b16172f4c4744937961612cc558874909621a5425c8c3711ea21c418b869504f61f443518cb308fe16bc2d5859f11fe241c49b84890e3224cc39a880992420d3c40087711885116e25b83170d2a09ec3e88cb308b6120c24282ef12661ddc4908809069d315e43883170d2a1f4435187a50b5e12246158c0d8eb2302625c83170d2a09ec62e8c09181a0d3a615c3170d2a09ec3b7899f05de0d3c0998c5c96172ac43a48c2b16152fc62d5861a961721c418b86950fa21a8c65985ab0b3e241c5f88b0b11fd2fc653088f4961711fc43884b1161624de4748c6114ba32f4642816519851d2618b869504f60b2c2a588310fc21f9c3ef89bf13da1dc4584899f0fa21a8c659834f18f6166c2d7859f0e920bb449b86be8e9331ec13d83170d2a1aec627871318d61d2422d8c5695630c5c34a827b121a21b41658c1f190210e46018ab10fc21f7c4df89ed0ee2267c3e886a318f60f5438d87c10b6e2fc465dc2ed0af21afa5f8c7e1137e1f4434a83170d460f544f682cb18f62fc2640c90d05960c5c60f88fd190226bc3f58c0319822362640c695197632044734cbb859609ec18b8293010e207465d4c9985922f86447845111b52f4e22188da96d71a543e88cb3161712242438bf094c3120c2428bf0948f1ddc3fd49c98d2a2f4a3afc99b038106fe4ee866882f706fc0bd88a711461d7c4e489cf889e22624e4c4b10dd6204c427869504f6098445085e7069a1afc4018ae913920acc15f887d02ca13d425984931139272637584b1096602d444e887d0926218e0b284f48ebf1d7c45143ef8dd6128c219842d09f613d432883ef07be19fc1d784108ebf1bac409884f0d2a09ec1308b6a82f706fc0bd8a608b5b0fb4208417b8ebe243c25988f709721be46658bf9120212c434a827b069a0af44e7854702fe21d434a827b052a021c40e88eb011a05ec448892102ca16b4585481d8826123c216475f999e20742278be1148e2f8440e844f08a61be4258869504f612cc431875f05922224408888702fe272451b475f993233343af894d19a5333666688031632334a666c5e70d2a1afc46a817f0e022c8c3d782e912da25da64ccccd11ad2f8637c827b096212cc4318c9917c1207615e86f919a220725e6c5470e012076118869504f62f24259869504f6248c2f38cd502fe2f3440e8abb11e1207613086b30926207266ac81f04c223ea668c27b19321be411884b317c3303c5f04ccf999e113c46c4ccf857a333c47e817f0cbe1be434a827b0d060b8444689cf04f60a54591808d0622070c4734ccf8df2208c4378a3b197712cc4794c0789521aca530c1bf197629846038ccb889e2372603c6f90d2a09ec1a682bd14be200c574865f05661a0c17080b51121298613d8c711996291c6678cd110062c643ae8ae9180e114c2228a6119a71c0446a4a6191f6222c53088e4980f333c37c827b19a61c0432f834d057a0acc05a8c068e0305fc3804cd384f6197c1a682bd05661a0c05a82e1111533463da88d6999f31c437c881915520982666c81904c1332e63c880304f61be432f85510d0219fc2298ae918e20aec647888299772364638c6f917af113c5ef41bf837e22640df88a70de6228c4528bd71026213c453869504f60b9c259889d1476305c44f889b0a8a30b621d8bfe97af30b4451426197ae12a41304a039536280c3da4c2d8de6204c427869504f630b444d843b18e2227c66588a10f6a200c3c6879713ba10dc3358a83015e0aec43e816508a20364648c087084531c634a8c40985b1bcc409884f095a2dae66688a0837f06fc5b588d88b5b0fec27c417b84f605ec6168933187616b2627c06900ce188a1a7c695069e31262f586be939b17544e64c3d847a05fc432486380da01c4431849309ed2f8618a88f1104228ea5b5cc4f11b50c5666584ff0b820044009852684630c5411844cd801e004c40d84a308650c560368071099a13ea0dfccbb0d2a09ec1738315037e313c4898873104a12c425988f50926305c61e88e902fe2f842288b6a97c305fc27a816516d7223c164808d189109865eb8c15067a2ce2118c06d00e213e20e1c4a30d6506fe4868b6b121d007600e81c3037e08c41304b6b904621bc34a827b05ce12cc4798c1717c2239a18acc710d2a0b9c6278c9116d50a5e13d8315052d33363ce88010f69313e13d82cb189e20c2665c991067e1ffa664c08d087a108a638c695121a243c437882305960d34360880313ba19a460185430a9210e447e843f111a31c4663c43b11cd31c6251839f18e2) (ReplayFast.packedGroup 6 0x195c009800f0022039c3ec87310fea2cbc218843908fe0d8c414813304721fbc34486670fc21f7c4df899f0d421a943e8859b06221f0c293881f0b421f74272834705fa296c49d44e589ca0e4a11cc00300021cc411c87f486c7039c32989e506c61ccc009800f0cb2000400187310fea10c459786530c022af24f2c653138d1cc6073865319fe20a439888130d9a1b3c30186010c5a279402f481386b628d2398cb310cae004c0088527103e1cc4001800101ce1f6461c87ed058204cc001800118721fb413b866d0fc227b4148817f10252cc667f88290006000407387d90ca60c4435887ef062e1f0c1ad8b310d9a1b3c1c986010282017a622c17f188933fe001800118721fb407387d919fe0b2c409c8130207341c0814cff99fe3404683c57110313406001800101ce1f6468087e113da26fc13b8657002600443e98d0706220a440bf881f0a4e166c2dc85cb10421fbc34886a29a0f000c00080e70fb234043f08cff0fa627b413b8d070fae023414a87db02fe159440f4d078006000407387d91a021f8467f87d31a0e342e0b283989a0f27b4001800104ee195c00980110c6a149c40f817f05220c4435887ef0d121e7267fc103000633fa081c00d0022040a099c003000230e43f68657001a00442a18a6b103e15240994d018006000461c87ed00260034680866b0cd210e42a187db081e0efa680c003000230e416087ec981309dc5484a4b8a9205fc56086688e67017c5988a3486c70d8c51a47318006000461c843b0fd908e632c8013001e128c21840e79a02292c41487310006000461c87ed106e0c4413f88170cb20034008833b0fde30243f080e70fea2cbc21c866b0cce0b142a181339026040e13981e281cf000c0008c390fda292c4148d0104fe205c34a883706761fbc18887311812200452f86bf04ee203401b803b0832341c23f84af0d4a11643fb87f10f1a1dbc5a482ed026608e449087330876108408180e69a0f000c0008a4b105209fc40b8695106e0cec3f7831104ee341c684cc5b0d49341e6808a4b1052000c000827f102e1a5441b833b0fde0c443988c0910021afc2f286590cae00e401b803b09021eb423b847501fa016c02c815d028a0f2c0ff839709ee18e42c94c098006000434a8659137e1dc43528b4908fe03844358477103612043d6473184fe205c34a8003000230e43f68837062209dc32c880d09620cec3f78a5f100620043cb89bf0ee2083435286a3169211fc08383d510d61c4c40d873109023022525c653149617ec3654a4b9a02003c00680010962292c682881101b6136406a4d058006000461c87ed04ee02d416382b31a071dac3a8813c9a0309fc40b8653068e0d344e3882893df1be44f74cff8ca6195c67ec5370a7a17fc0d84cfb89ee19e42794c399872194c37c8cdb0cfd33e6170845319ef0004007800d01be036c0ad80c099eb157c0bd4cf388a63162678c6f916bd33be009800d077533b600180010cfe33ae2ae87da99d318443664ce78c1e017a672c5ab0015338e2cd85ab0a4e207a670c3f308f5337e001800105130cec195828899bb02d4159876b0ea22b1266dc44f10313366167866a99af17142e1804299ab02841514cd3807e00f42f04cd186820d0c0214a1b8d621abc291812314351db63b6864c999f2d1424c86b30d5e0ccc19a83e700851d8621e808d0ec2108a666c40f0779332e08b830c99870c2410e830e9983186c4ce8668997b04ec2794cbb95fa0c341268bb498770654291470198761c021f7c4a30d5e1acc11583ef00860f8c1bec37d09f50fbe08d811f07dd326661d850a9823140c6084c95863a16d43514c47862e12046234c8185a61ca263bc5050fb908ee159823b05692746216842f02462742635c51b0a3a0faa630c5490cd13176003801698b3059406f4c1f8596307a62bc5f30a71310e2ac863e986f003c009843293e31bd44f84c0d87422b625edc40d09f5273e25988ee932f12cc47b49378a2220ee3f0866888b709c4322429782ca0e4a104c4a3091e23da0bdc17b0b6e2134451834d04120a5c41d845b139e229241dc3170d2a09ec3f087df13ba26fc4cf87d119661b042438489126630da22dc439150624da14bc439109a1a5444d8447088a21f44528a8317b61f8441d86c08413213418b869504f6265c14b88a517b61b041a786bf0bca179c450845b0fee1fc43ae876f05da0bbc099820888b7140c18b86950d46166c2d58c95113d0a5e4cb884d062e1a5413d8c0d08b61fdc3f8875d0ede267c17682ef069e1afc09985e704132484399874b04120a5c404c4b301cd116e42683170d2a09ec3e88cb308b6121c244871912661cd425c8808986f1a543b9880305de0d3c0998920985711040468a8312b7256c1494c0d932e213418b869504f61b0440188010f2e26fc3b887d119660bbc240848709121c6439a8c09825e2f8621d8436841308240f4499791360c5c34a827b17b61b0425889970fe21dbc17780e1096626c444e4997909a0c5c34a86a308b616ac44e8997113d2f4e2a2889e939310ec3354997997a226249bc87d08a222623d2c43b0ccd1d260c0850c8b6f05ec3a489c90b6e0d343d28453088a113c49b88590d2a234461b87d117c21204243848918191e9615e87a490770c5c34a827b137e1dc43e886a31966116c17785af020e))) (q (ReplayFast.packedGroup 6 0x205c409841b102a16b461c88248b5b204c20d8815105216dc15d82c7102216b467b45b78d2a0d3413e880d0b6e19ac3f087df13ba26fc3b8899f125e24ec52f82b3176204dc393874d13b528d624386a093b71a5413e834d041a039c0078011054e0c4435182ed16d607a22dbc0e70026003c0018001002216dc3ef86690a860a944ed82d10caa1f4c2928549103d276e21c80e7001e000c0008011054a2cbc1698a35103516de34a834d04fa267c4978c00883720a434a834d04fa20340018001062e30242db87ed13b6106c14987590eba267c497876f0fee24ec52f82b317620bbc10687d10d4604dc5d383d5020e1c4a20dc695069a09f420d87d10fee1fc4574899f18030acc21a8a5e883710e4001800108fe106c61b87f493b70c5c34a834d04fa203433587e10fbe26fc4f68771133e1f4449d8a5f18e631ec4ed45b798120c5c414834d04fa000c00085b7088a114c40d87d7016a023415989b993720a4a2dbc6f9051620a41a68003000233cc16f87d30b6e000c00082df05c21f5c2ab800300021f4c37c8c09051609f4009867f0c9e02d460082b3103e1d9c4f6882e99e71a1c2ab828b19ea20a2604c00f001a0aec15f82c1102233cc41248139a0a204c6044d13854a34461b382a69a1b1f844f58aa098131b9c6048964957b2af440c479f8e4a1e7a409c35d06be204a682cc090cc21b9c3654d0186e213d2673c7190efa0c82520c543002600442a28a409813302466fc35f0dce13145e747018a8e1c02623c08d188d30e6073800f00220e22604c61119cd28d622087d6906f039c007801109cb0cec153438985aa0a921b1c325060d09de124827484730b3461541338ce6188a073c3890006000461c87ed01ce10e41b140e78712337c27282390fc227ac09980e708fe1adc2cd850b106d039e001800104ee30e43f684e504721f7c49780e7056602d44088133146a29b440d4abd801e00340b2845101ad28d632c8a35165d29ae21d8420946b112c40c491f87a2107217ec10f02161082073c0e70712194c1a382fd10521b6436742fd85fa13946048238906f000c00086570026004440f85250aa61f6a17ec00300020e2466f86930f5a33fc249838881cf0e243798003000212c4073800b09ca08e43ef899f05fa20a43da87dd0fc227ac1c48133106e166c2e0850b103d20de1c48cdf0d6113961c48003000230e43f682bb0582205466f883685fb139448f86c905f9204e261805e85fb0e244098cdf05fa20da48fc4e50ca61b341fb84c51a01139636c8389800600043f78a6b0f860e24344868d105234143d643898002000c3f78a6b0f8609fc3ec8c390fda0b0448f881b01ce002c11c87df133e1f844df8abd101a1a84351810f090e120418e89330f5a341441484e5071212c435e86c10bd60d5449043898002000c53587c318721fb455e827f0fb20b0411c87e1137e247c40d86a109021eb423f865908ee11d407c8a35078e017c1c485ad88a220621c4c003000230e43f680e700162af453587c304fe1f6416082390fc226fc51a81650b5a1a8423f891f103612043d6865908ee0c0c17f87df125e04cc13b800f001a037c06b84f3071202bc1fd82b51982068c2f2825689cb000c0008c390fda039c3f78a6b0f8609fc3ec82c104721f8409986570072004c01d80110bbe149c2724a358002000c53587c304fe1f6461c87ed0582247c40d8abd04721f844df86a10d460c7408784870fbe284449782770fae28d4683c80d016a2b14159823b18d916b6000800314d61f0c13f87d918721fb4160891f10362af4073800b04721f844df86a109021eb423f865908ee0bfc23a86a306221fa44f187e7161204cc01d8d070b5a1f5c0468d0d02a21a9a687c1ad04ce095a686c39509ee09641fd86248b5b059427a84f708a216b2683c439146a13d40b288109a0b194c1ad8c598dce2cc625f86ce94d729ac59887f713ba08e2598ca6b0d1e0b9c55e80030002194c32c80370d4211fc435881b09021eb459888290dce12fc367847706be03f2535c68f157a0aec62c87e1137e1a8c188831714d531660018001057630e43f68133001e00341638667102210e462c4a2194421fda680c61100bd33fe37986b299c70c5c0e74a358006000461c87ed0cb2004c0078439088228d248fc003000230e43f686590026003c5978431091e10e423f84a30f5a1fbc55e866b0d1a247a099c0030002039c0058c390fda195c2a1854502652cc63448003000208e43f089bf157a1a8432c847f10d6206c24386a3021e1f7c497899f0ee2039c0058277101a0d341068a5f069e0acc499813712412af6001800101ce002c32b80130022338a535c8371029039e37d80e694b70d4c5d886be946b10bc3fa49e583f6164a1b1c43b099908e6001800118721fb432c8013001e0d8c11c49c78d2e1e72398c3b90fb50bf6329800300021b2c36684b1068e204c1698d050fad039e001800105fa20a407386530e620b4c3eb85fb0d961b3425883471a091cc617e88290ca6204c4e344e5903e27ac00180011042168455042fd8e62139417e4733881e0ee2398c00300021a4434486950fba1fbc3e185bb17211396001800118721fb432c8013001e0d8e21c842f0876206a17ec0e70576302411cc003000230e433587ec826729ac40f40e78006000461c87ed0cb2) (q (ReplayFast.packedGroup 6 0x194c32b8988851300043298657003214f44dc8c8709460a2432c86330892113433c8c13053a1aca319c0011372321c25182890cb21e8c31986b30fb60ec42188b2b023e24a4639429d8862047c14e46338fda321c3ea82890c66279400549b98002321c3ea84a3051219643d1842b07ce0e9465889e9125231cc35986eb13721fb2658c2890cb2128c21583e7190e0e9421687d50b36005404f811f0fae1acc65883bd0a86336c4a687e719ba1bac3f64cdd887e199a66dc5430a1532c664387d5051218dc00586eb13ca1fb2643c4a30fb619642218c5e93cb27943ed4c7d8d2612cc35e49e58c2a0a2463e89e5137326e436c87e496c710e45b14c7d8002142430a84a305121e8c35984ad18e708ac32c85dd168e0e6c215843108960a7614e80a49873112c06b428989460a2261bc3d907910a2614486b69857045407e4c098a9615143e981950fa92cf610d81fe9483000452046278002006402a80570c261502269c6f300022cf419d805509a6189c1688275044a1ac2313c00109a62cf419d80550f46281435889e5044a0fa413a80430bba04840ca82a889a70cec35980010676134c1cc87a31812305459e86b1139a0fa42ee82290552059425180a689a7000419d87a3181230543ee84d3167a002c15d82d50fda1ac44e686270faa1f941ad87c30d3209f45488918981300043d1803d167228125e7c27d0f39134e19d8391072a0b543f684d3023a1aca269c001167a0cec3d18c150d6227343ea89b90fca28142698bce967b0cec3788b3d1803174c3584b3d8de20cec35980010f462ce2597c11701fd2b461608279167a19a24dcc00b0b3614242a285d915a226e4496c92d0cd126e63ee86910bce1afc1a682c10f861f6413f832b13712b462a28abd90062c6428546278002279435c801900aa015c55e86570ca6150429e86270c252af600086ad07d2166c3d184a9139a27a402187d5001608a42a282a1057634343344a8d8db21aca53ec5030cc21502520c5e510690b6615182a705b2066a4f2c7a304c3000413049b9800201543ee8bb514fa29ea435c6d90d5d20de00080190a8620a628185f30a751a1e21b8687018909863798260904b103c2ac83b89047140c30489e490431814366481f8fc227ac54d481b89661ed240cc62b09ed12d605984b5086d022618f80890531205625984369027101c31f48118c0a1b4a0e3c693038d203623a83f70b2104b6095812d0d811d3e4ee89c88e7f0574279468782a22a32266c4810d1a1a9220dc481084100e60fd8361061d004639f8b00801f179c53d400d88822aba001c6eb0d65000600180010022204c414841b001a20943e687d9001e1fbc19586ed0d6611fc2668abb19f21eb43eb8013887a2a142598ad0801f000c000800d104a00e43fa8013001e111437c842f0ca233b201cc00d104a00e440f86f91032004c0088569089e1494327867e80730034412803919f2204202fc6f70ade1a1a01cc0030002004420d800d104a1f343ec88131052197c40a87d30fb6157401c859b0b56168441187dd0be6140c3a78592807309e415f808d02fe0a543ac892f00be1d743fb8689101a00e464a80e70d42069418f84871269205616f855f0df2336c343403980721d62073c9f90d45003620d800d102a0044073800f102f0c94153474f83f617cc0d885388e6306c42a0400d8006000400687d30e621d3c40f477d97622e9a3a7c013002228fc2a988188e671a442be8a7b03ca29f2398c17f0a920b0449b45b797ca1f8201dc355056604dc36040378b66306a006c037001a00ec40c40b1863a32c202fc35501620aca01dc03b0ac233ba01dc2c104f2000c000843908a2110c33587d710361f7c6158487091224bc508831d1a0d00e64978a98801b00dc409882900260034001800100721f6c2b8873280731a241608819000600040058b03103e1a7401c8013007600442b685290bbe13fc2924037858209e420d88131052000c00087ef065600dc3eb805f10461bc40e1881b088202342db847f155d16de04684410d6a16ec41086910b5b31f43a7405f8002000c3f7832b1482017a1c6c4130861072e4d281ca8647007c065405f8002000c3f786f300bd072e04684410845040e19187190ef9017e359847f094625d440d40378582000c00082dd0206002c01b8a410cd100de001800105ba040c005841b0656039c01c8037001e003400887e7161216b406a8159102e0dd4133838d06120c1c100805f132203fc1e3881f0a8a072c2db81de83970964009800d000600040e585030c0e16442cd862507f61cc240bc00d0022078c2dbc561103116b63ef892f08360cac160827901ce000405782b3068e0c240a180c08837204c40b841b0b5a16dc4088829000600043f687ef0d2a09f43b68003000220dc3ec82c1069a09f415980af157916de00180010fda1fbc414834d04fa0b1c2db87f5094621ac20980b50f5a0acc2598d028b6f000400187ef106e000c00087ed0fb220a4220869504fa321a2d6c0010006106c3f788131052000c00088370fb21bb440b8695069a09f460484cd0b5a114c2db87d70f5a02d40468abb05660c444dc45ad8006000441b87d9181216b43eb8a5f8f3a276e3b3894a8b6f205c1a6827d0006000421c84530fae12cc66e45ad85c233da266c00300021fd422284cc8837) (ReplayFast.packedGroup 6 0x9c42068a3b12de1ad26abc1490109355640089229aa702e40294d51806613740b189e50c89353e0d581de9a9b0d346a5c79d10021b0a6a4c227060d2ae655c8b1c9a8f06bc0bb4d45806615bc207844f00be0b8416f80230779350e13e88aa9a830f6c1e54d3f98b61a8269ec47d08ea045c07e4b8d919216ac462476b80f603f23a8c033000a2e32343c279016a023421e82bf12961d9c3b589a513c61d44210847f0d0d34ee0198007000a1fba69cc3bb077a0f7c1d44d378042078a69ac02103c134ce129879180661e4250fc27d143d05ee35c817a963f0afc58f47498b4a1d2229dc0330226010a027c04f0a75338e3478ce282f70a2c0bd420d8d1e0832623c27b188d292e1658a4a981b17346064cb38d1e32ca66cc43f19b12d861fb8b6095bb1a3c56e4b6f8a0a2dba5a4c695169134562838d14989b092c6264b3d82d22cf263bc50318ed29f63028a7c969f00cc0028007106927ce01989f28f23001c5a740c5818a1cbe39787909a630cac3594b238fc227b45914d2f869a2e8a696c5430a4133e6142865a97d31a3c18b80e69637023415f829295cf028416b82a495bb0c5c3514aa9832a29de16882a08377084410781ba94e31504514c171036121ee32e86e117d101fe03f80c090ef05a40cd487386621ada437c1fd0b25219e36d8a0490bf09e415a485b93d6143242bccf90be1213e33085fb14511df63be87129097066c150453f8b422a74286831102f20a8221bc2110a1907ae0f181e102ce067a035c5bb0d5d00ce0f5806b0066217c42d844315ba1b9c0f54231890a120c49941eb8066217c53b823080e31b04030c135086d00ce0308a71006501b624486a4806701b443d8aa9006621ca036c6e700c229c41184061909610f403081eb156a21ca030c0610fc214fc258807100da13dc23f89a5109610f420e453f8fbe284456a884a83d714fc030c06100d71be4439406190960b1c58d8ae710ee01ac2438489109610f433587e70fbe1fa4584899f1422278c0f5869f016a2b9c43b80610df61b9c437887b0166213c107885316021bfc02587110f0e1ce41fe81530c4a03242a5801e90a717ac1a9893a909f018401889330f0e24841fe85eb19ea18820f5c66b0fbe284405a8ac5125e1fac573887700c2073c37d81eb10de08ec4a585b118d907ae13e885704f2214c573887700c21bec373886f10f616ac2cf85b10166219c38d89330f7e1d34490884f03d60902695c20f0c4902ce05984b9086d254e20b89529a53063c1534b1b95ce21dc34486e710f501ae694884b087a216c03585430cce1574439406b909610f4038806b156a2c6c4394d29909610f44a44ae58b5615145724d2789021072692c0a7054d2b9e3798ae6964b26ac3da4ae78a7e2c94038806d09ee08c45388873096210e45734d23933e24bc360864b129534862a2859d1585347e22183a49a3b03ec1864af98b42143256ec03310f5299607d847a932b1e54562453f94ca08c203ecbc9038d01be5cc81b0809b01fc03e865a806701b4026843b10be216c118853f10ce00cc037854518e621ba29fc553132909061a985eb04b60694120404d809a216a028c0df01ba01cc060404f8c9e14fa026cd1f00662b7457c85431a3a1f7c50884371a3e2be42a18d1d0fc226944f580af0ac2213c2a1886700da01ac05a884b01ae021c027804d00a2108c42f80a115e631d256ec07100da2b7268fc07100d6154c1de406f8d720144026806d00e213cc2658459096234743ef899f0fc226fc4f5806e8e170284216406f887e212c21d885f00de01b4030804f009a014438586f30df631d443b886f0d1216ac64a86c10d462c741a38311063e0e3c24582dd006e213a68ec06d00d601343348667057610ec21f885f1096037c06e80950181346e1398640990f15546434d1984fe0c1a410c6611041345e2ce857a9a2b07f42cb4d03854a0a8408f8d029a1b09fc1508d07865a0cbc0214d058502140415282a10a46149408f83e71a0708ac0214cf98dfe1f1a67bc5450ccd33d61198c4899e71a8435285af06361c4a677c65306120c3c091821d008533b619480f302492a1621e8a8499c31404293445d87d2048c021413199c212a451d89ad06661ac2072c46508ba04c408380e499c31acc357833513590d0e3d183430d653376218851f054d336e207844309e1335e0d6853897db197c5f64cd186be1b3a667c6e116bd32c637882730c91321e2ad85e298e7103c37d84fa98bb207c48c4a1f869a248c15885e5143d309e2098ce114b9305e4258007000a1f5a054c0790151305608f80a4938b0a9403c89c49827181429b40018002333a5d6c00119a12e360008c5c939b00044e64b698002335a5b3c001182912b600084ac9437000450d49d1800227421f7c00107dd2d0e0008b42949f00045274a37800228da5a7c001184d2cee0008c16967300045b44b3580022e3202ac00100a92cae0008b6680a7000402940178002005a02bc00100ad00660008018906b000441a4a4d80022cea2edc0010bb528ee0008b3893d300045a749e580022eb24e2c001166926e60008a4c935b00044f44989800227124bec00114751ffe00087fe92df00044d6493f800225ba49ec001127d24e6000897c808700040214929800224e23d1c001125119e6000893c8c67048c08b830a853b))))) (q (q (q (ReplayFast.packedGroup 6 0x385c02e83650232104c70b805b0012131c23a8c2707820fd407e81131c8239361d8842c9c8f28f456e889718362312720c413074a1404330854102e2196a08cce411c8e0f0472140ab81b6037408c80aa9c97239c45b8a7f1119391e70b805d00b6391c1b24e4992de1ada723ce411c2e016c0048e3f1c8b03f401f8e438aa60e8a720ce1700ba016c38a8009075200fc07e8e3f06c90db635b836d0d5d38fe26384789c7b2efc3344e3b920e23fc54089129c731a24348890899ab0b4c66a4e37922a22a44858917120622f42d08a4a9c6b15641d34e3182fe2e0a714c50512e1388e344868b1215385e1428e290a02147470b8c2708260c047114e17897a38a42a9851d0a020a141d18e1707b211e4180853102ed38a67148c271c620f0423883ed074a0ec41bc4e33914623f44868a4b116d38c671484131c4d38be48888fd1b0a38b655e86c09c571ebc4a6899f0fce199c483800f122938a625e83a707520ec41ef837989e20de42794e27897a11d2712c2a1054e0b5c0534e2382ee3886299865a9c3f243c48b89131212280c4804e1d91c623b447288e7140623a270dc55d074d386623c82f70d6d385e1d183d91c2d27d633089f49c2f0f7c1fc43ad875a0f7c1d14a419482179c63b4e15841e122a709c3d1091538460f2805700aa2ed410087dd0082087434885e707961adc23a8d3b0962167c35e88010f7615f2707c59b0d41383602183c5165535ae13f85930b7a2794060cd071ad501ee0a1807b0181382e37d8d60869715944fe434986920d2c4904e09832a0b441544c0785020a1445e8317119d1ffe3798c070ffd381e220841c9bc7001c6f14bdb8df62f6a702c3df07ca13ea600c2730ab607821a0c3411801380e2098c270e5a11ea700c0431b8e372a6ffc1871a9d28be2078a2e9bfb008422880de9bf7110c5234df98cae0a926f4c4fd035637a26fbc4fd0a6e15042aa81b09beb06244bd4df383220aa26f8c541009e13f42ba4def89fa155429c4ded84a206c265cc4fd1971291e27e85531af90bbe18b8add148e0bba423c6b3067e2732052c42f108e02926f5c4411105379639d8de49bd3155429e4de7848e19126f2c14d07ee09546f1c0050fc91cee1fb814d04aa001a38bc73b0e2d37862fd86e50da1377e09080a69bbb010c1d0842a9bb7088413a4dd9888e363c2164dd7831e0a92635c2a5054620b46358dc69bab2c2431244ed804e036c27680d49af713046bd4dd385ba059406c4dd185060a043f24dcf848a09d2319c3e90dda18cc1ca811d0086087c185830702760a1c24980fe8c670fa41128043022e18cc1848243050a09d42dd820085bf0b7c1c8839304da04740214dcd8bda2e9a658c55b1961372e04e82a29b93110454144638902118a6e3c339066e010a6e1cdc308ed37162098a5d1b8711d407983c50085370632a8599101e31326dfc33313052a362518a8c9b7b1a6434b88c2966f11242b78b3693472f344d1882e9b77152c6604db983121492530c6b30d5e17445d642eb900620043dd872505d615f2118c7e10fbe26fc4cf834f04620d44659869b14c22e9c67942318fbe267c1a787e1137e32cc34d86c1096e2e9c490823119e536de0fc8006840705bc1018b730a8136d61948327008536ce19a8333008504c637781309b63194432a8daf8c1e1502531ca630d7d36b60f883069b570aec1528bbe88bb24042a488a6806700cc22e4cef806633ba681c0331a0534360198d0c826300cc0984d0580663412130c03304c100060198000975b00cc5d649cd806627325b4c03316d12d9e0198b66895b00cc256431580660c5250dc0331435274601989d087df00cc1f74b4380662d0a5a2c033168928de0198a36967700cc59d4b3980662ce259ac03316692cae0198b2a800f00cc003400580660012526c0331499176e01985da947700cc51d49e9806627a24f2c03313c926e601989b8935b00cc4d64989806626224bec03312f91ffe01987fe92df00cc4b7493f806624fa49ec033127925fe019897e927300cc49c40238066008a012c0330049010e0198042925300cc49447a380661e8a33cc0330cf136a610a8ce6965f0c341838145165d2a4654889c89b4f15642fe804e9b4b23dc0e389169b471e440274da18066126c24b80429b3f089c0cf4d9d80662eb43588d9b84520a9a633c03318cd36660198195187614941f38d029b2f193c3288d7c9b2b13d427c83e10821341e0198d069b2708ac11482a8948702741698a42903300cc2ae83b9076a115401146298c522062634c03318d12eee0a68bba9b23094c0d84d1f885a347c2184d8f8066128425280429b1b125c23d4d8b9b12105c3f786890fc936266c389170d1a23e26c3c6890d2623da6c2c90f0d1224426c1c5970b22093c0ff4d818066001c00287c29aff16442ca8507049a07fa1a1c03306861aba527c0330dda293a6bec033073e317c2908525108e0fa41148042962f197458b4d7b80660f14021849501da11da6bcc65f0abe14e26bbc287050a1f626bac6110da51dae0a1876a8c6f13d431b84f29ae70d1c0e34d718a9e14e26b7c481163935b62a985389ad703cc1864d6983ea164a6b3ca03116934d62b88d349acb267c0e34d638df6346a6b0c16509f1357e30086ca9abb15c43244d5b829a13da50eca1d0cd9356601986410c7e) (ReplayFast.packedGroup 6 0xd1c38a836d0e3e16543648de516c239842cb82f50d6d2d862588543074e1fbc344855d1cbd16562c885950caa0c0423d471f88ea11e432a83010b2d0a3e1478e9502320e7c73a82510a2a395c38f8b611d2f00143ed471f9cae1c7c3ed4e9584a20a3c28a8e570232150c74a814d16c229941ce85691d2e392469d4e97829a00146c084b1068e1a3c25f8e5e9d2b09441478515023229941bcc3b1075e0de238fc4170e3e0012532ce8714ca0e8a147cba1023209441478e7506ca0464128828f1cea104c4938e4d93e629f26bfc41308ea11dc6578c271c992e8612885031cad20e61638888851f1c54720828f107239fc23a83f7075201046bf48398e2a20e423d83a90caa29960208d82851f09545d08d7e84a30464147825114ca0e7c70180fb0fb5299608c828f14ca094272fc7ed0fca397c3fa4e6f92a60a6c23a4a658aa6299272ec00507e60db2532ce870fb60db620b8a6484a30db41284d139196241c489890d1cde22e257ac9151d0619a254dcdc705062bd2128c28f0aa20942177c27b05dd094672e8a9b06ca017439681191cf60a3c28e83470a860944329847508f612c46138d130a9e385c2aa8e939c7a39aa70bcb590fc21f7c4df899f0d82233c48b88bd194a2b72128c28f1cba2a6c1b2825104aa385a748c2a9184e11ea747c613169d38b671688cc9d1b10ec4684e8b918e179c4644c5398a622f2680c3731a013a1e1ec83a29cd7232c48a817b1171397614781191cd6104c3308a9b06ba0a3c28a81191cb939ae1ae8a9b0a2a3a1c3308e6a9d13371c1534e87882e0a6c25f84791d0303f401f811107460ec41d784f29cd72a6c72ec6c7098e1b245a74e2f919a245c716c17b117538662cf88d69c2f14542a04d67918e167c4644ca59216167c4884a9b80b61cb472046c78cb611dc23a808105350a3e08c83470a861b1c2098e75051e380c07d82f70d6e0a6c23a835706b638e425884bd1bc638b469d4981897e11d214dc0570e590a3e3638e7508260a3c70186af184e32941d88caf09ae11d2147c6c71cea104c08c83471536385c1b28251048e386472e84b11cc6150c717829b076201544c0828f1ce50a6e2a184b11cc6387c7178b590aea3a1c46f828f1d0210e421384d7088e1364688802507320a6c0ec428f96b2387c3608801137e200c58c8e3b1cd639dc14788b91ace22ca743c2bb1c753a1620984749c2f2a6c3638e750df60d9412a82470c8a0ebc70b4e83858222f2716c7d50fba16847164e5d888a3972740c42d0136015273ec8c917d222da72ec42d184e380a727c4d509ae191270cc6c70826017439684749a230b4415182a5062205e451e8e770fee2c644ee850f0cce23fa54dc4bf15352a8e46388c5119631744644a9b8d8e380c0a28c27082611d41ec8e5c8d8f2a6c35786eb1a221c5454d8e190d5e1b1c2588e4f0232150c5518e1d1c321abc36384b11c8212f47408e3695472a8c54d4e2b833a08b254dce4f1a22046454d47318abe197c3984aa1800a002a54dce1b15421c5472083470a8639f474189530fea1fb43ee87d500162a6c21d8e2a9cfb150c73e84b1097a001463383a71c7615c41628c689d0712c425e8de31d03001463387dd0faa280c0054e7d8a86254c3fa87ef0fda1f743ea87a512ba2a02550c7151c82150c74080051a760e9c3fa87dd0faa1684550894d0fce1e942ae8c669c9f344438a81191cf611ec07d80549c7738e47278e690d82200c4ee86691c7519c6338865a9a23046468887151c820d9438a8e81107239f2740c4c708ea39fe20b80569cfb12fc23c4839800a20e41d44d1187560e9c1d88d110de61ad41b584fa9cf31bc43224e37922a38dc4ae87a49c8f391c34a8691118d391e4678699121538de481890b12222a6c48a4d118e2a046473d847b074e11d471a84bf0aba0e9c1d884b1075638dc02c83a70ac2387c51e8b59184e094412a83470a8634442a08653105a39cc360880310022c644ee89bf1c7a391c45c4e73922a39cc45e4e3786e639e2613c075184d34461d58715068e150c32b83a900aa010403a819b1c6e34446354e379c6e1b044018b1913ba142c71e88fe96b32d644668699121139ee20b80549cf30dc427d4a959202242454a890e9cef28f43514e699642245a1d5c3af07be0eaa732c7a511c9385e1ef83a4823339a408c8e171cea3992734c1191c2e39d4003824d04aa27cc73485010a3a05dc3298b6e9ceb05340a28a5c9ce7240c48589111ce30b0462e4e6f8b3e2b72731ca3d1cc62402736c9011212280c4874e6b947a143c35188c5062e22ca734ce690a0e395a734c0591c2e104c0048e0301fa309c01f8e5d9c9a0e9270bc1191c2e3974280851d1cd2001c07c814d08f21cb41e28e429cd30a141288e6783ee05da72ece1702321c5472e814d1ccb0d5c0034e63921216744874e618caa1adc17b847a9cbf1b0440189dd0f49397623c847501f219440038e5584aa2dba71cce231c71385e08c8e170aa6395272dcbbf0cdd396652986951199395e12a824d0b25395608c83a90e2a390401f8009000e03f412a847b0ca22dba71cce39122d394e37d86449ca310ec4764e4f8f5e25344cf87e70d8219a448a4e17874e0e8c280851d007e0f6470b8e41829a051423c4e178012001c4f980fd049a11ec32c8176984f044c07e411980b6)) (q (ReplayFast.packedGroup 6 0x1f7c3f587711612267c76188591246225c464824118c7327c49a4c07898211e409d84f6901b245c60382128eeb027c6ec4707878e20321a2c1ef05e30994116420d8406081428a81190a86154c2aa81c906221164178841908260e846e38e931c5e39ac3f087df177e26fc3b8899f125e083452e84b1068a10b426c84d7088e2164172821318c60e5a106ca5306221a9435183d51a86116407088590426043403988bd041a22aa178c3111d0e0e8c72c8597007e0f7c260815d0e7e079423c84f70872115c070876b06fe13b40438e1f1196244c474868f04fa0bc421187070ee9387e3338a790fc2230447587710d1e09f417843459a860c44043811f068a08742c985e51c3e38dc7414e1f9c3e01cc45e421394a61a8c35283d5091616c41098ad1116d2bae1e38e268e7f130439f47178da62bac23c4203840a046438b84c91022080a722cb6111d210f444742038992016c28e85150e5a11d432886590826105c36980530aa614c41d181770082080a38bc1190e2e104c25f8811097e19843be4bc5822a2f1238bc20502321c5c36284bf1c893af65b98b6e9c8b105c32886d315d6391423c4eb18cb22dcc73d47178e2e081274fc0971d11397e01e80f100aa07fa72cce8714ca0ecc00347178a2a154c3308e870746196c23d803f14e5060e38b8182997b29e40868a6c93032d3c5b7883492b70464362407392b619a200bc073002d08161028eb10a5b1bcc35743af94fe222a102c52d040a195420984170ed20ea41d383ab0e2a00fc02083b10b22165c6c183af09822602512c2d105490ebe07e8db707ee11e2102c63b040a130475a847707620ebc65e482187660f14760859303de3af21d9c591049e165a102c52d1cb23a7c25e82050c76150c51288210aea0ec41d9839b1d9200140038d811bc60d3472f4ec98a061824760859303de3af42164e9f8c7611d46bf87149cd3248c4624e598c7612fc75a847508ee0ec41d7871509e604ec6bf4e379cb21af270fce591809387676080549c2f23ac45d8a7f112136ae07b8052950316ac56e48218ac207242818a25195e0e9475a85911b1a00fc30481471d591b1636288118cc22042362c5030392208426486c514fa19842c9824b169d289628181c90ed20ea438a80410b2e32246db8d828a5b081429684130ed20ea41d383ab0e2a00fc1d884170826194432a8b590a86260425884bf098212f47478e1d1cf62dbc71b85e50d7a200c4ee87a51cd1260623c8cbd01f91df63698aeb08e914b610289810c763a7c2a18a810a5a380c6d584b1028e10e41d88427074a00fc539877d144934460c882a08efb387c2a18e691a22199c3f0877d1c2d34465ac85431a213b1e0d585409d3f3b1c1f28e9e9d8f2a0425f852c950315841d34981840a15d41d88981150218ec6d5c52d1c063adc2164aeb87ea1cb2540c5430ed20ea438a803f008211d423d8ebb191212c45758a730012066c7638e691b562a02763c9151ca228921bec2a5054e0dfc1be4981840a15d41d889810c7614b4701842d0992309a4c0c7690e2a2602762c15d18e53b0e4678917117a294c18b82f09d83141c6db85929d7f141c0f985969c6b03b407b8e350085081610289458ab2251275ec04303fe026402a4ebb88ea3adc23d4945995e17cc4a24e35985e014a6a1c2791a85081671a855904093ade0a38c26840b08144c483a6840b15641024e3b857606fa102c2051d6e18ec1d3855b0962150c71d88de9d7317fc1358e529c7739a45408e3b088e2dea734c8cb11fe241c48985a1157a31e271dca8116f61c2c5df4a819c7619a44c987e10efb27ac3be4993869a23323bec34d0ef9253648a8e691126253416389928efb2a04462420d84fa0d345a489230076083418d877c944b24545128e6895032a044634eb78ab23ad665783a507ca11d2102c2051c6b104c71a4eb382fe22ea758c4990ed13abe13586449d5b001407e463b891e1da2296c4751afe016c39642058232156433085fb195e0e941d386cd0da600fc0208d8d0c76132426380fd14e60024002820504ae14b432d4eab85aa0a8a754c4bd07f1282e50580569d4f0934123822c9d4b0b044594ea383ea165a74fc5610749046608c848f1d3d3a8645d8b1f11210de613f83789d3f04646b0cd610ed13a760a4875094e314543308555128618145384e9b8cb6295c141805292fb1bb44be4e99892a010a74ac8df117e05ec4564e7985a60a82730c7f70fe227744cf86670d7e245272ec12102460a9a147c05b051d379e05a88809bcb371c7044d618aa61eca1b8c37106e613e2650c8c111da05ec4574a1d943a10725d0c6e71ac12d8621f843b11091c7e297865a870b07cc0038507070916566e382a285ef09546f3428f80ba0d92128c2711cf1046608c8251051e0bdc28a8e570b2a39d41cf8b610826371452e81f505fe164c364c52f1419165617b85530b2a0534147825105ee145472b8e5d02321f6a2cac25105ee0a3c38f85531d0d0de668382a685ef0a3c2ca841306f21adc199833505ee328402143798d92165473a828f06f22e8472e8119068e150c6f283b10766157472fc7e50fde1a2400b80570962319c360880313ba199c334843f057628c43eb4de59cea2d8672e87da8d93165473a837904a2131c72643798b2a104c23a8379195d165614782510232) (q (ReplayFast.packedGroup 6 0xe8e3288c5885371b9c3674241884e15542a780f7082603141d88e8716620e8c1e783ad0872147420b865902da04642a18d1505362c3425e82fb060e079446d8e390826199c3f087df0fd626fc4cf885907f2242447288b5120a22844858cbd167e0904058893487f3199c42c87df133e104c22c842907f223ac3638917197a1afc59f8353091a1e8449043f98cce1f843dd83f911b110a62f28ea882a31bec4e540c5882e154c3ed816d084e104c2a983a307be3a1c2aa854f0a3a105c32c80f70232150c68a829b16622c3425e84f305f605440b283071c8a079421488a511d222e444782bd14fe023405a80c4885338e433387e1134a1eec70b83af885223941d788b48853392c1fc8c530bce23b453f889287f3167c2be42fb87f2196432a853107ee05dc17d84788537196432886550e2e0a6c5cc8db1156d109e20b85530fb603dc35b84130aa60e8c1ef8e870a9e147420b86590caa046468a829b16622c3425e847905f605dc2988ea8853719643288655105a0c3c0bb846f0a621b4a0d4c1fd061d05b607b811904fe0a6c0b683e5085236846838b7f06f105b614d841301ee09fc0d48677102e0ec4213867d0cea32bc152865b06da05b43ed481781ee0a6c20981a904fe10b404d855d1c521f6a33bc27f0a2a14741d0865b0cee34323ebc27f064a33520d4c29b082621cc1d880f7084e253475a84b1074a0f7c0208caf19120db421c827f040612f40d4855b0fae066c40b47d7897a3ae400341a98a8615d40d487ed0fae2b3c333494d8a3a0e841bc48738536104c216809b01ee046459488730ab232bc75a8c890fb612f4635826b000d21ce08c80f7053621cc209842d1652026c4a68caf0aea3ad464484bd0fb606a613f8505030e06a24a6c413085a2ca404d80a30e1609fc2a1839b1a0e010c18381f503e21f743f687d51cde1f5c00584b1097e10fc501894c9653026c051841304fe0e846838043060e2bf40fa81f101f239bc25f87e51c22153c005429b9ac20a6a0d4c00703522ada14dcb29074e157414d471781f2132438b46c58a0a016c02c80f909b2184c4b3830e85372ca41d48041007e03dc08c829b06da09fc3628325060e31ec02a820098f709fc192830706da05a429d4c6b84fe141400381af03ee095c187852f08de196a631c6e709e11b1607b811905360e9c2b0855907520f3c1b688730a861b142818d150fca16442cb87ed0fea1f4c3bf800b0fde10ec34485e503ca199c65e87e70fbe1fac584899f04822cfc6314b3181f2130423c482d85f607dc38b8e3f10592ca628e80f702320a6c1b68553074600fc29d4b0d8a3a14545454ab79cce001a54dc7e51cce378a545c65113023ac47474a1f8d123012416c4c9000d14ee13f83251902349214dc27f07b21c54683851d060e2bf41bc80fb0a7607d40f8829a8c7720b46fc40f781ee2a2c2098a1f0c76111440e855d195e3aea545c0f7143e386a532c45313dd20b60b6882c943f154407b4821854e0a8416d80a68f67196423d8c8914e5081632e86df166103de07b82050aa6123c3d9473f94a61a92363cb2911d503de29682050a9e03da1bec43f1105080e223870a8287001c74b40f7828603dc101837d04090e2e2cf861c86fb0df42aa85530742104c28e85150a861b1c465891502f622e454d838b0fda12f4140872d1d763a22363c8df0742104c20c84590d8e371c1c584b1097a084c39688031c763a42363cb591d2638bc27687d10fc21f9c2f389bf1612313c39f438b8742104c54d838b12fe194c14086c68717371c2098e8510422a2c1f6829b09e60a041c582a086fb15542a988db0aa62d642a1845911be0df425882131006200440289dd137e2c243d288d710ba23ac39f88e6842731e410988c686fb14742a983a307be00fc7438479184e3a0453980091d2a0df463582d308ad2086278841107da3a12406c4b1156d1f46464817b116d1cfe2cf8b871556179c30e861b021e0f4470a44ed918e05ec45a4143840a153c0a144d98ca232220a1c0f700b61cb410182050286104c64441438aaa016c396851d0aa60e8c1ef854309821cfc603847901c2050c644843916b2196422b84d91196241c4898915121a39ac2f382d3069a0a847308311170d136633387e10fbe1dc44cf88df09b231ec629817b1d15136616984ed0542021c1888a7916922302109c7b5119103de102854f01ed083626e839481ef080c102851d0a2a04642a1820d0aa615540e48a65074203dc10985430aaa07242a984130ca613647498e6b0fbe2efc4cf892f0fa2164c5a7824b1be11f463048d81143e378a26cc6531536295c6e889810f861fb43e985e5058a2c3449142138a860724209841908b2196c29785931d8207944068e931c5e39ac3f087df137e1dc44cf8e1f14ba12c41098c791b023b241a2882109b2049402142139a8621e446788bd1d860c5c3e881070425387e72f8043068a3ab2406ca9b0fb503de2a182050a2a080c1068555039204642a98a650742104c20c854308b2130452e8e3501ee179429780530cb63a6c7498e2f1cd61f843ef8bbf137e27b44cf8859101a31ee49188be901b233c45e880d18f61f42532ce870746299472c85910b2e3afc1e783df0bca09dc0f281270e7e13040ae843908ae11e41c780e105a6350c6508e931c5e39ac65e87e10fce) (ReplayFast.packedGroup 6 0x350423e4e8198ea0c5c6c04a8b8d1e2a2a738ca5d071a05146134e6f878211d2733c43b11d539860b184f69cbf0b741cb4e5b86c22cd402a4d7f9afe3962634c0051b0231d463487d5062e307a72cc41308ee309c218495b807a256a725c6530545390e0438a6a9c7f389c3f24e3b9a622cea71bc49908261acc3578331175a0f9c1ee8e339d760e32713c1f51395388604f881c9c3f1e8c35b4e1b8f76345a695c6f315751e9e1fe8d2a891b00c43d3848c952f0b0454b4e1783fa05da70ac6f10d6a0e640af89ac8e17112c3854e1182c636b2707c5bd1aad19de14286769c070a141864c29829a30a2126c24d0611354613585f91aa12b2623a8ac908f107b60f683069c0325b43d74df18ba60cf435a4deb9b6a0d5c1ca4dd18012029a0ecc2d1032207626e2c413085536fe6da8c7e9b6309cc16886fb1b8e0e42635c40d18d50cb6196819104fe0a823bec5070efa001c2fc8ec09b5b1bec4d94d0b85ba342a6abc3c51a292536143894d1aae0012060c27f0182010a233c65508ce3a8a59ac507050a2cd26b0cd150666357e1e28db49a930a1c4a64d259b42371268ec27f1a0e31fa675c0070fa933a60028c68997b102c1f54c7f86120c1c0798c7a98d716f40628c6a87ab0f542854c7b83ea010a635c5bd078a12441f5406d863e01b238fc41308861c7a43bc21b10ed319e24482fd0d4931662d9850a983b1bec517c165145d30662478cda970f05fc57c49458f761fca175c80105d625125bfcdeb11a12dc620680429663248c4644b2980b613045964b0d8912121c3894acf8a36170c6814ab788fe383a54dc2c111592a6616088ae92b7104c051895a95170c5c13d82ec94ff104c247820294e30b1444c4a1f864e087c183457b8f7615ea50ac4c71abd280e300864493970a1c68e495f942a1afa4adcda10861253607d895319861faa4a2c9bf170d21ce1938b990ced20b61698e00902f001463345739cae15ca3f5c4911d311e866a481988efb0f1c2fb859085e30d5c178471f891e10aa38bcafd061a0934100471588b6010a364c50b11a91b1e32c846919851b1627483948ceb0e541c8816505c9145614387da87b336d418543b18dda28da062c0c507ca123c72183a8874b0fdc309430384fe0c9416a82f9860e090c1c842f184d60e520e9c43d110505d63308ce882db2a644424119915e05fc44d40f7864e07b417840c582da031407b8303023205d4737895f1c5105d607b8119018a0c0c60c847b05f205b471483a482330c0c0b680c501ee04640ba8e6f03a60a146d64175983232241d2828517320c1c0fb8175000e0fdc62a43a598320db4675430381ee05b406283a5076211ec32f85030b2e0c0c32d43b18aba32ba1d2c55102d90cce1428b7083530a140d4421d8c061b9475741d388ea11dc1ec80f3008505b607b811903a60724411821d128a05b414281fd000e0bee07c830e82db074c10e8503018a03dc0b681190a860ccc1d283af05f615841d382890cb50e9628186530a5e1adc6df8591066a0f6402142fb875e0bea199c1d312b6087407b8503018a05b42a183330ac232bc75a836d0b2212c43f687d90fca1fbc2f282c1143d0cce0e9895b043a03dc28180c502da04642a1857507620ccc25885150ca614bc1d2859307b21c5423881f5008610b408f83088a2b12c428a83af850e196a199c9530fda1f6400587d30faa1fbc16583af106108760e98503018a03dc08c821d050a1b2459a421d83a603dc10e832b18fd087606281d301ee208c2818a710aaa153c0b681190a860ccc25883a507b211c433a865306120c3c10e8329008519d650682870a2b1fb400587e50fde2efc5208a1e874b0db42c887ed0fca1fbc2f28bbf143d0cce07b855312a61f6a0e9c0c5066603dc0e985591d6a32bc644854302da156c1b682fb074a01040d08674884f168446a42fb8fda1f643ea87d302fe0b2c49b41d38666031407b816d02321b1470180f901f60bec21386c70ac2074c75a425787ee15020e9c1ab0a0a0a1425e80070a2a07dc0e9871f04ad1b1e28282851c0603cc2ba839b008607c418382271c4219da213ce6f0962109a17dc6610efa131c17d8505000e18444c046c58666031407b816d07520e9c38a80410ac20db46448475034212c425f84270ceb12f4296c2850a2b141455b81af000d109e3f687d500161f7450187e48667031407b816d0a2a14742a785550aa614b470183a101f203ec07980430cea10a432d85330cee109c19986b68cef07c40bb44278852015c73784b1084d19d607d8abf050a1f6a296c5530aaa03dc06285150a9e14740b68e8706da322423a84bf0a5a10a425884bd084d10a632982850c4d109e71c85430cb614cc55b8a9b0fda002c3ee8bbf0bce3012062c413075603121fcc4170fb50eae2a88e1a85f71fb43ec87d5001639c43ee42419d66229a062c0f7018a0cac35b40c5818a104c1d4804102da0e9c2b081a10ab20ec438a83ab082e03dc08c854304820bec68a87ed0fea1f643ea87ef00161f4c21d8667075f16ac1d6cc1d0fc10bee20b86590ca219547318e391c66189c3628a8b05f6229447f88b9120e09e438042fb9cc60bec1d1c901114e292c45d42fb9c72104c32c8543097a13cc17d830702ca07947228e5b0fc226943dd83ae848304641d140c5882e03141d882410fb5)))) (q (q (ReplayFast.packedGroup 6 0x17647318e3911ba236446f8a191b6a150c35f8803100a2c645748b090c3618741fd825919f6058c02181f1045a05e473d88b3163e2222363c8bd163e224a234c28509221fac2348db51d090e9e1d38a0f1b6a3d1a1d3c6c70fd50d9e37c82850cbe14f4340867f02ce05bc227897b074e17647a4836706de08b418687eb01e6283c0214f498a7a059c79e88730fd63d42507c3c1141d3d1e1428307061207c40798473141e010a7a2ce2908513cce7a388e69c4f100c40c4429860639fc214896b9ebe0f1c3038eb31cfe1fac23a43038cbe0c0c2ab86f51c4e0a144b5800701f21a0429e816f061a0d9c1874e2786063d8c2ab865f1eb625cc79d43af83ea16fc2c94303875e389c37c8b5f1eaa15447a280070a5a0c0c0d08f329e8b0a14004805906b2184c7a24f33850a059c0b48c551eae0c1a73dcaf911ad389e1d7865f1eba0ebc32f89730c4d30d628583f88ce3286446c43f9986a240a1d7c65f075e00241fc80070c1226021fcc3af06b23c647a543af875e15741fc8670929b39ec0a14671875e157432f8dc31e3a1044338894d1e9220d24a6c9531c4e001401988228ce33c7401e8f5300b23ccc029894d027e0a1c056867108a613e21d7c65f1e7e197c7ad83af00a525ce07d897312a53d8e2ab865f18213d8617088269ebf0f1c7af4e29850a38a27afc60712f13a160f8830c92e73a144b94f5d882e189a7adc4171e753d66126894c9eaf09543094f558cbe3d327a9c27f12e13d4629e8b991b6a0fac1f885369e9f09e44594f4d8a7a14dc12986129e972cd430480069e9318240a14f478bce23927a2c65f18aa26040b782fa8853197c2144f438bce23627a0c5050fb53cfe29e8d330a6d3cf61fa8536885310a432d4f3b803214f279ccdbf1b8701042488dc29e6f029c18649cb9396093279ac8e719922232784cf0904993cce2608f189e630154504c28714113cbe20384bd0c8e09c41ba87eb09ed2bb65ae85da870f1bd413887eb09ee11d41c38aec9e5b1a243608a1315ed3cae329864f03f627a24e5c9cb050a0152794c229033d33be3288cef08ed3c9e13c88ac84cb09946f54f25898212f40a14ef185c2059477845158cb633e428a4f2382c60492790c4ff03ea2da42cb4f1f8a4a14841ee804292bf1a244af4b1b84f22c6a78ec7eb1b853c6e019830c8a4b149411485209e3303e46a481a900a53c5e37581d09e2b24442d589029e2700fc01e85e29e2321a449a4f0f90ca24d2786c3e90bbd3c2e15f8aee99f3140467c424d849a0c32646c28519193c2608f80ac8343089c0d04f078456258a2b9c2270ae52bb6328868093f32bb435f463393f21a9216fc35b0dc20cac698849d05be18ca707c279179135ae13f850703fa3c1c6b585f7000e03e41868e0f1a0d3c1e2fc81fb1ad53c1643b819b044e272a4b1c5e31dc6258a781c5cd16a13c0601f803d0bbd3bfe01e819712711f961b687e49dfb09fc6838d0d0546065c04e80429df7149c06285229df3330c1004e5b84f21c9201cce5b050e03ec01c4ef784f2316a77ac6c10d7a0d1c2f28b349de709e469f44df84d617e426f83991b8e31ac5bb4ef188a60142777c68f0d2a245a570c6fb04d616e42fc86408ad3113c2b48ae080bf0b8422a805e8dbb19741ae86dc9d3f001474f46dd8dba180c3664e9f800e1fd26cec26d032634da603c1d50e3928de6038a3694c311440ad84f4943b0e7402140bb88a2103c05d42eb8b3e0baa3e7ccb3143901f6349807c87df1bac1f74429850e10a2319c6330f9d290e19c8a4294ab0a0c74f43418dde0d0451d8a608fff1bcc3ff8a5512dd33ce302865d0dbe1b2c28184c30d9a05344f98c5485d71a641754a1d8d1e33ca4a6c0fb12990fbe22283ee8853195c21442f986ae0be238bc27f0e2d21ce14288728d5b10ec50e46338d5a18ca6a8c0411b39290e01e8a42997709fc65d44df89be3542761c4c11d850c0e1ab83029d3f00fc74f44638d1a118a6acc6fb1ab12fa613d8be89c43111c7104e5b8c1a396a668c4c519a1076613681d884a3174c1284d6d89fa35b26c6c4131b1935d63308d749673141c59c4df18de237c2745c6e51d15371624c8dc49baf0a046eb4c0d89fa303218ac6f3062935de13f8d76806708ac0194d3785ba34da4bdc65512f53bb61ee85dc9a0b063c6824eeb87ca1482774c007000a113c3ed4ee7831e25ea5fbc3b3167a165a3b0c6f908a62fda089c27d062e0afc3b040a780ea044c0534c3387d20f843244c079576124c619896f12c20f8c6038ac881571d4400280aa9b2b1be4229816505c2365402d80509dcb267c7344ee387d2178a58bc2d5162d39a673489029543001c5504ee1817e0212675c00519d53b7e0b380188a7f27ac4df853e9dbb1fdc57b4edb869a230276cc05b007e12441e08ac89daf104c24c8b429dab10346e342bd857a22e2769c0b505860ad2768c35d06be205a767c1970a4d3b361fa83ca9d97252c4454ec98842230275cc1e51d7133463738cd09d872da42c1849501da11e275fc58d02ed3ae607082f29d6b21546734eb3878e203a758c0511d5f04fc0a480dc99cb00140038ce50fa93ab616881870551165616885949d330cdc6884e9786ba0d7c69d4e9584da0e3a749c27d151d0bbe34782ee9d2300fc1f48ac89d17180c1ae86d09d0b0f6c23e4d4188ee) (q (ReplayFast.packedGroup 6 0x2b4a66fc7e1139130ee2aa8c3a825f04bc1794abb95761b9c16f4abb9576350466f881695771b9c16f8aba96b312fc00381fe957700e46a086611b2a12fc3738abb0d3a1b2c2fd8d7116b210ec6688d81000a001c13e800b03fe2cec6208655058a33ac79f855519d136566688e9e9aff0c9429d8d49060d35c637384bf0cc230ae1ad86ce8fbb001400387dc9687096c5d34a358b5e28d2596c48708392ca621d88e495771b9c55d84bf0cc20b7c74b86ce95772ca42498d41097e0b7c6b88005157630ac23c896116592ca625f8b430d9e124c0a28e4112c22ca26b8c4bf1ae1350625f86e70c23198430886ca9687194425f8493168534f63278efa9863056472f4b27986223624bdcb270cd9208672e882083ff00146a08d3d000a25ec1e540fd878e193c3288eb30b3203f400481fe961b32cc58687ce82df05bc0d84d75858222da67dc2c119f535c636d835b06561b3c3588653143e24f46984d498436080267dc27915212cde2a28b3699c313f43308005000e3cec2a9814297a7152c44c491b8a0a246a41acec710692bee524890d15f623f2524ca4917a6229266bc8d918c7318c46d4ccf89fa35c2631c54511a9315649c8193008528a62a88a288fb7001400387dd0d161e4457287db131633aa306c7910c1a050a60ac08714f12dbe0d1804e967709f45484b37903e199a593c543009d28a627e8f3e810313f42a04039810200e425f86e31831282e3308a16941309c43204927880a0ef240ec1ad00420772306c5fb0ab2013a295c851187a213201cc4bf010226c4221803900ea207201cca09097e26c40408cbf0a56104c24789270072282c73a8810807301643068a2900712bee2a488a2957f229c2d588a294cf00cc6cd40fd80b60f1c69e403980b200e407e4a29807e00f42f18e1c942b15b46dc4a0f85820b1c43f4a0b8f2229f2504c0810826123c25f844308ea2824396840318c5282638f808093470a0c15141cd85ba07324bdc03f00a603f24b9c18f19c1149627e85530a4925ae27e8abe929b243c45b8317119121ee11585dc90c722dc2a288b28fb3141402a476988ea11dc1e280ed13ca38d237bc19718491bd6223886284df09bc0c881e2860714040c6852283ef028415440818826020424784bf1362249c40881451c9902063308413097e02040fb8303091e14ac14d84748da728a429e429b89fa3cf439685211e023c7a0fbc4bf03ee1984209848f08ea32bc738829a8a33243c2a28900814b14140294081891e029428a8661082613f432d84bf03ee11d423b80811ce23964369805302d63b341ee85268a2b146406240a5897e0294181c661164d029624780a5097e07dc20984770a2a1b9c181452b8db23b5a181c5750cc20b7c36586cf0a56051400283028a2b01646bf41f78cc207dc2fd84bf14cd07de330841303ee13f428a41f783ee02942ba84bf091e26c44a980f91e820c0e33087db060606ac6d741f7897e07dc209848f136211d44a980f90286198479e850500ad1b8648388ff0b42244a33ec549113114fe0d6804e8993015c6d144c7878e282a000c0011b89112620984991c6e1acc0008c1508610296370846f0dba0b7c3c88a7d01490b7e26389f4814b1b8436e8ccf05be1324237887b0cba104c0028791000e305c69d8ce90fba002c05a82c3089220d43668bc3009e195c1a3835b19d617642a18d81018a268c13e80a50fb20acc33e853f0ecd11260028007089208b479d44498a5619fc22481428dbb0d740ba42df8dc20b7c59d40a590f62c5c05244c988de1b8432e8a15166e1b740a1446f8dc213241af8bca88d3182466b442991822b5444043a78b36148473143878c12166200cc01900aa3cec02785030c250816056835b04090c0e003861116dd093e16d882683ef0d846ba40ad815a07dc2828503049e03e40a68302849f093c2ab80ad0cbe1bd433f844f070e3c92127c1f709fa141432b8655015a12f437c8b5f049e15740138ef1017e3d0407d8f05000a02143e68f08874b25841b6424f83ee140c28280ad097a093c4f98f57009d093e1278da3009e01541258a08849f0e941278f3083ef02b426081f686070164029828706cd07de32f80ad03ee155c37b83ab070e001c18143878bfe09ac5228b7709ba37aa0fbc0ad098207da12bc68915f61af20fbc0ad04ae11bc32c865f097a11a40fb855d1299095e1c38a4f015a10a42a883a704ae3d7c0034257815a0e1c52784290aa20e9c2ae8143149e15441d3855f0cbe095a214c65f085111a625e8f3e870f02b432f83870cb2105c2378627097a07da1c3ce29070d095e0d88256870f02b432f84bd1d1e0d5c3138387141110a679f83ab87ee14da0fbc65f000e07dc72a830e874f208c30481fb0b3211c478389ca870f092c1278c5486cf3be418743038982001479d42458492091429c40c18496093c29c40ad8cbe030432a85050a0602b42ab86f50cfe113c181897300aa014c0a1430380ae17f47978d48815b030428184fd0a0a195c32a86f916be02b44b9805500a6184c6d1822d8aba050a056c05b00ae03ec4a98f05092a1da43e68e27004e36540568ee08183197c18180c10aae1bd42fe84071e7a0e1c32340c1860625ac02d8f1708523d1437c8b5f06ce15442ae83ab0bb2009c1d383471de211a4507822d0f9a05a40c580c0845b) (ReplayFast.packedGroup 6 0x29f42aa87dd0fb639dc3ea810f0906348410881828773006440b80ab000e00143c88179032a1f5469087d2876f0edc2b88142876f09cc14e8de30f221b9c0038005002a07840ee82d10286103c1dc86490a3e3ca21d4c2730ae22d5a14ec007000a0a743f7826102861ae43c883bb0ac2013c3d6893f0c250a760a186b90032205c0558007000a00543c8868918021f7c4cf829d0776158402787ad0bca1af425884b9076e184c13986fb081e209460c864907ce0ea21dbc007000a1f5400c8817015630043ef899f0fce2c24344877f0f2220dc21e800b19ca2b9430d861d07a20ff467a892a853b050c14e856d0032205c0558c010fbe267c3f089ed0d121ae400380050f222e7c25987ad197e1fd41db82730c26013a14ec4ff028615b400c8817015630043ef899f0d12001c00287910776386c14e853d0f5a1794328893b0d7a248c1a384b11e721f0a21ec55b10510eee3498019102e02ac60087e10fbe267c50882ad838e0ab440a43b7800e001400a879103c2077415d82d105ba05e463a8c1704f22bba06dc6791b89006677480190cba2c5c63a89bd0abe036a127c81509662fea06dc0db19d100660a18007000a093c32f855d0031036e13c8007000a197c51487d5049e002c3c8803914fa2f8c06d87dc85c712c463c424f800e001400a8143089e0eda035c4a300d502ae05587ed154102ae055814281b71a5c38040ab8c2a036c00380050156093c171867b1c490b8e06d843917bd093e32f80da8157036c41580db0872001c00280150fea10f40a18c1705c6093c05542e381b6050c2ae80db000e00143fa843d182e0b8c00a84390286383c69c43b78ade333206dc3bb0ca2001c00287ed0016205c3178439002a1d4421d843f0fea305c2098be3084a0edc6f184b314821a4c35e880313ba19a415d82c101b6028463a4425813e058406b43b78872205c00380050fda0eec21d87f5087e305c00a81430e16104c32c862f0ea203fc0218425076e28c469d8a331446035a519c087014231d4160827900e60c44740835b061128c654684a3045621aa212c007000a002c00a87510f220e7c21287d501b60aec62e87d394fa1f72385c40914a10eee40b87d3000e00143f6800b0c5e10e400a8751028610ec21f87f5182e1c2c63a8669146605943f08ce9187227ac4f68087146209e41dd829502fe154c675470b800e00143858a7f014211fc2518be3085e34ec346839f16061f52518c39f15e61f523e9c007000a28c43e98a338872001c00280150ea210fc5198c1694630aec21c8007000a00543a882cf1462305a3f6c4391c3918be2a18439000e001400a8791009e30243f6865f0cfe389c31783bd0285389e32f8543000a001c33f8e258dbe0062604c005000e10e42a180150286387421d83bb00161fd42a2839f19d5300633586670a860aec0038005002a1e4416287d31802077c0058c09058231d270ec007000a00540a1840f0ab20ef25cfc791173e1af270dc553009d0ab6156879c906f001c0028545106e2a826b4c64f0b8a35a26d1cda313910f7e1ef83e509ed2dd62508b749c1f197c27e8bc31b23364429e4dfd8ca6193c1688d9899bb194c32880a319b937ce37886b08d87200c3614b818df22e024e1c9c30cd1326e2a4866d12ba2be2196c2d106591f6664d8edc899314dc052c505014a1f64264498d8cbe155c4c64aff95fe245a522c8ef11ee16844784245848a2912182c32f060937ae348869311e137961428e849a2334440214dc58d66172451d4d9b87f239a269bcf3d079528766ce8a1c9a1b108c4764b51808627345a840b980420b746ca8273180234dc3c881590172089c0cfc6fb073102e601082d704e60b746008d370356067c0218edf05ba024405c419f8082102c0cf839d07710b5e22882d687ff024c6cd42d787fe34340e6815900420b7406d80a10ac20b5c69c43ff9b8a00842b083bd07fe010c0c8826d1a6d366e6cd84d29b8b0b7404e8db982be1ff26d7c1d90085368e56d8be09b37061c140833b1c49343622882dd004215846ff80171a1936560d6826703c136066f2839d0f1d343616e80210ffa0ef41dd815f07be33ce6e38df300852eb616e81651bf92e7e2f2804e817302e40ac8b9e851b27ac57c89bf153a0a343ce4b5989fa154c2904abd8d5e0f8c27d4abb87e20fdc27c474f894e2eb2308c27f054634340518229008511be32f8080845b230c56e88b082e305c432986570a7907463778cda8257074409587ff122504ae0e8812b0ffe243a095c1d1096200e425e84c102561ffc48b890911d6399c3da899f10061f7c3cb86670cd62b542a582c11122229c16b88ba825732fc30888dc825304ac09482b283a307444838039122a24342f388ff0d2212c43da8e1b10010746258803903a239b448b41d18072124c3798a050c220744488890511ce22dc3488cfa83a3184424986f3140a12c43a781d111f6238c752846f0f69074630886f30a8a08b473287df133e0744109474f807239ca308c6f3092638ea25fc2ad151d0b5e27e855505ae36643298f3e88df1d3c40142df8f6a1a44707422d8b3a2af43da40399576197425f86df0d9600e416f861119e608142378b591a661954116853c9ae309f452f483f8b7e20fc3204ad3844a08ac1ca4abb95761b9c25f8ad29a83065c2914ad38cc2))) (q (ReplayFast.packedGroup 6 0xe62546c33b05a21bcc5468283145a0a8404b822900862bce1f48a04951b0cec5468aa19d5a014a546c6f300ae377c5024a7d858e224a528c41700a52936141805294830b1c4464a3395aa2222518c54511e528a667b88390cd5255e27e8d988c4f224c47682c7016a368a156c65705020a0c313405785a2015c14483e707d2255c156833b13a7015415049438de605746ad8392906f179c48642ad80ae0a241f383e912ae1e3c1ee82d10b36274c188832500a606ac0c38505054a2b9c0bb8a230bb2161441b8d79085610e44a18ebb055a15840274a238ab609cc0ed49578136105421842ad9b12255c66b86670fc21f7c4df899f14221a8c47b82ad122d274e02b82d105462646150809b00ab061c029c05300a90a261688b851b8e344202bc6570ca60a041418f3b0aaa156c14182810ca6196432b82890bb23a6c02ac05700aa0012144c28305020a224abc915111e23d446584b312ae31e24c7cb1d096632724c0c37d0ccd251e2c18536928b0f9c218492b828a0e3a41bc6510a8120ae3298c10904317cc410482587ae1642410c5bd081a190a40fc0ed08f51f7637d87dc902f1f843fac481128d1fbe24088ec8fbb09cc3ee47ed8b7a103431f47dd8ab617cc323840f11bd1f6e498866c8fab36d41ac83948fa7059422881cc8f8723b424088f88f5b17fc2fe80048eff13dc27a840f08ad1dee379896f07251d462818c568e3f1b9c36e470b91c6151447346c3843209d233dc9ab18f119e605180428307114401081828c5f059c0d8460d8e4a179425886c28adf35943ef453b838e263c40a452f9b4238ca269c6bd047e1b0224cc2dd13a50cd65c889cd09520cd43594471887e19aa21ec4ff0b820f2e3578521077b0f9450d43bb8d6612a45b343b98b2e164c1fa83c885b30f9c21540758dd601d20a1c2a310ee3cda03ac3310d6601d40a1803901571264056407586621ac435983e9015609fc00482d916ce010c65d80751aa10b6601e812105b1050e19886b10d660fa4055827f165e087c5268043104204840b482d8815709fc19886b10d6626444e685d7022e39740c78716801723542ce88d6800b0014675814319c2378a002c007000a1e440a18de314fa1f74197800b0772006440b83bb0156207c336432f828618346f1421b8a922e1a100c5a9063a2bda0ffc4870b4e2c720a1c1430032205c05583bd1a76300434485b6828707fc00c881701560ef469d8c010fbe267c3448015000e00143c88c751aee050c35f86c10bca12c402781c70f5a08043ee821b18ee2d3a10dc3250c9e194478e8dc3079600f41d78d69101e34742c9830d0aea11ac11487290a76110c68042018032205c05583bd1a7630043ef899f0d12050c36086bf0bca12e400380050f22013c2a181ff05ce1f844df89eb002a33a43bf800f1b9a2a843bc854f0faa2a745378af9021e05f4190414383fe31d41928d770032205c05583bd1a7630043ef899f0fc21a2435c8007000a0d1c10d85e50d7a12c40a1864f0ca214bc1838c7d0f5a0f2c3ee861304023bfc19743cb83ea3c720a1c3bd1a761a2400c8817015630043ef899f0436179435e84b1000a31d4003834706aa0d4c0ff83251aee0b9c3f38b090fc226fc35c801519d21dfc3c881430a0617cc29e8925060e002c2a181f5193e24843bd83cb064224cc2d78af68797006440b80ab18021f844df89a5000e001408080ff1a4a319c3fa41438bca001c00a86130796050c67e43cb8fba006440b80ab18021f84003800509fa0cbe4a287d48437001463a8007068e07fc1928d7705ce006440b80ab077a34ec60087e1137e27ac3bf8791009e150c10d8b4f1bee31dc28187d5060e080454e8a6f040e043c1ea8ce68437001c0028791009e31d41a381ff064a35dc00c8817015630043ef8a11002a193c3288925060e10f41978201176a03cc02082190436031469e8d7f07961c7c247842b0aea393c23a443d800a1e440278d7718ea005400c80ab03ea10f45f180ff102a00fc05a882d182d10f60fa8f1d1a3a03cc2388c6b0b222da41f3857510ee1c7c29d41ff800e00143e1834d000a001c3e18019102e02ac1de8d3b18021f7c497899f0fc226fc344801519d21dfc3c886bf0d821794258804f096612e43d6843d18ea134c4c0865103fe15dc162827d1762252c5d38a63182e2c3453f87f489a7001c32a850303fd10f600280070f86006440b83bd1a760054145817b0a9e31a21dec005000e134c63a801519d20ef43ea817f0032205c2a480ab1705040e14a82910216085408143bd877a0c543ee43bd877a00546748019102e02ac002800709a631d460187df133e29ec1a687c3065610f43ff8cea887b00546748019102e02ac002800709a631d460187e113d6292c5e6859b1be62a821dec7910bca013c13087dd0bce2a840a1c55902850eee00a8ce900320b1440b43b78aaa2d021b3c6971881036e06d8b90865f001c0028c751aee0d9c07f803d065e2e5214ec4b301c9060e20785710779005600c88170156001c002829d1bc60edc005801518ea09e4160818315260ee600c88170f22150c2a28ceb09fa198429e418380722f8c00380050d1a1a5c3f782610fb90056003800500161e4400a828b09a60b4469d83b903be006440b80ab000e00140058c010fc226fc01c8be30d1a06cc3bf87910cc2) (q (ReplayFast.packedGroup 6 0x3884575805301e2026423d89b1071a35ec28a8f3f16a6194c042409780a617143f5841715d62da40788477003200e423d85830b8216e40b985c30b3613fc04b8543190e146c0b8816114aa39aa0b0c039096203c433487e10fbe26fc4cf8a1114aa38bc6508a530d462b54188828302c20712141cb4d0c4d05c62dc803902e60aec0b88bbf1cd505c61418ace812f03c43f5841708ee1304002803909623cfc3298171012e021441680be82e3013c0d68e6b19422efc21d89c91b461f8405789a51922021200cc5c50fd62da427f8019082e03c423b8aeb0982197c2a88f3e8033014c237817316d213fc076865f0aa205c432d84730032181c6e0853c88df17143f584ff08de19442a88b2708f2160c2644b27898212f423680198032131e6db838688df17143f5847b15d635ec2c18005035e11ba0b9c4c7098212f45b480f3000a170c6da817295bf0a1c1844a8583521cec4bc495388fe282a1b6c36d00a5131e5b480f3098e2e7c2e18db4898f2da4079828712a6131c02980330242105c7ac44c79cfe131a51bc47d01f703ec0294a0b88762b7a143c285050d28160b2845109e528065be8004934f152454940d186760344358497d8c0a282a4b0c2471bb5206602b8c3a8ddb243c3468d85007223ca36ac6f9164d19763e8891088a709e4622444d86b60e4a1eeca0105210ec60a68f3e874b269c542409b8136014a0d0c7ad009d02b617589228007124c00140a588a62f72001c003082e0e9401c80ad07621bb43598a05062225bc4b083e707c611ec0708b5f1032237c6a188bf01561c943b98b488007048c1d2865f007202b400180a512fa0ec43768b5f168e1acc50287b30342014c1ee855d146e3af479243dd82460e9432f80a5000600e405683b10dda1acc4b783dd1e99112648588bd1222240c38088a887bb016c1d58e90814b141402940039872048c32f83dd014a15442ee822b0005029676680a51a6d0e9678b86eb1689025604a80528157197401c8e471e2e38e2000c0390156081400086b3089a36cc1d284488cbb088c69d8a590daa197469e8175098534f61118d3b14b21b5432e836186c2130a52ccb3314b2242269dcdeb12161a5c47c43358dd60cd252cc69711ed286e2808df487df048c22283ef0d05246e253896e8dd33b6c47641238aae048a33fc33f13590dee04280528247048c4d686e906f628e22b1c4151236014a1bdc1230ba616ec1bd89b889c30d7c1ca43cb919e09ec45e42239b7a231c34d88f08247197c37486af0d62048c33f84a70086088c270864886f71ba42b185cb14360f2c327868106f61ac21e5c5cb0ac61ba41e543bd877a1aba50dc5cb0ac61ba43248d3b14b2286a69dc5cb0ac61ba4324864f0cfe1384357419f82ca067a69cc5651e0534961128a3a9a3b09ac1ae83969a23190c1c1863e99fb22842d0889e98030fa40198c0099d7059437882d3067626cc1cc8a4304e226b451d8ce099d3059422884fa99cb364429b40ef81de014a670c33b0de61ad2562c78507f91e2e05a82c3158a1e2c5fa4ccd8a023b9a049c09300a532fe5eb88de95b313f456c4c9d947621aa63bc82d149b0a045264c6f812631ba4e5c09700a5130e26189ca98eb157446849bb8df226ea637c18f00a531ae15482a100ee0a040294c6987260e641238274939713140024173939609340b982868bf330dc1fa8592850f0a1c029453180123b7c29885228bef17dc2fc800498af35ec6444c398dd61aba5d1c27f06191db613e876d174506fe0df87f69857164c2cc83dd079130660a68004982f027c091842c8cbb19746154c098c1e0012600c309143e045c0214bfb8132014a5f1c2791e15254e4a9805297bf13f451f852307ce340a5cfc1fd1c052e5637d8e60942b10540298655073e28525c2c43f11190df61be88da965f39145978b85082a014c0c788db0aa631ba5c2cb2f1c8a10e452388da965f2cbc2a9837c9707363c6ee4b2f9c8a10e45978a4706f92dfe2918521032e2d3e1d080429663028c252842c965f1054029837d031e31ba58bc8930bce222a579c88d0882239a4abc55512ad271632c89c495432dfc46d4a31966224424e9ca3111dd251e28189468abf1a8448b411d823a157c3b0411d80aa0c94188805705ae034408e8b690b36274c5508e8d11b52a8646e859b0072294c35187f713ba219c46d49d3864a0c4416b89d311b6219c3f089bf11ba210c35149d385ae236c41ac2d71d1916160a5805087ff335c53c405587fe024c28182d10b0a181c02a458587fe024c28182d10b0a015602a88350ca60a822c2c3ff01260b443048585000a2a8432989d29543024c2818b171542196474d4aa180a606ac0bb4a8d86b20c1a4d1c6070db7182400243ff85a2268c55042ad86b2001208ec03f007a0ce404e8e090bc5034619d8a8d023a03442e387a30b9202744168ead1499047619d82d104e61bc44d689b3023a3852068c2d10676034436d83ff0546392c15643ff951a015c04e83fe90cf335c33340d1951a034419d886707d207640908e09168d0766021826d1a150346546833b05a22bcc2aa8b47165e09fc50283e919e6010c1368399072203440ac828f13e60762597c2d1151a0cec51682a1162f024c02a4af3951a2c5c114819515e6177258bc33b05a20aa404e8a0507d2010c13681e301a2) (ReplayFast.packedGroup 6 0x63c0ca88a9059e024c4494b8182420aec01c8bf90542195c77d8007139a176c78682c5058e22a4449855517012fe601984fd1df52fa616288a89703367446f495181f225424a4c94918051b7622586dc96d70d5c1d983c51b7d2c6e3338b0b933a189252ec48f01f2130452e442f812a10ba113c5070771047e113811f008528ce05a853a939f273c5194a198b562c4a48ec5b3123a31620e2cd89040a00620d7c1af0389284e5098d6e93a323c424088e492e313fc14f89cb16d2148a1dfc409073a0efa2fcc5f90b2d253652889708ebb105c7518da08ad702844e84145828a002202ec05d00b2132a263c481098d15a637c856a89db111458544498df232fa170c2e102ea197c6bb80ab0df226ec629827911be2e042b4844885c30b8422a890f12c219c222acd7f1e660b840e286b908aa314c48284ed040a055c6bc44ed838a0afc13c808d0d3a1f944a68e7d16360d343ae8b6a88ab197c6bb89ba889f197c40f42e18cbe35dc22a868505c2113a22ac44f08aa19c2227cd770cbe26ec6bf8f330bce1ae458b8d7b1212197c629808d089e120447882050fca13b47318cf117d20b2445044ed8df215ac276444f8d72314c50c8d7f1e66179c58b8d7b121202ac37c844f17f2398c1fc86a102fe1fdc3ae8be2889f113c3384a198bce22845c08a189aff197c6bb881e9afb141404d4d7b8bce258446b4d7991e6179c478400b91b2226446a800b08a622b26bbc55d11ae05d42ae8f431aed27be22289ee9aef157446f491d923a2c726aec6eb01b52c6e18b8b1a9ab717cc2c94d5193960dea69bc5090fba2de268bc955049a11dc23d83f30009255607c8954907b1a442f38d168dbb0b4c41e451b8cc21b9c36e851a93a334dc0cb89d1149a0a8a69bca4d05491b6e0d48b351ebe03e436d4cfd81f611ea66dc501013532760c981dc99230cf464e46cb84aa3a721b0c6cd06c21b2a4fac6cb0e3e130a36fc15d000905d636f817506ba130c1af89f50009323e5fe805d00b23cfa5fecbfd0a7931160ae8393072e0cdc13a41758dbe05d25e5c887011a23820bac17509862f2a5eecc85085d2df637d827316f92ece6c78cda96fb103c6ae4aff890a2eca522cd8f0de9280e00284071405109e34e8427191e1b8251ec80118f9109e51e84270b361bec522827319221922522c69d084e35dc67e8a3d0bf62bfc7118a4516fa19ac21c8d3708762f72522c15d147a1bec2f281271aa2166c34e87e10fbe26944df899f12461af449d8d5b09620d4c31884f709f2192423f843904e21a946c787eb17ba291420d810b188918c60ae86fb0c6210343ea4cfd884e28f42cd86fb19fa18fa643c4c5190d35de2138a3d0b36315a213ca3d0ab2109a6b2c48114d9356e46385a1118935462d985a711f534f64d08c7c94071b945014d378b3628f462b815d0df633f432484fb04e2363a67eca3d1923103c2134c578df61eb4409c81318ad323e51e8d45084d321e1af8de098af1eb4002826b0c8131360c38a22988b2eac47d85b51e212eae2d485a11e1d2df65d58cfd16fa0b143704c3988a231ca038c4b900e12df65d58b7d1cc6017c2134bdd91ca16844714427884e235a5d5c8a716fa398c16286e100be23725becb7d114e0b0c4484b7d99fa0b0c44585a111112d3637d8dc707260e440b18b4784e2010a5a2c4c30da12c9e13e82c5134d2b3e2ac84050c7d2ace37285fb06b62592270c15d09c1295e705821d09850a763f0879b053901ae377806a825b04b40a94a558cce27040364a4f858209e401d49f184f20b0418f8bab138526f62ad8d628933059437d849893630ff4312497d9a8631024b0c6eb17ad219e22289f0908b28546be481f888a26f21f7c6eb07dd1cbe52b809a8333059c0cc40c788461cbc06347e598e222fa297c7e504c2088e29782228fcb233400c803910851b562b0897c802b09cc2078571075219242dd85cb0ba626b44dc8b9502c60fdc614839504aa0052367c48901162aba2e0c48714150bf617e8da88a5f00e4723451b89861b3a28ac09b086113660cb839d1059132622380950859131e55587f1133e206a237c0ff0cb5105e01c87e4882b00e471f438d882614ba182c66310cd0a0e13e8c8e81fb0a0407e41d1894607420fcc27f060903a601c8e508007293c001405381d2014a07ac0f500a50246048805280ef01dc02940838106014a03cc07900a503fe20a80528013002407f411b916205ec4614111823604445cf41c58daa22320d7c8e702ae23ca0b8c2870cb5055e2408012817b03bc184404d809a02f207ec18f02ed03c6422805281a70e644b08392813311a450040978fd6315a042c0f100a5020668289cb054500667778a531199001e27f8085000e0f1c2c58583012e001c2c183c70132021400c85c50fd605cc01c8b690b8617042dc859b09fe03b40ab84c11af6194432c8081034606ac6e785370a86154c20884f30872115c4168e2f1cd6350c5298667177e1f7c0e7892f0622049415880d31565001e04285c50fd605cc27f8171035e16646268007097a03f42a04007800e136404041af810a181c761800682e307e41c34099810a17143f58b6909fe104c5758099103e05862638006813317143f5841315d6021427f8d7b0b16160c04bc007035e020402786530a3605da042c5c50fd62da427f80970826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a6224891517f6024447682391125025e062811d05f60bd404b81ef03222fdc1e28dc701d107be17d811d012e294438380c505a2161c6f183b3078a371c15483451396010a0aac7dd0189025e062811d05f60bd43ee8187149a025c0aa81ee812f061c52682d10892245426084df1bea0cdc4768097138a3bec51282d7010e10ec1ff44df830e29da0f7cec116e6378a0aaca4d078e2bac25e84790caa3b646138bf71d11031608e82fb0892245417a88cf11520314488854b082e22f45268503039205543048005024e07bc26f80970b0e062c0bb85350cb5137e2f28449122a152c20b88bd10f2104c52888ed0f4a1f843f389bf16122c341c685ab120614c407e438d968618720f7c0c5023a07240aa8609000a130428182f5119e244417d858d167a11d477d838d1205055608e81c90a06112448a82f5119e22a406289110a96105c45e82fb0b22164c1e28dc702aa194426f85871bc607bc07445879b56130423b44df985e025c6db41558a06164c526865b12ce2942074c0431396137a062c8a9023a0bd44678449122a140c2f98593018a22f440584170a86148c5bc40c58a0604742f9859303920bec0628c2f03de294400284c10ed10316281811d0be616441e2859305f6112448a8e0d018a055407489cb0a862de40b4852282ab17cc2818e0d0b220f146e381550efa137e0428f22818b256c05180c518ae05560218dc701da055409240e9889224540748c1511d911a627f8d40882f2f04165883a85f7123c17d4415949a0a2217dc9531206112448a8469025e34dc23f88ed01d21124536891483d30b4c0cf40e9889203a448a412f92a6240c23f8449122a2444572848f1ca104762348449122a166c0038903023a11fc35087f713ba04bc4888545091e1e94476412f892a279208ec00712060bd44678449122a047409788bd062e307c3ee88a8825f001c4818449122a047469b85bf0b7a27942cd82f5119e15dc22c81e90cb2104c416812f0df6058c3bf84c1097a00120f4c11d13ca001c4818449122a34dc2df859b05ea233c2bb845905f610541e3812f012e378a097c33908922454135812f0cd20aec37d8764825f09ac11788ed0672040423488790fc21f7c4df8771125e1a84351848706321c6c38c86fb02c61d3439a83951aee07a41a3827d025e0aca20ac11d05f6112448a8c8908ea12c437d8aeb000a137c169862685f7001c4818449122a34dc4f2859b01462d8c216411d800e240c17a88cf0d3a244417d811d071a2bac23d847712c60f142c58587096213041148a4d000a105468f8d470135105652682290892245431382d31a050e3613e8449122a1514234838c823b0bd4467827d08922454003890312221514234811d071b104c61688ec823b0bd417d8449122a001c34e84150bc6025c01f83c51d220f9c613876b09620e3431382d302ca04746ee441585ea233c13e82fb0892245400389031222151423484150576322a20ac225066e364c613815d12550bee2248915000e240c488854505ea233c45e8bc10fc22bd217ac287082a0bd432a85070b0e162407d8f1b08f50bd617a81fb06ae18244f442f5882a0bec52882f5180236fc1e28cfc85eb0bec5288415000e240c2cd84690d3a112448a83591bc60f1c303880f0b320bd41808d171be611fc6d080e91a6e28842af42fb83fa36341ac82fa882b105414285071ac234545b58359078e378a20ac41514a21fac14380fb082e357c68b44698d3a294c7118d8914ba11a4143858f1a2a105c20a87ea88d31a745298e2314ba3624496846911da112448a859b000e279448189110a8a362c142850703fa10ec561817902ee380c49486071a65380e1998df99ebe27ca6c6cf5f1bc5362e34e8d891c46001c5298a5d13ca362c6c6832701f6258a6c6c69d1b163624711800714a629744f28d8c9be7001c4b181f50619363614380fb061a087c4b14a5d9b1212540798329173e362c6f94415864e1052496c4c106b23c622c7c3c50b1e36d40218b6b12a20e1420a475d85a21ca2234c8df14a6388c34e8d890eba166c224891508d222a452e890316f2292c45e87d711260b3c496475d8eba141c07d858f082e36346d08db50829163e28380fb0cae163c1e28db506191d761438b6b0eba0f141e38db512a200123aecd150eb9297627f80070aa627f2234c69d1b12104c7118a53091e29745758de306ae37e4281856108d137e632989e11b7d37de136804293c3110c32889e093bf010c6c789de882f345420b4df5882611d452683c5051137ce1438d169bc3245441889108eeb176c2e787749bbf110c6394ddd81aa036422880268e4305940cf84070e42191c39180330c51373e27f8efa9b871b9c6e1460f8cc21b9c28d89f50c1e3b426e2c6e70cc2370e30289f48c17182c0024d1d9a3a130a643cc8718ad370669388ec9b7b140c6ad4db396fa21626c8c5ab163536162ad8d1a80bf017c42c4bc18d1e2f02256c6f3095935fe13586fb02ca067c1cb803305ed35ee020803d095d06fe0df86a09aef0aec1cc441d883a23b25c0c54b1221254e01c848f11da35dc48a8b8112a535de01c8448997f208c0024c59850e0c325c0c0391702300e45e8e83057e24544498f6111bd2e0615d8b811806065c3f54c039bf20aa40198efa970300e45c08bf9889224525c0c0391702) (ReplayFast.packedGroup 6 0x3c44189854309be21b408e838886270c4c43684df859600ac0168047005201146498f0f02fe152411e85110e850c4e165802b005a011c0148045000e3c442a583130713011c022802d005200ac7878c3d13ee2f32189c4fd03790b6e16d88750dd62f5c42c42db82aa2144015802d008e00a402280071e220b6c32f806700d20bd443682e10c421f2c58c878d179a21942a88761103e2124664885c85eb351442c42db808e011401680290b362eac27e8ca882ab0554438838902aa21c432f82db08720b540f7868485b70554438800705b60bd44c6886c85eb00ac016804700520114788861505c20bd216dc2db1092021c03180650f961cac16180ca85eb019c0348621189e166c2ce854318a2219216dc15510e20b6c0c9c82710b10556015802d008a011c01484e51e1e1524003831310ea05540c98f1105ea0c44150808709bd1396189887502aa021c0c9802b005a011c0148045000e3c44031806509fa13945ef82bb0cd606f43f4886d13c624e4065809d1091139603380690a86153c436859f1635137e031806505760b4c33589e7109111962a4866c862711940aa8087032600ac016804700520114031806506263c3c55387e913c6032c424833b1cf1119615d833b05410c4e27e808700c6019433587e913c6032c424809d139a0a9608e852282ab0c4c1528849059e064c003866b0fc226fc015802d008e00a40228f110d160a9c18881cf1726166c0aa8426854b0b4c15242f59716199a0c9c2f50576064c15242f58326198c17a85430a92219459782d317bd0bd600382f50627139443a42f5805600b40238029008a3c4434586690fc226fc1538311153a1a8c5c988650b360556611886c800f019c0318155000e0bd41898871058a19a43f38b090e8e11945b781c088cb019c03485e50be6188c436434580ce01a46c842f5800e055417a88710627197c4dd42f582aa001c281806300ca198c2a5854910da219442c85b9149a34e4234882d10922cbc1678cd90fd2278c0ebc0b5019106f603380690a960bd441881790fce148c5848b4a80bf198443c400784c221d40338047008a00b401480690056017c43680071e1e16ac2a3862510a2017c436802b005a01140238029000e3c3c0bf834510e2197c2a381550a06019c03187cb0e8a1d6c0de4007800e017c436831310a20554281806700d2197c29188710b360b2c2a580c1961620c2003c05f10da21440aa85030182001c43882cb0a9620c423287e703462c2429c85e5189d001e02f886d0626098443a81550a06019c03481d70a461794302859b000e21e443086210f9226fc6b7881f10b9119603380630596152c3af883083af0c4c0aa85030a46251c2cc40c182aa285c18981550a06075a02fc31300be3084432405f80be21440d985090182197c43885490596107c4cd852a8183055428181b30ea203040b7441f8596318202fc5f310a2098443a81550a06011c022802d005200ac1ff8f0f02fe119420f831109be017c0d187510cbe21c42a48ad089bf1d0c5e08855065224a2232c1551055107e015802d008a011c014815507fe3c3c2f9885104c221d4281841f0346017c3a1879b17822154186894101c2164c4f2894701e619844308d8910f212cc232405f82fe019c03181b905960b24438805f1091107e0aa8828862721440aa81b3008e01140168029005605e41898f0f033a059c20f882910d9107e130887502aa140c03380690b56151c1a288710cbe14e42f2861f19561f2a1ffc5b91b790c4e0d9880b0a060c4c43685b91ab50c4e42881b310160ffc0bc81550a060d14438865f062614f21ffc1790a3e098443a8dbd10da0d14438865f0a0606cc1ff8039012e165c20f841318e23a1a20fc17102f621521ffc5030bf10d1616582f58a960bd441842fb8cd20bd64cd823c82ab05540f782c510e105560aa887103df157442c415583de1f9c3a3815483df00ac0168045008e00a408e8c611e1d0556015802d008a011c014811d1e1e05542a181b300ce018c29581c1047a068c0bc81ef05ea0d144368a4d05f60a9a1a2c5030be6150217dc06700d20cec6c8887485eb293415282d3087e212211cc43b10b907be043854300c604740d9852b00ca064c33687e10fd226944f180cb10920284211885c832710fc21d819282ab00ac0168045008e00a408e8f0f0a8606cc03380690ca6197c43882c510b2156443686690fc21f9c3f489a516121d1c4f186250a5608f42cd85ab02f221d419d82a70d6e021c23f815514d610fc0c9c85d014221220aac08702aa107c42e415580ca021c05086a7109104762a9885881d31afc35e8139124231f443040c599ea097a04bc503018a047417a88cf0892245404b88bd17821f8407481551206064c57a415583123bea074c2f5119e025c45e8bc10fc20474224891502aa03a444982cd0cd2373c0c9890281d3055417a88cf012e22f45e087e1062e0f2c062811d0892245407481ef0a86064c4818529143a237a0f7c44915e903a616e8449122a058c0748efb1206064c33384390471064e69b85451221055617d811d14a21c1c17a88cf012e22f45e087e1062e0f2c0628449122a2fdc1e281551222161c6f18e5704ce064c021808502c603a423b81ef11260b741cb84d704731ff446f41ef859a11c20c9c449122a064c4818e831231)) (q (ReplayFast.packedGroup 6 0xb402280470052018c787866900ce3c443f0806510da1eec4df81930bca1fca0c9c02b005a0114023802900c63c3c54e8311000e21342ad805f035a09cc0aac6fb072a191c0ae82a48197067433487e100ca21b40338069156621e2034c85504462f3a033c06510da17cc0038155109901960ce802b005a0114023802900c63c3c33487e71612019c03486250b3a16ac434826110e9018e02f81a3033a001c426806310a209e442c80650cd61f7c3f4892f13c60ad405781d705b5019642c8007109a10e421d838880c7198c003884d00c6216416b8b2e80c7001c4268193033a001c426806300ca19ac3f489e310b2032c0438d8087631f843ef89bf133e2bdc53a893a85eb1794315862909f612c421c89ab0d79017e02f8858854b101c002425389422f6a0e4c6550a79017e003884d0ac2019c0238045005a00a4034802b039221b412985e5054a016c02c82f510ca017c27e8f110c260ec43f38b090c42166c2cf88750db20ef45ac43b1833a001c426866b139210e41c4c85d05f72854523405f800e21342b0805f171d0bd60ce85451232267462742a5839221b41298007109a158402f82a510d2140c3048a00854b072443682530bca017c0ce8007109a01a413483b710c909a62a2859d1981094e003884d0ac2017c0ce8067008e0114016802900d200ac6b685391e1e140c2a289191e221f9c2ce8dd48393001c426819d0392212421f866b0fd2278c0eb42398ae2103c13484c307522df41398601000a0574270803309ed086e50a8c5e839309cc0e44209832a31aa0dec02105ba05943e9805102960524522826d186100565be867f0029017e42c8007109a158402f88550cc221e41a681bd087e082411c8848837b001c42685610cc221e41a6819d0436200c49185e5075221b4007886904c221d433581bd0fc221945e08dfd10a1017e003884d008e011401680290056017c1a3825306ae0d641ad800510f221642b0804f04361794303880314f63c42129c05f068e001c426866110f210fc42c88490ac2082411cc86d1b4e02e20e4c2dd1a69017e02f88590ca6193c3308879047221b4104821b1006071c007886110d236fc1e28253076616440e480050bca254449d832b10e9086e4ee821a84130674003884d00ce011c022802d005201a401584390876217415289e11e1e24642a287e70fbe2c244cf8625038e166c2d582091c9221d211cc859000e21346d38239087e12644244239800e21342b0819d0cd61fa44f181d70172212202fc05f05ea216202fc23900bd0bd602f865313c236d41848007109a10fc03d82db8fa62122152c56d1b2d017e02f89e30549017e02f82a58fd2086a148c309047b03bc021405f847a017a0ebc19d00c601940eb4253807e011c022802d005200ac5b485c70b7a3c3c43a81bd10d908f60ce8007109a011c022802d005200ac11e88750d1219ac3f089bf13da094c18883250d4621442cd8279052205e41528f0f0b560b6a152c64f0549094e11e88750f32194c184830701c20bec37d886d05ea300408b825285eb001c426823d10ea06f443287bf0ca60c24070865105ea0b740b2838f1d2a099c1a2885d0ec60e244308ced12aa010c00284bd1cdd0e263cc8462868b19442238dd90627027c5c142fb800e213417a829785ba0a5a17ac19d00c601940eb884885b736cc436425388fe067433587e716121f844df86890c9e06f4555886510d207d43f5804310c20f9422f85210d76150c627423d8ca61bcc1958b9118021aca10dc19d0cd5030608e80c083df1a4436041bd8a8a0d120c9c1931091067616082c710a22124003884d03270b5c42c416b8ace27ea0aac3a910b10476573818701fd03060508ae703223762003c19310a20304015802d008e00a402280071e2206cc0dc8871023a21b40aa8f0f043621d426f816b0339055608e886d037221c406086530cae06cc2a7885902aa05ac6724155832621440608313147e21d41cf828710ba21541d88bc10fc104760c98851037221c40aa80c10cae00ac0168047005201140038f110a960e2408e81bc837331c442c4193949a03020aac1b9058a21c415d8192818305540f78871018205e4015802d008a011c0148f0f0a920b1417d41ef800e00ac0168045008e00a40aa8f0f018205e40f7823d0a8e0bd4436423d805600b40238029008a3c440338069047a1d0c3a289eb0f962be443a812310da0b842ce861e83df07bc15d865f0df21a020dcc2c31091055642c80c109fa05e4015802d008e00a402280071e22019c03181551a72351443882530ca2198443c8691058a37ec42e89c90fce1f7c3a3899f0372068c70d85e50f5a1af435f892318fa12c41a3885510c203e46774253836603040aa84fd0aa614f45ad85ff0c5d05562a984fd03660554438865f178614f4129862e82ab21b42a984fd058a06f2060c02b005a011c0148045000e3c440aa885105b621c427288750436030443243b18596272210dc2cb02fe152410d89f704790306015802d008e00a402280071e220b6c438815510a20b2c2728875018221b434584fd0a9e24e46118a3f0b3621641cf885d13921f844df8bc110aa1a8c350831108fe120443080f3081e2e541848d17097a19441d840c180ce01a42a5859f018113960aa885105b621c4165802b005a011c0148045000e) (q (ReplayFast.packedGroup 6 0x10241e7801b08a205940b382d705a60a2c23f84a107ca139406c832504fe09741da43858d4a1a841c284df05fb001c17e43859b120ec41c2425d85ce13943f089bf134a36242a183850aa609721d8c00713861a841d88bc711c236a4082845e8763270c21d8420870b001c48b88ed0abe270c17ec43b05f90abe11c81b90812010400d845102ca059c16b82d319d212841578c6909ca0c9406c42af847206e4204845102ca38142ac83b484731bcc11c41b988a2371c205801b02ca059c16b82d3055e103c63981b9095e3bf404e8384855f371c16984e501b209fc77e825d1b1223e448b88ed1222240c2408b0284bb001c27287df133e1f9c58487e1137e26946c48b3f04ba10ec031889d11ee23cc47789d30b82319c42985ab174e1e0c38983fd1969018e259806284bb13943ef899f1b1223ac4738bc711c2238c40d86bd0d822c0c4e885e5068e140c4f4838f03f61b0a06cc7df133e1f844df89a51b12097409580af01b2021c15786e9038e2382157c92f133e10ec15788c308362332157c007167e09f463c8a5b0966265c5d38b0d11e5097647c8917038323b4097c481141504ae508892f17ea230c460843b1029006e228816502560ec46e38d2b183a29fc0b382d709ca1f7c4cf801b04ba001420184f3055e00640e08b3f025d0abe0b2812b08a2006c16b816714fe0ec460e8dc71a560974002840309e61fac23f84e50fc226fc4d282d31dfa0e1404383b708d63aa43038e39055e29ac47543b79bca024a1c2c27f0552036443b807b06190abe3f5847f000a1a842cd8427078e0e142338a3684bb371c09381c104fe25420e0c00709ca1f7c4cf87e716121f844df89a500323a4c46688cf112e23044648853087617042a586ff12421e1c1fe8c67076d04be0978916803711440b2812b0762371c695816705a60164028801b05a6059422883b11b8e12fc60e8a7f05ae00640e088ed045f2cec46741c185a6371c25f84e50fbe0a2c0e08e93000e08bc27287df133e1f9c58487e1137e233444b88c111922cfc21d85c10a961bfc3c383fd055e1afc00785e5118e140c217838f1cae166c35086a31636043c12e8eb4885f09641218a06855f0d1c35d8c0b071d070627287df133e31e40e086c0825729fc0b382d30cc612c425e84c1000a10bc157812b04c2245c733867b119a0c941ab81fb1a310abe16984bd09820014217845102ca014400d84b114fe059c16b84630d1213943f087df137e267c63c86bd0d8217940e083111b8e0c9457b8b8d0426154c5aa41c1868e13943f38747097e0e3c44b88c1119209646d1854b055e0702272c9c90cd2137e44d854b11cd12fe1ab8d1904860e3a231c66305a612f42608005085e12c453f845102ca0b5c45488ed1bc210ec3f08da3134a02bc06c80871a1910be2288165081e35fc6394421800e19ac3f089a50b820bf2205ca4d19a90ede65b893284730cec16b82d302ca08e20b3c2c502cd0ec6204849109e50e0e2408689143101fe0b280a119aa1b7419b814b00fe3762155c6e702ca34745174239868208e20b3ca4d02cd08e635881d78732089463441b988a2059437d8c731c1635fc1c984c3051e0534265416785ae06e444d843b05ae06e416981d70472227c1d88167114e28b41508a43010e05e40c580430556199c3f089a5070624f449f8e1f11463484450438385ae0e0c1f183e90de633a2155c2d7113e151467588a282cf0ec416b8239113e075c0dc83b70f2a1f8440086670a8a228c155816711390aae16b889f0a8a228c16d803908161a24454416785ae141473c8167109e22a440a82ab038d102e16b889f0a8a228c01c88a908162c743f8889b00c612c460e440b913e1514451889b084e35ac44b83bd84fa2b8a1dbc2d7113e26fc1db803911521a241de8ae50d42228c2138d6b179e225a1dec007113e0edc01c88a90d1226fc34e889b0cc611fc244848702ca114463988a3157e292467b8af70fce1f7c584899f142201c442986ff12421e1c3d38932876f226c3fa889c8763075c169838981260a8a1c1c89d1136106c21088a708fe338211cc1d705a60a8463782a283af0b5c192889704fa075c6e3839d0aa6102422883b483af0b5c19d88a7064a225c3478dc70622227c0eb88a10472199c3f089bf0d461a9455f82db88fe0a960b28c388473227c2a18545114617cc20585bd1a21075e44f8c5b153906e616b82d3089602843eb8cd5145a225c1888dc7114e1a3c13e839b086611fc684419d985213e20c9ca4d0101032e5fd80530249030627e8a4d1a723bfc41640bb949a0302034c501085d019e21c89b51541018e5088be1133e12fc360405f9182233426688c2808f14bc421869b11ed01160fe80f4805b2a3c4ff402b870607840f181ab1b3d00a649a8007800e06e44384007805600b402280470052018c787805f0a8a21b442c8543033a001c426806710ea09cc37d823907522df443c85e50f5a166c0ae80bb076211c44244067805600b402280470052018c787805f0a8a21b43778007109a005442c4065888202342d6405f80be001c42681a3033a19a4033806510da09cc3f087df125e01a4065834705620adc13c8851064a02d40f488488197001c426806510da00ac0168045008e00a40338f1101961a440c988750de22624068885d19f621420c9c19d0056) (ReplayFast.packedGroup 6 0x37ec3288a15073e14942a98a3f0e9606644c544238cd61f844d284fd031e148c2cd8423039e021c18882808e970e7c07f818f147d0f3616883cc8e8706242aa8d4e8e0703fc215842d07362fec021466381fe198a06bc02103ba20740d58005012b025406b413f84e60e444d98d1b027e1eb22f4c5e907c91bae3308cce8dc7244c55a889080d3112c034469b8bb6116a31dc69b0f3d17d644e8039115115a62b48483055d15a64708487055d155e34e8d8916661b8c2fa836083971a0447a81cb11c112ae203840d0df636c46e389b3027e058c4f98dae88db2f041608cde837716c40dd86a288ab1f845e0823111610fbe44388c3058e0a0a1e6ca4d1b310e0e371826b0c5a2d1219ac2710fa90bae13c823a83a30ec43ab406b881e110c37784a309f607440358df102c6010c1e684aa843b103c221821d09862ecc27c827102ba280a16ac1f5077109462078c7303a7094451d41c584e6342a069c6fb0ace09cc5768d1a814b0a0c44440138a0a024c31d4003800607140ba84490832004c2818455014a1a0410287e501a623f447d82eb1b35034e00180a50d02140c00981750892071406940a582ea11240e280030a0611540098427041235ba009c4fd0007004c16a86f91896029432f801318e229940e981c502ea1124001868109021c0c6b785ab11b1000e0e2801302ea112420c800301a7115419a40038df22d7c102865f14ca0b540018c6b01a6058c5268eab1ba22532001c3371b8e0ce43f583c50f66196c0018ac900b239046224335883208143f280130cbe26ec2a182d518e205d42248427066a2c6473d817918d60c4457b87f1133e248a19ac419040a1f940ba84491006248a125ca13038d082612587f0838b263400940a598e22352009c65f0df2029437c8b5f038a082420c817508920cd40bd87e5040a004a0e2cc71083205d434e81c507061fdc7938724870708241c1868109021a7420c8175038a3d8c03f4383841210640ba84490df21a740e2865f040a155c5f687e51a860aec6088c5b084e350c56e887f069a297a19acc71115908266388419041213f42a8865f191d082632f8568835f068c697401382ea1a04240869d0832071422481af04121fdc58e85ab00262222104c797139e12cc10442e182fe2f8a104c4810b562ae20b0c4b30705048e6ca800480eb08243c7839d1b8d000e5288503097a1304236816080031d0c3a5800300ea3c9c03a88ad00ea0cd432f83ef1aba02ac170817508921bac00086810e9a048c44142e191c61d3c45741239a6211fc00940038e86000c34082610fca09f40ba812305c211243f284b30d2a35323a7c26111ca048c47386eb0e022d7c44d474d8dd6197c052474b92c21d0a3a2c0f5061106962f581a513f11d0e63888dc80630ff401887868e4f1794125c99f18f905be125816e85030a04694471b8b9a3baa38cc74b07c907de16981f68e272f645d488ce8cff027c33f470f9206242c62e89108dff162c5c28c5d087e222a1a5c43f112500761c282af0eae1c3c00e4069873e0d2c32a8068805b15240bf802c8dfb0b2c0bf89a918c11b760bf89368cff0b746dc42218ae2249c05c41e183be08840f043619b1219fc1b04227808209c40fa82271c551b662818170828709fc32f82d5064a1f3453289ef02851b0e5e687af12da20f2340c6f90d011ade1a98c488d1f19cc245468590161e82340cbd711a519fe34e86611b110d8e13f836282b70d0c3a78b6681af056c6a980d68cfb166c2fc8e628cf3363c2184663813610b2327c5030c9d15ae050856b1bae03fa327c6070b3118a619d8cfe83db3a9c0f644ab895617441cd8cbc823b196408e45638ca2158a313c2251939187e2fd8bbc8c03028c66d8ecf008517fe04f81248bf3141c2cb45c7949a25fa2d3c8ad15ba22fa29ec2e10a7906160c2826d03b5163e0c3875c8b1710fc44445899a0e09322c3c10f0841157e48382c1116914d629a81768a7b20dc48345318b52169c15542bd977e0af4452452f831e3202295c1f300850e3642386ae85b319446c782d900850ade05a82c3056d001e003838c8a23001c70944bf800e215a008c0070021040e0038102891b001c586448b800e1bf2233c0070919118e0038ce688bf001c5314349800e0d22226c0071b9908c6003823081cb001c0724433800e1f3a217c00718d91086003848a87cb001c49043db800e2c021dbc007174d0ed600386fe8097001c02543b1800e1c9a1c2c0070e3500c60038030855f001c49942ab800e1c4a14ec427037e09d633e88d484bb34541ed82268487363c33c8d1e847312cc3c541d784fa232a0b3c59907e630aa04cc5610a06026202fcdcb0085006e11c816700be006a0dcc6e500720b4c192827f136e0d6c0dc8bc502b200241c440d984861b0a02fc03901b20b5c169816508a21b9c15581b909ca075c02387e1062226fc5e7805e83af00e463480d303ae0e4c6bd8ea7098613d20dcc32508990366050844b0816371c1cd84a1086501fe21386a08037059c16b816508a2006c11c81b900820f3c20482af0df6097450284b100ba09d406c8a4d00fd03666c482d3051613943ef80d9133e0b9c192829d071e0e141a386c10f850a7600384e50fbe267c6c488f7122e3694269829c870b13943f0879b137e26946c4838484bb0abc37d82390372)))) (q (q (ReplayFast.packedGroup 6 0x1c4c25384fb09ee10e425889d8848f1c7c47c8247077725bc1bbc40911a5091e12383758eb623ca1b4c4a707c61ad2156c3570559091e34088f507f6091c2f3826906bf1ffc47742478de60eea116c68111ea23cc4188669113a274c3308dee841b091c106822d06be00141b0c40311a508b647c822d0ffe23e434088f5041a08b4123802f116223dc469840303320014470835908da230a116c20d07f60da412383770d0223d401788b1043209cc203840f0c7a18e444e800504ea35641ac88f7082e230a10cc8ef04b21a0447a88f313a619a43f38b090c4a188c2cd85ab1af223dc35a85030b26086451d420d86d20ddc12c868111ea00bc458820d11e60dd447789d30a1e23dc2d589190fc21f9c3ef89bf13da2c244cf892f045a18941ad836111f22c0c0588a4f04f227c452d83d10051143e3598d250d610fbe4cf800f07770eec478437586ea1ffc47b437586ea091c1bb802f11621a0447a83ef06b6130c46184f9178210e454443ef841a23cc34e8375048e0ddc1a3802f116223e46c484fd07de09b4211880313ba0502211c2790d0223d442986c1096213e427b84391b1e19ac47087e10fbe26fc49780b100da00ec3a643ef8d0223d4479889d10621f7c4cf893b108235e21aec68111ea00bc458817f0a920fbc47b81d30d6a13ec2cd843915821192106c20d048e130c0a684cb11f212c4139889d06ea0da41bb8347005e22c434088f5051e09e41ae88ef07de23dc0e986b509f616ec21c8d3b134d0fbe2ab89d7083d0d7647c81311b121b044d08762841b09cc44e827106ea0ddc34088f5005e22c427c84f7087211fc6c7894911c107de37d8407081a00146e38e8b06ba09ac106402f805e02ce38f88f8810323843b4868111ea02cc633874c805f00bc47987690d0223d4040880313ba19ac30588e1081611c4443412b8d0223d42a480bd91a606644774081805e23cc37d81f70aae02042f286bd0d7e248c258834711860c940fc812b017a18b466287ac825700bc47986fb0d0223d40fb85570102179449188c30d7a12c43b486690fc226fc09587ad037e05743188acc83f309cc1688390817b150c192827f005e23cc37d81f70d3a1a0447a889d0a92234c477840f0f5a13f44fe815d1a72148c27b84af031e02f2095c68111ea07dc3b486690fc2269401788f30aae02042f286bd0962248c37d828b11a6103c3d6815d09ee13e423f84430d4a23842e082fc810300bc479812b0eb61a0447a81f70ed2020433487df005e23cc2ab87e1137e07e40f483ef05ce1bec3238e530b3606fc57b84230ec223ba211c10f13d60a2c287821107aa118a0fcc3111b8e1a8c206859b1ca504ae469868111ea1da404086690fbe00bc479801b07de0b9c2078a110fc227ac37d8c430d0223d400d8887087e00bc4798273113a09c40fb85570ed20a2c2cd81bf039e11fc087812b008627942ed83cf11e223bc231817d15f104ae2078ad71729020601788f30df607dc2ab87690d0223d42a1851b04e609ac44e854911a623bc00d840f149a13f40cc8b2f0c7e34e4470866b130a176c2dc8dc70fbe04ac211808101de2ed41b781f88a37150c01788f316ae234a0a9c16313c900be017868111ea07dc0a988f90ed2146c33487df125e267c3f089bf0d3a3624173827d17ea0fbc01d80af05a60594513878711c100be0a988f90d0223d40fb87690a3619a43ef899f10a61f9c58487e1137e1a746c4828b167e0edc3bc87830eba06fc57b810f064200bc3d3475d8d0223d40fb815311f21da428d86690fbe267c34e8d8910a62cfc1db87e1137e26942d585b10b5e23bc155875d0efa319a28dc6150d0223d43d089d289c326fc4cf878682a7138428d41298252054a38fc6610dce1c7c6688c0913e913863cf88ef0d0223d43b487a10cd21f840fb879f11de18542708bce8f431a0447a854b113a234c03ac2d100e9138642184e116651e7e3cf8dc511e11e7e34088f50ed231720fbc8f704c223c43ff88ef0f421a0447a8b370f4223dc3cf87ff11de0984478833b0d0223d430588e103ee221c1638c5c8f4323dc1a088f28f3f23dc3ff86f304c2261c314822913710fbe497868107de23d23ccc40919d1102e0b2844704a6371c2054787869e0edc246477d8d0210ec47a476b8752234a3b4c68111ea1da4162889c8ed31da4469868111ea0b1c16b88868ed31d9445841e1888e059401085610cfe2dd40f080428ecb1a0416088f4833f09cc0cf47638d0223d444e8cd9110e1d8c15d82cb11621d9447087a50a86152c47980c111a51d962b5844b11a51d8e34088f513921d7212bc19911a5050634088f50cd6272421c88e111a6363c10d40698ec218fc2fd87610c9218fc12483f7000a05040a684b10bca23e412b83110d0223d41398393113a0aec66c89c9110e238403488d28ec31594469410b8216118a3afc56d09fe21123aec8d3033223823adc40f11a5155e2ab88428c171a0447a844111a6006c44344e186b61b9c3df832506c607ec06c8b4509c2182a28dc03911860d6c28d475191de00e4481474f816e0acc09c8da28e9b170401442b584f21a245e840c7833223b444980b5117a02342248915088209e45078ac7125e284436382b505d62fac09c83db1332069c06381b714f11d2e16e809101a914961428e16873f19843028cb88333) (q (ReplayFast.packedGroup 6 0x1d8c2e081cf0fc21f7c18e823d8f76267c50882ab055e01c422683e50d7e08dc2be42198d0223d405e88f7041a013447986fb019e074c2ed8163072a18d4135857701a6227401788b1082e230c2e78b970432194c3694219860e2ed45cc804e83a723bc46981d3009a23cc37d802f1162103c1d4889d02fe08643f08c430b36216a10cc02f11621a0420f88f483a70134479868111ea152410c40cf809a23cc3ad80bd11ee1da402688f30df61a0447a802f1162033c2cd803303a623bc2ed8163065213ec461843919c5074e02688f303a608663b5889c83a7013447987690df61a0447a802f116215240bf885b0fc219b421c843f09f6059444340cf8622013447980bd11ee155c3b486fb0d0223d401788b10c7e19142a18273070222744e1847f09f610e43b08e3111dd02f602688f3017a23bc2e587611ab102f6106804d11e602f437d821903a6033c26e86390729074e10c804d11e61bec106868111ea00bc45881d30d6a166c4d6816307260e5427d82bb04e610e444e822d88ca15241d64219809a23cc37d868111ea00bc4588311065625bc46184a7081a174468886450a8609cc1c0889d09f60b2c0bf8439164619b205ec6fb017a25bc253840d0ba213dc1c08644817b1bec05e80cf135a18e45ae40cf881a1bec6ac8e490c7a1b1205ec6fb03a61ad45ca89ac809b1a0447a80bd11ee033c47887ff11de317405e88f70de6013401788b10d0223d416582cd113a221c0ec824682831ffc4e940cf817a098447b40bd841a00bc458869d019e086447c8d8902821f8422a89bf13da230c59a822d016202f2116c76902020c7c35286a300da04342cd85ab11c20a6447780ff050e05e427f8a0d0a4e35a45a74219819e083401788b10dce2d146e1822d1e561f845e088c2817b033c34e804d041a00bc4588d8702821f843f387df08aa26fc584899f125e230c59a80bd0b3616ac47784ff0b22164c10c835d0d4a0c4456f804583f607d40228005078608f21aec5af055e1a746c3802f116211fc210841907ca134c25881cb110e281446942198d02293c47a40bd937e27ac34e8d870d0223d430a802f11621a8412b85eb06ba121c1e888e1149e0ec43ab80bd04be086431240bd8d0223d42a5803701790d7634e8d870d0223d401788b104d30aac12cca4f076d095e34e8d870d7a24ec12b82af085e1e1467a8ca284af1a0447a8615090e0f44470861b0433095c4e940cf8d3a185401788b111e229642cf8219028235e43f087df137e1eec4cf80b117262aac00787b5063e15f411b842f090e2384469847f0886033a10cc20d06d223e2067c8f10d0223d43b4804d0c2a00bc45881411af21f843ef89bf133e2aac3da84b109e6059404084190a2209a405e40818396221a026c6150d0223d401788b107f60d7447b876906d623e46c481410fc21f9c3ef8081137e2c244cf84eb09ce02c402688f11af2167c5c98aab04d218846dd831f11de031444e88d30eaa086c2b4404d805e22c41ae88f706d623e434088f5028236243f089bf01621f7c508899f0c2a0dd435186a1063e033c02689d311a606644708569087601c442983e4819f140c10c83e3104901361fd802f06ba23dc1b588f902821f9c584820d08aa230c04084e706ea189412c8d890fc226fc351831109de136c1b0838f0a06013400281fb185501360758309024a053c32980cf009905063b48615028102061ae836b1b1223e434088f511ee1da41fd8615005e22c43f087e70fbe26fc584899f016202044788d790b3e003c3da86211b7608ce09c823303a20312040c36b11f20d7447b802f08aa230c28183750102058c0ae821908020f8c65f42198086203c1f683c881031a0447a835d11ee00bc458836b1b121f844df86a3062202c43ef8a110fce2c244d288f90ed20fec30a820d072a0e4c12c82190c4218942f5854b113a234c16e8199110e391404043758a0618542cd85ab0b2223bc1f683d7186e2d64208436b841a0da63738964845b1a0447a87690c2a08b441881ad11390d7630a820d0de60d743ff86d104c2133c26a84dd10d633fc55e887a86bb00bc458868111ea0b0410688f906ba0eec34088f50de60fec30a8369072a058c27480430d6a17242eb88f11af209a4477435d8c2a0fec34088f506ba00bc45882c10de609b451d83bb071a08621aec02f11621a0447a82c10de6083408d832b0ffe086433a42fb8de625bc3bd839102c637da106c68111ea00bc45882c10419076637984a91476129c19e81d8848f33a4469420d841a0dd4106871f11f2091c47b802f0c2a050422a88c306c20ab2106c2fb0e3e091c6c488f9041a23cc1ae814085f71c7c1238d89005e22c437d85b7028323cc34088f50cd220c4335854313a6227421c88d302820bec6ce8e4486bb1a0447a88f7068e00bc45887df133e24bc36084b1152e26140b284f7084613e42238d7a841b1a0447a871f11f2091c47b8d89041a0d1c01788b11ca6191c2cd8543037e19a423f87df133e24bc36084b109ee2a5c0b28984848f1c7c47c820d068e1bcc123836b11e6394c32381d30b9617444d688ef12de058c5ca84b106ba156c44e436b848e1c7c47c820d068e1a0447a836b0d0223d430a86f307de1f7c33488310cd6274c44e843911a6342c17d8e4487df1bcc1f7436b8de60d1c195896f06d6) (ReplayFast.packedGroup 6 0x191a006c68111ea01342f2806711e60034258871f11f200bc37984d709a2361c3b486bd180a200c2a589d313ba2274469821b13922382017c06711e61a0447a871f11f2013400683f70962179401788b100ba184c03586bd100627743b28919106219ac4e488ef113a10e4469875f11c101ae38980db1b110036059806711e601342f2868111ea00bc4588141023623dc6c3876900d616ac2cf85b10b5e23bc47881d9010200340b2808901d2181c13c8227055e072c49d880315d2277454b866b106202bc21c889d039a234a113c4ff02020c7c02189c307ba3a8c2a18179186e14a20e5c04d00ce046c47b88f300d6167c478860706a61824002812707c903a60a0811b11ee361c0358081001a059401788b1009a019c479859f11e217942d588ef03b216bc2d8822711c2072c3f087df137e267c036893b055e17940744227808200fc2238d8f046613ca044c141023623dc6c3806b010200340b2802f009a179403388f30b5623bc2cf88f109fe07642d785b108fe022420c8447084213cc0808227008208ce1eb8b831a2a03fa113cc7b0771022608d8d8711c202240e540e986a603a20e5c7690d02272447a40898fc21e7401782791161003634088f5005e22c4026806711e61da42cf88f10bca16ac47784ff03b2091c2d785b1110e08cc11383111b6a00340e5841907421084293852102f2150c3848088801b23bc3b4868111ea00344e183a11a5908ce44388ef09fe013401788b108fe138c124800d0666363c07f81f51d460c2c1fa8c3717b9020601788b1009a019c479811b11ee01ac2cf88f10bca16ac47784ff03b20504040847f046600346c784a105a9003644387690d02003447a424988fe1a0447a802f11620c446da86a509421fdc47089dd1b9108ce040802f009a019c479811b11ee01ac2cf88f10bca16ac47781d9048e05040b282491b6a0f8411984f8849313fc1ca839304920b7413b8ddb1d460fd461b8c24810300bc026806711e6046c47b806b0b3e23c42f281d9048e0504040822702ca13d427b8395072611441f882dd0822010413b42278d0223d401788b1009a019c479859f11e217942d588ef03b2091c4438227039723846e481cb0fc1089e0178226848f181c156422789fe0ccc11383b9050e07d4148422781fe0e842188c8500ee0c22040c02f009a179408d88f703b236d411387e111a600bc458840909e233a42218080844f1da434088f50cd610e41bb84f083b322c44618bc11aa9046e0a086f30d5e1a0447a802f1162046c0b28887059a11fc251800d801a238208dc6f30282019c01781d91722046a0ecc7690d0223d401788b1044e11fc25181d911c2221c006cbcb0019089e37981411c920ddc27b41418d0223d401788b10b3601ac47b86f30282089c16582cd113a221c0b281d909ea08ce22888d28283166c03588f700ce23cc34088f5009a179401788b10fc21f9c3ef814113d62c244cf81630f4627344788deb11de274c5e687b5001e1d24119861c844f166c03588f700ce1a0447a86690cd6274c21c8969139905062cd806b11ee1bcc03388f30d0223d402685e50fce1f7c584899f044e13dc1fd81410c35089e379806711e612a451d87a315a623c41a3800e80d7019c479868111ea01342f2802f11621da4344806b0a96274c44e88d30332238413c8227139210ec0b2845100421f4c16e80510fbe073c0578127125e0c7c18e823b0e99089e3b4868111ea04ae5b082b480d71a243b4868111ea06fc33487e10fce1f7c4df8b09133e02c4351831f04ad019e02686fb00ce18ac10e88f7025611fc035806909ed01ae026806b11f2180c261406b809a019c10e88f7025611fc2ab87690df61a0447a806b05e90876315862d0df617444d6896f0952058c1ca84f704aa08660a683f7000904ae2ab8769009a019c315862d0b361bec34088f50d421fdc4ee866b087201ac27d8abb09f200cc614839504aa0cba035c04d00d305743d640678df6013401788b10d0223d44698b7d113a0b2c10c847f043a04ac47087ad02ba01a4517806717962aba034c68111ea01ac47b804d11a62df444e821d0bf623e42a488ef043211fc2ab840f0df6179425886bd134201a210ec21908fe01ac47b88d316fa103c37d802f1162091c3f089bf1782230c1af835d043a363c47c8271064e2c743248565044e109a1afc06b11ee155c34088f5005e22c44698b7d113a0b2c207804d0bca30742288a570962301447c435d91c21a0447a8975110d091e34088f5005e22c44698b7d113a0b2c3344219843201ac47b85570d0223d401788b111a62df444e82cb081e1bec02685e50bf61eb447c815d09ee12c4602421991a6103c37d8ce9110e01ac47b855716fa227402685e5005e22c434088f5025623842fd87ad088223e40ae84f7101a2a0a035c68111ea00bc45888d316fa2274165840f0df6086435a8ce906220cac443806b1186238413d844114d227b43f0846506bd0866469840f0df628ec13885590c91074e0a6836482d71bec5dc8e48819f09cc0b540bd84f2296a026c04d11e6074c05e88f10b72033a05ec0bd019d083620785650c7d033e02688f303a61bec2a7875b0c7d02f6106804d11e6033c0e980d3113a02f447b85570ed21bec34088f5005e22c42cd85db0202058c1ca838311f2086409588e10876))) (q (ReplayFast.packedGroup 6 0x88c11a859b0a9e315c093864d0e4a1ddc4018519069a0bcc176810500ce14c21aec0ed06b9149615f81a881c7143c37d81d701d2088c11a859b0ffe05d4265859b01c60d345fc8c910dad038e39288030c9a1ddc2d285a30b36149417982ed020a038c18882ab0dae019c5fc45258a32146e38f8bf88a331c9440185791245143e25784a70ffe086227cc16309e913c6317804e89df153c64344ed8cc2187a275c691151d13a6010803889cf200c348872489c7057c3a5416984e605a451144dd981a153c6da8c2309ba0d641ab862f034113762a7828718461eac14384fd0d0a0c240778b7e89b71eb45de423783ca0d8a02ec23700b9135e27e855516d913560cc80388923124c248804289a3002404944cf9746093405544cb8d621abc248896e898711d475b800c8983386446c44bd97a62362257c235044e16740ba44a7846a167c113449f89022b2a1e9c6611825004e27e801284c718741e98622818b0314131413f8ab604fa24ec375152903062a980c0812f022404b449b807a3c8222cc459099511ee22c84ae8013116400443c988b20f22006c47b001911d623a800c88ef11dc00640fb81f60032042c0850019125e24b800c892b126c0064493893e0032235c46b001903b6076800c81e703cc00640f981f20032239c4730019124624e800c891f1304006447d897a003223cc495001911be249800c88db12440064469891e00321e3c3c700190f061e0800c878b0f14006445d94a20032209c4130019115e34e800b0d490dfe34e800b16050a36345828c817b0b0405e413f85a204fa0d2c353034906f622581bc80570dfc01544558d1a2c4a0cdca4d033501ae345806a889f1bec39044498d322c9a222c4410d9d0e8e1d18218884b110c4ef44238ace315220bc56d143902e62b080b887f7112c33f43f18ab2249a1f7c4fd10310fb637389f4839319440e443e18bfa2b3a00ac6f300290f762218b7487af15b46ce43c385a233ca1ddc447084909960208264870f140c1c3404583fa01121dcc5fb0dd50ed62c58174875b171423440fd8a0203f21c6caf3044d0e0e38f87dc87031c2c0f3437d89fa30ea1bbc86303b90dd628c821886db399c10c436b953600e21b4cea502e90d9654c81e686c3117410c435f96f22fe21aec47900190cbe23e800c861b1a54360419b8086272c74485950335000600086e2860300042af42bd80020af217fc00115f50bd6000860e83af00040eb42e580021dfa16ac00119ad0b36000837c8597000455042b580022cba151c00118c50a460008a48850b000437041518002054213bc0011a2509760008aa284af0004722424f800239aa124c00117dd091e00088a4846b0004483423380020b92113c001121908660008912840b000422b41e7800223a20eec001117106a6000888e82eb000447f4173800215d20b4c1dd05ba0092023c43f112100e600088da8017002c52c80391c71002e0058d890c0a011a0b3c087024905161438744812f164c0228590808f011c0058097028a3622023c00b012e011c6c48f2b0dce1b320a2c4c31021025e005804706b6362200cc3b50f8d002e01c8019028a0a1c07d81fd0a0e002c2cc89e9078e0ab2005c1450072006407d828701f203cc005809702e634542398166812f05140058039003203e407d828701e6025c0b3858308ea1cec36d41678a0e355c3838043000a15cc5b94097807200640a280f90bee059c07d81fd08e619f404b416780022fe43448912812f104c22c8167007200640a280f90bee1bb407d8507050e151404b86891cce2b0c0bc81d916e63d7c3c840978072025c48b416792021a243a84145807200641438145061a2e7c0fa8a510fd6345a0a2c145007200641938db5078a25e40b34145807200641438145078e1634156830e828b00e400c814508fa11e452881fd0bf200cc5cf4145807200641438145150a059e3f5836c828b07d4661830d04aa08ac2cb8655043211f2005c039003203ec2358039003203e4079828503fa141c2fc83e90066010c63f82291bf219da001c44b192d0006001800b0fca197c638817500021be43e089ef088a112434188831a8622b41a682bb1782276a0a1c199115904ee01c800c8027195c00940ab82d2352202ec71903cd002e00184ed00ba000c433813b19e202ac0a185430aba002a0a1c44f000504ee001865f13dd000e09d8003000104ee63888d080bb197c02e8001000604ec27f8551028a00d46388bfc82770004001805d006a0174102800100063d8c09d85e511c6226c47385470b5605d4224800d18fa200c0a18b190232143209dc50302ce07f40fd813a82cf0004001805d0a06197c2c9859918ea251a0a2c50303f6208c4a383868277197c398853680bb051411980ff0352104c1998115001204ec123805d088a1be427a41458cbe08d417f81450a0611ba0a2c2ad0c0e197c6468413046a051415681170222141c180897902ce0fb41134235846a2e7c0fe8507055a0ca43038928848f07f4019825c846b03fc119c65f0db1089e22284f284371ebc28541d98a0e14920e5cd070c210506349824e82372edc02140e98fca232a06dc74f07c902ce11a84be8113141c4374081864a09fc15382a305a2066a035c5a90632073a033c44d1245017619981a9028e0454004404d9b1e1c0a017c40f0aca) (q (ReplayFast.packedGroup 6 0x1f4c00b833d00a201ec18587e303be06ac6a9414f85820bbc15e836b00420ae46ba814f06ca1c7c45e822111760aec0b2845105ea01443f087df024e138219ec02108a23ac200bc16508a2005a15cc2bd03c302e4177840506d5053e15e82ef029e09f4160871f117a0d3411088bb001602e415c893b18f2179462984b10a0607840e38773082611a423b8eb90b250ae640181e195d20bbc160844702ca09f415e871f117a0d3415d836b00421f4c02880af02960ae40d181e08443024418882bd01720bbc0f5c6f31a161ad41368a3a812308840f58091057a0bbc15d8165088e0dac01083fb062b1f4c028814b02920f7402181bd00563a52110c2bd0ac20daa0f5c44f0121053e1b5802108960882048c2c106ca053c0f588bb067a0dac18a87a505de0af401082c10e3e22f405c82bb0a8619941bb83bf09fa0f5c3a1856902be2d6420b8091015e01ec0a0849302490c5638f8c530f4a0c541bb43bf85820bbc15e837706d613f41eb8b50867b1f7c4cf82c103d622ec38f88bd01720bbc15d81650de60cf449183bf07c50cf616081eb11761bcc200814f0e3e314c21e8377067910062a1833c87c71afc491834711560cac1c9433d858207ac45d871f117a02e419e8695077f1a4c455832b070f1bcc23786b4867b0b040f588bb05de0af415d81650de60e1c19e826d07310e1e1b2843b058207ac45d80b90de628ec35a832b067f350c5ff41eb86ca07ac244848705821c7c45e8689029e35d417a87e10fbe26fc4cf86a310a616c415782fb933e2cfc1f242f585de059415e82c106ca0aec1b584510f4a005c1bb41eb85de0b040b282bd0e3e22f4344836505761a943fb878d06d6114472187fc829f15741b540b985de0af415d80b9029e09cc1b581e3804215c40f5822903c50bbe507852503b90afe0028db7070d099e2f5825e839b08640058d3e822b059408a85d8829f02e415e82bb06d6053c010816508a21f4c0288eaf029607340198e951dc507362b084f509e600ac2048e950bc5053e1b580b9057a09840b28451022b1bcc27485dd07c6157a066c0f3173e024409240b9857a033405c8a0f16d2100415d836b0aaa00846ca8743000a354c271401780421ff40e68743002d02e615e836b0ada033415e8a0f080202e406682bd141e0f5c0108451077e1ffc2ef40ed8346386a066c401057a077413c82bf019a172c00582190352166c24c82ad01d2316c56e40cd85f6086417a800b1806077415f81a90802166c15e82bb02ca03340028267022a20040a7838f068e03b20a7c2f505f6300c2cd821906222bdc3fb81dd0016396a08ac9bf17821a8c074831106ae0e3a076c6bf0bca155429f40cd83ba0afc0d4816505f6086417a8227180609e4200859b057a06cc09382ef019a0c4457b87f70fe22ba44cf80ed0b862da46da811501d20d34186834f09620f6c0a78999015e069c15c40ed85ea0bec601859b043203341888af70fe2267c115803303ba0afc0d482270602177c3da83e30962281401c40cd857a10040ee82bf03520bd4601822705f6086417781650b360aec74a80cd16d2010c1808f0d07ce03b440089bf04ee13bc6b7856703cd03b660780e9103613ba066c2bb03ba0afc0d48165057a100417a8c03044e0bec005821905de166c78080eb100203344918c7d01d211e427740eb83ba0afc0d48165137e2f0458e80e908fe03ac27785ff1ade0d92066c101024e17ac1f280cd100226fc5e080b1163a03a4157847f090613ba066c0cd069a1aec0748ef50289033636081c7096211e40768477024a053c22e80cd0e850bbe093859b068e0ab40748bc1062e0bbc4008f2d001e0d3c11a804b16d21cd4080880885f7077415f81a908020af415d89cd0baa0cfc17d86f30952342c1338005128605243e9841085f7175415e82bb05f5100638f840089d309b41158d0a88031004227c19906d5100615d82bd09d2283c0b2840106022da41b580210ada100c22887fd173a2e6a200c36509d20b043ff88bb141e300c2278d750aee3c042c1858b00863c342008a0506d5162e50782bd07ae0daa2c2ca1b08b9160e258847d09021e4a2b3c555088e158c21544e983ba0afc0d4816500b60af415d84e900a2114401c444f857a0aec13985670b06077415f844f0351160e15e82730576113c50745798a8e11742bac3c708fa11d217bc32706522e0a0b5c6fb12de0cfc19589ad1236103414782f7183205aa2b9c4b10425037606e858509e915a619f8b508acb0f1c2c844058aca15c413984050c8515962fe80b8880b101405c455f8de628ec27d455d941e060c15e44178042138c20b40038ada00840014309855a0c222abc0fb08ed15462ac8038807b010401e847a8a8f11b423c804287eb1bec20383f5172a1c52294c40f0071033e37d80ce8a4f153c62b45198df6123c0ae82e48a1f101c23e84f689df03e424783090cb211da257c23307250d4e0d482a50071038e2a781a08157038c05582190ffe04c4257430f85e20012055c0ab00710bce1a983b68157129c07184270a9e166c37d840f0c9209c462b828701560d646da895900850bb62078b068157153c62b835902ba016437d8c2315b202ac1ef8287028e0c3a142c5670df609cc0ae89fb0fa904161a3849881c7166c28780e3050a13bc5fc80e304320a1428781d701d2) (ReplayFast.packedGroup 6 0x1c7c5fc81dd0de6098405582350a7a1a4403081c3094612cc698833c80c31a440d4827903ce095c046879d0c9a297c2358795135e01841a682930416017220bc4b3187d104626585d3135a124451c43e3855a0e521e5c6f10be616ec6c241bd8072057e38f81bc81bf0b4c0af809d01bd031e06388de870f066446f434b804219aa19fc19911b10c4e27f8313078e126a19dc01b11a908de348800f0bce0d1c11b8976866328a4520866a8657069c69741eb83d61f7a180c30108ee03e400241eb9422267c63c8428837b1ffc0de83310656394208ac1eb04c20452195c1bd1206244437984a303862f9c6988697065622a426188bd07961c02195c1bd095a0cc421c832b069506f63ff81bc8657128c37981150d5d06f613081bd05fe0cc421c86f306763a3412b8165003638f43ef899f067e11bc195857309e90cfe21d83e286570cac0b286f308de0e1c3cc8ce90bba100c1568ad286770bfc37984a3038634c4249880313ba38f4334833b02d62dea0dec261066206f421c8e8d067e095a0dec0d10de6128c0e18d310042124c40189dd0cd20da40de82d481a31bcc068401785ba005a1dfc54b112d0cc63ff833086cf2394374800e80131bcc0048d30867f04540f5423f88de18a209ac4b311ce105c2088da3047e04d400c433186620d9c010833f08fe0efc47689111206151435643bf86ce0cfc237833104c200841df88fd11f612cc59243bf80420efc47388b7120a09e423d88d8867f098419f43bf8a8a1a4c33587df077e018a19fc33f06621bcc010866b0fbe267c2548d311b3512a601084a9044625f2254c5450cd61f844f5832b15e21ad219fc33f066200841b3891111ce23f445b827908f60984482447b8d22269c45185ad010e02345d6888c867f098419f40638d26018c457433f86620b5423d8223067d11ee3798d3086630cc41308367003618a4237800904a6088c23d83bd120629f413e854515250ef612984c514510cc613083670c5211fc23780090446138447683bd119d002625482610de6002419844e1860a13163ef899f092712cc109443d85fe23f4451850b12ba1192129ca4104a50d9e3ff81c30de6128c69884ad098600846a184c506ce124c21e890a89270084249866a86cf23141b388c6898b350c01082231222241446488b7069a12cc653876d1a961f7c0d185e512f5130e2518628897f19bc249c70f18ba1f7c2f38ee488f7233c4638de70bce0502129c91111920d3412941c38de6128c69884ad0826132c3ff81c304563bb44b784c3128911ae603857c873f0e7c01c4343976212fa0adc15b09520d0a227c5a519590cc619886b0845f088c117444b81f2123c23b443d896619ea018c91f0061105e4738d3d13910fee204839d082d098e13183fa882f0f141f544118ade2722004c33104fe28ec2378a670012024c1ee4401891e00121fdc0310c4502de25c80b71b45006600c85ee87c7239440d88e687bb37440538cba87b311742ab43d7938e1f821e4c0870df90efe13c8bfe87670f1400680b9817203e42fb436b990a31621b4c36912320ed43354369916e22345c28a8286cb071c4494253844623246b8888c83e317944d58c7c801307c46f28a8d001104e60b2844704a5018609c8060852b09e414a433d81d2075c6a643158aa214a451d85d30dde3192180c3c708e907be0f786c10c963b2a088c407050e2ce44bc81fd02220ca41f98ccb09ed0bbe59c8979007e0f2215ec0a306fa15543c783a10086026c0d5862684ef13fc283884a83c329344c8416b99aa19641014147878a165a075c00d08ea051c5394097812e249206ec325029e208c156800501f22bf205cc0f3167203ea048cbc1069a20041864021857a0784010407b8a0a2c42015c16b0931008605c82bb057a0bbc1b5809100562fe403d813b0042059422886e70ffa0374028812108f613142048ba080f702440158bf906d60bbc15e86e7037900ae048836b05de0af415d83d70056079c03cc44b07f615840108165062900ae04882ef057a0dac05c83d70ac201e405583010432089c005802103ba09e415d84c707661c9469f84b10fee11fc0b28451067a13d413b8051005613ba03cc3d7077e11fc1b284b1012202e410c822700160bbc15e836b00420aec1b485ab0ac2140c259816508a21f4c19e84f509e61ff4028807b0056102423b8e9509de194403c804301d206ac075834d0a7220045874365812202e410c822705de0af41b580210576059422887d300a205240a583bf08fe2984279840907ae0da42d5856100563a5402183fb01d60d94400848118f2033407443d786d60bbc15e82bb002d0efe1b582ef057a0aec04880b90432089c1df85ab002e05d21dfc0910172077413c81cc81730bbc1b582bd017207aa1d9c09103ba09e418084e70f6907ae37981eb123633a4204896e857f053c1e28d83001a11d40a382be862707d475182ad08d60f62185c3c705590bd62238563085a135c18941db831206ac0ed41d9831206ac0ec42c189fe059411082ad05820c9c74a42c182ca151c15c83c51b6a033402142b987663454002845d091e11d2110c3c7093634542bc41459046140c0448591078e0f1415680051b6a05120efc5eb07c90246048836a829f140c303856481230b040a788ab057a024418882ef057600842b0816508a2))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc005822304930dfc2d589190fc226fc35189eb0a8a08f2111c00b06fe16ac48c87e1137e1a8c0878545090609242d58222847f22dc0048183117a22ec00e823f115a054c43f8293163a1fdc4ee8470852711fc130cddf00d20ea2032c40702c60192124c00b0cd21f7c497899f055e118c39e827d1a5e296c0d3423f8012060c2ad88bb043b166c21385f31ac5060e459801d0832060c005800911760dfc44a8c610fc226fc2d586a3117a08b44f585490479060e0058009116e22cc44a8549117600740c1821d037d060e00488bb084e22dc2f9859b0df6060a10ec47f043908f62d581e2845b002c1bf85ab12321f844df86a3021e08c42418463044724643f089eb0a8a10da00cc4d3003108760e188ac83c7043c28683d5042210820e1c55908860a9476280230f5a0fc45ab826b0009060e456815f881e310a00ec0090016057c0ba8219003a089c2d581e703ba060c09d84811de5060e005801d02be089c5fc81e703ba05d40f188011dee0024005821900da060c59f81c283c7002c5f241c38d6e0f920c1c00b192a28d4157415f82be238c00e88e70042002447588af0b5624643f08bc1118200d4525889a82bf1c7c0af412d801604b20b3c66b0fce2c243f089a500622fcc089415f805a22f40108009116622ec00e88b70b560ddc1bf8487091210ec05bc6690fbe267c42987e1137e2bdc3f38b09016e044c1db820f0f0626c20a9c40504e60b740f1408f890e2472039c00b063e1224047863280c70c740c087d88057002c18f89c3021a01ca00ec01d03ba05d4015803902a6060c01c824702fe17cc13c840f0ab21bec31f859b0016018a0a9c009001609e40ba821901562a3c3d787f10df60a9423f86a9062207142898246823309e4152847f0187002c57140638e0a1c7200ec71f00390186005879c803b0184031802111c600ac0618e8d0306002400588eb115e185444d81190a92107c3f087e713d626fc4f68747192a00dc4f8801c80c3018c457802100560184010866b0fc226fc4688009001617cc4758559081e1bec1528ab70c7d044e005866b0fbe28444cf80710e9902f600580bc80c700b421d806306961f8400488bb0fea04c445640638876008403140f9902e19aa031c00b01f2109c031811311f6240c2e0866b039e1f843ef831d063e08f2089c0f90056044c0a9800b084e073c188815b85ba067a0a9c42704ea253a089c02b001619ac3f089bf05b601fa07cc02b0042002407c818311b903e6004890106c209043d84063887600ac1a58009001622ec3f089bf00fe0b6c456402b8e3e00aa030c00901f100ae0048021005608640ba81dd03ce06a45fc86fb00c217cc031824704e6156c6c2864713ca101c0b18065022603a2032c32907c5018e0048279043205fc0328039090204c2030c00b04f206a412b80ab046a01843ce8a5f0d762652015c0090042095c01585030be6018c0a988e311da221447580b504f219ac3f087df0df62f044978a1111822c7c40a8035075e05141a382331136151c2de89e5178a1bf46da816302cd054e016806282631bec2f985030ab2103c5ab87ed107e09ac021854702c62e5428784008207002446e40638056008412b88bd115e21fc05a866b1b461f7c03184b1125e0a0c45585030be60ebc2a386fb028a054c172402b8012008412b802b005a03e647188e511d61684116889b19c600d4460402d801633ea015c0090016008412b88bb116a22bc43f84270b8211140e7866b15221f8413e87bb08c6082c2c0401581f2146466185468017002c004c7ff0056130c01681030de600ac0ad801505fe08fc11a8697015605d400481d71931040e1a0802a805b00ac1a0815e805700b408181dd02ea1bcc2518d3101d20054123817f095a02ac0158248820700b44c4815e805b09840164065874a2bba016c02d02be05d40ee851b02be089c00a82470d8608d2016c261005a05d40f381dd002a091c18a806505920d4a032c235002a091c18a8065026203a2032c17f04f6329c3ac8aef06a500b60e1801500ca040c016871f1151040e032871f120500b60328103005a1c7c485402d84f21a5c01641038e3e22f2032c0150d26040c44a889b04f22264032821d10f9040e0108103116623ec471822302622312128c2ad000a05741c94223869a088c46a821d88a20872111c6f3002a22241118275081e1a1a081c0210d26152412882e7052609e40818b29134d040e13c817f0a921a742298a8f0b461d640814293802a38f403187de84a30a4c0b280210d26350c17088b5118e0d341e5843911ae307430682508797320c23242e19a861a4c01682e0843b059437982a5081e15641288a3b043a3192170c8af115610ec224429385c204c414942e18042239445a888b05c211044f687e108c90a4e6a18693005a22bc43f88ab08821122111c27b08820f5c33640d1822a143470082368057329c556401581a20054015871f11bd00ae068813101a20d041e584b30526088c06880150d7200ac13986f11a86156c20881a3009e06842f2821d02ba352c6588347081a25bc1ca44119a86008416681bd0f3a10446f3402b8de200aa208c7671a5d0f2e0e180d085270f2c06841c38de21042015c16500560712068c7ff01a106f63498416822b20043dd883c81a303440de8451022903460af80d10042) (ReplayFast.packedGroup 6 0x2c60243e38012264a1ebc00b1ced0f2e005845e86c300241b043c9801634fa1d9c00b1521039600580e4874b002c57243a3801633d2073c00b01cd00ee005803a8163002c05843858016322a1c1c00b1929073e00581ce86ef0024669436b80162f221b4c00b167d0d7e00485de86a7002c35e434b80161afa1a0c00912110c7e00586c08433002410c4315801222ea185c00911210c0600488ea85c3002448742db8012245a16cc00b08c10a8e00485e08533002448042938012176212cc00b0d410926005857c847f002c351422b8012229a114c0091199089600584270af5070e20980b9038607d6185800c8387070c05c81d19b6a2b7a0e1c4970765067600585b5086e1a8a0c1c6fb038a04e46da41058df617dc40940d79412010a04cc4430ab2103c0e182931b1e08ac11286470f5a05740ce40478fee00de005872480671c7c004800b030600cc01b8917120615142d5837f12321f844f589bf0d460c7c1ea800b0012245c48c87e1137e02c43ef892f0fce2c244f58545051a16ac60d8279008e1a3c30e4047870a1f145d885f0806f00dc02380330c2a096412481d10a860a8c04c810511890266004801d0886140c2348413089608fc4d180991e26278416c8d1f106608ac0fa822504520dac1e380d6820b00cc30a8037020a060c5e087e105310746005824904b200740238469006e06cc08284130066060c20c86690fc21f9c3ef89bf17822c244cf892f01622314225810d0b3606fc351831f0a223d3c66081d10c4909260058047020a00cc00e841904910966004800b003a10640198047020a00dc12c861507f223ec73187b90066185414c42598012002c30a8e630a8a0dfc48c87e113d626fc0f18e7683a317ac062803b03a100de082801d008e104c0198183083211a412c800b0012140c14886690fc226fc058861502f600dc462844b050e268c086859b037e1a8c2c383cf05b500de00580090a060a4433487e1137e02c44f5861502f616ac1bf86a30b0e0f3c1e880371982225c2f2823f050e0b6e41985e3078e0ab450f42598012002c14886690fc226fc05889eb0c2a007420c8e631cee01fc18f8511186a3302082c009020a011c019890112321f7c49787e113d6185446e814f001200742218469082601e47508993068e112c143823f143e026478982d8829f002430a849c820b002400e804708d200cc48089190fc227ac30a84130306229c7168bcd08962424082810c808f09640198183029e011c46a4269801616bc24181be84b3002446e8047830600cc12c814f008e185403c88890532099e56d8240829f15140a74259801200cc48089190fbe2844023807911220906259813c808f00cc0c18291008e053c44f800b0cd21f844df80b115fe1f7c497899f0fce2c2412081bf09060abc3c283fd1982293c0ef4241801616bc15582af0f0a0ff45f98258829f002c33487e1137e02c457f87e7161227ac2d5837f09060e1415787570f0a0ff42868bf10c4a05fc1334047801224040198291048100ce02388df003a00cc23480471222098400e803308d2011c0e18910821b053c65f41058b360e8a023c033008e041447e801d08d2098446a4105808e00cc0c1800b00120414134801d08d2104c20c82990fc21f7c4df87bb1782267c4978c951192043458e86a304f2293c2c383cf05b60b5403c888d12960d1c1708905047e0a1c50f85e285c3002c02e858085b7002c4df8bc11192043458e86a3059327ac0f14299862a19a2082c269003a0874005846904c21bec082866b059a0b8424c86f50fe20d1c4ea4105801609e437d82730ab61f843ef89bf0f7624bc35185a706220714441894b068e04141ca84ef11ae058c4f28c5684d3002400e84690531011e00e8033008e23f423482c8821b166c11f8426808f00cc0c180470012002c00e803308d2104c0c1841905fe243c32e88a30cd205fc3f089eb137e27b41468c95006e241411f859b163a0434210423f828a208c4d1848f0601011e005801d08d210640e182750cd21f844f589bf008e2f0464a823f163a1a8c2c38037113108fe00e84130b36109c28185f30b22051465788970862350c1e44047801211a411f403384d200cc488818304f2002400589170706109c00e88df04c211fc69f403385b6011c134866b0cd200cc18ac2d506d201e603c801c8067007410e8032820b002c37d82730fe616042f281e516ee343c6da815480670b843f8899f00660b3408281c680671bec13983a916fa09842f287ad006624ec0ae8b1485c3002c37d86a10d4611fc1888261038a0b3203cc2dd00f100660058a11133e12cc63e8071003108762ad821c808f0024487826905b619ac46e8153008d0b6e0c1800b0b6d0a66487826111b909a600e826912060a6447e82e10a8609d400482db12010b86004800b11fa24040df847f0593070c46a4299803a166c47e829311a909a60c1826906be1b7445442698306007413482990592150c17f827505b7070c23f8d8f163a09c43f8872716ad0b2600581bf08fe292c45181c311310a6600483a304d3002c0c1801d053219a43f087df137e267c49782c90b6a16cc57f80bd04d10b260048241848224da14cc59b05fe09d4149c6fb0ab2070c2078c651b1d08fe0e188dc821b043408782988307002400e8419117622cc45e81830366)) (q (ReplayFast.packedGroup 6 0x254055828506b236d425740ab815e01240008199012a0b340558309015e01240008095015608cc0cc82cd0cd61f843ef899f125e06b406985e518fa06ba069c15d00b21bec606854f01a6129406b859b039e0c441cc83930c7205345ca40d78a9e13c461140d38bb6035a055c0af0002025437d819901a607740558bf881a70b3433587e10fbe24bc0d681af0cd61f7c49781ad133e350c05786fb009231f42f28d850b36073c18880d3068e252c1b2409582ba1bec606854f09fa111c04a8563038a305c2114095888e01640cc854f004e038c31781c916821dd41a283030129038e223854f09fa24e4130814b0775000637d80af033230342a784fd0092041415882cd034200046da84dd0bb612940b182f104ca001431c8b9509620eac071865302de0c1c1a383130fbe19ac5fc8a3303510c4e4cf892f03de1b1a000c1a1015e066415882cd04660002184cbf9048e06a411c80e88003012405783090cd600040ee8bf901d20c3e259809086131bec2a787e10fbe26fc49781ad18ae166c2ed823f02c60c441c98a2b073106b616d83e3083d068605787ad0df6153c1398647080e00140d681a0815702ac07442b18f5a1bec2a784db0ca20d143ba8a0884c3153c27e8c2304c218da151c21f0cd6205c460426584660e62130c4a5127101ae4678893188e23b2024c0af00d601240ee80af04c2012401c4261843203a45e0876717f20a0c13081a8809302bc024806b80d609940dec14306b20a1c00a41438df6153c3d6814302c606f2132c6fb0a9e13f40b2826502860a8c23683350a8d0a8e247844b02a21944318853682871bec2a787ad028606f62ed863f0c8210345a341438df611e4194850f061d033e37d80cf1b6a0712035c6fb181a104c23482a3037a36d422582ad0f5a0014069826b04660e42024c0af00920b6c45e88cf17821f8423889c911260a8c4764049809222ac057828d116a0c2443f843f08e21f843ef89a5137e050c508899f062a01ac15888ae86130c5405782a304c23a34457866b00d61f843ef89a5137e267c50882b188de01c43a6834d0bda24ea0b4c2cd0cd60ac43f04049815e01240b4830102061bec207826106160f8c3434261881e1bec60e82a5091e11e42a387ad0d350126057830900921f8413081399d1a19aa024c309015e0a344df8bc1027201b446381ff040210ec4e482ab02261f7c024899f05e50c26057819905460c241668a88861302bc0cc82b1978222fa151c46908261bec2a786f50eea123c62b428d8a9e0ffc2dc8ae1167a308a132c6fb183a0594152847d091e151c132800484f70c4c2a342618df6103c3f088010cd6095c60e82a5096211e42a383530bb6179422d421f97822a220dec4690826101c23e8b9508ea176c1e083f4835f233c5e088bc820b16e408241a7817a117c1db41838a620aac0bfc48304b105a605781558332040a0a9c3ff1016308209cc3011782230208fc0b9065e0f1c14383088237125402140af8e3e02ba062cbc10ece0a0a057c03317f200cc0ee8219003a1bec08d821d04f203140748065030602bc0d483c9016a11fc0de82610599031637d80c482371bec18b40e5875e046a02ec05d04910316019821903ba2f043b38283035200740a980aa815f00cc00e846908260774139855b04c202ac074844b0f5a315c5bb86470546101c10f82ad1a1e0012055c2790ab609cc10c8bc1069a1d9c15882b31296068c05781a902d2111c09c8d0b023e374a031c03317f207740ba821902fe02ac11a8063051a1f2440080e5044e14f43da861d09720e8c1db87530d860312072c03303ba05d410c8235051a20043b381a70966071c63e84370bca128c0748155048e2e1c3d7878101c9069e00e803303ba05d410c8235051a1d9c055841308d2069c074844b0f5a0554224824682ab1bec01981dd003a060c139855b1b0a06a45bb82a3163e36d410f83471a1e05520d3c1dd043209ec0238adc82ff00cc5fc81dd003a06bc2568171043205d411381a7048e05fc17384b30b5614343d7899f0f02130e0e3843701c9069e10c8175044e16ac03181b304f207342418485055e1cf425b8803100a2ba458481a6896f31f41b481de82e3140c2098469089615d44d18005055a3cac0b844ad806608640ba81dd17f206bc11380e904f6011c54041af8066007437d81af0966128c0748065062f026401c40658be61bec139855b1b0a191c03289e4835f00cc0ee81750432007409884a901d22f0418b8767095a1f640bc817f048e156c0d78168895b17cc28181750432166c10e8593048e0794417834d0eb21dbc54544a988d2070a1aac4b70619069e3aa81a70c3a19cc12f41a78bd6077c0d383550561128e0ee80910431127e1b483b685e71134179834a8017002c62042fb80160bea19ec00b0d6d00f6005833c8013002401e41cd8012073224ec00b15fd126e005849e8003002400041bb801606ea0d2c00b034912460048f1288f7002c5ea407f801601fa0dfc00b037d031600580c488df002c633429d80160a72235c00b14a911860058a5a88bf002c52744538016297a038c00b00e1114600589f08893002c22944378016134a214c00b1469107e0048ea08537002414d437580120dd21d3c009074d105e0048f008823002c77a436d80120db2036c00b00d91016004849c87fb) (q (ReplayFast.packedGroup 6 0x4113806305222fe40ee82d502ea01e40d480c501d209e42d581cd090a120c03b836b18f901de28182790432179430c828706d612cc2d5831f096e0d1c15789e907060c740c081e5042e1fea00ec003043200041138063052200745fc81dd05aa05d403c81a9018a03a413c8171046a20f401b87bc80d711b427f85c3078a088415c403388da00ca028cb9f015201dc12680908067170c1fd402d87620f943ab806d04be1fe45848262803f1354001c71f0042000c18a80f90006055401940038042000a008c35106a9000e00f8003117a224c23887e1134a004466488ec802300b4001c01f000600cc0008011116e21fc44a843f08e2152c3f089a5137e22b40cc8051115d004600f800300660004008806b0332095c27287e10fce1f7c3f489bf13da038c584899f125e278c04f406b8022000c00f8001059a19ac3ef806b0053284402e40118006007c01980010052095c27287e10fce1f7c3f489bf13da2c244cf892f13c602540588011013f02c412b84fd0aa609e422f833d07ca0edc0368737110a226c5c4816d175e152c0d1812d174a03240da8262802312f444c801111a1025600084e50fc2269479a4029803e000c019800103320b3425e866b0fc21f9c3ef89bf13da2c244cf892f005205c406b80b108be0cf422883e5055e16bc0df83d10ce2186a014c00102f622fa00fc0030002007c01488b7117a225425988310a960ff43f087df13ba08c4629899f1156104424d88af01fe132423f847a8053007c01481c1005200b61c380328053007c0018033000200b4035819909ca1f843ef89bf133e02c424e812f005101ae00084bd005100b60198001067e00b200fc003003e22f44568001116e225441887e1137e26942a58033033222bc21d80518b8211bc0b3802b8b6202da00fc01f11be00044888003115220c43f089ed0a96114413c89bf01621f7c49787e7161200cc0cc88ed00da1d3c1f28bb10155007e0b280030066000404a801f097a19a43f087e70fbe26fc4f68b09133e24bc058827908be0cf422880511d1a00ac00081131941014600084bd0cd21f844f6802702f6059401984fd088e104c234842d08561324043809f07420a540218179117e112c439806b00a1007e04a8165000600cc000819909ca1f843f387df137e2c244cf892f016209e422f833d003e00ae1f2806d1136152c01582af079e16bc6da81bf08fe0f4430d85e51e6605140668b68812b0594001803309fa000432e802d0332111c2098469004e13242258cf900a20d140c6887300d714b423e8d00805b000401688e6803f00043e8817b112e20c43f089bf0162152c0198199194210ec008c46b02cd000e0358003117a21fc23887df133e1fa44f187e1137e269421f8033036622b400088b7067a0da41db87370e1a02d40cc801f115e0324237812c800701ac01980c700d600cc001801103320b3433587df14220904441405d84822232008c00304ae087c067400380060044166866b0fc21f7c4df899f02d20cf402e8171006a01b417d405d859a19ac3ef892f133e117c3f089bf01621eec10f80011106235c3388b1f0b3e0172008c033033204aa001c03303660004001888d0cd61f7c4cf892f016a117c05e801110bd01ae0198017115a00cc00b88df0066005c035809501a604a47468035023219aa094c033002e0b740b285550002111c2b182f702a604a423f8d8f09ae3a542cd83470ce2257a094c5550ac6054c22384fd0251054e0ec84c91b1e171426b412f98fa12dc30b817f055d034e18788be812b01ac0198017012a3a34069866b0fc21f7c4df899f117e00d4036833d05f5025616e85550ac611a42648de903b609b41a2406b80660004001866b0fc21f7c4df899f125e01ac04a801880d7000401980030cd61f7c4cf892f043e232405e87e1137e26940358905040204bc473813388de044a097c55509fa111c2b184690253132421582f50356062433b83a106bd00a613c866900561f843ef89bf133e24bc058833d08be00a208cc7e10fbe26fc4cf892f00da0cf422f83e4820b2ec409940f9805a0c02071c7f511cd035e00088d8805309a401440af8b621874107823e81570f9412d826280db02c4214806d055d024622585750009012e02583db0e721c44094832280d70b740b282c10b8a2da42a383290199012625c83510619000e0248cc700062362024c33f07190006010800109da02ba000c06b117a012400088ed05b609e40558bf880d701ac173800100920244067821903ba06a40ab81e6819f095c33584b30fc21f7c3cd899f098502460358049000202bc0678153012207740f3827909660864240803708f50246048831506da0c0408c81028123024433580f90fc21f7c45788e5137e267c4978095840212740d381828123059437d84391d1a31cc60e847f096210ec457827900c2200463e85e502be166c22a406b8002012430a809104ae025406b806a812b025410c40d784ae350c33587df09d60062048c0af051a350c024800101220b6c5fc88ed015710ec24080c28123024401c8e8d0156040a048cd43183a0a94258847f012203a431d82348123350c048836d01860c02048c0ab087622bc04888c081a73a3410f406b85b601ac45e4095812a03a2055c2a3025e22ba04ac1dd0352311c0f34001815e303437d800102ba) (ReplayFast.packedGroup 6 0xec1e540cf8002371c16982a90126027429540858002166c1d38523073a065c0c78085008502ae5fa8910813f0064488407b970a16ac1da405384fa027a00fc71f0002014c00f859b015601ec0cc801b056a033a03dc0010156007c2cd8053003601ec12b80cf8cd61f844df825900b7120402d407b8002006c055801f00a6015c03d40ab8002007c2cd8053019e03e414980750036095c33581cf0fc21f9c3ef89bf161224bc12c810f0232233c454890b122223b418c854b090e09f4157874f0bd202aa07cc001019e007c2cd80f900ea2da42e285c3149a040441682570cd6073c3f087df137e24bc12c8119119e23b444983190249046612b866b0fbe267c3f089bf00a604640938049020e152c3c3889a824f0efc464411984ae19ac3f089bf04b21f7c029810b1192230424380b681f30004067801f0b36014c00d82570cd6073c3f087df137e24bc12c810f01f20c6408c88ed1126049624380b504fa0abc3a7823b07c9046608c80511111033e000801f0b36014c20c819900ae104c248829305fe140c33481bf149a1f7c23f801b125e012c21281f3031605dc0d180bf119e22a4449827d1da502fe17f86690fc226fc11f87df125e06fc69780318cd21f844f588c9047a231200fc053012a00c412b866b0fc2269400f8d2700b723b406788c0803f0004018801f012a049427e855316b2148c526839d032e063c021845d139602141bd8b53017e016c396832e824b095c029866b0fbe267c3f089bf1b3603e408c822f11d904660858545020d038e2f3800f05d20922018c01f012a014c0cc803104a6038c086c9030a8a036a071c6ff077900c6000801f0332109c04a80530826110c2348b310096109401882ff0e1e097437f843d097e0144445403180020b442b081ab0309007e04a80530aee00c400f82570cd6038c0698041115223b42a58d6480831f7c5088040820b23045c68d6e81c70004029866b0fc226fc03a80d301f2031c11887ef04b1007e018809500a6066400f807b85fe19a43ef8a1100f6036e33487df142224bc3f089bf119e240c488889306fe09a405a827d027a121411d82b3196610ba03dc05d008308c41208880803f0004526800108861584281828913c212841cd84090cc6007c1f581ab1d7e01ea018c0010a060254018855316b2148c1d68a4d073a063c021845d010a272c1bd8b5308f211da018c09501c6095c029866b0fbe24bc3f38b090fc226fc4d2804105fe03e4085891111da224c5968cb3088a00c413e82af020a036a085c99f0092041c3c3806b1109041e028888c8083000404a80e3149a000416880e700823a642a340418a06041c02082be820f00041688dc70542061c0c8819a81f3014c33587e1137e269446788c911822e3446285c108de151405b40e7800211740c389c481c7000428181990826293432d80d70886090c234866303e6062c29a859281af104c2818041092e0afa069c1351221033e11888e6819b00042a98b5909b2148a063cb8d0b5608c448140c5800213f477f40a98a8e123c1ae40538e3e014a04fc349129500be000855909fa3bfc69c804308f200ba029c00100361bec04c8257081e156433587e10fbe26944df899f125e027c05484fd1dfe34e402180530b36096423f8b95096200bc24088ed0dd207ba017c0010ab213f477f8d390086058c37d80990a32143c3d6800504d600ba029c0010ab213f477f8d390086371c0c981630df602641068c57184617940c7829f00a6049423f854718fa1072054c00100361bec04c82570cd61f844df87df133e027c213807f039e11fc087831100d2008c05483190162049c28c84810906239415588ed017b113463e40b18ab21eb462b8b5706ee09ac1388043000a0f9c5b240a9802e23044638897118a170464d817d08c501a600083a900d236b204fc6fb013217cc098815f0b36279412c816308fe120417288ed05c6230204cc0010132015c5be409580360002046c66913820f5a030c27d00c101e600b88c5033a118a039c41308d201dc039807900db00041d0851d00d901e600084690826145203bc00108d2058c19c80a3024a0a0404240738002176c5bf86570a02336c33184310a2e25fa036ca4d01363a22035c43f0fb60a0a031c27d0709008601081331181014623889310505012e00084430cc5011e244831b08ad00b600b84cd0216106a010c001118222fc220801b1101007e0008191030e363c331401d820e2d2200bc28b0003008438f800080070c9c4c140018002000c5fc822703ba086400b84b3003a079c13c801f06d60d4a00fc27909361d9c400803b005a077a00bc003003a079c00b824700022fe411381dd003e12e413c81a5008d007e001800117f2014411a822705be077200ec00309aa007200bc003003a00045fc80510a7a08d410c84a7044e077400f80170071011e13c821907ca00b6023806c802f086413c81e700e606cc28480170352095c04680b501ce0c7416f84b9005a200c3958ae905d6012a016c219067a0bcc01687b70a99014600e806302e201ac6da805104420434156827b09dd01460358db50b8a2da42a3816301e60494066805080c7000c0008bf9044e077410c824f01d206cc5e08767100201241a783b10e820caa00ec00100062fe410c801d00c608d429e82251479018e00e80030432)))) (q (q (ReplayFast.packedGroup 6 0x1f7c4cf87e10f76038a029c017119e232446088c703fe179c0578eb480a30abc17d40078686001a020c71f0002007c01d801107de12f402c82b50cda1f844df8061047e01440df8483090a01043ef892f133e04a418c8493055e014c449405d80ba2442020c0010022016415a801f00760fbc25e866d0fbe01442bb8dc500810186000801100b20ad400f803b07de12f433687e100da37140308d6680db00040088059056a007c01d83ef097a19b4028806d194a359c11888d880db15dc3ef80590083027c02088de80b3000416984470ad50146000803b0276007c00883ef097a01642cd81bf0cd21f844df823f021e01dc5b4841308d2080c20c81290632144402840598002104c23482030022007c01d83ef097a04ec33487e1137e01dc20c84fd16fe026c02c806700da25cc0df823f0742043c02182070a220284028c0a519822c5c02888de814b04ec08389108143233c46488c70bce330204dc001086210b428e85c680db00040088077003e00ec1f784bd027619a43ef892f133e104c234820300b232946b3892317ea02d458b810680b3000427e8b7f0826035c02c804300da07cc397853301f9019e04d800080b3000420986f70c02046c218403b8002004400f854f051a01cc01380a5199a019c46f800500b2166c2ed803b0cd61f844df812a80b3000400f80110a9e02946668067051a01cc46f80050a4e01640d88e8d03e2013a002c00100f2176c0b186fb0672153c062854700e6009c05e85190a1e00141358395068e0b942588e8d0cd61f7c4cf892f142207bc05040a9802e0bf446040a5800200442a780c509fa30346e3804301460a0407f8d8f02c62934065865b19ba149a050c0010a9e33340338073004e03142a380790bb60ce40b180bd05ca12c45f540798a9e13f42908e8700f1019e00080730a9e13f433086e500ce0ee203cc54f09fa148406286fb0a4e123c0ae80a907be010a039c0010a9e13f41e64067836201640fb82448077000421c80df056900c60008c0d1b8e153c062804301460a0403940118e3e0044018801f05aa19a43f089bf0fbe267c38789eb00f219c44914011802200c400f80a1053a2ac4008801f0062028413a86690fc227ac59089bf00f2109c11f831906360c443ef892f133e0a7423f80270c2a00ec02480bd014a07fc03340bd80021bec16981e902ca09ac138850f072600140a4848f01aa054404e8b7081430044018842700021bec139855b05a2007c05080010622371c0e7843905961bec0b2840d186613ea050c19f1b5a07e4012815d051e048a008c01f01b609d405086150062109c33481bf0fc21f7c242848313d626fc4cf892f00f208fc18c82ab11be004405e803a8143007c08080db003e09d401884270cda1f844f587df125e26fc20c81cf037e01e4188847f01422c84052c031084e06fc06980a48143000420980a1148633542188caf01d5036e00f8101150e036a080c00108160b3206dc031084e08fc18880be81a719a416487e080cf019c15540c791ae2be446a4079884e01fc11f810f118a0f5403c40bf8002015c37d813e8063140c00f80bf020205cc1e9801f018e3a3405f82d50cd21f844df89a5006215dc6e080d30209031e05f801f020205cc28183d30002007c05f82d50cd21f7c497899f0fc226fc0188577019e031c0df823f08fe0c44086816b01b50436000801f05aa19a43f089bf018e08fc18881bf08fe05ac0204101803e02fc16a8669006215dc08088bf1b8a034e3f089a51d1a034c1188dc08203371400081b3003e02fc16a86690fbe24bc4cf80310aee033c0808903021a0dfc08e847f0405040600f82d50cd208c400b82231189033e488803b119102fe0008031003e1c7c067859b0b7a27946e380bf1d1a040413a866d0fc226944df8dc1025735bc46841019c220002067c71f0c2a00c42bb801f017e3a3409282750cda1f843ef89a50032370205fc001003e03e413a871f0c2a00c42bb86690fbe102c166801911bd00c609d80cf003e0b5433487df0fc226fc4f585770202166c095813b003e237c067801f05aa19a43f089bf0202166c12c812f047e10640188319021e14440b987df125e267c3f38b090aee00ec30d85e5009e068c05f4031803e0b54018412f800204ec067801f05aa19a43f089bf0202166c4f587df0aee015c095ce8d117e04ac55241018276033c00f82d50cd21f7c3f089bf13d615dc0808e8d025204ac48886ab120504ae497899f009200ec3c388e3001709f40054129803e22fa093ca4d0001040609d80cf003e0b5433487df133e1f9c58487e1137e106409381010bca39a4518837f0b562fc4057823f07a2161a093c0010233035c20a40cf8276046409380cf0b362794095801f1d1a09d433687e1137e096423f88df003e081409484b10df613e2095ca430001033e000801f02323a3409382750cda1f844d285f30c2a04ec28185770b22164c1e2887702de29346e380cf0a8219441538087014e343400f8e8d0cda1f7c497899f0fc2269409484b108ee11fc01d8ec88253007c74681eb0cd9049e000801f05a2156c13988211b8e04942df815b004a37fc0cd41258be626f208cc0010be6104c07c81010b7a279405184951a3d0406000850301ae164c43b8a4d1d12028c295809a81f300042f98057137900ee13e834d08c2) (q (ReplayFast.packedGroup 6 0x3ae416800081c732ec00040df8f7e000206dc78f00010366394800081af0ce400040a38146000206ac9250001034e1508000819f005c19040cb854e000205dc325000102de19b80008157062c00040a9831e0002052c195000102760c38000812b0b44000409385a60002006c5470019018600084690826080a006c00104fe003200dc89b0a92238a006c0b90036003202ac7e113d61b22028c1e311c5003622e800d01220f142c440478cd6270403f401b800202e40fe8b9f0a0e341c2de814680270004003827f064a0b4c009852f0711004e00080070026015402880470036040a028c00105a60c9409d89b706b60d8c43b80d905520e3c04e815909a1011e000801300aa001c3eb801b00a22364023848114e20dfc46a4047802e23b4471804704590146000833b0002004c02a800700361f5c0308051060a1f844df82ff11be29c446c837f0b5610a424480b680a30004003801b00a1018617f889b11da238c02388e710620dfc2d587e113d626fc11e8af680ab000416b81030002001c192805506b61b9c14b40558002004c16b80070fae00d402a8e8d09020b5453640558002005c00982d705aa001c3eb803505ce018418287e10fce27ac4df8b0900aa2c8403f83d70912121c2318671042202bc73d88fc80ab015400340618002001c3eb883480ab0004192805501b9004e054801301260004003801301521f5c1928095004e09d405281e9008e359403040a98152025408140a98002001c00981b90fae0b4c1928095004e09d4052866d0fc21f7c4d2899f02ca1bec0f48393068e01840e38dc0814b000400380518fae3a32009c001000e0b4c192819e800f1c7c003801300a22dea036c89b059e2212028c0010026001c00d8a70808f0b1444d404180b611da01dc607078e203a009c013000e06cc036804714fa01dc020803b1482095c00e8839066216ac1d285450fbe01ac2448487133e0c641a7848b055e2b1458d4047800201b416b801d0206004c45f88df1d1a0c143f087df133e26fc46c8cb3069e2344214804700a101b60008013000e10641f7805314fa01dc41c803b148216ac2a2806d13020b341d2806b06360c641188421079e1052036c001000e014c03b801314820fbc41c85ab14fa0aec04c87f1133e01b204cc001163a08fc23f831100960784756406d800e014c53e803b069a0b1c0098a4106960d9402b8b16807700ec003404980921232035c667138208fa02bc00100ae0462029c0bb0001004e00080070576014c5bd80130036102c0b2806b0a9e031468280990bfa1eb4052840d0e3605440a5806c814b00040b28b4d00861b2c04e8ddc8133153c37d8099081a173431f40998002153c68280c5169a20b46f68653199d01ae000800700a62dec00d840b1d1a059437d802717d2024c15d827500d6199c03087e10fbe0e641cb89bf133e0c446e38347047e1034582893a80a7000400382bb0ab609cc37d80a114fa01dc04c80250956191c32487ad00a6015c1f4815d040a2f6a04cc00100e6087437d806916fa0ea404c83111b8e0fa42f287ad047e082428c40a180021bec139855b05ae102c24c819f1b8e10345bb8c330f5a05340a8409b9aa20002049c2c5045501de163830a80eb00040d58c4c80db024c6ee406b9d1a199c3f087f511a1018e11582cf06150186000840b04d609c402d8547017a3b540a8405b88fa1002029c0011b8e36c46d6828f04aa1b7a020c2c7110900ee1638880801700041688956800f1c7c0038103000e002c01d82e105b608a40008075003608ac185854b00d5002e003803b05c20a6448c87df125e267c16d822918f22fd421a800a8077001c01d8229060209f41d9403b800e007e08180118df60262003c0410076007c09c87e1137e001c09d8dc509822ac412c4007803e00ec02081390fc226fc003859b04b2016c003803b00a6105c2cd80410022007c11f8259062211fc03684bd0cd21f7c00f8041000e166c12c8053047e3a3403181290632043c030899f12162394429811280db00042aa8dfd0b0a2aa414d80ea80c700ec00f88d880a7001c020803b0022007c2bb85c50b863a3433587e10fbe26fc4cf892f1422033c00e8021097a04a408588ed1126123413e8ad50e9e1ea425d402198ee000200ec00109fa15541e64007803e237c000803b0082007c008837d097a19a43ef899f125e1f844df801d04b208fc08780070fce2c24029831900420d3c1b38e8d02250086488890511ce02ac1098487026e0bcc15540078002007400f803b00220df425e86690fbe24bc4cf87e716121f844df80410aee033c0948021115223b4246827d0e9e001a010c001003e00ec008837d097a19a43f089bf003a08fc094831900823a343ef899f125e15dc0678259021e0d3c08988d0803b000400f803b00220df425e801d00c6359a00ec001003e00ec008837d097a19a43ef892f133e15dc06785af0b62007434f80210002007c01d801106fa12f433487df133e24bc06787e1137e10cc46f8001003e00ec008837d097a19a43ef899f00930d3c24f40218cd21f844d2804101510076000803b003e00441be84bd0cd21f7c4cf892f0aee033c3f08771137e1cfc01088df133e0d3c02483b7003a0aaa010c001003e00ec008837d097a19a43f089a500821f7c4cf89bf119e214c010406191be) (ReplayFast.packedGroup 6 0xc0422080770cda1f7c16d8a110482001c05d8031000a0b84009830b00560c0422080770cda1f7c4cf801705b600ec1a0800f068e0354053814901f500c60098005061600ac180844100ee19b43ef8a11002e004c18582db0482007a015c00502aa005a00fc013037a001a002c0050576005c0098007050e055c5bd4005803e005c0028013025619a43ef8a111aca00a602a88ec803f005c0cc88df002e0664002801f002619a43ef899f001600a440d88d68017001c143800b0176153c60680c50086028c0a480cb01fe137428f8678800b005c0038287003e004c334812b0fce1d1c58487e1137e2694173800b0056242c454803111da11bc0028911172610a40838c9f0376179407688de8063005c1c3802b800e005c05d801f002619a409587df133e1f9c58487e1137e00c4022805d00c619a43f089bf134a11bc21487df133e0cf4015811280c7001c1738f3311ca02bc1b48b9315560bcc0878779019d017600986690fd2278c3ef8a11133e1f844df89a5002e001c48288e7111a0da42378ad505e614c42588737037e04b423f86a7010e05241ec40458062007c00b8005802600bc0024031802e007c33487e716121f844df8419033200c446c88d717262aac2cf85e7021e02bc2888cc0805b004c441401f802619a400b812b0fc22694016801f070e3702016c017000e004c334812b0fbe28443f089bf134a0b9c027801f00ba09a4022802d00ab004c1208884808b007c00b86690fbe001c4cf8d73017613f41438333000603c46c7804502362da2022c28701760c1c06a8045066613f42c880f51345007e0038017015603742cd85c316d206fc00f80f308fe07d2027c28700160ffc2a785f302de013a016c4cd1ade0854016401f9b6a0a1c56f830701e631ea00bc71f002e004c185801f0602110404080550cce1f844f5840480ab005c04082db00260c2c00f830108820a6402a808d0456018c23287df1422005c00982410615023600b80070176022e034810280ab1bec00b834100260c2c00f830108820a6402a8077045619b43f087e913d6278c54f844f134a004c18583010882381c233810901161a9a040c007002e0b6c009830b003e0c0422086670fbe2844120803b8a06052c14380ab01ba0244600854700760ab200fc71f0102005c00f82e100260c2c16d815b0456018c13388308103005c00f82e10026001c0b880810456018c41887e113d6053a040c0bb082611a4020815301f5007e00b801e80f712a400340178e3e005a036c0b1002b0d6400a4055800e02ec00982870ab604fc04a827306ee059c17c8251023a17f45bb401982220bba00bc007002e004c02a82570cce1f7c4cf87e10f76006403688ed11c623940b588e680db004c00c805504ae199c3f087e71612005c4df807f07ae043c00382e7090e041c107807b01010106143824d0081005e04680190026015412b80b31aca01b447688e3002e239a059c0070026015412b86670fc226fc0a580dd0b36096423f8091015702ec22e81fd173e0ccc239864f0559027e2818287013a06ac70b408d8032004c02a82570cce1f844f587e7161226fc00382e7006a02546b280e700d60f5c03f810f090e041c107819d010323ec1fc838b11f901ee333807b0fc101ae003814b01ba166c12c847f0121015600c8013000e0b9c035842700aa056c5bd809f0cd206fc04689030fc21214241810700f727ac4df819c80ab01ac00c801302b62dec21381bf052611fc209800700aa110c02581330a0a109405580f710e6036402d8d0080d70064009800705ce15dc040815b00f62dec04f8669037e22a444989110fc21f9c3ef8485090610fc4df8b090e8e284403584b5020e084405980ae813f00640098b7b0cd21f7c508805d017e004c5bd801680f700640098f1500f6199c3ef8a11013e16ac05fc241111102060b88006801b140c2f983af0019014628185f3075e363c221804b07e20bba00cc013000e0b9c04082570cce1f844f589bf0032109c03f806b021e03e40288d650906238c47280bf113501460098081003203e40118257084e01ac33387e1137e01fc087847f13d6001c173851900a2121c08382110162031a07cc01304ae109c03586670fc226fc03f810f000e02ec1738095006a01d46b28487020e081c072c0fb02090066009808104ae199c3ef8615000e15dc28185f3075e00346b2801911d902060408427002201560098055130102fe22781068113001c05d80be8103001c05d80130a0617cc1d780f916f602242cd85bd13ca06fc08c80a308fe02040e1833305de0dcc0884089875e025c04482ad0102028c072414b86ae07ec0a5415b800e04a605d809502a6056c068c1290101005e00b822c80030344000416b846e00020b4c2770001059e1ee800082bb133c00040dd81ba000204bc0970001056e0f0800082b30af400040f181e20002040c081000104fe09f800082af255c00041538b1e00020a8cd7d0001052e1b1800082930a04000405f80be00020a3cefd000105160c9800081830304000413d875a000209ccb4d000104de4b88000826b26dc000413396620002097c37d000104ae15a800082530cb4000412385ae000208ec3c30001046e66e80008233072c000410d84de0002085cead0001041e00b8462820b1c5c00041018fae000207ec3790001))) (q (ReplayFast.packedGroup 6 0x2fe409482ff000205e401c841308d2112c14380bb0196028c0a880d30886109402581ed0a5a21cc02d840306e10046001800700160014007800917f214f4056400f8006001411a400d8006001c0048005094d000e0028003073e00145fc8007000a003414380030a060044259800f03ce120423d879715aa06a404981470b86033401c400f800a004400680030a0604040d4812b016a14ec0a083470bca003c04b4011807600360028003073e00145fc80e9069a004c0088039000a001c0f384810006154c12581c70b36201c0068256802300140018011048e01640d4812b0471004e0028bf901d200e400280030022091c2a98199006604f409381e701d606a4161828315d2004a001cdc5000a00e40058007000a000c0f3801917f205840ba40038012001c005800517f2006400a84b302ea16ac00882ff048e04040d482c300060d1c691821a800702ec221828700060ccc026401980760056002801903ce03a45fc81d700290066002801901d22fe40eb834d00f9006600280e917f2006403081a8803300240028007001610640ba85ab00220bfc12380b505862fd43b389eb137e09640f18af68023001400886d50071004600e8005007200145fc80190036079c0038005002235bc3fb8797024606a42598ad4803704a4002800700322fe400880e90036079c240898e80370014074801917f20d3400d805303520b34519401b800a00645fc8007012a00440e38801137e026200cc00517f200ec00280e900ae075c00281e7002b00dc009c00b000e1fdc40180488023002c00380050b3616ac0978174801b13fc09e8521073a0082005c009000a089a004c00909da001401c8007000a2fe400884b3001a079c240800b001203040094011800a002c00686fb001201cc123854f018a151c008802700f2176c06b8163017a0b940d4851909621e2c0a180e880230024060802e80170014004800d04ae030401c4009800a00245fc86610bf60fb2004c0050072001400380110966002c00681e709020024009c1a90f122b52004c007000a004c207801100161bec00681e70902024c15280091afe030c4dc81d707c202ec1284013800e00142ac80110966002c37d800d03ce12042f983a916ae091c135801303522b5411c879501d21e6c00c82d9036203846d382ad01a9004e37d85f302be16fc2ac81270fda03aa005c0050df60034008843904ae024c0b2803918e6156460e871f001212c45fc800b1372315c0af814d0bca0e4c05d803c801700140068257012600e4207843902ca31cc6bf871f183a156405086fb002217cc00587ed03a604e2008c0050072001400881a9001a04ec5fc81310026091c0118127058602c400a80e903ae0d34229401382620044006806907522df405b87ad13721462008c0050072024c2078c1d054a35fc02d400d800a004401c400b8296103c05d82870df6024c6748c1d04a200241fb83f302d22cac01f805e800f0864002c007000a003400582e106ea152c06f822a8017007c00285430036031427e800d000e040c69c80430332004c02781630df602ec00582e50242045c0a480e28017006c0028543018a13f4006800701be040c69c80430176002c55981450df6058c1788287177611646d3872306de01ba00fc01b000a150c06284fd001a001c0818d39008602ec0a286fb18460bb4054836f01de074200dc00d000e02ec002808b06c1002e00d800b003d006e00380bb001a00141b0808900d200c2006c01b001a004c0038287017600944b58135014e05240414025802600940068b7b005604ac33587e1134a349c009802516f6001c05d802b007600b401485c1006900a60148025000a2e042fa4035802600940068b7b0256073c00382e7005619ac3f089bf134a11bc083820f041600143ef8a11133e1f9c5848071006a152c45082f30bce01063c18ca2806b004c006812b004a2dec33587df133e00ac50880710fc226fc4d2846f000a1fa44f1892f0f7600a444688a3120a02d456a82f30e6e04b406481b7056e1aec2bf402d800e00140128029097a003427e8543050e166c042815d0a4500ae014801b004a137c0024029800e2acc015801b002600945bd800d025619ac3f087df134a284469380288057003400f801b801a00940028199001612f2006c025000a00ac00d801304ae003413a82ff0046001c1438b7b008e1204036402b804a001413a801105fd003601280050056006c009825705fe2dec006402b804a001417f82750026008c003805100f500960168025000e029409780db07ce03f4009802b1b6a00d420b8166806b001c052812f01b60f9c07e828702ae00142a181d9026d009600380a5025e036c1f380fd002606640128158805b00ac002815b0702004c12b802d000e02ec04a83310fc226fc03f847f0902039c02080a7021603ea016c02b000a004c003809f005a095c1c083310fc226944df801304ae349c22e806a805b001c04f806701a100ae00380df0026022412b8007006a00ac0188481008a011c163802c808b01940034031800a150c04a8013004a043403a800701760394009809501ce001c03a80bb050e02e4092811f13ca2d4c04d402b800e02ec034401781f60572006c66b0fc2001c3fa800c800b1c7c002400f89fe0a1c05d833301e22da4600811a800b004c002830b0056) (q (ReplayFast.packedGroup 3 0x5d408a881a80030024001800d001e0014008828701762fe429e80010ff21fc40ea899f0e6500060048003000a001c007800b001a00040f3801105ce2fe429e8b93155610a408781070416083c2bf800900060014007800b001a2fe429e81d50f7620143e4836905e60102008c0050016003c5fc80e903ae0dac6074001800a13540028009000e0034007800b002203a40ba8bf90026079c00a824705fe023c000817d002e1fe43f881d5133e05aa00bc005001e000c004800702ea29bc1eb8489020d0056002801101d2000c05d8287002a027400b4015812a0362009c009001600140068003001e0044074829302ea) (ReplayFast.packedGroup 1 0x71f000a002c007800717f2000400184c703cd000e00284d5000a002c0078bf90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475536 : (runProg 6 (evenMask 217) (s2475536,get4 s2475536 0) p2475536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h33 h35 h43 h58 h64 h91 h96 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475536 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1053 u69 69),(R u112 Z2039 112),Z2840⟩,⟨⟨(R u65 Z411 65),Z4018,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1251 121),Z2335,(R Z3100 u122 122)⟩,⟨⟨Z633,Z4151,Z633,Z633⟩,Z1468,(R u121 Z2523 121),Z3331⟩,⟨Z863,(R u96 Z1627 96),(R (R Z2725 u37 37) u49 49),Z3620⟩⟩,⟨⟨⟨Z187,Z3930,Z187,Z187⟩,(R u70 Z1095 70),(R (R Z2140 u41 41) u58 58),(R Z2883 u64 64)⟩,⟨⟨Z463,Z4043,Z463,Z463⟩,(R Z1317 u122 122),(R u112 Z2366 112),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u70 Z677 70),(R Z1502 u32 32),(R Z2588 u122 122),Z3384⟩,⟨Z897,Z1736,Z2758,Z3739⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3972,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1132,Z2239,Z2907⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z4079,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u27 Z1379 27),(R u112 Z2412 112),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u71 Z721 71),Z1525,(R u115 (R Z2646 u99 99) 115),Z3505⟩,⟨Z976,Z1880,Z2784,Z3816⟩⟩,⟨⟨⟨Z315,Z3997,Z315,Z315⟩,(R Z1187 u32 32),(R Z2300 u37 37),(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨Z580,Z4114,Z580,Z580⟩,(R u96 Z1420 96),(R u112 Z2472 112),(R u96 Z3297 96)⟩,⟨(R u112 Z778 112),Z1575,(R u115 Z2683 115),Z3569⟩,⟨Z1002,(R u70 Z1946 70),Z2804,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),(R u112 Z2048 112),(R u115 Z2845 115)⟩,⟨⟨Z433,Z4025,Z433,Z433⟩,(R Z1263 u91 91),Z2348,(R u57 Z3106 57)⟩,⟨⟨(R u6 Z648 6),Z4160,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1477 u125 125),Z2541,Z3339⟩,⟨Z875,(R u96 Z1631 96),Z2733,Z3707⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3938,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1102 70),Z2161,Z2887⟩,⟨⟨Z471,Z4047,Z471,Z471⟩,(R Z1321 u122 122),(R u112 Z2371 112),(R Z3183 u58 58)⟩,⟨(R u7 Z691 7),(R u96 Z1510 96),(R Z2593 u122 122),Z3390⟩,⟨Z925,(R Z1744 u97 97),Z2762,Z3750⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3979,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1146 71),Z2263,Z2911⟩,⟨⟨Z552,Z4086,Z552,Z552⟩,Z1389,Z2424,Z3257⟩,⟨(R u71 Z729 71),(R u27 Z1545 27),Z2662,Z3517⟩,⟨Z983,(R (R Z1900 u69 69) u97 97),Z2788,Z3827⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4005,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1196,Z2309,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z607,Z4120,Z607,Z607⟩,Z1430,(R u112 Z2476 112),Z3301⟩,⟨(R u65 Z824 65),(R u96 Z1615 96),Z2687,Z3575⟩,⟨(R (R Z1027 u5 5) u17 17),(R u70 Z1951 70),Z2810,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3904,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1074 6),Z2060,(R u115 Z2850 115)⟩,⟨⟨Z448,Z4030,Z448,Z448⟩,(R Z1291 u58 58),(R u112 Z2357 112),(R u57 Z3116 57)⟩,⟨⟨(R u70 Z661 70),Z4164,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3353⟩,⟨Z882,(R u96 Z1635 96),(R Z2747 u125 125),Z3715⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3946,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u7 Z1116 7),(R Z2168 u122 122),Z2895⟩,⟨⟨(R u27 Z480 27),Z4054,(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R u27 Z1344 27) u59 59),Z2382,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z700 7),Z1514,(R u115 Z2627 115),Z3441⟩,⟨(R Z945 u91 91),Z1839,Z2768,Z3776⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3983,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1153 71),(R u112 Z2267 112),(R u121 Z2937 121)⟩,⟨⟨Z564,(R Z4102 u36 36),Z564,Z564⟩,(R u96 Z1412 96),(R u112 Z2464 112),(R Z3261 u125 125)⟩,⟨Z739,Z1550,(R u115 Z2675 115),Z3543⟩,⟨Z989,(R u6 Z1920 6),Z2793,Z3833⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4009,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1204 96),Z2317,Z3083⟩,⟨⟨Z613,Z4135,Z613,Z613⟩,Z1453,(R u112 Z2482 112),(R u96 Z3305 96)⟩,⟨(R u65 Z832 65),(R u96 Z1619 96),Z2692,Z3591⟩,⟨Z1035,(R u71 Z1994 71),(R (R Z2832 u39 39) u51 51),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3916 u36 36),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1086 70),Z2117,Z2866⟩,⟨⟨Z454,(R Z4036 u36 36),Z454,Z454⟩,(R Z1295 u58 58),Z2361,(R u57 Z3123 57)⟩,⟨(R u70 Z670 70),Z1490,Z2579,Z3376⟩,⟨Z892,(R u96 Z1639 96),(R Z2752 u125 125),Z3722⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3958,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1126 7),Z2223,Z2901⟩,⟨⟨Z501,Z4060,Z501,Z501⟩,(R (R u27 Z1348 27) u59 59),(R u43 Z2401 43),Z3211⟩,⟨(R u7 Z706 7),(R u96 Z1519 96),(R u115 Z2642 115),Z3472⟩,⟨Z972,(R Z1848 u99 99),Z2780,Z3801⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3991 u36 36),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1163,Z2276,(R u121 Z2944 121)⟩,⟨⟨Z576,(R Z4109 u36 36),Z576,Z576⟩,Z1416,(R u112 Z2468 112),(R u112 Z3293 112)⟩,⟨(R u96 Z771 96),(R u96 Z1563 96),(R u115 Z2679 115),Z3563⟩,⟨Z998,(R u70 Z1938 70),Z2800,Z3840⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4013,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 (R u27 Z1220 27) 57),(R Z2326 u125 125),Z3095⟩,⟨⟨Z622,Z4139,Z622,Z622⟩,Z1460,(R u112 Z2486 112),(R u112 (R u96 Z3309 96) 112)⟩,⟨Z845,(R u96 Z1623 96),Z2704,Z3598⟩,⟨Z1043,(R Z2005 u99 99),Z2836,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1054 u69 69),(R u112 Z2042 112),Z2841⟩,⟨⟨(R u65 Z412 65),(R Z4020 u36 36),(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1252 121),Z2337,(R Z3101 u122 122)⟩,⟨⟨(R u6 Z638 6),Z4152,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1471,(R u121 (R u115 Z2525 115) 121),Z3333⟩,⟨(R (R Z866 u2 2) u17 17),(R u96 Z1628 96),Z2729,Z3689⟩⟩,⟨⟨⟨Z188,Z3932,Z188,Z188⟩,(R u70 Z1097 70),(R (R (R Z2141 u34 34) u41 41) u58 58),(R Z2884 u64 64)⟩,⟨⟨Z466,Z4044,Z466,Z466⟩,(R Z1318 u122 122),(R u112 Z2367 112),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u70 Z679 70),(R Z1505 u32 32),(R Z2589 u122 122),Z3385⟩,⟨Z898,(R Z1741 u97 97),Z2759,Z3743⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3974,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1139 71),(R u112 Z2260 112),Z2908⟩,⟨⟨Z527,Z4081,Z527,Z527⟩,(R u27 Z1383 27),(R u112 Z2416 112),(R Z3237 u59 59)⟩,⟨(R u71 Z723 71),Z1526,Z2647,Z3509⟩,⟨Z977,Z1881,Z2785,Z3823⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3998,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1189 u32 32),(R (R Z2301 u37 37) u41 41),Z3052⟩,⟨⟨Z596,Z4116,Z596,Z596⟩,Z1421,(R u112 Z2473 112),(R u112 Z3298 112)⟩,⟨(R u112 (R u96 Z781 96) 112),Z1576,Z2684,Z3570⟩,⟨Z1003,(R u70 Z1947 70),Z2805,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3898,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u6 Z1065 6),Z2049,Z2846⟩,⟨⟨Z434,Z4027,Z434,Z434⟩,Z1269,(R Z2351 u48 48),(R u57 Z3110 57)⟩,⟨⟨(R u6 Z650 6),Z4161,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),(R (R (R Z2562 u34 34) u49 49) u58 58),Z3341⟩,⟨Z876,(R u96 Z1632 96),Z2736,Z3708⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3941,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1103 70),(R Z2164 u122 122),Z2888⟩,⟨⟨Z472,Z4049,Z472,Z472⟩,(R u27 Z1328 27),Z2372,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u7 Z694 7),(R u96 Z1511 96),(R u115 Z2621 115),Z3434⟩,⟨(R u115 Z928 115),Z1745,Z2764,Z3756⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z3980,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,(R u71 Z1148 71),Z2264,(R u57 Z2925 57)⟩,⟨⟨Z553,Z4087,Z553,Z553⟩,Z1390,(R Z2434 u107 107),(R Z3258 u125 125)⟩,⟨(R u71 Z730 71),(R u27 Z1546 27),Z2665,Z3519⟩,⟨Z984,(R (R Z1901 u69 69) u97 97),Z2790,Z3828⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4006,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u96 Z1198 96),Z2311,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z609,Z4121,Z609,Z609⟩,Z1433,(R u112 Z2478 112),(R u112 Z3302 112)⟩,⟨(R u65 Z826 65),(R u96 Z1616 96),Z2688,Z3578⟩,⟨(R (R Z1029 u5 5) u17 17),Z1952,Z2815,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3906,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1076 6),(R u121 Z2096 121),Z2856⟩,⟨⟨Z450,Z4031,Z450,Z450⟩,(R Z1292 u58 58),(R u112 Z2358 112),(R u57 Z3117 57)⟩,⟨⟨(R u70 Z664 70),Z4165,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1486,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3372⟩,⟨Z884,(R u96 Z1636 96),(R Z2748 u125 125),Z3716⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3948,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1118 7),(R Z2169 u122 122),Z2896⟩,⟨⟨(R u43 Z481 43),Z4056,(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R u27 Z1345 27) u59 59),(R u43 Z2394 43),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z701 7),Z1516,(R u115 Z2629 115),Z3443⟩,⟨Z951,Z1841,Z2770,Z3778⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3984,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1155 71),(R u112 Z2268 112),(R u121 Z2938 121)⟩,⟨⟨Z569,(R Z4104 u36 36),Z569,Z569⟩,(R u96 Z1413 96),(R u112 Z2465 112),(R Z3263 u125 125)⟩,⟨(R (R Z763 u32 32) u48 48),(R u27 Z1552 27),(R u115 Z2676 115),Z3545⟩,⟨Z990,(R u6 Z1921 6),Z2794,Z3835⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4010,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 Z1207 96),Z2320,Z3084⟩,⟨⟨Z616,Z4136,Z616,Z616⟩,Z1454,(R u112 Z2483 112),(R u112 (R u96 Z3306 96) 112)⟩,⟨(R u65 Z835 65),(R u96 Z1620 96),Z2693,Z3593⟩,⟨Z1037,(R u71 Z1999 71),(R u115 Z2833 115),Z3874⟩⟩⟩,⟨⟨⟨⟨Z141,Z3918,Z141,Z141⟩,(R u70 Z1089 70),Z2130,(R Z2880 u64 64)⟩,⟨⟨Z457,Z4037,Z457,Z457⟩,Z1300,Z2362,(R u57 Z3124 57)⟩,⟨(R u70 Z673 70),Z1491,Z2580,Z3378⟩,⟨Z894,Z1730,Z2753,Z3733⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3962,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1127 7),(R u43 Z2226 43),Z2903⟩,⟨⟨(R Z521 u91 91),Z4061,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1375,(R (R Z2406 u39 39) u48 48),Z3231⟩,⟨(R u71 Z714 71),(R u96 Z1520 96),(R u115 (R Z2643 u99 99) 115),Z3491⟩,⟨Z973,(R Z1849 u99 99),Z2781,Z3803⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3992 u36 36),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1170,Z2280,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z577,(R Z4110 u36 36),Z577,Z577⟩,Z1417,(R u112 Z2469 112),(R u96 Z3294 96)⟩,⟨(R u112 Z772 112),(R u96 Z1564 96),(R u115 Z2680 115),Z3564⟩,⟨Z999,(R u70 Z1940 70),Z2801,Z3841⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4014,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1223 57),(R Z2327 u125 125),Z3096⟩,⟨⟨Z625,Z4148,Z625,Z625⟩,Z1462,(R u112 Z2487 112),(R u112 (R u96 Z3310 96) 112)⟩,⟨Z856,(R u96 Z1624 96),(R (R Z2721 u37 37) u49 49),Z3599⟩,⟨Z1045,Z2011,(R u115 Z2837 115),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1055 u69 69),Z2043,(R u115 Z2843 115)⟩,⟨⟨Z417,Z4021,Z417,Z417⟩,(R u121 Z1260 121),Z2339,(R Z3102 u122 122)⟩,⟨⟨(R u6 Z641 6),Z4158,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1475,(R u121 (R u115 Z2529 115) 121),Z3335⟩,⟨Z872,(R u96 Z1629 96),Z2730,Z3690⟩⟩,⟨⟨⟨Z189,Z3934,Z189,Z189⟩,(R u70 Z1099 70),Z2152,(R Z2885 u64 64)⟩,⟨⟨Z468,Z4045,Z468,Z468⟩,(R Z1319 u122 122),(R u112 Z2368 112),(R (R Z3181 u58 58) u64 64)⟩,⟨Z682,(R u96 Z1508 96),(R Z2591 u122 122),Z3386⟩,⟨(R u27 Z903 27),(R Z1742 u97 97),Z2760,Z3746⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3976,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1142 71),(R u112 Z2261 112),Z2909⟩,⟨⟨Z550,Z4083,Z550,Z550⟩,(R u27 Z1384 27),(R u112 Z2418 112),Z3245⟩,⟨(R u71 Z726 71),Z1532,Z2658,Z3510⟩,⟨Z978,Z1886,Z2786,Z3824⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4001,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1191 96),(R (R Z2302 u37 37) u41 41),Z3072⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z4118,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,(R Z1425 u91 91),(R u112 Z2474 112),(R u96 Z3299 96)⟩,⟨(R u112 (R u96 Z784 96) 112),(R Z1586 u91 91),Z2685,Z3572⟩,⟨Z1004,(R u70 Z1949 70),Z2806,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3901,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1067 6),(R u112 Z2051 112),Z2847⟩,⟨⟨Z437,Z4028,Z437,Z437⟩,Z1274,(R Z2353 u48 48),(R u57 Z3111 57)⟩,⟨⟨(R u6 Z651 6),Z4162,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1479 u125 125),(R (R Z2563 u49 49) u58 58),Z3351⟩,⟨Z878,(R u96 Z1633 96),Z2742,Z3710⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3942,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1105,(R Z2166 u122 122),Z2889⟩,⟨⟨Z473,(R Z4051 u36 36),Z473,Z473⟩,(R u27 Z1334 27),Z2374,Z3204⟩,⟨(R u7 Z695 7),Z1512,(R u115 Z2624 115),Z3437⟩,⟨(R u115 Z931 115),Z1836,Z2765,Z3763⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3981,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1150 71),Z2265,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59)⟩,⟨⟨Z555,Z4088,Z555,Z555⟩,Z1391,(R u112 Z2462 112),(R Z3259 u125 125)⟩,⟨(R u71 Z732 71),(R u27 Z1547 27),(R (R Z2671 u36 36) u51 51),Z3524⟩,⟨Z986,(R (R Z1904 u69 69) u97 97),Z2791,Z3829⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4007,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1200 96),Z2313,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z610,Z4122,Z610,Z610⟩,Z1450,(R u112 Z2480 112),(R u96 Z3303 96)⟩,⟨(R u65 Z828 65),(R u96 Z1617 96),Z2689,Z3579⟩,⟨Z1032,(R u71 Z1988 71),Z2821,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1077 6),(R u121 Z2100 121),Z2859⟩,⟨⟨Z451,Z4032,Z451,Z451⟩,(R Z1293 u58 58),(R u112 Z2359 112),(R u57 Z3118 57)⟩,⟨⟨(R u70 Z667 70),Z4166,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1487,Z2570,Z3373⟩,⟨Z886,(R u96 Z1637 96),(R Z2750 u125 125),Z3718⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3952,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1120 7),(R u43 Z2177 43),Z2898⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z4058,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R (R u27 Z1346 27) u59 59),(R u43 Z2395 43),(R Z3208 u125 125)⟩,⟨(R u7 Z703 7),Z1517,(R u115 Z2638 115),Z3446⟩,⟨Z957,(R Z1846 u99 99),Z2771,Z3780⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3987,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1156 71),Z2269,(R u121 Z2942 121)⟩,⟨⟨Z574,(R Z4106 u36 36),Z574,Z574⟩,(R u96 Z1414 96),(R u112 Z2466 112),Z3291⟩,⟨(R u96 Z768 96),(R u27 Z1553 27),(R u115 Z2677 115),Z3546⟩,⟨Z991,(R u6 Z1925 6),Z2796,Z3837⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4011,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1212,(R Z2323 u125 125),Z3086⟩,⟨⟨Z618,Z4137,Z618,Z618⟩,Z1456,(R u112 Z2484 112),(R u112 Z3307 112)⟩,⟨(R u65 Z837 65),(R u96 Z1621 96),Z2699,Z3595⟩,⟨Z1039,(R u71 Z2000 71),Z2834,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3922,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,(R u70 Z1091 70),(R (R (R Z2138 u34 34) u41 41) u58 58),(R Z2881 u64 64)⟩,⟨⟨Z459,Z4039,Z459,Z459⟩,Z1301,Z2363,Z3158⟩,⟨(R u70 Z674 70),Z1499,Z2583,Z3380⟩,⟨Z895,Z1731,Z2754,Z3735⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3966,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),(R u43 Z2227 43),Z2904⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z4062,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u27 Z1377 27),(R u112 Z2410 112),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u71 Z717 71),(R u96 Z1522 96),(R u115 (R Z2644 u99 99) 115),Z3500⟩,⟨Z974,(R Z1850 u99 99),Z2782,Z3805⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3993,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1176,(R (R Z2297 u37 37) u41 41),(R u121 Z3026 121)⟩,⟨⟨Z578,(R Z4111 u36 36),Z578,Z578⟩,(R u96 Z1418 96),(R u112 Z2470 112),Z3295⟩,⟨(R u112 (R u96 Z775 96) 112),(R u96 Z1569 96),(R u115 Z2681 115),Z3566⟩,⟨Z1000,(R u70 Z1941 70),Z2802,Z3854⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4015,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 (R u27 Z1229 27) 57),(R Z2328 u125 125),Z3098⟩,⟨⟨(R Z627 u69 69),Z4149,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1465,(R u121 (R u115 Z2516 115) 121),Z3320⟩,⟨Z858,(R u96 Z1625 96),(R Z2722 u49 49),Z3602⟩,⟨Z1048,(R (R (R Z2033 u36 36) u39 39) u48 48),(R u115 Z2838 115),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,(R u112 Z2045 112),(R u115 Z2844 115)⟩,⟨⟨Z421,Z4023,Z421,Z421⟩,(R u121 Z1261 121),Z2346,(R Z3104 u122 122)⟩,⟨⟨(R u6 Z642 6),Z4159,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1476 u125 125),(R u121 Z2532 121),Z3337⟩,⟨Z873,(R u96 Z1630 96),Z2732,Z3696⟩⟩,⟨⟨⟨Z190,Z3936,Z190,Z190⟩,(R u70 Z1100 70),Z2158,Z2886⟩,⟨⟨Z469,Z4046,Z469,Z469⟩,(R Z1320 u122 122),(R u112 Z2369 112),(R Z3182 u64 64)⟩,⟨Z686,(R u96 Z1509 96),(R Z2592 u122 122),Z3388⟩,⟨(R (R (R Z921 u3 3) u17 17) u51 51),(R Z1743 u97 97),Z2761,Z3749⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3978,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1144 71),(R u112 Z2262 112),Z2910⟩,⟨⟨Z551,Z4085,Z551,Z551⟩,(R u27 Z1385 27),Z2422,Z3247⟩,⟨(R u71 Z727 71),Z1534,Z2660,Z3512⟩,⟨Z982,Z1892,Z2787,Z3825⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4002,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1194 96),Z2307,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z4119,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1428,(R u112 Z2475 112),(R u112 (R u96 Z3300 96) 112)⟩,⟨(R u65 Z821 65),(R u96 Z1614 96),Z2686,Z3574⟩,⟨(R (R Z1025 u5 5) u17 17),(R u70 Z1950 70),Z2808,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3902,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1071 6),(R u112 Z2054 112),(R u115 Z2849 115)⟩,⟨⟨Z440,Z4029,Z440,Z440⟩,Z1280,(R u112 Z2356 112),(R u57 Z3112 57)⟩,⟨⟨(R u6 Z653 6),Z4163,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1480 u125 125),(R (R Z2564 u34 34) u49 49),Z3352⟩,⟨Z880,(R u96 Z1634 96),Z2745,Z3713⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3944,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1110,(R Z2167 u122 122),Z2893⟩,⟨⟨Z474,Z4052,Z474,Z474⟩,(R u27 Z1339 27),Z2380,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z697 7),Z1513,(R u115 Z2625 115),Z3439⟩,⟨(R u115 Z937 115),Z1837,Z2767,Z3775⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3982,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1152 71),(R u112 Z2266 112),(R u121 Z2936 121)⟩,⟨⟨Z556,Z4089,Z556,Z556⟩,Z1395,(R u112 Z2463 112),(R Z3260 u125 125)⟩,⟨Z735,Z1549,(R u115 Z2674 115),Z3534⟩,⟨Z988,Z1905,Z2792,Z3830⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4008,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1202,Z2315,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z612,Z4133,Z612,Z612⟩,Z1451,(R u112 Z2481 112),(R u112 Z3304 112)⟩,⟨(R u65 Z830 65),(R u96 Z1618 96),Z2690,Z3589⟩,⟨Z1034,(R u71 Z1993 71),(R (R Z2829 u39 39) u51 51),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3912,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1079,(R u121 Z2109 121),Z2860⟩,⟨⟨Z453,Z4034,Z453,Z453⟩,(R Z1294 u58 58),Z2360,(R u57 Z3122 57)⟩,⟨⟨(R u70 Z668 70),Z4167,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1488,Z2577,Z3375⟩,⟨Z889,(R u96 Z1638 96),(R Z2751 u125 125),Z3719⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3956 u36 36),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1124 7),(R (R u43 (R Z2193 u41 41) 43) u59 59),Z2899⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z4059,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R (R u27 Z1347 27) u59 59),Z2398,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z704 7),(R u96 Z1518 96),(R u115 (R Z2641 u99 99) 115),Z3469⟩,⟨Z961,(R Z1847 u99 99),Z2776,Z3793⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3988,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1158,(R Z2273 u107 107),(R u121 Z2943 121)⟩,⟨⟨Z575,(R Z4108 u36 36),Z575,Z575⟩,Z1415,(R u112 Z2467 112),Z3292⟩,⟨(R u112 Z769 112),(R u96 Z1562 96),(R u115 Z2678 115),Z3550⟩,⟨Z992,(R u70 Z1935 70),Z2797,Z3839⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4012,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1216,(R Z2325 u125 125),Z3087⟩,⟨⟨Z619,Z4138,Z619,Z619⟩,Z1457,(R u112 Z2485 112),(R u96 Z3308 96)⟩,⟨Z840,(R u96 Z1622 96),Z2700,Z3596⟩,⟨Z1041,(R u71 Z2004 71),Z2835,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3926,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,(R u70 Z1093 70),(R (R Z2139 u34 34) u41 41),Z2882⟩,⟨⟨Z460,Z4041,Z460,Z460⟩,Z1309,Z2365,Z3178⟩,⟨(R u70 Z676 70),Z1500,Z2586,Z3382⟩,⟨Z896,Z1733,Z2755,Z3737⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3970,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),(R u43 Z2233 43),Z2906⟩,⟨⟨(R (R Z525 u91 91) u107 107),(R Z4078 u36 36),(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u27 Z1378 27),(R u112 Z2411 112),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u71 Z720 71),(R u96 Z1523 96),(R u115 (R Z2645 u99 99) 115),Z3501⟩,⟨Z975,Z1851,Z2783,Z3806⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3994,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1184 u32 32),(R Z2299 u41 41),(R u121 (R u115 Z3027 115) 121)⟩,⟨⟨Z579,(R Z4112 u36 36),Z579,Z579⟩,(R u96 Z1419 96),(R u112 Z2471 112),(R u112 Z3296 112)⟩,⟨(R u96 Z777 96),(R u96 Z1570 96),(R u115 Z2682 115),Z3568⟩,⟨Z1001,(R u70 Z1944 70),Z2803,Z3858⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4016,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1249 121),Z2329,(R Z3099 u122 122)⟩,⟨⟨(R Z628 u69 69),Z4150,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1466,(R u121 Z2519 121),Z3328⟩,⟨Z860,(R u96 Z1626 96),(R (R Z2723 u37 37) u49 49),Z3613⟩,⟨(R Z1051 u69 69),Z2038,(R u115 Z2839 115),Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475536 ok2475536)
