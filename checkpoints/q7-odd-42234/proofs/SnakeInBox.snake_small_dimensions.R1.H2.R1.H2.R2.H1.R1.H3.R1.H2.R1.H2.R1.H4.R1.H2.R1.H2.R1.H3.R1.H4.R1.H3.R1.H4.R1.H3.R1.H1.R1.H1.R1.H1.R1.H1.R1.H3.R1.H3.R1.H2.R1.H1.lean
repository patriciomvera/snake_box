import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2448801 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3293455) (lf 286739) (lf 286739)) (lf 129204361715875) (lf 58829979607107) (lf 1603336999258325028)) (node (node (lf 954848893111279762) (lf 3162443) (lf 954848893111279762) (lf 954848893111279762)) (lf 131953275027628) (lf 132505178595533) (lf 68727060930667)) (node (node (lf 8117414157133615939732) (lf 3383707) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 52233044189267) (lf 1974385)) (node (node (lf 125906229436579) (lf 2080894) (lf 125906229436579) (lf 125906229436579)) (lf 13356277955) (lf 53332690034767) (lf 1153060608667254972))) (node (node (node (lf 147339658756124) (lf 3178789) (lf 147339658756124) (lf 147339658756124)) (lf 7315234853) (lf 1053962173398212802) (lf 1062977070777794724)) (node (node (lf 101715094462613) (lf 3318163) (lf 101715094462613) (lf 101715094462613)) (lf 12550824083) (lf 5704933395) (lf 132507057873101)) (node (node (lf 14966579355) (lf 136349643374616) (lf 14966579355) (lf 14966579355)) (lf 855787295844221098) (lf 121510733439131) (lf 9445818464107210014928)) (node (node (lf 385063) (lf 138552693194836) (lf 385063) (lf 385063)) (lf 11953940561512800755778) (lf 140202833862815) (lf 140204310257855))) (node (node (node (lf 5570207763) (lf 3211569) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 14832771277) (lf 136904835670185)) (node (node (lf 50031738707987) (lf 3441003) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163571364) (lf 46734814781461) (lf 8855504637150434525356)) (node (node (lf 3422855203) (lf 102266661453876) (lf 3422855203) (lf 3422855203)) (lf 103916399665309) (lf 68725718605901) (lf 135255098540210)) (node (node (lf 101716705222823) (lf 131956697071716) (lf 101716705222823) (lf 101716705222823)) (lf 1630279) (lf 141302345490653) (lf 141303956250849))) (node (node (node (lf 46732801122323) (lf 3522875) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 14027448519) (lf 131407546245323)) (node (node (lf 1946378261) (lf 3252619) (lf 1946378261) (lf 1946378261)) (lf 8120639541) (lf 122059885166742) (lf 69826438324271)) (node (node (lf 1351717) (lf 123157785346106) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 139103053766861) (lf 2072701)) (node (lf 8560118005452542083208) (lf 128106595147973) (lf 6778806307) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (lf 1053937981860438178) (lf 120410416455883) (lf 128108474425509)) (node (node (lf 1677910035) (lf 3342667) (lf 1677910035) (lf 1677910035)) (lf 434227) (lf 123709085556937) (lf 68726792478797)) (node (node (lf 4228112411) (lf 3506559) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 51133398278171) (lf 1657386792527724592)) (node (node (lf 125906229502117) (lf 125357748158536) (lf 125906229502117) (lf 125906229502117)) (lf 13624729795) (lf 69825498701855) (lf 210015244632126))) (node (node (node (lf 13691617436) (lf 3408169) (lf 13691617436) (lf 13691617436)) (lf 11611234469) (lf 6241755211) (lf 196819158614054)) (node (node (lf 101715631349909) (lf 3375461) (lf 101715631349909) (lf 101715631349909)) (lf 29140480991253) (lf 1745107) (lf 130307900350637)) (node (node (lf 1318945) (lf 102265856147496) (lf 1318945) (lf 1318945)) (lf 855786745484361882) (lf 120410684874907) (lf 9445818464106941382832)) (node (node (lf 11678318759) (lf 128657491050586) (lf 11678318759) (lf 11678318759)) (lf 117111747289283) (lf 140202699612367) (lf 1153061708849987774))) (node (node (node (lf 5570256915) (lf 3391797) (lf 5570256915) (lf 5570256915)) (lf 4228243499) (lf 15906611405) (lf 1117020815994978472)) (node (node (lf 102814874558611) (lf 3162479) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 12544200348022960848916) (lf 1957999)) (node (node (lf 6644129827) (lf 119858847760436) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 68725987057741) (lf 2039929)) (node (node (lf 101716705222821) (lf 131957099724906) (lf 101716705222821) (lf 101716705222821)) (lf 113812943986883) (lf 141302345474257) (lf 1157564758855909600))) (node (node (node (lf 10182981046451145187346) (lf 3277119) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1450033) (lf 14966972619) (lf 130307900137643)) (node (node (lf 6241361941) (lf 3449251) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 1108007568218308758) (lf 140203907735787)) (node (node (lf 55528894275619) (lf 136351925076026) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866543) (lf 123709890928797) (lf 208915598639164)) (node (lf 58827831894059) (lf 128106595147913) (lf 7181459523) (lf 3178761)))) (node (node (node (node (lf 40134926082057) (lf 3195163) (lf 40134926082057) (lf 40134926082057)) (lf 3288703019) (lf 129207314784459) (lf 130307766132933)) (node (node (lf 10268893331) (lf 3277139) (lf 10268893331) (lf 10268893331)) (lf 483379) (lf 1008921229322191048) (lf 62129722662957)) (node (node (lf 6375858207) (lf 102264782405656) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 12765570287955625000986) (lf 132507192074417)) (node (node (lf 1026919682631049378) (lf 138551887888456) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 8338874188302428700867) (lf 15101321435) (lf 141304358953199))) (node (node (node (lf 148439304618014) (lf 3162411) (lf 148439304618014) (lf 148439304618014)) (lf 12685025453) (lf 6241755205) (lf 132506789388489)) (node (node (lf 828750302635278484) (lf 3539301) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363464594523139899412) (lf 1794259) (lf 132507057823949)) (node (node (lf 123705863954585) (lf 119858042454056) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860085) (lf 990912328639266970) (lf 679987)) (node (node (lf 31338833174565) (lf 139652607492186) (lf 31338833174565) (lf 31338833174565)) (lf 125907840344261) (lf 9371954918371161129118) (lf 141304359002353))) (node (node (node (lf 14161191059) (lf 3359031) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 5436465223) (lf 59930565173323)) (node (node (lf 120407194820755) (lf 3441009) (lf 120407194820755) (lf 120407194820755)) (lf 1396149973103820838) (lf 990909030104334484) (lf 7584211023)) (node (node (lf 12013838499) (lf 131953475846196) (lf 12013838499) (lf 12013838499)) (lf 1135011022429913244) (lf 105180088500219139439820828) (lf 136905775456441)) (node (node (lf 128105521160357) (lf 136355548954736) (lf 128105521160357) (lf 128105521160357)) (lf 113263121064130) (lf 1153045214564941984) (lf 3195139))) (node (node (node (lf 99516339626131) (lf 3195205) (lf 99516339626131) (lf 99516339626131)) (lf 1369121227842879528) (lf 16040845519) (lf 129207851638955)) (node (node (lf 12684861595) (lf 3219847) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 8120868937) (lf 140203907735727)) (node (node (lf 55528894341157) (lf 1736788) (lf 55528894341157) (lf 55528894341157)) (lf 139650796044446) (lf 139103053717661) (lf 141304224653533)) (node (lf 10994736881380318609451) (lf 1044949476249747652) (lf 15369789603) (lf 3244301)))) (node (node (node (node (lf 13423018121) (lf 3211553) (lf 13423018121) (lf 13423018121)) (lf 3288703013) (lf 129207314768067) (lf 1062977070778040516)) (node (node (lf 1253401) (lf 3391835) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 1080987069898653896) (lf 68726792429613)) (node (node (lf 12819112095) (lf 123155503644696) (lf 12819112095) (lf 12819112095)) (lf 105015911276715) (lf 122610379350227) (lf 141303419347153)) (node (node (lf 3154452519) (lf 125358553464916) (lf 3154452519) (lf 3154452519)) (lf 55530505183301) (lf 15101321423) (lf 141304358887615))) (node (node (node (lf 13825851550) (lf 3309867) (lf 13825851550) (lf 13825851550)) (lf 15906349229) (lf 13758980293) (lf 128108474212521)) (node (node (lf 1269787) (lf 3457383) (lf 1269787) (lf 1269787)) (lf 103916265447589) (lf 14698569875) (lf 139104127590605)) (node (node (lf 123156108132504) (lf 131952670539816) (lf 123156108132504) (lf 123156108132504)) (lf 68723570810909) (lf 53332555817037) (lf 2023603)) (node (node (lf 10920724715757726105608) (lf 136354475212896) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1026932878649893058) (lf 6510338129) (lf 141304358904033))) (node (node (node (lf 14161240211) (lf 3522871) (lf 14161240211) (lf 14161240211)) (lf 16040468655) (lf 6375989319) (lf 13355938164705535475786)) (node (node (lf 981871590655615122) (lf 3391859) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396149972701069334) (lf 120960574849172) (lf 8523735147)) (node (node (lf 15235080355) (lf 1523770) (lf 15235080355) (lf 15235080355)) (lf 4228341807) (lf 123709890977949) (lf 140754200477880)) (node (node (lf 128105521160329) (lf 139654620758136) (lf 128105521160329) (lf 128105521160329)) (lf 40136939708425) (lf 1859683) (lf 3293443))) (node (node (node (lf 117108525703317) (lf 3162439) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 62128917192783) (lf 1062978719843958954)) (node (node (lf 14832378013) (lf 3441021) (lf 14832378013) (lf 14832378013)) (lf 101716906541208) (lf 6510157849) (lf 1144046262788374702)) (node (node (lf 99517145063587) (lf 1917034) (lf 99517145063587) (lf 99517145063587)) (lf 4765294659) (lf 9298167940976811278492) (lf 140754468831452)) (node (lf 102815948431523) (lf 1044949476249731208) (lf 1876069) (lf 3162383))))) (node (node (node (node (node (lf 548883) (lf 3326223) (lf 548883) (lf 548883)) (lf 129205167055019) (lf 12175256455500821782594) (lf 1603340847750348836)) (node (node (lf 954862087250813074) (lf 3195211) (lf 954862087250813074) (lf 954862087250813074)) (lf 131953275027624) (lf 123709085573321) (lf 68726792478821)) (node (node (lf 1302559) (lf 3408255) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 52233044189259) (lf 1657386792662171728)) (node (node (lf 99517413531813) (lf 116561655005256) (lf 99517413531813) (lf 99517413531813)) (lf 13624713411) (lf 69825498701915) (lf 2089087))) (node (node (node (lf 1417373) (lf 3227941) (lf 1417373) (lf 1417373)) (lf 7315365933) (lf 1679437) (lf 7449894983)) (node (node (lf 101715631349911) (lf 3342687) (lf 101715631349911) (lf 101715631349911)) (lf 837768498751226002) (lf 6107586627) (lf 132507057873069)) (node (node (lf 12819095703) (lf 138548666662936) (lf 12819095703) (lf 12819095703)) (lf 855787295844221082) (lf 121510733373595) (lf 9445818464107210014896)) (node (node (lf 96218610196643) (lf 139652204838996) (lf 96218610196643) (lf 96218610196643)) (lf 112713432342723) (lf 14967070927) (lf 140203773386943))) (node (node (node (lf 1812127763) (lf 3309873) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 15906513101) (lf 1117024664621449416)) (node (node (lf 10404368998033204142098) (lf 3457387) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571348) (lf 6241820741) (lf 9298240007368015970476)) (node (node (lf 6644080675) (lf 1474612) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 68725718605853) (lf 17114800375)) (node (node (lf 128104984289447) (lf 136354743648356) (lf 128104984289447) (lf 128104984289447)) (lf 4899528771) (lf 123710025212065) (lf 1157564759124410608))) (node (node (node (lf 29139004497941) (lf 3178813) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 14966989007) (lf 131407546245291)) (node (node (lf 4093878299) (lf 3375481) (lf 4093878299) (lf 4093878299)) (lf 3825541145) (lf 135254830104726) (lf 8523735119)) (node (node (lf 24741763391523) (lf 125356808634426) (lf 24741763391523) (lf 24741763391523)) (lf 8523341871) (lf 139103053766813) (lf 68726792364093)) (node (lf 8560118009301034107016) (lf 110514274869385) (lf 876643) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3211543) (lf 1597587) (lf 1597587)) (lf 1053944579064430763) (lf 129206509478091) (lf 130307497681093)) (node (node (lf 2080579607) (lf 3178833) (lf 2080579607) (lf 2080579607)) (lf 3959857203) (lf 132505178579145) (lf 68726792478765)) (node (node (lf 6375596059) (lf 3539327) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 52232909905947) (lf 132507192107241)) (node (node (lf 810742502202319010) (lf 128656283091016) (lf 810742502202319010) (lf 810742502202319010)) (lf 15235342531) (lf 69825364451407) (lf 210015244501054))) (node (node (node (lf 385055) (lf 3424553) (lf 385055) (lf 385055)) (lf 12684992683) (lf 7315497035) (lf 196819963920422)) (node (node (lf 101715094446217) (lf 3391845) (lf 101715094446217) (lf 101715094446217)) (lf 11363464596172608782372) (lf 14698586323) (lf 139104127639757)) (node (node (lf 53328528793625) (lf 1376296) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 999920078253867210) (lf 9445818463007429755056)) (node (node (lf 11678310562) (lf 131956025983066) (lf 11678310562) (lf 11678310562)) (lf 125907840311491) (lf 140202699612319) (lf 1153061708313116862))) (node (node (node (lf 10134659219) (lf 3424565) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 8707854109071898132676) (lf 1117024664621220008)) (node (node (lf 120407060603027) (lf 3285391) (lf 120407060603027) (lf 120407060603027)) (lf 3825623079) (lf 121510330785941) (lf 7584211051)) (node (node (lf 87650737709102135901454371) (lf 123157382692916) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 68725987057693) (lf 25233924152)) (node (node (lf 97318121808009) (lf 136355146301546) (lf 97318121808009) (lf 97318121808009)) (lf 13490512067) (lf 141302345474209) (lf 1157563659344281824))) (node (node (node (lf 86321931657363) (lf 3350935) (lf 86321931657363) (lf 86321931657363)) (lf 26941189365801) (lf 16040714443) (lf 131407411962059)) (node (node (lf 6241624093) (lf 3473785) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 6510256201) (lf 132507192090831)) (node (node (lf 29140078370853) (lf 138550948364346) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866527) (lf 139103322218701) (lf 1711436585126035516)) (node (lf 58827831861283) (lf 128107132035269) (lf 7181459491) (lf 3227913)))) (node (node (node (node (lf 145140366901257) (lf 3244315) (lf 145140366901257) (lf 145140366901257)) (lf 3020251173) (lf 120410416439491) (lf 130307766132901)) (node (node (lf 10671562903) (lf 3391829) (lf 10671562903) (lf 10671562903)) (lf 417811) (lf 1080978823360118984) (lf 68727060930637)) (node (node (lf 86441664369572614550798358) (lf 1245208) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105016045559963) (lf 12765570287955624935450) (lf 141303419363537)) (node (node (lf 1026919682631073957) (lf 139651399532616) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1613893) (lf 123710025195727) (lf 141304358953183))) (node (node (node (lf 1433759) (lf 3195179) (lf 1433759) (lf 1433759)) (lf 15906250925) (lf 7315497029) (lf 132506789388457)) (node (node (lf 828746454143238280) (lf 3359079) (lf 828746454143238280) (lf 828746454143238280)) (lf 101716973740197) (lf 1728707) (lf 132507057823917)) (node (node (lf 123705863938201) (lf 123156577386536) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860077) (lf 999919527894007962) (lf 203416228479026)) (node (node (lf 31339370061863) (lf 125359358771296) (lf 31339370061863) (lf 31339370061863)) (lf 125908377215173) (lf 1843297) (lf 141304359002337))) (node (node (node (lf 10403111059) (lf 3408183) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 6376005711) (lf 59930565173291)) (node (node (lf 120409073901723) (lf 3457393) (lf 120409073901723) (lf 120409073901723)) (lf 1396149973103820822) (lf 120960574963860) (lf 7584210991)) (node (node (lf 15235063971) (lf 136351522422836) (lf 15235063971) (lf 15235063971)) (lf 1135011022429847708) (lf 123709890978005) (lf 141303956185273)) (node (node (lf 128104447385737) (lf 138554572243056) (lf 128104447385737) (lf 128104447385737)) (lf 1646665) (lf 9445746397716005126304) (lf 3219847))) (node (node (node (lf 117108525670547) (lf 3227973) (lf 117108525670547) (lf 117108525670547)) (lf 1369155862660497452) (lf 8781650092566125297862) (lf 1071986469458690250)) (node (node (lf 14832345243) (lf 3375485) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 5704851481) (lf 140203773485263)) (node (node (lf 10773132750418941878306) (lf 1785946) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139650795946142) (lf 9298167940976811344076) (lf 141304224653501)) (node (lf 96218878664867) (lf 936859236700815496) (lf 15772442819) (lf 3260685)))) (node (node (node (node (lf 13423149193) (lf 3359011) (lf 13423149193) (lf 13423149193)) (lf 4094042157) (lf 981897982156300482) (lf 1062977070778040484)) (node (node (lf 3825410069) (lf 3440987) (lf 3825410069) (lf 3825410069)) (lf 12148170915) (lf 1728595) (lf 110016382146554406048989228)) (node (node (lf 14966595743) (lf 125354526933016) (lf 14966595743) (lf 14966595743)) (lf 105015911276699) (lf 122610379350219) (lf 141303419314385)) (node (node (lf 335911) (lf 128657088397396) (lf 335911) (lf 335911)) (lf 55531042054213) (lf 17114603743) (lf 141304358756543))) (node (node (node (lf 1204243) (lf 3326251) (lf 1204243) (lf 1204243)) (lf 8707709976289488486564) (lf 14832738507) (lf 136905372803273)) (node (node (lf 50029859676187) (lf 3539303) (lf 50029859676187) (lf 50029859676187)) (lf 103916265447573) (lf 1744981) (lf 139104127590573)) (node (node (lf 1335331) (lf 136350717116456) (lf 1335331) (lf 1335331)) (lf 11658617006051033448476) (lf 68725987057755) (lf 1859795)) (node (node (lf 10920724719606218145800) (lf 138553498501216) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1026937276696404162) (lf 6510321745) (lf 141304224751857))) (node (node (node (lf 7748434236364146507923) (lf 3359035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745452199) (lf 7449731143) (lf 13355938164705535475754)) (node (node (lf 981886983952629915) (lf 3424627) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515577) (lf 14966907031) (lf 7449960527)) (node (node (lf 12013887651) (lf 109963645616186) (lf 12013887651) (lf 12013887651)) (lf 4228341791) (lf 121510733455565) (lf 136905708339384)) (node (node (lf 6789194545579406164104) (lf 139654889193596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5436416071) (lf 827491) (lf 3326211))) (node (node (node (lf 117110136316053) (lf 3211591) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849705) (lf 62128917192781) (lf 1071985919098699946)) (node (node (lf 12684861589) (lf 3473789) (lf 12684861589) (lf 12684861589)) (lf 136351858458792) (lf 8120967193) (lf 1080995317913600174)) (node (node (lf 125905424130211) (lf 1966192) (lf 125905424130211) (lf 125905424130211)) (lf 5033730115) (lf 9298154428528259072156) (lf 140754468831420)) (node (lf 129204227498147) (lf 1663051) (lf 59930162520101) (lf 3211535))))) (node (node (node (node (node (lf 548899) (lf 3178773) (lf 548899) (lf 548899)) (lf 129205167022243) (lf 12175328513094859710530) (lf 130307766132963)) (node (node (lf 954862087519248530) (lf 3244363) (lf 954862087519248530) (lf 954862087519248530)) (lf 131953275011240) (lf 132505178595529) (lf 59930565189709)) (node (node (lf 2214846491) (lf 3441023) (lf 2214846491) (lf 2214846491)) (lf 33539064487963) (lf 52233044189211) (lf 1657386792662171696)) (node (node (lf 125905692598437) (lf 119860189937736) (lf 125905692598437) (lf 125905692598437)) (lf 14161584323) (lf 53332690034719) (lf 69826438225983))) (node (node (node (lf 1679517) (lf 3309861) (lf 1679517) (lf 1679517)) (lf 90673421238059478307651620) (lf 5436448843) (lf 196819964149830)) (node (node (lf 101715094462601) (lf 3490145) (lf 101715094462601) (lf 101715094462601)) (lf 1482805) (lf 6107586579) (lf 139104127639781)) (node (node (lf 14966579351) (lf 139648178307096) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 122610245066955) (lf 8892402629997261095088)) (node (node (lf 95668787273890) (lf 123159932829786) (lf 95668787273890) (lf 95668787273890)) (lf 117111478853827) (lf 17114587355) (lf 1153061708850118878))) (node (node (node (lf 5570224147) (lf 3326257) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 14832738501) (lf 1117024664621449384)) (node (node (lf 102815008792731) (lf 3309933) (lf 102815008792731) (lf 102815008792731)) (lf 828761849185206420) (lf 6241820693) (lf 9298226494919463764140)) (node (node (lf 2886000675) (lf 109963242962996) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 53332555767885) (lf 2040055)) (node (node (lf 128105521160359) (lf 138553766936676) (lf 128105521160359) (lf 128105521160359)) (lf 5302198343) (lf 141302345490641) (lf 1157564759124410592))) (node (node (node (lf 46732801155093) (lf 3195197) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 16040730831) (lf 130307900334283)) (node (node (lf 6241361947) (lf 3408249) (lf 6241361947) (lf 6241361947)) (lf 8120639529) (lf 135254024700054) (lf 8523735087)) (node (node (lf 29139809902627) (lf 128655343566906) (lf 29139809902627) (lf 29139809902627)) (lf 8523341855) (lf 123709890928845) (lf 208915598770268)) (node (lf 1400875) (lf 128107132035271) (lf 811075) (lf 3547567)))) (node (node (node (node (lf 1597603) (lf 3227927) (lf 1597603) (lf 1597603)) (lf 1053944578930204834) (lf 120410282221763) (lf 130307497681061)) (node (node (lf 1252017190694215698) (lf 3211601) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 3557187619) (lf 132506252353741) (lf 68727060930661)) (node (node (lf 4228112407) (lf 92369177608216) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 50033349713947) (lf 141303419363561)) (node (node (lf 1026915284316102818) (lf 131954818023496) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 14161633475) (lf 69825364451359) (lf 1720444884026638398))) (node (node (node (lf 647199) (lf 3457321) (lf 647199) (lf 647199)) (lf 15906218155) (lf 5436448837) (lf 1612349146315407398)) (node (node (lf 6789122479188201341064) (lf 3424613) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608782356) (lf 14295916739) (lf 139104127639725)) (node (node (lf 1297054836638056472) (lf 109962437656616) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 33539064504365) (lf 999920078253867162) (lf 811091)) (node (node (lf 1384489) (lf 136354072559706) (lf 1384489) (lf 1384489)) (lf 125908377182403) (lf 17114587343) (lf 1148553160883421374))) (node (node (node (lf 10403094675) (lf 3473717) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 1695823) (lf 1925227)) (node (node (lf 120409073885339) (lf 3375473) (lf 120409073885339) (lf 120409073885339)) (lf 4228325415) (lf 121510330671253) (lf 69826572574827)) (node (node (lf 11208532131) (lf 125356405981236) (lf 11208532131) (lf 11208532131)) (lf 851282596235411612) (lf 68725718556749) (lf 141303956300009)) (node (node (lf 128104984289445) (lf 138554169589866) (lf 128104984289445) (lf 128104984289445)) (lf 13893181639) (lf 1153045214564942032) (lf 3162371))) (node (node (node (lf 99516071190675) (lf 3547567) (lf 99516071190675) (lf 99516071190675)) (lf 62125695688745) (lf 14966972615) (lf 131407411962027)) (node (node (lf 10805813403) (lf 3539321) (lf 10805813403) (lf 10805813403)) (lf 66524279119897) (lf 8120967253) (lf 132507192090799)) (node (node (lf 55528357437477) (lf 139650460008506) (lf 55528357437477) (lf 55528357437477)) (lf 105015844126878) (lf 139103322218653) (lf 1711436585126035516)) (node (lf 10994520702001000833058) (lf 114912455598217) (lf 15772459235) (lf 3178765)))) (node (node (node (node (lf 110512261243017) (lf 3277083) (lf 110512261243017) (lf 110512261243017)) (lf 4094009387) (lf 129206509461699) (lf 128108474179749)) (node (node (lf 10671546515) (lf 3424597) (lf 10671546515) (lf 10671546515)) (lf 3959840803) (lf 1080987069898670284) (lf 68727060930605)) (node (node (lf 10805829787) (lf 109961363914776) (lf 10805829787) (lf 10805829787)) (lf 103916399648923) (lf 12765561280206010400794) (lf 141303419347177)) (node (node (lf 1368103) (lf 119860995244116) (lf 1368103) (lf 1368103)) (lf 55530236715075) (lf 140202833862875) (lf 141304358953151))) (node (node (node (lf 1695903) (lf 3244331) (lf 1695903) (lf 1695903)) (lf 12684992677) (lf 7315628109) (lf 136904835899593)) (node (node (lf 828750302635278472) (lf 3408231) (lf 828750302635278472) (lf 828750302635278472)) (lf 101716973740181) (lf 1728659) (lf 139104396091597)) (node (node (lf 88521290514584) (lf 125355600674856) (lf 88521290514584) (lf 88521290514584)) (lf 68723570860061) (lf 1810525) (lf 2023651)) (node (node (lf 31339370061861) (lf 128657893703776) (lf 31339370061861) (lf 31339370061861)) (lf 125908377247941) (lf 6510338141) (lf 141304358969585))) (node (node (node (lf 12013723795) (lf 3424567) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 7449747535) (lf 59930564976683)) (node (node (lf 120409073868947) (lf 3482023) (lf 120409073868947) (lf 120409073868947)) (lf 1396146674166186006) (lf 117112082825364) (lf 69826572574799)) (node (node (lf 11476983971) (lf 138550545711156) (lf 11476983971) (lf 11476983971)) (lf 1135011022027194524) (lf 123709890977997) (lf 140754200477928)) (node (node (lf 101716705222793) (lf 139654083887216) (lf 101716705222793) (lf 101716705222793)) (lf 44535120453701) (lf 1153045214564843680) (lf 3227907))) (node (node (node (lf 117110136283283) (lf 3293509) (lf 117110136283283) (lf 117110136283283)) (lf 1369155862660481064) (lf 1712209) (lf 1071986469458690218)) (node (node (lf 10805813397) (lf 3391869) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 8120868889) (lf 140203773485231)) (node (node (lf 10773348923201055662114) (lf 1835104) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1144019321196232862) (lf 8265136760400524181660) (lf 141304224522429)) (node (lf 102816082665643) (lf 1044945627757707400) (lf 15772442787) (lf 3293453)))) (node (node (node (node (lf 368669) (lf 3391779) (lf 368669) (lf 368669)) (lf 7315267629) (lf 1053955576194228418) (lf 1044961022799544484)) (node (node (lf 88520954929301) (lf 3277149) (lf 88520954929301) (lf 88520954929301)) (lf 12148170899) (lf 6107603027) (lf 132507057873125)) (node (node (lf 10671579287) (lf 128653061865496) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 122610379350171) (lf 141303419314353)) (node (node (lf 3154436131) (lf 131955623329876) (lf 3154436131) (lf 3154436131)) (lf 55531042086981) (lf 15101321375) (lf 140204310388959))) (node (node (node (lf 1543675923) (lf 3522861) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 15906480331) (lf 136905372803241)) (node (node (lf 50031738724379) (lf 3359083) (lf 50031738724379) (lf 50031738724379)) (lf 101716973625493) (lf 5704933397) (lf 9298240007368016167116)) (node (node (lf 2617548835) (lf 138549740404776) (lf 2617548835) (lf 2617548835)) (lf 11658900734477227884572) (lf 53332555816989) (lf 1859763)) (node (node (lf 10920724719606218129416) (lf 139653010145376) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1026937276964839618) (lf 12986944728738600452128) (lf 141304224751841))) (node (node (node (lf 1220629) (lf 3391803) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 7449862223) (lf 13355938164155175485482)) (node (node (lf 981886983818403986) (lf 3473779) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825639465) (lf 16577716375) (lf 7449960495)) (node (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (lf 8523341883) (lf 139103053766869) (lf 1153058410315186360)) (node (lf 8560118009301034123428) (lf 5436416069) (lf 7181475939) (lf 3350935))) (node (node (node (lf 117110136348821) (lf 3227975) (lf 117110136348821) (lf 117110136348821)) (lf 132503030833321) (lf 62128917192777) (lf 1941613)) (node (node (lf 14832345237) (lf 3506557) (lf 14832345237) (lf 14832345237)) (lf 136351858458776) (lf 8120770585) (lf 1144046262788145326)) (node (node (lf 99517413499043) (lf 2031736) (lf 99517413499043) (lf 99517413499043)) (lf 5033746499) (lf 9298167940976408625308) (lf 140754468700348)) (node (lf 129205167038635) (lf 58829979623499) (lf 1603340847750594628) (lf 3244303))))) (node (node (node (node (node (lf 141841429446674) (lf 3227925) (lf 141841429446674) (lf 141841429446674)) (lf 837765199746654370) (lf 113813212455107) (lf 128108474425541)) (node (node (lf 1237015) (lf 3293515) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 132506252353743) (lf 59930565189677)) (node (node (lf 2080595991) (lf 3473791) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 51133398278219) (lf 1657386792661942320)) (node (node (lf 125906229469349) (lf 123158724870216) (lf 125906229469349) (lf 125906229469349)) (lf 15235326147) (lf 69825498701903) (lf 210015244632158))) (node (node (node (lf 1679533) (lf 3375401) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 5167996997) (lf 196819964149798)) (node (node (lf 88520954912905) (lf 3514795) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834789) (lf 12470404363979179180050) (lf 130307900350669)) (node (node (lf 14966841503) (lf 98967321215016) (lf 14966841503) (lf 14966841503)) (lf 846779546229620890) (lf 122610245001371) (lf 9445818464107209818288)) (node (node (lf 11275657378) (lf 125358956118106) (lf 11275657378) (lf 11275657378)) (lf 125907571876035) (lf 14967070879) (lf 1153061708850118846))) (node (node (node (lf 3422773267) (lf 3375413) (lf 3422773267) (lf 3422773267)) (lf 3154468903) (lf 15906480325) (lf 1080992018976014504)) (node (node (lf 120407194837147) (lf 3342701) (lf 120407194837147) (lf 120407194837147)) (lf 846776247694688404) (lf 5704818709) (lf 9298240007367613317292)) (node (node (lf 3422871587) (lf 116560312827956) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 68725987057749) (lf 2089207)) (node (node (lf 128104447402121) (lf 139653278580836) (lf 128104447402121) (lf 128104447402121)) (lf 1468216364308684866) (lf 141302345490593) (lf 1157564759124345056))) (node (node (node (lf 46732801187861) (lf 3277117) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 13893198023) (lf 130307900334251)) (node (node (lf 4093878293) (lf 3424633) (lf 4093878293) (lf 4093878293)) (lf 8120639513) (lf 135254830006422) (lf 110621361578709332567638062)) (node (node (lf 55528088969251) (lf 131953878499386) (lf 55528088969251) (lf 55528088969251)) (lf 11732696719070832476190) (lf 139103322218709) (lf 208915598770236)) (node (lf 58827831877675) (lf 114912455614601) (lf 811043) (lf 3383707)))) (node (node (node (node (lf 13020446866) (lf 3162395) (lf 13020446866) (lf 13020446866)) (lf 1417261) (lf 129206375243971) (lf 125909316706469)) (node (node (lf 87421443301523) (lf 3342673) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 132506252353737) (lf 62129722662989)) (node (node (lf 6375596055) (lf 98966247473176) (lf 6375596055) (lf 6375596055)) (lf 105016045559987) (lf 12765570287955625001034) (lf 132507192074449)) (node (node (lf 1026919682362613922) (lf 136352864600136) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 15235375299) (lf 12913153249393756454942) (lf 1720444884026638398))) (node (node (node (lf 647215) (lf 3522857) (lf 647215) (lf 647215)) (lf 11879686309) (lf 6241787981) (lf 136905372803301)) (node (node (lf 720660063086346376) (lf 3457381) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363446580124630417428) (lf 14295916691) (lf 139104396091621)) (node (node (lf 123705863954589) (lf 116559507521576) (lf 123705863954589) (lf 123705863954589)) (lf 33539064504349) (lf 999920078253801626) (lf 811059)) (node (node (lf 26940786663461) (lf 138553095848026) (lf 26940786663461) (lf 26940786663461)) (lf 117111747322053) (lf 17114587295) (lf 141304359002361))) (node (node (node (lf 12013707411) (lf 3522869) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 5436465227) (lf 61030211084331)) (node (node (lf 102815008776339) (lf 3408241) (lf 102815008776339) (lf 102815008776339)) (lf 4228276263) (lf 120960574963908) (lf 8523751535)) (node (node (lf 11476967587) (lf 128654940913716) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913260) (lf 68725718556701) (lf 141303956299961)) (node (node (lf 101716168319113) (lf 139653681234026) (lf 101716168319113) (lf 101716168319113)) (lf 13893165251) (lf 1013431976714698912) (lf 3187075))) (node (node (node (lf 117108257235091) (lf 3178821) (lf 117108257235091) (lf 117108257235091)) (lf 62125695672361) (lf 16040714439) (lf 131407411765419)) (node (node (lf 10537361557) (lf 3187075) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 6510256153) (lf 140203907735759)) (node (node (lf 55528894308389) (lf 1638472) (lf 55528894308389) (lf 55528894308389)) (lf 139650796044462) (lf 139103053717709) (lf 1711436585126035516)) (node (lf 10994736874783114616866) (lf 128106595131529) (lf 15369789635) (lf 3195149)))) (node (node (node (node (lf 11275534473) (lf 3440927) (lf 11275534473) (lf 11275534473)) (lf 7315234859) (lf 129207314800843) (lf 130307497435301)) (node (node (lf 86871620378770) (lf 3359067) (lf 86871620378770) (lf 86871620378770)) (lf 3959840787) (lf 1080987069898670280) (lf 68726792429645)) (node (node (lf 10805829783) (lf 116558433779736) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 12765570287405265141786) (lf 132507057856721)) (node (node (lf 2751782947) (lf 123159530176596) (lf 2751782947) (lf 2751782947)) (lf 55531042021443) (lf 123710025195679) (lf 141304358887647))) (node (node (node (lf 1695919) (lf 3260715) (lf 1695919) (lf 1695919)) (lf 15906218149) (lf 14027432139) (lf 136904835899561)) (node (node (lf 828750302635262088) (lf 3424615) (lf 828750302635262088) (lf 828750302635262088)) (lf 103915996995733) (lf 14698569923) (lf 139104396091565)) (node (node (lf 123156108132508) (lf 128654135607336) (lf 123156108132508) (lf 123156108132508)) (lf 68723570810925) (lf 53332555817045) (lf 2023635)) (node (node (lf 10920724719606218145828) (lf 131956428636256) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 954875284611965122) (lf 53332690051153) (lf 141304358969569))) (node (node (node (lf 12013756563) (lf 3473719) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 5302214727) (lf 61030076801067)) (node (node (lf 837756402579759250) (lf 3359091) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149973103722518) (lf 990909030104334484) (lf 69826572574767)) (node (node (lf 12013854883) (lf 139650057355316) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 139103322218715) (lf 1153058410315186360)) (node (node (lf 128105521225897) (lf 138555109113976) (lf 128105521225897) (lf 128105521225897)) (lf 4899528773) (lf 1153045214430625952) (lf 3260675))) (node (node (node (lf 99516339658901) (lf 3342661) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526761) (lf 62127843434569) (lf 1071986469458493610)) (node (node (lf 12684894365) (lf 3416479) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 8120967241) (lf 1144046262788374734)) (node (node (lf 95119098552483) (lf 1867876) (lf 95119098552483) (lf 95119098552483)) (lf 1597507) (lf 9298167940976811344028) (lf 139104127525053)) (node (lf 129204361732267) (lf 1044949476249747592) (lf 1053967672365564066) (lf 3326221)))) (node (node (node (node (lf 630813) (lf 3522851) (lf 630813) (lf 630813)) (lf 4094009381) (lf 1053962173398221003) (lf 1062975421309026468)) (node (node (lf 84122774184073) (lf 3342685) (lf 84122774184073) (lf 84122774184073)) (lf 12550824099) (lf 5704933443) (lf 139104396091627)) (node (node (lf 12819095707) (lf 131951596797976) (lf 12819095707) (lf 12819095707)) (lf 102816351084699) (lf 121510733439179) (lf 132506789224625)) (node (node (lf 319523) (lf 136353669906516) (lf 319523) (lf 319523)) (lf 11953868503918762827842) (lf 140202833862863) (lf 140204310388927))) (node (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 14027432133) (lf 132506789159081)) (node (node (lf 50031738740763) (lf 3391851) (lf 50031738740763) (lf 50031738740763)) (lf 103915996881045) (lf 51132995624981) (lf 9298240007368016167084)) (node (node (lf 2885984291) (lf 139649252048936) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 68725718605909) (lf 1728691)) (node (node (lf 128104447402149) (lf 128658162139236) (lf 128104447402149) (lf 128104447402149)) (lf 1026937276964864197) (lf 123710025212113) (lf 141304224686305))) (node (node (node (lf 29138736029715) (lf 3440955) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 14027448523) (lf 131407546245347)) (node (node (lf 1286173) (lf 3539315) (lf 1286173) (lf 1286173)) (lf 3825639449) (lf 135254830104774) (lf 69826438324303)) (node (node (lf 8338730055520019054755) (lf 119859250413626) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705583) (lf 121510733455517) (lf 140754200363192)) (node (lf 8560081976655523119240) (lf 114912455614661) (lf 6778806339) (lf 3416479))) (node (node (node (lf 810733705035423890) (lf 3342663) (lf 810733705035423890) (lf 810733705035423890)) (lf 97318457409704) (lf 12396644407632502292552) (lf 62129722712165)) (node (node (lf 14832607389) (lf 3359103) (lf 14832607389) (lf 14832607389)) (lf 136351858360472) (lf 1794139) (lf 1144045712696787118)) (node (node (lf 125905692565667) (lf 2064508) (lf 125905692565667) (lf 125905692565667)) (lf 6644392003) (lf 1826911) (lf 139104060407996)) (node (lf 102816082649251) (lf 58829979639883) (lf 1603340847750594596) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p2448801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e5a5dfc05d177d2f1642888b305a2189c1ab86c90f4d2f0e03a82c697830bec03d82fe977f0e4c26a4bbd97421d025ddc16f14bd19b63368328916f1d143aa47e1916e1f845dcc9050f0d2ede37e8672976b19f42fe4a75878e29d40184bb380ca0aba5d8c19b0c4d2a9e0cd87330c4e2a9c46c4baf85a22eb6482885591d221525d5c905175323a445b4ba785c21d2a5b0cb6105a2236447b8852974b0a245d1c7e711ae1cca5d0c009001617da5cfc32b0ed12e761e083f297370bd405b4b9986560aaa5cbc6c90c492e563668786972712e406b4b9185e61d5a5c7ca2f0bfd2e362ab877c97171b043bf4b898bba17fa5c3c41d0a652e163d8877a95071d1c5414b838f621de25c0c5f70e812dfe45485fe96fb1b643124b7b93e22d925bcc1af0e0927c64f888ac96ef11f43814b7588fa1c225b9c6d90c4d2dc62bf852a96df151c3b24b6d8f7e1e025b5c67d0efd2da60cd862896cf1774342839d0bf92d96341876696c71d0c3a04b6185221cca5afc32b05812d762ee8a0d8cfe17f23e8c8f10fa120ee50680308fbb20ec20187dd11112d6e14482d293e7197432d842b08051fb63f6802091cf27cc47347cf873617f23e6c7cf0f992d66341876496af0e6c5aac5fd13e622b255cc4b115712d4e0f381eb0a22143c05e80c108020ff4503488191de22021a8c38308720ef21a7c35100460d3a5a8c4ab0a592d3e3be877b0ae22baa5a6c76911e62d2e3f388ff13f92d2602a8096968f110c21f8618968b12c4254857a968728ec20d4b41889200a42b686c4967f11141db4b3d888a0ef259dc583135928562b18a1496730f3c1c84b3780f215a426c4b3591d61d2a424c1a303c11f7e3ef88488b8f171c05a4b3387661362598c23500511f7e3ef8b2f91ca1d2a596c2f50eb12cae3a28b26965322a436787e711fe1e3a593c2db0eb12c963b28b23951223ca590c6e914852c7e47c8764963b299445448698ffe232c4344b1b830e18cc30d486591e22192589c34b06922c4a58cc5ed0e812c5e0c38633162b17b434e861a88ab114c22a4b138d6a00a2401c0310fba200a588c33106112c3e39e8674961b03542994aed89622bb2585c7450eb12c2614482ae960f0e041e8482f8d6200a23f2c7e5105d2c163718786905723a44154b03951222a2580cafb0ed12bfe47f87e711521802413c8510fce209c0dc4afd87661862575c6b515d52bee4f8884a95f31b3c57bc5db0c492bd62ed862895e7176c3678626952f1e9c54b87a890c7098401c445588aa1e1a19ec86306792a4e549874a95e323dc4244aef95ae1e1a576c59109c522ae47b88aa95d71adc0144ae98e8a2962573c74b0d9e2a32572c6cf0f112b8e56b878a95c318ec3aa4adf8db218b256ec3af099d2b6e4548a7e95b31f84473480f91de203a56bc8ff15ab1f9c471874a95a71f84473874a95a319045484acf824e0dca566c78b08ba1e223fdc03101861fec408c8f110212b2e3468a5e959310642984ac795161e2a562c7e711fe1e2a561c34306452b0647f87e7119a1c1255fca290c512af637784870e4d2aee4758a290c4d20b61da80288fc71f8c4164ab98b46105c2994ab78b2214b255ac3a9099d2ace35d802895431d1c5504ab191ca2abe47b88f4955b21243ef882903712aae3a287b70b36175427184e7096611843aa83e507a12aa65018846954f1f7c45a4aa58b061e2a551c57f09c52a862548a9f8b36138a54dc4ab15352a7620c85329537154c2964a99855e213e3f2884e952f16bc54ac6f100712a4e47288f710920aba449c8f711252a46179875a951f22bc4264a8d8f122a2e4718a89920223fa543ca6511c52a1647388e911a12a0e2d284e8950314ec3b44a7f8bb6180253ec30710b71f9c42d4a7b8d4a1dea53cc8e9120929de2ce85d494eb1ff443ec8e110f929ce2f1873294e30f043124a6f89521392516ca2d109129b63e0875494d7205441bc8cb106d29a614583310555299e14482dd03360abc314884714cb24044594a63888a00a2530c39b0c01297e2ed85fe94bb01d42694a5b893a1cca51dc43b1475296625484e294af08fc0f64a55910223bc4374a538c3a186c22386b30051294630e861b088e0eda527c46f14892936102867a9497177433f865a949317743418658948f23cc45ec90111792916132803894871d0c3da87a4948310f41168028947f10f42984a3d9202209a51dc43d0ef128e639f83150a5928de0fa8324946b0dac1b48038946717c43a04a318dde1ec43d24a2f915628b647b88e49457215c514c8d51171289e0b0861e944b1d1c1b585af0f59288e07f832294430c8c093852c943f03542964a1d8bfa22be3f188ae9437066c1684a198e6a19ca50bc61f0c3218dc0c54a158ac200a2509c3471401284633a867b0472283e21e8028941b1fec3f7c0210fa71f4c3f74a0b8d96189a3e6c7cd000d28262f984190cf1281e00380210f9a23bc3f64a0585a2238c501c90110a1280635686ab005127fe20b85a90a5527f61ae878893f71d2c4dc43c98792104c1c849f9833e06844fbc00700621f4447887fa93eb1fec01849f38eca27c63f088f893df1ccc3a588d71202238a4f6c387070619ca4f5c07509a927a61d684d493cf05e416249e580f613524f1c9df13c20b940c3892a93c30b6c16089df85c2250a4eec0ef0051) (q (ReplayFast.packedGroup 6 0x44a018c80100611fce3ff803080431fdc01047f18fe200823edc7f30041001e3ed80068fb31f6400347d78fae001a3eac7d5000d0d9e3678366963b176c58e405980ae016260bc4b9182d2fce25c8bf2995317b46544adf8bc62b7a561c2991585295e31a8c6486e31d141b842118422295a61ac4391869331e1138280998b03fc2be8cc3804e0d52660c4170a5532fe20b867894e7168c29548d991ee23645394cbd882e19ca65dc72308ca1caa65cc3d50e0532de20b8472996b12c426f48d58c6e1d6a461c8d5118532ce00a80b6996319a4298484b91d2212a45fc8f7117d32be3a187a6995b07d41334cab87621882654c6a70ce610e430c48f591ea2392653c1210645329635086a30051328e500877a994307f419047f98ff200c264fc22d041132763a3859b0f51326e27b89829933152c64bc3390ed13256128824f05a1324e2c4878a80c7018c19c82ac992303a415647f5804222843fa4c8f8d021d9a646c98309ee265a645c53b132932261e084de977b2ef43814c8796462fd2642c5db1331320e2c884de8fa31f440034875914221d2420c53b17e91f4e13880210fa62102587cb0f064121ce470887290e323c44384c818cfe266a63fc04d01de021263ec15702aa0c8263dc53b0ec931e6591876698ef0cac47ac8f711ea1d9a63ac229064131ce36487ac90d3067c2f3862686cf1b44369803110d20d9a638c58318df1b643c34c6d840a0c82635c73709c131a61e584e498cf0a641904c658e8a1d6a606c2a11819318e1e584de98c316943d64c5f89621d0262ec2e1128d31663a28c5898b718dc3ab4bdb8e0622ce5ed88b298b319043ad4c57882a0e425dec767155e233a508c3b10c3120be194832101e2284235fc6b3105d1af635e80270d7d016602c8bbc90f323bc43c4c5385220d741844c4d804a008c3604c49895615743be8b51188b14ac11c8a5981e228ec01443718246049c52c436f86e200cc1b748ff91fe27f2620c25f041130c651682aa985f15c42b78028978b15ac2b68028839f07440e783f897230094013834c952f11f436586810e05287616282c101f6020245cc63d17211c2e3a28c4d0f6a2a5c3a28c4d0f6a2aac62986f104ae2fec2cd8c450c7a1ed45558745189a1c2c51a8c530de2095c5fd859b188a310439388b912b625844a08aeb06962d3c275895c91731ed45558745189a312462986f104ae2fec2cd8c4518ae310439382911172287252dc8d90e65287633e8a1d15d62d3c07f8c3091731ed43a28b270336314c12b86f10f6a2fec2cd8745189a2aac6228c410e4e176c33e803306ae312438582d1178a214c42b890111ee235445488d9117218a452d8c2f0cfa2bac07f83c115561d143be8b4f01fa251c4c183d70c06058416482c705ea1cfc5a484e494b7296c2fe839b1309315e317897698a71d1462687b5155600e42d7812318a612cc1e884e698ab05ec30d4c538e8a16bc09184e298931d1462687b50b4a12c43d487a516421bc401c811f024614b429984e90ac23122385c745189a1ed43858c519876313e37883690f4d31362d68a308eef09ec37887288e171ed45558777170a1d143aa870b17f6166c5a78c4b92e230f64ba8ae189d625ba555c74515c11dde3bb86f10dde1ba43da8745187a2aac2d284b10ac21ea401c811f024614cc2748c4987121072555cc3d01fe1ed43bb86ef0de231240138745007216bc3d4811902462aac52c8574989330f407f82a50699311e3178620987b1d143da8777187a2e0a3bbc7b50e8a1ddc3aa4c458e461ca435a84908eef1ed43a287a717f616b42d7859b0b4a18bc31d863d18820cac1b682570e4e19f43bb8c3318860a244bb8c3f143b176c4968931143a24ba621c4a909a528761cd8a1d14b5310638b849108821de261fc2dd151d30f63858754987700e451a85af0f512a3e0b78a8f177530e6005800d181530de296852f071a10723fcc8ef0ff1287650e88dc951f2a3c1554c358706107258ec625163a17f2619c0fb15d530be5c1877d185e2bac618c4a901f6134a617cb13128d30b63e587a4919323bc4644c2b85160aaa614ca2b05a130863d78c20984f1d0c3da8754984b176c5f44c23857a1872610c7430f4922564748894915b23a44564bf797ee241a533c16f14cd307e17c875a983b19c42994c1b82a617da3f3c68d0fce2be256ac5e30db22ec2428cad510a1306647c885505a521664368858982f002c0298b86982b19c41944c1380ae035a608c6c90ce9303e1ab8788981b014c1914c0b85461d0253cc7330f0e29e446d4c0995f22eac3c54c0785322c62602c9070e0e234e46a88d298071d1c26f4c01853a1d025ffc63115f92ff625484de97f71d1c3d24bf98cfe2e223fec7fd00612fde46a88b90c49229e3578b84914b229c4524bf58d021d925f9c00b01aa2e1a5f8c7470f592fbe3a38740948f291c32d4bed874a190a5f5c73f0832282418f853297d31a342fe4be78e8e138a5f2c53517bd2f8e33e861a947b0cc43b4479d8f3a19ca3f3c8b30fce23cc3b248d78e6606e451e88d697c31d2c34688e697bf2b4c3b44bdd94ca23ca47fc70311fe2f6e48088cc97b30a641914bd780f602da5eacb230ed12f4e3b28bd196461e1a5e7c8e70e952b4e56988f8979b1b2c5e5c5e30c4929362fa8a4c97930d5c3d34bc78782) (ReplayFast.packedGroup 6 0x15fc6e68dc50d7628546e04dc5896231142b18aeb1b8937360b786c906021dec3bc8563069a08c44bb8d431b9718bc3914dc989de244a6e3c6a50d5e15164bc8b9512f504162a283610b1204126e2ca0113821b344df45459a9e15fc2c385449b8725e46d8c6cd12f535764958d5d1b6227f26dfc6350ea936c648288ad109630ac1958dbe9abb27f44958d5d0b0e16242bf8545920a212c6be8903103e22b40b58165051613fc2a2835f0ffa27d42588c451b7a1dec19582ad00c236c46dc87d48a8b241445685451b7a37062588c448a8b24144258d7d1206207c42a828b09fe1dec19582ad0612018403280c31026203404682d2820b05940b7890510960dfc6be828b12122294481881f115a25dc6e08dbd0d4a1abc3be897912f60cac6dc82ad0612018408287d50fe2151423d85bc9b83240c40f890510aa0a2c3bd832b0612041c1694dbf8efa1dec6dec67d0ac6285450086bb12f225dc2ee816f0bfd36e624f8d998bd2205a6cbc5f503f619d26bec28b065e019c1564bbf9b0e2efc6cc89db1b2e24f44eb82eb0e96238c501828b1afa1e146dc4dbb855a03841844db9927a275c1758a1a9b6f00440dd4d7d927a275c1758d7c9b6b13ec4914db38cb610ac32e4d9793ae365c49e4db1902220cc0f7830b007e030a6d7c5ed0d52187a347c68f08f61c0a6d6c2eb12f936ae0b787df185536a60b786029b4b241442582ad1b4301742694bbf9b0e36644d0893d13b612ac16e8da10afe22dc57480871b4a2efc4e2862f1b4f09ac4e94bbf85ba0a2c0b7835d05a6214c2ed8bbe9b4b0a2c48288551a89368e36789d29b43353c49e4d999b3225c26cfc24b0ff531163be8779188a14b26a3c03f1a8d3666180855d0efa36643bc4d9d88d230d26b3cd67061131262ae877d0ef208e42558c491b3603ec0148a3b0a6201346784d9b895615742694d998472310c07d834c9b2f33a41758ad69acf206c4854b538bb62e8a40cc4ef12491946175837f8516359a196c2af0e5a1304300426b8d9e27f2112c37f120620f44858b530bd60ff41ff86510fa21f343f689f5065a05ac1358224825b0dfc2ee85e10fa2001c40c8889025a16f4212844f0809365624f84a10f99364e27589849b2313b449d4d8792ea361c4a14d8f9af221746c6c4a50fa9362e1ae8d898336347a6c3c981125636166a78d838b0625ca6c0c9270e962a2c6744d7f82de2efe4558af10c022efc1574d7d8e962d2e5a588e29af713dc4c24d798bd235de251885c9aeb1b645774d738db235c669287869adf353c49d4d6d89ee25ba6b5c61d0c3208dc0c54d69968e12426b3c32d02d60aaa6b2c6251ac728a448389fc9ab31a946ac8d61985e1de26afc4a5094602fc4fb4d5d9a9e24aa486c4f91219356e4e4847d1315356635d85ed0ef608d4115861f0cea19e41d6846b1685355e44087ec9aab350c3c34d538bda1a943bc877b0c3211146a8c0ff0ae9353e674835d05ba066c6a6cbad1a3d352e317861a9a930d7450d4d47818601a440388129a8b0d741694a798bc61b6453c4d438d9e25ea6a0cd39137134fe25683ad072134f62f189be9a771b644df4d3985d61d2a697c2911a5d34de0608a069a6b1d0c3d44d33901a1ff2698cce91a5f21744814d2d800e21fa695c5db154d34a63ea88849a4f176c42e4d25920a348e56c8d218e96249e17282e1124d347e14882d09a3b07dc33b4d1b89aa0e042724d19937214ec4d64d178b5a16bc01c4d1588c611b41fb4d13840a20ba688c47b08f220ea687c2e705ca2432686c93309ee24b2685c12101b13426674895a9a0f1afc0148d05876a187a681c25f04c6057a680c205194a19d267fcca50ce533f601b846919f719ec4488206892f118c24b4b738bc62dca67ccce912b133be6778cf7939e1a0c4e34cf5939e2754679c6cb0cb133c609080d699df273c67589c699db176c34185fc99d717742fe4ccf999e272434189c099d30d743c54ce788e216c4672c0330df9338e2fa8ce185361d0266fc70d0e2a19ca66ec4ad0be61d0266cccd919b7336c27b84fd1231336e4c384fb122933664dc892109f2263a66bc3a507e5335636589b499a70a6c3a081530581334616182c905360632667c6810d1a26fa666c9b309f6246a665c9b30a76269a4a4c00d02b6106c33d4883910625243b24cc9998e15e42674cc789aa03f42674a5b853a12bc3a049498ece0cc44a5853b12912406113867491ef0e0c1d488e09197002414e88ca91e328f43b2868d129923be57d876691d3009406b48e18ce6224436348df8cea237630f8887829e221a46dc16f14d1232e03a88a1858a0b0c11a818c9107220c3b2489988320e4244bc6350eb52246339822d0cf5221e114818a9107258429d895e82db05b452f486b84a6331a010c86b0041001e4358006908b21ac4224031914200c23ecc8a10fb121b645088868fe7232c3f947db91961f6a3ebc8cb0fad1f5647087d490472384411480d91c22032403c8e1100d1fae47087ea90c323c4441483391e220ca418c8ef1061205e474881690bb23dc52d414b91ee052a41ec8f71131207e47b885c8fef24043fb481d9202225a112c86d04491ffe43687fe903721b4430473391be1cca40bc8db0e65200646e8732894f22442534225907a08920a5c81d02951ffe40f814a8fef206c0a54113902e))) (q (ReplayFast.packedGroup 6 0x20de1ae88368fbf35744828ad90fbe350449947df9aba1f7c69c893b05ba352270dc61f1c17221c33c4d6f910e186a6a4cd5d120a1f7c69c893b10aa0a2c6a44d39920a2b6469c8e0a8fbf0a2c18087df1add360629e8e209adf36046b74d5d9aba24cc70d89b89c4b17d43a04e239c32134a710c0bd0a2135766ae8ce89c3f38642984e1d824214c270cc0ef009a01fa6aecd5d05160c043efc7df1276275c1ae8583135a15fc16e8e19108e280c50d47df9aba1f7c70d893c8fbf160c2bf828b0602386c49889270fbe386270dc2eb0e960a2c4718a031a913866255855d099e134c5a8852b00ba03bc02680d7070610e415680350656107470bca010efd0cbe145832e9abb35744ba4e158d9e1e1a648c6a50efd0cbe1978c909c2720cc0f74e118712119c1e84d5d9aba25c2707c165055d3836352861e9c1713b449740e181c2250a704c3330ece085c183416d8d3205b26a2c2911a89381e27d890e9a47348c47c4e0586ba28160cd8a050e95380e21b849081c303844c04e018c6a22da645c547191536ae1ae8b3a81c303844ba48838a6a310a25ec9a513722b4c198828b147a1d2c47288e3103e2a2418485050f1504164dc87df13722b4c1988c2b02ca0a2c156837f137236ac4d2835f06c20c044418a3d086a150c3f787f513ea20e4462858b165e04146f08d790d361b545774105903e12f2070c0e1020a0d7459d89729bff0ecc6fec4a909a9367e07c80b6967714ec2c18a3d16461e2a3fdc547147a23cc54484ed16761e2a083c1070086030a070c0e1130112f601f8041061621741248dec81c312f427f81051b3e24cc1ae82dd05160cc46fd88f911e6212c42d8a89055a0c243c4878b159a038401f86e502161fea6fdc28b066228f43b3843514fa154407280e906122276156884b10bd15462a887db1139227e5698331051628f43b3889f1beb03a46f9c7df0559227e21a8551113e00843ef837e9b3f12f427f810506ba37cc6cf82db124e2c2c49d4d9f85160cc46dd8d9f0f162414481884b155e207c61582ad147a0c241838213027e00fc2a487f10fea1f6c4118839102a05d40618b65005607ba6cfcdbb05160cc42c485871bea23e4479884b10b62a241568309060e1e2401f8d9e9b7b0a2c47288e315e2207c5448c2b060e1e241108dbc9be70b746f98837895613fc14583311b76369447c88f31096216c5448c2b06fe0ab418483070f121e2c0b2803f049616240618815106e1b640f74da585160cc451e85351bea36943c54dbb85160cc46dd4df58b6a28f26f9cdf3177f0b741458331177e36ee64c88f911e6212c42d8dba977f13fc1458331177e1e2c482890310962154557881f05a628f418481070a92195a5dfc4ff051637d45578bbe9bf3326457d80629bef161c2c4828b066237d447c88f31096216c54482ad06120c1c3c4805f1b3d37d62c3858905160cc451e87670a9229f43f787f513ea23146fa8789120a240c425881f0cae0c226fac28b06621b8412586d7060e1a6c42f884b11b529f61458a7c9be713fc4cf82eb0e960a2c19888e511c62abc578881f151228f464c83090f1615242c486569be317b430f4def9b420ac26f6c65303dd37ae1d986209bd3267c6f3c4ab09a5379666d8de38766133a6f0cc2b06fe05945034ddf875a133a32bc28b06fe0ab43ed803f102a030a253c001000a129a25ec981020a0d7425e8974803b0a2c47c88f31096205c42d8309060e052432b81ef003a05ac06180610561376e14583311b9e2b34482890310962abc40f8d7d06fe28f4184854d1bb6203c3f64dcf85160cc43f987f9102a373c51e87670a9a153c3f68a7d86fe085c53e88469b9f0a2c47c88f31096216c6ed83088ebb24cc145833113720bac6d589b313f623944718aaf103e2a243b383070f1219f432781e50d92373c33a89b4897b13fc14583310a8e28f447c88f31096216c5448309060e1e243c5824b0b12161c40884eb097a24b43f98745102a376c16d875d0d9e18ec49c44bd91f213fc19882dd0496212c1458c2b06fe0ab46ed8165097a205440b88371bbb195c0f74d9180ce0ac2408c5870b1236442a38a3d11f2212c27f833113ea204416e8ddb851635f41568061018517a6175828b066223944718aaf15e2207c51e87670ca230ac6be82ad086a059403084bf0fda1fc43ea8ba3101e20c42f480c303de0c2a082c10512853766277890e9baf1b3c4a84dd58efa1dec35d8a149ba713b44a54105820a25d26e8ccd5136d373e2f686d91369373640188a30b1d372e4db86cd13690416082897e9b8b127c25087d09b830e4c30e4d878bda186a6a6c19b1a9a1e225dfc4b10e8a2a8e429890305a61e2c0438aa2820b2efc6c3810513012dfe5d18b7e849f091412781b69b7b092c41d4105820a3572699c2d3192a34cc0464d5d89da25f25a9cdb903dd041649582dd12563574082828b1b8215fc3c28b531b7a217c6e2877d06560c2405c8dc7896214b26e2c5631b892d4e18086c905161dec3bc832b1722158c615834d108e08c442d83090172350c6e589770e461c9c31d849108be14cc24d8b529b8324ac0828dc11b7a24146e285631b9a371c4bb4dcd8efa0cac495867d05162a3a6e2caeb1402370a6dec8ad109630ac1958dbd0ef93706180877b065630ac4238a8919f10416082816f19d2) (q (ReplayFast.packedGroup 6 0x3fc4164ae5802a0fd2505c5e3141529f63098615089528b639e8cfa92170ebc6ae48c58b162c1244ec4e508da2c1a446c46f160d20ae27e89828a170e4c26745058b161e1a262c7bf0ef10dfe24e85108217012c03f40c18f7e1df2017cd91165600b449c835d005e030449d8ae509760cc414589051206212c557881f147a1d9c7158307061214fc2a6854f0cfa1a3434081e512621f6c3fa8935113a24da060c02f0182348c198828b147a38ac2a6854f0fde042c42589270989042e42f89050612391c566810b13e909b651682ac818334943c5402f8b66030401781af92062b920a4c13f042607ba060c33105161e2c482890310962abc40f8a3d0ece38ac183830901ca1a4c34685510fb61fd42848809104a205c0a4817514d20ac404d80c082cb393c47d40e1828605d2016cb2b1b2209b40d7835d05ba00b2017c33105162abc40f8a3d0ece38ac28283090d2603942a8402d82ca0cc4145802d01c205941bf8847005d0dfe51e853f1b9d00be0b28e65147900b6016802f0b16376a125c16117c50596198828b0b66092c28580e191f223cc425885b151229a41bf83070612391c3c481650216038232bc0311071142e2828dfa8497162c5668b231bf506be136835d035e0b74198828b0a1623e4479884b10b62a2453482ad06fe0c1c1848789159a0594030810b04961ff401887d510722d4a285c331051628f43b3854d0a9e29f43fa87ef118a142c34d88db108e216c544830706121e24566810b049627d2285c28b0a16212c6dc82ad00c23782285c85f120a399a0d7c2dd133a0cc414585b3035e23e4479884b10b62a2453482ad06fe0c1c1848789159a059402e803f0216092c3fe80310faa396441c89ab03de142c6cc41af933a0cc451e81af1bf509b6198828b12160d743c589051206241c557881f11a628f43b38e2b060e0c24349868105ba212c1458331055a29a40b280e5105616cc3ed87f50fde202441c888d03de00ac01786d704da091c32b853f01821c1c0dd801108fd242e198828b0b660d743c5890512062abc40f8a3d0ece3824183830905ba039421a87f5118a1fc442583310516236c53482ad0d36059401f86530faa363c6dc85508a0b16342c58331051628f471585050a82150c18487ef103627d44858e469b9f0cc4145885b15120c247238acd0216373a733c3070c9e1e22732c28b0662131626282ac9cc723cc40e850e8183030405e806896572cac4954e398f7a159c26c84d30bae174439b8463087e1d541f58492965738e46c8897f12f61ef459586cf06ba3532730c5570ba21de43be80f704720d3272fcc4309aa159472ec3e11cb70e041dc4e598956154c2694e5789e625c272ac56507712fe60b78bf89c7338e44954e5396ba39465818b949c7336b471c4801915e2002727c8d30e0539364c48e4b89e22662724c98b09e2266a723c35f1c8b1b5c3c44ab38d722aca721c4f1133939062b38c429c7f1b343c44e3d88fe00844474e3b89ea267271cc97b12fa1d2c4718a8904d538de27e896e9c6b154c2558de29c6738ac71787ed1c63152434987649c5f152c716c3350ed138ae1998e298d2a1d9a5bccaf30d1a2de452f4e27837606e410c82729c431a2c3b34e1d8bce065c3134e13899e37e61c18df788720ee26c8cd91128537b627b89449b7b15742674dbb89d6264a6d5c47b08661c0a6d2c0b90615364600e89809b0b0ecc6ae4d6f80ba135a6aec4a9099d2efe1ad89f4967701e4269401d803a25d244ec815107217b450486790822353c0b082b100c212fc061881700561fce0a48dec835f0a2c29a850518860c2402e889c820b212c15640e193ea1b34709401d925603841988105051606bc1ae8b3b177e151c51e88f310b62a24184878b159a1e24085828b11e6216c183824b061223e442580310fe627d441c8815003a12846e280c302ca36425dfcb3b177e26526a7c61b0c3e18d41db4d4995f628f26a3c63b0eb5350657d82ac835f0384198828b097606bc2c1858906ba12a46a082dd1b76369447c88f31096216c1568d470611350614582e91bf2160c6fb41af86ba2cec3c58903155e25cc25581ae92131b8c1e28bf7160920de1d984d484df2abc551422584de1a5438241af85ba3692070c0e1125504b605980b501ea04da070c10501c206bc4bf87bb1a8225ec145897112e6160c24e8537106e24144818909102e20f445284ef0bb23604287851109d60fec06080bf12de0894096897912ee1a9431a8d6f0cf135065b5890510aa0a2c6a7857f0e8a12c4271835d010e0b741694d3990f60f1a5b5c26b12f527ee2778970835f06bc6c2489f8bb6205a41bc5831c2906be0d7897e8ff721e41e341af86ba12ac082828b01c21eec2ae87fb0f122414483884b10aa234c4bd84d300ba0b7416882af055a06bc1958b6b0e09204667885308ff7038408287bb1a851f7e6218e1916a112f670e852a820b1f7c082893b05ba12f23aec69d0c3117a61158674897b26e4198828b097a0d744cf87fb0a8e28f4479885b15120c24183878910221e2a25ec9b9127620dc6d589ac820b1f7c69c893305d6041427f889f132e27ec3ae836106be17a2082c1050979227e25d82eb09fe227a408c24b102134e64938ad70fbe0d743c58acd0b121d2c6dd833111ca2abc51e87670a9236f2558cab11479) (ReplayFast.packedGroup 6 0xe361c6841a9f67002403f4fb18d961c0a556c011155a2eca7d7c62f184d3eb619888ee9f570bd46324fa980f63e9e17882c49f4b0cc43b34fa39886012c5744fa185ee3192755ceab11752d5e2ed8b569f3f053c0c64f9d86861dfa7cdca7107e53e660b78ef09f2f081433a4f9580f6310a7c9c07b058d2a0e2588a829f230bc403d8cb29f1f0b8415643678d1a0d9a7c6c3931ab93e2e1d284ce9f130a2416a4f8787363e162a38b548b6f1b943c4824d1eed0cce19985b69f070e4c2fe4f81915617f27bfc4d909a612b41dc4827904e0b527bec00b00fd1e365d5878c9ef72f543c44f798c7a1d6a7bbc5db0c4d3dd60c9815e9ee71a0c2ee8b650bfe0cac0b082c09ee31d143a04f6f896a1d027b6c69f0ef13dae33e8a2691ef0eb447b4f698a9e1da27b3c59b0b9d3d9630c861f03a2192a7b1c4b70e811b5e36b8f6186c61e2234ac6950ece086c3824a1f8972287a7afc181058d114e229845d0e053d7620c852a9eb70e143a04f5987160f427abc7b30ef93d5606a83269ea71a0c2ff4b558d1a2d527a8c53f0ec93d3e2d884e29e9b0e1c1de4f4b81aa14c27a4ca970a8e233c7a3caaf17e93d1623e839b0e063d0e6ed85fc96af151c5ab4f41870e0ee2707c3871e010a361468e0e9e7f01ec2694f3d8d4e0eac339846f0721319e1a18c669e7719fc32c4df793da37da79cc96d15aa259279bc0fd167e002c0404f35840a19e2797c2c5058203ec7974f3385320b041a0c33f068200a2798c29b0be20b14160861b0c3a03ec2238f2f847200a2796c36904061bd43d687350ce93916101832104ca19d2121c2431c893cae3b287690d260cd43f64f298e720c8c19480ff045600a2793c2f305ea005a792c0cd02013c8e2f8861e9e43112407f80289b1b128c6c64f1f853239da78ec0ed01b13c6e78b856d178a2bac78cc3450ef53c5e3be8779068e2baa78aca0106961df2789c4d70c2e0b1a6e7c8ad1096373c3004f11891e1732787c125012d3c3614d88c7853a003a34dc021118e1a6a785c5fb1b9d3c263a58a2f16b93c1e03a807d01b13a0e2558e8316a13c1607d807e9e0703fc079832486cf0b741b34f01888e0ee277fc43d08393bf639c8a6e9df710e420d4ef981e2035a77bc229040d3bd635b877a9de703cc06c4ef185c20a24618cc310e952f8e2298be29ddf0b0c16382f303193bb63d98778849f066412786269a9335245344eeb8f7a1d52774c58d0f153b9e36c87889dcb1794771c5e70fa93b862958edf88e219ca76ec6f30b521eb276dc7ad0e1a1ea276cc28f10b923d647a874a827b051c09e82aa9c1b17b47064ed78526128442e4ed586860b1a769c53f0ed13b461b483209d9f151c51e4ecd8dd21f2a765c82302e93b2622c86249d8f080c33d4ec584ca0dca428c85105a53b0e101836906513b063c58acd1b993afe31e82f89d7b1d643aa863705f13aee39a87548dbf1b7c3fc4eb986ca0b4c087878a9b531a5c6d48eb788621d92714c3371c513ad61b2808b05a53ace33e8bce9d6312ac26b4eaf8a9a1d92756c37b08053aae42c82d49d531cdc3d24ea78cfa1dba433c7db10ce0cea752c5ab0a552cd65148b349577066c1728abb0e953a8e38183db0c492a9e36585e3154d324e1b08c929d431b542c387869d3f16543d44e9d810e138a74dc363192a1e2274cc2030ce93a5e2bf8cf89d2b05bc5c7cb8f0e953a4e09381210649177e2ef85e10f993a4617b87589d1f2d24746c03507a123be47782ac9d1702dc0598117026d3a2608d80ae9d0f047c2994e85974623ca741c4690a613a0608f836c8237046c09b4e7f8e721d6273ec171171139ee35486a7005139e617a8e7780f60b0a73ac63b07f139ce1a4834b0051298e3bd877906920d2c5314b318ef61de430d80ff166139c61a28347185e00a42238778989331242ae877d0ef20d141a38e6f888e00a2734c2351cd139b606685309cd723e445685fc9cd303c41aa4e67845a0c9a732c73906460ca411583549c9f0c8c115832886cf0a242ed8bbb033622a45328a030c4e0b54168810d06cd2a163818a850e95391e08a85ce848f091c0a281ec9c732f64193825d193d37ee0c3861a9bc3176439d850b0bf9376e45588ce900317744008bf89b9f1cbc1554cb98ace1de43be8239197200a46dcc4431a7317342eb811b026932e607b80fb1c710e7e213839e96f320042fe48b38d521a9c16082c501f600a23f3c3370b6f1a643b344558bc20a3442e43dd8d1a176c3678b790f0e22cc3128b1d0fce22d45d4843111562abc4688a5f0ece1c0c075821f004211542db888f07ba11fa459c6cf16f21e1c2ed868d1972116445988d1119e22b455785fd0eca0de469c843110e2130c1cf48b38d9e2de43c3845919721e2445981110bb61a3438187f91006222c43f8db90bfa22bc47d8765085f10bc2db847e9b7311641bc83c696f31b3c2ed868d120a240c48388ad17522abc4698a5f0bfa2bcc5bc87650ece1c1410f8431048203ac3e94cb98d9e176c3468db90f0e241448388ad11a632e42fe4db98d9e1a346dc83db0e0536e636785db0d1a234446788cd115a2abc5448a5f0bfa1d943b38789043e0e6407588b31b331fbc67d4d8f8a6a3572459c6cf0d1a09341218af311661c12691c11d012d33ee22c8be3822227d25a9c2d3049a0b52595c4d309aa)))) (q (q (ReplayFast.packedGroup 6 0x11ac0bb87a504761cd40e1815ea23312c47e65117a22e254a6f0c5a9001a1e646f090118a5612ac1de83bb087e0f842394de18f2a1f2c2d4829f006a0e4c20b845f06a212ac72c87410b9e404403d897d222e25fc6679119115e37844bb511991d62e9a88bc951129e25344ef8f08a22b033407d8326a2270334258852d2223169c01c510f8052104467f500d86824032886c123023a0ca2885c0b711aa006a884cb351eed441e27689bca20b13b42c889bc9ebb12dc7ae4bbf86b22efa881c73b09ca138c2368f58a20316742cc80389deb0d2477a4ed585323b5287fc4ab1d0630d429850fd9e1a0b1a87dc55d095637543bc86a5156603c407d8e830a6230d426b50f98e4e1c8412982270c6609fa5a2c033006a1bea06ec4b1096a03cc5a280dd089210ec70750f7891e175287ac6331bf543ce7868740a06f11f481b50f18e7a0b12877c17b14a143b6873807b09a611146178e7321d7060c16450e9812600e2873c07b1bf934de05e8d36a1cb1ec485750e38122016a870c331191d437e26a8cc700fd437629a84cea1b717042674c9f82ba327a48ac4f509e2245286cc2570e4d2c4e3bc8b1301812916238812714891ca63948721046609fa86bc8230fe1435620c902aa1a740442ea50d18de61eb2867c029076a133a866c98913222d944c550cb955e31ea864d02f09a5431e0c082c4a18b0624797861ea1870f34273501b8b2e406a860c6ed04f61c9285fc15702a2077a370c29b001d1b7e37086de98d701dc16144e798d6139a85ec037006a00a406c841721760a0c35e823aa1771c7438a823a9cdf310c6ae80fb1cdd42de85b852ca17312ac5a890b78a5603342088028a16b1d145fe4ca1868a32827abc5671ead42ce3d98c9ca1630b9c48950af969e2c4c85550ad8c76309a855c77b0ef215bc739420b8456082a854c17b0c391f8636c87e116e5429e0bc82c0a14b1df45898778a147060430f50a1840200e284cc73f02fa0d2416349ef8bc627ba682d09906920d2c68250998e7e0b1c84c84cb213f2acc3bf509d8b9e1c6c2e8509b864e047c06c50998e7e01f416350978df61eb284ac1350b9d424e3bf9091868e423e1a28028a11b1df43bc83471565422e1fe883a9a0b1cec0148ab31a09422601a8ce4a10f1ec48428b4f068a30ba842c7b11e2d420e1608bc1058d3c6e3df8f1aa10307e41905025863a409283fc2db058a249a83ec6eb20f71bb401c50798be641de2fa800ea0eb1bac01c507380de134a838c22310cd3bce1938321023e3bca837c17114be088c155506d8d3e19da835c55f0ab600a2834c73f095a12bc162906782f2003a832c07b01ee03e473b873f09a53d4e2ee8f52a0c708d40c850618f72327282fce730ef6417611b82c6a0b71cec223844909ad37ee0c38dfb0c3a111c797505994ca280c5b4872f05a9415e2f881a6a0ab1cd439b9020a0a717442ea8441092541462cd8c9d17f609941b68fe10232139c1f285d4a09f166c64e8bfb06d6293c60184e7209b12d404b504b8f822aaa824ce77058a411e11a904581fe0d4a821c239046e0b22820c54716b140fe39e873b0e6a28cc81ec5ef001d40ee5008674a073103429550378d0205945fa503588d640ce2588533150614ac818c0f31fb1329e19e84e3095212d4040433d8096025a127c3690642097c3d6421b824e329a086c2dd0336176c0b78601115222c45328a030fca213c7bb862905a20b5412781b705560abc22d810d0436039c3fc833ca05f15942b480288f1b1b3c3c68af2a05b156c298502b8cf219cc12f8206a04f19cc8138676a0531ba467f86770f4e409e2fa902584ba081a811c5610ac639cc6514f159e2a1de2810c3b31bc6186430e8cc70892407e11b8028a03b119c1c4841aa03710440148559018e14b280cc2a1202f0a7c0074fd9823a3f6280ac5d10e32173a809c1610475404607a8134a01f1a044a7500d819a0c9a805c3cd09bd40261e68bfca00f178c32c5005848e20c43f650038dde1e92800c63f0e553ffe13c87269ffb02540074ffb8246016a0eac1d5002d3fe622f8e029fef240c4fe4b978bb62e5a16cc35d05220b627fac4930b993fce37a86ed12ae3fc61ee89509fdf0e6c58e4fed90ba240c3c74bd197a22d627f5c6d9129d3fa614889409fcf10ec20e4e859d0a1d927f2c96712c60d9c4944fe392c605bc4944fe182460db27efc5330a5603cc06b4fdd804615f27edc0651f593f6602980d69cfb1ea473e87a49faf1a344bb4fd58bb617f2645cc8b132e14fc4d24fd387c60f9c2254fd19f9e14cc29580f3088215f27e7c45f086e12527e6c3510a6614ac07984450af93f2e04984e29f9303ec1aa4fc78b5a3f1637987a49f87099437d4f3d87ea0fdc21f83bc9e773d244df4e7d8246293a37cc263007100b60d6802c805f1e0c017401d854a0072203c5f3080d1bde3438e7c8aef1bdc01b86f88ae715cc0128576805b1e0c016402f854a00ba00ec7830039101e2038f3c9d2b0bac74a48f7870e23da4a4c73d1291346e2568d1a9e6b177479d4cfd88e233f25bec5e316f9383e2fa8f34873f0dec1cf47f3842e1fca69fc5ef1a7d182e3058e0e9def053c77b4d2380a6348a7e0c18b0c3d3efe1ae8d1e943b00240c08a1c9f7b0e1425483b69f770cac7784fb9853e1d027dbc74709521d027dac7af0ea9) (q (ReplayFast.packedGroup 6 0x18fc31d879b2305470625b91338972003a67bcd3d19ee1e2c4828903115a2abc5068ccf226528364e289cd141a274a8dfcccf0ecd46f64ae896109de244267bc9c71346264c4ed8cf716ae26f28ddc3dd13a146e64d084ed137546d667789da91d30eec1df800b11d145de1f5843f077d45d621f8726958b0094013835283870f841c083ba8327070c0c991b3007245d48a791771589453e2f8861523412b168ba81c3032646cc01c836921fe0c4c3bf84ab186a14ac2bf80cd053e0c0412b825d04ca0d5c1c98ac5229e44b669e91b50c7a46e44e289db139a274c3c5867f225946e666789810f1624148dbc8ad0bfa25da8dad13913021e2c8cf8905115a455a8a7c00d2026453c8538647075e00a48c0c17d0475453e31d8727087e0ee2809c7530e9a334a562d175032643fc189877f0956070c61a852b0afe03348d9803906d2095c12e8265001a0d5c1c99153158a3cfc80991a30c860ebc01481770475404e8c08393075e18fc0149013229d46061dc843f23012b165628ac713b52b1685891a522fa238c5628cee958f2b1c8d251758386064c8d99175007146ce093811f16a146c63e38758a35f271c4e789d5235b0b8478451ab937a46a627d8924948b333c52289c4a2eb45d48bbc5f5231d45d60198193095600248ba90fe8327070c0069177032617c430a8a35234200e406981270a5e30d42088205076e19d431886fca3430a7c1308f7583fe057a0c9d177053e070c006835707260ef41a883bb004e10fc70783ef224a049c01c886303fe0da40c986410c76469c7ce91a11ee9469e2bf91a39a7a45ec8cf878b120a22b42fe8ccf148b273433f89d28327049c01c825706d207fc431829f148a3e748d0815f032618fc8d151a5a1621d2a8d1c4b10b2214c43e483130f01468639d877f062614c2522ce0f1a7a15fc1ab9153148a18fc6f089810f16241456c874b09da0b6c0ed859102c2461c4d94a45948a460a8c6c2db0581456e69e919f0c024634454915b1399467e49a89bf1dce46765d58ad4a31b18044548a8907ba3b9c4e4517b927e276c4e789d519de066c4548a65141545de006800922ee1cec30383bd06a20094408852aa2ef070c8bd83e1231a185431c86350c6245dc61a918f0072049c8cdd18f0072466609184e6a32f36446908968a32b25a44ae84f51221463e132825d0ce945de1ab9177231e15fc093803910c609740af8287053616948c8878b120a2b64690893b12d2464e0168952a32324fc4ec895705d624fc50289d8a31f14bc063803910c609740af873f0a55463600683bd06a245e4012800901ae462e2588530a31313b44d951878afe18044548a890f16461688289a2a2a7454c4ec51838c8a4606393917f8b221f128bec8a9115e2a24475878b0e9627628bdc00d07760edc2f88615004a10e48bbd17722f3049c08f852ea2ef002401c886301ae0974298873f02bd45d68b884d2a2e745bc6c8896d12c60f744b3517181de035a8b7cd9112d5456e5448ee696bb27145ae89d296230a2c5884b5d96ba27320e1c1c3006e00d48ad846708d2457c1ba516d816602d407a8084a2d7178c31351698bc6266a8b3c9d713a6273449e91658d96458e2f18abaa2c3066c499515f8962300a8adc1c3006a00dc8ad8374a2bb0f8426f515b8b5244928accdb5137544ce2fe8765224f449c4cc512b8b5214ba0e1c037053e070c8958e83063a44cc2f886150c6644d2899d12b0956070c00691330c760ee421c8a72a2af34f48aac60119da253c0b78936a267168c89951519396270c67689d6a267070c8958e83062644cc18e84ab001a14ac2048467082e0ee431f9150a29f34f48a0914f22a5454600683b90efe0a7c1c99150a2a7272c4e189d71dce2c0c67651519a7a00dc01a800906ae402c27384d30e6a025c0d4807b02be45040b0914f1396270c3008b031dcd453e69e89270e96239447188ab151218048a6cd3b0f1144ce255800d0b5240442338c02a257168c899912aa29727648a4d1071345451e3f089caa28345044ed50118b521bbc808514584fe450e3e28726a283276449f89c719ee3a544ab513f83361f82853c2f3214d44f617982c0a27726f44c989cf19de376c54b5139938a24f44aa810d851204321b3c93f138e0d9c4ab513793aa1f844e44d3d8bb634f289ac1a902bd44ce30a85f1053e00dc00684b10a5614b4204831d076e44c60af86390351070e0e1912f806e00d41b9512d960617f2895c351096229ca894c7c90ef1449e2a389b2a2430b0416382f1010142f64e989db139a394c4e24de19332268c4cd8e531339070e14f8037001a16a46f081c30e8642f42f886350c2a18dc3a081a90956057c1db831d087214ba85ec5a91bc2070c3a1829f0012448474184ab063a0c4c066852b0e82102423581531e821e9432090bca24316a41a891249bc3378420490929bc314bc189877e83870a7c6f085f10c2a448474183b3076a0c7418980cd0c96057c01481c3047544866f086150be216a414f80372242449c31c81a902be0c74297852d08d63aa2893c00d076e10e4892c4b10a55448e4a58ded12a544862f8829f223f1e5462f511d85122a9a88dc971223313d44894de18b523784189852f1d060d426f0c5a91bc2191432183eb2236173488c511b8b520a7c74184ab075e0c74066852b0052) (ReplayFast.packedGroup 6 0x2ca43038193197e146c3d1867291d312dc474526985ca2812463c74119c6231a65fd2411652181c8c7819309621d1c3a088e9247a41ac271812300aa32fc00748e980161064474523da47a2cfa933c4f9122d49964de88191345498e2c985c10b7e498686c8038a4bf267c4c7925d89d626e292dc559005149664c8925589ee26ea8fed25523fa1d92920d2410b4a0dba923c5910afa3c3492952418326491c00584b72481495e4cd8ee71345495651e895117ea253a929c0fd01fe0b1a923cb290326494c92a855f076612ac92283d1248d491601a9244a4ab064c929855f16520ecc25586072462457c2558e111f6e304c299525383262cfc1f0915f24a6158c92a5253a4a6156492ac4b1248d494e222857d01e612c427381230a660dd401b8c34a4a3057c007524f92ba268c0178946a49b0a445534cbf83f600e42fa8cbea4970cc44a1524980b6003a6c4c85515b21d2c4b48d8912752ca60c984451cba12c459487470b4a137a594cb2903264924093851b244a0dd2924c4b11652064c2228e5d09be139c39a8123231e0dd2594cb2906dd436613290d8a48f490c2738c350246491601b8374a487139c7ec853296531694594523f85e6191a8dbca450eca46dc47c4b29965212ac0c9923f001649061c188e8a47f064c22283b9247b0f848af4df7948a37da474c8e90a6548c601a811f186a14ca8c3c9c313ae2d544e84b29832611141a88b3d1e9a002c25b88e9165214cc8c3836ea3672e9c4a65187896e0034005879b0f421dec667ce7318152ca60c98445077e0fbc59e8351072646cc91e857f0a6a0d5c0d8863b0c8245ec69e923113a62ca450641b18afe0d5c66789c5139a276c4eb90bd0bba18fc49e87e122a206c48c34ccf8afe14d41ab85910afa03f407c914d22a6454466782db0c7e02dc687523d83260d4459e800b11d212dc2995231948a0d5c8a6cd3d0eca23e447988ad151246d42fe914ca367002c47484b70b4a14ca6fbc8ab155e1d9450648e981e6047c06b419391d2064c303918f1bee2b3c91e517986820b1a0c9cdf722f246cc0c983729bef169491e4193a2f246cc2558df711d2064c132918f246248cc39a8df907c241cc269833d14dd0d9e1b389d4a47b37dc474819324773d7491cca1f001d48be3cf8740a2f337dc474819306a245e47a5922f246248cc91bc471007148d631d86fca46719cc33b873b063a14c2918c26513da003a917c52b0a5e1cec18e86789bef23a46fb8607231e48bc09385a506e948be4748df70c0e463c0c98f5d245b48a40078cc18972330401c5229823e003c25c852ca44f483491383b69bef37dc0c988e9245246cc1ba819311d248a48d98df7095627fc01c522b895647642964df7832623a491484ab04ca463c91289ed1bee1cd400783e109a6012c5374105820a2412571cae304db25b44ab874b051609b28ddc9c313b246ec4eb522986a245e49128039238214ac67e84711e9a009c8135227804e40aa912c2651a3a409a901c0d5001d47de88291ed97563b9a474c19311d218548f6920323ee12c48e69223943e47ac2955203806e097412b91c1186a3d2c298800f062603341d59202a44300e42348f4b89723d2a870c9691396275c4e890e112a5336e8398cdaa43f27648f3874a97870a745e1521d939a2b5449e521b8ed2151c90cc99b191e267290bc9cf13b6268c4c989d51e9226f2891d12324261e2c4828ad9174e47fe4cf89cb23fe275a90ac2c922e214c2909c9d92423264c907c4f713793ce679c8928a32725a44ec91931275483621c8383076d482e3678966a41323944718aaf15121e244b689cf13aa43844ab5207936e26d48828932a3db47b41b7520592d2254c1458308a40708ec014520192d6276c0178954a3ff263c4dc8f4913a147f64b2868112cd47ee4e7868113a947b62d291eca3f325ec7a48974a3ef00d461a9178a3eb36444b651f39dce25e28f8c9a3124a13d44ec51ed83264704296852b023e30d48e8c03706d9460e3a0852d0a56015c8f548e991d212ac8e8819321fe03548f5852b06261dfc18d91b323060dcc762803704ae003c1d2838723d947be36c878ea3db12ac2c891d31ee21f143938642a3070da48c151eb8706003a8f4d1711b3544ee4ed913b13a93f8e7f18940a3cf0b844ab51e59312478e27b89b2a3c312ac8efd1db09a547768b88e58a3b745c487f51d9a2e2134a8ebc6d91399475617882c2a3a70fac21f8490a3a323a487f811f239f45c46f348e991d20d448bc9125239b168c01c5183a39200e2882c19b141523a6474835103260d5c132836904ae4704298852b01aa0c4c18d800f0efe44128bec9df12f944161c39177072645f48c191050c82469a882c57f2209460e31d863f230545f68be857f0b2233da8bec727239645fa8a8d17d236a1e2c4828ad90e9645428e5c74d0e8123a60c988e906a245e401c91c114e547262d491c10a55471e2768960a38b271c4d189cf1326276c4ea89bd0bba3e1a8d7cef90efd23a61a88193238223a429591af06dd470e0788fd8a35f1e6c3bc48e980660d440c991c10a6223a4295857f06ae0e4c8e185a5235e19048d151af8afe0d5c1c99105a20a37828c4c9d9235e255a8b8c04d22e144162bf90bd199e164469e9153220a1e2c48288ad0bfa46228e1c03311d2095c13291770e4e))) (q (ReplayFast.packedGroup 6 0x6be5ac89788327064c2228375035e2fb425b8383070e06c491881d10c2a0e9c1d6862f0c6e306c896837304ae0c3c7b8512d896e0d5c50a8029019a156429992170afe1e2c65bc9051752481c570897083a30dd45f681b1096e48c41c38381070606bc0c98445072632dc2a984cd0aba41ac1d2914d183641d43e38647225a0744585512d86020d5c8bc9237225a0c4c2bf8532a29b064c65b906b06ea06bc5f684b7070e06c491883810aa641d431e8257250a472c746830e996f0dd45f681b1096e48c41c38383035e064c2228393077e18ec32084b7183632dc29a8357234e4532917c59308e545368bd8a451a7a45346fb88b52439469e1a283730ef648dc74691ca996f0d5c50a8029019a469c2994c1b896e49dc3a1929297db06bc1ba8193088a1e645f68cb70c0e185431b8d4f095641ac60d9272996f2fb40c98445035e1e641ba8e5d077a0ee4255906b07d607f465b92730bea48bc28d90b4a45f19dc132923508e22c36586800e996f0da41b58cb700712fb60c98445035e0dd45f686070c2a353c25590191ee141d68e690b498370da43a18283061e1d025f6c193088a06bc3cc8375060214d41c983bd077212ac266855d20d61904522907518362fb489c83fb233f1d94891cd3d11f223ec45688c30bfa26fc67989c0a0eb0a641a09179058605f43a88b80983729141808357229a44e25f6c3690e860a0c5f68e8d18361d02746c29924f92fb618787410bee07e451a823b0b520c4c29947998c5e18ec1dc41af86ea064c2228e8d096e0e0c1c081b1246206bc30a83a717da28542ab83451baa48dc01c907509321f2493b879908e541d67468375096e06c491881af0c2a064c5f68a15068a48dc01c83810706168c83a4bed9d1a06bc1d683a70c2a0dd425b81b124620e1c1c18193088a2fb489185590052467c917523784ba095c11d522f8b2214cc18e83130476095c1b9519ba336238a8cfc4b724ee14cc18d8beea29f1a044bd5123896e0d5c2be80cd01fa14cc8bc857f24ee448a5f6c1af0c2a0dd474684b7036248c41c08383032611145f685590052498c83ac4b70a660c74189823b0e3e4a425f6c1af032611141ba8e8d07060e0425b81b124620eb48cf84b706d2453c01c8463090e14cc079857c835f0dd474681b120ea2fb40d741b1870e0e0c25b8679231e27b418e8533024e48da0d7c19320ea3a341c08375035e457c50a83450aae1f243bd41af86ea3a3425b9231032611141df83ef22ee41d41c38381070614d41ab8393148a06c49178d3d229a37dc4e981af13b5461e4e189cb0bba461a917c4b70a660c6c1b48039245e11ca94ac5fd115e22ac47d88cf0e0a274c5ac89c8836306c493bc3690b5200e283ace8d070e0e0c1ba819320ea41ac93a9276a52714cc18d8740a4ff0b844a65277832641d474683810aa6157425b923122be467e3e2928506e541d6746838707060dd40c99075142a467c93ac1fd0cf1467e83a8375032628542ab8445077e18fc8bb8e8d07020e0c1c98345229e49dc1ab825d04ae08ec0b0897d1a7a452493a919ea0eb064c22283bf06ea3a341c1838122ee453c31f84b7072641d47e685330ab20c740148a0924fd4a4685d823b21b21c44946c473007149fe189831d130234f41ab9277233e095c11d816124eb1804454919b951247ca83ac3751d1a0e0c1c09177229e064c22283bf07de0e1c1c981270362463c83a89eca29f0da41b580390b521bbc2394e8d86ea064c222919b09561334835927524fe4a1c9468607076649cc74686150c0e0dd40c98445006e095c8a7800f061e035402d8bf309ba1d02946c193233649d4222927f250e0dd41c98e5d0aba41ac29a8357251a49cc39a929097d3271c4ea8be913b54a46835927704ca347428d8bfca51b29148a6897ea50f18cc31f83b8a4ff49fc8cd928725194a3e1b99231824e48c2946d27f0c894a2e14c834122f208a40be9289a4060c9a943c3b30c9546464ab8289232149fe0c9919b0aba49fc1d9855324ea1f149428e8da4ee3a341b95285806e474c86c528391ca455e4559156a503348c273527f832611141dc83eb1cba49d48cd855d0aa61f1486c9276a4fb0a7c0c7527b8e7a17d4924527786e6048c09384e6a4eb064c8cd855d0aa60dd41b5927524ee18cc3e592798b4a457c5278bfaa4ef0dd40c9919b06d649d41d9801b0aa6157c09b84cd088a18548bc82fb016e336293ac1932483111491ece5d22bd32de2d486f3196d457e2d2915ea2f30a648bc519b83260dd42228b3d167e181c30a83e107d618e4318924123361564014923d24e7463c0fe86750cf249c620b86fca47b155c29a8357247a49cc8b3523d8aae0a641a08f33248e0b1c3e1923d05fd466e93884b124ea463c935919b082e19e418e8532a4eb0d5c93a91f793b2272c49d91f713a149d669088eb11c628a4544920709da495a939c97d1a4223944718aaf15121d948f991faa4e3111414c92530afa49be3e48a62a48b28541a28dd4a4832ca40c9430f86320c3c11d523d8152175267ec7950e812ca62d2923c86eb064c59486072482463c1ba800d11d233f465fc12700710dd665f92411652181c8c79245024e0dd2935c51b0ce611c437e5245997e49045948607231e064c93583b3248a0dd4091926d87a2139a935cb3f07c246641ba4cbfa482) (q (ReplayFast.packedGroup 6 0x3c83990b126062b8c136835d24154c1636486f903b60b6c4be930395de09b2980d2fd061e49dc1a892ff8b2214aa97ec1d1061e49dc047864307c24bf43bc922b0b4a1f2297ed27706a24afc29541d1861e49dc949859103a14bee17f88a083a30c3c93b9293011e4a7c1de8351004a14c489480d703a21de2187c4b1061d4be62cb919ea55f035c85084710a5d0c3e1879263255e165c942852d07d6391a957c30f0b224aba97bd2e90822231c33a81f7256d4ba6339825f0cf14abe18792630a5648ac1a84c2593fa258a5f4d2630b2a4a14295852d07d60d442e7811524550c3e61285a7011e0c3c9578643184a4ba45f491baa5e71b3c67489669fe7277c3a54be98b4600e41f092bf075e15fc1f783931fe6134c835851b0a3a07dc9648d1d0cf2003c36485d90e7a016c04890b10e962bbc47288ab17d13fce2d1803925e63fcc01192f704ee07dc33a826325f21ce402784e5254e01fc050817703b54be6979857f03ee19d4364826325e2003c03790b10e9623944558aef138e176c5f452f780ea060c01c800f05364bd60fb92ab001d3fce979802900f201f40398ff2a5e71cd42fa92a69fe7017401c8ff30e720cf42724ff39fd2003c4638d0302c242c48d288e515e20abc4aa8ff312994afe59e83bd06a2009401385311fb233c400492bf20554bbe37a8d1ca557068c0af4f8f9f1e2542672c8c7001d3096047830f255e4ba48dd86431f9a0ebc1f0839319ca14d42af84cd20d62ff492184e70e6a1ce420b92ef255600e40fb867504c64bc40078091184a4562978c17702bd30966128ccca55700cc04a86fd2555309661288e523494bbe0c182c7058a0cac11582f1234a19d447288e30d922abc544876925db25ac4fe89daa5d704dc05752ad80661bf495a4ce58a56105c269922b19ca4ab2974c08f25cf2fb43214c2591562abc61292e592ce28f44a852e38dea07dc33a52e181a2003a96cc68d1f490c3e258830ea33f14bc2e7811501ad27c64f88fa4861f023c5228393061e4b6429a8445167a157c8da8e5d1a7a370c6fb89030f0e15fc92183fb233e4a6a96cd1a725b14b7e0c182c0a5bb16445fe52db99b6454a94bc3dd12f52c0e5819296a5b30c3c1c983510a56164496bc57f1bc242f4951915309da26cc920c3dd136d0c3e920830f25ab070c8af51a7a34e43fc91a84d2a5a711ac61a52c184560b1a957c08f0c890c3e8d390ff09a616ac8b8408f861e023c93b92c1255e4a1c31f843907764b469598d9aa5831cec2558f6d06a2337a957c30f0c920f8404792771eda1dfc38692c1075e366c73980fb069a365c11592af20754b0693b92c0811f12c404752cf93fa0d746c48904a597025402d52c786620c2a957c735254f13948cbc04b001d231e2fa90a10ce9023e8cb830f07264a9c2228b3d099a41ac93183b9250e0fac9638033255e1b2496585230cd619bc7f188c7259a1ce4007805b1142023c17f52cd853605f489a52cba592003c06885330afe049495e829d00b54b262fa81fb0cf14abe3e28727044e08bc11886750e7a0b1c6c8897f255e25a2963c7c520fa1c9c11382790cee105c01c52a7a54e4a1c31f843907764b1695984d2a56b031c06892b4a54f19241f092a7097a0d4426985a70a5a03bc961cfd909cd4a9e187907d254d4aee0cd9108a54f0c3c32483e103264b041d784d32566105c95d85f50ce24a9c01c81a7005209e413352c1877a0d4401285310ce63f6495fc73509c94af66c889691ae225b27f1cd9112d2258c7f189270e9628bc53f52bb8cea428495b92b983ee00e295bd2a500514ad69558028a56714ac91a8530a55f249c69088e511562bc4957896325633f8c53f52af92ee24ac46d8942a55b14b44ee804d2557365c00752a9a2e20b1a953c025077a134c952c073001d465e5f685a5250944b6185924b12fd3fa61448fe8861f12c418792772526465c94f83bd004e0d44298802519e20024106863f0326069c09085a300721de4386912ca54746144ec529fa1fe366c91ac12122e1465e1879277252637e41dc83bb0a6200946789151809a366a187d2350b220c3a8a0ccdb05b60b24493504992d2270c4e589d70d0633a45818cea99b745443a5897f11ca22ac94b430fa46a15fc187839319b60fbc31f8d3d25464a948a09153253e465c3a58f3f00f60b6c82488cb0dc145068da853522814a961c9857f254634f459e83bd06a24504012853122a64a7c6788fd90e96013416d80b299b70e4c6fc83b90776484c0128445205a33c466d9152a28327648a08f3f23094a8e95191ab13b14a8e8a9929f1a1e1d2a950c9b9124213bc4cf529f91ca238c4558a8925361e2c94bc35d252d46d64e389cf13b646d44f88b58a53b0fac2e6529b92d6273494cc6d913f94a5e4b18ced12c948d691a9263252714ac8d38350a523069c1068266a46b0c3c7e692850c7e25fc69e839322ba1ce48d38535099a06c447c88f3115a2ea456c8a89236a3ce491a8d3b13f94a166fc83b9088a14aa8a9c96906ba454a187c4b1061d49f60b78954a4ef157459e52638aa62cf291acced0c02272c0b0907f0e95469e295922b229b00d461a512d8e3a099a187c30f17db0f848af4375933613b44da430f9bf20ee41dd8649004a10fc222902d20223a9429580d700721bc413d872703a31e4c02c41b192ee) (ReplayFast.packedGroup 6 0x47a477e924ea3d3155c9374da7965209b404786151b4e18c43198b3f099a25f42a9853523d236447f9896b240323945578b70a3d314d478682c7058a0cac16d914f8e962394557876912fd369e4be8b2904da14d404786150c0e453c59f864b099a41ac2a991e91fe623944718aaf15122dc44b58da713b547a64c08f0d058e3e9c11591a515b24c0447c89050cea2e7c36492eca29f18541d9863907d60f8422285350f8647a4923914f09ce03f4025857d010202742ea51e9924e1d2c4728aaf16e248028a7c4b107d60f84222924722ba139c39c9253058a15f417f80a30ba92ca60c9826d011e2ca41d98ea48dc30a743704ea58e8e457c630846f07a12dc63b4866fa4962562187c765229e25e2136c97d04da19bc047830f0ef21dfc8f48b71076a39cc3e48633150d2dc6752920d0f9218cc5b89148a3d309b4337808f061e1de43bf8ea5255e12ac87f929f0a5630d401a91e8a55f483497f51db92b2460e01789428cdf023c136830f0ef21dfc7528607230618cc95784ab1dc20f4433751838ef21dfc75286150c0e192c3868cdf0cea48341158d0701f6366a752c3e10c6219be98887c8861f09b4047866f1d4a0c3c3188633264e476c90991831ac54cbe90e8bab2535460e8ed9183150f36445438d20a64f023c18786330c6219bc1369327265e358e4b489cb12761b646b18ad4a65f4c9c90692ff16e312c45b88c9b9c0a1f848b084ed193538164b28e05126d4c9e4ec9185264d4cb636c8b7d16e61e1c126845902223732995c6d906e9477e36c8978861f3a94337826d011e12c48ef830ea65311b41e853019b8623ac47188d315124a6c3c4835d12ca256c9808960a3b7476c72c51839f2a3362187c30f23060eda97fc4b125fd4c9e9069124a64b1a043825183887e483425886150c0e2b1498992131b8647fc8c1932393be1d2c990c8e3263f2a2498dc9fd12b1460e90a82db0e96238c5448cf90afe14bc95487390536460a94ec2db059129766748a5d12c9470e7ec852c861f18e43e1929d14e61f0c94e84b10c720ecc8b28615238615fc2d1931b19f230d416d8905120648545d48aaf061d470e25883e10c2a457439c852d23864aa28b2c9d513b2273c8b2893ea63b370c577531b8afe4a8c6e18aef12f94c664b3802f12a14c564b2802f129d4bde029800ea01f403c4a852279b222582543ca871e71471e4b589610a8e2572752c66f1d4941ee97987869d4b00d461a8ea49dfb36448e34a5d972a259a337c66f011e181c913907b14b919be0478607244e0ed452e86330c62185433792b525ed19be01981a9095612f477083d10cde4bdc068811d001e3bf40af52f78b4e2d4295ec4dd00b541ee2558ee120f6134c97b8038a55b165c5a892b5022a1c3438785d2a44f023c52e86310c0e483491386730cf21bac8508ea5896212f2539cd9112b129761368a5d011e18543038a730c964abc25583b51dc24ab41e88ea50e723c3495e805514dd4af625582a30072056c0ab88c704b208ec9858b3b00513a962558ea50072134c974807325ee00a433782590475482e03c90c89dc3105c7704e0585220b947024a738962482c20b8a72a41709b404783b10c724c549568a5d0c2a181c98c857f263647d46c8920b25794c6e78682c1058e0bfc03b806d005200e40fb86f8a6330ec495684b107c21854303852d22ba139c39c80531d494c5e85086f8a62b09b43e1929c9dbf105c76f53138f8616442e652afa41a0edc91386730cf24ba40128009255e00d437e53118b22470a52ec34f158a09b404786150c0e4c441db8f0d09560d3c56292ad14ba3be47418ea4a6230d3c562826d0f86023c30a860707c20ecc31c929d255a470c4be8f0d0b4615fc258834f0e823a9426e803925d2149c02d80fb00da0d4c988822b18214c46687897115de441a8e1c4b10a5a470c27352ad896200d495685a70a594a762c8929ca3bb105c2c9852a9d4b1be4850800e8df319d437c925084db023c303819304da1dfc5c184b123ba3a9498780f118262fba987c52d0a6216a461a51dd8b4a4772986c3070212030a8eec4b113fe023c136877f0ef2181c296852b01e210e47ec8029045640ec3c8915d23b94c2e00c82fd03b50876383821d0e0509b6258826ca6130c2c184824903dd2fa6063802884db2fa42d5852d011e047401a826d076647761e88a829d4b16ac0198035186a14ac39b90969c8f16ac01a81931db61cdc752852d087230d437492b497d3391c5f4859523ba2d42983c03901964c16971802897d31d1c5f481930f964c0e2d287a897d3391c255930313fe474c04786150c0e1ba433a930517d22d443c990f897d31ba44638ae317d2341a982d3030dd2064c6305303a3c2391a980ca9712cd4bf64bd924b191e25e2056c2fb01591b8637082faa4370c24185835906b607ac4fb4e47896209b25f4d2e300712b8e065800e8f3b1e74295430f86562b141db863922ce486c903426d8b4a1d1c295915d2419074686b8172811f12c4047410585222172047c30f24ee023c08284bd1bf20fac3bc81d10f92165c723852c83a30c3c93b8105097a00d461a8411247904161879277011e074497e8be926021dfc915832b0afe164c72c805d256603ec2088df9005239cc1f78231046a191498288c71fd209b44b489d912a633a48be810484db))))) (q (q (q (ReplayFast.packedGroup 6 0x291447a897ea243448c8df4e478962023c0e186070c2a4cdc004829f267618cc318801b1c8e448478d877f068a0d1c6839343023648340428531062e057c0ca857f05f602dc8f891471a4223ac5148b73133613d448e51218c0e185499b933b0c66391c04784b1267a367425e829f25fe168c8e987c522414d260668354a6574cac577534789ea2492723c08f09620a7c3a08e47267a16a42ca8793268b474c890533d853e14ac9a18c3503f200dc89a533b811e12c499b81c303264cec99e91290efe0d142c89342a67b181c14f8615267a4d049a18d9d097a4d1437fc5a30dfd4d160d191cca68714ac2968439019a00a29a0c29f03f247e41908c75832a0cac8db89df0e9623ac5148c751b8645ac4bc4c75939e31d48b5533d8c0e185432583b1267a15fc4c08dc3267f35c44be533d853e14ac2968c35019a00dc01481a923f14cee04784b10c0e4cdc14f8beea36f272c4e891b713ad4cde258808f24464cd66ce93339e96003a989c74125a30a84007527d805249de1a2877e9f33272c4df894f1f3224da560cb950d9a2b028fcc1f902bd291e3408a47191d36b631a862f12de47e44b84bb982de36b436c8dcf17713a7e0df82669b6349f449e4c759b622602594ce9f13391d4645f865a838f081419441c3811e064c14c81c3038e1114266906b068231d48bc41c7838612ac2698f3f011e071c3a88193165237e41dc9285205a1d142d183d11a4613923a8c2990c0e18541da87410ea23cca77ec9770d0625e21bac3b522f1071e04781c30956064c79f84d300fa01d41ba81c7075e33620e3c299038d0dd60e1808f032612ac26983751dfa37e497f4efd8956134c594c07500fa0a641d781c686eb01d403e8299076a071e1a0802916520c820e1c08f0326070c2228b3d167e0d045ec80d51df9070e047819303863d2c7ce8393038e0ef41dd802506ea18ec0078e0f24ee0cac69e8a4512ee17f445788fb237e25fa93bc2990642053c6d3524f8a8e266a8a2caaf237d0dd60e3808f1f3a064c0e18f4b05320e4c968800f1c1e12c429584bd0b4600e40ff8321065625dc1ba897f16f72dec676437586ea272a890c0390dfe340c12a87269eeb16dc41d41c7811e0a64303924f038d1bfe7ba8038838f1854303808f0326070c7a58f9d0532071c3188633076e009c21f927725a24be4258852b0b46448437f8d03001d44863e290f9228a1c9c890800ea5f33d2c95f52d1811e064c0e192fea58b28a456a52778c62064c752512184aa057a887c6e9221d071e0478f9d0c2a181c0c981c31e960a6477e864b076e009421f912124ee4c4c95f92131b8647fc25887410a5614c426e857f02360c5c57782db216202d40e39250a57f383c00752af8ce64ba437e5277811e064c0e18f4b1dfa3a92931c9d7248f26848f4c4f1132146de64788f91752282a77ec61505320ec41a0917906422f644ee8b2983f2003a0e1c29908720d441a0861506422f648bc80d513ba07e48f5408f8726023c77e91e103861d8493b87790efe1ef45948b91077219044a18d9122b7258c08689289653070c8f092770efe39cc21c8b2909564b42594c1c323c249dc047877f069639cc21c8b290ef21d4c1dd86410962472c95991e921e1070e04781c323c2456c31d8799088a37e48b9515b838647848ad9246a2e712ac962515b811e190477e915b23c245cc04781c323c20e4c9318535099a41ac95f897f255e34f48db52af92fe12ac1c992aea57f1ce43a89333046a0b0a957d2af0bb225dc5aa897aa4c7070c25584d32602070c04784ab09a60f843a28ce3254d456e04781c31cb2478493184ab22b618ec95f515b838639648f092630956456c95fcdf92565456e77e91e1011e19048ad919f930225fc8c18fe4a2b7023c0e18e5900ea01f425591e124c63cfc1f58d390e9a4a7c98041c3a3c23bf404783bb0c7619040e1917323c20d4459e92fe8387023c8f083bb0c8218ec1de802503860d4459e8efd233e456c39a873b0a5614c495f805919e1456e1c9835122b5464e47c88f317522a244fe8f389f0b271c4ed89d5134626f42ed8f84a2b7009c0128ac5232605840c6814f0cf234f44c0932f22b646dc1ae91c6a33f023c8f083bb0c8218ec1de8027004a0d448bb8b3d1dfa064c562919f2326054c0c6519f967a0d441de8027004a2b14142919e96072c0c52e519fa32606340a7814d001219e497c919f0aee164c1338038a4df066c49551e1811e18543038efd24de47842669335266d4ce65ee8bf4a66f18bc2a98637128647d40178958a66b4ccc25590f2a6671ce43a882c4a3c3478404786370c5e3bf49935331a65e276a993d1db13014c0625592b321fe30d496ac03522e1478693784ab011e18bc3038efd25aa4bb425584bd23c14bb69748ee1176d4b56047860724de4b5461a803523c14b562558745255f296c94fcce3001d49be04786150c0e353c31a920d167e181c0128b29249f12c47b851939652369c16384b925653bf677e919317da491a7f2cfe51281491e2558df90772111496251e982a622828c9c08f032618d47524efda5aa023c31a87430c0e2cfc90686151a9e00945948c5e9d3f274c2a389b69b4f0b1c16082f501012ca639f8531097a304a136c7430f6e3a7a047c08f04da369c2ae8b3f0c7218c45948efd23d2464a77ec5570aba) (q (ReplayFast.packedGroup 6 0x12f477c8615074e0eb4842857f096e168c2499113242e47fc6e18aef05b648544ef51138f86175a842c3ad074e0e0c2bf863325fe452c6bacc9b12f91d368ef878687470eec1c184b70a6203343a69113097a064c6ba85a9007242143218645074600a41a282770f021e5c63e4d7587760e0c25b8531019a1d348899121074635d432151618bba1b347a25123928e05bc4974b639396270c4e8867f16c5423e3bf83a9211d35d61dd83830e9a3e741c386f922420e8c1d48f1b24be15fc8a489df1aea3922890c3bb070612dc29880cd24fa1d32889c3ab24f91d362d2874c9ca3394485d4e9f86820c82728ce8d06412d8e4e589c313a23944675474d8e9a0eec1c183870df212dc29880cd097a15fc0c983931d3e190c1d18a0d00520cac889829916c60c82889d1bb1a7a291488989050a8a4622889c8ad15b217f48d94e9f87760e0c1c386f90e9a15dc25b8531019a12f42bf8193074e0eb41d5864b0b4600a401c827718fa07d4133832b068206548db89df25fe4cac90b474da2fe1d32738c4ed09e2261a6d8c94d12aa2dec4a74c7d83ea3a7c11d4b6383ea473251cc2e512551d361dd8383096e14c425e83870df21d34066819314720a645b183a300520d0419081f5044e3dc401c4b63853215fc0c983930c92168c01c827b1ce20c841958341224631f421f83a90e4e1b243c38903155e433472484f113322dec4d04a3987760e0c25b8531097a0e1c37c874d072628e431f8db112f928e62c883bb070612dc29884bd070e1be43a6857f14720cac1c98f4294731d349098649019a15fc0c98b63005210fc2d1803904f628e43934b638afe09f47b8803903ea2d8c11d4f7188c611c43934f4398fa448c4ef8ee1a3be2bba738c1f504be45d40144b63837e099c51cc6c912fa277c577474d819a15fc25b800b0c2a0e9c1d686330756006c01485a3007207d413c823b06820c5404290810b22474c08d872709ba02bc364933f23e11be625b84bd1dc24ba401c43bb877612c4047830103860e4c37c8e7106561d34295852d24464d0c51c83fb087230d418b8345046a1e6401b8b63250a2914320912122712d8e303863722691d3673886f9077612c40478193072615fc6ce8f4b0a6212f418a831716c60d143bc87af0e9a1eec3de91cb2102176400781590aee168c01c826704d20a143208c051ee2264c4de89c713aa11f433f86cb1e861c1a7b8cc051b861e1c48388d312f62b04383867f131211f44d94c05939e26d46ad89c91b8630143c34b63811e39c425886f91b3a14c418b8315019a12f41dd81c303264cd47b887430b5200e48408b6302b23e64180911319860ef2889cd3d148a0cac1c991130c820ebc014823104ce44e436491bf11f222b45d485fd228f2ec449a511399860ee2840c6070e813e663a187b5189d3dc604784b1077639c437c8d9d0a620c54195857f07263e647b88a0d9a7a31f46e18787120a240c4568aaf237e28327b8c6071ee13e6637c808f038612c41dd8e711b3a14c40668cc30f3139c637c84b1011e064c738922326860a7c8404e719b3a12f4999829f228d2a66458828905ba2a62732c9b5137a45843f046f98962023c37c8e65143e14ac29690b71472034c11a8417001e17d498b4e658df2023c0c9930f1cca0d1c1a291130051399637c8193011e4c3c9998e710326023c98784b10386149c60a835109a64b4407d8e650e8139c60c9808f261e0eec25881c30c0e18d4738920d25a2149c1948b1903fa399407d8b2a8df3023c0c98c6d0df248e25dcc31f0cf11be60c9808f18da3e6499943bb877612c404781930df24c3c99b92e717714cde0c9808f07761be498793330776064c04786f91f324c3e7078527038d4b9e9998c158e7a149c60a511388724cca636c29f18d92ee673884391ce2149c0e392d1065207f4101802901f6003c5dc9220a0ef40641914f998a4e4b441914e718a620c5c33c4e47a55e149c72381c7853e071a723cee126261ce419481fd0406444c0144bb9824a016a47ac5ab0542035476192208df30eec258808f032614ac29690b7082e07f437c901906411be60fe80d3143e28e411a90770df11bfe13f8726877723d499b8e470962023c0c98f991b3a14c425e86ff177218fc1dd877f1ce20c5c386871d239a40460d1826697731bfc04784b11f32367429880cd2022391c0e186490efe15fc1c9832b068a00a41d792a325ce254c4e5893b1772270a973cd2111ca22ac69e8d7112ee3fac300816f0db224da37fc4b1011e3e646ce84bd266e0a7c0c9914711ea1bfc94380270386023c2588f991b3a4d242984c7d938e273c5bd89da8dff391c0e1808f09623e646ce84bd266e0a7c0c992e7064231f4443815d0dfd4b9e1c9832b12ee36c44e58b7b13ad3e6647a808f266e0a7c72384b10602070c0c98393250a4d0c31f81f906420cac1a28cee9b63348447288ab1a7a25dc8aa8db10c0133be4bb913916f63e6247ac08f0962064c0e18e47266e404447a8d9d097a33bc2c8912899df15fc14f8393217a33bc8df832b228f0c840ff91cc99df23e447988ad1512151467748f5853e4d0c0fc832106560d148dd917d11e9404699b8e470962023c0c9930f01a6451c973863f1bf2404401c86f103fe068c13d8266a5cf391c5f68648a28f391c97351239396275c5bd89c291eb) (ReplayFast.packedGroup 6 0x2c0c65680389607121c91743a38e3e09e4946408f960614640d784451b5a2c0c0d7906b095614640c983ad011e0eec06a8745074536b672e90b4973745e414c82291d3d2c0e0d7844516062e6c91e4d758dd227b268dc6ef0f561c6c2394b9b9606064c1d983ad1d492c0e0d7906b09561464222819316062e6c72e86430c8a0fac1d2808f1a3615dc1dd80d50a46034c26f800f08e61cd439c803903f2068c9784d1ba0d6204439e85f52406393a5cdcb03035e157483584ab0a32064c3038615075a023c0e188112682480c1dd4811a4ea148c4084b03835e154c2ae906b099a157c2558519088a14d45818e5d09be1cd45cd8383074a490c93a86491a36060c8bc4d1b92fa3fcc4728aaf12fe1d9467b868323c933de4c584f7136933be0fa928c973712ac28c81af088a2c0c72e84df0e721cd42ae906b03260e4c04781c3250e0c0479480d50a46003c93a81f906420cac6774b03835e154c2ae906b0956146422281930c0e18541d98633075a023c52e853301aa034c5818739001e07e40af81a90f8a00dc9a24a5d8a46384479484de877714cc1dd8e4f054247aa51bc62f0c760efa3ccc22b0cf1146651b81af0a3615fc22283930f3216942d1851914ba18d43208f4d255e26045cd8d3d1b8625dc2a28905115a2ea42fe8f770cfe066c49b4a5d8a32168c2d28591146e1e640d7851b0afe11141df86070c6e4abc52e4cdb932e32de933898294bb29744c04b9b9272066c89b4a5d996e151228cc1af0a3a064c8358519074a20440474519835e157451b85a50b221e6428d84450a6a0e4c28c8e5d1e8236b4974913b1a7a15fc52e4519835e41ac51b87450a3a14640c99081075a023c1dd92d094bb15146fb89028f3328dc0d7851d0a361464222853503260e4c317863b0c7a1e6472e8f41077e006c005800d0abe1334835855d0aa61d142d390751a361d049748a5d0546025c08d8b9a94bb0c040fa829922720c9419589770ed22dec6d888f9126e0b740b78dce946f33dc2d281af1aea297451b855719b60e4c7a18b638afe37847f18b6313b13f8e2bf84ed230a26cc4db8e5313693d0e1d38e43991a497a6e5ce43131928de67b8dcb035e336c2228a37077e18fc4be857f230a1d344828ad9193728e43a54a37835e35d452e855719b60e9c92f8d750c6629741d38cf7032606bc28e8a151d1a28dc2ab8cdb0afe326c6e58cdb230928de1a28a369b9706bc6ba8557142a16a42d587b123a600e43788ffe9aeb336c67b8a5d035e15fc29a83930b2235d42d28f431bc229148c390bd236a1d944798a8909da372c3c34f43874e484c8ff854512062abc18791b89aeb06bc2228cdb0b2215f407f80f901fa008c67b8a5d07020034005851d0a3215fc29a8193072616942d38d75077e46d41f7863f031a3d0c7f1929d25b53d0e29a83011e522f642728097227202dc16d8f431396270c7c2c6d917a13d0e6908aef11ca455c69d4d758b22168c8e98cf70b4a297474681af088a336c2be80ff0a3a15fc0c983a70c663d0c6ba92a29e871694192825304be450a66dcf43035e154c2ae906b099a29741d283ad19ee0e042bf85350726457c7c292132092336c16d864903060b24195874d12062abc0d8925521993e162bf83932426412466d927f24b20b847f58bd1129d3d0e0c981af0a3a41ac72782990aba29741d68cf7070215fc1c9915f1d1a07d4192832b1e8533de52e8387035e146c9748e8c94bb06bc0c9808f088a1474794851914ba0ef4581d0192101297628e906b10230eec9688e4e87770a7c0fc83288747405c84041af8776002c25b8383070e0e8c40881af0a5520463bf87790a6212f48e583151df106be2d28811035e15fc1dd8383070e1be41d18393210a164452e8cf70c823e148d18b03265d33de1c991c522222c0c67b5111948a44844e94a5d874e18dc90b932f14ba24144838ba911a6481c4bc897b152e25ba842c4b7234d3a362d191109b5b169c83a48118b4a2042602c2990e8120462c883bb070612dc29880cd035e15fc1c386f90746064c8a088110e8a30146d68641238a29144bd912107ba42126d6c3931d19301600683a70c6e42042bb9217034e0c7c133854504d224146028ba91b5a48728a0c383096e12f48e65121939a26444d089c522c226ea889d24f136942164df91270d9a2f4a746d17b1ccb25dc506d29712fd20461c983ad074a0ea4014864704ee15dc63e832b141906be1dd8383035e0e8c25b800b0c7618bc8b983bf004a20420d7c3a3035e1eec3bc41af874618bc74683bb096e0e0c25e90850a620e1c37c85910c7a15fc1c083930e8a13941808d2312e206bc14c91cb165906be4bb8d3d2272455473288af0a8e23ec0d74e8d87760e0c25b8531019a0ea40148387074612f431e862f07023a32842c5a91f3200e2746c74520ea1d0413c81f51ce30c54746823a87470eec1c184b7074614aa678cef925510e8e1dd8383096e002c1d18cf10a6212f48d74c8d9ce23232678c5a507760e0c25b85310746002c67880ed070e1be41c9908522261f0c32183eb074a175c96b511387760e8c1c183870df2421425b8531001633c401184bd1df24acc2bf800d0726444c31f8981031a45048a9511387760e8c25b8383070e1be4298800b19e2421401291a7077d42160058383096e14c467880ed004a))) (q (ReplayFast.packedGroup 6 0x23c30f48dd86ae47da1dec3571a4a1e220e1c887077a062a056c0ad0386169c2f68e430dd600e2056c1c30bda390c37586310c66023c46e803901a602b414c861f03120604258852d0a662c6480d906b08221064794857d001e1c460918e98815b17b43758e430072187c06985ed02c2221c50486791e9a10440c580291fba0a7c0e391152172443408c80ad0e213f764438f4d031600a414f80ff064d3d3611a817f25a20c9a46ec1c30bda18c404788dd0c3e062425890b71e8741ac752cd7319193a6607e805a91bb23740e14e519ae642da46ec5ed0c6218cc04788dd09621bac504867507a2137c2738739221a41f2721c6ed1d3135ce2aa925a8dd7105c3758672838735cc3188993038627642c8920e9c430cdc7104db18f0e1b647244d73838615fc3188633011e16446b98e510c62070c2c88e429ae735cc49d913f139535ce6b98cf6838718c46d881c324253a7e14c84ab0012035450f807517da156c6fbc18922f1070e6d886310386023c6fb8e51a1ce33626fbc6311b6218cc6fb893b131e272c4a989b90bc60b74144819b15aa1f8445a88bb0b0e162442e88591f120b4402283630ffa203427c808c9bef18c46d886331a4223ac5148d0d15aa33da6f0ce4f20d5373e3fc883f04e536ce11a906a9b63070c68dc4ab011e33be2a984ce8387070c318925f038618c46464cb58826003a656c413007131f60138fdc9883310487c4c759b7626f25f6c53308760d04586cbd9064e09741044aada65a3b9a388c99f1276263c4a9892105ba0a240cd8aac8387070c50f808f09624bfc29680cd0e220a645868bcba07e1d02586c7350c3e06240c08a3780522216206800e8e23070c258852d019a18c497f8e110c66023c26f87350e72187c44383a3064214661ab897d2322277c1dfd19b0e950e8e11a8354838718c4931808f0c6618c42aa85590052070c25883a306820a640c48741058e17bc2f8919709d2384458643a3811e18cc31885550ab200a40e18535196a0f0470883bf120a25e428c83570745146623983c1077e23e43b4832b12f212c429980d506421cf414f861f001e069c6d8822f079e06bc13386c9179511ce258853301aa07e40fa800f079e06ba1dfcba915b2348413689d8877b08d419241c38e6a1ce430f817f0312221c11a83270642035429181c287473b9c4c041c386ae1cdc39a800f07220f040e1426d96fa272a0e1cdb123222df44bc41af896e064e01c80d30a65023e0c98519011e06bc22281c3077e0ef425b887c8327070c0d784451cba457c04781c306a206bc22283bd096e146413685631cba490c04781c306a206bc22283bd096e14641368533142a45dc7a68e5d03260d1493a80d3074619142bb8473007209dc63e43a3811e070c1a881af088a0ef425b851904da14cc0698a15068a0efc8bb8e5d032618fc3bd870d19de3942136c1af088a023c0e183bd096e14640c983a30e2209b47e647118e22023c0d7844503860efc1d18641146e0ef425b800b1e9a0d4428c853507263f34299855901ae00d495791b5265e370c8c981b090fb1d148ae4711811e06bc22281c3074628dc1de84b722ee3d341a88e5d0a3214d40c983931f9a14cc2ac80d3005249d42bb8473007207d42bb8a451a7a46d46fb8dc3116a233c313819504ce09a494a870513810e8e0e181af088a39748af81af088a023c0e183bd096e14647e6855906a2397492181af088a023c0e18f4d06a20ef425b85191f9a156401492751a7a14cc06983bf22ee397429a81930726139c1d191bb0c8a15dc6fb847311ca00e43a5827718fa0cfc4ef43a3896e14cc6918301001a18fc0d3897d12ee0e8c38690f7013a2e6c89c92831a41181e1ae8980815b006c05641c3838647841c184b70a3206bc1c0853301e64b0a226c99708fa260a0e1c1c317da070c04781af088a0edc1c0915e83871854303808f0a3206bc22281c31a9e12dc1c083778e8a137a0e1c377035e070c50a855707d70d143e48dd4838714640d784450326070c01480cd01fe0c8c39f829f054247ac29943bb8832003a0e1c3770c0e14640d78193089a0f841f583a7102215dc0e184730a3e148c1dd41c3832606bc3038377089a0e9c40881c30a32111429a8bf30c720e9c258915d001e1ce48b381f906420cac43e8768889b064c0d78519011e1114011857d241a0edc1bb860724ea12dc1dd80d300160e0438885b30a6a13fc3259263061e113447c8dc315b2487a226c577061e23e447d88f315b2234c544921f0a8a25ec226803903ea09dc1338c7518f911363c48111089a11cc23a87070b1e090c40188a286ef023c28c81af088a064c31786330c620ddc90683b71db600341c08f291a36069c07980d3007200a4378827919590dde30a808f0a3206bc2228631241a0edc00584b7070214cc07980d300521c441bb83451baa1c6c3868cef21751c4630a91791e66020405084e686ef023c0d784450c62483428c83b7096e14cc079857d0c0e00a493a80d30702003431986150a6a064c27f81a707461b24388897f10fa1da41958377047521f647c8ad911090dde6d8837703ca07d443e844d007136c651488eb110b34844be487d90fa276449d8ad5139521f669088e5117e25e42f1916b1b66189432e8403110a21f458184f1078d2c0e0cd892e874712dc29980d30746) (q (ReplayFast.packedGroup 6 0x1c7644381c30a3a0faa2e2c633110e16546b9822f046a0fac1b4836b157a00e21f5c3210e723b6a01dc08f00760fac2f6861f0e22102426e80ad0b8a285464883470052104497c45c58bda08d49398811192113762f686330e1a10364438674881349143bc43eb807613741f5840d0bde17c400784090c721c742e291288e3b264c4ec855d09e2268a206c3eb13b200ec047861f02c21c444ab8409030a28547dd877e88130fac26e916487d725f426e803b07d618e42048a3722511026204803b0aae171481f43eb8812137401d840d22520fac50a440d8aae3e74563871c881325f401d808f0c3e1374204817b030a28543bc91290efe0d1c014840d001e17162c88a1e881b12dc81c840d0b8a29f2204c03b011e187c38884dd1b8615dc32588871a5205fc0a68a1522521dfc1a38927050a00a43a5848911c6112c5448409181e33d2694c61f0e22062c11a8c878efe37542ab87c889bb00ec3188f1b242613744be4525a32e440a26ec03b1e3618c426e8a371f39137626e803b1e3618c43198525158f15fc519c9271dc114962f885ef0a491c7650f903e8a4b003c51b8a1e89bb137401d8f1b13b218c490844dd92fa18cc047803b0c3e1c444438f1b0c62006c6438009053e05fc0a68a150ef21dfc38d870d0e3a0d1c014844b081233d41ab83131a5215fc2928a3309ba0bec267916d158d34a65a88c8c99eb0a7c1948267197f034c01c4c878c6600ec047861f0e223c6c318818b046a1dfc51bc55d191922161508f548e233e740c48a14815b12dc212403b807617b405687111dbe22148c78cbe910b3b7c95784190a4a146c2088e468e2300ec2f680ad0e2212dc25c92bf082e14a48e08205038e19d43eed18f0df91c4604780ad007637c42f684250e224afc3ee8411082e08140bf8675216e00a437e918f1e051c4615080d51e9a287c2999273231e104420b80290e2200e23eec08f001e109620c83910ce608fe23792ae807702b4180803b13b2276c0df8957053208fc21285ef0be2182400787dd11ca1d2c16d918500ea0b123eec9cf0bc647ec4ea8aaf117e2fd467a853507f63d2a212c30113b206fc4ab808f0c3e061c8b24225939e275436585e323f623944758aaf117e234c5148bf5191e33d432d82250c4e100e0758429200908fe01d8301015a27644ed81bf12ae08fc39d85ef0be218240a2800f11ca2ce43a5802705b63cca11fc03b060202b44ec89db037e255c0478a370c3d06fe4e789d50d96178c8fd81bf155e22fc5fa8c8f1c5233d432d80eb08521fd441c8843048e282c5148ba911d623443a5870505d608fc13841bf916a233c47286250e061d2c1ed82eb132618e449f4145939e178c8fd89d5155e22fc5fa8fdd19e900ee05684ff1b8606fc3ee85d9110a15fc2a289051206241c5d488bf11a6321c4e889d7139640fc13687e10d0200ec32c865b0e06113c212837d080605146944c878afe18242f885ef0e6a0a646e18aef05b60b148cb8a390c72440a442c73b0532370c4428c86964b2c943c448858c1217c439d8299110a0b6c7998027167240fa442c73b1b861d2c4718a89207e1e241ab8f4c8fbb06fc0568dc30602023c27f861f030e3ffc2bf8545120a240c4838ba9155e22fc4698885127627444eb89cb04da387434085e31582196432d87030422113c212837d0fb9221625880ad011e187c0c3864b0302062414c8741219a221406a8b0d057e4af2442c299221a2c3429888850681443604780cd0a4e00a422583e50722003a866c2990a6a14748358d73161a2e7c8dc4fff837e023c30f80ad146f061c3258181031212c459c8a369d4b41ac26b4b39853203545f68a1e946f28dc14c8bed0a46003c46ec3cb072106fe056808f11ba18e40df87350e7617bc2f88ea50afe151448388d31672291c8818fe3a32e1352643c9d113ae272c81f8f4d143e0d5c29a8c870f113a9639d8735207e03542998d259c22137a0dfc8dd0c7202b46e1808f1a4a06fc1ab878912062abc45f8ea513a2275c4e585e30d022fd42588fdd0cb13a967f1861f02f612c47a18a1f146f14b429580cd146d34962bf8545120e234c59c8a470956133c30f818520d52ce64c789d113ae272c54b85911371291e2c88c8c837f237431c80ad011e349439f829f0542187c0c281cd037e291c0078ea52071291e39f8b390a5a14cc835843b00523c0c0f28a4724c52ce6150829f0e7e15dc06680d3063e00a41338b39001d349646e8639015a023c6928fff0c3e05ec75290bd943e421600784b7207314b429580cd081a00a2752d06b1ae647fa692c8dd0c723ffc692817b23821d047a68ea50a5a14cc21d8f289d4b003c8e080cd1d4a00a483590389673103459c80389d4b0334014800f081a3a942955049939a2f344e94fff91ba023c7f1c1850c3d3f7629a83fb0a55291e6e189df0e96239445f897b12f2178c340865a91bb02b46e183bd11ba176439d873d207e03547a68329064615fc0f2832b0a8a241456c8d2113a2275c52389ca9e9b035450f8e4f064614cc8358d7301fe10ec2be4e69819a0e8a46ec0ad077a023c73480d30c3e221c0e1829f06510ef66e183bd11b939a6692808f015a192c7a6818b053e221c1908e6906513d364438dc30aee08bc11a817f12fa3a661de83210e7e0a840d3826700720f261e4800e9a4b) (ReplayFast.packedGroup 6 0xb843a58a8515de482423e847706ca0d8c6e6416389ea243a038c1450ca218cc31881630bda1a740df896d127e264c46f861f02c206240c0902b082210640148f0d001e12e4065807100b6021c4ec829103360b9404888270022249246fc9db12da18cc34e85ed0ca2255c14583310c3e276449f895705d6058461841bf82c61a742f686310c66051432881bf0c3e05840c481812056104420c802911be24ec4c78969001e12e414e80cb00e2016c043829103360244490801105c6209a46fc651037e058c34e85ed0c3e06240a281810c6218cc46f4a2789562b1a46fd02b082200a42588ac711be24bc278892c91bf0b948158411005210640b088df06ba289a563c07d1d492a36065852c944f12c48158411005210646c489050f1615fc5718f430a59237e4ad8929001e228c25c829d019601c40cd874b00b623ac3f180910372004448841bf828a058c34e8633037e237c4eb4a05895633ba46fc95312d20a2c19885ed06ba203449d82dd1b11203642f8905060e1e240f28c10837f05140b1869d0c6619440df47f786620a2c18341bf9a42238c54481bf0bda1fdc4fe41bf9fd2249c69088e515e2238c50188eb145217b449489410336281416a8363037e1fde36488de837f2bbc3138e1d0c5633ec2f287d1007a289c1574163828a18c43198701037e25b44e785e3132624fc4ec829105ca066c502874b06b60d6447288eb11c623643f18a29140645ac5b482d50db60f0c0228bbf00621ff43e88843101a07ac3fb8163011a09cc6db41bf837e051431886331ac62a343a58d0f05ca24b468684f1125e2ab62a98f9491470b94494458f9006228c27b858e8ca3184404741bf828a18cc27f81bf13b225b48fa89db139e24fc4ab828b066216cc1758df30e9623945578af111b228f47d28651097e0cbc21a8550837f13fc0df89d7139a24f44aa916f05d616cc556874a837f06fc55889cb12a625a41ae8d9106623b9c2588591120614b440f80b924092ab647588e314522a245564ab19a422a3647588e314522a2479c92991c0906fe29a81be94bb3fa44e5893b12a625a416e8ad503360d7461441bf837e25b44ed89571562487a0dfd32f037e34844e5895312d21b64302c331169906fe47288eb11c62abc5148a890ed23ce44fe83311fd5051601d8613028a1a9c73d81bf019a0a641a092530a330c9c334918a837f00ec0a28e7b0d521a9c28c8605037e18e44be867d1a42238c5448a5d130235542bf8a8b896242da52ec5350abe35cc69088e5155e1d948dc41bf837e25f24f1d0b70a5e1cfc3348326837f260433e89df13c61d2c4718a890f86033452e86610cd2105c2498d550afe42e43a580cd216e1cfc417832706ae03dc54685d3037e1b3c5944a5d8a5e15fc6aa49e38a6a35cc4c081bf8e96239455787651322274c4dd86cf037d05160a28519007618443028a5d0c7225f414c867d15161b0c21e844922ce45946e191250afe1514577890318ee278a545c299004e431419f822d05b60c841ab916514fb1d2c5458a3294bb051428c803b0c261844302864b14ba1b0c21e84490e3a29f497f91fe94fb291c8924a5d8532009c01190c5067e08b48bc82f1110a0c84193808101a60dcc01b849314ba12ac28e84ce94bb1f0c8698cd89467370c3c4471d8956133a1dec8d3152d089645f8658837f11f45424145807618143088519044a18e433e8301028a15fc4be89df0e96238c544854513b606fc4ab4145877a12ac4be814512fd0ef6931897d096205161de830f0a6a14ac1fd89df0e96239445f81451b86401c4bc43bd91f22b647f9897c844b0c0432582251b860ef4361843d089225f44938aef0afe44921dec233045a08e41de422593b2276c49f91e7044a1d2a1dec57722ca0ef46e1897d064a0c84069829f1d31146601d86130d3a18cc31886b10d7e146438e91791e6601dc17f471d8afe25f451989808a33033428c829924a6371a28cc5190e391e7e8358b508e3b03346e380cd01fe0c8c39f8a5d0a650fae2f885ef0e7618c41f58a350b52003c06a85298a661206708915e87d71cd42d28eda862f488450f4313811e187c189818100760a648e08bee8627023c30f83170c6600ec44383eb03160a7c24083130746033488f83288627062c443852906d20c4c51a827f22561bbc22f87268a530a7c734832889030a7c047848106420c9c38d8795019a1d04014852908950fae3198887007608d40bf88850e3a28d41f5471d996a47221f5c8870b4a0faa2e2c5a920051486191851d1db50c5e01d808f0c3e1714386871d053206240c08521062e447c14c83290a3a2fc218bc299062e47043a0879317d9148614c8b0d0a422fba38ec7b90c66221c38e818b20d60a7c66283270642148467e471d8c66221c3dc823502fe31f438e888509561e543cd836906d6003c3a080390636104c29945c5811e187c319803b0b8a06240c0879f068211046208a7d06d20dac13f80390dde1c9a53eca7d00752af637787aa94fb0a64194851d10231d1c76d479f85322c34066851d0a4200a43a0844110220da43cf86fe90230c843d586f104111716319803b110e1714408818b20d63314240c29f064e0c840668369146a00a413f86ef09021c9a408c633110e00ec117823502fe31f4442871d06d20dac00780390dde104c39384611a7d)))) (q (q (ReplayFast.packedGroup 6 0xec3808649000a05b40478d1b037b24ac1e98dd71a42249c6b888e511d61b944558aaf0fc625d44a1897f02de32646d487e70379375e4f28df112e905b601d8649176a00140b68c318d42104424583af0ab6112a0b6cbb5000a15fc255816d0d4641ac3cf89dd09a505b64958c3111d628a40cc88e511562abc047803b0c922ed4002857f1bae25fc4ba816d1852161c2c489f50fde32644a189e51be313ec4894d8986820a646ae906b03fa362433b4dd78956154c54d8f11213a47747ae87150e1a03b408a808f026a231c26885b780de003a002cbb50b6e00126dbcd9112c5368e228862484e709cc4b84d898a460c9a6b7c69f0822122c2b0844a9ac71044245844a9ab739cc3bf4005807625dc4958971000a09ca087c04d058d004e2a78e2c800b0b9401d8bb50c92004c4b8874b12fe238c544878b06ae2c14247810f07a6001467c894319fb0d0414c889986460c840668d288fd328240074013976a004c2dbc97119ea09ce2768974821f1a840478d0c802724ac61885b719fa00ec32482e50e0246e447288ab02da23ac51481990fc60f4c08789970b0e16243fc87e9107e09cc27d8013160606ea087c8eb145206644718a03151213fc276810e8f0b17cc44c410f8f0a2b3408745b7986216dc67e419983321b947bb4d57886a17f269fc4f5124516de4b888e3151223ac51485b70b6613fc3c28acd05ca238c50184ff021d34a60fe80289a1b1a842088555089530a655788ab0d2e3adc7ea40058bb6239445582d702da23ac5148aaf02de321c30087ef0fda1fc41cb887b000a365476c87d48f0b176c4718a8911d628a42db8785185133f601d897699eb155c3df8f6c99db1b947b04cb58822112a643c3391ed130a6088862508b237325dacc2912f12b1e1c98bb5011d065e1148f9e800b00140cb83c70c510b5e1ce86970bf9043e0cd82d7021e2b1a589c5570f7e2c4a641c71518ef023c6ae4c3185ca1d2a614cc29186224aa5e8c787120622fc5578905115a2f447a98ced16ca2924218821f01d6115c6ab8eac9883310439f891498630b946184c4191562abc7b94c318db24aea614c03b126a1b6469e82e50e9623ac5149146982304540768134981f0a2442e4bf1811e133a3f5c5531e2106f63fa87f110861fac13981bd09f6004a5f7cd730b99245645f8aaf16b23f74524482b922a20ac48b4bed8db225925dfc97114bb13c44b7403b8076260226ec0751d6101c65df8bee807719440388a5d0d4a17b430f84dd015a00ec5f6817b030a40ac50a8c910ef21f24208802901e2285400784b9156d2fb6328807114ba1a942f6861f09ba00ec5f64bef831228546484bed8d4a321c8ed8bbf846a1a942f681811ce610448154b4d895636f25a5c9c9136a356c3814a5d92fa137401d80710ca229745a58187177e2acc1a58b4c977f061c30f85f10bde1cf46e1931b120a2b648d28fa716d701b40074b4b89ba00ec5a54b4d9b864c6c4828ad90e96469416d8a749697370c9908c9a92432b644904a8793fa259a52ec4dd0076370c9914a378c723232451c557146d00ee038803b15660d1c2b180cd09ba37543e484b1156d1cbe461890689bb01c432886af0076137439785ed0c3e06240c08a15205632442088e728e5f1cbc03886af007618cc6b1472f80e21abc01d863312b2381436c8a39259d137603884c50d5e00ec31986510e5e1abc2f6861f09ba1de46ea823514291cbe5438a5c898b1abc2ab84c480e301c44c044e18a9e15343f641bf8962164427041458a6603cc73d407192fa051403881bf07a618e439788a3193522ce30988b294eb01dc16448a391c62a245a592f30f0a0a44367926912711cbe4b3892911461b3c55d874b0e5e23ac4718a291512280c53a49e589562792563c4ed1b992ac6229845911a22ea45be45259252458c4b241bf837e051403886510c96061c29285ed1b5e187c73d8a27121e491c0c38daf0bda187c73d8a270cfa2ac43a582db05ce2dac4818aaf0ece0cac1648077122a245a558c8e315122daa487c95b09e22572292cab1121e19f430f85f10bde1cd46e189fd120a2b643a582db0a4a43c2487cab11b86243c4e6899113a64a6c47f890517520f6c5be490f9562370c258890f0e960b6c4fe8903155e1d9c3b2832b0a6a0b2416084cf25661ce46468e1119052ac64ad84f109fa25748738910837f051403881bf07a618e498c8fe9124e348447588e314522a245018a75005e375c4fe4a7592521b3c55d819b0dae3ae43c385e50c56116453a480d95e22abc7d28f6b14d106fe03881bf028a194455884b11fd217b446f835d11c62a243c48dd71b4623945578ad906623e9433e880c956305147f48071028a2504170874b11ca2bc44b386cf15de15fc32581bf0bda19442588ab112ba2b1c30f8daf0d4e41ac3cf89dd09ad2b1e0b08185055e41ac6b74ab1828a01c44b386cf12820b843a588e31512280c75c896b0dae23ac46988e5155e2bbc0df84ff156219f42298b6f1b992ac603882e10e962394578864b0bda051432880ad1eca187c0b0817b03a60abc5d9800f00ba244404880b2837f05140388ab10ca218e427f81bf121e24863a5847709e2317425588de921f370c5a548df8e9611dc27b84f118ba133c2a9882785c2252a23bc2e1128906fe6e1896b12b6259c4b289410d02) (q (ReplayFast.packedGroup 6 0x146634f808f095615745a8852b0efe3d743bc8eb108221c344ee92b5068a45c223bc9610516252a136c4b119ea36f4646412f807613fc09784770a32270c13689d68d0f24144568ac7099d146623b812f000a18fc01d8519104e479401d882724b213fc3438905175233dc36c8bd116f91a1e3c386d919ed14667269247096236c44818c8d1c921644725447792fa22bc01d80050c7e11dc4c4882723c511de45784ab000a18fc23b868711be241448188ad155e13dc4f989bb0bb62b1c28c90dd1e8527ce01d882691bf1a1c0978cf8904f154c97f8df914091a1e23b88df0d0e27cc4828ad9104e1d2a4f9c8af025e1e1c3c586c906ae344c723800f0be6106433d889104063a3446e4687915e12ac002863f00760934835868691bf22bc01d80050c7e12ac2a986878e3a023c6fc8e6d194911de457812f000a18fc23b868711be34244828ad91ea9237e2ed855311be24144568ac70e39237e31f8d088d0f18fc4ad85db0a3224146744519915a2b1c4f14477800a18fc4c888af025e14644a28477130e1b1447288e3155e30a454487e719321fb458287870f161b9434344778c7e176c23b874b11ca22ac5638a048a3312ac126906b0a321a845f84519a0d633f428f8029063a289c28c808e915f2fbc4be483399d225a2362c4770e951a1e1b287f88b1f01bc871412f825e25f2126c6a31755091e5178532825f00ec002863f09fe04bc5f78687131226fc126874b09ee13f44d982471235093647588e314522a245b98b7d1dce093422c81110b1d1a1e5f7812f007634f4002863f09fe1b144e6899123ae084c3a584f709fa26ec4918247955a277a109c8e511d6238c45588bf14522a245b98b7d1dce093422c8cfb078620cc43089f306ba091c34382130bfd1b165f7812f00763d34457906b0e3a023c22386c4915f12ac01d8d3d0afe001431f80270046237c0478f011cba2b1c6fc867d001a22bc47d87650a6a488c92148df895618fc4f188de99df04c48b849e3895633bc4f14f61867e060c14c82c09e9b23944bc84ab0afe392e36c891497df001431f8bbe838b13c44b8412f825e329435187170e2a15fc01d80050c7e0714255906b0f3e14ac0778df91d6107162bf8bef191904be0e2808f0afe04bc2558a8da0d61e7c295841113ba3ac24a0c7e70fd9243e31f8c8c839b17d437581cc83af00342f990d4825f001431f81c5191a023c2bf81d71ae600a409784b9151904be2bf8d731eba023c0eb8029001e243c2fa86eb118e04bc84e482b873625c22c3c00f039b00e437688c6838b07342bf803b000a18fc0e2898923c618fc4c4882b1c9507160e6857f000a18fc0e2882b24b20714047871d0afe07340e2882b041e001431f85351e9a3d5447288eb11c62abc5148a890ed21d9434b8f430b0e16244a083351ee93d0e4b08a3d129525067a189409eab1d2c23b882789ee209a7a6c82b011e18fc4f1c9e519b120ae25580270aa62a6c7ae92ad23b10716002863f191a20ac0e68005038a008c2bf863f13c612e4296852b23ba3f6406880391c2241f475bc1f70cea1cd427449e38afe3d7413e834f001e24860bb81fb047507162bf8f5d038a003c6cb890f8e1a1c3c2e641c5830609f425c852d23ba0134068803920fa07dc33a90f1038a0dbc133482b811e0734002863f0a6a20ac923890f124223e2487c53516e120ae0e680050c7e060c4f188f31512243c41589fd0d92365c5cf8d0d8be610644484b9f801e3c340368fa693c7001431f9247030609f4011857f173e278c11d84b70be610640fb86eb19be14cc67f80390e1e04542ea49e3830609f42bf8b9f047607ec0fb800f0972043c29984171c2200e404a84e6821f0a7408741cd8afe001431f81cd0e2a1c5c3518ca511ba32340668d7313c603dc2e941cd8afe00ec002863f039a26247a691e311ba009c2558eb70aa64ab450f91dd1a193d3601d81cd000a18fc7264f398822383a752c0fd00510736002863f039a3ce42bf88dd175607f4752857f11ba2eac13e81fd004e12ac75b800f01aa0a847a688850a6608d420b87c50922436476f806f03564c2a7a1cc991ee93ce6255857f1d6e154c54d91dd143e034c686cd0d001d0736002863f039a3232770c35706513b7e1508f4d1ff600e276cc51f082219e275bc5f308321bac72181ae951700a41a080fd0591147e14c900d00510736047857f000a18fc0e6851f1ae62a2a28fc57f03fa09f4504851f143e003c752c5f502ee0a7c6cb815f0d923a660ca89df221134362fa8e430071147e0fe8a090a6a147c68692468a3f1cec28f92749a1b3434195876911f22b6446f4d0d847622140bb800e839b023c0e681d7891a34320e6ce99039a075c7994bab867e09f45d54e99853233f41a08bab005235cc0668f5d064e081412e922906e52eae0fe81830475146614c83410a3109b64e586d917a21e1c5d5826c9cd30a2440b4e47896203541508f4d15720ca4716c5a71ae3080c01c4d138bea0a7c6894d1b85423d32002c00512f92ed61488816945f383c90148dda0d642e2002c03b000a25da0dec1fb230105b62f9841911b900165da8005095605b42ae869f17e105b65da80050e0205b468d86a30e2a1c5c652906b1ae200ec3248e050bb606f46908a2f158d38168358dd7895636a603e84d29ae3175c07a8e589a37) (ReplayFast.packedGroup 6 0x75c3748e3d01fa03fc6688f9b0cea3e7c37082c69f371cf42fa818d24a538f663e81d7221e0d4c39e85f5031a2dac1634e07800a31dc31f8c7d148e381c37fc29924a631f4374910f0afa1cd42458c4f0dfd381e31f8c7718fa291c14c80050dd2494c887857d0e6a1cec2fa84110cee080c6d58edd1db6379e2d580389b571e6c812853299f71694007809109c531de00287b90dd216545fd4a0da56a0c741b6486d8aba31da421c0791bcd1fee51488d30da63ddc12087048fd307f47b487e8800b00144c0403ba5663ac2002c03b000a25da228cd2d078d10b6436884287c328042b181bf94261df2002c97d141a06fc1f08f9b19f600147b983798956058e2698dab0e390016002803b0c8628340df83e107a63eec7cd8cfb1b86058c33e85b312f62e9c47288eb085a22ac4698a29003e3f543818af908a211fc1bc87fb1115058e0b18e071cb228146d5ce1921fd33ee01d80050c860f4c50681bf1f7619f450080df128633ec5d386cf11ca23ac21688ab11a628a452f8fd50e0636ac57c817108f2008471dc37910fe0f1a67dce3b000a0f8467d4e3b800a00ec3218a0d037e0f847dd867d1402037c4a183d30b6638ec216874b05da244a216c6cf11ca23ac45588d31452297c7ea870315f205c42168e3c9c77176c48f82ed0e9623944558ac7140a38ea71ec4511c793eee1f0808f1f763fac6ae8f729fd7281488d416382c6251a7ddc3e1141a3e6e2ae85571ee73e6c7b989169f3713d427689189ee713ec27a89969ed712c429684e300a63be2703ce0712953da60fe88849ecb1584848877a9c07096c0aa81aa87c325f400283e112f6380c7a6c67f12f13a662ae827287c30f844be4cb18ac21de21f0cf4d1d3200141f087c919621de45064f2f846a08c40ed43e19e9a3a6401d80050c863d347978cb1037e283404783e121223fcc4758a2915f20f049884f4d800a25ea7a1c41121213cbe6588a0d000a25ec3bf8e998cfa380e01d80050c86191400a81bf1fe61b3c47288eb1156234c514870308ea380a725ca891aa9380e2ed86cf158e3e6a658c1bf141a00ec00286430c8a157450a85571962392c1a282311d320b6c3a588e31512350c7014e99802a076c6a18e989d6f26dc276899c9c97001450685570f92158c6514e0393fa2584276895c9b7b1ab44358277207619e4659c46b0df932c60028a0d0aae1f2450a8563046a328a0dfc1bf12f92e7e0668cb10a3d2d8e1788077026632ca1f0c489196906fe506803b000a190c32284b1037e1f2452083e10aba3574269877d06864c021f0ca0d000a1f241f08a411b8612c45b18c450afe42c45774b639482370c2b08a151ce61dec11691a511c62a24519931b06ae319a1f0ca0d000a1f2452084b10076190c32282f1002a36f42b08a150ac62e7c0c1839307c20d447998b63248536f652084b1188a1de43be85a7189a0d0c739813714764acc05b4b9f802a0bc42588561142a39cc0c182c10e7a0a7414d8f0d07920f2c24a83f29483408c78a41bf8962155c2c8852d14822ab450283e11a4606fa520c4b10b22155c29692ff06a22e7c67a8a410962164461985570a5a4bfc0b684111ce6356c3568a0113ba032c83382c699eb33d44ce4b9f896216442ab852d25fe2e7c4bd8a419b860fec4bc8f351186241c3c4931b06ae319c7ce80cd14812e7e17884b10b2230cc2ab852d25fe10447398b9f13ba47526d8c89111b9163e25580d50542163a506ca0d13013426821906a99f726dc27d891e96b70b845ad4cf589ea247a62ec20502bd283601d8977000a2832619c73918c63c325f8c30f12fd2e7e0c184b102da3c345cf8f2f001217d49648d9725ea49c25f7c99d07ba26825e8cc330ef12e4e020806896271c9c7018676948f06340a9814f1db10016002898092b70a7c8fc48df84062212457c29f064d228e14485db02de0b7456a8213116920ce12e83228d8b0a2c5d146878a562e4c297451983ea0c82196c55d169e3db43bc8aeb186603c487f8eb084db32943768d1c842722ac578832d10b904be5d082a10e8100164be803b04da04bc002863f042614644c4859123c514662bf8d3d0c7e291c255855d0d0e1d32109c26d025e001431f803b1146084c28c88331c9914664c48f1b23c5084e13685190076001431f812f114634f436288af106613fc109874b09e232345898c5c84271b644718a89042631ba457c26d0a3200ec002863f025e228c4198e488d8b09b428c803b000a18fc09788a31a7a1b14002863f04da146401d812f114620ce25592930e391b16646895b0f7e2c4c4a2828b0d8a239442e849b18891466097803b000a18fc45185190956384c29545198c7e32343df8f1684db04bc002863f0d3e023c46f826d131e14645e88969115e20cc482884b17e2254c1458bef133e1dfc758832b00ba45f41564bf18d3e023c6ad8f150e3632d25f7c59124b920ce5e88832915f15744574bd18d3e023c5d58bd1196a1c6c3bc4bd18d3e2eac8494519800a18fc136812f0a32267c4c784eb19ea26e25d5ca150a3614744f94a2fa1221e024f9c34503fa49d439e832691bf09b4097857f0d3e001431f84b111be3d74296852b0822105c7088f6d0e1a4ad40e68039001e032c0298eb70051237e31f898f0afe1464457c99f0aae4972136c12f000a1a7c047863f04d9))) (q (ReplayFast.packedGroup 6 0xfae3d8840886270fac18945218d661afc066879e89a317b437544c5800a169403986310ca2001426886af098a1ec42908b83170a283450a8561046208d4248861f0e4e1cd439d85ef0de23b6c01c841d1d0d134600284d1102135c608a80389adf10ec29949e38dd21a7469244d1800a1e840398631000a1ee464680050f7201cc318925900e619446b185350c62278c00287b9240213426b1cb511d62047c8b84d258bda463c67ec6751dee187a35bca150d6e3c6266fc447099d32d620b8db08a431ec4374869f0a421e9261fc291066230fa641c74718c101ce039897c98ef0d5c3d54c1d85d6236a039c00500e61e862d287a080e700142d280728e3714746f04073800a1c3438d80730962289460ac74718c20da48058038967331f459c4073800a1c5404787b900e61c746464c0b89622b8e3a38a8b9a4a14aa517d113139901ce00287b9191a1c54047870d000a1ec438d80730ab641ac2af85350c920014512874718c20d5c51790e70306329c8bc4a2f93be1d2c47288e3155e280c4bc8a2f148f2d644bb4a2f800a1d1c25589550512289e74e82d28f4312c43d04a0d806a00dc377836d0f552406005800d071e302a47accad08391c6e38d87e9800a457c25885a50e8e39f427147a18e8e3b6c93c87938b4a048c5f3471b80e600143d887b90e361e4c4728aaf0f4246e23c9c7b90e961e4c64647a18362449c8898971208225d238dcc8300e600143d887b90a6a1c6c3d088e5155e06c48dc47a18e962efc3c9c63f14711c6e03980050f6214d438d879311ca2abc0d887b913761c5404790e71b691e4e38a808f0e962794858471b800a1ec438a808f0f7201cc26888e5155e1c6c38e879323711e7627689a08f2706c48e39127031e1a0c4a789b51d9e266a38dcaaf0a6a161e0d8897e89a3348431f8f5487770da4689800e83ef23945578959031f492c3b34073800a1ba43f48072821f12ac296917109ad01ce00286e90f0a00142d285870e360eec255808f000a1ba40398f5d0a5a32d43d040738a6a161c039810f000a1ee47aa88e50f621e72039c0050f62043c2c3834f0776023c31f87930b5216ac0e6818f11ea1be401c8c310956003c0fb802900e613420fbc1f7217523d62d585a9151641aa3c9c3bb1862161c255808f000a1ba43c98f5d0a5a1e8695a91711d611e4e00287b1021e161c31f87a08bd3013426a4587877612ac00285e920d642dc47a86f913fe16ac2c345218f26148237cc5f308321be2370ca6912850eee1dd863f000a1ba43c287b91919171639d80d5183a22121ddc10f000a1b841dd8521942a2e0a1ddc0050dd21e14002810f0c9214842e28d2111ca2abc370808f1ac600a43a381d7103e1ba43dc83bb001e07342fa85ab0cea3b6c0f2835712fe3fa45b891c724960c1a1ddc4b901960eea3d0c5350f41171629a810f1a42239455785210b891e8669088e50f3b2abc2e2cb7112fd148608786e10c92023c00285210f6235bc50a8a2e8a43043c37080050dd2148452380cd0e8e17143d085a9120200142e287a10b5616a4374879b1ae219d439e83288b8b07341b581c68a4300143748d73198a1e7429085c5120328d43d34521800a1e743748901004a104479c910f0cee1cec39e8dab0a412406002879d005203344808edb0f420dac0e649018f36146c44c873d19bd1e860028edb146a105c8e085328f3b1ba439a87390dd619cc51a843b11311b8600286e90bd21b843d887930b8a1e943d385ab0f3a146c5c1479da44a00e23c9c0230dd21cd481d822b17091b860028649120217a43748d97031e0d3c63e87930dc217143d287a70b5648dc01c46e18dd2009c39a87370f3a1bac33a92e308321e8437080388f270014324890118fa17a41a786e91b2e063c01390bb03ee1e4c50685a91bcd28367ae922d1db51e4e37487350e6e1e4c3758f5d0a5a4ad401c49018dd216543dc848f0f4a1c9c39a89008bd3001437481fd0cea19dc20b8a350e6a305476d410f821e12ac2f48ca50abe36a22f4c10f011e17a431f89e2921f008c51342b5856a33722f4c10f0c9230c42f48e05005117a6002810f0c92023c61886e91b1217a46ae8a0d0f4a171457145e98e6a17a44874a0d800a1ba46cb808f141a3b7476d8ae38b562a2e28d92ef0071283625580050f3623a44f5800e921f1cd439c86750452420a087c0050dd2043c3f4c7150f0b16945fd46e18b561eaa18bc4b70f09043e0878023000a1ba418b81d7004a1b843f481cd0b564ad46e347e995c647041dd410f98ee043c7b943bb8b4a14b2087cc77121e0014374808f0dc219246b180291b2e0eec37586750ce64b8c11582290832003c25c810f007216ac29647a18e6e1e84506852c8777001439a873b0be633ea18bc6e1000a1ba414c87e9004a008c0668cfd0a3e3b0c1b59233040a0c5c1dd47e98dc20014523824d0fd1291e04786e9221e00a439a8411196a48cc38d87a68fd31b8404780050dd219246b180290682365c3f446e1800a1b843d88a408dc331dc3708c8c8dff024400746e198ee31f400286e90c7e1b8437f8a4701fa03fc7cd86751f3e0bfc1644a4798fa0014887857d1c0e1cd420890288dff18fc63e8005148e1bfc703802505fe2a2a703cc7d000a1ba4887857d0e6a1cec2fa84110cee36ac63046e18c7e31dc0028e0718fa) (q (ReplayFast.packedGroup 6 0x2b8c240431392e2250c5d9891283ef00140eb807300ae07dc189865109022d145c38a368f2711ac20e4715801a4a44656452595661dfc30f82350699120603981d700ae0c4c002874718c21494296852b0d0e1c542404525800a1d1c63085610ac6149432586870f2514965fd8775142a06142924b878aba043a0fbc7b30aae07dc5a28cf10e6e12e45c687a91df22e1c7e14cf18aae1ecc622431389620c4a5c3c46b0a5d0c4e03980570626190c0028b87179714b4295846b0e2b1d1c38a4b8780e6015c189864303ae0014571c5610ac63e6c3c9471589c63f6401284df07961072292ca150e8e2fec63087150ee21492189c07300ae075c00283130a5a1d1c27187151fb23dac626877e8627075c2b1856100e6015c3218005062600dc3c9c747170d0c4e002831300721c563a3879318c10c4e00280350625104e01a800b0826035c29940578962075c03980570c8a1a942f686510c3e01c4443867908221c54546cc910a5a08d407880288e2b075c03980570c8a00142f686a5197a194430f8071110e19d437a864b142a08d40bf8dd50f22199202bc1d7000a015c32886a50c722a347968a151dda323202bc1d7000a015c3d985570ba207dc37986f51ae214bc3308eec83ef155c3d98ea91889015e258800503ee075c38a8c450a5a14ac3c8866b0cc21d043bf80571bc23be2332c4e30cca29ae04a803892cb29ac06147159d32075a332c16d001d07de25881f6886310c46ab43e58bb625320fbc00503ae01cc32183e5000a075c03986430cca238c50189df1fd207da332c74b07ca277a292d23706d90f96520874722ba05b42718c6119c63f84007829d00a6317c29685330cca28543ba8183246d07de3a384e318c2021c1ab82d283af01cc0fb81d722ce0f9403981d70c9607dc002852509621d1c38a47e9958a1072292c07303ae07dc2928d2111ca2abc97e47158e2a138c6198c171795075e002874703ad14a63f48bcc83af12c4002807303ee2b8c5a289650e820f940eb86390a5125960fb83e50c720014571903f1f362592571c0050e8e00143d68ae309621e4c0024ae387ca18e43438cf110c62b8c39f836d04ba47040bd815e95c70f9431c81d7000a1a1c67887410a532b8c2ac852899e30f940fb873b207e25967ac8c1709d11a1e01a91d083ef00143a3800503ee1bd40eb83e50bda01cc4b2864b0d0e3d520fbc1d707ca259467881f712fd33c62f68651006633f43098e7b0d5215640638db11eba14bc39f84b90cd244d400741f7800a075c1f285ed00e6259432586870ca233c439b87391b5219f43098e7b0ab214b48b880f120fe0b1c0fb874a9b5317b430f86730cea104420c82291d3a35cc2964cf1800a075c1f285ed00e6259432586870ca21eb46928da910c619f430985591eba3a1c7dd873f097233c4297866924a13eee7ae87410a5a015c94f4e8783ee3482343c6f3082e22446b98686997b1bcc65e4db19ae6406c2954965800a075c1f286511e5a18e46b98f5d12ca0f448af4965896247720ebc96500e6075c7dd8feb0c960f94328800509621d1c2718c17207e1d0474388e51b6246e2743c4b1186634826d8c4b1155e22fc6d88535165228bc29586811d0d36c62588ffb18c6003a60bc053182e14cc21d852c92cb259403981d71f761bec0198feb0c960f943288005021e1d1c6d84ffb8eca19f430f818123f93fae1f28639191a259403981d71f761bec01983e5000a1944087855b0abe12ac31c87471fd61d04294cc130a513fae2f78f59083a40ca7ddc965000a3e6e237903483af00143a383e503ae259400286f50de63d563288f54828b3d7463e81449eab17b4258816d09c61d0401c811d012a003c29981510cc2187a0ebc3e50ca201cc3258a8d1919051620c8f5d028a075a546c4ab151a3cb60c28dae9d0f0fec679496580e63a1a292c52512ce1b2c4b24edb8e7a18241604ecf879a457a67ec5ed19f93a764639307001d3a1e0028e3d8f962fea679c5e319e5224620b88909b5339ec6924d1b8f0a33ee3a38cfb0f511fa61e0915e87cb0f943f44cfb84ca12c43c98a4f206a00e21f2c97f000a36a468d807319f629143a3800500e619143218e3d0e960b6c69e83e50f5a1b2437d825904c6457c1e083e90c4a076c45a8161115625ec565897687cb1d2c16d800509621e4c8af84e31d0e218c1f483e504ae38140ed89df030635ca71ecd3d11ca36265578d89061e0fec29a92fe99f7001468d8cfb0dea1e4471e8e878962138c01c8093234938f636488eb1452457c1e08e0795ee25da67dc0050e8e00146d48d1b0f5a01cc3218645000a12c48ae816d0f26138c8af886300720fa41f282571c0a14d4703874b234a0b6c4ef8cfb02f2076a703c8e5155e379e6f389769c0b14b42e78fd90266348a6f3c7650d1a25ea216c42d04e13786258852d023a138a6dad0e909c536c6255855f0ab62e1e271915f1fb20f2c5c34dab8aa648aa6d4c0730f951a1e241803522561a1c07685ce9b1322fc4bc86590d9625ea5cec0151739346e0398643000a1c5625884c58e8e402a1f5c7b1065901ce039897c86271d1c1b68c6080e701cc00284c507d616941894409998e1afa1f5c6af07d50c4e0028073098a102400287a10e2a0c4a204c6e90d3a3cb4268840890230dac00786eb8972346a204ca250071) (ReplayFast.packedGroup 6 0x73c2968a150eea1dc4490823b001e19c402a8c5e99571d142f686a51a9e317c02a815105452a1e3de85571c091ca62f686a50c32431430d44778bda1a94038861a850b11dc0a28057050a1ef43948c6505ee0bd4539487d8ee632ac73947298e5212c429684b10e8a40123c9c97512f2174c4b74729828a15843a284b109c6137c43e8de08d6b2a1c4ea45d38cfe3d12297c14500ae1eec2978f6d0aae1ad2297c1451e5e1eec2978557171a1de45c88aeb01ee03c42e98487186d14be0a287bb00ae3a1c29786b595563eea297c7bb0ef231143be8aeb0d6a1cdc25b80f10eae14bc61b82f70f2600dc22f87289f7715842b18a1515d61dec1188cba9d0f051479787bb00ae1d142588aab0eae311417c85610ac6285413e8aeb19771cac65d84909c0b311439b875499f70ab4362884688ef33ec0a2c05708ee1d14258814511de1d543ad84e30f820b6c0438e051f3e17b47438c330e813e7e4c08dc312b243644fe4e0589621d140a284e3010e11dc02b875b11de137c87485ed1d0e1d0402a82a302a2187430d83df0d5235cc7024c19945618aa0a2cf9f09621d1423b805718323c9c14284e309be05143e38fbb1bc22f2c1fc8c33079a2c6461a414580ae11dc3a28f9f050a05143da84b109c6021c874c2db21d105162588145221143a64ac898106ba47cc86ccbad1a8930663a28de11f3e0b6c258874508ee015c3aa84e309be021c1e683cb21d21f1c5e590d90bda1d041438055001e054430d867d0cc21eb41ab897f12b230640c750d9982e30d420e903f21b143a63a280570eaa1ed487451098962138c2f6869d0e82186c02a8151001d43a67cf90e305ee29ca871c97121bb37244ba50d9887a1862798c1811e61435630c861b241a382a869c2f70ebd43360c08a50a18b483485dd2e91dee19e27edc2f5112d37060b08dc09f773f4439d8b47092a119434387ac9f0f17bc30c4bef8202046409c4bbb85ee225a23bc97f08ee25da477c4b10e8a130627184df0f6e39f223bc47709820a143db8fbb12f51b863a187b70ea9130623b87c105090b7e16f891288ef25fc4bb89750bb642ec23b86e112e23c9c02b84b11f9a3f441fc897b1f0e25ba23bd0bb0dc223bc4bb897105b613044b089b708ee252c48c868d1fb523be85d86e105ee2eea260c2db1286151c4ac8fe90bb6492c51e8bef11f21a3440b88ef09822d52370c0570dc21d0c3ad50bb8dc2015c61346e18dc242e64bf90b792f641fe7dd8976a0370bd4806cdc912e1402e4dd89b3248226f25f7cfe912a2247c972833105be01946a0471997de2662370c97512fe3e7c38c900b12e2151c370500b89621d1417a852d200b348c2714f9f80ae3192077c04d01de020238cc71912e939d617b875a8e331d1402b875b0a6a1b843a280570eb612c426f8c7d050a411429a82f31e4e378461983cb167a39d438c8713088215f407e92531dde05847cf81530cea4cc40d888f9115a3b9e4bc8f5312ed1b8627f895912e20b6c4bb85db0dc226024b2c96f09e6244a370c97f06ba3fa45b8924b11f223cc42588171512216c2508ee719261e24183830912861b8437281491afa25927ffc9b3132e26f44a58933114626d2335c44908821caa142c8b700af015c335828519f71ebc67d8c2080b301647b5c00b09721e4c299428580ae40141424edb8d4a30020fbce6103ee1dd476d4e619baa32c4739428580ae19ac1428f6b0f7a39827b5c0570e8a3ffc5398285a036015c33582850e8a12c42718bcb09be0e24233841d004a15848e14a879b862a1a797c7bb1dea2854852466b80ae1d14805866b1ed6015c797900d0c8225fc5ddc97712863f944bd868d031e23e44568bbb12552ca608c9052877b0ef490b8b2922220f74893504391e61db2820c745151712c45455039a632275243ec3cd079610745e543bd948a485c888876510fa23ec4e0898913660ef44df4f2fa0363cba81ac261035540c64e986cf13b540a64e086cf138d409622486c6987f1a3461f4f2f9ed619ac8cf4ce192fe0f744bb466b80ae401433547e98be233820acc29b19a61d040ac8f2e8cd7015c33587e8a03719ac02b47e98fd23dac142901aa04730944e3501b930225dc6e1897f07ba2a1a809cdc30d96273a142cf6b0509403602b87431bc1402e31a8de0950f272449c919d150d401e2e6845f086e124a802c6351ea9287614d8a1ca0070bd403b8133221530062f6861f015a06048e08c01001d1fa602b87450fd23ffe3208de08fd312c402b87451ed6191c2718c0318662f2c1e683cb1cfa1d043a98ffb0bea1fa48094ffba32e228243ed21707ba2fbc4c68b57136d19ae3208f548ccb0e6c4c942858c8e12c402b874509be0f2c1e68c3309c621f46718741179619940d391970cd619c41b78267050a3fae1178231058d3eee1ee898082cb05943b24f6b80ae18ec7aac7451bc312c46f084e29e5b12c41bb4ef98016025a74cc35d12b93a1e3a284b115da378626f8e11179536a62338bca9aaf262c36c899299fb266c36c89a299e312ac2ae8c4499631ae46584cad97962bb2630cba922092f2e29590310a652b8e5d4862a946f3d74970852c90bf217c184405780ae25f2240c6bb02fe187a0fbca150ee2075e0c4861e80af12c40398057090200140eb81f71796192a0ebc07303ee192c00281d700ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc38888df114528fe2bf85c491471d1426f83cb001e228c40c834319a5228e17a88199302250c49588a312f11c4669e87108f27091c0418d3d05ee319432087118e22370c4bd879312ed1c4669e89c7137a27544c985d3139d020e04189708ac306143104083810617c42f78711048e1d1400780d50ac215fc40c8a3f05f2225c2e28c74947f1d142f784b10be2003c06a85610b46169c01c873d01223bec02d8a570c6a36fc0558a3f1e9630d47e783f890331d1412380830bde17c400780d50ac2168c2d380390afe1c4431b88d50eaa0b6c17b8a3f1e963bfc40c4a3f942a1dd40fa888490333d2c61a862102c228fc40c89bc947f15144828a3f0512250a51fc84b0625158625884df09c6305c23385328107091c041871109621d143a0829f0542158446fc57f13021716495913f12f115863a284b1001e137c271842507020e240498d6b0a5614cc2b08563199e31fc09b8dd50ea6429a041c7110c6e12c43a2874105420a7c46a8755001e0bdc04184250b4e04e404b84e50702186455987730ee23c92212c4b109be138c1c483679a4614ca123c7450962091c14c8ce316321d047b18b9f001e391c06a91731572169c01c8ec5040622141a0833f082228fc33b4247848e0d9c75e871886cf091c1808beb0ec2402c2a39079084a17cc2fa800f06ce237c2e28cc5143d237e06a8ab90afe169c5ea80390656237a83ccbeb0ec21f1c3a2915317d61d84123900b084a17cc2fa800f01aa2ae47ac80d51572151c3a284b109be15fc2d3803904062214195898117ab2f546aa442597d6091c3a284b1084a3ee43a284b1262510963b0900b084a19f48948f5d18b715fc62d89809c9708e41aa4e2d8e8a3a4262dcb6f1c9623ca5f5c97f17d60f8439e907901aa316c55c83271c5a17125f5cbeb07c1454e32087549d7b3af41f0c3e11ec93af65f5873d0be617d400780d518b622142e283230406169c1b94c5b8eea42442088f4a97d71d142588741175712c414f82a1001e10645d58a010ee239b25d5c6f917562faa123c2470f8e1d1462d8ebd09621d1458c82a1053e17b46df801b0eaa003c3288419072202b48a98e7b01f2033407e853309b602ba62dc2470f8e1d1462d8ebca2a717b4976917b0a61091e12385ed0d4a42448a9877e975f2ebc3c44d419a821da279cc417238214c2123cf39048d45ee0668e7a848f47041234f398d4e3ce22bec52b0a6603342be513d830e44f279dc9c11366271479d8988a2ef2a24519517381aa1cec2e291730a653de61798f78a2eb3b0c7b4d13500712e7e1a18b9f1ed2003a5cfca151f3a1aac5cf517388220d0251fc6c7204a28fa212c4b708324bb421292e924d63f328b7c6b1142145b601280230d85459e2f68299030231728b2c0230312294a8b0c6b10762311a8aec2f5186d091e2f686a708224ba495792ed24d6101c1234e618c6e0bcc6fd4c3785320d0479982c3031201dc014451f8d4e147a388c2991cc20d0c6589157186e1dc42b08563142a1c446d38f33097203544428753158607d49478620986f0d0c7ce8ab30d721aec066851f158638e40ff8373024e00d461b51578bda1a9438891558c3e023c30d5153942a07f493a92730a460c928a5cec31dba44e401c51479c9e08228a1c885001d4506317875c8b5716ac89dc36b0f5132c63d78dd5196242427b2cf650ef144d61b591389d8744d415080d51d8544e606981c7226f00cc2d581af102139d63208e74835f10640d751358dea080c1dd85f3225b106433d512b8b523b7420b86f3149a47048e4853318fa409418e8676a25331f481246b78f761adc78b51258f161e1c1ab86c91a253d8e2f98f62a2430a2474247198e32268a88fd29712ed34c61488d30a227061c798825583c6078412a81aa8ebb17b43ae511185e62352887d1051255032e0658100a1a718f486945d38d96174a62dc2f718b54436365899aa21717b434e918ea213002c00682a2a207110c24a50fb876200a2348c69102e2297a828c74720a13cae7158f2aa1db00549754cbd81a232f265cc7bd197143a62d9801c93e71ab44f9502d8be640b2802c2f12009404e38090129cdf14bc7374fc78e8e3f1a6acd0fb1ab142963df8ef5178a429286cc2912435333e8488cce973f2e7c0144edf81aa3b7a863c735259932f665e9306a18b1d848964c1b86d6306a7ddc5571f752c3614c8b0ca14f225c885505f804e417a827c747209d41660cd90589c730a6471c402d854a00b20cec5e7033941ce3d88a0c879347041e44b9b804e2e6a819c4cd260140b639d927aa00b12a48764fad8b4a40ca79bc28b1f59354e6ac8d5298671cfc61948438abe210a136c02304d90eee37a83ba82db12dc0b64f2f85164b1a474c8e91eb93c8614d90a69cdf08e47374f1d895e41ca77dc73522053ab6255902c953f1d1454f428d85d60a32680c5f51a0123be2c888ee890317c42404e87854a45f2702c29b218d109e2138eac9b0f133479b4cab822a3c72543c3831df514be11c8f2089a31a946c3419d8da6067431343518dba06848b542858d3a13420eac03f2611051602b81450a5e0a14543874503aa11dc6f084b10e8a138c3ad8bcb1e4e3f3c1a883f883ab015c0a2852f050a1d146f084b10e8a2a1c27184df0eb61d545e583cb1f9e1044655835107f2029417c8d2303aa) (q (ReplayFast.packedGroup 6 0x246e2f681fd1cf619e2450ce910c8e1d5238ac44b141e18622e9c91f07ba246a2bec68112f115de4bd89790afa2fd2225c61d046e18621f4c2a1163106be0198035035d097e17b88d4848f1ef42ab8b8d1eca424422185cc814b12c43a280830b4a0514123915f09c60f041e683cb1cfa1ebc3da8fd10b5600e41b48ec319061bac364825f001e0a7c62d824f06523f34522832b019a04dc04b80a507d21d4c05b8c7f12ee2bdc45a8aaf12fe1dbc6208a2e814b1d6c05283f885771d4c1fc42478e8a020c12387b50f421d52123c247010616940a2844b0e8a0aec89585771a7a29148af83c112e2174c4b78fef16ae37422e9c9bb13a626442e989cc8577020c2d28145089616ac12384b100720da47618c83148a34f42bb86c91e5a0f0431288b5175223444ba8b4b122a0aec4d045ab806a28941b59139168915de79d8998889716943a287af18421ea42d58a4f1e59091e04185a5028a1d142588cb118b6410463e87151142091c53391370071091e04185a5028a32c48208c7d1142112c1048577207e091c662888494cf12c458c8edd06362ae2450ccb10b4a0da476186eb089640fc2bb4715810616943a286371f420c5a361c9d50d1a271a35bc95712aa3fc44a6457d97ba2df22bbc4b10e8a316c3a082990316186c3288a168897112436142bb938a274c4c885db1e89020e04182bb089618ec625444b8e8a1d6c80d8974870f1d147bc42bb857605142d1857f01061d1422587bb070e2aac2bb8fbb0c7a29ca2bbc4b10efa1de45c88aeb01e214c420e800b001a0e3c1518c5e89b718f47d0444b930225fc4ba8cf912062abc4508b70870f0aec0a285a70b46020c3dd8f6d142a146c13680388577020c625863b0e8a12c435b875b08960a6479382f50e8215dc1c383cd0796016c212812f12fe17dc2bf85a70072054c15d832b0682122c1fc83930e2a273c5bd89c685770a646d380cd1065016e25882990e821ad400780d522e6169c26d803900b60aec419457785ea0a643a284b10bda1fa42f78425001e168c2d380d5007220cc1a082b922c1112e62580830e8a18ec3ad86b70aee0be42258a6712fe3ffc4c0857d0afe2e822bec7450c761d6c35b84b11f9a138c26f80a5079a0f2c1fc848b083a15f2533c6b70c761d1425889290b46169c5338c5b001e17bc1d38d6a98b717c47dc4a6789620a8406a80910072016c03586bf106633141d18f4b186a311a419c833064d24a627184df01220f2c81f8fb9001d112e6258745010618ec3ad857705f21adc258844b0d6a316c2bf85a30b4e31a400782a101aa02443a084e500b617641e0805d125224fc4ab8a67138d24a64bf892912e931a62f984191d1a1bb47634c5b89623f34271816d0dfd0966395872104b209fa123c5f10bde091c00744f398b6237c279891898b7237c4c345638ac62baa600c00f012213925d0c9710a8e29064bb8f8512f124a672382a101aa00e41ab825d064e1e2c1958903155e1da4450c54712e11e36007809718d11c5638a88f315121d3238ac7690ece28bc34191268d6b0a7c7124577810618f424bcfa121c5109625884df09c610941e68c7488971d148a08b19074e40621b3c8df12e90c5e25884df09c638441b341f78d7e1862041c98118b60c5c4ba81f7002e020c0a285a70b4615fc3a284b114e625ec1de895906ba25dc1ee8c0912fe0f04275896f09ca10fc04b833d1692002462f88a117421d4c52043179302316c0fb8017010605142d1874514e625ec18b86350eaa1f1c23b91bd06ba25e421f83c10f2510fe1fb83f5087e125218bc083028a15fc83d890518b625bc48388d314e62ea43a286cf0896194418b8971092e19f4600932f240e3d244bc44978e0611f44ba444b8e8a1d543e3847708950c5e32887451db6112a0fbc98118b6020c0a2857f0e8a07dc53982f50eb625ec83d8905175222b418b844ba21e25e218bc4b119c60c5a1dece9913322c0c3c64317896225dc57c85db062d07de04181450afe41ec4828ba903ee316c3a286351fb636fc81c87c7077a364498a910512510ef62d185ed0d4a134462f92af02a2062c28d83bc83ef260462d8083028a15fc0fb86471f5641ec482896f115a25c46db839b1b224ac20fbc08318b605142bf907b120a25bc48388d31752006c24b836f0b4e1d142588ccf165a0bd43e38c650ca21fa476d81f70d6a15dc6e1920708fa1c0c383867d04d21dfc6ad834b0692112c09b8715016e465c05a4ccf8106316c4b79227196f13ac4b84c5b98962b1c8714b399a8a2562410c82102e92b1e3208fa091bf372465b481989d6263218bc3c109ca02440078ac7062d1c462758944877b08d4648424789622ce4820408381061f1c1238711148a402c38c83bd11be25fc62d87450962137c27183cd0796206463acd2317d714cc7f3852c903325dc3a28b2d1031237e12380830e220ef43e388a38e8a454a388c24701061f1c3a287550c6a18dc90b8a3f0e8a1d5432886350962137c2718a8b1c2231f429980cd01aa348c014903f165a11243a0829f142d020e12387450962020c097824701061d142588711114615fc2d3809709ca0f0446f4bd597522bda46fd2650a8a24145d48dc31a7a1892451c4b109c6109469180970a6614b401a8fe6870f0fd41c38f3c8f2747b45be471192e2091c04184b10f26) (ReplayFast.packedGroup 6 0x14d462d800f0bde112c31c88e71a4105fe01b810f076640fc1e4844b02fe07e414f91308f2b1574835810f076627344e985e30d961e5455d893c8f2b061431c844b0c4217c42f7852f045a450a097c5a5021e0f4c1f084ab097613fc09789cb13a226e44e185dd0cfe1e544eb86cb122a233c3818479102214d429583fb149223044568f830e3920462ee8bf516aa23ec46188e914911e5608784ab0aba2d3437dcad30a5514861b580d31c9d04be5ab855d148a14d42d2810f095604bc1c983a50dd61bec01b803316ba23bc47c800f0a421dba375c9cd13a627148d68954825f2c7c5ab855d0b4a12ac86f800900161bac09788110f2a49e258fcb1f021e169425586fb898a0f845ab855d0b4a1bec71e4b1f821e2d5c29a855b0aba00dc24a8a45166a2c7c5aecad91fe52cd64aa8b5d05c22cd25aecd3d148a346c5ce904896af12ac2d2852b021e1c74569c4c5186929564e989510662259a516cd5b189a1b04609878491d30e7c52a8426904f29144558aaf0eca2d723c2cd5b1ce64172142cb910efd092e4a78951191e2552087c2850496169408785531eba2a6c255878500ae209c6d880d10d52376c00748278b4a1e146d5810e8f0b1694087824b0aa612ac4ff8a9b1d8632fa142c827021f169412583e10f0a1ba403988e9145a043c2f6869d050a1d748b28ca91aea3a743cf4a2d895600d4605855f20d6156c6528d9709221c941138231045e28245e1800e821f23a43c28ad307c201cc12586e90b4a043c2af906b194a2d5c209cd97095600dc20b8413001e19dc51680751dee4b02474c78515a60f84039824b0dd216945c38c8311d232d41e88b5702462a0a65ac6e9095627fc20b855f20d63eb465284610b552d5e12585a50dd2320c5ab803898173d74295852d0822031c65292b4970f17b434e82851ad2186c33a87251dee09ec443410f89563d74942810e96af12ac4748257250a358c2af855b194a2d5a569c24b0b4a1ba446e85a918821cd451a87ac951b06246d745a98de6105c52685a88f0b16943c287471bc1291e7d28a3d0cfa14d43398f5d0a5a104495a418f955e2bc40c747858496169446e88850f0a291c3798f68948f0f8412585a511ba22143e58c2d0f561cd465a8a34910b157435692768f0b16941258ec300ae1bd401983e10f0a1f2c255855d170e3d7494283b5151a13422d5c677044e1c92125c5a50956092c2a9852b1c221d1c96e452186563742125c3e112fa16943a3824b1bc10c5e23e8fb08497148414c8fb71816156c3a3855d20d616941f085ab00e6092c7a090e7062d14863a385a51bc20f84605855d0e8e156c83585350b4a16ac039888513be092c67b8ad3148d092e255852118b6092c00785ef075a112a442cc0b0aba49622d5c74707c21f2c2d592790f51078e13e818303c5092e06a88ef1ed614cc22f8725044e08c4442418f831e092c5344ddb8be205fc30d4c0b8b4a302a6eacab300521dfc11a861a9ba30a7c01c81ff146a0c826dbc2f11bf535be8a288e49a3727144aa8e95127934264938df298371ecc6784587955e161a5abc4910e491e865e5841d17d600947ec458f853245e419f8229064d0f861f087af12fe1e841f087b50f5e1d0c25585a5216a16ac1e08d1b183610942628929079631f42c78039148a003c4bb836903fe0a7c64183210d920cac5f9841d0a5614d45ab876e98371e842d283e10f5e1ed42d58d1b216a1edc3a184ab062e2a2c708858f0a6a342462d903f001e306c64186c912f625d44b7903712f1346e3a184ab1d861ad42d480389a1329144bd897512de25e423e86cb02c916a625585a8987f22b456545a98b521bcc20b8cb50a6617cc90147a187c21ed43d787430b4a015c3d08c7d0eb60bdc4a1897f15d23d540508dfd07663f944bd8977187e24aa3d0c5a500ae0f843da87af0f6e1d0c2558ae91eaa348c5e584250a5a14d466787a112fd333e2f690208f433f3c3a1875b05b625ec4bb85db0d1a2d541c984d507f2017479387a0998b12ac3cf906b1c45330e005800d05463372658c06f09a931f62558f3f00f60bd468482f513ca023c3ad47a192b23cdc4a143e18e861e8463e83e1229631fc2d287a498ff1bcc51a4c7d8b4a346a527cdf90cee37e4305867a8f431d0c3d08035006e16a469a87a5149e41d2480c2f31ec11e8663e87a10df61e123d0c7a1116d1e8e1b687a3023e14cc4808bea98fb1e143a18265260531266248b4c98f30eb486f4a519bb61c0a1dbca511ad6062c01383b698eb12dc20c8fde882714cc29580f3082531a61b99147065131060fe86a30ce923be06a88ef143d2fce0128cc297ab07e419348ef9ade2fca397c8331dbd1c7e32c872f0f1111ce144894c828b0ec484840a5814a23bc0a243e988c21752123c46707e105160528591028a091c3a285910962138c1bb87c120961d543ac8a8b1c2218bc31e8d730a6611cc18b80a30baa121c38b871f1eb239c43a04247814a16440a2824707d242e22bbcbd513010fa6258859106ee1d1462d857712520f2c21283e9001d15de25887450b22091c1bb83c11516384429a85591ae6246c4bf857713012f562e989229743178c32d4b8d83362eba5bdc833110a405a5abcbd511f129ce8b68e4a94cf0cac517cc790f15064611b8190941f1cdc794852c923f287c0ff81f52109))) (q (ReplayFast.packedGroup 6 0xf8402c807307d612ac065801508ea00d4242809f1b520fda23ac4ab17d61e8404f8115015d064e06b85a500b212ac23a92d30de21bbc0c94475821e035c1d785a5089611d408784ab1829112e2d2810f0df6035e06b84138b4a107206bc71d20d6157c1f0805900e612ac06b86bf1bb6112c123ccb12079035e087871d0a6a104c06b85a507c2016403983eb0956091c37780cb002a0fe438987470f461ea2123c10f0e3a14d420980d70b4a0f8402c807307d612ac12380cb15ca320c08f85218a4214ca123c10f00b212ac01c824719623f7a209c0d70b4a0f84087805900e612ac209855b0b0e034c1b584750a663ca43d485210e260fc22c3c5a5021e035c3ca447581a60dac79487ac882712ac295852d01a600e4123c485048d035e1f085a5021e12ac01b80330e3a157c20980d70016305c5f59171013e107608787470849027e09b809e81af104c38e855b0abe00cc01b85a507c2016403984ab1fbe10741c7871507c2043c02c80730e3a00cc2d284ab08263f7c2af80d70a4214d41f580cb15ca025c54140cb819625f2209c0590de20da464141e187be1c920abc01503bd032e690858711c9027e87682fb0161016604f8595153601640268e5880b30164255809f0b2a154c295841107c2043c71a8c1b15363d744ff8157155a28141c980cb001e045467185d10f224ad433e897d0383469447288ab1faa25da065c0cb0071055e02c809f0b2a2a6c0878e35183612ac2a989ff1eba032c0ab83930072003c08a85cf07da027c2ca8c1b095601642a989ff226a043c54d8115069e173c23a83e11c6a23bc08e8db10a56134c02e8e191fd2277c05a874b05f6239447588ab155e2bc44698a2d0d92198449082690e0e29547c74157940a027a065c0330dea1bac00785f50381027e02c810f0956027c1d983af02ae1694478829d00ea032c2d481e10d8e104c06892ca882700e466086f3082641aa363c10f013e0ecc1d7815711e201642d280cb03c20f8437a88850e6a30b20f0c1e10d8d032e00484ab0aba28dc06548f1821e027c0ab83a500b212ac007874719c5078611c82371785032e03a855d1ab639cc78e8139019628020abc5a502ae016408783e1095607843a384c509c602544f54885997a4b8c3cf45a99d8623d20f0c5a502ae12ac2ae91510a59055e02c85a502ae12ac2d4891e82af0f84087809f076616941d783a507260164255888513e244d400780570bea291c01188ef127601fc6018e3d1f6e134c1e083e30d92055c29a81e111e2348249dc4ab13e2169449d48ef93a2270c4eb868d11dd07860bb82fd03c1291e5f4879e945b17d46cb867d1faa25344b18a47138927c644285a500b20f843a389eb80721bd46164885821e027c2d283af074a0164255855d19e214b444280c7023a280495a879112ab12ac2714885895616942ae852d013e043c1d78059110a008c4218cc4910b00a444280d691df254c4b489c313ae27c47ea409f8956027c4f588ee922b14bc82e48ef813e016408784ab0e8e05b494f409f8b4a1c74477810f0956027c3a384c514d6138a04fc4ab013e437a478c8e511d62abc51486250bb627044b188f11389027e2d2871d11de01642ae855b0956245448f8495013d24ee3a38fca923f00d420b8fde922b016447ac5a91ed123be02c855d07c21bd471e482785fa077204fc057021e12ac26a83f9013e2f9a375c0331d86035a0e0c02500462384363841919c904be31c90a8814f013c0074059821e12ac02c85530b2a2a6c71a8c1b0a561af40978c35011e00d424184670b9e0fdc0768135014e3962097ca0500b31bac09785a503821d1c08783b3075e23bc255882725a62d1402c8fde91df40cc255855d0a5a14ac8a68a2c91cf148426f482787c230b2408c9cd19e6274a375c12f021e0f840e0839307661bac4e589d11386177433f88111cd64382375c10f03820ecc1c9812f1022239c29a8d3d104e23943a58a450dd649fc73591fc91cf043c0e085a50df712ac37d4811838204bc2f4d0331b35148e7e783f083831c7409785a5021e12ac02b81c11f9e148c1f8852188ce0e245f541c18b4a12ac29985e9095604bc2d283e10e3a15747ef8b451c7905fe5a2811f0f5904be2d2812f03823a7c408829920d60cfc290876f02fe00e2408c5a5038204bc08783b31d3e0a64255852b0a5a3ac40698811004e0cfc3b7817f11e920464ee843d217a0a0e0c08f22838304bc2d2810f10220e941d788e70d7a070483584cd2515070608783af06820e9414c83e1095614ac91193430792107423581f902fa30b411d8f330e6a070414148e7821e20441d783a50b4a12ac2ae852b098a1072408c12f05323574835833f0ede14842d2810f0f2b12ac26280388edf0da428c41c183824bc21e4c91f1da104be2d2810f07c212ac09783b30e3a14d4835855d0792272c4e889d70d022fd42f186cb11f223ec5d488c3220a196449d83fb0c7214cc22580d5207d0f262d2812f021e0ecc38e906b095613541e4817f01aa01bc2998fcf08ce0fc41f98639002d0f26087812f076612ac26a805d0b4a1c743ca88ef079219f480782e1051240fc30f816115250f26097810f07661c743ca906b0a6a0f2439c90550a4218e46908a3511ca2abc3b7832b064207d401c43c989561694477812f021e0ecc38e879520d6) (q (ReplayFast.packedGroup 6 0x22b45d48ceb07ae18921e2c0270f5e1ef41e08e111cba0f146ae8b4d0ee227c45168d3d144e27544de89c71326273c23e90130c4a19fc5ed4a2da59249d41c5800e944f34f46e18bf7142b1e1c4ffcd8312e927de14f8bd493e3009c72e8d5d0ee238441e087af0e8a26044808959142a25e2480ccc32592003a0acc9af0ea6190431b87bd0f5e2484254874513e2357448c8b4d185e1dd43b8890125be1cf40ac8ae909ca15fc67383c11c2219cc69e89811b8627da0acc9f11aba30bc3208919135e1d4c3ba92df0e7a060c2548745003205644808cc70c6e1ebc4908b49006604940d590b503b60f046de8d3d13fd2856303879293ff26046e189f71aca07724fbcbf719f127c6320863712c3258444e49eb915a3f524f2cd9b0aba387a44ec4a90e8a22724d7c4a90e8a454c45b87591d2218dc179891912c2227644e8ae892c312a449d895f806a049458390b492770cf404b84d3001615bc1dc49218c7a247e3dd88b6923312a43a284d521be012c00588f595d24ca427243c5895e32c21e1c3c3078a27da039c9bd09f601ca478cc8b135e26ec29b89a091df166486148e78ef61de41a28bc4912314bc85548859cf201ec3ba8e7310c70ebc26c485180522acc50847eb8e7a1cfc1c8400580ae00123d1c00d02f23cc44248039079a3cf23d0c8ab1ea605a437b8aaf0bba2d645b28431054e0ce442e87f11b1a15423cac7790886175a3c8c46508e21752391c1810e3b12b4257800e8e2b18d482a471380fa0bd483280b68df71ef43bd87790dd715ac73946c78952333a332c29905863ccc03e901e8b5717b435285ab08de1bf470892e88b5717b470886728b5333e45918b708b2b12ec05245878e7e377a260c7390e7e166c2604563953e39f41bb4475980613942d685af00aa003c01c86f512910f2637983d0840f17b473d861f03120604815843b005107762ae856712be160c4b0410f802a18e488940739f2a249202cc9a30cca271a02bc059014a25f408780730b2a015c1e480370de6077410387a48793015c1e444138312186a1e4c0730b2a1d1c64e84850072048c5764057821e015c20b81dd00e6165401b86f3040e01cc2ca84b11959077620b86f300e6165452691c11ca214cc686920280af01cc3dc810f12f601cc2ca87b322ea015c25883c917961064043897f12b20a4420980390dea320c1ab886304ae49a4495885105b6277c85881dd0122419a209c747096201cc2ca8093023a02548d290b10a5a003c4728535155e28f45f089430fd225da1e4c74715da01ca087c10f079200d42d48072879312c42b189cb00e61ecc4eb87b913a2457c1e08475116a2f32087c41300e6165401c810f07923272087c413007201cc2ca87b90e8e05fc087456380e616542c385630b563e6c5fd45ab8b0e104c0398595193a0f2401c45a9a4f232722d2c6890d161fc22c3c10f0e8e01cc3dc84130b2a158c0bf80390e8e01cc2ca8ecf1bc1158e087841300b2034c01c915f079a2efa294c6931d5d13860c0861a882701cc2ca8413090b32741328bfa88eb1a040398595155e22fc5fa8fdd19e5113623f844b84e22114447410f8e8e12c40398595021d107647c8ba91799104e03987b30f7225fc4bd89790d02178c20988b50a51104e6c4807380b2029403943eba4a6369a039c07312f90f860698bea80e701cc76783e080e71694039803900b23dcc3a384b11f950f8602c8c8c879312c4091811f0a422a0a103c4170e6a1cdc448867b123e00241034279818604fc185420b9c56138479541a58f5a3b343d441378da604da0aac15503490736061830a832708a4104413783423dda039c059014a01cc4be410f91ce14ca039c5a500e6043c0c987470962073409b84f509da138c0488918839b169437a8c8306ae1d1c25885f50e82338c4ef874b11c6280c1438a26826f00cc63a800e821f01cc01b85a50e8e12c402c8c8d22be138c1e587a080e70da403986f1190501ce1b485a500e61d1c3e587a880e7064c2d2810f00e613b44ef85a51d8626dc4da8cd509621d1c3a585e3026d064e02c8970826f23ac5148c890c49035e5298185005101ce378807301ad043e14c8343021d035e3d880d71d52095c39185631889043e1e4876f1429035e37887b10f5503464ac86c51285032e5fc8976813f11344ce4059821e016404f85950f721faa04fc0d120d6016404f86e90abe32946cb8d0d0b4a12ac065800f0e8e025427140cb813e0f84087805900e6032c06886e920d6157c6528039090a105c2d540d18956027c4ff80cb0b4a01643748c0b0071032e2d283e1021e0164039809f18621ba4255803301a2157c8358ca50196343413c81cd0e6a1c9460184e307be3f8a068c4ab0b4a14b404f8ec30066473a065cca52609027e2d2841d0b4a027c5ab906b0ab6043c06583a5099a4a2c02c84ab01a24b4c37886ef0a662f2c6b880af07c63eb2068c5a5013e2d5c835855b021e032c1d284cd25160f8402c807301a2121434387ad0e7224547f5872481a3169404f8b5720d6156c08780cb074a133494583e100b201cc2558beb01ae00cc91880d1022a003c3d68f91053605f4863820b058d035e25583a50f422fac266906b0abe04dc6098039015e245413c83ed0e49032e04f89e50825027e209844b01ae157c29a81932066043c1d283b30b4a) (ReplayFast.packedGroup 6 0x3e7421287bb05320d0c30089fb057600a4360807d040a3bba15dc42500da111c2218b4d0c16005c15d88ca93f710947ce87bb13f61b042238d5c93f72804355807d1efd1806023837f1f3a0d0c14c832709520fae26784d3088e2772023c37f1f3a109435d804686ff10943d7806d05320d0c3b88a3f1de60fac6178571045207e416082c7001e1d3c265837f0e82086c1c590b487d70fac0a78229001e27ec07e8601058617bc3a9874f1eb618624fdc00f010200a41618eef088a1d4c7c3442586861df44fd8425147f157405249fb86861dec3be844914ea0a640048601194600a471c804d20bd180601180fd1ddd10961a1877b0efa112453a82991de608b4617802907d603f40a78eee80db0a641a182f51e3e0b0416180a500ee01b40a38229005210943bd84490ef9109614c834305ea0b0c03b8f1f014a01b40a382c1029e08a43d7837f00660824500800f0be600a401a87bb081e2eda1bfc29901b220cc1b98bd8828f0a641a18a3e808f1eec3d787bd05320d0c4ba8977130225ec21282f51e3e0b04052897102c225cc29b8583093a13ac6a185db0f0e241448188ad1752205c41e860115e62be40a3837f0a1e0e5c22b83c7008e34b2212c7bd12ea244c4fd842512e62c8c29a8f9d0c163024605c07d188530263d789810f7a25d42c18a010b89232e14c834305820b0c465819700fa28fe84d8c668c170a641a182f31e424b7c161866500ea01f43558e3901b200cc08f820918cd10961a187bd12ea244c4fd855d09563e7421282f319be1992212c7bd12ea244c4fd855d1f3a1ebc4c082990e8a317c6ae8c430c1601f45008a3f08492c8e1a187bd12ea1ebc4c0891313f60a642c18c091816240c41e8511017220cc5918bd898171ebc4c087bb1aa930263d789810f7a25d42c187bb122627ec396804f125635544828ba91a862ec25fbcd15087d29d614c83430ef61df453d8ab30d7603cc92981811619184e3098a7497d71a3463d44858b3612125f4c9890cfe262a5edcc81133115362a686890ec90b961728d8a97ab066c22ccb050dc6116431546eb8f663bb4375877a97971a942f68e1a975705a46c6885c973b123c31f83f6970f159c7b64b838e2a225a5aec56709a52d663578b8296af159c6f14b39804607f481d4b358eb21d6c31e87c696470dc41b94b1f89aa11146214ae595d601f472047a3802a0bc404980910f46003a569c9a30a8e276a556c74516591c4e17a8713155301ec74546678e7a0d048bc89dd064e20cc3338c9e9537005c1fc4a838e721cdc03e8f1294d711141639253099a15d252ac5cd0baa294607c813494930ffc36d86588f3314bc07f85f30f31291e29780ff0be6187c3ccc44507061e640144a3d895a0eb426b852f0c3d28de2548c4309aa0ed42bc4a2d8952296c3f48741180a003c1d682070b0d289e25887451aba134c44e8561067a28562d38bfc93e3194450249e5888a15e24d7c0230af1258e1938321023e3b124b0c3570642181e3038958927725fc490c53f12e124063038d1e919b00dc13f48998b3a138a2d4c59b0b99158644e8b07006a0cf21ebcf3712b10a167278fc9064502563b287690856038c838407f812a15fc5748087050a2dc429a8c4300ba2ce4554807e850b0a1447c40958952025402e84d30a6a16a21e2c91312de13e44ba409599f22414425897f00ff3fa44a182ad06622562037c4a909ca137c092893a809f1d14037875b05b63e844d787af1242013c03f83b3075a227404a8c430503257c19e40959a46021c61787750ee206146ed861b09a2003c39e80951f3e20cc634407f80de26bc6ae8c2f0ee21582027c74500de2a447d089af0f5e2484254807f1aba13545a690df0ade30bc70c80090016012c02792a715d21d041e0901d0afe17dc4f983c480ff01bc7d08745152226bc490807f02b21d1453783cd0f5e2ba43de83c1050216c40908371075e0e941eb886da12241da1ebcae90afe1d1453783c107890a062bf8159075e1ebc2548d9b13ca169c70c8d9d05020f164c0907b120a2ea41e2896715f2258a1e2c60712ee30244bd42819756424444c81dd90660dca03fc74500de2a447d0807f1b3615743ef8125067901fe0378fa10e8a2a443ad8159074a0b6c4d7892109520f1485a83e300fe008c2b88c431f463c148cb833d00660a0485f85710efe1d042fa8c4c80ff05641d783c5216a40743a290091a460e943d7802900fe3e8c04a805500720f5c3ba883306dd01fe69180870f5e12a4007807f09a61dd43b892c913ee26046e18b3910aa24140ee854487af1d1480480870f5e12a40048fa3012a015401c87711c9e1d044c085f71a3a1b2459c8855120a35540eec9fd03b90f1604387af0f7a12a42bf8125067a025c2d884d3006e1dd41b98c0d130241ec482828590aa2ce20acc961123101be4d789210c6e19040ac90050f7a1ebc2548745078a30bc6ae8c43072601e40378029088e0ea4047800f050a0f5c4ea89bd138e264c4e7847d202619fc5288fd4850b1ad414243d792f6370c4b78975120223345448a14878b1ebc3de84a90e8a0f1427284df0122024c2bf886d07ae370c2a2890711a625bc4bd8975120325dc7a68b7687af27544de89c707ae264a436c023140221b40118a011a1616c423489f312010f5e2ed847d139e404c33f870311a2)))) (q (q (ReplayFast.packedGroup 6 0x5644cc44f38ef62e4468f410d821a429448084bb0f7613ca196c32d105612744b9482b905625c24c2c985093a260a4d3c9a7093a266253fc931093a24ba415c82b12031eec556810c90571eec48f863b010242bc0ac406f89be13940378125067a13521ecce99134504360408977123e18f431d870b12de1d841ec89431256066c16e890112b20434395882a87b3250c48f863d0c7625bc42b8a290fc6214c45585db1256066c5b4816f05ba06e41ec8a7e865b1eec19680a48eaf2d3c2b38bd116b91cae3dd8c45169d07261ae91ee81031eec31786af0e56020439a87570ef21dec07f8231005211142208c4703920962040c6af0c5e1eec040472b8d5e18bc3dd872b1aca2d1c5984d658c5e1eec75d4d63a0a6009407c8ff499b718c48b74b6d8ace2db237dcf1500da14bc37d4cd599aa336a6a8c7430f5e36fa309c6131cf52fde03b8d9e887f2fdc21f84df09ce00d48264d4b801a17c48664c6b8c6a3f6c39a8739082621441a58c6a9a5b1ef437d8d1506962aca68fc7791aa21dea68dc5f1031529d668d834906962acc53a4d1b8f66345253acbc51dd929ae535877e94c729d43528f1514f6298c07f82069a2b1dec3be86bb1789104e35d8412998b167c6624cf18e8a31e46024c6b85ea31aa672c5ed0d3a352a66dc5ed0d4a29ec3bc80ff005208d45238d4e851f17b433c90bb110e42441478c9099ab1aac3bc8a3b088a2f2a428c63510a133162d0803896f72dec419815b25a1330630784d6997f17b430c861b2176221c65eca8708d619d265ac2050bda18646418a871c1d32c607881c6854317b435a8b191ad60a841d6800e995b1d6c3ac863b0f8d32a63688da30e05327e14c832696c30a445b04c838e76320633a846b0cf1016e6408745053200dc1018833064209946918c83058e0b0c02d8c8b8e7612cc2588c898cea19ec21e841a80b700dc14c86b50e8213940c68afb0be6016c013841b1a39320e14c88330e8a013407784a919ba1ad40074c818e8a0a646408197040a0b1c63c87410be6003c8cb804d0646320c01c812709c5320e3a2803506e616b42714c818e8a0c841938c2d023e348c01c85ad0de6138c273873b08ce19ea63cc4b50966003a279caab09e531d622284d498d301e407f84d2988b42443dd856f1e2d308e1798c5894c31ef445b494585423dba40cc98d13220f744c4428f814a15cc0238745051e251c4a584eb128a39d46ec428f851e25d2154c8ad112a205c53082a909910a3e4b88dc912e21d14052857318461ebc3dd853505ee2b1c46a828f1b76160c6c9428f814a36ec6c98d5510321274481883d0a1e24145d484eb1312176c57c8455102e115c1be828f08a130b61938321023e0dca611cc23185930c637a8d16985b30b47168916985b228c04c8cda9847228c3a28e9109e5306e2c18bd2982f157c0524c15976e134c6ef92a4982733e44c04a9d8352317225bc4b7153922be10288ae981b14ec7318c7a981317946bb44af895e12b4007873b17870ecc09743f1874a0fc25dbd02f219d2ece08b85ce905b186c30c818910592e7e03e8b9d8ad2134a591c1230f592c367b992a095f708dc0c64a51930e160c4c94a3f818e14c2413c99f0a7e26b20abc157104d287e3dc859b0f5527ee27b8974919700545ce47a394a21732333ca0d160d183624e8e848c17111407f85788c030f2c3d145c989fa244a172cad514560b92087c2f1021d00ee835803a831f1ce431b88d505e6250c16d825f050e1cfc39e86e11dd6182c4c0897f0b922564303818f1545172639c8eeb12fe250c48982870e7a0a8414f85c9001e25cc300838112e2186430e867d02c23d4457d8bb28c171ce412f87390e7e0ddc272859d1691180639f8c788b930a7c150800f014a154c2c344dd88fa14ec0b244cb8072167c7e2444791ce2acc2b683470ef9109631a8b8307661c546df8f2707f217246f184d90e76308a1bfc5ed0d4a02063bc8619088a2cc2036c77d0ada328a029d10d1339014634387a708e21ea2025cc2f09964262023c053088e014c0408425008e1ebc0368299068613740778051009620cc3a283730436138a029c06d06860a6489e801706fe054c0238009084a1ef43a284b50e822c6430080c900a6013455982c31daa3e743a9860f0aea11041fc8efa8c030a641a18327161a008c013822d0aea3e7226ec153008e002421287bd05320d0c7778027004615d43c244478102011c25a874502a610943d787bd05320d0c5e1804f06e2065c1b98327006e014c7a7437f808e0d0c25780751786062461784d282a7011c0058009014a12ac51f8a1f1e9613745cf8d9c8103011c004829906862b0c0268b9b1ddd011e21287bb0f5e01b414c834306fe3e74023844702a60b0c04080ef189a0c9c4198bd9040a003c1b9821b02460aee3a284b309c5054e2128447008e02941bf8f9d0f761ebc036829906860bcc3a78153058e369c0778025004631341938667040a0aea0a9c299068608dc0cb818d18ce0c9c4b18147001a054c08f8025189a0dcc33d80370835111e223837f1f3a1a941a18299008e19f421287bb0f5e01b4077832717b207941ab89811b861e2448188bf174225e2223c34305320dfc7ce842505863b543a781810c1a0aee00784b30e81011e1bf8f9d008e2acc03e8ed50c2e1362023c04706fe) (q (ReplayFast.packedGroup 6 0x15c34e80ed01aa08a44ea89d112ce2544041801d0c6e1f32114c0570d4a03b406a8e7b04ca210c114426581da1aa413284ab20d6378c5138cd884cb015c35280ed01aa08a6052899f13ae27644b489b912a61b3c2a3860484371fa400740ed84361aa46b980571cf61a9434e84b10b2214b407687c30ba100ee2558419075a00ea10dc21b0d521a9c4ee8e590149086e10d84ab0149086e3548d73156d035606a82290149035606a85910d3a03542bf867d096e08a410d89d11372267c5b788f31512015c70a89d8843708a425b805701aa15fc73d867d0bda25c410d8265145e441a132c0cd065622bc25c812704ca3ce401c84b115922dea132c12706560994419840684cb146c18c867b04ca3a3210dce7b01aa03341ab821b09730cac19282031d19086e10d84b7045225c433e876711f22b645d38dd2845339ec06686a9045112de3528e7b019a1aa44dd89d709da2684114c4ab20d614c420c866920320c9c88a8b2a81ab39ec06680d5115e03fc6e340d59cf6033425b90190d521a9491d80d5001e14bc07e84b90e5d086e73d80cd0d521a9c1a08229115e19a410d8533096e44ca10dce7b019a1a9c1a082991066086c203cab9007108a62f6851f1db1035691d91c1082e14cc07980d50052101c007414781fa30bc2ae80750452051a594c2330051158e06e8562963b021c7c44a91803612a45488aac856737e415944598a76306a159c8f71e0219ca11fc57908761124339823f056506de14485db05ba35fa0ccc19b1052214c45a8903036e3ae40cc84591b9d2c0e0198c2c96032eb450d4af995b60d145098d6095b71df42b88ca2954f0d2c6684a99851205bc5bf4a9185ea3cfc38985cb17ad21be58082aa8f9b013c474421190de21dc41887f90f9a00841088585094a36024f8c0a50eb6054c02b875913e218bc3e34811895641ac26784d321fe0ebc4ee46bd85e612ac63e807b1e7e1ce48ea8db305890c5e05281530d7a2a44320808f00ae054c502900b148a20446ae85350eca23e447d88f31752234c5448a99139e275418b8992953329146e18b4b143b31bc50e8b7c95232a440a9805711d1204602b81532016291469e8810952302942a987450b223e8454887de91d31f1c45b4811938a054c02b89db097613fc47489d323ae273470a8e53120a240c4838ba9117e234c654881091d3054c4e9805713b6475c4e684bb09fe15fc55890b507822be458e88b5175222fc468881190221c0c23e88e8943b15fc4f3c3c12169257674484e282a7054c05245e985e6279a1bcc0fb046a0afc1a6415382a617a45a641538aba25e4040897b02a6250c0278d5d188624ac1bc805d00f225744bb816f15322fe21bcc55d06f125761da8ab32125223662480a484130c9c41982088d77423461786bb1e310ffe4a1828907fd12d640b85e312f10986254896f12e213ac06e40f184c206a206ec88d01ba03c426d897a81e303744ba897b0e8a29b4317892b0952126c4b8896f128625dc144839b0bb605bc5d18ada81bb22343a280dd01e23a443de897481e303742548701111a126c3a289750f7a228407884471fd20ffe4958aa712f103c63aa8cd50c8d03764ba8701111a12a42598c790e8a0ffc4ae875905b603742cd8d3517f612d47e1879108de03c225ac59b1f8e0f2482980f18146139a06ecc790e0212c425a849b12860a244c086cf005e24ac4ac819b154e2ebc4bc8357038e31b465580f101ba342c2e8495d92861edc3a2849b18f212cc254888d07fe1c0439d828913021b3c017892b12b2066c16e8aa7175e25e41ab81c718da03c45f983a31c96353c73243ff9d220ffc3db8ce11301247e89789631915245e37489018b362fea1ffc63707fd235e3e087ba911b12a4415482f98f21cfc39d8a330f1208143648c8b225e20ba3d1c88d0f2211943d148a3965222368298d63026920ae4b289708f771d5475f87588f1b16b43778bfa8e571a0426e4729926626d488e89b68b5731e48508c8a8a4b1bcc37a8038851f26cc4da867f136d081e1ec8745010217b43528207014a0a3c66a87af0f7a16ac1598c79096612d4394920d1c1a221c641867508361bf4012843b0066099406c81c70a491ca62598c790d4a2f2c7078fbd167e2e4464845ab8d4a17b47088bcb111a19ca159c4df09ca049467385b108d219ca147c207051e1d140408a630f5e1d4c2d58a1d18f22c6426f84e5053a3c3a103c6a50e8a02042548d5916321ebc1598d5d1232331c0238206856717b41d6889d00aa003c0ad80970cf219d40198cb2851f1a941ec87451dd61344147872909521d6c58c82b302a2029c80c8d9b197d1ca62f686a50c321344394920d008e382a147c5ed0d4a186426883ad07560e0c3948047051d1c2e259800d00161d141e584df09ca04943c643ff8be243ba16fc2df12850f6602786371f4240343a286371dd625d2196c8a30f5e2602174c0c504364664191415987fe422a086ccb9010324040ac87bb215e0564023810d065a247c31e8081133224bc48b895d1606176c1718b610e160f620acc10d065a247c31d863d105605643958983125e245c4a391231606176c17480110512235a0accfe910560434196891f0c7618f42ed8159130624bc48b894722462c0c1748b3082b3247c31d808102b12cc600888d69057043448f863b0102) (ReplayFast.packedGroup 6 0x1cb439882128cd339ec416462387421322309c4d300ea16da302c49308c216645fe45e999e6140c3b245bd8f5e32ba291c71d0e8111d602b84748983176c6544497854a3422056c057015901ce03989d882ff04840bf447b9e1a3fea23cc4b30c2508a638e8228880f178c52443bb8966318a1dbcc79254d057e14d815e869f0a6c2f440cf8952131203ac4ad1bbd003e03a800e819303240074085819e003a035c06b001d015602a800e809b0134007400b8016021206cc00b01b1002600480d8812f002404b42a3927625ca14ece7b1905086e81887470d9231cc3d3859b0f95063e2578de282db01e42b48b32825302dc09480910c6e125a094c0910c6e02dc01d8e7b0d4a1a7433e86e11302063c39f8c7912fe086c102816d0251086e30381288403406458c418f81221d140c78b18816f024431b80b7007639ec353869d0bda059425487451f4224641d6889d04021f342b48c430ac20cf42ce90b484033edc747847482cb18dc2578cce81ab370426440918122260435280910cfa1a7401d80b701aa00f4041897f0c0e25ec1ab89730d9e11644ba8e7b0ad21aa473784a918da3052041c9811a86250c495828905ba2e3201ec97b007a020a094cd4312e624ec592403d807a25fc4c089730d9e25c4495896f12763d440cd816511f20f5457140d58d3a024435280b7007639ec33e8129053a0e4c4bd80d5007b25fc4a189810d9e25cc4b8892b079224ec7a883630512066c16e8bd31d0a059447c85e70bca2f8c44a88550fa2132401e8f8881ab1a7435280b7012225fc33e80d5053a0e9c80c86170bda1d144a28741001e0804102832b04350a7634e86a5016e024473d867d01aa17b431a8d6b0c3a05440a7816d12fe1d143a082010656247c63642018ece23cc544882f130105b61ab8cb112c1035606a903882530ecc38a8b831b7e0be459b87c681ab26044bf866f0ece23cc367931e81230edc3a183bb0d3a02dc3ad82f912f60354352894312fe19bc33e803b053a23c40b682db12e225d42f68fe910de058430e88f310b623ec46983d700ba0d3c2b98e7b080e11e4364867d007605b4275896f074e23f445288f310b63fa41eb805d1cf6037c35385ed006e00cc11e841b0b5619ec3a081e50402097423a82a30f5a0f8c04889590afe02bc3fb90c5025204242de892b02d6344223ccfe90cde21bc0b0867d07ae01744bd80df0c9a2ef44ac870508f611e410c87ef0fea20e4203823d02921fdc862810913e9101e3a181a91a2e101c3d6836d1d02046408044078e861bcc33180391f961cfc20343bb81aa0a741dd43b781aa0a741dd83b6879325cc24e8970877718d462543b781aa1d0c05b85ed0c0a0edc1e4861d074e1d044a28c7907762a721e4c6a91cf61a7430b818b07921bcc1e6852314990f26004800d077600e451a84c0876f17b43a186050e82126c34e80b70eb625ec16d86a50076035414e88f10d4e19f41db8009001a0eec06e89730c4640741e48a4c8c4725fc4a1892b12de345c63d828909ba139c4798e850c46021c82c43b7876e0e146b54605816e1d0c14e85ed0e7e0a7c80c8d6b07020e9c30286139a2e137a302c03b0d4e17b401b86f512920edc6b5910907063b1a2dcc743187516d689d8038898303140e3429d853a18d4363429d8e8600ec73d86a70bda3edc2548cc7113a0eb402a800f08ea056c80e83c90cf505b6337876a81ab0e343db87431cf61a740288dbf0b36358a05bc16d01aa130405b42298ad2305205bc16d0e86444406a829b053a003c39f8e7b016e01f44f440b782da1d0c1148fdb00360bd473d807718ca02dc07b86128453035414d829d001e0a640b687430d4e1a7400b82290b6a0d9c1d383f88b6b18d41b344b992260b8c49540d582da1d0c35385ed1cc21d0406a8341097231e4265c5ed0302459c68991a1035112e637a86f30cc600e41b58320871b1d0c3db846306d60da426540d58bda39840b6874301aa22cc3a986a7007617b43a08051071a12e428f87a70f4a19ec09390a08a3f31e43a044b98bda1d0437a8663035231e40afc18102bd118e3db87431a6a1e9c37a8cc481ab05b437085ed01aa05b47db90e2880f057c63c4229892a118c34390d081ab05b43a182f501a905b62f6816d0d4e0d041148cf084cb350c4c04229853217b41028181043731b48d08c2c82db05b473d86a50d3a086c3e384a9116e1844663421b80fa15a4621416d8d4a00ec34e867d0c0e020e4c0897f010624844b940ed9266160c49840d591661d6a041cd43164900ee73d805701da08a401d8083182e375a01dc22900ae1a9434e80ed01aa1aa473d867d0bda0994002840700761ce40b6821b0eca23cc54484b792f62604367931a843714d46058b0d1b6e326a0b6c67d11ca2abc3b387650656086a01dc5ed18be00ec786816d1919086e29a867d1506086c2da8974880f015c4e889d912d226e436789fd1206241c55788d316de267c48783b316ee263a0b6c3a702d9086e47288e3155e2a243b2907b15a626f201dc5ed095600ec52d821a84cb1a9407689bb13ae1e7435280d512d603b44dd805713b61a744e982291cf619f448783b3132211f481888fe8453015c352869d01da03543548e7b0452099475b9149237219f4367866f0ece2ef44798a890f0e16e44ba4265a0d612ac4218de48453))) (q (ReplayFast.packedGroup 6 0x1d141bb84e50b3a3be22e4c5c9106614b42988469007117260698a20883b1b3479a422d9c320a120cac41d17e9055e4a1815712fa17c42f7873b099e1354663805d0b6e465c02682df032a08b431086351df508b639e867d0a5e1124559802912fe08b419383d6832b1cd40ab897d0bde17c439d84d50b6e0b7c02684cf0a6a331c4a185ed0e7a0584304875b05f20614617897f06aa3524104895882af1d243a185f10bde1cf439d87350bb2172426784d5198e16dc8cb804d12263bec3d28195033624ac0ab8185205e13ec4ba41578c72055c3108449165117262f885ef076625bc77d86ff0b911d0e39e873b0b8e172c38484d509a60b6c3078743058d1e964a1828912260b7c02e8483078218a445a88bb15e2216415682d106560d5c27d832312ea2a8430347098dc2062459584d505860eb478646e1858a1b8416442458e061c2410c82450fa50756034800103a911861d9863507f20fd4230885a8dab1b542c58aee8f4712a479f89de8e871d0c4be478186562f923a1c32b0a6a453a370c73d147a3c322e3c5c7090330bc1a484808b8f1bd42e38ab300fa0d2c26b8617075a43f22e3c6f50b8e133a2e5c5f10fd1171e1da8d5a890315c46178ab303121204163873d1e1a170e1d6861e890330bc0c485711566133424045b58d760a642da8c2f0aba1dc40c48a6b058e120630f84810fd116d614c86f51f3a2acc35c807d150645e466087408afb009c35c8fc08ac71d1c5fd87a706d2345a2b0ccc50b69140648284cb95b246921f4ca2b14350166254803d00b20fa426585c10aca15a457490b50216396c26a44cb80b200f46ae8c4309960e041dc80251f66465c44e44cb807a310c254874506ee13942ce833c87d312a401e874507d20ddc272859d06a60cf449944839efa3ecc1db43e9916e0fa42548e5e87d300f42b08059007a246202cc74500b222dc91f875886a712a43a2837709ca167414ec33d1df20ee426a40838682016a02cc7bd071a42e201ec745007a2cb417a8fab00b212a479f90e700f6172c2e08565214e36b202cc03d1f561d1459687bd05ea25ec1c6805904be400c00d80a5053a26044bf83a3025217b41f4808306a606040c486150dfe00a4207839107821b3c98d8905175249bc315435392f600f43a28b2d0f7a016412f9003014a0a741c68607130225fc1d1812906a60bd42f683e90582187c786920d13da0e0497483770b321bf21a9c32b06a606246d7822b241a19dc36482a31ef50fa639f84b318f206041608ac51a9d0a763a2825f165a1ef44bd838d014a0a741d1897e853b0a643a285ed163231e40c082050996340c14e86fc87470a8c051c9792672443a02cc0a5007a1d1459687bd12f60e3438c8e6513b6271c02c89b10bb614fc5aa403d8e8a002c01e87bd114100f61c689811cca002e4bd874504be002c3a28eeb0b6603741c69327007a16445458553014900f61d1803d0cfa028c2f690d4874725fc150898112e625e488785c507fe22d42808f4680171d1412f801b0b66037400587530106021c2d980dd071a26044a18d431256066c16e828905aa0fa442b857f145222441bb40a38afa25fa041c5c709c5002e3a2825f003616cc06e897b071a1d6416d80a315da138c44c84e51df615fc2cc8e11160e0f4401c800d0906002c09980a90b8603646fe80830c3e285c44382350f0200f49939275064a25fc4c08545201e0d5c3408905051224dc42a8a1a810719f4559803c80170e3405785d701fa03640058567205e4c9c0fa83a3012229cc04143a38c3e0e8c041c32506ae020a241c4930886009c50b40a38e8a1d642d980dd0146120c2bf90530baa11841bb448392860e343a2825f010e1d6416d828913020fa66aa890510aa49bc16a438d8b661d0c3db848310de1b843ac8635071a2cb406e8a9f01460fa2283c5430fe10fa62cd8c0307d2414a231c8bf0a0e33ca1c6c4830dc218d43db874310de158c1c68463025217b4343918f198a228a2b1c4830dc218d43db874310de166c2b187ab168a1e8a2b1c7b7209d120e3d287b70e86166c3ac8563149200d424188ef0f22028c52a4a498ac6166c37087b71a6a28d482845638f6e1e943708a490e861d642cd85b30c8e0bcc2b14a498b361bc4377870f0072175408c8c9c8f4b1edc3a187a4945f3be41e847ab8f561a1c45147a58b361e92513ca6319a928765138903116a2872513c8ab155e17f43b283931b1d27a625487b90e8e166c55089bd9cfa137a424c7471a2e033c6da460185e22aa2059c3cb079a005430080b3016a2dac0988179109200e21f8c3cb07e126e62228f408b731ed47cc878d0b71263e144816f0332217424d81b6859f0b3c42e496ba05e3c424b4c543192d259e55f885692c31ee46278cc50f49252609880b4928b2cf42e649338aca310a498c931023a0022498d2f7023a036248fc27d2001243e22283b88dc72c143718ec891fb1efc5c348b385c20a2475c42a78bb622ac557885d15960a9c3b348a599c6003a448c3c10c5521be3178a6c90b70ecc881849515fa18840138d1a905f17b451647158e2a36fa3f4c5ef001d1e7644e84d48eef2b6c4488f1480ff1d1404084db1ef20b7c03f476b8d7a0292397c5db1531084e0b4821308a91cb631f87768e4706145e246f58e463412363cc291ee91aa63378bde8427) (q (ReplayFast.packedGroup 6 0x1fc44048839005a0a8c61582b105da0752151caaf06621da42a18fa5086a207c1458a9f0b41050e55783310ec2015c3b48143054505260a487f68287050c4bd8aaf06621da457880570bd61e8c197828b1f4a10d4534822109761fd441c87db10120ab402e8161103e323c34681d509fa23c24d4c33105160c247978249029123c64bb8a8312dd1e8e19887690a6a1d8417682a30f46244a2f5c5fb12f916863af885c8b3f26743468998828723c455783310ed23e9421a867d02861ee402b881f051625cc42e85d9135217ac4bc867503ca167c63b83068b3f0a2c198881f02861ee45578fa50cfa23c44d48769086a015c4b9885d0bd625e454c8761054614d42cf85a1118e2a1c38e84ce8bd717ac3458a6093531ba44d2c8d912f123c655783310ed214d40a187b900ae207c3b0828b054625cc28483090b362a841ab85a90ba2287c2438117152920362f686e90ce9050e02b85fb15e22abc198876105161da429a88f11a32050c17082ad11b2017454e414394a6015c55783310ed2332c0a189a90bda26942fd8d190ec223c4170880d076635ea0a1c0570bf62abc19887691a32294c665876111e20b841988aaf15021da42a184bb1f4a10d440f8af1051629a415682210fea1fc441c8807153e21742ec8143101a0ecc4c38a6109fa0752530c81f1af2194c5304a9f8a12363409f8f2e953b126c2694a5380ae2abc198876114a626943d28768953319dc33981e50e6a2f241834a619a6e0c2a529c0570bf62abc198828b1f4a1da43f384351a32150c3f88af105c23bc47858baa8ebf088486b80e08bf7041c55783310ec226045308769071a1e944ba42d99436066c60c4107820e2a645788aaf06620a944bd8fa50ed2323c346867d0a6a25e44bb80750bda0b6416d802f0c6e235430d873705be05ec4d842d9854a29a40b0861b0c6e460a083ca99020e2bc4198828b0f8217ec4bb862f0ebe0b6c53482ad02c2017416c45fb820e2bc42a5892b05ba236a2a5c7c10c7a22da16cc62f10de1cd439b8b9d14a5041e4ba81071532207c55783310ec20a2c64c8fa50ed219f421a853505b217e42a581610442311c67287f5104a00740d681750f4a04fc6d290fe8a97041c16c862f06622bc461582db18c90b6655783310ed23e9421a8c99020e1c0440f828b1dfa193416c869b06ba382216ccaaf06622a044b98aaf1f4a3bf419887690a6a2a64578828b095637bc5578fa506621da429a8a9909561f9c326843519322a0440f828b02d217ec3fa87db1072205498480b90a5a15fc1ae8d310fee012416c4107955e041c96c897a85b305240f7c02b0185041e55783310ed214d47d2867d15322bc41458107136626dc647801d136a18dc2f6861b02c205ec158871d1b41041e08387610f06007431b88e8820f2abc19887830ed2152c540881f138240a46478e291c66203c418833106023094629835d120a041c3fb885505b2067c0d081ee953302944b98971155e0cc47694a8b80ba0ac40b091550c4217b481940e18bf60382541c3b309aa136439d85351d4e187a53fc54317bd29ce01380230af529c629a8bce94d741ac38d8e4f1a462ba2531c3a51efa1352530c0571301296e39f8f5f18f10fce38e90e71aba13546638017001e00a41e583f2947f134c26a8799077106fe0df87789357470407f80fb147e106492449378b6e135244cc00d0bea11aa428d1c1240614c47a185c88a3f42e4048c09108b2147a21fc635074704a42f6843e8123029404880ed074621444bf889913550e8e4bf83a3133921464bf853f014625ea244c48907620fe2048c5ed012218d430d86190312060449b83b100520e9c8978851068203245ec485188b2214249bc0a5150e4aba428c95913021d3e25c84b58c0e24ac6a18d4c88b303b431a84590bda12d404880a50c3618641d883a722ba11ac85d8ef7006e2a1a394c3e3015d12d607684590bda18d404880a5087f186c30c888707620e9c23540ed8c6a260421f80a508ee12d44a1872901da29fc42d89368e5325ec4b8872912f1147e17c8a56896b17b426886a5110e186465e867888ef18d4530443f8c6a011c21f847702a510fe0238c6b0c6a293425a85d90e6a34b44c08dc3002e4c6c4828ba914e210fa25ac635082621441a5851f008e18741d38f0d0582494c4c08a4d1b8625643be874f0e82126c98d8905052212d228fc51f1a5a18d463580170e8a0f2c21f451f9e1a06043a2851e949b17b426886a52176186454383b1074e00dc77b846a947b28f45f54a49a0321d021f9c44107e528f661f88f8945712b426984cf00f22804847470980f61c22510c0a111390a762548745216a1394092829c937306dc45a4995891a26524d8c5b709a526562b28d3888d719d433c846b083524ce1e483fe8dfb340c37e48a3804e112412c48578e8a21ba22cc4590976215c4484899814a0e8a448c0a512e5116622c889112e22e0c17b897b0766109431a81572042126c1ff48918fd2265a22cc98112f61d242d987e9014a26844ca899b0d02116242dc28914f1215e4bf853f0e8a25ec73a80a28e53054c4b981530e5226042c1854518c22412394c1ad134a127439447e98f8e1c52055c635076631940558dfc8f6f003c16147ab8952310c4dc84d48f4b25cc29d897e8e9325ec36589788e87404c4ea46098966) (ReplayFast.packedGroup 6 0x22fc1388767042a2e82121c2410bc61b3c3c48b250f262b9c38f89051206241c214845717522abc45f88d316e61d9c5d087050e0616ec10a81b307b61132114c5e310f21fe4088879304520f1a120c5e30d9e09044838e3f048609241d0932484831b3c4698a290e0a09045b944bf8bde17c45b544bd8d6218820b5c16b066e3bc222ec341106510d60758550835f12ac74685212169049e09380d3006612ac7468b510a42156c50a9199141d049e09384ab035e10642f984bd20d607f493a82391d250f8605084d4824f0f8406981270f3e07f45a880572032393c581852f086a1cd433a86c90aba0cac1ab853512fe3dec4c0443581a6049c80c879f1c9e048c4aa412787c240642558127024a1c6c21a84bc87c312ac80c803507c2049c38d84ab01a643fc267443581a60c8c7278411038e26ac014442b89560eb410090fe88273ff492443dd8d161a243f643a18ea2233a1bec5170a26363429e87f086f712ac2e441b7836e214a1b0cd530c6e289a04ac89b11f22414288850f19d202521afc737205e337c014432f926a0f7449c430d9c1e10ec44c42f7a05e310a058ca891825011649884e480872dac37f80b08063207c14889fd19d20d746a28e9b1d7211746998031008a010c41c885d18a60c3410a8ddc81c33c3439f807b01c10bb63d38bfb231e345a175c5ad15790ac67558628855b37ac0c28c2e854714ec63d87690a1e1444111842b01c61a6a13cc7bd1119091e39d85f1048d09161bd887110c20e84341840484531b643c9837d0e3d086680e88e0842f2224202420b93021adc568881883df1b2c54241d5876612bc663414d8e7631e40a6861a839b120426b83b5075a39cc87e417b8f72258462786ef0ac105d62e584d68293172c30e41438c72415209fd0c900f22eda074c0e902133ea40bc871c81d301ec7d48183219101c6268807108261a9430c90bb149a10e49068c2f1ab501c68ab807081cb08ac5e240e1874a1352061c24304e102ee00784d2813700a48178adc80d3186430d83b502f60614114802880bf2e94479404984320914138883f11021fe420280bb0b0a144a01fc2f700f639dc79f86bd09aa31a44f2402d88324062015c6bf0d66482a002c143130200ac2f58aaf06621da457882a521d2249c00e8005007d00ae55783310bf61da457881ad00563a1c197402b955e3e941988769086a00b4110881f05161f6c3af881510ba01241b080690056000413c4049955e0cc43b4802d103e1fdc588813f0a1200ae0168aaf1f4a08841988769086a1fd441c87f110461f6c40a881f051605d45b293090092030c0158109029100fe197828b005a2abc19887691f4a10d43af885d044216cc57882ad097e01a42a84005805a2abc7d2822106621da421a8005103e2bc41458c1d06ba0bac58882ad065e1a6c02f84bf007d01a60168aaf1f4a08841988769086a0a8c2834041a5ee13a201fc5090aa100b6145803f000a2abc19887691f4a10d457882b1005a17e4074804111b21a6a02fcaaf1f4a207c145885d06ba194c3fb404195e20cc461582e1155e17ec145881f1c12050c1ae89d8807f2bc4145833105622abc3b480e90a6a3e9402e8c2b0bf6207c25f8041007e085c704830b021214240618813100e01a41768de9135900fe02084bf093603a429a843500ba1f6c404806905da134c4cf402d95e20a2c19882b1155e1da40748c2b005a12fc020803f013601a201fcaaf06621da47d284350286207c14588051012203c3ed87e7042e38244e3830b06c21424061402d95e20a2c19882b1155e1da40748fa5086a30ac2fd885d005a0bb402f89c30bbe2502016c28b10ba2abc7d28efd0c9a2bc419882b10ed203a421a80050286207c01689c70d36085c704830b007e179c2f287d70fb220544048839039a3b4c034402d955e0cc43b480e91f4a10d440f828b0fce11543ed87f5102a202441c81d5261214fc0f74005903e2bc4557833105163e943b48c8f1c5210d410584bb000a150c0168c2b05621f6c3fa88091072026c0ea402d800a207c557833102861c046478e290ed23e9421a85430fea20e44d48509104a0a2c42e80e1005a2602002c20b09762abc19881430ed23e9421a8e2915e20a9400280e5035a0bac6c8832f0b661542072c00506be2abc7d2868d06621da47148c8f103e0392002c301155e17ec7d2867d0d1a0cc43b48535041612ec578828b135a270c0028a8b1bd1082e55785fb0fe6050c380899f041620c44078c8713b2168419887691f4a207c578828b005a1e8c15884bf00c207bc42e81cd06111fce2d08aaf02861c047d2868d1c520cc46478769103e0d7c3f989a3005a03963d180e51e5e26a409f8ecb10691e8e5578fa50d1a0cc43b484351c52323c40f828b0fb61fd43af8815104a20e442e8175135201243d147f386be2abc7d2868d06621da421a8e29191e207c578828b190e082c3fa880f106220944d481ef055a0bac0ba80010f4704fc98641ef955e321c19887691f4a207c14584bf00c22174061810903dd0d7e55783310ed23e9421a8e29191e207c578828b18560ac417680e90fb61fd43f888091072075425f80611dca21720e6c35f06c21fcc0e641ef8fee2c440f787f28b432abc19885fb02861c043b48fa5086a38a4647881f15e20a2c27f8ed30a86209c4d187db0fea))))) (q (q (q (ReplayFast.packedGroup 6 0xe344c0803303321b2483e81b111e62a243c3857f14da1c3c52a4199806600dc25d80d500be02944b9853f0e8a1f045968065071a26040cc8c7904b615fc1bb8a2f09c5096e02f838d01aa26043a2825b180a33e212dc4bb014a25cc29f849d01aa1d14481883d0a2230141518958833300cc01b800d012e0f4427284e70b5615fc52040d580be1d1412d87c10f76017c12d87c10e02250c06a806509760e344c090d3014a25dc4b985db093a14fc0cc876912de23e41cd82a884b701940cac05f007a01944b240dd8e8a235a06ac06500be0e344c085b30e8a16544b9853f01ba21bc4bd80d504b623cc544874d0afe25e41bb83c103290356032805f0e8a21bc01e82df0b6603742ca89730a7e0e344c080d516e23fa4303826e84b72fd44bc40d58e8a21bc1c685ed025229242fd860880cb12ec448876100be0e341ce874510de12ec1d1809112f639d431a84ff0a7e1c2c0328b710eca2fd433e897904b60802032c74500be0e343b084bb073a18d44378091074614fc73a8943093a225c16d88f911e6225442582891746244c18985d900ca03521d1c74515a2147a1cec05f20960e72131c1a7035203c41318d12873b25ec02f838d20fd017e1d1897b12ea13bc02f891284b732d463c405f873a017c02b897312ea1d1412d8977087f3f6c570425b8bb6096a1fec92d249a262a1f2c291134a20a21cec39d00be3ebc4ba8ae1073a017c02b8973093a25d46e4874512f62eec1fe83fe873b0e741d1897700be015c4b9849d12ea151c4bd85db0d1a44821d1c05f12ea13ac856896e873b017c02b897312ea0f944a6825b12a21ed4555871084b712742a38beb09d61a3451e88f911f62abc7428b5502822ea446987fb05260e5c1ce80070fa2130412d888913ea1b2c2c2840518190c164bd8a3d12ed017e02f8c3c8547240c5578769120a0c1444f897680bf25d421f84470c761c044c084bb014a25cc2c1805f0bf243747d582a307461d32151c583093a240c557883d1286216c151405f887e4374223863b0e02260425d80a512e63eac4bb85db093a250c0cc805f1da506662ed833712560a2416e816f10ba0662223c4bb0ec2147a21fc4bb014a25cc24e8447087e114448289770bb639a2228c975130212ec05289730b06355426d8dc8888f1d1473a89751846376221fc745177643721fec057087d09e67be8f00821b25fc13c810c852b22f45d186590cb60a5420083fd03ce281a086c447122625bc0868e56888f11443de8745071a02047488b2d1302111c8ed44518f7a1d1404088a084f325fc3de80810e8a0f4c77586350c821bec596897b12ee02041c6898104f2250c49587bd0e8a1d6416d897302de350c0cd828915e6114445a897915e22e6403646fb8df625fa228c67f17f2200445484a3094a299445e8af71c3a101c22846fb871a1ef43a2875905b63bac320808105f2011c37d89590f3f181c1f4c97912f624ac14883e88f270214191423f8bb626e45d841b7a25e3222056c289036e286a01dc74509521d0480c83ad047e00ec056475fa32e2ba23a8c6bf0d611c7e20d867684b722d44678af710d21304228415584b605522dec05706d2080c7818677087615e2159c2b30f5617cc2fa85b685671c7c15985bd0a491c7e1c680570cd23574013843b204a19cc97486f31a2e00e40498ae88e371d1462d47098bde12cc3a38c048dc317bc1c1861885370a6c7af45e98d02230447c85e886f734f4742402d8956157470b80cd1cda00b41bd446fa03a0f442378672879f0f3c62b46bd938e273c78489d48d630ecc1238bfe8d3715bc617855d03f62262345c73b09a51a2678489b68c0318fc24583f888af1c74269411d802a0bc422b8bf70c0102d608a811d016908463658cf317421a3c3828211073d16ee1ab85ba8d0705bc14482dd05562a3c578869903310a061408d5c8cd312a466445fb871217ea11fc5ed09521d141008075075a08fc07e8dfc8ca712a42408de28c3b0f6404080ab012117ee1e792ae86c335641b045eb8fd640622f3c2e31435177e69c81351ece1f0a2e4cae516d905660f481e702b10a066218281113916f64af889c8a0f0bd428345bb8d921b3c2de898087d30fa488245a18cfe25da2b0c745165a038444244779d2616c2055c04f010211dc23080ab002d0ab631c8d8503aa2acc156438b87160fc40ec8cd68aa301ec61787750a31012e025871c819f16b4067453d804e26ba290c5ed0cd1146617890ea8a0f01ec3848e050e3912f63b88b3b1401124691b8518815702ac230445780f60bc48348f3e889b1cfc084442f80f60bc40c386e084b3096465d88cd092110a61da84bc839f0ecc2248441039e37aa1edc6ff015d075e03e85cb03ae00a21d0c73b21461c72166c1870c7237aa138c3790c3d090e3188dea848304945a44229801a063210ac5f50cf106ce11485e30d9e06cc1208b95042a230445f8ba9119e3a8a120c905120e2ea44698ea28453178c3678ab10f0e24144818ba9117e189422b8cf283671b3c0d98229172a085446188bf11f6233c3b2842f0e0508561208243022227d43678cf31742085447c8ba915b22dcc166874a842b1d9c3b280eb042a10a43f742299206241c55788bf11a61d946798703085216ec23f41b384821b3c445888f045221143c38aef0fc22b0448181b3155e) (q (ReplayFast.packedGroup 6 0x2c3c0fe8c2e87771e9c51d8a1883331ba43d8869f170a06643d39091068e1cd451d8cfe87470eec37f40418bea17cc338846908ce010464f439d98f20814641439b83fa2f121ccc48f14a90a5638e8f8b0529028e31c80a2872b1c747c580ba86f728ac2db43778e962394455869111d628a446988bf17f219fc78486590e0a13043fd842d084d0dbe694846a8113351475a808913f10d7e1448e9a862722cc4fa43059d72325476042158aca009c39b835f099e10e410a42bb8e3a2ad405d42b98bb61b8c36342a98f720652151c005165d0a7e14f8c5c854325c44bf803516190a5e2f88bc2824b04945d942958e3a133c26983af256d02ee38e80ba805b2be42ae802d2032214213dc85d052e0a5202acfb70e8e1eb433a8319095219d43398d2502b638441d6805509d105263a2875b0952246426a82bd029109be00b87450c6a225c1d983f505f212a41e590f30b9620da12dc761021a02043298460805b157401687730df108be03a84d3099e16dc03c83b50be23752108ccf3080e1004108422d9ee241ca0ccc36b06d200e4377869f045a28c423481990ced08b634f87350cea0666188877a832b1d1c3c68c50831f12fc878418b831637aa0c2c28916a505be31883b3091e05941fc8185002d059631883b3091e40bc0c78a9a82c74244648872309a1055e2788d56814706146f5407f807216c4271833d1a46134c26a860b106501a638590190e8a19043aa87c702ca1ad40ab9035225e0dc401c907d04f6080c0b186410e8a418c73781df0e4a0f9c1f683b709a9018e02f82a5006a1d143b0897512e200ec02490ad0c76260425480631cea1c2c03f80a30a6a1e940348d5d09a61f7c35a83b7254a3a341ef8ca52181018e01a8971009200ec25490ad00c5028e152803512e218ec05b828909521d843a290ad195a0b6c4c0897505f21c2c03f901901461ad40ab8357225e0dc45518039155e080c3b4832b02c74a24419847725ee138a0abc4a9045a134c26a8a6b088a15e40798a2281470a2401a8971054a25e405181b0816f12a41d981572041028e25489810e8a23cc5578a89154631bc63883570afe25cc53587de80d312a429a81630f49012601d803512e21d14024892b00d21ed47d7875912ee0b6c0b780a31dce22c442788db0b722562051c7450f6a1d6416d8faf12ee1ba43d38357095202b2034c049006a25c4254806380be260400e8959125600ec380803512e20a9403480a312ee1a0c19b806281471d1431782a080d324ac0cd82dd13021d144bc85c515aa15fc45d84e310b22c72031c2dd0bb6263a024c96f0076017c4ba863d1f4213e4489403b80be25d43b0897b0076260402b89730f4a01a44bb830517d6176c3468b5502e205a40b788f911f623cc1c9892b1096234c40e806312de11f426e8b7507320e5454b86d30da20122031c9730ec225d43d2803512e21d1462c8e7505b6244c14480631d0a363433484230fe101a6058803b1302017c4ba80a300d102c63a282db05ba235449540a380ae25cc4bd803512e20ecc4b7809712f21d243954097876a0eb41d984a900ae1d1405b85ed0e8211bc23a4069806a25c4254828900ae1d844ba87a5054a133c26a81570cd214f402e8449142e350438d866e807725ec3b0803512e2017c15287831cca1f1c25488b70c6e00744ac828900d2133c0ab85350076028a034c7611cca00d44b88745075a1944100806912e5020e5148ba9120e17a42a2405f871a260402d808312560b7402f870110ae25dc2ed8683066e263a02fc08312560b740cd8289071a260402d82a50e8a1d847328d43005e2ebc4ac835700be25cc03480b70bda025c38e85230402161c1d68569205e187c0fe81c30cea422406c4097840a31b45f9889881070a2402d838d13020a943a287610a9625ec732825f00ca0b7c4bc868100d225cc72c805f00ba0f5a034c9791a8625ec03486810a8a29e45e98463120501a62f1857f0b1a162c2f48bfd1752205c1e0862d094612944fc40658c6e02dc2f6806880bf1d142a98a05095610ac03a8c5b2405016e4b8803580ca065402f874510de1d1402f80d50f822cb4032805b0e7602c40418097006a16747ac837681631cec27284e30b323d62041c0d500be0e343e0805b0e7a1cec25d80a512e61d1459680650ec226046918199010600dc0198f59067a3be426f82c70bee15fc1958ed311e62a24058878b022f080c77040838f82045c243808283331f043a28b2d1a4622e40d3875914da1cf4052838d0572065c0c68327004608bc539836f1a721c3c243826701073d6401c86091ff9016e0cc806501aa017c3e0874511722cb412d848d090e00e4081805b115a09bc15180831a7a25dc3e7896e8547017c1c68981097602944b987c104b612340cc84870072040c3a2875500b609bc7a88aaf10aa167438b875905b614fc24e806512b2181c148837b05220b4c5518087096611bc273426f81aa017c3a287c1165a22e477e808300b612ec0528973093a25644bb85db1769016e06a805f071a12ec05289730a7e1d143e08b2d1172260447c89051ea23b4c0d8832b0446016c4ac860712ee4c6c19a8acd0d2e1b9441d425b8332035402f87c10e8a2cb4032811784b600d42ce85d5022e0aec936425b8072166452a419981aa017c3e08745097602944b9853f165a) (ReplayFast.packedGroup 6 0x12a48cb88370032134c26a8b1f024e406401687450ca227c453581af0a46163c81a82570c1e077c17c418b824e4064254802d0e8a2ba4272924908da003c95285b707a21c545c183b30c6a02ac86d818b00ae20443f4826f0d66028a0c5cde30a7a15e40e7831b0315049e2548127009a4bdc41b879c824f12a438d40cb9256032c4bc40c592de25d426e897a810b12a458f84d507720e0414e402d810a00b40864085810a25fc016c035005a25c2042c02d014a049c4c0808518f2011c0408745018a355448281bf0e820a1c052804712e20f244ba84eb102e25bc2ed82198c3a25da0dfc5d912860a240dbc3c9102d049e3d7856318fe30c469a40c58e8a15fc09380c51301049e01680a513fd031661087af18fe1ea2042c02d014a00342fa8205010a284c5008c6d115e03cc06281bf0f5e0dcc0db4085805a02941028973061a1de43d78981010a03762c18974810b00b40528973040a0c343bc87af1302383c1fd87450d6a320c018849b0bea02048928903107a145c05c87dd038d01fe26984d5075215e2034c47108ca173a016c069005a1d1425486b5024e01fc04280c903b902162548cc7004600943a285f3074a0eb41c18381053a4ba427284df108601e48648479012611c42d8407f824e1d1425486b500d200b403f8029163e021406e81dda03219b452440dd8e8a12a435a812700fe00a458f80690d9233742f983a9081e0a642f583cf142e4ba47be83c10072024c574857f186226043c389051752381a042c04d19ba17cc2078bb880ff049c3a284a90d6a00b40fe807f099e310c0ee873d20320e0c93a407f8e8a00b42548127008a0d140fe802700fe393c39e901924ea28243cc83890af2139426f860907c217043ac407f8e8a00b42548127008a0d1419f81fd004e1ad4034831519ba2c6403f80850af2149406e404583fa0c84192873d203249d450483890089049e3a284a90d6a01a4016865f0636198c3308e6f0a4630145248325024e00a45008ca51cf625fc10c82950bd613541e58e190566018c35b429589521d141d2838100b2137c28e853c843312a43a284cf18860e941c08e1900b2139426f80a1186246c2093c0231e060faa034c02d0e8a344c38e806903fa080c093897304321cf480c82950cfa0c6c0148cc7074a0eb41c084df053a01e46218c2f22020e4c4bf845111f227ac4bb431b8892337a14ac67313da103c6638028850b133c6648449087619ca10cc745005a344c03481fd19ba086423182950501086601682190646344c38e806903fa03fc014844509aa01a43a2802d1a2607f461782190e3a33744528284843301a43a2802d1a261c7466e81fd019201340148c750e8a00b4689852319ba01343454127840607f409388dd20d600e42348e8326660c7c7b14069805a344c3a2806900fe1cf4896901880ff3374901832880d300b4689874500d201fc0eeccdd009a0ca203fc07f005a344c38e873d203219ec1c184ce80ff01a401687451e060774014807f047228046528e7b06420c9439e8931043229ba03fcd13161e19d41a090910e7a17cc026828480d301fc03481dd889210ec33b4069805a01fc781806880ff00b4689845680d300b4689871d0e8a00a40348a492076310447b84d480d300b40148b9b1a261cf42f985ed19421a2c2bc838d01b900b63a2802d06360c7408f8cdd00d2480c026852301920dcc345807f08de28042b7912f0e3d01fe016831d00d21d1418d8cdd009a148c08f83730d160324901807f225e0e342bc840b20b619da03fc02d063a1d1418d8cdd00d21c74901804d0192047c1b9807f12fe2c6451a90b680ff329433b807f08362a1c21d84d680ff44bc2348a42805b00b4034c74509521ad2016c069005a1d1438e807f19ba17cc18c837106e619ec1c18389082a357466384d5216a13942418a350b6217040508e7e80ff40643a2871d14920774338832700fe2be484887750872357203fd0190e8a1c7452481dd0ce20c9c034802d00fe2fcc1b48d17203a300a0eec7450e3a292410081dd06d60da401c846b0f361d7c06787aa88d70774235856288df1ebc57c41dd88d61d1438e8a49203244bc03f89f3185e077401c8123205a4a945008e17062219da0eec25d1066284c33b407fa25e1d1438e8201203201a401680dd03ba0dc403f41dda0321c742db8463249214f4091835503b903764bf871d00be1adc06e904b08c6395449b446b86e20dca034c4a90e8a0a6466e86b5180a301c4529249024601a41b9846b03fa0c44777446b993e19dc82d834086e7149476240698ce2327c1a0843b0872135a016c057024e0dcc016825d193e0d042088eac805b1d1425586b5005a25fc093805706e63b14235853108320804231806900be037435b40698e8a12ac35a802d00ae01a4140446b80ae1d1425586b5005a154c8358d0d16f614bc68e851b15d2137c37f8e1100d301a417c8cac86ab03fc1aa44638e3a26c214fc5f5053d11861a0866488a331ec4ba4447851602fc40b885e885b0cb471683668857172c0e64427985e0a521bdc37b1885108e7228c2c839b135c0e683b50c2e356a200c69d0bda19d45ff86731ff243e2018c5f51f2d000656682910062000469943758b96183c1ba41758e7612041da817487eb01ec8ea43ed8bde170a1efcaf90ee20f7a1f3c77f07bf))) (q (ReplayFast.packedGroup 6 0xbd43a2875b007a1c4c00580e107de39dc162904709b1027e04b8107024d025e04b850712e2022c3a2843f012f002c4ac8981007a19340458745012e1dac73a89730b0633e44828903120e2ea441e88d3021a02044bd814f02a234c425184a5093a26144d3809f0d9e04dc4348909043a1a3c6af8007042e04b20a8cc8509d6176c4c4414f8e8a01ec748834f0aa21c7479f410d8e8a0bd401e8b34812f002c4ac8981007a0bd40458fab155a04343e3860712f6191c04b8291014a25cc2c18cf91206207c41e814f14020ef429b849d0a1e34c41fd85d9255e19cc33c8471186607940cb8b5f060d053e0118077154d052646f808a825b0df429c8512816302c45ed412b8cb6056432c4129807a23a2089d0ad00b1043601e8745010232b402c4109807a1d140278b34820f1ebc55640978ac22a42045c03d12e9020e01e800b09e50196486892c80b302044bf803512e200f402f8082807b043401a89710e8a00f43e0875905b6022a01ec03d00b204340058959071a26040848fe90c0e1d14254825f05be2a8c083866f155e1d84032824a80b31d14568911100b100f604b800b12b20e344c0803d0e9d042602c8097825a043421281be81171f0458587450a96215c82584a900162564086838d13020a441ae8aa302122abc29a856516e22a441a983c1001625641488977122624ac2ed819b12ce179a041c00b12b20f145488d9080bf017c031c38d00ae002c3a284a90106022c0278063050214f404b8085204a03f42668579123210ec67188a50be640aa04bc637012e0522031c04f0e8a097c159405f80be018c027892a821312a42698d5d14420a02031c063018b25fc3a4838d00ae25cc4bc897b0d020312031cc270c7a24aa02fc10900be15fc0cd838d00c62ba485a897f010e0f0408987490c562ea4468897b12ea25bc54b89788227066c005895905221d143da8faf164e34f41584109835a022a02fc1ad00be022e00587450952022c2f68129012e3edc66384d50c3e05445168cc3014d022e25480830e8a191c7da875b0566021417c82b51149020e1c6874516421ed43748fc708021e9c2548d1704ba095c5278b13198e329202fc05f12fe018e040874912f202040d687af116e191c3a28b270952066c0058959052245ac45d88590b8e0b5404381af1df630e202fc38d12ea017c0d6806312262a444a1405f8336015c4b9800b12b20264171805f12de00444bc80830336015c4b9800b12b2022c3a486cb0db63ebc3fc87fd107e25dc713882907ca22ac6c681671dcd022e1c6876100ae0a0429e819b035a25cc0058959052245ac45d87e510b206ec0dc82d5143609a40b0808706ae2ba40d7889d1a2e003433481a7041a112413383ed0de20a1a041c00b12b20a4411e86dd06b2345c4f382d880bf0a44095808b06b602fc16a88550225011e0a78192807f042401f402d8cae07b2005c00b12ee017c016800b008e02044bf8efd0b72260469e8a1d12f1017e0238081024d011e04184a9005a1d2402f815d12fe011c0bf8943047e24aa0bfc00b12ed0576105802d00be002c130805712e625d40ae89bf1382035449a415d805a002c69e808300be3bf4130805712e61d8410584a90e921d1463d88f9115a17f41c98d5d09aa14f40318287019e28d44a1805705323edc1f9815d02fd0a1e77e80c484c3002c85b420b801604b61c690b70219020e09680a512e6017c016897b010625fc01a899b125e03544cb408392e2017c0168047014a25cc24e83ff12f5017e10589430016020c027805f04c200b418b897312fe1d2477e874515a203120bfc32902fe3c1a130c20b0e8a3de44a1420b8106013c031897e80bf013c4bf8745071a152c02c83d300be082a096c05b0219020e4b880a512e600b40058d3d0e8a127401a897f021a020402387490106253c4da89c9051213bc42e891d119e39d45a580b189d62fa2041c03512fe043404187830f5e10b2041c035021a02944b9849d1302020c14480dd14f1020e01a897f008e250a005c00b014a25cc016874504c202c41c6810d130200d4437899b22d224bc4ce8cfd01062ec2058c12d0162002c1b342618016073a096c00b025a073e1ec8126825b295c058800b05f2011c093c05b12fd03564208bdd220902c606a800b025a02c43a2812712fe011c0e783ab2032098462d874103871bfc77d40d580161d1412f8fdb038625fc06a8970825b1d1412f838d10de116401e40b18162009409681cfa2ba1d1412f800b014a00b4040893312f5070e04080ed9aa203b2058c74504be04b40408047016225ec24d802d07fd04b64bf81278016016a058c74504be002c0408c5b016217bc37f8efb1aa21162058cab3008e029450b857d068a15d43bf400b805a1d142548127001a17bc1d68cc7039e141c12f8d6b0c6a18bc00d800b052a054c35d8ab30e821ebc3a9861f050e260405880b506e2070a058c02d1286003406c812d0386021c1ab8a33120a215405882d2852b141c0c5897e839f049c25483ad09aa331c2f78745180a3df2093c4a90e8a316c09341af89521d1447a418b80c6250a093c127203212a4016818b232e134c0d7802301fe08220d7c4a90316465c58f80291bee12a40c59197163e00a40d784d50dfe40643a281cf21021d1460f41cf809e25fc51b81bf80be250a0d7c18b0dfe) (q (ReplayFast.packedGroup 6 0x49e00591948227002c841410d8016445a084c00b1781041e00582fe8203002c3e140ff80161f2206ac00b1395031600582fc8177002c17d40b180162742056c00b0f8902ae00589d6814b002c3e5409f8016267a048c00b12a5022e005864a810b002c32140838016270a040c00b0c8901ae005864880bf05e495540578e3a003c05d890f09a90156005805700aa25f202bc69f170a1ec47b6805f0d3e0664374805701fe0d34118822b045a40ec2f98b4320d9017e34f87b103321ba477a877b1e2a39cc1dd843b204d015602a80570c9a1c04040897712fe1e9402f800b0bb6015c4b987831d0e0a245ef8bcf0e960ce419b869711ca23ac47187ed0fe221745148a03119236340cf886915ea116c64a86e680bf020402f806b0dd2015c4bf87a512860a640418bcf00c628e42768971007f00fc7ca4083928619f40188c7909da13dc27d897112de244c1ca85bd1091020602f897480d7015402f89770bb625644ba805705221d1c040885d11ca13b427b91a50e9625c4035896e810325d43d2897f09360f2427b84fb12de244c0358bdf065619bc67180e11e7e04747c9853d031901ae005917d023a28e2031c00b216225f202ac05500bf1ee448b405580fe17b4374869d0ce6017c02b874705da1ec402a806b00c600dc0198a870b560a1464640638dd21a7402f85ed0ce6018c3a380571a2e1eb40408a8713c502063a386e90f5a1a7402f85ed0ce61a1c031c747144a00c4101803918f2345c03140558d3a1ba42f6874705da1ec4339805f00ae02043d6910b00aa0dac018831d06220c6401c813918f23edc20a8467081613a42b9836f067a040202ac7470dd202043d6910b0d3a17b4339805f1dee186c30f863100aa4832040c69d0dd217b433980570b5a2a1c1e286310eb901fe005897c80d718c402b806b086e117c370841a80d71c94129822704fe00541fb83f9079a2a1a031c41508ce1bfc274405f8d3a203202dc3931f01016680c8792809f01ac9244049943e0bac54a403fa1ce11141fa8fa9200a0d04823403d801626044bd897d1cca2b9c85889df147200ee087842f177d00d6240877c801700fc01e800b12b200d40248d90806b00d401d81ce809300d401d80a512e600fc031803d00b625fc3d7836112f625c424e83fe806b00d403187450092016402786471f69013e02c8049009e00ec01a8148809f1ebc7164049801600ec0528973006a00fc7f4808b1302160c67c890502a206da01dc035007e250c01e800b12b2017c024897f009e364201ac081125600fc4a182dd00c625ec01a84a9007625fc0558977015a16ec11f4035810201fc02b803f128625c41e4892b006a25fc3d78e01010625dc33e872e8103018c03f8783065a00fc4bf803b128501fe01f803d001625646c8807f00c600f432087cc80ff002c01e803f12b23644563807f04320a8203fc063001600fc4bd89810c0e3fa404580a512e6160c4b886cf0bb612747f640659a6e04b2031c08100b325fc0c5803f8e8a019417a803f1a8e136c02c403f80ca00fc03185610219018e3a28065007e0bd444b8b2d00c634f4045800b12b202944b98971006a12744bf87af1302160c698403f80ca3eac03f803f014a018c4bd800b12b202144c283fc810b00fc65b808a80ff18dc4bd808b010a11f4031803f014a25cc03f8749001625640488981016223fa048c10700c90216045806300ca25ec01f80a512e601fc083803f014a26140318d3d12e600f4005895913022944698407f8e9225fc522803509ba260a01fc06505ea00f43a287130eb601ec63e801b03a60d3c0a7803f05921c747868c6900fd0196031808500ca0bcc04f80d50122013c06240ed97d2263206ac1090291027e1c38064812f015c4b94065810a01640328063007a002c4ac80970f8e2c2c16d879e812f01944bf8035010a017c4b84065810a022c032805f11bd01960058959052212e4031808501021d2404589810c0e2ebc0cd806481230524042cc23010a0244040826f024d024600b808500c6024412d80ec8123022c4bf809100ae25cc4bd892b01aa25e2048c03d0fd20242042c097010a25ca04bc063007a002c4ac874500ae054c4c08ad1195a0b6c303829112f21b649378bae810b1d14568892b0336002c4ac829100c6025c303897712f242b43a4897b1eee021433f88b50946129440f88bf1e6a292c203850d0606436204bc4b90016256427f80630252044c1f4406380c625c404b8dc9011502164bb8d2b1255018e031874515a2025c00589590952027c25c808f010a044c4c0860702523d8c67180bb114a41ac26a86a31fd605644828855026d056631d800b12b233e44fe857f0d92078485a41378522286c49541298016181c4c08959052212e404589730b0633e4580892a813f18d466740858e8a025c0318085011f3c3461983cb048229ba042c0630e8a12a46718395007a337445284d5010a027c29e891500ae023c094409f8016411477740858016256404b874500c62b4425c87770f5e04da031c0970e8a018c040804f0952081c6718647010a1d6c15a800e80c7027c005895916160b6c179806300b204de25a8980813f00f403187c7013e042402c409f85e6016204bc03d00161d1417a8097013e1c4c3ad807b0a0e1d643d7810d0036074c1a782c90e3a2b1451f410d80f6) (ReplayFast.packedGroup 6 0x427a1aacf9507890b0e03d886284e3302c70b41759ce60d0c37a86b9076a05d413884d6856f136426983851e0104d616382c302f2041a034c2b706f212a426782bb1bf217d433986fd211204d40344199a1ce37e41dc838125de06621a9ccdd114a0b1a0a3c69f0d361ddc3ba8c2f053209340898147029d0d3e4de8be68693033c3b78a351a2e425a0e6c3491ce5032e3be84a90e8e0e54065810719a5032e87280ca837f120437a8a75039a10ac0df807d1566356c3bf83b504e1009635784810dea356c0e6842b0efe009401382bf1a0d0d260c583c4866f41f4836432d8efa09de57580fe842f1efc10b42418482036210cc2bb005107ce03190050345076e1a4851883b3057403f41a3947201fa076c98901da3f520bbc9b50d1226ca084c977033a17f2065c4a90e8e062c04780a71ce6060c16380818102068a053c6c1065902062cd80cf031612543a384a9014e020408483f102ee250c065807e82ef003c7398cd2814f062c3a38177014e39cc0c1808f07e20f2c66b81d90581068e011818b0f66033c3d884950e8e12a427181a302ee04746538b451645068e03f87b10e8e12a427184df0796465c0c581a3186639cc0be81128347032c4a1417780461d1c25481f3014e138c0859197002a06940508177034609dc0ed41f38796086400a8cd681973484472897b1156032a053cd170e8e12a413b833703e6029a19bc7470952345c3cd87972022029e0538b80865b00a461784d301f61dfa192c5af1a2e033c9778c31118e109a11cc7790efa08e414a8a59050d09161228294863f1cf42fa85f30f6d0c7611e8678863314fc3064317819a0c5c6808284862f08fc2f98672862b12746048622862321a418885e50fa90c4643486270c4a06841e1430d8dae1e1c5f1878885fb4ba470780390462098414a42d3848a0b4c70782fc861719cc620823d00510c268808db4860f17f430185e1043e0742181c44309250bfe01480cd050d0bf605f823105f7091412f8294855f08f414a42978496089c6f14143895e050c14b8dff0c72069c2f7919709c615fc15683b31aba14d41578dc30f0e240c5578bf0855f0ab40a182971bfe18e40d385ef232e0edc1e0804d0766091c2e5873d1aba01740ea82fb055e2a844c042af8c72260404b89430592009c2248bf300c608243108fe902c20abc1eb884d139a274c5148bcc85f70ab414b8dff0c72069c2f785cb009a1cf402e83b31aba19f403f80a30c420d540b0800b128608247f48a9285c744041e8849300722ecc2734221850a0a1a0e4c02700460b120ddc3d1160e0fb426a81891ef902fe129825b0051004600882e3037502f611081c9017a162c34287f9104102f61848307017e02f432781e90fda1e3c2c587f885f3439c1d68f0d0952439c79f84450592494c0798181009d0bd616182c7030e041a150c6330491099e0028ff6849317c462a402d849200b212cc633030e2c6c1ba862083ff12a41d98d5d0506331c24083f3004e0b220afc3b522f218540c4825882ab01ec7db83751bf9046e3a3811b17ce053439d84e082371c243a380970f36345c2d682a1023607fc0af411b98f230045b58b9b249203240148fd312b9010e7988c3700860534012811a829b31e41d184e281e306543a3809720ae05546028c79029a0a0c318870d1f7a03c4512802500120ca2023cc9f1066011a120c033008e2c0a0f5c267048200e2096c5dd03d605a40cf87fe80cb20f445f812d0a1a1424032412d907a207c185865503d604b2090c12101b50bce26982ed844e0bcc17684ce85e70a5491a829c85db367461a92d5050d0bae6c687f080cb197428781eb094601920cec97b0b4225e20b6c747095205b20b7c3c710f621fc3e8819d100505b6067818b0d6a28d484884270d5a0f9a0b2c16502da1d420b2c16f02ca1acc12142e198f20e7451a8c6c8403137c100807507120b4c817427b91ca09ec47142df8c32187c31c888685bb0a2c67d42d98266096c2e74275844e092c14a40c3818609d2037c4a900dd086e3a3821a85ab009c3c241cd8dea07320d9c68103650b4e011891a859313fc2bc42c589fe15ea004c4ff0011036627f80d8856b13fc2b942b389fe107a158c4ff08350a8627f842081b713fc06d429d8a6225ca14ac52b12e50a1e2968972850b480c4b942818ab625ca13fc55f12e509be2938972818f031c4b940cd819a25ca069c0d312e509a62ae897284cf169c4b942618b2e25ca12fc59312e509762c8897284b715644b942578aae25ca129c55512e5092e2a98972848b105c4b942418b4625ca11fc41912e508f62088972846347044b9422d896225ca113c4ab12e502ce17880b2843b0b841af421b8e7e11d2047c0e1011d08662568a62842f00944ca420d8c0a1262105c7bf0ead081e2b58794809f31e402740d78c66035a0e6c48103990786219824483a71c7449b41cf8882228a0dfc3430b6906e6013858e836f16b426241af8be60f3a038c5ed00e1069e2549020834b12a442441998e8e11e2097c5f1025d064e8ac80aa831715bc485415f8be2057a06accf701a905fe72480d482cf3334041415d93f625ba0acc53312e5054e6f6894a82a31ac41d984af0811013e37f804e8017002c8be414f80164bea0a4c00b0bbd04e6005821a80e7002c039413780160692094c00b2375)))) (q (q (ReplayFast.packedGroup 6 0xd63a38af90d6a12f41bd8c2f0ae215bc3ba81fd008a021451a81af03a500ce4c084a900fe00940058ad7003200cc01a80dd19f100d601a8025001600cc56b8e96806b023c1348d5d074a134c01980350316009400c8287017245c402689dd018e17d40fd81991fd2181c81d832b0d9225646b389fc806712a44c0807f0066241456c80251fe500ce01980c10b06023c0c5909100320094552878706ae1b243a683df018a012a060c01912e900ce0478019004a09a406080c51aba00cc26940c595ba134c8488079033103061348af901fe1a7c3bf80692121023e00c81d880eb17cc207867280d308f414e8037862e034c83e401980321ecc017c4a90e8e166c1a740198ace006401780370f7e123c2eb813315d61de201bc02f003201a401b807e80d3159c6218d5d074a16dc03c818b005212a40348a010bea07ec33c867519020ac412e8287211245c2034caf915ba12f4849402f805e01fc00c8567004a12a46218d5d00f200dc70b8a0100d22e441a6822b010a01d42f6867919020ac4249825d0b9e33bc14340859bf23d0433c4037930200dc30380250103002c53e40378ace00646ae83930952009400580370e9623944558d3d021101be12e82271c260a52034c5671c2e4244254837b040a085435a4037899e08bc1da8611212500662b38019006e1efc2478d390bae03dc060403780fe006401285671c82386403480370996241425b4069804a36146ae83a50726062c254800b0d7a01a43038a7c80d3424480c80a71cce1dfa025cc43006f386401b80fb068a3ecc21340379c2e22bc0118426806738640394019803200be254820a803301fc2b38033006e12a472084cf003232442f686a500ea0ed407d8029045619e464082b08033017400c8025018a46944718a89005e0cac07d8fb320c6021412a89430512125a017c0250952133c1c98019018a1d8470b877f1e0200341c0819100de1ce40428255128626046aa802f0afe456c27382e9067900de012800b0ace00dc2548e4100ba133c1da804b065642447f48607234a37cc471917712ad012e01b80251c82386402586070a0228cc4c0404b8ace12a426783b500ea21b480c912f10660b8a01bc0250016159c2548e4100ba133c01b8393021a1dfc19582891be500de62682788067009411385671c82097470c8286805b00b45254025804a39cc2b78f9500660734012403380660094739856f06961ecc6dc86ea80670094739818b078a0094739818b004a00cc47e8e730d5615bc0ba834b068601a47204033804a39cc0c58033078900d611382f2806700947398217004a0d0c3038e730ade05d469e84a9099e0e4c4c08a33120a22b40844025806600943bb803700f6020404b8035185e15bc025877109aa0e940db81a505624bba040c03700660384012807b058e1ddc01a856704d230bc2b8856f009603fc0be84d504660e9437f92490242036c27381150e5100de01a8481185e00cc0408025006a1ddc3b8869b0066003c2f980370e8e023c7db4037804a00d43bb848104d2159c03f81f301fe051c303874b11c62a244ba8aa5235100d613880258066009487281bf006a01ec0708f93006e30bc025817d09aa0e942fb8fb6806f038403d82c30efe0b543604035806a00940df90e50066076c01b4081829e1ce4047403781021dfc01b84d681031cfc09a871c806f0ebc1d281770d8100d60128f57037e439404b803307a601fc0f982a5097600d429a8c2f0ade012c1078d3d019e1d1c0408495011e1d041a790ab0afe19f411b811305821d2c0d6838b11ca003c455883d0276059c2ff85fd02e6209443a839f0a1e129425187d8806b00940df80cb00650096019803500f6038401b83f51f2600940cb816101da09a402584d5072607bc4ba89811a7a2a9457f897683df0d5c633860681db3e5401ac033006a00dc01280ed03b730bc02584d5074a05de786814e81db00d46214073853a367414340378ace03b41ca84d309b242641d790a5171500d601a807304d201fc0f991ab15ae00da039c03500fa01fc0f9817705da1d2c4718a8900e600de01b897483331df413b877e806b01f4019818b0052159c6ae8395074a3c3401a81990b9207cc03f803301da159c6ae83930d7a181c2808a32833307e44fb8b03001100d62b38d5d031600a4254825d05da27dc14a8d2311de30d2012c035004a03fa0bbc32d1f3903b637a8b56806700cc617856f090203b43568177033207ba0bbc033185e03b435687770902012c2b7857104d2159c07f81ef00f6076c00d823321ce3d046fc83b9217605dc7c980930e722572119c299194207f40dc8b03225e0364158833682ef17cc83e8cff2076105495c40ed806612042b3807f03e608cc87281ef21ce0e4c0bb874b11ca22ac27b80ec83570a3c0d54233806612042b78571185e09a42b3807f03e607bc03d90e7077208cc4ba874b0c0e238c5448aa5130108ce14c9179048206e20f7c0330ace0f120a7c2c702fa0b1c0c1814e806700cc70b807d0efe324415b403380663d5c1aa41ab82ee26d44c389b7179a0f540f740378b061d32019c07f03e612a41aa85c9099e0e4c1ac86bd00fe3e541ac84a9099e390403e85c9003207cc3bf831b1e02029c0068381046e08cc0378739022602140ef81ab263a00dc019857f060642521acce4100fa) (q (ReplayFast.packedGroup 6 0xde0668ca5006d00960128976818b08b412e848f0b9e304414340b9801247a2012c9430172009400585db0e9623944558aaf04260b5c3f38c870fda365460740c191661b1a012c00913b6176c00580990e96239447588e3042628a45448a030dc60a2442e84a11b8a22cc01240b99286002c05c93470e96239447588e3155e28a45448a030fce321c05ec8b3057102e60048d3e814f130c2fe408d86621b14821401d852a08fc00e40818c32346c3104071845a07ac032406d847e0562032c245050e034c01c4059845a0a541438e11250101464a882891a4d009640589f5011a0612004c00900fd00666048ee310b9002600c80250f66025c00487470b3642cc4808fc7069e0dcc63c8119040e01b400685d105622f1429792c8801300943d980090e8e166c8598901090a01441a78fc306da3f8463c811909ce00342ea848f07a1002601287b3012e3c6c3a3859b21662404029904f069e28d463c84650f22239c2d48133178a14bc00489f680a72d145124033925e45a40298aba805b4b14475402580fe009400cc01904e5009603f8025005a020402c90a50d3e1efc78d85ed14f61de40198b9100ca2f1202cc025010200b4852800b0d3e1efc00c897112ee250c24e85db051213c442e896f10a6123c78d8607143624ac31f891f21822f148808f1080671efc7b680e500d900b64c0802500660164040802d0c0e1efc00c897112f2256424e90a51a2a0a4417286d90bc62364068894306561ccc40b8b611206211c6be8447055604f440d88c1034202f40954033804a020401680190066002c69e807081031efc12b822d04ba08e2038c74b0c0e23944718a8924ae4c6c24e810517d9019611a8c810cf2291c1584059a14a002a026c57f0e9901160698261050d00ce8528024805b3c6c012c07f0066181c0268fe9004a40e40169269127d00b60058ae6804b01340058033005a009402285ed0d4a006431c8249018213441bf861906562e443ba837902c20e9c6ea80f700b2049c67a874b11c63bc4544826b12ad016600a83da809b00b40128033008a181c038863903462604573897a808b00cc303804d008a02044c0404d8c0e26040d18a7c808b00b401280330c0e00640878063008a29f44d189cf12da127414889ee808b061c08786390032095c116825d050e08e461980ef10fa0bd2019c025005a019435285ed014e00cc8448373009a016435280b9192231b45e2856d18f2328439c8044817317b48488347076215f400481c680cb00b401280b9001601940d140b9930202e401683d30032370c4bd897112f2250c57385e30e960a241b288e511d6238c4f78ed714522a2424f86e302de1892060c77f0e46186a05cc02d004a019405c89cf127e1d0c8b140b99b8625e48b1892a80cb0a641a180190c72043c0c382f501de2b0c64f8833225e2b3c4358e030072077c09184e707c604bc71c8620809b17b435286391422058a019c5ed0d4a2ce433a8bc505be0514648402580fe00b40128065130225dc005801912e20b6c0318a3916c628046a1804d0066176c24e89591a5e4c6a019c29906863e7401982c080cb25dc4c0801912e200943a588e3151223ac51488e512f609944fe895900ca12743c485db059e2bca019c183178900960168019004a01fc4c0897707a616cc4b88dc312f225ec0ce8959263624144818907115a2b6445f88d316ce2e243a5841d14961c0c382844f03d2079c23f81b5089500964c0819d003202e4180897b00fe00cc4bc8d3d12ee370c005894306ee1d2c24e8024817306746e1897b00fe34f44bc897706860a6405c8e3f120a22b456c85ff0e9605848c640b986860a641ab8c6703ca2e8446088ad15b2297c3a5816113c1009647288eb11c622ac45f845511a62a2437b8024806700cc4cd40a785320d0c7ce839b0845013612b804d047a356a047c187011501662f686a505a6095c02c82fd047a4242032c25d04ae08b40268287047a03348488e1680b3095c3bf402d805a01fa026c25d04ae00d6116829480672f6c4cc89470bba002c3a58b8f11ca23ac471817102d222fc4698a89004900b652e801912e100965ca8e3f0d9a114c088802c803b08c4110401980fe00cc012800b128600641d9874b003a38340b088e515e20134584401d804a002c019801d003200d44bd874b11d628a44bc8143221d006600c815c809b01746ff403596b2229c3578c2f046a090a00ec025003200cc4a18981009a256400e8035055a25ba026c01912ea00cc35d80ff0d5e00d44b786b11be100d600c89fa806701fc4bb80250032002c01a803312ea1d2c475874714520164661804d1ad901660128019001600cc4a180351fd21d2c47288ab15e241bc4758a2911a625642ed885d012e302445f883d103e23b44ba84bb12f204b41a880590f622d3c195808f0b021b6c203868500c9023e2528d5f21b101664bc85db12f635b40ce810907a60842026c4a9012e062c067804d0562109c356832525de2f9c7fe8038809b033c04b818b05621d1c25485f50e82056c10d867b07822e5a01ac4a90069012e37f8be6806b01fc0198747006a062c0679091146a012c57c816d0d6a1e5c2928c0307960162025c18b2122033c3a39087012e029c159834920320e941e585ea806b009400c800b0066421c3a588eb14520f1401a8d6d0355) (ReplayFast.packedGroup 6 0xc3438340098016002200dcaaf1c5e324c15c400980fe00240634011891e0e6453b811920c1002600480110f72065404640118022006c871404d8a76265a00dc0110012025c093801b002e00ae1e286311bfe0ecc6c280fd07f2122c090401b80220f140938633016d0046063827300360264004894300aa025c09384bb0022035469088e5155e2bc422889690512169446c88071b1a2e4c146892a802318c4008401b824e006c069804f02a2030200dc273024e18cc004874700aa12a40a88129076a0eb4097802300f231a4621853501e61aa480c8c5b041100461d98128801301fc4c0801100122efa008c943009a019c00480650e0200ac06380bb0e96238c54488c50e96238c5018a8911d61f8c00d810312de24ac0b5819b19da373c7c48011010e2524489402b809a0024093802b01050026063804d024e0594318848f00ce01942ce80ff12e213d448981310126173c273800900da00541f18eb3010101b62448ea5015d019e4c0806d00ce0244026812701062efc254813f013e00b6495802d12f1027e2f6907d188101b6033804d00da020e71b891280db049c5df802b8c6612a401581290aca15a41d6812e80cf250c026812700ce44640b2897080cf031c093804d00ca019c0b289710e9623944758aaf14523d44495867d15aa25e42f6808320fa1032033c1650c62123c46583cd0072027c0638971093a25e42f1828900ce205c3998319120a216403683dc813f1a748604091813e01fa041c6311629019603f89811286031c3a58083012225c44718a890e9a23945578c87140623ac514897923e60a2410e854d1c4223646cc80650fd90246048804d024e1a7401b85ed04ba08b414381590a6a096c05f823f061607f480c86c908460ca419583571ef6031a048c981009a027c0488959015616cc002890310a60a2c1ae830504cd027e063808d811a250a041c04d024e092c0b282271886097402c809f052a028c09f8e111bb6020c27340598496097402c402b80560a8430940a38d7e03d480a409f84960974113861300b101b610e88b30dbe14143fc404d80fe013413940659b2a067c56f404f89da036a026c07f130225d40278d9112b2049c3a584a9015a238c54480651ada12a41d986311bfe04a482a8cc702160134271406588021b2437687870f1215fc2c1835700ca01a401b8f2900da0772039c27f005100b6016874a809f02b409380a302a6049c05680a3009e0304069404f824e02b40519211024e02b405182a312b204ac4ba80a3076a0eb404f84a9009e19f435f80730b06432c481874c809f028c1da83ad203218cc1248cbb04fa00a4064804f0789027e80c84a90c6617b434e809f01ae092483e80c9254a104a051c633076636140ea86bf014637ac0148601039619aa060c4f7018101ce066827f00e504be31986bf01ae09240e1412d8a6a3aca095c633078a04a62548247198e07da07dc7471f8e158c51a8c3101f5049e012807e801300240e4412380120be2090c0090591045e00482c4822b002415a410d8012064a01ec009007904260048148820b00242bb41018012206207fc009127503ee004813681ef002438c40ed8012402a072c009020102b600480ac8157002405540a58012029206ec0091245036e00489a081a700244dd40c18012264205ec0091279014600489c518f626ca012c02512ed00be3a58aef179e23942818224804b00244bf802f01ba1d2c47280bd1286025c01284bb01b6014406989b680a319344a180970e96239455789690bb622ac068800511c6280c4758a2901821fc43fa883900a21cc46c68169033e21a4168814b04a207c206ec009017a01544a18097005e009425d874b11ca25fc06dcaaf1dfa31ec3d089b4817b00bc4c08943001225fc05e874b11ca2abc64c8974817b1d2c4728aaf0bb622ac06888e314062a244758a290179030634b8549179d01a614086a100d100be01284bb0b66250c01780c101a625ea060c009004a03044a1802f0e96238c50188eb1452166c2548aa11806021c1e08af702720d5c5ad405180a21a34153402f81821ee40178024818300242d980250976031c06086b701a6447c4ea40d38bb61d2c4728aaf0fce22ac3468be1054e2b2c3b3843102d203ac17584348183031c01289810e96238c54488e50b6612ec06082270496250c00287a112b225e40228037050e0a742bf825f047e1e2c01c9019022d03063a588e3151223ac51485db0dc623944558aaf01a2280c4a189690181034634c8767043e17fa067c74b11c62a244758a2911ca033c19a8a7e819f2abc19985db0dc61b1c05cc35d1dd102c63498541179d027e3908ff90ce5027613f80708107027484e4025801200940678083025202c400480ab013e025c2ed868d0122002405c80aa8033127400c40cf92e225dc01280cb1286002c3a588e3012e12742ed8ba48197002485c4025804a01fa05cc28906310096139802500fd019e19c854f00ce3502046c2a312b10096012897080930ce46fa8bde804b0024012809700aa34f402489c51dfa11cc18c4049804a015469e8097093a1ee44a1804901723bf40ca800b1fd225645bc8331098e0b72024c009004a01540638efd012e14fc2478d3d093a1ee44a184f50b36065478885d503922d040468131141a4984024408d811a2442063c00912fd))) (q (q (ReplayFast.packedGroup 6 0x23944558aaf00461da40d8832b006e00ec4198c9f0462020a011c005053214d4011803700760172011c9771dfa34f40538970801b021c6468061010e0034002807b0002310c8738445024245e41dc8023045100360438c8d000a018404380ad00f6001411380010532134c26a827f05020ee48bc8029001a2bec7f5806b1975021e030808704e628e4000874b11ca2abc002807b1886439c29a83af03620d040909179004603cc457818c810f0004139806d800a01ec1138f3f09aa09fc14083a5005245e40be828503710186030806d000a000414c80e9177d01b600280010532018407480b280c30184646800500020a6401f4067800a0a641268037007602fc02ec231053a01b411e845c806b097401a403b800a00dc10288af0bea0d04350831c8003000401d8062807b024c871403b800228e4002803b000228e401e8bbf000a00f40ec807b089a03a402e90c909a6135478687990a310176002803d018e3bf40ec897900f6113486484d309aa146429a839306561db447c88ad19d625da01ec0c7007a025c043897b12ee1a34030806700ba23cc4b8849d12b2176c1488ba280cf019c002406180c20012043c005007a021c030c11d04e500f63038061007902de05b808e818312a45db40b7816e174c177832e817b04044c940bb89ea03da05cc2e7020902de05e82ef01b901863038981000202dc51c8063018e01840318a39177e02ce00288cb0c7e02ca030c00501d21134217807b1f2a439c39c8f0d05ee0e0426f827d0a3215fc2ce85c10b7e018453340b784e600140008063147204740ec403f807e0012047c93f05de249202ec0ff0ec9013629f8763243100866e5868102fd004e0028227151a075c03984d6802314fc0264001818e000452e80b712e1000600280b9011e0f4c00885f9016e000404b87470b3630cc4bd874b11ca224c55789591c5625c429f85291da6004c187832b00422c641488a5b10ee017418a40b9816e0044000808d012d02de0478011000202dc05c874b11ca2abc05d80050e8e2a842548b9f176e009c10680c1061e14d40928108818300143a3882e8177001405b842f00221d2c4728aaf011e3e5403c8535061d02e605b8011011e000404b83b301721d2c4728aaf018202ec4ac40c1800a14d48178a8d061d02ee00283b31bc6136424d83a100fa19f473d8bcf12f2150c36585e304f502e6008897a816f00443a588e5155e379c29a8977016225ec3468f8d038102c67ca8004815f35bc3a5408f815e0434057897521c602bc1e2808f0e9623940028001012e2abc63d867d059a07fa057c0c70002023c0578c8d000a048c04b40af811e027e1398099800a0ecc03d883709b21c741d0852f0535023e0088001012e1d2c4728aaf0112379a046c74b11ca2abc4908de6810f001417887b9091e18fc46580150e5a0fe41c081e3198a25ac4a24011818e0014047808d00021d1c04387b90b36004404c84a917fa2e7c50686bf03762eda04cc001011e024c043c08f011a0f14318808721c5023e04c809f0002023c5df40ab82463232051d0f50009027e002808d000218c4087809902ca123c3dc80970b3616a487b81cf01f2045a04cc08d000a000404b812304e5024e41580118b361ee4008408d811a000402a8efd012e03fc5e7408d800201544f4808c811f00143dc87470b36439c3338bfc811b000404b8efd179e022629d8974800302244c080050c0e00044ac829124d224ac58b83be8113181c01e4079800a12a45cf8521011201e40454089800a0ed401385ed0d4e02241d0809a81130014416808f0c3d021e00281a70b9637fa03cc0050766361403c8dfe80b3009402c83c4804b00141d98d851bfe009403cc12d03ad019e07080e880370e54002400192ee260406389590e96239447588e3155e28a45448a030666000400d835d05222a245018ce91d362b3475c8dcc80c319f477e907d0e4d0126002818302f240bc10c40018172033c462902305220d747df800118120222012c2811215006614081eb00cd002e1528005800a01fa004c1b70611001600580250bf201e44a180970012031c4bd874b051202c4472804911262abc71487f110e600144b880ff003213c40308314800b031c004897b00161d2c47288bf00f2250c00288eb14522abc71482890092025c05887ed106202344bc8959010e0092046c6cb0d022e841a8886903d9021e3a384a9010e166c10040878012020605280fa80f301fc4c0808d0b66250c06380870126002c4b880790101021e00580c712860094046800901ca25ec6a18aef010e15fc1258297200e09d2046c07f018e00244c0800b128625ec3a588e511c62abc5448e291aaa25d464c85890dae0232049c00912f50246116825d017e019c17f408785121d2c02488e511c62abc5448a031c521b5c459808680f31d2c36a88e511c62abc5448a0300f21b5c189408d9d4227d471887ee810f1b54058883a80cb13d406d40038e96238c5448ced0ff2222c41f89f510c21ff44758a2910d2363405888d311ca20f40d980650186150c3838bdf08fe038c188851500061012041c06d03fa02fa040cae70d9e2bbc088874b11ca2abc71488e3151223ac51488d30a52321c1b18dcd17aa019203cce290a52321c3f740658d9e1b5c032406d808a0bec01c4067845a0aba032c7ef0fa6) (ReplayFast.packedGroup 6 0x1d9c07588ab095212ec0d6801d0a82002a00ecaaf0ece0cac29a8001035a0244038801f1066080c2ec89630cf6017c137801c801312a40068007001234f44bb806300432f3c3a5853511ca016c267401f955e1d9c07588ab0bfe034421880db0fb6129c0a0885c801300340d68007000200248d2806311ca22ac557876712ee2f3c2a185410a6a12a4005c50b001500367eb8efd001a0004003809109523edc3a385f30222005417b8aa11a46035200ac055010100364bd800d001f001c031400d801a000477e80c300023bf4254874b11c62a244758a2911ca19f400380911302244c4bb88c50d32176c00a86c701be150c0148bdf065613ec4ba82f700920254000809100da048439a8423040a003c1d4840f00ea2f1c1c840158b1a0d943c5400d9dfa25ec1138001000e024403380c300d200dc0538029064601f413f8bee8013089c04880c300d200dc053802910660272003c0c7000200340118007002a01ac00f8a39179e1d2c29a88e5155e1d9c19589210122025c12e822d001200d414380e50ba210f40668101005202a40308092803f0004011800700d6043c5df4015802a0004011800700d60034010808b01ce31e400f810b0b36012a00fc0010046001c03581c5003d00860008023000e01ac006867d0012005407f8a3917be0cac04883d3003e1d1c2cd824f125205340d4873b01fa0174093895b00ee43ea00fc001001a008c003867d001201ac00a8a390e9625c400f8980802b00040068023000e19f403580910086015c0878101022a02c430f83ab241a03d470780208013024404b825d01ca002412980bf014e04040308491015a30b4050810303f2139c30f838101e90026116825d012200d414380450ba21734066843708be029c0808029007202a403081f501b208ea003c03b177e00fc01d800d001203fc3b288f912e2127427888ad11f6234c5d48bcf12f6008c00a859b0e8e053409d89770bb63f542608e85072e0a4c16580071c7618a200ac00d01950026006803f0076008c00080910cfa06742cf853f0062005451c8bdf0656010436187470b360b841278008802b00ec0068031033a19f40118001008e166c00a4031801a372c3468e4c802b1d1c0218015029a00c43798525146a02d40e34047801a1b0c020c00d223d00fe0068097019500ee011800d0002024403d80e90076310c6fe84a905ee14d42b2808701ae02b40cb803f033a03540598085023e0dcc1d286750cee1cd402082b0807f28e45e7402d850209fc05680610051008e1398023001a0004084807b013204646218dfd1472022c13f8535022e2f3c33e80f0804709cc00680a50002008c0ce80fb216d0036000800d055200fc0698001012200b40068123009d00fe0068001055200fa005c00b060d00160238004824f0a0c002412584b20012091c155000904861a98004823b0c7c002411b85ea001208cc1230009017e02f8004822f0dd40024115831e0012020c0410009044e15d8004821f043c0024111914a0012085c709000904262178004820712fc0024101986e0012074c0e9000903f652d800481f3172c00240f7980a0012007c00f000903d65b5800481e72e7c00240f1905a0012073cd4b0009038e64f800481c3118400240db8016074206ccfeb0009035e48a800481ab06e400240cf8016219a064c47b0009030e126800481672e6c00240b19f4e0012056d179000902ae0898004814f0d0400240a39e66001204fcbd9000901f603e800480f701ec002407780ee001204ac2c10009024e163800481230a640024087867e0012041c2bf000901b615e800480c30624002405d8302001202bc1870009010e1788004807f00140068097000200b414c81550022017451c8bcf17be19f4195800500020a64016805d001a0154078809702aa045438481950e8e323431880430236028414d86fe805b000400682a9018e003402a8efd04e6008e002807b00020a6401f8c43147229c2006c0c700020034011802d1326015c278806b1345015e0119211005b001401680010532003402e806100d628e44b884f100ad01ae002807b21ce12a409f83b51bed01860168023001a02ac002402d800a00040118299001a017451c874b11c62a24030803b005a1e24364806b02ae33f2035c5ed18820242016ca3900020d5c0168005053200dc727809080c3003401180ad191a0014000829900ba01ec8738f9502be09fc35f405d800a0bc40c3818f0145008e4c08005001a043c51c802301320f4c4b880578e96007e00588e5155e3d447698223093a14fc44988e3151220f456c80010602017404a8ced118a007c2c689f510ca0cea011c02300020034002848f0c62097411682d912521cd466d91650051008e04f800d818e00340118bbe801b0014030802314721d2c4728aaf001a000403d80b1000a0a6429a902f03620cfc48a8feb03fa06f4616842300ae0e3c136403b800a092c1138f3e80470184011803b13020f4c51c874b01fe23944718ad9179e2a244bb8a3917be20f4449869700bb002c1118001060225c4433849d19da231404a80e701c61634264851503c227d201dc00500c2008c006807b000a28e400082990e9623945578c430a6a40bc2b4856503620cfc0fe8321185a2c0c193912f04da03641584023801a0184000806d000a28e400082990e96)) (q (ReplayFast.packedGroup 5 0x21c003801b021900260008003012e001400380910012002c00691a511ca2abc007832b023603bc04f836b146a0cf487188ef1055003e3b4804d0ecd00360038003001200f2005c0090002000c0028007012217b4005811b01de22bc3a38c7901ed002e0018007234a23945578009012e0cac76989708013001c0318001000600140488fb70952045c07c84d70f02046a001c0c7001e002c00180090e9623ac51488d311ca22fc5578001060247ec4e789d50e862f3c3b38a0b174233cc34a84028017000c0048979036625ea001c98100160034004897b0e96238c5448d550b1616342c188eb11a6239455780051a8625d434a8003035a01e2006c00d12e200142f680070002024400882030026029c08d8e4500fa39ea009c5ed0d4e0c72008c00100e214d45e7867d000a001c0128019005a361c00940098012003625d800a80130014003800112e200340088017020e0054004801b895203cc0604015804e01840514011800a001c02c400d80ae18cc09284290d7e01f40564009800e00aa002c0c7001a025c00480070002024400280111dfa34f468780af0e962f3c19588e50a7e22ac01980ab02c217fc4bb4011800a003404b8009000e0044687808c802300240068001000e02447db80150be617d455081070191001600680970012001c00080551dfa343c5e7800505520042002c00d00aa3bf400480070002343c3a588e5155e1d9c19588ab012e34f404880ab02c200142ff8d2315420142006c00900020c040068efd1a7a006c00e801f015e2f3c3a580eb11ca22ac55780d10862033a00fc007016d006e005800d1a7a3bf400480070952006c4e3808f0041006e254801b001a34f477e8009000e343c01089bf1a7600ba00dc00d1dfa002400d800721c620ac06285351a1e2f3a00dc227001a34f477e8009000e343c00d824b018a01ba00dc0070042059a006c007001a041405d800d001212a400381050002024427d84fd01da02f4079809b004e021c0fe8107185a0c8408e80e1231d0036005800100120244254801b01e63294131801f0a6a310c267800d0bea0a7c1028e43010630b200dc0010036022400fc009000e041c687800101222f3c5ef867d065604747228c2d032e02aa00dc4a9012201a401b80a71066038c03881fd00e50036089801b005207f404240098012002e003911a80130034004800b000e00040318747012e12a45e785350a7625d42cd80f302f6310c0298ca680171d1c00080911f6e12a400385f300c604444418bce801312a400680070012002c69e80b9004200764e089c7036626fa005c977001a001c00480b9179e14d43a588e5155e) (ReplayFast.packedGroup 1 0x7f000e002406e8065001200040018005000e02447db800b01f2046a005c0050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448801 : (runProg 6 (evenMask 217) (s2448801,get4 s2448801 0) p2448801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h52 h58 h59 h61 h64 h91 h96 h107 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u51 := (R (R (R Z4096 u32 32) u96 96) u115 115)
  have good : Claims4 f s2448801 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3388,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1043,Z1869,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z469 u66 66),Z3661,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1213 u72 72) u96 96),Z2040,Z2755⟩,⟨⟨Z682,Z3881,Z682,Z682⟩,Z1428,Z2277,Z2859⟩,⟨⟨Z880,(R (R Z4101 u32 32) u96 96),Z880,Z880⟩,(R u65 Z1670 65),Z2384,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3488,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1076 6),(R Z1904 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z556,Z3756,Z556,Z556⟩,(R u121 Z1261 121),(R u57 Z2074 57),Z2782⟩,⟨⟨(R u71 Z727 71),Z4029,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1476 u125 125),Z2309,Z2906⟩,⟨⟨(R u51 (R u27 Z916 27) 51),Z4121,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R Z1716 u2 2),Z2418,Z3256⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3546,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1116 7),(R u70 Z1946 70),Z2693⟩,⟨⟨Z599,Z3805,Z599,Z599⟩,(R Z1317 u122 122),Z2126,Z2802⟩,⟨⟨(R u1 Z800 1),Z4049,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1513,Z2337,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z982,Z4149,Z982,Z982⟩,Z1746,Z2464,Z3307⟩⟩,⟨⟨⟨Z431,Z3596,Z431,Z431⟩,(R u71 Z1153 71),(R u71 Z1991 71),Z2729⟩,⟨⟨(R u6 Z638 6),Z3854,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1379 27),(R (R u107 Z2218 107) u108 108),Z2821⟩,⟨⟨Z845,Z4082,Z845,Z845⟩,Z1550,Z2363,Z3158⟩,⟨Z1001,Z1828,(R u57 Z2497 57),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1053 u69 69),Z1880,Z2571⟩,⟨⟨(R u27 Z477 27),Z3670,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1220 27) 57),Z2048,Z2761⟩,⟨⟨(R u7 Z700 7),Z3885,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),Z2283,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z889,Z4106,Z889,Z889⟩,(R u65 Z1679 65),Z2392,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3509,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1089 70),(R u6 Z1914 6),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z565,Z3775,Z565,Z565⟩,Z1277,(R u121 (R u107 Z2093 107) 121),Z2786⟩,⟨⟨Z739,Z4034,Z739,Z739⟩,(R Z1480 u125 125),Z2320,Z2910⟩,⟨⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z4135,(R (R (R Z949 u67 67) u91 91) u115 115),(R (R (R Z949 u67 67) u91 91) u115 115)⟩,Z1724,Z2422,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3564,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1124 7),(R u70 Z1951 70),(R Z2697 u115 115)⟩,⟨⟨Z612,Z3818,Z612,Z612⟩,(R Z1321 u122 122),(R Z2142 u58 58),Z2806⟩,⟨⟨(R u1 Z811 1),Z4054,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,Z2343,Z3052⟩,⟨⟨Z988,Z4158,Z988,Z988⟩,Z1773,Z2475,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3610,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1163,(R u71 Z1999 71),Z2736⟩,⟨⟨(R u6 Z651 6),Z3861,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,(R u107 Z2222 107),Z2834⟩,⟨⟨Z854,Z4087,Z854,Z854⟩,Z1575,Z2368,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z1019,Z1835,(R u57 Z2505 57),Z3351⟩⟩⟩,⟨⟨⟨⟨Z161,Z3443,Z161,Z161⟩,(R u6 Z1060 6),Z1886,Z2579⟩,⟨⟨(R u107 Z504 107),Z3703,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 (R u27 Z1229 27) 57),(R Z2059 u72 72),Z2766⟩,⟨⟨(R u7 Z706 7),Z4018,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,(R Z2299 u61 61),Z2892⟩,⟨⟨(R Z896 u66 66),Z4111,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1687,(R u107 Z2409 107),Z3242⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3517,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1097 70),(R u6 Z1923 6),Z2685⟩,⟨⟨(R Z576 u108 108),Z3783,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1294 u58 58),(R u121 (R u107 Z2102 107) 121),Z2791⟩,⟨⟨Z772,Z4039,Z772,Z772⟩,Z1488,(R Z2327 u125 125),(R u57 Z2928 57)⟩,⟨⟨Z953,Z4139,Z953,Z953⟩,Z1731,Z2432,Z3292⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3572,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1130 7),(R u7 Z1965 7),Z2706⟩,⟨⟨Z619,Z3828,Z619,Z619⟩,(R (R u27 Z1344 27) u59 59),(R Z2165 u108 108),(R u51 Z2812 51)⟩,⟨⟨(R u65 Z826 65),Z4059,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1530 u96 96),Z2351,Z3087⟩,⟨⟨Z992,Z4162,Z992,Z992⟩,(R (R Z1795 u67 67) u115 115),(R Z2484 u108 108),Z3319⟩⟩,⟨⟨⟨Z453,Z3633,Z453,Z453⟩,(R (R Z1184 u8 8) u32 32),(R u71 Z2004 71),Z2745⟩,⟨⟨(R u70 Z667 70),Z3868,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,(R u44 Z2237 44),Z2841⟩,⟨⟨Z863,(R (R Z4091 u32 32) u96 96),Z863,Z863⟩,(R (R Z1583 u91 91) u96 96),Z2374,Z3198⟩,⟨(R Z1028 u5 5),(R Z1846 u108 108),(R u121 Z2523 121),Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3470,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1069 6),Z1895,(R Z2588 u122 122)⟩,⟨⟨Z527,Z3735,Z527,Z527⟩,(R u121 Z1249 121),(R Z2063 u72 72),Z2771⟩,⟨⟨(R u71 Z720 71),Z4024,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1465,Z2303,Z2899⟩,⟨⟨(R u51 Z905 51),Z4116,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1705,(R u107 Z2413 107),Z3246⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3524,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1103 70),(R u70 Z1938 70),Z2689⟩,⟨⟨Z580,Z3789,Z580,Z580⟩,Z1306,(R u121 Z2109 121),Z2796⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4044,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1500,Z2331,(R u121 Z2938 121)⟩,⟨⟨(R Z975 u52 52),Z4144,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1742 u66 66),(R u44 Z2440 44),Z3298⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3579,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1146 71),(R u7 Z1976 7),(R Z2721 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3835,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2169 u108 108) u122 122),(R u51 Z2817 51)⟩,⟨⟨(R u65 Z834 65),(R (R Z4077 u32 32) u96 96),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1545 27),Z2359,(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z997,Z4166,Z997,Z997⟩,Z1803,Z2488,Z3325⟩⟩,⟨⟨⟨Z460,Z3642,Z460,Z460⟩,Z1193,Z2019,(R Z2751 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3876,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1422 u91 91) u96 96),(R u44 Z2241 44),(R Z2854 u115 115)⟩,⟨⟨Z873,(R (R Z4097 u32 32) u96 96),Z873,Z873⟩,(R u1 Z1644 1),Z2379,(R (R Z3205 u122 122) u125 125)⟩,⟨Z1035,(R Z1851 u108 108),Z2541,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3390,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1045,(R Z1874 u5 5),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z471 u66 66),Z3663,(R Z471 u66 66),(R Z471 u66 66)⟩,(R (R Z1214 u72 72) u96 96),Z2042,Z2758⟩,⟨⟨Z686,Z3882,Z686,Z686⟩,Z1430,Z2278,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z882,Z4102,Z882,Z882⟩,(R u65 Z1673 65),Z2385,Z3211⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3491,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1077 6),Z1905,(R u51 Z2606 51)⟩,⟨⟨Z559,Z3757,Z559,Z559⟩,(R Z1263 u91 91),(R u57 Z2081 57),Z2783⟩,⟨⟨(R u71 Z729 71),Z4030,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1477 u125 125),Z2311,Z2907⟩,⟨⟨Z925,Z4122,Z925,Z925⟩,Z1720,(R u107 Z2419 107),Z3257⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3550,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1118 7),(R u70 Z1947 70),(R Z2694 u115 115)⟩,⟨⟨(R Z602 u5 5),Z3806,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1318 u122 122),(R u44 Z2128 44),Z2803⟩,⟨⟨(R u1 Z802 1),(R (R Z4050 u32 32) u96 96),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,Z2339,(R u121 Z3026 121)⟩,⟨⟨Z984,Z4150,Z984,Z984⟩,(R u51 Z1749 51),Z2465,(R Z3312 u96 96)⟩⟩,⟨⟨⟨Z433,Z3598,Z433,Z433⟩,(R u71 Z1155 71),(R u71 Z1993 71),Z2730⟩,⟨⟨(R u6 Z641 6),Z3858,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1383 27),(R (R u107 Z2219 107) u108 108),(R u51 Z2823 51)⟩,⟨⟨Z846,Z4083,Z846,Z846⟩,(R u27 Z1552 27),Z2365,Z3178⟩,⟨Z1003,Z1829,(R u57 (R u51 Z2499 51) 57),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3424,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1054 u69 69),Z1881,Z2573⟩,⟨⟨(R u27 Z480 27),Z3689,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1223 57),Z2049,Z2762⟩,⟨⟨(R u7 Z701 7),Z3886,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u61 61),Z2289,Z2886⟩,⟨⟨(R Z892 u66 66),Z4108,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u65 Z1682 65),Z2396,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3510,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),(R u6 Z1915 6),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z567,Z3776,Z567,Z567⟩,(R Z1291 u58 58),(R u121 Z2096 121),Z2787⟩,⟨⟨Z746,(R (R Z4035 u32 32) u96 96),Z746,Z746⟩,Z1481,(R Z2323 u125 125),Z2911⟩,⟨⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z4136,(R (R (R Z950 u67 67) u91 91) u115 115),(R (R (R Z950 u67 67) u91 91) u115 115)⟩,Z1725,Z2424,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3566,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1126 7),Z1952,(R Z2698 u115 115)⟩,⟨⟨Z613,Z3823,Z613,Z613⟩,(R u27 Z1324 27),Z2150,(R u51 Z2807 51)⟩,⟨⟨Z814,Z4055,Z814,Z814⟩,Z1526,Z2345,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z989,Z4159,Z989,Z989⟩,(R u107 Z1774 107),Z2477,(R Z3316 u96 96)⟩⟩,⟨⟨⟨Z448,Z3613,Z448,Z448⟩,Z1164,(R u71 Z2000 71),Z2738⟩,⟨⟨(R u6 Z653 6),Z3862,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,(R u44 Z2234 44),Z2835⟩,⟨⟨Z856,Z4088,Z856,Z856⟩,Z1576,Z2369,(R (R Z3182 u61 61) u64 64)⟩,⟨Z1022,Z1837,(R u57 Z2506 57),Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3445,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1063 6),Z1889,Z2580⟩,⟨⟨(R u107 Z507 107),Z3708,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 (R u27 Z1232 27) 57),(R Z2060 u72 72),Z2767⟩,⟨⟨Z709,(R (R Z4019 u32 32) u96 96),Z709,Z709⟩,Z1457,(R Z2300 u61 61),Z2893⟩,⟨⟨(R Z897 u66 66),Z4112,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1693,Z2410,Z3243⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3519,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1099 70),(R u6 Z1924 6),Z2686⟩,⟨⟨(R Z577 u108 108),Z3784,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1297,(R u121 (R u107 Z2104 107) 121),Z2792⟩,⟨⟨Z778,Z4040,Z778,Z778⟩,Z1490,(R Z2328 u125 125),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z956,Z4140,Z956,Z956⟩,Z1733,Z2435,Z3293⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3574,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),(R u7 Z1967 7),Z2707⟩,⟨⟨Z622,Z3829,Z622,Z622⟩,(R (R u27 Z1345 27) u59 59),(R (R Z2166 u108 108) u122 122),(R u51 Z2813 51)⟩,⟨⟨(R u65 Z828 65),Z4060,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1531 u96 96),Z2356,Z3096⟩,⟨⟨Z993,Z4163,Z993,Z993⟩,Z1799,Z2485,Z3320⟩⟩,⟨⟨⟨Z454,Z3635,Z454,Z454⟩,(R (R Z1187 u8 8) u32 32),Z2005,(R Z2747 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3873,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,(R u44 Z2238 44),Z2846⟩,⟨⟨(R Z866 u2 2),(R (R Z4093 u32 32) u96 96),(R Z866 u2 2),(R Z866 u2 2)⟩,(R (R Z1585 u91 91) u96 96),Z2376,Z3199⟩,⟨Z1031,(R Z1847 u108 108),(R u121 Z2531 121),Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3477,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),(R Z1900 u69 69),(R Z2589 u122 122)⟩,⟨⟨(R u44 Z543 44),Z3737,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u121 Z1251 121),Z2064,Z2776⟩,⟨⟨(R u71 Z721 71),Z4025,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1466,Z2304,Z2902⟩,⟨⟨(R u51 (R u27 Z907 27) 51),Z4118,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1707,(R u107 Z2414 107),Z3247⟩⟩,⟨⟨⟨Z368,Z3525,Z368,Z368⟩,Z1105,(R u70 Z1940 70),Z2690⟩,⟨⟨Z584,Z3792,Z584,Z584⟩,Z1307,Z2117,Z2797⟩,⟨⟨Z792,Z4045,Z792,Z792⟩,(R Z1502 u32 32),Z2332,(R u121 Z2942 121)⟩,⟨⟨(R Z976 u52 52),Z4145,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1743 u66 66),(R u44 Z2446 44),Z3301⟩⟩,⟨⟨⟨Z417,Z3589,Z417,Z417⟩,(R u71 Z1148 71),(R u7 Z1977 7),(R Z2722 u61 61)⟩,⟨⟨(R Z630 u69 69),Z3837,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1375,(R u107 Z2214 107),(R u51 Z2818 51)⟩,⟨⟨(R u65 Z835 65),Z4078,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1546 27),Z2360,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z998,Z4167,Z998,Z998⟩,(R u44 Z1804 44),(R u57 (R u51 Z2490 51) 57),Z3327⟩⟩,⟨⟨⟨Z463,Z3644,Z463,Z463⟩,Z1196,Z2025,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3877,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1423 u91 91) u96 96),(R u44 Z2242 44),(R Z2855 u115 115)⟩,⟨⟨Z875,(R (R Z4098 u32 32) u96 96),Z875,Z875⟩,(R u1 Z1647 1),Z2380,(R (R Z3206 u122 122) u125 125)⟩,⟨Z1037,Z1852,Z2548,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3412,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1048,(R Z1875 u5 5),Z2568⟩,⟨⟨(R Z472 u66 66),Z3665,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1215 u72 72) u96 96),Z2043,Z2759⟩,⟨⟨(R u7 Z688 7),Z3883,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1434,Z2280,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z884,Z4104,Z884,Z884⟩,(R u65 Z1675 65),Z2386,Z3231⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3495,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1079,(R u6 Z1909 6),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z561,Z3762,Z561,Z561⟩,Z1269,(R u57 Z2083 57),Z2784⟩,⟨⟨(R u71 Z730 71),Z4031,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),Z2313,Z2908⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4132,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1721,(R u107 Z2420 107),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3551,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1120 7),(R u70 Z1949 70),(R Z2695 u115 115)⟩,⟨⟨Z609,Z3816,Z609,Z609⟩,(R Z1319 u122 122),(R u44 Z2130 44),Z2804⟩,⟨⟨(R u1 Z804 1),Z4051,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,Z2340,(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨Z986,Z4151,Z986,Z986⟩,(R u51 Z1752 51),Z2469,(R Z3313 u96 96)⟩⟩,⟨⟨⟨Z437,Z3599,Z437,Z437⟩,(R u71 Z1156 71),(R u71 Z1994 71),Z2732⟩,⟨⟨(R u6 Z642 6),Z3859,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1384 27),(R (R u107 Z2220 107) u108 108),(R u51 Z2824 51)⟩,⟨⟨Z847,Z4085,Z847,Z847⟩,(R u27 Z1553 27),Z2366,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z1004,Z1831,(R u57 (R u51 Z2502 51) 57),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3425,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1055 u69 69),Z1883,Z2574⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3690,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u57 Z1225 57),Z2051,Z2764⟩,⟨⟨(R u7 Z703 7),Z4015,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),Z2294,Z2890⟩,⟨⟨(R Z894 u66 66),Z4109,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u65 Z1684 65),Z2398,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3512,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1093 70),(R u6 Z1918 6),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z574,Z3778,Z574,Z574⟩,(R Z1292 u58 58),(R u121 Z2098 121),Z2788⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4036,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1486,(R Z2325 u125 125),(R u57 Z2926 57)⟩,⟨⟨Z951,Z4137,Z951,Z951⟩,Z1727,(R u107 Z2425 107),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3568,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1127 7),Z1958,Z2700⟩,⟨⟨Z616,Z3826,Z616,Z616⟩,(R u27 Z1327 27),Z2161,Z2808⟩,⟨⟨(R u65 Z821 65),Z4056,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1528 u96 96),Z2346,Z3083⟩,⟨⟨Z990,Z4160,Z990,Z990⟩,(R u107 Z1777 107),(R Z2482 u108 108),Z3317⟩⟩,⟨⟨⟨Z450,Z3620,Z450,Z450⟩,Z1170,(R u71 Z2002 71),Z2739⟩,⟨⟨(R u70 Z661 70),Z3864,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1391,(R u44 Z2235 44),Z2836⟩,⟨⟨Z858,Z4089,Z858,Z858⟩,(R (R Z1581 u91 91) u96 96),Z2371,(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z1025 u5 5),Z1838,(R u121 Z2519 121),Z3372⟩⟩⟩,⟨⟨⟨⟨Z187,Z3446,Z187,Z187⟩,(R u6 Z1065 6),Z1890,Z2583⟩,⟨⟨(R u107 Z513 107),Z3710,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 Z1234 57),(R Z2061 u72 72),Z2768⟩,⟨⟨(R u71 Z714 71),Z4020,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1460,(R Z2301 u61 61),Z2896⟩,⟨⟨Z898,Z4114,Z898,Z898⟩,Z1696,Z2411,Z3244⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3521,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1100 70),(R u6 Z1925 6),Z2687⟩,⟨⟨(R Z578 u108 108),Z3786,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1298,(R u121 (R u107 Z2106 107) 121),Z2793⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4041,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1491,Z2329,(R u121 Z2936 121)⟩,⟨⟨Z962,Z4142,Z962,Z962⟩,Z1736,(R u44 Z2436 44),Z3295⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3575,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1142 71),(R u7 Z1968 7),Z2710⟩,⟨⟨Z625,Z3830,Z625,Z625⟩,(R (R u27 Z1346 27) u59 59),(R (R Z2167 u108 108) u122 122),Z2814⟩,⟨⟨(R u65 Z830 65),Z4061,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1533 u96 96),Z2357,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z994,Z4164,Z994,Z994⟩,Z1800,(R Z2486 u108 108),Z3321⟩⟩,⟨⟨⟨Z457,Z3639,Z457,Z457⟩,(R (R Z1189 u8 8) u32 32),Z2011,(R Z2748 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3874,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,(R u44 Z2239 44),Z2847⟩,⟨⟨(R Z868 u2 2),(R (R Z4094 u32 32) u96 96),(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1586 u91 91),Z2377,Z3200⟩,⟨Z1032,(R Z1849 u108 108),(R u121 Z2532 121),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3479,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1073 6),(R Z1901 u69 69),(R Z2591 u122 122)⟩,⟨⟨Z554,Z3746,Z554,Z554⟩,(R u121 Z1252 121),(R u57 Z2070 57),Z2780⟩,⟨⟨(R u71 Z723 71),Z4027,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1468,Z2306,Z2903⟩,⟨⟨(R u51 Z911 51),Z4119,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1710,(R u107 Z2415 107),Z3254⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3534,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1110,(R u70 Z1941 70),Z2691⟩,⟨⟨Z590,Z3801,Z590,Z590⟩,Z1309,(R u44 Z2121 44),Z2800⟩,⟨⟨(R u1 Z795 1),Z4046,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1505 u32 32),Z2333,(R u121 Z2943 121)⟩,⟨⟨(R Z977 u52 52),Z4146,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1744 u66 66),(R Z2459 u64 64),Z3302⟩⟩,⟨⟨⟨Z421,Z3591,Z421,Z421⟩,(R u71 Z1150 71),(R u7 Z1978 7),(R Z2726 u61 61)⟩,⟨⟨(R Z631 u69 69),Z3839,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1377 27),(R u107 Z2215 107),(R u51 Z2819 51)⟩,⟨⟨(R u65 Z837 65),Z4079,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1547 27),Z2361,(R Z3103 u108 108)⟩,⟨Z999,(R u44 Z1810 44),(R u57 Z2493 57),Z3328⟩⟩,⟨⟨⟨Z466,Z3645,Z466,Z466⟩,Z1202,Z2028,Z2753⟩,⟨⟨(R u70 Z677 70),Z3878,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1424 u91 91) u96 96),(R u44 Z2243 44),(R Z2857 u115 115)⟩,⟨⟨Z876,(R (R Z4099 u32 32) u96 96),Z876,Z876⟩,(R u1 Z1653 1),Z2381,(R (R Z3207 u122 122) u125 125)⟩,⟨Z1039,Z1860,(R (R Z2562 u52 52) u58 58),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3415,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1051 u69 69),Z1879,Z2570⟩,⟨⟨Z474,Z3668,Z474,Z474⟩,Z1216,Z2045,Z2760⟩,⟨⟨(R u7 Z697 7),Z3884,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),Z2281,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z886,Z4105,Z886,Z886⟩,(R u65 Z1676 65),Z2390,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3508,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),(R u6 Z1912 6),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z564,Z3763,Z564,Z564⟩,Z1274,(R Z2086 u43 43),Z2785⟩,⟨⟨(R u71 Z732 71),Z4032,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1479 u125 125),Z2317,Z2909⟩,⟨⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z4133,(R (R (R Z948 u67 67) u91 91) u115 115),(R (R (R Z948 u67 67) u91 91) u115 115)⟩,Z1722,(R u107 Z2421 107),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3563,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1122 7),(R u70 Z1950 70),(R Z2696 u115 115)⟩,⟨⟨Z610,Z3817,Z610,Z610⟩,(R Z1320 u122 122),(R u44 Z2132 44),Z2805⟩,⟨⟨(R u1 Z806 1),Z4052,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,Z2341,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨Z987,Z4152,Z987,Z987⟩,(R (R Z1768 u3 3) u43 43),Z2471,(R Z3314 u96 96)⟩⟩,⟨⟨⟨Z440,Z3602,Z440,Z440⟩,Z1158,(R u71 Z1997 71),Z2733⟩,⟨⟨(R u6 Z650 6),Z3860,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1385 27),(R (R u107 Z2221 107) u108 108),Z2830⟩,⟨⟨Z849,Z4086,Z849,Z849⟩,(R Z1558 u32 32),Z2367,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z1013,Z1832,(R u57 (R u51 Z2503 51) 57),Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3441,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1057,Z1884,Z2577⟩,⟨⟨Z501,Z3696,Z501,Z501⟩,(R u57 Z1226 57),Z2054,Z2765⟩,⟨⟨(R u7 Z704 7),Z4016,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1455,(R Z2297 u61 61),Z2891⟩,⟨⟨(R Z895 u66 66),Z4110,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u65 Z1685 65),(R Z2404 u43 43),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3515,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1095 70),(R u6 Z1920 6),Z2684⟩,⟨⟨(R Z575 u108 108),Z3780,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1293 u58 58),(R u121 Z2100 121),Z2790⟩,⟨⟨Z769,Z4037,Z769,Z769⟩,Z1487,(R Z2326 u125 125),(R u57 Z2927 57)⟩,⟨⟨Z952,Z4138,Z952,Z952⟩,Z1730,(R u107 Z2427 107),Z3291⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3570,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1129 7),(R u7 Z1962 7),Z2704⟩,⟨⟨Z618,Z3827,Z618,Z618⟩,(R u27 Z1333 27),(R (R Z2164 u108 108) u122 122),(R u51 Z2811 51)⟩,⟨⟨(R u65 Z824 65),Z4058,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1529 u96 96),Z2348,Z3085⟩,⟨⟨Z991,Z4161,Z991,Z991⟩,(R u107 Z1783 107),(R Z2483 u108 108),Z3318⟩⟩,⟨⟨⟨Z451,Z3632,Z451,Z451⟩,Z1176,(R u71 Z2003 71),Z2742⟩,⟨⟨(R u70 Z664 70),Z3866,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,(R u44 Z2236 44),Z2840⟩,⟨⟨Z860,(R (R Z4090 u32 32) u96 96),Z860,Z860⟩,(R (R Z1582 u91 91) u96 96),Z2372,(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z1027 u5 5),Z1841,(R u121 Z2522 121),Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3463,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1067 6),Z1892,Z2586⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3733,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u57 Z1235 57),(R Z2062 u72 72),Z2770⟩,⟨⟨(R u71 Z717 71),Z4021,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,(R Z2302 u61 61),Z2897⟩,⟨⟨(R u51 Z902 51),Z4115,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1701,Z2412,Z3245⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3522,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1102 70),(R u70 Z1935 70),Z2688⟩,⟨⟨(R Z579 u108 108),Z3787,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1301,(R u121 Z2107 121),Z2794⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4043,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1499,Z2330,(R u121 Z2937 121)⟩,⟨⟨(R Z973 u52 52),Z4143,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1741 u66 66),Z2437,Z3296⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3577,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1144 71),(R u7 Z1971 7),Z2713⟩,⟨⟨(R Z627 u69 69),Z3833,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u27 Z1347 27) u59 59),(R Z2168 u122 122),Z2815⟩,⟨⟨(R u65 Z832 65),Z4062,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1534,Z2358,(R Z3100 u122 122)⟩,⟨⟨Z995,Z4165,Z995,Z995⟩,(R u44 Z1801 44),(R Z2487 u108 108),Z3323⟩⟩,⟨⟨⟨Z459,Z3641,Z459,Z459⟩,Z1190,Z2017,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3875,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,(R u44 Z2240 44),(R Z2853 u115 115)⟩,⟨⟨Z872,(R (R Z4095 u32 32) u96 96),Z872,Z872⟩,Z1640,Z2378,Z3204⟩,⟨Z1034,(R Z1850 u108 108),(R Z2537 u115 115),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3486,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1074 6),(R Z1902 u69 69),(R Z2592 u122 122)⟩,⟨⟨Z555,Z3749,Z555,Z555⟩,(R u121 Z1260 121),(R u57 Z2072 57),Z2781⟩,⟨⟨(R u71 Z726 71),Z4028,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1471,Z2307,Z2904⟩,⟨⟨(R u51 (R u27 Z913 27) 51),Z4120,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R Z1715 u2 2),Z2416,Z3255⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3545,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1113 7),(R u70 Z1944 70),Z2692⟩,⟨⟨Z596,Z3803,Z596,Z596⟩,Z1312,Z2124,Z2801⟩,⟨⟨(R u1 Z798 1),Z4047,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2335,(R u121 Z2944 121)⟩,⟨⟨Z981,Z4148,Z981,Z981⟩,(R Z1745 u66 66),Z2463,Z3304⟩⟩,⟨⟨⟨Z424,Z3593,Z424,Z424⟩,(R u71 Z1152 71),(R u71 Z1988 71),Z2727⟩,⟨⟨Z633,Z3841,Z633,Z633⟩,(R u27 Z1378 27),(R (R u107 Z2217 107) u108 108),Z2820⟩,⟨⟨Z840,Z4081,Z840,Z840⟩,Z1549,Z2362,(R (R Z3104 u108 108) u122 122)⟩,⟨Z1000,Z1826,(R u57 Z2496 57),Z3331⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3651,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1210 u72 72) u96 96),(R Z2033 u8 8),Z2754⟩,⟨⟨(R u70 Z679 70),Z3880,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1426 u91 91) u96 96),Z2276,(R Z2858 u115 115)⟩,⟨⟨Z878,(R (R Z4100 u32 32) u96 96),Z878,Z878⟩,(R u1 Z1659 1),Z2382,(R (R Z3209 u122 122) u125 125)⟩,⟨Z1041,Z1866,(R (R Z2563 u52 52) u58 58),Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448801 ok2448801)
