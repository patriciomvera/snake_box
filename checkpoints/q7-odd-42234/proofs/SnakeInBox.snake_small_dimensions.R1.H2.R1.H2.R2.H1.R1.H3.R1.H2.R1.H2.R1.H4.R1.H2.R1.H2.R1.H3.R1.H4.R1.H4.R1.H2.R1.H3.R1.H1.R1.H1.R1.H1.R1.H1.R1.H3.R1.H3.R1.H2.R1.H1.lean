import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2449879 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 140203706269886) (lf 548869) (lf 548869)) (node (lf 56628003266595) (lf 16912449553) (lf 56628003266595) (lf 56628003266595)) (lf 9298010295745849426076) (lf 17114587295)) (node (node (lf 1187977) (lf 3227941) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 131954281152576) (lf 12684992683) (lf 12684992683)) (lf 55530236715075) (lf 131407277777095)) (node (node (lf 101715094462613) (lf 3318163) (lf 101715094462613) (lf 101715094462613)) (lf 12550840499) (lf 1486230763086635074) (lf 62129722662957)) (node (node (lf 35736342732825) (lf 14362001413) (lf 35736342732825) (lf 35736342732825)) (lf 1116998273120764056) (lf 14698586323) (lf 13577312605488510795824))) (node (node (node (lf 172037) (lf 17249050817) (lf 172037) (lf 172037)) (node (lf 10920724715757726105608) (lf 138548666662936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200551866527) (lf 140752388227232)) (node (node (lf 10403111059) (lf 3178801) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 125358553464916) (lf 7449468967) (lf 7449468967)) (lf 7822338331541218279556) (lf 132506789404841)) (node (node (lf 1270031589472165906) (lf 3342701) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103916265447589) (lf 6241787981) (lf 132507057823949)) (node (node (lf 6644080675) (lf 2080901) (lf 6644080675) (lf 6644080675)) (lf 105015911276715) (lf 6241820693) (lf 141303419314385))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 102266661453876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744829) (lf 15369789603)) (node (node (lf 99516339626131) (lf 3391803) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416605737) (lf 15436824678) (lf 35737416605737) (lf 35737416605737)) (lf 127007486189767) (lf 8855486620552901755048)) (node (node (lf 6241394717) (lf 3252619) (lf 6241394717) (lf 6241394717)) (lf 4362543157) (lf 14027448523) (lf 62129856897103)) (node (node (lf 24741763391523) (lf 1785991) (lf 24741763391523) (lf 24741763391523)) (lf 68723570860085) (lf 122060220711062) (lf 15168323762))) (node (node (node (lf 918828892453732484) (lf 3326223) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 117660227125306) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933327044768) (lf 130307497681093)) (node (node (lf 5838659603) (lf 3211591) (lf 5838659603) (lf 5838659603)) (node (lf 132504104607913) (lf 17047535718) (lf 132504104607913) (lf 132504104607913)) (lf 128106595147973) (lf 1071986469458690250)) (node (node (lf 4228112411) (lf 1105925) (lf 4228112411) (lf 4228112411)) (lf 35737953443865) (lf 132505178595533) (lf 131407411994799)) (node (node (lf 125906229436579) (lf 12080783412) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665325) (lf 122060489244874) (lf 1711436585126035516)))) (node (node (node (node (lf 1204357) (lf 141304359002305) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 98966247473176) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244511) (lf 140202699612367)) (node (node (lf 1204243) (lf 3211559) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 116561655005256) (lf 15906250925) (lf 15906250925)) (lf 55531042086981) (lf 131407143297191)) (node (node (lf 101715631349909) (lf 3457381) (lf 101715631349909) (lf 101715631349909)) (lf 12550824083) (lf 129207314784459) (lf 68726792429613)) (node (node (lf 106113677910169) (lf 15301640197) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399027) (lf 14430134467) (lf 132507192107241))) (node (node (node (lf 1220741) (lf 17248952513) (lf 1220741) (lf 1220741)) (node (lf 101716168335525) (lf 105564391079976) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751483038) (lf 6913040483)) (node (node (lf 14161240211) (lf 3309873) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 136353669906516) (lf 12819243183) (lf 12819243183)) (lf 8412670172896167501956) (lf 136905372803301)) (node (node (lf 120409073885339) (lf 3342703) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571364) (lf 14027432139) (lf 139104127590605)) (node (node (lf 87650737709102135901454371) (lf 11274616839) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844221098) (lf 14295908548) (lf 9445818464107210014896))) (node (node (node (lf 7379382255801213173892) (lf 3178761) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831861283) (lf 117659824472116) (lf 58827831861283) (lf 58827831861283)) (lf 106115691323553) (lf 15772442819)) (node (node (lf 117108525703317) (lf 3277117) (lf 117108525703317) (lf 117108525703317)) (node (lf 91880723694654925561987088) (lf 16913219708) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127008023044291) (lf 1925227)) (node (node (lf 10805813403) (lf 3449251) (lf 10805813403) (lf 10805813403)) (lf 4362543145) (lf 13893198023) (lf 13503516619794991923246)) (node (node (lf 55528894275619) (lf 15704580202) (lf 55528894275619) (lf 55528894275619)) (lf 35738221977629) (lf 5839167513) (lf 17181909224))) (node (node (node (lf 1433745) (lf 3277077) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 128655343566906) (lf 1417261) (lf 1417261)) (lf 5570601027) (lf 130307497435301)) (node (node (lf 118207768879251) (lf 3244363) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855301943827497287824) (lf 17047568490) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595147913) (lf 1071985919098699946)) (node (node (lf 12819112095) (lf 1187973) (lf 12819112095) (lf 12819112095)) (lf 106115288703145) (lf 14027432137) (lf 140203773452463)) (node (node (lf 125906229502117) (lf 12886089792) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021021) (lf 999919527894007962) (lf 17181941948)))) (node (node (node (node (lf 1335431) (lf 17249067249) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 116558433779736) (lf 783718705347707014) (lf 783718705347707014)) (lf 4228341791) (lf 9371950412022486253726)) (node (node (lf 5570207763) (lf 3408169) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 126457259802696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907571876035) (lf 1071984270166769830)) (node (node (lf 828750302635278484) (lf 3424615) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363464596172608782372) (lf 129207314768067) (lf 132507057873101)) (node (node (lf 10805813401) (lf 15704342533) (lf 10805813401) (lf 10805813401)) (lf 11584834534455804051482) (lf 8043744303020015894674) (lf 132507192074449))) (node (node (node (lf 73735) (lf 3195139) (lf 73735) (lf 73735)) (node (lf 128105521160359) (lf 14631108648) (lf 128105521160359) (lf 128105521160359)) (lf 35738356260913) (lf 7181492323)) (node (node (lf 46731190509587) (lf 3473717) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452267) (lf 125358687682646) (lf 16040452267) (lf 16040452267)) (lf 56630687899719) (lf 136904835899561)) (node (node (lf 837756402579759250) (lf 3457393) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 15235063971) (lf 12483354682) (lf 15235063971) (lf 15235063971)) (lf 855786745484361882) (lf 14295793812) (lf 9445818463007429755056))) (node (node (node (lf 630829) (lf 3260685) (lf 630829) (lf 630829)) (node (lf 102816082665643) (lf 128654940913716) (lf 102816082665643) (lf 102816082665643)) (lf 106115557105825) (lf 59930162520101)) (node (node (lf 7822122132367603810436) (lf 3375425) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783085) (lf 131956697071716) (lf 106114751783085) (lf 106114751783085)) (lf 8486466154191170060422) (lf 13355938164705535475754)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (lf 8120639529) (lf 16040714439) (lf 132507192090799)) (node (node (lf 55528894341157) (lf 16912449543) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810925) (lf 8120868937) (lf 140754200363192))) (node (node (node (lf 1433759) (lf 3244315) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 17047175226) (lf 3288703013) (lf 3288703013)) (lf 14161584323) (lf 1062975421309026468)) (node (node (lf 963853893275631750) (lf 3211601) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3959857203) (lf 138555109113976) (lf 3959857203) (lf 3959857203)) (lf 128107132035209) (lf 62129722712109)) (node (node (lf 14966579355) (lf 12080685108) (lf 14966579355) (lf 14966579355)) (lf 136901614280873) (lf 1728595) (lf 9372026984762365821102)) (node (node (lf 8412526040113556504708) (lf 1785873) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472877) (lf 14967070935) (lf 141304358887647)))) (node (node (node (node (lf 1597603) (lf 17249050873) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 126454038577176) (lf 1384489) (lf 1384489)) (lf 140200686117051) (lf 17248690337)) (node (node (lf 82814444134824463330082835) (lf 3162411) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 138551887888456) (lf 7449485359) (lf 7449485359)) (lf 117111747322053) (lf 128108608659657)) (node (node (lf 1269787) (lf 3391851) (lf 1269787) (lf 1269787)) (lf 11363464596172608667668) (lf 1679437) (lf 130307900350637)) (node (node (lf 1335331) (lf 16643981317) (lf 1335331) (lf 1335331)) (lf 105016045559963) (lf 51132995625029) (lf 132507057856689))) (node (node (node (lf 1122439) (lf 3293443) (lf 1122439) (lf 1122439)) (node (lf 128105521225897) (lf 131952670539816) (lf 128105521225897) (lf 128105521225897)) (lf 11806208975238511067168) (lf 7181459491)) (node (node (lf 83418980732527781374738436) (lf 3424567) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651750) (lf 136353804124246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113812943986883) (lf 132506789159081)) (node (node (lf 1946378261) (lf 3391859) (lf 1946378261) (lf 1946378261)) (lf 1396149973103820822) (lf 5436465227) (lf 1957999)) (node (node (lf 12013887651) (lf 14228185172) (lf 12013887651) (lf 12013887651)) (lf 35738222026781) (lf 122609976533143) (lf 203416228479026))) (node (node (node (lf 1679493) (lf 3211535) (lf 1679493) (lf 1679493)) (node (lf 129205167038635) (lf 17047126068) (lf 129205167038635) (lf 129205167038635)) (lf 7121298999747529801888) (lf 1603340847750348836)) (node (node (lf 1237015) (lf 3522881) (lf 1237015) (lf 1237015)) (node (lf 132504104607919) (lf 128658296356966) (lf 132504104607919) (lf 132504104607919)) (lf 44535120453701) (lf 130307900137643)) (node (node (lf 2214846491) (lf 3441021) (lf 2214846491) (lf 2214846491)) (lf 66524816023605) (lf 62127843434573) (lf 140203907735759)) (node (node (lf 99517145063587) (lf 10201735192) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187765) (lf 122610245066955) (lf 208915598770268))) (node (node (node (lf 139273) (lf 3277089) (lf 139273) (lf 139273)) (node (lf 7315234853) (lf 14631305280) (lf 7315234853) (lf 7315234853)) (lf 15235342531) (lf 1612349146651181094)) (node (node (lf 18143619768341) (lf 3391829) (lf 18143619768341) (lf 18143619768341)) (lf 417827) (lf 1044945627757707400) (lf 68726792478797)) (node (node (lf 8191210140627843104918) (lf 13422362629) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184537) (lf 5839151171) (lf 62129856946257)) (node (node (lf 56627600613411) (lf 15435874321) (lf 56627600613411) (lf 56627600613411)) (lf 7084401006900703232156) (lf 14967038159) (lf 140754603065566))))) (node (node (node (node (node (lf 286739) (lf 141304359002361) (lf 286739) (lf 286739)) (node (lf 6912532515) (lf 2080785) (lf 6912532515) (lf 6912532515)) (lf 9298023808193998979228) (lf 122610245099727)) (node (node (lf 1319057) (lf 3309861) (lf 1319057) (lf 1319057)) (node (lf 15906218155) (lf 136352327729216) (lf 15906218155) (lf 15906218155)) (lf 55531042021443) (lf 131407277777063)) (node (node (lf 101715631349911) (lf 3375461) (lf 101715631349911) (lf 101715631349911)) (lf 12148170915) (lf 120410416455883) (lf 68727060930637)) (node (node (lf 10625473221738958618640) (lf 14362386518) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1116994424494424216) (lf 14295916739) (lf 13577312605488510795824))) (node (node (node (lf 303109) (lf 17249018097) (lf 303109) (lf 303109)) (node (lf 10920724719606218145800) (lf 17046896664) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 864796144299262110) (lf 140752388227232)) (node (node (lf 12013723795) (lf 3211569) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 126458065109076) (lf 7449600047) (lf 7449600047)) (lf 8412634141899923931268) (lf 136904835915977)) (node (node (lf 102815008792731) (lf 3211631) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447573) (lf 7315529805) (lf 132507057823917)) (node (node (lf 2886000675) (lf 1105937) (lf 2886000675) (lf 2886000675)) (lf 105015911276699) (lf 51132995510293) (lf 141303419314353))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123400) (lf 105565196386356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389105) (lf 15772475619)) (node (node (lf 117108525670547) (lf 3440955) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695672361) (lf 15705260138) (lf 62125695672361) (lf 62125695672361)) (lf 127008023060679) (lf 9150634525732254580904)) (node (node (lf 4093878293) (lf 3375481) (lf 4093878293) (lf 4093878293)) (lf 3825639465) (lf 14027448519) (lf 62129856897071)) (node (node (lf 29139809902627) (lf 15301927012) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860077) (lf 999917328870719638) (lf 2039929))) (node (node (node (lf 385055) (lf 3522835) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 14631256122) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602263833815416992) (lf 130307766132933)) (node (node (lf 5838725143) (lf 3227975) (lf 5838725143) (lf 5838725143)) (node (lf 7084346957107568115856) (lf 131957099724906) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 110514274869385) (lf 1071986469458690218)) (node (node (lf 4228112407) (lf 1089543) (lf 4228112407) (lf 4228112407)) (lf 66524816023593) (lf 14027448521) (lf 140203773485263)) (node (node (lf 99517413531813) (lf 12482723857) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 122060489244826) (lf 141304224653501)))) (node (node (node (node (lf 1335429) (lf 141304358969585) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 102264782405656) (lf 127004935774371) (lf 127004935774371)) (lf 4362592303) (lf 140202699612319)) (node (node (lf 1543675923) (lf 3227943) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 117661166649416) (lf 12684992677) (lf 12684992677)) (lf 97926090784102505085681668) (lf 1071984270166999238)) (node (node (lf 101715094446217) (lf 3539301) (lf 101715094446217) (lf 101715094446217)) (lf 837768498751226002) (lf 120410416439491) (lf 110016382146554406048989228)) (node (node (lf 10805829785) (lf 15301910628) (lf 10805829785) (lf 10805829785)) (lf 33539064487979) (lf 14430134419) (lf 141303419363565))) (node (node (node (lf 1351813) (lf 9482770506747171700928) (lf 1351813) (lf 1351813)) (node (lf 92919941079177) (lf 109962437656616) (lf 92919941079177) (lf 92919941079177)) (lf 1144019871287591070) (lf 7181475939)) (node (node (lf 7748434236364146507923) (lf 3375413) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 138552693194836) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 132506789388489)) (node (node (lf 120407194820755) (lf 3375473) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163571348) (lf 13758980293) (lf 139104127590573)) (node (node (lf 11208532131) (lf 11275395112) (lf 11208532131) (lf 11208532131)) (lf 855787295844221082) (lf 14295908500) (lf 8892402629997261095088))) (node (node (node (lf 7379454313395251101828) (lf 3178765) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994520702001000833058) (lf 14631206964) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744801) (lf 15772442787)) (node (node (lf 117110136316053) (lf 3162431) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494582086001678942224) (lf 2080986) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127008023109831) (lf 59930565173291)) (node (node (lf 10537361557) (lf 3473785) (lf 10537361557) (lf 10537361557)) (lf 4362543129) (lf 14966972619) (lf 132507192090855)) (node (node (lf 29140078370853) (lf 16107233392) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311925) (lf 8120885321) (lf 140754200363192))) (node (node (node (lf 1302663) (lf 3227927) (lf 1302663) (lf 1302663)) (node (lf 3288703019) (lf 131953878499386) (lf 3288703019) (lf 3288703019)) (lf 5570617411) (lf 1062977070778040516)) (node (node (lf 118208171548823) (lf 3293515) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827363070096) (lf 136355548954736) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107132035269) (lf 1941613)) (node (node (lf 14966595743) (lf 10201636888) (lf 14966595743) (lf 14966595743)) (lf 106115288703129) (lf 16174948557) (lf 9372026984762366017742)) (node (node (lf 6641602578041397330052) (lf 14227767313) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557138605) (lf 68725718556749) (lf 140754468831420)))) (node (node (node (node (lf 1597575) (lf 141304358904001) (lf 1597575) (lf 1597575)) (node (lf 1035920284480454790) (lf 117657945423896) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 11732417495893935505438) (lf 17248805073)) (node (node (lf 1812127763) (lf 3424553) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 128656283091016) (lf 3288719403) (lf 3288719403)) (lf 117111747289283) (lf 1071983720075411622)) (node (node (lf 828746454143238280) (lf 3457383) (lf 828746454143238280) (lf 828746454143238280)) (lf 11363464596172608782356) (lf 981897982156300482) (lf 132507057873069)) (node (node (lf 12953329821) (lf 15704563818) (lf 12953329821) (lf 12953329821)) (lf 11584834534455803985946) (lf 1744981) (lf 132507192074417))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 128104984289445) (lf 125355600674856) (lf 128104984289445) (lf 128104984289445)) (lf 96716463925156082222497824) (lf 6913024067)) (node (node (lf 46732801122323) (lf 3522869) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 126458199326806) (lf 12819226791) (lf 12819226791)) (lf 56630687883331) (lf 128108474212521)) (node (node (lf 981871590655615122) (lf 3482023) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825623079) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 11476983971) (lf 12886007872) (lf 11476983971) (lf 11476983971)) (lf 1548349) (lf 1761367) (lf 811091))) (node (node (node (lf 9887797121271134814212) (lf 3293453) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 131953475846196) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728433) (lf 1603340847750594628)) (node (node (lf 7822230218758660702340) (lf 3408193) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849709) (lf 136354743648356) (lf 132503030849709) (lf 132503030849709)) (lf 8486466157489772093574) (lf 13355929156955920744490)) (node (node (lf 12684861589) (lf 3375485) (lf 12684861589) (lf 12684861589)) (lf 8120639513) (lf 16040845519) (lf 140203907735783)) (node (node (lf 88253503491431971867082756) (lf 16912539772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570810909) (lf 5704851481) (lf 140754200363192))) (node (node (node (lf 1695903) (lf 3277083) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 109964048269376) (lf 4094042157) (lf 4094042157)) (lf 15235326147) (lf 1062977070777794724)) (node (node (lf 963857191877664902) (lf 3244369) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3557187619) (lf 17047683192) (lf 3557187619) (lf 3557187619)) (lf 1044949476249747652) (lf 68726792478821)) (node (node (lf 12819095703) (lf 12482723845) (lf 12819095703) (lf 12819095703)) (lf 136901614280857) (lf 5839167571) (lf 9372026984762097385646)) (node (node (lf 8412526040113757855876) (lf 1786001) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472861) (lf 14967070927) (lf 141304358887615)))) (node (node (node (node (lf 873787397950718084) (lf 141304224751809) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 128653061865496) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117039) (lf 17181688016)) (node (node (lf 10134659219) (lf 3244331) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 17047289928) (lf 3154468903) (lf 3154468903)) (lf 125907840344261) (lf 128108608659625)) (node (node (lf 32437673631771) (lf 3441003) (lf 32437673631771) (lf 32437673631771)) (lf 103916265447603) (lf 5167996997) (lf 139104127639757)) (node (node (lf 2617548835) (lf 16644087928) (lf 2617548835) (lf 2617548835)) (lf 103916399648939) (lf 51132995624981) (lf 141303419347153))) (node (node (node (lf 1237127) (lf 3326211) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 136350717116456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208974138999439392) (lf 15504023779)) (node (node (lf 86321931657363) (lf 3473719) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 138552827412566) (lf 1450033) (lf 1450033)) (lf 118210990497987) (lf 136904835670185)) (node (node (lf 6241361947) (lf 3424627) (lf 6241361947) (lf 6241361947)) (lf 1396146674166186006) (lf 5436465223) (lf 62129856929895)) (node (node (lf 15235113123) (lf 14362001415) (lf 15235113123) (lf 15235113123)) (lf 68723839311931) (lf 122060220809414) (lf 1859795))) (node (node (node (lf 1417373) (lf 3244303) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 105565599039546) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545776) (lf 130307766132963)) (node (node (lf 2080579607) (lf 3547567) (lf 2080579607) (lf 2080579607)) (node (lf 106114751766697) (lf 131956831289446) (lf 106114751766697) (lf 106114751766697)) (lf 40136939708425) (lf 131407411962059)) (node (node (lf 2214846487) (lf 3473789) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 12396576851988690042896) (lf 140203907735727)) (node (node (lf 125905424130211) (lf 11274616849) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187757) (lf 122610245066907) (lf 208915598770236))) (node (node (node (lf 270353) (lf 3359011) (lf 270353) (lf 270353)) (node (lf 7315365933) (lf 125357211287616) (lf 7315365933) (lf 7315365933)) (lf 14161633475) (lf 1612345298024710182)) (node (node (lf 2214797333) (lf 3424597) (lf 2214797333) (lf 2214797333)) (lf 417811) (lf 1044949476249747592) (lf 68726792478765)) (node (node (lf 1318945) (lf 13422862408) (lf 1318945) (lf 1318945)) (lf 136901614182553) (lf 5839151123) (lf 62129856946225)) (node (node (lf 3154452519) (lf 15436226662) (lf 3154452519) (lf 3154452519)) (lf 9298023808194401697964) (lf 17114587351) (lf 140754603065534))))) (node (node (node (node (node (lf 548899) (lf 141304359002353) (lf 548899) (lf 548899)) (node (lf 6912598055) (lf 2080913) (lf 6912598055) (lf 6912598055)) (lf 1564735) (lf 140202699612375)) (node (node (lf 1450129) (lf 3326245) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 138551351017536) (lf 11879686309) (lf 11879686309)) (lf 55530505183301) (lf 128108608413863)) (node (node (lf 101715094462601) (lf 3391845) (lf 101715094462601) (lf 101715094462601)) (lf 12148170899) (lf 120410282221763) (lf 68727060930605)) (node (node (lf 106113677910173) (lf 1785861) (lf 106113677910173) (lf 106113677910173)) (lf 1116998273120665752) (lf 14295916691) (lf 1657386792661942320))) (node (node (node (lf 565253) (lf 141303956250817) (lf 565253) (lf 565253)) (node (lf 10920724719606218129416) (lf 98967321215016) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1144019871287689390) (lf 17181573280)) (node (node (lf 14161207443) (lf 3244337) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 128657088397396) (lf 11879702699) (lf 11879702699)) (lf 8412670170696942895236) (lf 136904835915945)) (node (node (lf 120407194837147) (lf 3285391) (lf 120407194837147) (lf 120407194837147)) (lf 101716973625493) (lf 6241755205) (lf 139104396091597)) (node (node (lf 3422871587) (lf 1187975) (lf 3422871587) (lf 3422871587)) (lf 105015911211163) (lf 12544200348022960848916) (lf 132506789224625))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 109963242962996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389089) (lf 15504007363)) (node (node (lf 117110136283283) (lf 3522875) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446957) (lf 16107913328) (lf 62126769446957) (lf 62126769446957)) (lf 118211393151171) (lf 9150666052579047833768)) (node (node (lf 6241361941) (lf 3408249) (lf 6241361941) (lf 6241361941)) (lf 3825639449) (lf 14966989007) (lf 61030076833871)) (node (node (lf 55528088969251) (lf 15436144742) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860061) (lf 5839167561) (lf 25233924152))) (node (node (node (lf 9961593105864873607174) (lf 3195157) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 125356808634426) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4765294659) (lf 130307766132901)) (node (node (lf 84023517438318590189256710) (lf 3293511) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855234388183685070992) (lf 136355146301546) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107132035271) (lf 1071986469458493610)) (node (node (lf 10805829787) (lf 1106053) (lf 10805829787) (lf 10805829787)) (lf 66524816023577) (lf 132505178595529) (lf 140203773485231)) (node (node (lf 125905692598437) (lf 12483436602) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021045) (lf 122060489179290) (lf 17181941996)))) (node (node (node (node (lf 1597573) (lf 17249067257) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 105563317338136) (lf 127005338443943) (lf 127005338443943)) (lf 4362592287) (lf 140202699579599)) (node (node (lf 1812111379) (lf 3326247) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 14631370824) (lf 15906218149) (lf 15906218149)) (lf 112713432342723) (lf 1071984270166999206)) (node (node (lf 101715631349897) (lf 3359079) (lf 101715631349897) (lf 101715631349897)) (lf 1482805) (lf 129206509461699) (lf 132507057873125)) (node (node (lf 12953329823) (lf 15435874309) (lf 12953329823) (lf 12953329823)) (lf 94902964506261946789871642) (lf 14698569923) (lf 132507192107217))) (node (node (node (lf 1613957) (lf 3162371) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 116559507521576) (lf 128104447402149) (lf 128104447402149)) (lf 1144019321196232862) (lf 6778806339)) (node (node (lf 1220629) (lf 3391797) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 17047388244) (lf 11745452199) (lf 11745452199)) (lf 56629748359235) (lf 132506789388457)) (node (node (lf 120409073901723) (lf 3408241) (lf 120409073901723) (lf 120409073901723)) (lf 828761849185206420) (lf 15906480331) (lf 9298240007368016167116)) (node (node (lf 11476967587) (lf 12080701492) (lf 11476967587) (lf 11476967587)) (lf 855787295844155546) (lf 117112082825364) (lf 9445818464107209818288))) (node (node (node (lf 368645) (lf 3195149) (lf 368645) (lf 368645)) (node (lf 10994736874783114616866) (lf 125356405981236) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171361) (lf 8634112179769926238370)) (node (node (lf 117110136348821) (lf 3277119) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494649641645491191824) (lf 126459138850916) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7896134315035445444742) (lf 61030076801067)) (node (node (lf 12684861595) (lf 3539321) (lf 12684861595) (lf 12684861595)) (lf 8120705081) (lf 16040714443) (lf 140203907735787)) (node (node (lf 55528357437477) (lf 16643981319) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311917) (lf 5839069209) (lf 17181909176))) (node (node (node (lf 1433735) (lf 3277079) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 136351925076026) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 1062977070778040484)) (node (node (lf 118208171532435) (lf 3342667) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466419) (lf 138554572243056) (lf 1466419) (lf 1466419)) (lf 114912455598217) (lf 62129722712165)) (node (node (lf 10671579287) (lf 11274616837) (lf 10671579287) (lf 10671579287)) (lf 136902151184565) (lf 16174948553) (lf 9372026984762366017710)) (node (node (lf 8412490009117514285188) (lf 14228267092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138589) (lf 68725718556701) (lf 16980476092)))) (node (node (node (node (lf 1335443) (lf 17249067201) (lf 1335443) (lf 1335443)) (node (lf 1035923583082487942) (lf 14630977560) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115691405487) (lf 14966988961)) (node (node (lf 5570224147) (lf 3457321) (lf 5570224147) (lf 5570224147)) (node (lf 3288719399) (lf 131954818023496) (lf 3288719399) (lf 3288719399)) (lf 125907840311491) (lf 132506789404901)) (node (node (lf 828750302635278472) (lf 3539303) (lf 828750302635278472) (lf 828750302635278472)) (lf 11363446580124630417428) (lf 1053955576194228418) (lf 139104127639781)) (node (node (lf 12953329817) (lf 16107044869) (lf 12953329817) (lf 12953329817)) (lf 11584825526706189451290) (lf 5704933445) (lf 141303419347177))) (node (node (node (lf 319495) (lf 3227907) (lf 319495) (lf 319495)) (node (lf 101716168319113) (lf 126455112319016) (lf 101716168319113) (lf 101716168319113)) (lf 11806208975238779568176) (lf 6913024035)) (node (node (lf 46732801155093) (lf 3359031) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 128657222615126) (lf 16040452263) (lf 16040452263)) (lf 56630687948871) (lf 136905372803273)) (node (node (lf 1286173) (lf 3539313) (lf 1286173) (lf 1286173)) (lf 4228276263) (lf 1062963875027697860) (lf 9298226494919463764140)) (node (node (lf 12013854883) (lf 13422878792) (lf 12013854883) (lf 12013854883)) (lf 35738222026805) (lf 5839052823) (lf 811059))) (node (node (node (lf 1286277) (lf 3326221) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 136351522422836) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 1603340847750594596)) (node (node (lf 7822230220957683957892) (lf 3440961) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783081) (lf 138553766936676) (lf 106114751783081) (lf 106114751783081)) (lf 8486466157489704943750) (lf 131407546245323)) (node (node (lf 846764701413228692) (lf 3391869) (lf 846764701413228692) (lf 846764701413228692)) (lf 35737953542185) (lf 8781650092566125297862) (lf 132507192058063)) (node (node (lf 88255274378863047984037892) (lf 2080775) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 95507501207548606221221916) (lf 8120868889) (lf 2072701))) (node (node (node (lf 1695919) (lf 3178785) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 116561118134336) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 1892455)) (node (node (lf 963857191810515078) (lf 3342673) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3557187603) (lf 17047715964) (lf 3557187603) (lf 3557187603)) (lf 936859236700815496) (lf 59930565189709)) (node (node (lf 14966579351) (lf 12483338298) (lf 14966579351) (lf 14966579351)) (lf 106115288604825) (lf 5704933443) (lf 9372022478413690945710)) (node (node (lf 1368103) (lf 15301640209) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 17114587355) (lf 141304358756543)))) (node (node (node (node (lf 1089541) (lf 17249050865) (lf 1089541) (lf 1089541)) (node (lf 31339370061863) (lf 131951596797976) (lf 31339370061863) (lf 31339370061863)) (lf 140200686117023) (lf 14899871904)) (node (node (lf 10403094675) (lf 3260715) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 117661971955796) (lf 4228243499) (lf 4228243499)) (lf 125908377215173) (lf 136905372803303)) (node (node (lf 32437539397651) (lf 3457387) (lf 32437539397651) (lf 32437539397651)) (lf 101716973740197) (lf 6241755211) (lf 139104127639725)) (node (node (lf 2885984291) (lf 16912523388) (lf 2885984291) (lf 2885984291)) (lf 103916399648923) (lf 46734814781461) (lf 141303419347121))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 138549740404776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421881) (lf 15772459235)) (node (node (lf 99516071190675) (lf 3522871) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622121) (lf 17047404630) (lf 35737416622121) (lf 35737416622121)) (lf 127007083520195) (lf 9150666052579048063176)) (node (node (lf 2214830101) (lf 3473779) (lf 2214830101) (lf 2214830101)) (lf 1396149973103722518) (lf 7449747535) (lf 62129856929871)) (node (node (lf 8338730055520019054755) (lf 14362402902) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504365) (lf 122060220809366) (lf 1859763))) (node (node (node (lf 1679517) (lf 3260687) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 109963645616186) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545760) (lf 128108474425541)) (node (node (lf 5838675991) (lf 3195205) (lf 5838675991) (lf 5838675991)) (node (lf 132503030833321) (lf 136354877866086) (lf 132503030833321) (lf 132503030833321)) (lf 5436416071) (lf 131407411765419)) (node (node (lf 4228128799) (lf 3539325) (lf 4228128799) (lf 4228128799)) (lf 66524279119913) (lf 114912858317001) (lf 140203773485287)) (node (node (lf 99517413499043) (lf 11275477032) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187741) (lf 122610245001371) (lf 208915598639164))) (node (node (node (lf 401425) (lf 3178789) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 126456722931776) (lf 11879686315) (lf 11879686315)) (lf 8338874188302428700867) (lf 1612349146650951718)) (node (node (lf 88520954929301) (lf 3277149) (lf 88520954929301) (lf 88520954929301)) (lf 3959840803) (lf 1044949476249731208) (lf 68727060930661)) (node (node (lf 35736342749213) (lf 14227767301) (lf 35736342749213) (lf 35736342749213)) (lf 864792845361676440) (lf 12470386349580669698066) (lf 1657386792662171728)) (node (node (lf 56628003282983) (lf 15704342545) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401697948) (lf 14967038111) (lf 140754602934462))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17249067261) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4362592315) (lf 122610245099679)) (node (node (lf 1712273) (lf 3162407) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 17047224384) (lf 12685025453) (lf 12685025453)) (lf 55531042054213) (lf 131407143526599)) (node (node (lf 88520954912905) (lf 3424613) (lf 88520954912905) (lf 88520954912905)) (lf 12550824099) (lf 129206375243971) (lf 68726792429645)) (node (node (lf 10805829789) (lf 1785989) (lf 10805829789) (lf 10805829789)) (lf 1531963) (lf 14698602707) (lf 1657386792527724592))) (node (node (node (lf 1122437) (lf 17249018049) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 102265856147496) (lf 97318121824421) (lf 97318121824421)) (lf 1144019871287689374) (lf 1859683)) (node (node (lf 12013756563) (lf 3260721) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 131955623329876) (lf 11879702695) (lf 11879702695)) (lf 8412670172895966150788) (lf 128108608430249)) (node (node (lf 120407060603027) (lf 3309935) (lf 120407060603027) (lf 120407060603027)) (lf 103915996881045) (lf 7315628109) (lf 139104396091565)) (node (node (lf 6644129827) (lf 10201653272) (lf 6644129827) (lf 6644129827)) (lf 102816351084699) (lf 117112149942421) (lf 9445818464107210014928))) (node (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (lf 141300197744825) (lf 15504007331)) (node (node (lf 99516339658901) (lf 3178813) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446953) (lf 16644784248) (lf 62126769446953) (lf 62126769446953)) (lf 127007486173379) (lf 9150666052578913616040)) (node (node (lf 6241624093) (lf 3424633) (lf 6241624093) (lf 6241624093)) (lf 8120639541) (lf 16040730831) (lf 61030076833839)) (node (node (lf 55528357404707) (lf 15704342535) (lf 55528357404707) (lf 55528357404707)) (lf 35738221977645) (lf 8120885333) (lf 141303956185273))) (node (node (node (lf 1302673) (lf 3227925) (lf 1302673) (lf 1302673)) (node (lf 1053944578930204834) (lf 126456320278586) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033730115) (lf 128108474179749)) (node (node (lf 87421443301523) (lf 3162443) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855301943827497320592) (lf 138554169589866) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 114912455614601) (lf 1062978719843958954)) (node (node (lf 10805829783) (lf 1089553) (lf 10805829783) (lf 10805829783)) (lf 66524279021593) (lf 16174948559) (lf 140203773452495)) (node (node (lf 125906229469349) (lf 12885426193) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 120410617757850) (lf 140754468831420)))) (node (node (node (node (lf 1204359) (lf 141304358969537) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 109961363914776) (lf 127005338427555) (lf 127005338427555)) (lf 4228341807) (lf 140202699579551)) (node (node (lf 3422724115) (lf 3375401) (lf 3422724115) (lf 3422724115)) (node (lf 15906349229) (lf 125357748158536) (lf 15906349229) (lf 15906349229)) (lf 117111478853827) (lf 1044962122311188646)) (node (node (lf 720660063086346376) (lf 3408231) (lf 720660063086346376) (lf 720660063086346376)) (lf 33538661834789) (lf 129207314800843) (lf 139104396091627)) (node (node (lf 106113677893785) (lf 15436128358) (lf 106113677893785) (lf 106113677893785)) (lf 11584834534455804051498) (lf 14698569875) (lf 141303419363561))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 117659019165736) (lf 101716168335497) (lf 101716168335497)) (lf 1581121) (lf 6778806307)) (node (node (lf 29138736029715) (lf 3424565) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 14631485526) (lf 12819226795) (lf 12819226795)) (lf 56630151028807) (lf 136904835899593)) (node (node (lf 120409073868947) (lf 3441009) (lf 120409073868947) (lf 120409073868947)) (lf 846776247694688404) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 12013838499) (lf 12482723847) (lf 12013838499) (lf 12013838499)) (lf 846779546229620890) (lf 117112082825364) (lf 9445818464106941382832))) (node (node (node (lf 368669) (lf 3244301) (lf 368669) (lf 368669)) (node (lf 96218878664867) (lf 126455917625396) (lf 96218878664867) (lf 96218878664867)) (lf 141300197728441) (lf 1876069)) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524526761) (lf 128658162139236) (lf 97318524526761) (lf 97318524526761)) (lf 8486430125394151096454) (lf 13355938164705535475786)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (lf 3825541145) (lf 14966972615) (lf 132507192090831)) (node (node (lf 55528894308389) (lf 16644104312) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311901) (lf 8120885273) (lf 16712007864))) (node (node (node (lf 1695879) (lf 3162395) (lf 1695879) (lf 1695879)) (node (lf 7315234859) (lf 138550948364346) (lf 7315234859) (lf 7315234859)) (lf 13624713411) (lf 1044961022799544484)) (node (node (lf 711652314142883974) (lf 3178833) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 434227) (lf 17047617648) (lf 434227) (lf 434227)) (lf 128106595131529) (lf 68727060930667)) (node (node (lf 12819095707) (lf 11275378728) (lf 12819095707) (lf 12819095707)) (lf 101716973658265) (lf 8855378520966094717072) (lf 8855513644349823500462)) (node (node (lf 8412526037914533249156) (lf 14362001425) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472885) (lf 1567303803253391388) (lf 140754468831420)))) (node (node (node (node (lf 1597587) (lf 141304224751857) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 125354526933016) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691405471) (lf 17248805025)) (node (node (lf 5570256915) (lf 3522857) (lf 5570256915) (lf 5570256915)) (node (lf 4228259887) (lf 136352864600136) (lf 4228259887) (lf 4228259887)) (lf 125908377182403) (lf 136904835916005)) (node (node (lf 828750302635262088) (lf 3359083) (lf 828750302635262088) (lf 828750302635262088)) (lf 11363464594523139899412) (lf 1053962173398221003) (lf 130307900350669)) (node (node (lf 7084274890716363292816) (lf 16107217008) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105016045559979) (lf 5704933397) (lf 132507057856721))) (node (node (node (lf 581639) (lf 3260675) (lf 581639) (lf 581639)) (node (lf 128105521160357) (lf 128654135607336) (lf 128105521160357) (lf 128105521160357)) (lf 11806208975238779568160) (lf 7181459523)) (node (node (lf 46732801187861) (lf 3408183) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 131955757547606) (lf 16040583343) (lf 16040583343)) (lf 98530627489893313900199942) (lf 136905372803241)) (node (node (lf 2214830107) (lf 3359091) (lf 2214830107) (lf 2214830107)) (lf 1396149973103820838) (lf 1695823) (lf 9298240007367613317292)) (node (node (lf 15235080355) (lf 14227767303) (lf 15235080355) (lf 15235080355)) (lf 35738222026797) (lf 47834326425623) (lf 679987))) (node (node (node (lf 1417349) (lf 3162383) (lf 1417349) (lf 1417349)) (node (lf 129204227498147) (lf 138550545711156) (lf 129204227498147) (lf 129204227498147)) (lf 106115288670369) (lf 1603336999258325028)) (node (node (lf 7822230220957885309060) (lf 3473729) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849705) (lf 17047519332) (lf 132503030849705) (lf 132503030849705)) (lf 1646665) (lf 131407546245291)) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (lf 35737953542169) (lf 1712209) (lf 132507192058031)) (node (node (lf 95119098552483) (lf 2080903) (lf 95119098552483) (lf 95119098552483)) (lf 95509714830349899919622172) (lf 8120770585) (lf 68726792364093))) (node (node (node (lf 927837191354318982) (lf 3211553) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 117660629778496) (lf 4094009381) (lf 4094009381)) (lf 14161600707) (lf 1612349146651181126)) (node (node (lf 1253401) (lf 3277139) (lf 1253401) (lf 1253401)) (lf 483379) (lf 8560226109437932765320) (lf 59930565189677)) (node (node (lf 14966841503) (lf 12885991488) (lf 14966841503) (lf 14966841503)) (lf 136902151184553) (lf 5704933395) (lf 1974385)) (node (node (lf 2751782947) (lf 15302008932) (lf 2751782947) (lf 2751782947)) (lf 139100905971869) (lf 14967070879) (lf 140203773386943)))) (node (node (node (node (lf 73733) (lf 141304224686273) (lf 73733) (lf 73733)) (node (lf 10920724719606218145828) (lf 136349643374616) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200551866543) (lf 17181687968)) (node (node (lf 12013707411) (lf 3309867) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 14631469140) (lf 4228243495) (lf 4228243495)) (lf 125908377247941) (lf 132506789404873)) (node (node (lf 32437673615379) (lf 3309933) (lf 32437673615379) (lf 32437673615379)) (lf 99517816152213) (lf 5436448837) (lf 139104396091621)) (node (node (lf 3422855203) (lf 2080773) (lf 3422855203) (lf 3422855203)) (lf 103916399583387) (lf 6241820741) (lf 132507057660081))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 8560081976655523119240) (lf 17047027752) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421857) (lf 15369789635)) (node (node (lf 117108257235091) (lf 3359035) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446959) (lf 15302606948) (lf 62126769446959) (lf 62126769446959)) (lf 118211393167559) (lf 9150666052579048063144)) (node (node (lf 4093911069) (lf 3539315) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 7449731143) (lf 62129856929839)) (node (node (lf 1351717) (lf 1785863) (lf 1351717) (lf 1351717)) (lf 33539064504349) (lf 118211594469526) (lf 1728691))) (node (node (node (lf 1679533) (lf 3293455) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 116560715481146) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595480224) (lf 128108474425509)) (node (node (lf 2080563219) (lf 3162439) (lf 2080563219) (lf 2080563219)) (node (lf 132504104607917) (lf 138553901154406) (lf 132504104607917) (lf 132504104607917)) (lf 114912455614661) (lf 129207851638955)) (node (node (lf 2080595991) (lf 3383707) (lf 2080595991) (lf 2080595991)) (lf 66524279119897) (lf 14027448525) (lf 131407411994831)) (node (node (lf 125905692565667) (lf 12080021521) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472891) (lf 120410684874907) (lf 1711436585126035516))) (node (node (node (lf 663569) (lf 3195173) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 128655746220096) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 128108608643271)) (node (node (lf 84122774184073) (lf 3342685) (lf 84122774184073) (lf 84122774184073)) (lf 3959840787) (lf 1663051) (lf 62129722662989)) (node (node (lf 35736342749209) (lf 14228168788) (lf 35736342749209) (lf 35736342749209)) (lf 1116998273120764072) (lf 14430150867) (lf 1657386792662171696)) (node (node (lf 6912548903) (lf 16643981329) (lf 6912548903) (lf 6912548903)) (lf 9298023808194401632412) (lf 17114587343) (lf 1153061708313116862))))))
set_option maxRecDepth 524288 in
private def p2449879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3386375866c99bf0f043ee4cdd86b21f1266dc5810f81336635b87c8928f1f1437e894699af18a46434cd5970e254a669c95f125533463b986e0999f032c08b4ccd928e1f12665c7dd17c72f8c4ac4cc98e7618c433b4cc785de0c42660c0ad19813316062832e99870dfc0658384998311fc2d64cbf99561f0265ec1cf170530ce61988b49977021c04288170d3a1eba65cc6970ee532de3758652996b02d418a4cb383fe19e2658c1ff0f7219e45dfcbbf127122e64a488b8922325244884caf839e0c445d68b84995b190c3704cab802a005c3264ca98c761f02034c2c70445019e3e6843d00d2019c1f28422994f0b1c3bf4ca583621f02651cb570ca9328639887ec993f18ac32a4c9d900a1f9246cc64d0f81211642288d89937037464cc2f706712c165828906992f12c433d4c958e7219e2649c4850ca532462bc882e991f0374646c4070671322e40e87e499131bac3f64c8783fe19ea642cb2106711bd631586f50912194a641c6f30fb5320631586ed0ca520c64a8883090b321640324c7f84ee09c421d4c7d85de0ce263dc6f3162131e61da8436960f0d6417883b50621212e4258052928f2c1c4a34c77890e194a63ac40507512cae2fa89f2905f20bc5954c7387961f72473c0b50625207e4a788e687fb11bc29584a687f70ff402d83fa8e4f207c3934c71814603ba1f8c3f307e131be298852f0cd531b63ab820f0d1931ae39487e498d3064c30f4c438996310a633c01909921a2c3478757042131963ab87ae98c300ec01f85c313791cae3f287290e563182631c63b0cdd1c9e3f287270e4a31860308c5f87e61fa262ec375032a045262dc3ef06553166260868a98af17e430d4c5592961f12629c0cb02213146248866e989f1ec415587a6989b0b6c1224c4b928a31261a687c4988f08241204c458bf212fc2e04c438eaa1a2a41fc8ad107e31064a287c4987f12742d84c3d83ea0cda61dc3730f9530e619f87cc986f0cfc3e74c358e9a2da2619c95f120530c60ff8220985f0dcc3e64c2d86e61f3a615c2c7044930a65c38902919b217449288cc984f18c4612c4b10ced308e31e87c098430da45ec4bb986d22ee260fc30107b20ca2430c36905c2116241ec065107a218260ec3c10721306e3de86e297e7161c5f94c19931a30344c44c1788da133a60ac3e50fd9304e09783b098231c840304c0f87de1fa244bc845112d224e4a48892981b00940118ba0981712743354bf18e4a2fc2604cb05115d301e3148676980b18a433d4c03920a2242600c60d17ff1d9c3fc4bfd89861a2a5dac7fb176a1ff25fdc2b300ed2fe634e87c8918f2fd446943d7918e0f5a5fbc36d0f992ece5d987c497eb255c4564bf38be216f2482c95712092fc6393806097df17ec3fe4bed8d6a1f225f5c4c30b812fa624c85a897cf22d44af88d097cb240c5d048419082251a437c94f10dd211e42389430f892f8e42089470f892f8635d8bae97bf0ecc3f44bdd86020eaa5edc6fd17052f66170846097af252c4898678912b0eec3ee4843908622525eac7b91156257c49b4bd38be2178a5e8c72b00c12f3e3528bcd86ee1f2a5e5c7530ff52f264a28bc792ae25525e2c8270f912f0e2fe85bc97832c7c4554bbf907e243a5dec57f177717ec2de4bb985c2118a5dbc5810bc522ce42288b2976b183c3ad807687e30fc40304bb3928a255c4568314976320643e648f992ae23e25d7c3710f9d2eb648488b097571bf44c44ba9970e250a5d3c947129224ba5d2c6050b852e8e2578676974318a432b488b9282222a45fc847117d2e7e011802106292e762618b9497371a5c3e44b998bfa188a5cbc4c30d1d238e4a088e2972b15fc2df4b5596aa22b25c9c69d1723208c3e44b8f89861a8c34787bb0b7d2276439892511392e3617883c106212e2e177834303fe0c545c4c67b11562e1e4af890c970b121c32b4b838c5219525c0c80d0f992dfe2bf85bc96fb0a4c1254b7b8cde19b4299872300c12de6337866d0a6612825b5c55116d52dde3b4855100ed2dd613086e896e718ac37686d096e3082c352868e96df1d2c3744b6d8c561bcc367491792a6257c48b4b6b856e01da5b4c80b0ff12d9e12d83b096cb14b42f3488f8cf2087c486895f111d2d8e29687e496c31efc1ce85e296bf191c3e04b5d8c821f025adc75916b320143fc4b57920a2d564ab894496a7038c0708b4c96a30cdc33c8b4f9176244e4998912969b080c1028b0b9616001a5a5c6bb0f912d260df8670968f10843078800968b16143e04b43825e178a484c84312112d0606e8338967f07fc19b4b3d8c16182403b4b3b907e22b41894b398c861f02419c833016620c40034b378ce219ac35881ea964b001c0e88b24966b0fa458c4b338dc61ba4147852d00c12cc63b2876300ed216642c8b2f80a62136419884c965b1cec33c4b2b905a001a594c6490a221b9a593c007164b014c416894f10952c8e19b8b2192862c7e4af88b4963b200c3fd4b1b892616a258cc71d0e36018258bc50f0c12178258ac30107b20eaa589c6fd16230f2c3ed4b0f898616ea586c50b08f92c2e032883112a22162584c85900c92c1e3ec8b0590822562581c47308de1b82580c20b0d1d2bfe24b85ac95fb032c2d64afb95f22bec1a8834d03ce28a257dc33f06522be61a3834d14852bde098800900c1) (q (ReplayFast.packedGroup 6 0x1f416441d38046074a0eac02303a9081e01a8206896f00dc25b448b804a122a2adc07f0ab52dc63238b708087007c0214dc58d5e1f3a6cdc27f1b35370e1b68c1e810b02146e14d7b86d235ea60bc03f182d31c601d8c7089ab00fc26a44cd807e1332268c03f09a1134e01f84d2899f00fc26744a5805a1292025c039009515be043856e819f00a406740d38052034a068c02901a1035601480d485cb021417242e3810a0b8a174c08505d10bae04282ea832f020c0cb40478072011a024c03900912df61358b7c96d700fc5b540ef807603ba079c03b01e503c601d80f0842b00f410a4211807a084207ac03b01e9128601684a081af00a406b42e7810a0b9a0f9c02b03e5084e01e8212842f00f410b44a7805a129a251c02d094512a601684a883e300ac0f841ed805607b20f7c02b03dd07ae01581ea9a4f14ac69343fd805a0ff2416c6290c6618d400381d5105a253c43e4dc384fa0b9a6e0c05f080536fe28785e09b7b157427a4d65904a35926ddc1950c4936e62a1861a9b6f0f7c3f44da99b522a226dac50f0c861d7c3704db38d4a1f3a3f5c7eb08322ab26d7c50f0aa936b625f8da18b0e16ea499c34516812476499891c9b1f130c2794d89808a045a457c949115d36064a2891992ae24626aac25105712cf624d8672966325544a249ed82e20eaa498c56b0c4122d6388871300c1215e42b8064915b0a0c13247eb955a36845548d55151236bc6c48da1155235546d68a47068e1f144a2894b1286255c499895f115a24c445a8bef153a363c15d82d505b636041778b3d0f0a1dfc2ab86eb13da1fac55549ed8dd626e44f6897f0dfa1bbc5508aa51b66063403b8b310bfe1ffa6d9c45d07660f741888061037e36cc59886010c41363e17789b913da25fc22d8461076606541888a11009206fc06e8d8f047536ce31e86e10a5619c26d6cda1155236246aa8a8907b211740ca8dac9b630a8c15083369b5f0dd46d6c5d7142136ae0a2831290a7014c48088529b53172c54e4da78dd619c26d2c6ef0fb5368e3d485310f5d368641383770f99367e1d98d5a9ab335643be4d5f8d621f3a6aacd5f06ee2aa41ba8a111b1235545564d9d85c21ae46ae4d558b9e3552418c831000d35566aa8a9c914712ac2e0484d8592014c42688a29837306c1d44d75852e0a5419b4d6d815a0c4a6afcd751abe28446b68d9c91bb254446e4d6d9b121f426afcd891aea16cc3e88d5e967b26e44f68739167a1ffa6afc04512fe357c6b647eb87be1faa6cec5cf1551357e0ca81171abe11726cdc1ad03e1366629e87869b2f12ac27d4d95836a06cc1d44d93808a045259ecb3d153d25564ab89550fb5357e04d8d5e9b231d744004d8f83ea0cea6c6c2030c6a19e26c5c5690c3923363a0874300ca23342094d89902a2ab26c3c2610751361618083a89b0714c427a4d8185c22a9a6bfc81517dd35f63778aa49af7079c60f4d759aea2ab26bcc4bb0b7535de1a387c49aeb2a7440a8d559aaa1ff26b9c605100135c62c387c09adf0d1c5234d6d95522a742e78a111ad7011462e4d698b962a226b3ca9d0b9e28426b2c6b70f95358e1d987da9ac31bf43ed4cd38dfa356a486ccd312191f4635d87d09abf0f641ee80d49abb20a42b687ae9ab71dfc6acc7db178e24b26abc49b0cd52cce1d883a9029a2cca6aac605153d304638a86e28e5f1c8c608472d8e5a017c3974cbf815232fa46fc94f11bd354e02e805b0e6135462c087e9176e353e2f0828f029a2d8c03044278c7613043474425884e01c42124d4d856209926a5cb550621352602e805f07f1351e3e28ba90cf53516196832902a603426a1ca69077629fa5bccb7918c300b4337406798c227040334d41869234f617b8bb5880e0cda4fdc2ed0f81019e4fd806710162ed44058d3d0eb634fe2fd87f8927324e43dc4d3d80ce27ec67a880b17da01dc30781731a7a162426785c09a7b183c69dc1730b7931864fd8067101616cc30285870ffa1fe4630875b00ee34de0b785e299eb202c5fc4bfb807a2fea65dc75b083e1fea4fdc60d16b527de16b875b0f5d27a635487c893cb270403b49dd8afe16aa033c80b010a021c67a8c9d0fd227dc37583b313d2279469b87fb19761ebc4fd86b713ba019c4f082f11a730d0c699406780ce1fa269bc80b1a7127a640587e90766327437583df07ca27a44f08d371a731e243e44d3799ea27dc0438085101632ec3d789fb0d6e27741778d35868234ce0e78d29197934c64e780769a5f178c2f2847b0a2934b6314862b15b134ae6018220977f12c43dc8bbf0ced215e4a788569a532eb41884d2788de1452614c6771852194a692c02902a62fc2691c029005a16ba690c1530b55347e1a683389a3b0bc41884d1b90161f2268cc6f30fb1345e16387869a2b18a46714d13864a19ba47dc94911f534463ae87f8920f25244834d0f901e1f32686c82517ed342e36f85e8908f211c45a48bd91b622f2684c6df0761341e05381309a0b18a437e8c769a0720143a987f89a03082c3464cff8d2e1a3267ec4c90b7533ee499893099f320643114cf7860a1f0267ac71f010e021440b86a90f6133ce2bf85ba99e318ec0f3869b0cdd33be2588c0699db1bb464f4ceb86722d4c19b485b90b60192674c6950cd5339e2bf8b0e99cb1bbc3ec4917922e1b42671c6fd0ca5) (ReplayFast.packedGroup 6 0x302418942c385861c143bf4ebd8d2e1f3a470c8e1096d38e61da8e389d77379c2f34eb39d66178275cc89904993ade06c8847908e0ce275ac64b0f813ace0b885e69d63052c04e80ce9d5f07fc3e28b211c293aa61788ea89d5b1a645fe4eab8e2a1fb2754c3bf1b553a9e12386e29d4b0f0c3ed826f071d25963848964964707fc59187c493c327840078013002224ea751c49d18c53a862bf85ac852f057c049812084470a5c1114e9f8bde20ec47e4e9d828a20fe41f83129d3700444804e998022252274bc0ad13b93a56365824c9d2712742d44e9183862c9a747c4970b5115f600180050af93a3605b83169d17244c42a4e898c5232ba743c69f17f93a162ba857710613a0e31e866c9d0318ec71884c916f139fe0d982629cfb15cc55e4e7b880e2a1a73cc4c30b7d39de1c88e758232178a150c2990542087a739c4870cb12276090889d049939c605a8e6f9c4225aa736c5871a9d39ae2ba863710bd39a632582570dc5399e2b9885e9ccb0bc41df8e63816e0c4a730c013001e00f272fc04104453916337866b0356391272ec08d0241396e31e87190ce1396631d86950cd9395e0e7883f1a3939560e786589a9f1fa43f28d4f0bc5394e2a58d269aa31fa43f2828f0b02348c6a88e5102a601845b185e7013a379a728c5810b55393e3a5868a877b0d7417883bc8b3b0c543d9859d0cad2f065e089b09c9b06b43384e4b8aea15dc4174e4994f61a5c53e4cc1839e24145fa865719820c52723c66f0cd6391614681ea9c870b1c21a43bd877a39060e583109c7f1c543f24e3d858e1e1271dc6af0f9138e61638355086938de34b86af152138d61bc87d29c67048405c886710e138c631d86970d1538be2c1849708f938b631d866a9c570d743e24e298c562302713c9a1140a2ba470f8a8693e71a8c3e449e593e62792712c2c71339388e314862b15821d745614e2186f21f3270fc7e50fd20fcc58c4e1d8dd61f92474c83511d1386e70d836306b2289270dca2906ba290a70cc7c51c2f0d441a38a2493630ed44d84e1585ee0cda709c2530dc9384620383bb0869383e1308b329c1b29a453f84070721382e06683ed065538261a98351140d381e0b881329c0b1cbc0308e03893e19c2700c2b1056a06f26ffc20f0d2537f613088b50dc537ee45a86e09bf301d42a58df78dd226941314df5807e00ec2df4df382ea03ca6f8c54f09a937be039854f01de16fa6f2cde51bdb2ba43798ad69bd72ba45778ae11bd31cec3674de782e204c26f2cae91bbe2b5a6f1cd2d0de6194a6f0c93f124a377e31586529b37366c57186f315a131860158c6099af2b5c51f8cd715c1377601580290659376e3258dd986061f026ebc78f0f2a1b826eac5830c921f026e9c49909e937460ba80f49b9f1914345408186061f040d88328809302040244dcd86920d2c5034d9b8dde1bf45674c6781ba28525a2c30516892d4e2378493138126e600a83051371275e1e086fd137a30243ed49d380ba04c24e7c02b00520cc24e5c03f007a1a4a4e4c629138b07fc4e1c8c10cf616de2db833a93831b844d28736934706b44d149bd839e2e324dcc0c5136b0cb4195828b03d926ce35187ce93630bc41aa89ad839e0c424d5c407069210d24d3c51108f9269637082830dd1268e13f81ea933b0bdc203834903fe0cdc4c3cbe7086925960e68b8292c319145a9401b932e006a4afc98312c1255e4bf895e92a325dc4ab494f933a25424a4c99b129d25064d08948927f264c4a0493d92f624fa49dc971127924e64b5893a926f263c49c4925931624da480c96f124923de4ba890091d7261c47b407792d201da472c96911d5233e4b388e48073009c01c402f92c600ba042c01d119d01e60158d9a80970a940424049804e012a023c027008d010e0138048806301e4018804280ef259403b4013802601da008c01100ed003e00780768037272c00d4961937a006a4afc9b90035255e4d9801a92a3274c00d494f939e006a4a4c9d7003525064e4801a927f26d400d493d935a006a49dc9a7003524e64e2801a926f270c00d49259356006a480c9b1003523de4e0801a91d7269400d48e59346006a036c06d003501ae035801a807f00fc00d403d807a006a01cc039003500be017801a919f258400d406f80de006a01dc03b0035014e4678052800f233c0034885919e2212446c8cf1119019648080649073240441c48db920223aa465c90111c9214649288509077249441d4837924a20da453c925114d20d64a0883491032504440486b928221aa433c94110cd21fe4a8887e90cb254443248c5929e232a44cc94f1131221e4a7888690bf252442f48c192ae24e243dc957118121764af885c8353257c0d4409991b60262431c8db11891ee649f87b890bf24ec3dc485d926e1ee242ac93d0f7115f647b857c835321ec0d4409990c60262032c85f00c9214642e806480a72154029484f909e014a41dc85100a5001e41d8006907320e40034837906e001a41ac835000d2dd63258b74985318a46144b538026319a019c03316a52d3601a8b4c997f029c65f482d804620b26a3c6291a8d372e39d8c269b930dec3e844278d32109a6e3c6b11799364e1bd8d9298db191c6364b77807e2dda072c03301c90b3603e82cc96df190c5b742cb80fa0b2a0c1c07b030502e601080b88593))) (q (ReplayFast.packedGroup 6 0xbb435786bb0d461ad43e6898b120224dc00d833f039e2e244858cbd0dd61f9c1d983111f1222c40ff8977108630de163821e97130cfc7c3897f05da225c4598315016a39bc4bb82c703fe087a4d6cf8712fe0bb4006800b001226b45c48c37127a1abc35d86a30d6a262c48089370036073c37e8b83134234cc48583cb1166254418a880f1ce130de7db8f8712fe003400580090f9a30dc1e589511a53174c7374c379f0e25fc61b898b090e2e244d682ed001a002c0048e8900361bf46f786a51202073c6948e549bdf30dc26b89ad1f7a1b0261bc4d7135a3e5434b86b11f6e1f3461b8f950f7e00347108c6198c216f42dd8c7100e6133a630c7bf001a00246f785fd099e31c42df4c37861a1efc4b489a117de17ec2de85bb0ff20df40758b6a9717341449b4b89867e003400580090f9a2e244b5834112a23ce44d04b89801a002c004835712a2203c4d049ad986e1ef4630898b1f2a3e1c4bf82ed005a009c006800b001226b427c87cf0956130c49b8629171602d44b5837b06f224044bb81cf079607fc5c48310971718a4006800b00123ebc48081cf17153ebe7ca87bf001a002c004837b11d617c42f18f3717e526b64bd89ad116224247d7896f0f9e3ef67c3897f001a002c004837b1f73174c49c4faf8f7a31844c58f8712fe25ec243800d0016002410c81cf1caa2e8437586fd0de6263c4cb893f0e961b8c7d6c68d055a08427d4c62d0c5e2c9a4d6c7bd18c2262c7c3897f05da003400580091f5202d44b587cf06f20dec4bb8901079626b27d4c2ed001a002c004831307962f144a84f95801a002c00489831f0e25fc7d6800b001200347ca893b1f0e25fc7d78fa9129e0bb401480271f6a0de44bb83cb1f6e1f247dd801b1f7205ec0878dd101ea05cc3fe89a09f771aa4744898a9f733ed40058009001a3e5449d8fa9129e0de44bb83cb06f624047c38faf05da1ef402c802b058e10ec46a88d3115e2f1c18881cf13163b0437587da9f6f20344d04fb5801200a401381171f67044c0c580f49f2b3ea401480271f6625ac7ca83731e593ece7c38fb312fd26ae16389aa9f6717244c14fb1904e2fda7d7c33f170226827d4c8190f9a0034005800911d63ea42fa89a09f5b172449c4fab839e0b1c7a788d508693ea6004800b10321fa418d830b001a2d844754fa7801a002c00486970d3a1a944c5801b1de224027d2c7151d813e8e30588ea9f4318244754f9f8d1a1a4c7cec6a309993e6e40789509f33106440787fc9f2f1bf400d4e89801a002c004869d0d6e1ad449b89011d1225ea7cac05700aa0c041b983ff139d3e4e2448483164d3e4637586fd0ce2262a7c7c85d12a53e362a585e69f1705bc2114f89801600241f783df06153e1e3df8d229f0b18144754c9f83a2327a7c1c7190e2e01827c0c0cb06553dfe02e805b0e6911de23b854309a92c2e25984b516153df61fa83f700c13dee19c8f79917a1ee26a8cd510fd23dde3f283e707d214cc0304f6785163d9a7bac1290bcd3dce2e68a229ee317245114f6f90be25643ed4f6d88da13527b5c56d0c493da67288aca9ecf05342014f65921e19e27b1c33916772cec45b4f6187560a041d84f5f85de18a465e8d3303fe240c1e58b87163e19e419d833702c623327aec3bb1c493d6e3be8ba70f893d660b2861c85370a6c0d1824a915b2f741d782af11593d5e0f3866c9eab189c3dd8f1f0ca53d4e6538f51920a24b2778c62b1de233b279ac3391e6a103442b48f58fb61f641e783cd0a4223d27a7c907115e19547a6c7b506213c0e3f287e9051e3c0c03085310c3618942268f4b82d6065a781c15102a63c0a7a4cef10ca53d1e0f387190e2e0ca4196815300c12c960e48b249c9f190c7274f4587a21c243ed4f438c5e0bcc4604f4189ba1df279fc90d0efd3cf61b58c1e9e771d9c4004f39901e388279bc16d01dd3cd619c829f06752cb63188b2c9e67199433385349bef1ef46fb4f3189323b12797c011002600ea796c195022d3cae2e98a969caf0d7472b4f298e961a32793c029005a16c262bc56718ad3c962df854f182d3c8e2eb85cd15713c862eb8a889e3f11fc2d44f1d893e33a278dc56b0c493c6604d80ce9e2f0b7c3d64e6d8be239b278ac81d0fd13c4e5aa831284db0674136824c834306840ea4ce1837e3382788c8270c353c3e4138e209cd702b472848339cd618e44194f0d8dfa1df2785c5c7156d3c265548e51158d3c1e431895c9e0b1f1456348e786ae239a781c8190b62189430f85450a5e1f24275856e9e0315cc5164eff851e0fe277ec4e108da128a77dc8b1121233b60e78cec9df3209c71d4ef78bfa17e47304ef58b8e28b2779c1950c3d3bc648488549ddf2a3c2e88aa09ddb073c1104bd18e522f42775c48719013ba62e58a8c9dcf171455448498b26212470f4ee58bae286a6b4c5c71ad12126014802d0b6225fa018c84900613b8e31888c09dc3171c5534e8d8be2187a47ac55b00a623d21dfc2f1077e3a32756c63b1d593b7e284856e9dbb171c53a4edb876a390a76cc9b1157d3b5e2c08e929dab386c3e243c387863b4e38287da9da309e43ed4ecf83fe38520fcc63503f219e2766c5a91d9711bc764c52b09453b1e31b88349d8b15fc2d44ec38c522b8274ac0c90b55069e0d38e949d8319b433886af09413afe1ad88e69813) (q (ReplayFast.packedGroup 6 0x3a461778341081a038c19c4e6383963a421e4c3c91cc531e61a0840718f12ec615880770ec609925c5c009001600345c58bb09fb3151c03b4fb79c0e01dc15883b097170024005800d1716260c01485c91fb2255a5c5cd2312fe02d407b82ef0b6a25dc1a0830d1fbe0c4c5c5898b1f6e3f863e687c90d620df27efc00d001600241d983cb129e387640c87e89717348c4bf80f7061a16d44bb800d0016002445888af1212256470e894f1716208c589801a9c3b22c448480f70b6a0034005800910321f343e4837d0d4a1aec49b897b0c52121c70e86529fbb1bf43f04b8b8b6a25dc1e582ef06820c34006800b00121f343e4837d1f761ac435d86a50036262c5c5897a9fb70f7c40d87e89fb339444754f6583fe3d927ebc8250d6a1f4a604cc090fb53f5610886929fa71c1c72a85250fb13f461e88ed29f9f16042d74bb197620024005800d0baa2522691c57f1a453ee6315863113162e6c4c745b58b6a2682796c5eb0fb12ec679389568b6b0034005800917623cb42da4fa188ce14022dac8150b6a1fea7c3c8bd06753e1621f87e89e5b106c20e8fa100ed2ec62da89cf902a1fe24c9c4450c3d232658f833a87ab20ec46483d492eb182c2f045b58b6a1e0620e88150c9b18043fe45b58b6a01d43ad82b10eca1da43268781001a016428a89cf0ae20034005800912ea2ec23c0c993102a3ee40068009001624dc00d87810c623f3c5ebc7c510ba250a3c0cf2d133519362da875b05621da415a800d0eca264c005864d17ae3ee439c898b001a0024005893700363e1c3c0899a97af0c6c2b887c092eb003400580090ae63e124b7c1ff06a22f5c3e245b580ae002c03b85530aa215343b3876304ca25d44e78993102a3ee40068009001624dc31887fd0e7200340058009080a2d444b78dc712923f3c3dc88c1117a243c19c867701b216d42e0895e96a307fc7e88b509f9f0c6c19f83471f9d3f4618d833f06863f3e6ee89709e5b371c7964fb9801a002c00482f71f9e106447b49cf902a015400489ce95ef10643fe497580ee1d8c4c9800b0ece085c0068009126e1d6400d854d0aa61ce402a898b15ee266c4078975139f1ff44e78419026125d640787fd083225d417b87818dda18c4013802b1962217c4608f4912de24bc48783770cee090435d823b12f60aec26c878095ef01dc3b18993001a002c00487590036262c3b3893700ae099410b854d0aa61ce457b8fb91fa13f3e18d800d001600247e74fd18636003400580091f0e3f3e17b82ef11ee25c47e6c3d907513ee62b8800d001600247cac5e111d52bde03b87630eb2016402b8767001a002c4c58993042e002449b801b0a9a154c39c896900aa10644ba8af705ee3e1c4e7c571001a002c00489ce9f0f1bb431880270056217c42e8cb1125e250c4b7877f0f8a0aec19f823a9e5b2404658c73b0c6232c25c4c2ab05c904fe21c813f086926b640387f886372e24176800d001600247968f9512862c7c4d6833901b21efc7dc800d0016002418d89491f0e171c4bf49ad971226b420289a11f97201c3fe4fc9801a002c004862b0c5224fc3ae898e9f8f0e6c1314f859f0a257a7d7c2bf1b621dfa4d6c009001a002c4a78faf11ee0c0449d831b12920d1c7ca8945178e26b4588895111d626847e2c419102a3f0e2fa87fc9f5f3cb47d7895910823e527d7c387135a003400580090f7e01543ed83bb12a223ac4d088150bea1ff42f1841d02613cb6005800d00123ebc79689509f8320843f44fbf801a002c0048fbd97e623aa7dcc5bd12bd26b6006800b001226b400d87bd1f2300b40158f909e5b0c6c4a48029004e0cfc1a98f2c935b26b44d04faf801a002c004831b069a25227d1c25f0dc526b640889ad13421fe4006800b001217d44754f95801a002c004831b18c31f144a449ad93421ce4630833f001a002c004831b12920bb43df896712c600743a9875b0eb21d3449b8077132618c40ab87c51296250c4898b1f0cf219dc25589ad0ffa10140b985c31b1a081419c898301c22c2a7c4c59911813186006800b00121efc6308bb08b2f0d740e7862b0caa240c485885d1166165c18a4f2d9e5a25aa744c19508c539c60e78ca399461f126f7c17702e20eb25adc5ff16b531864d0800d0016002418d894912d200b401480270ba217542e3893d12d6257c2b6811717de17ec27a818b16d61fe25d8cd2312ad2e26006800b00120c6c4a487bf1a4625fc47585f10b8e260a4e7c5e911d526b6006800b00123e8a18dc9ad12e20024005800d06363ec44a8431b935a25c418d89cf0602015c02a842f17620ffa4cece4b10fa074a18dcb890f8e26b44b8830112ea0db44bb800d001600241b8890106e60c6c19f8c61003626743f4894e98c33e543df800d17da1a74630499d87760b1c4ce8e11131e234c5cd8bc71ac2262a5c4cfb70f9126b6006800b001226b44a78819171130e6316862f105d2e263e48009001600344d6894f1f0e1ef402c802b1872262c76086970d621aa438a86eb126e240400d89930c621cec5c489771a530b1c0ff8f3f0cf12e267c38b8912f634a44bf4c3998722e244bd8f8712fe0024005800d1bde3ee4737c37b0f9937be5c4897b1f0e25fc004800b001a26b44a782ed1202073c6f7890b11662f7c1884def890e387472a4b898012002c00689ad129e) (ReplayFast.packedGroup 6 0x247a34e0f80123c0a6a7c0091a9d381e0048e609c0b00247024dfd801237f26fdc0091c1d01b6004806c9beb00246fd406b801201aa01dc009007501be004806e807b002401e4ddd801237d201fc009007d272e00489ca8e5f00243974b3380122cca45ac009116935160048d4497e300245f8472b80121caa1f8c00907e11c9e004872696f700245bd4b3780122cda030c00900c12c660048b18966b002459a4c6186863d7a4c7c533094523960048e0718c21efc47285a90a66128c70f8bf1163237744c74e1f80121efc6fa895f0b5603240a989390fd2173c40c89489c0f002463087bf00de1c5439485151f2a00240378c610e2a1ca428a88e517a21efc0358df50b56052c0a985e70fd2201c3084ddd851e1efc5f48730931700244c54d4b8a56144a691c2811f8d33e614382e698c325fc4a04bb1829a04c25c7c27f04c52cc64108c0e964f0d1c17789a19a961f124cdc8070fd1265e00488e516320fdc4c7c7e9100e25024c5c7bf1be9260e321869292e300244b8497f900e1f924bdc3cb0fc125de244848316490a860fe82a10cf125c64108e1e92cf07340e28b2692c7190c3b08fa291f31d743fd48eb82da04ca452c4cf0b85222e1da82f11a6518b63a687fa8b6b06342304577890218b432b431b8ace1e9a15ec5e1053f154c37041a58ec61824400418185520b9a07dc8010f1e1ff202cc8190f91015e16383cb1ab501565e388d2805b2cc43e2402b831a1872013c29f004d00a60d2819b0621009e14a8434803b0bec006c5771181002e44588a480132684004800b001a015c4b8801d05ee23dc3da80270b6a015407d88eb0bea00a41d9802d12921f144a5894d122621140158405066a01644cb881117961ffc64a893680b30074004800b001a015c4b882f711ee0af44a780fb11d600a41d9802700aa16d42fa802d12921f144a68845030200aa016c80d185e1ff430f8421032d00ae004800b001a015c4b882f711ee0af44a787db0dd617d401385b512ee00b402c802b11f210dc4c5817b0ce218743dd863d0bc2150428a402980ae25c418d802900560cba47cc0090016003402b897105ee23dc15e894f004e16d44bb87db086e1bf40bd89971022187a15ec31b005200ac0bfc3e5065d03ee013805712e20034005800912b2257445c8841108a1f144cd880d01f630bc5d88939067a036406e8e06803b00744d08009001a002c0bf88071022253c00d8181801a002c00481810dde1bf47c8893f0c7a262a0c0c00d0016002407d8949004e1f144a28bc700ae25c418d80290056358c197417f803a33e44d040fb9342203467c401d803a009e02b897106360cfc6ee401d80ae25c42da8977063600a4006800b001200ac01388b7117622e445e890511f2244c46a894d0f8a266c196832f06e20dcc1d98901127210dc21a82bd058e0b040bf8181132e2ec44118bf9126e27a44c586290cf600744bd8956803b259c4b1801d0cf619e429f8b09165e12245d08653038a149c74280fb0b4925ee006800900162fe449b8d23130612c43e486b51279009e006800b0012009c46a884118c20cdc0fa833901b2015c4b8831b00520034005800900560cb41b88373120224e40ff80dd131e257c5c78d2312f6174c4bf40278672036402b89710b6a25dc18d8029004e0034005800900560cbc1d9843702f6043c49c80dd1f7e257a703c009001a002c7034bb180ae25c42da8977063600a4006800b001200ac196832f06e20ecc480843503fe0b1c4c78b93132d0f1e1e38e409717107c1d4496b878e0c444b4c27108691646350868c80ef22040ea405780ae015418685b500ee100c4d08009001a002c2c8895f0bf62e2c4b58eb712d216d44bb831b00ae00340058009080a101c47b83a91762200275bc029004e062c075810e92d30024006800b0b22257c4d085fb0b6a25dc5c5896b05de0d044b488eb0b0e2fcc2dd80d901d60ce445e894d1d6e1fe45b58bee9d6f00340058009101a318203bc0771341381e7de895e9ba30adc2154077971625ac004800d001616444af802913ba0bbc2fd88070ff21ff467c82b700ee25246e88e07020603ac7ec86229c0f25a40148027021e17040c58b6a9ba32e2c4b582ef0b6a25dc1a08029004e3adc0894077900e00340058059001200ac5c0837b00ee24022c8cb8b12d60bbc006800b00b2002401585b31e4e3f8c7da837b120226844068e0719f216443fc807780ee189c7e48fb913163e9449f459185de2e2c4b58fe3001a00242d98fb506f62684703880d0f923c9c4bf85730b6a25dc1a0831b005a00a401385f51ba216440878fa70f8218546f88fdf0fca13d47dd865b0d8133e62da897706360154006800b0012101420387fd0ff623dc2ff86010bea3eda5a8c25f083e0ec203bc80d00b21fe43fe8739056e2d444c78bf90ece27cc03b856f031633e2703cfe31342203418685b500ae0154006800b0012253c2018fe50b6a25dc18d8055001a002c0048405080e23dc3fe83ab0bea381a7f2c5b512ee0f2c7f189a1101a00340058009171625ac2d98fb506f62404793897f0ae60bbc1a08029004e3f9421b817b021e374430f4fe58796003402c802b11aa234c457885f178e0c443138b11039e1bac760898a9f4f0c6c006800b00121f247d38b39127d3f8e793897f001a002c00485c71291)))) (q (q (ReplayFast.packedGroup 6 0xf5e6958ba085430d0c0ff8629039e195c481890b170e2c7c44b88b3208619ec19b833b0542087c18883150a7e058c13984310286215c1eb511f8f7a1a3c6e7911d856a084288dc6e70dc20ac4131511981060044007801311ed445e37091170dc933ae203834d19d5445e32582af04c53eee0418fbb0fc935961bb8d64a22b152423a8512a227020c2848061024a178a08ec6a50d19026659788310162047404c4b978d4e2e5a888c1db1c01443e1848307127544363b48800a18b05b4862479b8c3e1e6c30e510b829e065a884c6ef14a1441e34c868ca20b04a41d75103897e16ea880c5f9097e33ca852c6b9214943fe52a8a490b96065452280451ff543f64148ff6a1f7011411d4887910e21f287cc1ff0406074a87bc3cd058a10d23f0c94d108a25145e383cf20661f8287ac1950c453ae64a6884512862c7c4a2887b178e0eec17b889520360f0c70a8391071e149c09d86ef1096009c0d18eb8a1e717fc878c7590ff143be35c87b0a1db011427a50eb81da01aa874c37b1b11439e073806a9f8f05b40508fc6a1cb15bc30d50e3831a187a870c27d05c5437e0418615032622d43d650dd8416090286dc487185143662a78bfaa1af212c44c824aa1ab121c869c4b11851434617b8a40a19f0d0464650cd9f1e1f624d7ca6b14ca289c53389e3135e3182865c1730845432653586fd14c9431e05a9080a18b028409850ab81061ff485587f89cdb020c0078e6ca187073c66350c18c52194a85fce8b199142f630690bb8ec61fe285cc7650ff542de15b876e96772cec5a050b597aa26c2859c0830022004c007894ea1631354857c4f909f614bc25350ad8552090a855c17316d542a640687f89a6b2ac453b8ab7145e0f2c37e8d34a14f011412250a5808a090a851c2b51c0f020c7034e818d2e3a026f1c6c91bc5327e37b8c9e8edb020c0a580608ed71dac03a876c9f570d547d549678046259a4bbc02312ed2c2e01b8b0a9ce30d747384e819d5a3a025a9c47316a53fd63158ff491170d5444543c786aa0f1a78ec7211e3937e62a98df89f6f1d5c7db4dff8c8e37fa850c64b1fe540e63ae8982834f09bc0d34e2f8c7e38ba73fc2ad1cfd400e2a490388cc319848014d238372348a5c7c1ad171d3cde0508f36a13f13e42a184fca13b020c008800f002624da84dc0830022003c009895098b3316484cc083001e004c00889ca97f7020c5fd4e078022381a84bc1bf08fe19ca470c74111c142561b98dc4a12700540f08d44a1230f2c663c341198d423e1d98b26a11b0c1c3e0508b90361f22844c57f0f81421e69385e0a10b200c3e4447b88f6144a841c015019d41fe39c907ea1030f04604507f901e1fe283ec3bb135541ee358906ea0f3032c83bc36f065941d61e087daa0e7079c838c369065141be1bd87cea0db06d4108506b836a1f027c3cf87122941a61dd901b00aa26aa833c343039e39545d68d1ca0cb06b40f6506384c21b8a830c0cb13b9417e065832ea0bb03645d2c587174931564848c54a0b7101c64c505986de032c6c44c618dfa318282bc3710f9941564048c0ea0a7123c2d4505185de0cea827c62f033619527f4cfe90e914136482865292670bbc499504b9c422fdc06750499c4203ba823c82517d941165fa8318a08718a433c504183e606f281fc6f30c56320c32a83b3037e0ca281ec3630f8940ee380884aa07311d426750378e1e1f9281ac09f0f8140ce0a08436a0630f2c1778312a05f0c043e0502d828a3a7a5a9c49716a540ae3b986e2a0530f3c813c5ed0fb940961a6833c9aa30afc6a850238e0a0b143bf50218bf6187280fc42b03660ec280ec58d0f812d0e2c78b4298570784197436180820d84615501b87761f6a80cc0d1065d405e1e68434a02b14442f05013858e10ea808c875030532261f28c88a01f0cb404d8d4488f311e4267500d88f2135213ac27508692816375877b0fda0ecc21a4087825e0eba041c0870106281430e4b2b8de61952502cb2b1409402e484895b1625402623984a6a00f04bc2f3500588e6128a801c473131d40065ab8c769fff230445b8b40987b101461e4ffd8b063a3a7fdc117022a026c07a4ff9819616aa7b6c4fb1eda13f27fbc2e10f513e3634d8f8c87e70fcc58c4d8587ca36127fac6ed0d9d16de3db85b69d932c0c7644ff384c21b9a7f5c32d0652054c7f54ff186020ca47f7c3e107c601827f6c3030c820cb4194866d0cde054c2998feb851e01827f4c83d12513f9e20f876510013f9612f83a9056e1b8a7f1c6a5175d3f7e3ec87dd0e060f144254fd986e20dcc0234ba7858e1f145d3877e9f9319043384fc7829204c27dfc5f90aa93ef63f487e507d22fc27ddcb1907ee1fa27dcc56d0c353ede3508fb5841a1a32649c70719253e9e20e87fc9f4b1da420d87fa93170c0c182898a9f2b2a145da8a6e9f230c14321830313960c046fb852d08de11d43458693042233c47c6c6a10e6d3e0e2b688290c493df601280230cb13dde02989210e153d7e3288f4c9e8f1f145ab8c809e5f16047c68bb693b327640088013001e24e2793c2ef06820cda23bc4fd08ee13e2781cecf066e0ce40ff80dd14313b3e5598ecf14c135461628858801300246a84ef780123dda75bc0091ef93a160048ef69cdb00247974bd180122f42730c0091f0539060048e6c9c3f) (q (ReplayFast.packedGroup 6 0x253442291d514ea17545065241941229242e78a54a47f199c320830700321284295852f0bca15541d284d1247b1a140de44398c1210e41cc85e51e5e0ff221cc60908722ffc35e923b89d6186a91cc54d0ff148de91c8a548873182400c87f3087246262f08581094e129429784e10aa910e620c8609060e01cc202847f0a06143c2a083fd1e5e160472883a50f821874885876d0196191c0d8817b05220aec91b9239087235de5768a8515ce2b541ac8f468873366c3138d7712123d5453d918906b210e26bbc94b1aed48e65298a51149a2be47a3523794aa2b745728ad315d62bc454183cb0e76334a91ac503060e006400a92330bc60e941cc81290fda20ac35786bb0f8206c48c852338b02129c357915d105548c62fb81690c3948be15b91c70c3a186c0b487f300221dac28790a0a45b459c749522b80da01ac0378e99007e00ec2c085bf2453172c4af52278252054c1d75225969a0cda6fac0610a1237d2882cfef2209488e0b9816d07614886159842aa43f05b405080f4a43b1604565521b822e357c0245219839e0d541105217905243d290ad04317521f12909c6ab181548462e385f1157940562c69014a41f103c2088b08a41b079c1b48330a4171b44904c919121d481e181830714b20f04538520583fa1d1c33c52038bfa17e48e4c01123913c6e4148f1aa40314bc31250bf8c6242fa0bfc30102fd47fe2c08f2f1a4e179a735caf3068e0ecc3e2894517ea39ac18951fd8f5a1e9c152827d0d5a0b8a8c9c061231e464a86ec1d921b947ee1ac8be3162547e62b68622a3ef1ab489c51f585fe21728f9c7c106060c1401f51f18f7a0cb28e8c63b041647428f7c1db16f147b60f18330a3d716ec2de84cb01d639b28f4c0cb1d41479e1b18e42a34b130c8d2515f8c76457a8f2c6ef00ad3d4e67686ed1ea5478e5b585c0a3c30f0483a8f079e0e0e428efc043047547762ff89aca3b70b5411d45918ea616428ecc4c9007d475e2ea85d1141d47561e58436a397471c8e551d3a1461a3a8e8c69b0d1d473e2648692a39b15bc31251cb82ee154c15b91c9801e004c4a051c78aa605dc15b8010a38b1d843af8e6ca3871d543ab8e6ca3831ebc3d3828905c546fe440884ea37b144488d51bb858e356a8dcc4c90996003c01f51b782a2065a8dac013001e00444af51b3a296426433f87bb0b8546c61218241050a0b9a8d7c061093e16a28d6c05d029e46ae2b7861ca353191c322803a9a8b3514068805b03d9469e14282e4a34b1a9c34851a383c20cb28d0c7670ed239b28cfc1e91fd619c28cec5871581444e2fb9112a3370b5c3d55199832a04428cbc1b5035e08fa8cac305060625028c9c0c70655464603a807300c204cc28787a305d21cb414847a38f461e54148518f87da0fac030518ba316178a8c6c581176e462e2f081290a1201828c4c2ef07960d0446a88af062602b44698bc7108a31cc3dc85710b3616ac55048878796009c21a831112d6086c103888703a9461e1e588d5086e05ec30f51858f761ba44d28e7ea30716342c78936918f10d44638310a303201c5f7517f86a60d345064f4b8c4a3d2c30d517d97a2198c0a985b0a2f733b45d689bca2f3076c337517783b20ca2392c7e90fca1c9475b464d902645c43ad8759002210743265175808e13d275cc4071d7145ce12e8010a2e31fe43fd81770bfe106c008516f8f7e07741fa832ea2db18c45eb516b8d261a3434c84cca2c71da43fd4e03a2c60fd41fb8e02a2c7458c8b4cbd10fd9459e2bf8581155d45963d0861ea2c71efc066832ea2c30f741ed8060a2bf1a6462c515d8fda456e1f4915987ce0182608c7bb1821380e3dd806117a2380a8abc7bb16ea1b8c59a828f0a5a1cda8aac32919860cba8a9c81d1f793cee3dd87671002153c349427b8bfe3cea13ac27b04e925a613b8968a2a309541d4514f8e9e1d4400743f3817e16aa041c08307e53f660418fd89fd7020c7f54ff181063fc27dec0831f793fb60418fec92e3020c4b840098106002277bc0831ded3ade0418eb69d0b020c7424bd181062f42730c0831cc1212604188489c83020c7204e1f8106387a707c0831c1d353e0418d4e9c0b020c7024dfd810637f26fdc0831bf537d60418df48023020c008400f8106003a009c08300251cbe041872e9667020c59948b5810622d2692c0831a492fc60418bf08e57020c39543f181060fc2393c0830e4d2dde0418b7696f7020c5bd40478106011a021c08300852dae0418b6a80c3020c0304b1981062c6259ac083166945360e88b8304f60c428a5c0831c0e003c0098011007e1a428a4c32d03b200ea8a3c0cb02a23e048a2c7bf0b55450e178835917ad2cae3158b2aa2830a2c0f8513f829a04ca89ec6470c8a252274cc08300263a62698c0830c12182c698513b8a6616ba89cc08303ce3d5c33785331fd544de2e38abca26b16e46f94eb9869a3ae43e2513399922d3c19c51318bf62fbc3fc82b70846432c0b485c109ca188a897c0830bf62fbc3fc842116d616ec2e0858b01dd44b64118bec9fdf020c7f7512b851e0a34198486580aa406a100c86510ed02c647788f111e6215c5978201016220d2894c4071d71449e04183e907ce0e6403085090bc93a6e04180131d3544962a691238b0e1782890c09b01dd34ae20f83a9056220024f6c17713d9) (ReplayFast.packedGroup 6 0x14bc25450418b8e2a9275dc05d00be0ffa500c4e108da12921cbc3971d764a840089041249649d4500524b8c82199c9474a01a0820e5c75d92a10022107c8ff83990fda16040948307070e105415482af056e11fc9258b5f14024a9c35b900b95ea2b5c52c8aef150e402c6f252a793a24a9656b8a59147e2b845438ded05de0d0c1e58d3294032d7c00c8081254a2804360849900c2077414852a58d6a1eb429784a281031f1c040524ba0823aec8ff83990fda16041cb8d270bc204a49508011083e105415482af08fe4a9457992a71ff2492c93d86bd093201840eb8290a4974aa435c924aa5532bcc2f89298a54f2bd48bf92811bc94a968208ebb0b024932820c3971d764a848208010a5472a642e58abaa54305dc0b78bb6a53f0d1c7a3529d8326018294dc6ef20e94a6654d92978b962af2948cd9b25222b52820d04124eb192c945504180e23aec2c0801524ea47fa75dc39700323aec82086410cce49dc9478011025a05dc2f28d270a12098425086e30d321aac3b9528f860e0acc93fc25b037949de20f84210021410675d8307072e006423f84a707fa129402f852f2142138493b8177238e00445fd825b083e37fc93f86bb0d6a49ec60a928f20814a4657386ed15d949fe0bb8011083e105412d8bfb21420c1c93f8c15251e06f40f986b925214a5655c85c9143d4a4e8bf87c4a5234a0c579528f8f761fb41cc85e6a4ff4284579927f0d724a0e56b8ae9150e2bbc1a68f46a4ff428491fcaf315ea48fc9185277a1420c1c21c85e50bc204b41d287bb00222fec15b8415083e06f46ff81bf24ee1aec35a927b947e2bd45708ae915de37940ff8903170e2cb293bd2830d7220ac30d5231947e40f45434ebb8032005491887bb0cba129c1fe805d1d761782918c39724f613ac93f86670d321acc35792771a4e4a2c918801094171754505528b856e0abc3715277880a49dc945817700222fec15781bd05da0c0c2fa928d947e2bcc52c835d147e2b845918af2a5171794092801117f60abc0de87bf0bc149fe1cb927b0032129c1fe927900ba49dc02f80150262179493f92870d7607cc7d88424a51328fc57a8ad715c229c45748a8715de0b1c39d83bb19a54a1e9088af2a50b20a43d65211a4222ab2941d23915ae195c484894b147e2a1c81e8af2a50324244a587c515e549fe00a813124fb17d42f2527b8032129425086410cce01742959277a4ee49e60bb816f0bc949de00a801117f604c415785e70f7e06f293ac5ab192f052c0984429957a2b8464b8a9a872f10a41cb8073002a3cbc098814b1ca149ce1788c1ca0cf0f048335261949e29245288dcb148941ae835869288530e5c03a807324c215042a592730852186c225861ca4e7186c40a8422a4e3044c08a814f01a949be3188678a4db2a9c2b98ab6a4d72bc45768ae7147a2b7c934c73b24cf18c44b75261872e17cc930526587e21fb2931ca610ae6297a930c0730032005492fd1890bc9492627085baa31304c402e814909423296275861c96bb18242f24397860e46242c08b5d23120e5c00c8ca50d6a128c2959248a4bb48e492dc6571bc629440e78a36994b17cc652524d8c8e42328c8c36b1f0132961cb91891e5e0e643f68ca502520e942c08019002a1784281850f0a82128c030869f0d72186c414919103ba492e91c8442a47f2d5c6f24ca5803218246528541246b204430d51898be60e5c8c480190d561284297924b246a48fa8c4c5f300320e5c1fe84a70a5e462491ac78f0c35110e2218af4994b18243ac918888872bcc51f8ad71bda39c452c4397860e0e5c2c08b5d0be6110a500c37122ed110e1839235072e1604797839902520e9400c80150bc2140c2a484a300c233cc27786bb0b56329422149d195aa27445008adf147a295c150c2ef0541112650189d5147e2b5c5708c6114b1110e03a807305220ba422184491b863fec0674397a46a0e5c35785f32499495692a8abca4b32a6455d85cd1441495e56d84b1152949567b98a9aa4a708540de4397a46a0e5c00c84a707fa129429784e10d4617cc92752399a5a2b3c3188acca46b0c1c91c864119b617cc91a525195762aac2e48a20a46b48e41cb924d09c213ac34c9235249f42843b58554a49b492c3338641072e0c1c00c84a1247e14ac85085e50ed60e9434181bca49719041838d70a4730e5c00c92391e5e492c28185dd0a82128c91ac61b0c3a112c91a524ba47249262c09246a47317cc1cb8019094e14bc91c861b0c3a112c41552478be61782921c329065e0dbc068522f95622adc6408ab4872f0c1c03a80190c1248e41cb922f0c821abc33386970d621f0410a8581037a12841d2852b0bc948be3049239072e10641838015245e3cbc2c083a5073204a42f087c10a0615340d890050ff21aec8c8522f8032182491c8397094e0ff4252852f23121a8c91752398872140c8ae44398bca0e643f64397860e10e43208cdb0872199c3208609060e01d41cb8bff24861acc10a81bd074a48e42f2524380321284297922f0ff149065248a550b9629121cbc6670c82182420c830700ea10143f987c10ae2161c91f84e109d61a64359849b0c3a155410a817b0a1e06f41cb825500c2053c0c8832f2482490c5428af115be28f41ac924585de2c8a921d24315ba2b9451d8aeb05de32c2921ce1b0f8a))) (q (ReplayFast.packedGroup 6 0x1fb4859803f0746463412c803d0b02178423f84192072254484e862919b61b6c3fc8f551212252c624880d12913d567aa86570dfa06fc3d1801aa5eb274c21c839707fa49e48038df916064a043fb85530026129403792e70be24cca973c6b50d461dca940c6e10dca1eec1d285e696070adc581806c9bf317842f287bb074a1b9a4e9c9d31bf24a8421c865d25164a0421652c3801e4bba940d2811bf132e63548cb89bf310e44e9865d25160e5c96181771bf2004c95986af02ee003c00992f526654b960078e990c0a4cc2961c43913a619749458397202a4acc27086af257636fc01d85c1266536fe2c78dbf001d4aee0b7806b0b1e178a959d32525761282764c1490c39274e76483970872274c950842d072e10e44e99281a54249f62fa90098b024abc2f14ec9872e10e44e992a10b0211fc15b82af05524a2c93e8b031d92189c321850900da13bc27583f30b564b0406280c3176e01842fa90090d7607bc14892811e96206498f5281904e4b0a804c581201216aa88bca7114b21f141788f12a013031415482b3056e109494292b30d7e08ec0df8af315ae4bec940865693a70ff493c927d13a64b342f08df90aa6402402f911693a70ff44e980130bce129c3dd92bb80be446a93ec2b71c26445a21cc39724fa199c98492bb263a4b943f287ed07ce0fa41ef80610a5610e43fa842aa5cb49f495d865d25ce160497291fea5df01bc4a485cb0be246d2973c39724fa199c95d931d2612197497786a90d2e1ac43579325200e4d1c4a0858d25cd4d1e803841925a2426c00990b3213a3a6c49f801b268b4b5c79fc2c70e761bbc79f52ef872e49f433392bb263a4c249a2934726824bbc9995347a68a2d0c9a1858d26654d162c385f126872d0c98085e0a63b01d415782a9256a349c80385e700da0e64094849526394d06007854b200f163c8035329a652257a99ac58726672524988c957260b171c4af52bba6124bac95d529b94da2b945788aeb25362952965caf325f61f12662c30519894aee988930524fa199c32e839726661aa434b86b125964cd42f892baa66b4c2421680751a4e4ad41b6933508822fda965d309085a4ad496552bb94e22ba45568aef147e29645708abd05e24aea99fca49267b294c5208a51148e289495e8a4ea6770bc48f0533994e22bd452c931320e94cce1cb927d26224ccc9889286a66f2a5c55c85cd143d4cd619892c10bcd4cce984842d256a197496553318be6004c007932fa36a171c4ab532d8ee24262995c95f12924ca62e5893ca5eb161c97a4da9a57236a2993d3171559264e2238992a64b14ac23784a0a64339b460b85c2a6234c14984927d072e4bac20d93090cba4c849884ecf9d9e28ba991d18f065d4c862b8858d0b0e163c966893f11ee255c17b93210d521a5c358801b213a32c474d5321a36a171c74c5305a60a109298fc0c501860fec98ec29100c14c6e95c8a74a6332aac55d85c515314c5e54d85c515794c5695c835914e94c4e57486ef15dd4c462fa92caa60b17d4982530f953a2a24986c5cd14214c2e53b8a7314fa372c540530980e6349c93c530785e20ed41c852c9a5922ab2982c397260a16342c792b500d6108a982c5e30bc205bc69392e380ea108a965c7c10bc617840539300a4fb0e5c93e858125424b2c8ff812f26021784982841508324b8a825d04b0b554c1693e92cb072e47fc097930107464a84982842b00da11cc66d53058b024c0e2fa85e0a603349c237806ea5ff2af454d85cb15e54bf62c092af0bc94bee1a38a58a5f32b5c57a8abd153637b497bd0d315c14bd63018013001e3772979c4e125c14bc6535908114a54bb697485aaa5d74afc8ff52e9a58247fa970c46d09994abe96085aa9b37366c5718a6b15a22a049578b2aa5b30f2c7d552cba4fa47fc0b792bfa582394293ed2bf0fca206493e83fd257e10e43f287f5155a10e43f287f525954afe95f927d07fa49e41cb92d925c24ba497592ed25df17cc0094fd58d4a3f52976c47f24f61292975c3fd168617842c68940a5d30e5c93e92bf25c20ff435a84a50b1a11cc973c5e725cb0e8c3e052e1a5b20ff493c92e125c717cc8e452e1968617842c68587259a4b7e4ab92dd92924b6e2e391b4a5b30ff493c8a0108fe4b44009800f1cda42cc2528957127e24945d286f3236a37844818b870b8e3a6435a86a30d76006c74d909d25af07fc59652bfa4fa0ff41cb92b50bce04bc1d192bf00d94b5657c834115054b4e5748aef254e2af45708a9b12062e1c6e552b98b8e1744545527d872e4ae41fe9279085a0ff496889d324f94b4630492cf8bc24b362c6858f00dd274e009800f13a6129a961c43f0c494ae61fe8397256a179c95c807124ea4b0c3518cbf17621fb2961c3fd072e4ad495c85e125864a1a965c5f125932af4963c5c715e54b160a690c499032b5c5748c8115dd4b0e3fa87e4a57301c41fe8397256a179c93a85e108fe4ae42fa928724f71a8c35d927aa567111c95952c1813a325a95fc4730f814af617b92bb8ae632c2931c6531e922424931895b20354ae615482b724961eb494292b8a56f028495b8f36a5731fd421252b7992e045a95ac58d0b1e01b2959c4450c494ac66cd87daa55f2c1480d52ad9556171c55d52ab9526174455252a79bca2bd293ac4a50952005c4e9524b89d6) (q (ReplayFast.packedGroup 6 0x94c9dc53c58dc20ac437353c3995a4f649ed85f319164f0c9e286c709324724321876127621b8c12993b90b554f6e2f0900907f94f662fa93950bc2178c27583fd0c3a05948044ec3928a2414671cad71d86338a9ebc25300da4f5610481bca7a7294c1a383129a2b003c68a53d1a76201b268ad0b3213a00444928d1500354f3e0eb81bca79b01c43b98dcca7971d9412986e2a79304ac03553c78dfa41d29e2c6a71b6a190c76584a3272a1b842f3805d0ec205c49c448f99b22190c6da88f90c161fc481c86e3055a42629e1c6431b6a129c1fe805f0dce3acc8b9911a995b32b42c084a724960ff402e858f0b0e16049d593bf8bea4b229ddcb0520e94ede3b4820d0d254eb64008cc30bc14e760f18328a70f17c46794cad995a3ecc9e1530386062d7a7d9cfb3270d330e2a68d26995b32b49c391ff0b56182c9604cad87fa4c0a645cc8b195a207481b4cad991632b43dd8581094e12941fe805f0dc21b9c6eb911b0e9e4efc8b94cad998632b47598ecb254f06347c14cada75a32b294ec3c1072932b69538c8b195a1d443a791c8995b322c65684eb19864e7424c88291f063c5c94e53b18c9645cc371539d894e0ff402f86e10dca192c9ce82629987330c9d6d3730d7214ac2529393a76a16aa8a7ceb30a1237342fb8bb69b9b0494095939300c1330e6458cad09de37348a78eb307fa1b6c2d58cc30bee178c0a5809d218a059408a9357019d453e6e68c8b195a453c24c93ad0b55453e1fe8eb29b9b322c656869f1b9a1ce43a8914f0e9e004474d909d1d32426c492836303fe48526e6cc8b195a1a7c9538df9072e4f0c24c85ab276a143c9db93bb0c961b7c6e693b10426018416982b8a7870ff49e0d2870bc14efe2fb923aa75b17dc9d653bd96ae2e829ddc6e3276e45cc9dc8253276242ca9dcc06104c6030c03653b7819a03140308e6912814ed62f093a50bcd32b676586c30e9632b29d9c39701f54ec60078e9b22323a644f089251eaa395a9d7c8130ff54eb62f190090eda02749c9ce6900d54e3649b8951120223dc4a4834d27254a9e9c692a6a7434b041974dcd80ba129c2d580c9019a030c6e690d1126e254448088f712924e4e2038b22a54f17d49ca50d185de4342645c47f27264e842c08587094a1a7c35c8c8b254d4eae2f28f5902614e869cc93a1274e129c1fe85e700ba379c34f8cab2753029c3e053a7a3fe39449d2c17125814e8e04e8e50a54f48e456b8a7115e62af457a92a71bda2b8451f82f7120607fc1a88f49170e2c7c2db867aa7434e647d984a4a73f284c2e58a0ea73b0b649424fb38be6349c2fb92bf0bcd26e608b89b91f654e6e56b8ae915ea4a9c5828d18a73317849c383fca72f179430e816525f94e5676585e0a7270e5c9c8c5f501f54e3e0e78a56a71b13ac91a538b85b21eb29c4c00f026148d62fa92349bf329bc5788a3d150a0d442038df8a70f178480480731a4d32e602e8cb8a70b101c53d5383952a2adc2e68a1ca70317cc2aa537fa47225644ad8907123a194c5678ad11bd22b329b4c30126d14df635486b509454dee15782a905214de655285d514354dde5508ab10b8e2b4a9bac3471499338e56b8aef19c62bd29b9c6ad0d72128a9b8cce7173a180c7364b0382ee2c0a9b7c7c106120c1c6ee536d8cba1f02946ca5905de4a329b5cf370b814da618381eea6cf18149b28b6b0ff136be30487631b5d4d963028da0972b0c045ca5363a516096437186e70a1e1dca9b0c1731cd94d7e5728a3b15ba2bac5418a5526bb1bbc39d8056a6b7003c4ec85c912ad4d661a88b22a6af1f046ed830500d54d5640d872a9d7f28fc52c8ebf1445495e3779256a6a70c0c1828ddca5cb01b4972535195522ae49a7c5c5152d4d3652f8a5d0b8a2982930d26114a54d2e5738a9915762b7c6e58aeca693463c906513381ba44ca9a3c2b70ff14c7e22284470c454c160de806ca5eb17542e38a12a5bb202439550f5902a43d294ac9cf08454a0694a8aa8a397376c0354f5587820eec5214dcd9c3637345414df994de2b7c5788eaf147932fe8c7832a997332fc0984b0380e605bc69385e893a7206c710443985ee3d221d1caab1576171c5784397872e10e44e98b030cba4a2c65c84970b024a8424e8df907464d04037893d25861aa434b877323961b8a6fcc58107461fdc37183a10f810e8e2c08bb70746308a65cc4391606197494589d3072e3d546fc8177268232e434c86af0d561244037877325024ccc2ec931e997337e40bb89d308722c0c32e928b26823d541cb93252502154c009893d19724b0a6fcc43916061974945866713a60e5c80a8b431bf24aec4ab806f007600fc2848ec11d3217049824f55960619744e984391eaa1fdc94086e30bb2472e1d08c229eab274c2108439160619749458667072e40545a18df912ae01bc01d803f0a122e9476092dc972b3fbc1974b03972a4bd495089d31eaa2c0c9a08439072e472c2478940a63f4d046ee51cb9d96472c9404b958bea3d52581d2f5254216044e9838708720e5c23f82b7083e0abc945896316064a043de812f0a123b2c1d784e107e63fbc2d5912101862e5403083e7263e1ad435d89d126631124577531f95e64c7655e93098b9e288a7aad2f513a610e41cb9015168624944a083970872274c5a1901500da01bc9508bb70732) (ReplayFast.packedGroup 6 0xfcc042802b25d61aaca0292e925fd50161f992eb0d56501404283f325d61a5435689750d5610a65388ae915c228fc12982f703fe18c42148854a7f71e94230539fa73e3c8c2e78a8aa7d7050421d53298bca4fec09852ed801e4ca2975c02b010a25d41f992eb0b0e4bb49f552e9a5d227729f5d2eb27d6501699294038b0e17c42f053ff8dde1dfa9fec82b0be2186a975d2eb27f941c68c79070a7fb4fac99353fb8b1e17829f6ca03133e29c457793ed15e94fc62c384eb09c217c430e85c1032643142f153eb8d324fa635993e395de2bcc5748ae124d228fa9dfcaad2773174454d53a99dba29da8c4c0a10075442676185aaa1ff4424529402b810a0fcc0398d2700561aac87f9188a57f39ec5384429922610a28c4c0731a4e128429785f71eb21792015c08500e6349c4ba802b21ff16047594e7d94e22bd4543931320350e0654186ef203500ae0398d27005643fc25042539cfa2ab2015c4eb005613ac0398d270701021695f83f30cba46244ba80850d56199c12952bf87e6462424f925f0109094e2c082bd257e1b8c9d88253176e16ac9dc800f25874b0c49e4253a77e38141299388a57f1d448e4525f8bee2edc6e681650f1e481e3c88620a3130fcc04286ab0cba4c9425092b30dc21b9c6eb852f0e9e06e48b9408592ea0fcc32e80850d3236d48c492071b6a160492f93e32131497e3b091c8a40f0fcc32e8975010a36d434c9189093e481c6da856f0055481e9f88af4a3134c94250939921ff14bc0158381905606e62fb85e502ca1882042c97521fe0fcc333865d072e462436293db093e160404293a9257e2edc3e093fb0b0217c43e082bd03720c2c9d880110556497c030819327d2116405680c9067e4cdc17693fd240e2bd20dccddb127a01b49774085a752160492387c127d64fec2c0830b010a06e40da93b105560a441c08e9500c14ea62c093cc857b143c15e525f84a60b461688290a3134ffc1f9849d09d625d4015925f250e0fcc24e865d0bc64ea48c4525fa7fe13ac01583f3093a25d4333865d0f7e163c99a94010a1e17cc92f53358b1e4cd2a00d17326094ffe4ba83f30d6637e49f8caf314064fc214fc50f053d4fde52c8359150d4fa69e285dd02aa018412982cf052143fe4ba83f30cba4fa487f86991b6a4fdc2c0849f231e2bcc9ff85aaa7ef12849cc852f005543fe9f4897507e619749fb86c527b6127c87f53ffa1a20ecc05692fb27fb20fc52c50ffa31e160492393cd099e4b143e090ff27f7027c2d550ff8b022bcc86883b30b5602b40a980cf06ea43fc1a3883ea7f33aa474f53dba64a128495986e10dce4f1402e801527b601cc3b953f792ea0fcc9fac4e1093a2bcc55692c5226d4fce0a68d06a58b17c496253e987e6197475d83fb27d21a646da84a10b024fac3e053f1933e29c49f68aeea7d70c0c182935727d54fbe06685aaa7d30fec75d83f30cba4fa4250858119b60c0c182935700de4faa9f6ceb9150d4fae0368084a7d325d441593e8a58b161c2f192c50b814fa61f986b309d60fec32e923b0c4a05441ff82810dce17643e08ddb05da0c149c653cda48e17dc9e685e29b4317c46d052478a1e491a982c6e321464c143b9402b8bee00aa9d9c38f25eb0584090438180860e0411d497592fe25d293ec801198617924bad27d0c1625d42c085870b1e4ecc275861d03164a069408d67a5ea359a9ecc39507220a7412653b389424c9402e852f2755329636e82570bca04940304975a4fa182c2f189750a560fcc9d9816500e6329424e91aa994b329499253b38c164eca93ed27d27b14f2e0078127279601829f3c3cb14b54f963a687fea7c74ee42d540859d32004488c90b32136006c04288cf1d71383665c8f551b4a38329f0c4b11296244c64353df94c229dc2038ecea7b30fcc333865d072e17d49ec858f0ffa200407d8815278646242f293250a9a1a64359909b1d36004488c909d21660eec712801aa7b317d41f9865d0bc2178c99284eb0c3a052468387c0a7871efc70092b4a77f016c093806d04c54e9e5368a3b15ba2bac7ae8a82a7334c9495993c500214b9630492e4a06b349c66186090ffd3c4e8df81d29973101c54043f387e6163c2c0924b07fa129c02e93ab07e616041fe858f094e017409885e50b0e4efa656d0991bfe272a1f9d03507e5322e0708b0a87e732b46458cb927b24e643f6900912e20ecc2f98e51015a4ed40a985091d96018475b84ef050e0a2c9e186bf274e4ec457990d11e260fcc8bf9116a74f428c11d833f222e2bca9ccd3d9195a129c25283fd00ba13bc2f085e7276a43142f887e50c2e043c98e92809e27254449d8cdd069a3c4a761c09b007532e665693990be6349c2f393b5274e129c65c84a7094a017402f84ef0d4e341c09890c5002a1f943f688210c2e0fe40878385136932b66568ec30f7616042c784a724960ff402e805f0dc21b9c88d93db275717dc9d553dd86d20cb29edc13122e6154c2f24ec39d8640d62fb93950bc613ac7ac4ec3991632b49ec839708fe4f6c2f985f127861af435f8af3239213bc27590350c9601b490885ab07e6031476187c5068e29242e78a08a06b472423f93c507fa47249e2850915e616ac9dc82b505563b0c3e2833f04764f7403081d7206a01b29eec14f02a6189422c882aa7734f1428493b10dc6))))) (q (q (q (ReplayFast.packedGroup 6 0xf647a5882325a550ee1808499287550e6180936ca85f0c041ec9190a833172c8da5371a2a20182915c4290b0216ac0628ff900560e5ca1c942f24561a7c76593951d66500c9b8939f12914dc62f99418a4570e5c0158429285e16042d59439018a4dc476586c7272a3acc2f9943d245624f2a1ec3010c8e0764105927ea6e350bc2c085ab018a03347fc830109323fbc03083a917ba094412a812d26e2252449c85cf12bd50be2c085ab287203147fc942f287a3b2c3618043272a3acca0185f326560c040ec801104b6082416b83a9064608eaa1ec5810b5650bc06280cd060213ac24c923528773fbc03083a904aa2502a17d439018a03342c083010d7a1264a175439818a03342c08301093e50be7f780610752096412a93431b5f17d44a04d7b8022082493f442980560e5c2148d7b094a492c5008daf0d6a1aec351942ea86f1cec653527d825a182c93e542fa00e30541808fc328662504850876b2702472412d83a907660f64a1752df8c8e01cc038812d0ee20ec480cc1b30d2536be6bd84a51b5e1a9c34f84a700be01740158c1524960e5c214900706024b7ca1b943907b20ea480c806d04c9406618083d90752401c0d69018a8731a9c23f923ea8330c043239418a86f129c02f85f50c36205413d52df80560e5c21494332806401c6da90a112c64b7aa1acde3160a320a9e0c01124fe380415387ac9b5f35ec253805f0056305492584a5072e10a4803847f280636bc35c923526ee4f0418081ed035a0ea41ec923ea78311fc0158397085230548038d7b094e500c6d784a50d72492c91a937700ba0c049e08f8310520f640ca923b075203442f9833108ae4a141588774a78348d491f5377a1424cca6d7c02b072e10a4a198d7b094a13bc253805f00ba28049259007060211fc35f8daf128242840ec876b27024ddc3dd93c0a86704b42fb85e4a6ef49fc10491c89b5f500c8038c150bea17842f2861d0c361eec09688151002065c6d7937703b24ad4968876ea6ef48e4948836f0e721eec9e182e7047607d49bb865312062e1c8218add1546171c5594daf9b5e4f1485092de9af700ac1cb8429200e0c0432e86671af61aa434b86b11d820174a1994049b3f0e7c12d927d16ba367aa19c3b31b86401c60a8fc3284a50baa18d2b504c950be57a8ae115de28fc54393fd95d24c4c39d91ba9af7199c01583970852401c60a83011af6396434c869b0942017402f852f203209ec83b52f38b0e199c32e92f3285941de3338e5910561974015900727fa186c0dc85f325e641dca1687c0a4ff49fc008542d995a4f0c9965077a78a47226cfc60b002109ee80385f504f617946c88801221a04b439c80111d3642cc84d893f0036099416386ef1b3e0ea26bdc02b072e10a46bd86ab20ee49a2a0cc01104b60ec42ed87c0a4d3500c97f50778d5612842979234a0330c041ec8f3d203135ee0158c15072e10a480392690d8a12846bd852f20ee5062a12d0a100de4acaa0cd3fd264d4ace37093c50ee541de01583970852401c93484a100ba14bc02f92b3072e10a480386c50cce0c0492183b31af6305432e85f50bc2179430e812d073e065c40086e706de41dc9e1810705ce08ec0fa9301284a5064578942b955650a62e88a98a84b2a5457585cb156d50666d28959122221045968add189229f2980d2ab15c949a633383010d66126c7f78b9507522f743b6825904aa2524480893f126e49a400d4429860214ac1fe8fef0cce0ea45ee8b95025e1db412c8255260100ae015942308514f366b18328885300aca128581085239449e686a328314f3601594251ca210a42c093cd0d6a50629e6d4251ca210a42c093cd28333b2c9da53cd805610a4a0c847f0d764f3456b8a7115ea2bbc51f906714b14f36a128e51018a160424c941928424f349238ddb00da4722a12c02b0852129435186b507fa506423f8ad714e22bd45708aef0c521bf417b940304a63d22214c4290056508e40c87e4885310a424f858100561abc34b86a90cba5064a118fb30b020af426793872849509e6598a24a84b160415e856f104e18940ca9254a84700ac35886970d525064a0e54218b024ed48ff8d27283f01cc960541da7b62bd297ec56f00e6151497e541b94fe2b647128a3699a34f1415e8cd0a7b729c45708aef147e3d74543442980561abc34b86a90cce1974a0c8ec127b61abc992865d00ba4fd43e086970d5e1ac42c38428a72716049c95419872e3f0c01549af935e2902833c6fd20cd505e36d87c0a82b06bc3e054138dfa41a2a08ca33281f3d7453d540d948a29242e68a08a81722aca04cb1f1a81501e5168a75148e1bf44455405865e0ca41b980d0a7eb1efc2f38eb31a0d3f0e4068fc2a7334ba452f43f38f8a0d8c1f94d4183fe3502959d3651ae615442674ef59eaa4f9c5204e6b860a25226ebd0f5250125d63e2835107e73bd4517402b92ea2bcc4ba8dd707e600ac3f693f51cd616047d94e6ba64a500c94c4dd79bae0fcc4ba802b0fda4fd432e87ed2566127c75b8a7114b20bc473552b39b6a4c9425092b32732017429780152755375e1f9897500561fb49fa865d1bae1ab49ed8af30b021fb415e84cf258a4a62975ca5d0b9629826ebc7e50fda4fd4333865d0d8a1e3c6eb86e3264a0a0470281531ca14ba62e38a60810b44dc556402b92ea) (q (ReplayFast.packedGroup 6 0x11fc3e081b704760cfc6bb9236a6e31d6c409938a919f00bc1cb88cea6bf2b94578943515a535de948802d1aed4d2e55693358baa288a98acab50b962a4a979c02b005e19748468daea5bf17842f1852b0252018294fd271250136be017802b2686394c270d0071b5d01e6015839700f236d44b184e1060e0984008927d825a0ec2630c02f005631848c5524f9d96482e803894089c301e4270802b0c8600bc6cfc94111f30c243e044e19b6a0e5c47c875d09c235cc26642e78612250203cc02f05ce00ac03c869f272a3b2c75984290d42401c90584a300be07cc6cf4f3b95ca2b3c5288f3b146d482e23f89491276249449f89010c56073c1ae8c550cad01e6017802b072e01e48ff812f119e49344a04f118a9e154c349407985ce00bc015842908fe129c25283fd1402017c35390071d6617840f980791282367e2f98d7b860e330e323927f09a3083c00840798c1213443de807889a335ec323927f0d0632b2173c02f00560e5c32e869509a247fc09788cf05cd31861f387ec922f09540de48cf8bea4eb2268c699005600bc32e8695264a401c75985e100f20b9e13d87c0854324e44ab85c912bd09ee1838b6680f31f0418392e4805f00ac1c3842908fe16042c7807904f60b9c25283fd0d6a1aec26890a11276249401788cf2306006c4808c610541134603c942309a2163c173858100f209ec25286b512821dac253805f08521aec0f9805d14020ff492587bf00560e5ca19938119864724201825b104e0ec42ed923a89a301e41cb8fc285cf160403c858f0b0e00ac357932505ce428498042e780f2508c3dd80790b02199c760852f00be01742c3827b0d5e134499286a9005610a41cb82e71f861dac48b4cc38f7e1eec1d58d950bb6493c93f49178f7e1eeca199381002249fc12d8d950762100c2ed8f108d0b1bbc48b8da485cf163c2c38571127624f48c1895f003624fc25882ef217d09ee34b86a3094901e601582e722a600ac17387ed0fca09ec2c0868507fa163c3dd80790dc21b9ca1287f11b3d01e613d86850d7e00ac2c08a0107fa492c2c78429072e11fc6bd920b0ed650cc9c08cc3002201e4119822d845a0ae2905c97f05cd35ee4a4893b124a006c94f893e85cf0e5c015868505ce1604253805f0852129435c81f300ba28041fe924b1af650cc905523da71e28f2905c7bf0f76482a6bdc58126690b9e13d85810d0a12942778a0107fa492c2c787bb085200ac1cb86bf05ce2504a12876b28664e048e48cc304b6082411982b885cf161c2c083fd0b1e4ddc2c084a700be017423f927d0aaa48e42b88d7b198601d430487fd05ce2bc45698a5515ca2054a1a83cb15050b9e40a840305ce365411d833f0f8a48dc83bc94520270bbc4604d7b8f7e01e41d485f50806205430d45558b1e15c44a4893b23060bbc49f834722d909ee2c08685094e017c50083fd249612942c7802b08521a7c35381f304f61fb41d983df1af650cc2aa8db52142258c74d894912763d4e4928f3b839e2c9a2aad4330b1e1eec5b3942d0be615526bdc581094e017c21484a50d4e07cc34f8a0107fa163c3dd802b072e23e46bd893b124a272c00d8901127e254439c8f5284f71a142c084a700be10a425286a703e61a7c50083fd2496163c2c3802b072e09ec9bb858f0f7e1eec5b392df285a161c2c085f30c3a186c79d882a96cf01b4037806b265909ee3428581094e017c25286a70d3e0ff401583970f7e17d413d88150ff91a162c785870b022d9c34c930116ce1a142c08699094214bc99286950cce163c2c387bf00560e5c8508d7b286641dc97985f30c3a3cee0ca92808aab3cec3df87bb0bca15541cf923c9e771efc3dd86830aa606f46cfc39f0bc935ee3df87bb24fa35ec6ca8f3b24fd1a162c0858f0d32161c980802b0fda160434c84a10a5e4c9434a86670b1e1efc3dd8397214235eca1992f30be617941cf81bd0d0a1a0c9c04d7b8f7e1eec6cf83b1037a176c341880096cf199c2c785870b022d9c6bd90132603255c49e85c512bd404e0158581264a50cc250852f00be01742c384d10f7e1eec21483972026482e90584031052186c2f993c0a41750cc3df87bb075636542ed927f0c361e3c9c050138b024c9401590a1286610a4250852f00be01742c384d10f7e0e5c3628cc30be64e0430d924f0e72205420192410752091c8098af1152e2ae456e8aeb15ca18c46e586ef2415404e80993150f89404e4a2894b178e2464489934b2602495c31890130da21bbc55b525794fa2b6c919c3cb1b49404e318867724ae1b426bdc58116ce1284297858709a24c94333858f0f7600ac8a9897f28661b14a12876b27024cac661c7bf0f7635ea5b3c5810056126c8ae85870b1e4ccc355849b0d6613ac3df86670cba10a401583971986404c2f985f70bb62d9c008501389d61efc01583970c3a186c919845503264dc2661c5870f7e17d430e87fd100205ec40a8739198642842f2812900c209541d481bd076607d41d1935f1c361f144a2894b129a2f1c4898845202636949378adaa0272b8c53f9013146d330e3df8cc30bbe48ae13083b0885300ac214858124560c041cb8e511f860314a1c8b5f128150e6214922b1ca2031406683971f8616047fc802b287211fca1d8ecb09464e5475994030a5e17cc4a08c1506024284008825b0752) (ReplayFast.packedGroup 6 0x17cc00981b108de16342f38129072e3f0c23993c50d3a1aa42f886b5119e1854993882308fe124c03082d30f5a1ce497c48cf88de16342f381290bee17cc00988230d52233c9258624919f208c34e86b70032124c312806104261e943c88d54836300ac237858d036217823d1cbb127411e4e8b2861c87e70fcc98d465d85221e8c3d286208c5b149c3ed44e1a70a2992221c213057110a63f6849322b106c62fa81b085cf0f6c168c25105a10af61568692845b0944116829084730d341a88a28836f0a9c34941b1805617c497f848f250d01e62e38aac805f163475982bd278a004a015c079005e00ac1c3842908fe08e417383b3036217842f1934325be2d8427f852b1a4e0e7c5af83e705164df403a81b7272a4a4435d89d126fe4ac20dbc65d0d62494a0d8c079284600ac173802f0472394c2f3839f073a04a475983b300f210a41cb844316be1384304801126da1f040d881b72472152c94883b3070e11fc31684a7094a017c35d8403101e1e4c3fd462da4724a441d9847f0c5a1aec24c8061050e0ae43c9c9d10e724ac44ac89071222194c6bb8cb3146518b625186c100be100c79c82d506ee477a2a5c80b19751386015802f00f20b9c11c8e530bce0e741cb84290766110c5af847f26da487a221ce53200e11fc49f893b00de253c221860512be138400d854b25621bbc5828de085cf08e403c802f00560e5c173934325be0c1c8a842e79f860b9a2a5c93f00361bbc03686970d6224dc3b789010e761fec02b8f9a89c31aa435a869d1016249449e89370ff61bcc25887391851110e729920a85cf394c759920b060e4e2a11cc079005e00ac1cb82e704722d0c2f085e323162d84096828b0886505c40044438a564df4287802b1282192c661940084730e5c01588cf04720b9c03c8fc3072e00ac467920b08860e5c01588cf00f200bc2a587931d961a8c81587c088870e5c01588cf00f200bc32e8697057a40ac611423985ce01e4017802b0d521ad476585e7073e1b943a6823885cf01e4017802b072e361c1738443168617848c5806d00de096460d8fc30ee64b9c34b8eca88870e5c03c8fc3072e00ac6c38d2124150b9e1cb802b1b0e01e411c880b0c5908e603c86a900561ad49274079847201e4017802b08520e5c23f844318c2233c17384e124ba1e4c80385e71d66252449d806d00de0e7c1a387c50dca25143b989050fe21f9468a44e1872e00ac11c8443119e34243c984e09a1308e401782bd00f20b9c1cb802b0886233c91542e7872e00ac11c8443119e00bc88782e726e614ac80385e7073e1b943a6894085cf443c1cb802b0472110c4678c6100f200bc21482e6919f42842ee8fc485cf0ecc1738793200e252449d8f5312011e4e3de85dd1a110b9e23f8d9f0a560ff4173874d0f261b8c467825907ba0182173cd9f0bba0b9c1d8825904be1b7403083dd119e453c9a0510f888608e401583971b0e443c9b9852b09c1361e1838d86a21f01e463086c3088608e40158429072e11fc887874d0f264ebc467510f88fe482c29585dd07560eb41848259119e01840c98f8298c3110c11c8079005e00ac1cb865d0cce0af463086ad221e49766cf852b0bea36be6cf85dd1f8a0af481583b104b2097c0308153128236bc9a0502b86120e6c036902aa21f443c915c5f51a474acc690c5dd05ce0eaa630c6670cba110c11c802b072e348463086ab1a46443e18382611b2a06f2691c5f5241617741d583ad0612097c03592ef1279348632e8443047200bc015839718c21aac6918d9f0a5617749928fc505ce367c2ee83b104b234840304d9f8bce0e7c3734d23805e197415e802b0e9a182c3c986e3276201b46918c2298c3199c32e8443047201e4017802b072e1b1424e82bd18c24acc2ee8d9f1f8b0c1c9154daf82ea02aa630c60b0f264b941838dae8f27182c184812f16a24d02221c23900f200bc0158429072e11fc5a185e10bc6462c630852b0a1e04b412c84430f264dcc92e83a9060e443c4a4806d068e3f1292ec259025a2d0c5b083db05164974982864b128149760968fe71d322be47e2cc551a291e4e2218429047200ac017918b04b2178c09685e10a1e01e41cb847f0d7e3f141d48c1b26d21e4c1484fc596862d841ed828b119e192c6d7cdfb1c020042467c9491276249449b89011daa073c9de4443847200ac017918b04b2178c09685e10a1e2d0c03c83970cba199c22186b3264a233c1d48291060e0b3c990932a919f178428785e3025a462c12c86e321462d0c5b093d7279e3a6449e90892451110e0158239005e462c12c865d0dc6199c2f0850f00f2110c148879305561dcc7e282e8888708e4015802f16c2308a11cc2390056454c017802b0886394c7598daf060e0e5c9c592f3119e01e423f92378766487e56b8ae9286a2bd2221c23900f2233c0158daf060e4bcc91c802f08520e5c9ca92df0d7209541d483e7088535de56f925d159908e603c92f3119e00ac6d7802f08520e5c6bb8e531d6648dc3f6802b005e0e5c214807925e636bc4678d771ca6179c09486bd1d6648dc1f3806109320e7c277876b0d7e00542f985f10022082490f82b904724a7a91bc30708fe2bd491b92b107664e2e1d4937784b617cc008523792b2241c6f24d77860e4b7c12a83a907660f9c14383db15e61afc0eb86bd09de))) (q (ReplayFast.packedGroup 6 0x345c206840b0efe072c29e852110b10e5e8b089ed0db214441cb83af010e1014183893a962b054430f47ad95e604a43d6916112f627b436c850f0a220e5c1d780871bde105418392c293db401c2f387bf0b1a16042c383af04c24cca4bdd18b0bca1efc36c83ae8f5b1bac57c87ac8f430544310465b95ea2a1c4bd8a5885371c8c9f4829b0e460a7c33286630cb61b143d087330a5a49a23d0c30100be016c8cf83e105062e541b7808724ea034214dc72315e62bd41c3829a8f33161c661429b85362962391c29f0cca1c3435686ab0e461c8439787950f321e5c09487a122c2186c6a68301172a2c5492289ed019a105400886031b522bca6a6d161025235340bb84151d3216042f38f2f0026145274cc5f1264d353622d845f031e0e0a3d0c1290f4235341808fef248a27b49bb83ae9a9b1bac5798e1b0f5b1f144a28af5150e29645e38b108f4304a42f1858725fd1476210841f001e4562171c6ab0d5a0a7c015867105c6078428e841f083210843d087a5a6822d0a3d0c50b0ac11476015867105c607840f48301053e14747f783d90f5a1e8429a87a525de0ec23d2cfef0a060f640f0812f025a0e7c3d247ad853e1eb41d882651a9a4ad429485e68f5b04bc096839f0a161e9635586ad042615843ad806d057214143d28f328ac3004c84e8e991d3639b484d893f127a00fc3188ba518924f844af451d86024bbc1d442e3805619c4356829f13464b440f5851d102207ac00a89a30ac2107c20c839922b20b8c5ae87590a821eb22b0c1ab060e0ec4094812d22ca4db400886090ac14db63ad82d905711476183802b0a3a0ebc3d081290f8201842ef8534a5a31ab44d1829f0516077c043850b27224566202841f08424562285c50b25a1456684e8e991d3645644f0532f8c1243c2847c5cd13b11e3e3ac87ac8ac31d643ff451d860e0ebc1d48129083e106493b806105c61d642b087ac853f00ac14f851d0c7a19c460a87e50f1e37ac8478eab07d2018428490072849423e1458eaa8f1f18f4356878f13461b8a28ec02b211e1eec31f8641128214743598b430be216a4993532b8ba22ab2847caf3053e00ac33881bf182a296484787ec8a3b14749f14daf8612348e2c787c08a3b454c14f40878612021a14fc02b23be147431e8daf1bd625045a1829f1a464a2c0bb91c89bd716349954daf8c7a0c1c85082611bd6142428786e303be01843b9812925163f12691c29f256614442ee85d90a123f146d78d22a657144423e86e10aa24aca6f5d0a104c206f428786e3056a1dca28ed1df070e2bcc57a829b14b20c0428e932b0c7e190432f89411bd625143e2833f242203141964deb95c22ba43189313123237ac27f9006a6570e1c579829b14b200ac33881e70d8a3b5c908451d8a3a18fc32093219686250228ec38723be2bcc57a829b14b200ac990867085372ba45708aef0e7618c4989899f140613745e3891919ca36949198fd11bd61b440a3851d10a6227c454829b165a244c488894b125e1f143bf835d05260b2226ec90f125a251433b877d0f8a13741ae8a9b0d6628fa990c1e70d8a07840f493210b1a16042c3858f26214c865a185e30bc204a403085050a5200fc01c84f4a63712ec23e530b8c8218fc3dd915100de00fc035806d127a170ca0c5305a5da1b3a97cc58d25e7178c2f081290a0a0182977c265256a1f02976c4ff0bc14b9e1ed8d95122d115630d84550c394b961b59192a5bf003c74c52a98022004c976529f8f7e0ec27d1c7511f4522960098e6d114949ee287874f0dc1477e35592a923bd49d62c085a8a4bb07a45ca524f8b0200ac2d4450b8a1601ba8fec50b002535366a691fca48b2f741d782af04c948de41a889aa45706543c951df8d56477c97f521fa2a21f028efc5870d56330e6619402a2cb0a2c201493b927624dc4a4890122b30d4492251518c7e190401d514f86da26d2887c58d002604b42f4504b8eb61ffa815ca8307962952805c1670c3d3ece3b788009f372f246244f53945e2acc55a8de783fe49ba6f0cfef060250126cfc011265d35de937867d09622a4a6aac6310cf5348601f803b0b81330e80185ba960b2b8451f8ae9150e29c496b8443969e35021cbd16107590b4e40d87e4857b117c3e3845884cf29745158a911a8229ca116c2b1057906c65828b2a805700ac00b858d08de11cc11681b10bc108b63f685e71d661f041ce8bb0836306c41cb8fc3045a0b4c015846f08e600bc0d883971a42124c237858d08fe099c93d80711985099e249846f0b1a006400b8491092a01d42b786b10d2e35543b585e71bce016c13382eb088535562f388271bce05243124d218b1a3eca684c5530ee1124e2f985f700250b3e9858a7e854b0c041ec836d054908b6015858d08de3acc2f9801308e600bc1cb81b11f8617c42f3812905a63424116858d1f8617c4239847f059e1f04180900a859f1244993422d88e611b423f8497091e124c0308d210d4a0b3c3b592370459348612886c10f820e749b48291036f0aac0db4d099a123484239847f04a62bd46f2890915ae2ba431589fb10a90a961d482a508b53486333849505a3458416880609a13209c00b904a85a706c441187e5005606c4169846f0b1a17dc35a86a92726330e93a85e698c3174c5094c1b8b8a172450748cf85de34ca169c02b0bee) (q (ReplayFast.packedGroup 6 0x11ac39c86dd0db6032c1938941144606f41b281f524291e8657a83b319062ba43d0918d0e263e8c5a18bb72682250248bc307122d1e8657a83b319062ba490b87950f2e0a3c3d0521795ea0ecc6418ae9202a2d0c4a08aad15e6499c09685e30b0e44da111d03f12b22bd45438065044629c480d86eb1bda48fc0159217255d48fe5388ae115e62ab491f93b8a587000c17e819d071e0e542048120a47f2a1c35c8a3f246250244a14223a6564bbc032903f12b22bd46f68a8716222964570802b24ea088a800c19d21ad088e9cd8ad70c522ab491f8aad15ea37b456b8af30d724b0c54d9001044548fe2cf923ea6572d0c80a894104c20c1c6c383af02de04a445a9266a07f019456b8ae10c522bcc42092310d722a6c81f932aa7372bcc9cd93bd08fe4f3e93a8aaca7830c1c1d753bd95ea2b5c6f6939b0fb2121c4ac8a9b10821ae49184bad8cae2eb466353af855e0eaa9d6c2f110b9437e16c875121bd4e3e54b858115a62b7431485e126da13fc55c86cf2412309a9c5c7e9206e1f945f88d25029a47fc7e75045a08a25129c2d161082a117a2cec90517ea1674460537f802a03429bec36903c608ea655ccab11f14dde76685e0a6e729841788a48a6db500c7659274a68304b4933503f920e40fa999c36f143d4c6e0c592c09dcb3b9454952ef8f2a1e5c30d422384463124968ca730ba229d2961cb4300b60c041f081e324854abe2c0928d976e1784284876d1f9d49a67a2884aa4cf192c93d9267002146f600c86492379499e3a893b0a4bf20a45dc52178b02017c5db901524be4aba0ebc1d704ae0a42744c3751d1125ee324851113491e8645a81290f4225ea8efc5092141475e88285090dcd3e8e324851124f63e8c88751058602441403051bb9dc6243a6fdc64b060e37ea8cfc6490a224c6a8c1c58127dd325e5db901508d63f3c6e68c969d37003c74d51598a7619da8a1ceb70fd940ce7f7830107560ea40949032a0cb063431049a78c92269a820c5270ca531a66348060a06709640304037929a21144a28bc7079e40cc3ee4035806e00d433d50178a1214d2160c2c1202d409e1e99026a07f49d465bc47f196e00aa7a0c27f20c93cbe0ca8f829e4303642e04edb89121c1c3294d6f903a1c9263dc905178e40fa5e9c19523f12d560b2872b8292065a394c56d242d1bc648c92ed16d9148e5278a7d18f62b32208d07524c10a7e8eb8f211421088e414861f0c36064c2b5806081630d8c1b28a0680cb019426e8af300ca0a6c54380b10c7a1c5414f867114e206fc6458a5919ba2d5458340b195e6019414d80b10d662a6c20881e70a462f44111932a8a472bcc338863f0c8225049df846b818a3f3a208c0b10d662a6c5708ae90c62477c5778a8715e627544cf8a0314b24fdc66e9299128a252c4a1894d17ea21ec4898b1f108a332459684ad095e11ac5388b0722860bc41da819b107e009c048883116121044395446b8b0e019414f8bd102522f4a058d1df15de02c45828af300ca0a6c14f8bd10e5219941118b95155a031c99a40b1950e477c5778a3f058e2bcc1b186c509ae2b8457486310e7627544cf8a0300ca296466e894b129a33ec48988451c7a1dfc6648b2d0a4614ec37586f1053e1fb453883b322860bc476d8ed708d620fc204855b01622ab2645ceab05161c5431e81e11d6e142488d4b23908224449308cdd059d1cae17b9307219e057c0498b4c89bb2084395440f80e617dc69741cb89fe1b3a032c06515ea072c5388af305364fb420784dd0c7a2c8c0f383690ce235bc38b87bf232a4d2428893b496472bcc52c92fb25961eb44a244dd8d662a6c9f68af515de2b84574929926261cec318858709ba079c1b48c8b0d9e13fc797895912b6244467d8b229e5f36941d993b50661322e39d891b123224444968b239e82332226ecae90c622bbc39d8af52626296499c8bc709b9103e0e58a7105ee01945798af515de2b844ea899f14061b1451f83510f8a2c8c4a28411081e2f1c1e18c8b0e82215c7ef8ed7155a3a662f685eb1095322e57081ff06a229c417b87c512862c7c19d894b12262c8c2078411133e280c6c6867d09563a646458abc9d3303646f74e5f877646ea70fc4ff280537be2c385be9adf079c31e8e1f0ce135367708ab69a47410455a4b498cca1c5c7f54afd8c6619da4f6c58115f926865338a2724ce29a249dc5d1155521ae52e85d114bd1eb65fa8bc720ea2e343758b488e4717c43cc465b8f8a196c2e885a91add196e1a38a4480cb072c14d80650c7a1c3432d867103d2078488d8511232a348c4a0465b95ea29c4356870d0c7a0a6c52c82f1078219c45798a3f14b20d740df89a0859b460c67b89368447160406685ae83fb0f04178838e838329142e58a48835307f4111406583961aac356877700ca29c204ac5d7144501965708ae90c622a6c51f8af313aa267c50192ff0b660bdc1a881ff16461f14208840f080e25144a589431dc6210c4898b1f24de321c19d8745095a0254907806510b620c4454886b049206a40e080e5059a397a1cbc5811ff10a6e331802a83970a7c14d87171cc2072c09483011fde0ebc36c89ec83970a7c14d8e610e321c5c39187ad0d662bcc09481350dd638644a2894b178e2fd467d83970cb6280c4cf89d515ea28fc543928d14b22bbc16383cb198e) (ReplayFast.packedGroup 6 0x3488b83a50a46499a32ec52504ee051c1ea8e9f0b323c5228ec0e310b10e9628e9117240e00342c085f5176e3ee47fc85e1025a04a436181970c421e5c3c885290ffe3fbc03083a503c6197246fc0110026249228ec00d26a6147400691171b52148e30293088a3b00342fa89c50d72003488b938b240e237c29187590a3a03ea4e2c00d0de316042fa93768a473cec76a8943163e252c48989451c360e1c91c85811bc6148c5668a331562293417789c48a47435c76a8943163e252c48989451c3627242f084ff1daa251448c8bc7120a48e492d852319061bcc59586f116da009429281470da609dc3a389df2001435e76a8943163e252c4898945178e386c9eb8bc71a32272656f8a57157628f417789c89e772b9c5288a7f07963cea6f1c5811ae6440c28e4b6d993e148c6f18c830de62db45958c0d0a4a0f4c1e586d30e8e07244f390d6a7af2b5453d8c7314994c262c39308a79f2a245458a450ae64eb29e6caa3153a33bc54453bd8ff21e2464e539ba3fa1452903c00d240e4d4e2b69234a40f003488b920725e636a29a0cd4326570bdc1c852f38b0e4bcc5f75207801a17d488b8581176e3ee42f08ecb0b5e4b040b78165240e1ffa984c0fb25e74d9c69dc6051a75168e2d18656a5df17d40c98620a597107c6fd806ca5933d543ed52c58b02178c96085aea55f1d343fc52678d7236a2017c6490a2200ba685c7bb025e342c043514d8bea1fe288bc81100193abe30287f89d1b107430587fe934f16344d34e41884249dc009800f12ad3606074803a9a43296c7578a28932f348407485bc91bf0034418c74d0bea0c3e40887f88447244c67d874320860a543bf4065816625da006c06504462bcc18786bd0d7e00347468821144639043d0c5cf157900360328ad715c2088c5778af313aa280c18786bd09ae1afc543800d15d21bb439d87a111be29649fb8cdd1e8e3d6c4a589430a3e33ec4898b1f0efe332415f84651061237e5748a8715de2b5c57988df0b0249d47fc847f14460d947a348df95de2b84574873b15ae2bcc964940311be13fc7fa8d812525237e1b79403132e14b475b47a195d21cec3768a8713aa280c26b802b24ea2ab43d08a5927ee33747a38f5b1296250c244848319f6244c58f877f19920afc418c53b0ab623bc46f88571d2212da3d0d275155a2ba439d8c1522861fb42b4853509fe3fd448d89111992171c25592c515790036543806515ae2b84314822315e62754501830f0d7a1e843758b19026a20c452c8cdd128a241465b9275155a485c17a800c90630c3c03282230d7a2bcc3d08b190d7e20c48c1934a91b7175455647a1950e00ac93a87a1155a450c52c93f7229a288c46d80b514e20ed488b514d95de2a1c570802b0f42450c52c8cdd129a21144a18b1f128a2fd448293f724ea2ab456b89d5133e280c07b88db14e20bc41da8e65229a445c05992170dfe2cbc43b8c79219e48fe0ad8182a4574ed47e748db80561e848ae48a991b622a290bc629242d2cd659a87e8a42f2e0c4bb8652a3ff394493a8eb123fd484612c8086a3eb0ab40d98216a32704bc0374e8d86ea011441081950c3e3a342fb8ffaa31b14440365071819239427c4ce5719ba4ea272bca470b8e2922671cb190fd9265e2c394030be214b4692939d0e6120c647088308463405402e914307ee0ca419782310182052c4cb85e50c961b640de49a58a06141426a4831963200ac41887ec91c30dbc06381911b1120c67dd8eb70fc61e862b490168b2b47d45534333934a4632187c30f2596088c03286bd15e60c3c7c486bf0666288c2e785d5157a2ab42f887a08667088c03286bd15e60c3c7c487c50d7e0e5c55692110b8e2af42c38e571a4a243c19f8aef15ae2bd437e8ae10c5227544cf84d720e225644838ce317b61654241885f033e0ccc17d8679180a20c44705071832a4f340f1861d0ad2464a7c4cc49150d0c3e0328ad715c218a45798945120a32dc1878abd0b8e4f3a78acbc70fb640a446083cd109e067c44081d2861f019456b8ae10c5225144828af504462bbc5ed8ce30dfa267c5018e5714b207445e387db0fb20f4c18785251f123a7a72bc06504461af42f88af515ae2b84577890517b618a467186fd13aa267c50186bf061a395c21787a1155a3b6c17fcbc70fb61f6413b85ed07aa0bfc4254e5780ca088c35e85f115ae2bd45778bc70dfa1afc543882b20363c5472b8a708f4341c43d051db8c3a13ac93a42098412476a838c49924e91e862c08d2520e249d43d093f0a3eb175450e503f84c206f278ac581072e39442d480cd09d63d2a72bcb430602161c3d085e30dba04a47f792429a4b35e49a94c97a486489c19747a183c6076497993208dbb15a430d446b9a4a1f92111c46b0d722a6c1118af30be24a5a235c46b00ca1b0c1118af30be22af47c18195261111ae032822315ae2b843148af3246225144828cb724ea4a1a111c22315e620a47dc8a9b0bae48ac51143279c9647d4417422380ca2b5c5708629064e11ac53883b315e6088c52c93f705e2395c3e2883f147e25140568905196e3f3c35c93be844735bc11142ff8906166446082ff05fa20ba235d15304450c9e78a8223950e019456b8af315c22bd481f895904460ecc6418ae90f423aec91f83fb0fb6160437590150bc200ac8ca8c971f9e)))) (q (q (ReplayFast.packedGroup 6 0x6f45e388f72036254292dd0150f82178c17680a71bb64e3272bced5128a25345e38845259229ac5138a4114b60f2c8f34d398a1e34e26dfd1130bc10bfe00681cb0c7a0a6c359901501f646ec6df84cf26ca395c2c782ff0eca4aa403581db0ce248ee73086d5024a179217fc00d03960a6c35980fb237636fc4008dd705fe1c5c2b7829f23b7064430e4e57801a072c14d8eaf0d6603ec8dd8dbf0bc2178c284856f1d9201826dfc29b00e601d43b192470a1e277c6df87bf0b0e179440086eb0cca046420287a3255a4e6499d8e56a3770a6c76b8f890d89445e05085e2a2071eec2f050ed8c7a161c8cf85bd0f8239b40b680ed007617a40d786d50ce13f9e13f8b289f1316049468eaf83ca396a606cc0d15b526864d08a6714d61cec5344de9897e4d924efc63d13bd36b69d893cb00d9366e0f0806a9a3f18c46f44c0d956e2b8c8818a3885ff39846eb41cb81f6003435e81cb181a0bfc67584e5255933ae75792ac85ff003407d86bd0396303435f8d1f09ca366c17f87c525020cfc02287fd056e279c4fa819508450bfe2728c0d0432250c17f87fd13f30adc20e8cea85ff0bfc4fc4ceba23242740098011236a003c4ab892505ee15cc6754d9b981a1d8c2a385510e5a00ac5b64d3b82924ca268fc00d03961fe2675c62910b930365db923b0c3e059496244e58ffa0b8e15b85871a7616f48928e6c8397003440a81cb150a31240e58adf15aa18a40068815150a36b453782e32559135617b8cea85c7250c58f894b12262b7c2c393650b7a12ac06c86770e72200420282f71a3d072e00688151b5a0b8c07d89f909aa1cb4948802b001a03ec35f86bd102a30343e2833f247227e40e588010e721dbc1558071056a13949b28b6d250213c4274c6191ff5139625584e90cee08ec48781bf120a2f1c6cd8bdb256229941dd8a7a83971f1419f800d102a03ec2728d4d27324ea46918f8925021cec80d804511c2256c4f3891d03964ca2606d23913f208644a2880509fe500c17f49f993f2263456d8a7d1d72299a26ac00d102a36b417180fb0d7e13543b28c0d1fce31249d450c99892426a7f3c5870b7a39b40759292981b1ce410c82ff1296244c9b284ab180e197226ac00d102a36b417180fb0d7e086435e880121da0bfc3e29281067e3e2402288e113ce27d430c9015265213541fe8b6c93eb3fec4f3c16902e6045217fc9451296244c17f865d931227d45688a651d7229ea17fcbc7120a18a46068fe7006a19747d186fd17b6430480d90750a4a279c17f8a748cbb2f1c7f38a6b14b62c4c3148bc7120a29ac4f190c917b61f6c32e90c0a1db03ec35e84e5801a161c2de936509ca3f1e2f18fc70c393f9e3ec87dd21921bf41dd8a80915322a41644f97801e00447cb89249f9f0da40ec8330997f0da465f4fa3a4da272278ac72d249d36b607d86bd1aef2edc804816523b5327620d841d21650fce16d845885c7003407d86bd1b5a158c1f982e30e5a00ac35f8c9d1a73158c0398b5d1d924ca264ec54916db43b49404805978e24643ed8d430d9e1cec535901b1501148e5378aab157615cc17b885c87e703ec171872d005601cc96242e3801a143c3b180fb00e60e9417189c0874b017499442e38f762c5a07dc00d0bea00341d2852307e603ec88b8d3905c618f43a6870d1fce3e8c37192df04c2481a291c00d0bea03ec53683a50d562a5c3568a3b15ba003464e880516da4b742918ae515062ae4318871e993b03ec78a8aa914da0e943558a970d5a28ec56e800d15e2445c2918ab9096215cc99782f703fe3274541878925be3a3439c874d1aee46ec5724c9d85ee2b742b08795080e189c31888b715ca1d344e247959a822b723c4c75b08361ffa38fc4b10ac335045a78c8681f70e9400683f30bea03ea1f9c71f193903ee1d280fb001a1aac1f98d390f2a0b8e2b082e30f121fe22b0c795001a1aac356863f0c824e4465d9207083215823cac00d0d561ab43ca881305c618fc3209391240e107c2b0c00f0ac134e669c800c87e718f43a6870d1fce3e8c37183f304c23f3c9549207968601aa7e7c587168e22921f9c63d24f503ee00685f5001a0fcc07d4f3b82ca05249c4464d82ca4b021f9c00d074a0a6c88b8f3b1e2a148c1f9841d08363f3c2c6858f0c9a4c42881c63113853f3e30d85e10ad6159c9cd43f38a46101435586ad07e6250c58f82670b963f3a86bca7d14ce0eec99550018a0601827e7cecf06a228ba79dc74d0e1a375a78ac3a51d4f0a6c93a465f8f76197c9d085e29bc72edc7e7816f2581375e31e928b13bf1b8c5c78670874b00342fa800d01f60e9400689df083e108496f8d39a22e4cba199c50f0665277e00689df0bea003440293bc96db201495749df874a00345b6881313be0e945b6800d083a106c96f8813265d34c617b83c11a712db61d28af114da2b745698629001a2a0c2fa881125e62ae45b68aa90ae60eec17b885f12b2320c9578ae496db003440885f5074a2bc45698581176e3ee495785e115ca3b2c379938f0e721ffc0b792c493bf03ec698875b0ff527161dd8bc710f6406c1c786eb1d4d0e9600683a5102617d44e285231b5215b46eb49c985ee23024e1c943163e252c489894506a207fc17b89c2938b00341d288130b0217d47dc937690b30d744de43a5801a0e949a986c2874b) (q (ReplayFast.packedGroup 6 0x1b9c2f284f1048e06cc08c823b071a0cfc1b788c3143e22e45a042bf9292066455c87650ec64b7c0ab8a830e7218a453689ff139a266452a82f1076a4b5420382bf1ec62c2c33b890f122a24145fa88bd198e399479381bf242e07d437581bd0fda352465242e3849211a42338249039638640068add15a603ec5368aeb05c62ae45418a55076a0bc43b2876325be055c39c862913fe27344cc85e30bc214e409285090daa0664030802b25aa09a493a8407057e2aa47b18b0b185219dc2418489121e20d45fa8e65109d119e124846908cd14e680a8e5688d300344038fba88cf1bac015824903962a0c56e8ad30c5229b452a82f105c6178c08c9275155237e420388c3260d0afe15f8205086a410c5c388d085c7386400682e3230109260e586c915062b74569862901f629b45758af10dfa406c1dd895912a6369c48388bf17b611a43294065816e0192003cad315ca1bb456e873b0c5227fc4e6899915e2406c1dd8cd312b2256c9af86851b4e0b144838cfb123a09245ed877d1a3e147c23385391f4223b44428053107a001c0e9840902360bd48f04f6381c202cc7b14f079b9a36b496f4e199c3226b40064e1983962b74569862901f62bac0068af10dfa38642b887f9102a29b45788a831dab406c4ac8e6785ee217a70dc41b083a4b7a70cc1cb15a603ec5758af10dfa29b400685e3023238344e78a829c1b0bdc1dd901b080e3c1a234c9cd13320bdc2038391071e217c0ce826d08d2025c91b4df99cce2ae26d3c2bf0e86334a683c1e90ce1330e5358a27194e296a642c54d0a291b1656d8a811a8228e20e5c00d01f6072c3628c0d900e26b42088c850b1e1fa43fe8bb1181a42da642c8071a9d307685b854d265130362a685e49647101c6424afb869a29fa4d0cab30e762ada4bac4b51991227675585e305161e8e0a680608d8b072c00688070c3e26b43b187651e7617941ffc6d512fd03b62de83ff01da39b232dc435086e0a4c0ac889c87ff467c1c4c03b0b790bfe2929040839703ec17f83ff24d6072c07d83ff0d8a0bfc006865b0822341c1c4881512ea1ff43d190b692eb003407d83ff0d8a196c0e582ff1a0e0e2440a87fd216e24ee2a685e087133b5c4d08739127615c43df858712ea25144a58c0d19862f1c67d8b2327fe369421883b3071229f457d916c8f47163c3df854d259a17940f087a292773b5c4d0893b1839348675d85149a0f196c0e580fb07fe1b1476b82ff053600344d08d211c363b5468389450f762f1c3d690ff259134864d08739102a139470c8c0d128a252c5e389131ea64cf430f83c1032a36949bc4d079daa25145e3887b0bc604647aa90d11c1a0e4232dc1cb01f60ffc3628ed705fe00344d0865b0f7e161c3fc8801102a10144ba8cc3928a30345e38b230dde369480d83b314fa2bec690465b801a273c32d4c1d92ea25146068bc71232178427f8b230dde406c68f8a7c9647350ca0d465b801a03ec0e582ff07fe1b1476b865b13422004202893b12ea2514606887b0bc2178c27f811921ae4d0431886ef100924ee2de8d25222e487a32dc29b1342196c3dd87f9102a3d5470d8ed5128a2f1c3d6893a8cb726843fc8801102a10147aa8ed5128a2f1c32d893b94a23694529465b85e221ec73a8c1c87ff072c14d80fb05fe24ec20892c50d660ffca154555a20633221ffc0fb05fe24ec20881cb0d660a6c00683ff0f761efc2c7855503ce1e8c9e185e50a9a1dba2aac58725d616343df87bb0aaa196c88888150ede197e2a3861a8cb7161c2c687bb0aaa2c8c0ed8da687ff072c14d80fb05fe24ec20886b307fe1f0432d92eb21da079c18183050ce2197c3b784d300da11f4282873300b6341c2f1465f8aa2153423e806e8cb7072c3598cc2882301cc038876e87ff03ec17f81cb0d66003449d930b1bf24bac31f87bd0c4e0a6c9628d23082217842a690b70a2a1ff402e805f102a0ffc32f44118cb625144a58bc71f46244c37784109bf3449488b84790b8524ee0e586b3053600346fc8a991002378c49d510389564d92876c65b128a252c4899261068e1eb26fcc1cb0d660bfc14d800d0ff2200440a90ed220637e40b78d370b1a163c03581db0ce249e42968d2e96472c8c4ac92c89bf3072c359800d102a43b48818bfb1bf21efc21182af256a076c0de4df983961acc006881521da440c14d840505fe03ec3e084231986134c9758df903ce0c0c182867100da11f4282873300b6341c69751038396101417f80fb0f7618fc320930b08f2445c2e192eb1bf24aec31f87bd2206145475d865ea1db003440a8fa780e64b8a6fccb232482230c73a92729a7321dc0c14b29902a3e9a17fc00d1bf21d940e5863d01f60bfc3628d3923760a6c8768d9f165216342c7806b247619c40f0858d0b1e01ac3b287390c7a19c40df8b8f03be1b9c28485df00c2061c30f88151c363b541fd8945129605545fa8cfb015a18748688557062a294c5128e3d14852ca631e87c11b7e1c6472d827f035e2ca472bc06b0256178a6cfc013001e367a6fcc00d03960bfc9298e570ff220546fc52538c7a0a6c03889df0cca398438c81251b7e40542f287bf0b1e1b64929806a9caf00340e5863d01f60bfc3628d3905361fe44008815080a375c5fd86eb0cca405472b925b0f7e163c5a487a3067e17943e286d9128a) (ReplayFast.packedGroup 6 0xb8c31486fd155a2a6c12984871e913316040826715ea29c457789d795ae28fc49cca590686275a47bc2b3042d1b7e37e8d3081db2ab47b88abc810303b4753808089df19046ec4081810203b400386bb0b024dda040c0ed000e099c36086df010213bc78a48c98ffa1fe47d390b689df16046ed927508fe00ac24c848f09de1bac39b828f051a168c662895f124a240449c88f70c52194c1a780dd05ee07fc46489029a9f504453246df81da099c36f8f149a431cec57446df84ce1b042c09275005612642478737051e0a346628ddb128103b636f800704ce03b47e1880d0ff242dc7d88fa681db1b7c00380ed0d5e0a6c31e87991f8620343fc87650ec6134c4d38d21084648ec9ab86710b1e366a690cf391652004400791b513b2173449e46df8dbe001c07686b104ce2bbc7d88b0499bf186c66ac541195f14a42b74c8b94d62b8c31889488dbf001c07686af0f32001c13380ed0d5e0a6c36f8e61137649524efc303212526ee1b980c70322486a36fc63d0ce237ac0f481e12236143c36f92b519ee01b236fc77313bd03b64dd80ed0103001c04086bb0f3102062c3800704ce1b042de85bb1a4a178425f84bb21561f0440787c70db6192c69080808db73b0c4da40ed800e03b435d879913750bae2438a9a81db26ec133800701da3ec494440ed8d82161c00385bb097612fc69285bd2492376c3e085e101da084c76186db0dbe453c21282b905d630961428287065d26ee00389bb14de2b545558abb0c522bd440687f90e72171454c86bb147a3ec45428443888632ca4ddc267184a1cb40158c8b13762b5a645c0071f8620343fc8411216e2dac2a390570d8230bc8ba49bb984a099c00389bb0d762ab454d848725a530966128aa11562001c64586bb0b8a2a3a645c26715a229940038a331f62503a612c007184a0dc45c08c8a994b0b146694c9d8dfa297c53a93cd19aa406a4fccb2913f2004c008800f1206006c49e8d0512ad322e1338a71000e309435d862918c21bf45568253153610e6243843898c32adc55385c5152930a602e805f0a1236fc9944c25800e26ec7e1880d1f6230763fc876513db108c4e7c1690c3d27265168e5f14e926ee00382671f6250724dcc80f0ffa1fe43b18c9c929328e47d18f6491bf203c3fe87f9083610743b1864d801e237a133c64d000e099c35a8a9111a32a8c44ec7990b8a2aca133c64d04ce2aac00386a915aa18a435a8a9914de1adc3cc8abb0ae622747d88538913b295c91e82f111a1099e32682668b47032c1b989b884cf001c35a87990d52099c171ca8f154217145584267800e1ad43cc934d000e1adc35a87990b4618a41718a891516099c2b989c9116d0b8e31482e3145e27bc4dd8a9d14ee121c17b85611a82498c25688b70e0e24145e3801d170a40a44b342e38c52171417145a3800e1ad43cc934d0c52001c35a87990d6e3ec444e8a2b15124f3c522890312a622ac17883c1039e337c2d18316913b227441186b50d6e01241bc8195022a188c7fd817327f523b61ad8cae91a321744818b84913b22146308a9c910b1714986483d835600f238fcf01145d1afe0df8b2a8d7b005c077464d8b022edc3c9864d0b551a162e28a908a7329bc54c8a3d0e3e2a12234c1690c450e2e42a87b9122622f4612826685c729d4544871f1459092625886f321b502663b18e1a80670bdc314857310aa1ee47a489130912120c33b86791b1a12d4102803301322c22118c5811a9d08766f187fe8397104474640fb86862952003c00d01f6072c003823115d629b45728249043a1acc54b82e315d62b9457886ef15ba1cec318838b08cf1fe45f79125216d0e2e2c38a6d102a2a0c80d895b123a4c12171caf10dde2b7439d86311572309c258890f178e246436786d109fe0b8c2c085e085c72bc455485731b4a0e2c85f421d81f6072c575823115ca092457886ef000e0a6c56e8a3b043a161c2f084ff1a3e246c48892d6843b28ec5758ae515ba29b455c82e3043a27b450f80dd069e07fc96b82f71f0d08765758ae515e21bbc39d8a6d0c624a6c52a895905e20f0445789111ab619e410d821d06210b8e55c8a3b15ca2b7453692bd15510afe06e834f0675092611880fb181a0032118c0070536072c53680fb15d62b74006863d04621c5496e86711506322c52a83b50492389451d42498c7a1c543388eaf03b646f44a4911b0b1e142444e423181f6072c0068af1046209243b1876525be2ca49d34249846200344e782488463001c11881cb0d662a5c2c38ab90b023b9a118c1cb000e0a6c0069015162e178c2f0850904621d9496f812b024a0afa118c231139e003215fc94900c2077c72d4231801a03ec0e5800705362bc415f87630eca4b7c171846704624e9a233c1cb15e2001c07d800d26ca2fcc0b693a70bd21acc80142e39f124e9a15fc1cb15062bc4003863d14da003480a8b170bc6178408c85091c1a1bac783424983962bc407d93a684631acc9a8400781f6003470c80070462104440a861f0ffa064c60e4231800e38640e5800d0ec61d9459492de800f03ec35f8219039629b4575800d150608c460680068463072c5418e1915a603ec35e86bf14da2bac56e800d0eca092417187bb0f7e16342c085870b1e2aa455c8949057e07641188b19248600ac8a183b319f20bdc2038509202e))) (q (ReplayFast.packedGroup 6 0x20548b84d4f8c76441a225c44b181d352e3258dfc959f10bc56744818be212023c4c8130f1134162fa89ac99df0c3496a4cc78f764f0a662c7c3273d32762fd920299230c0c8d1451b8a363e82647c63b1e390e761ce93f2991711bc6a5407d86ea429a03dc07b00fa10ea634c7151d0531863a08b088e8f1d1c102926e98bf02349ec4a39947219b2051c0a310321a1260ec7bb0b1a2de259ec7e3167a3ada270cabd14e2288c543825305ee3de44fc43a58a5a1cc2133c2670fd21f9414781b91a920e941fc411f902e1f22051c00709c212045e287c90f9e208c05183712839028e27085870b7a047c00387c910461f3c5e284810b76307431e87990f82028c18581af0cde137c7e34c1d867e30741bd941c983b2bd48688aad14b229c45119313218d2f0659481e7048a090416a8216977f14b43354b4f86da1f3a59dc57b19212ca60f08fec9523079c89c866f09224652270c4e1000e2f12464cc87140d02d605a83451675138627088c8930f2ba473e82f7152113864c384e116522af25a0c66d037e331a594caad000e2c962e493db20de288a395c6210e561792567c8d106962822548c6311f1d29060f08b7894734c9450cd3c5171e1b9a4ebc37b0f9526de7d38800823f047c464caf509c3001c4e4411f800e2f1427084810b0e16ec2de811f11922b5a08fc11f14e1232627085870b7a03644c380070d0a203457786fd27b62a1c80d8baf05ee25644648a5889c3001c27089d7136e2b5a4ebc4e1000e275c4db8a7093af275c50c84e0944f209c71a4a19800e26dc57049d78c5213844138987000e1f4c19f836d06ee43444db825314b21ee44eb88b3137a28e24dbc8270fa6264c7e144e1936e2ac4270880d15ad13864c38ad1159a001c3e9833f14f629946a782f709c20dec1b88a17149a2d0445c9186936f001c4db89c914e126de4c38007143226dc56d8a7d0dfa406c4ae884520fa41bc51a4a19930e26dc56d8a7d1566286437e83bb0fb6256445c89f985ee0d2c64749b7800e26dc55e89c9901a1f224dbc629136e261c0038685101a27245d7941c939315cc868885f12b24b244dcc6fd15dd26de4c3800714be2a8c5508aa714ea18a437e8aad077620343fc87db0e7225644ad8c9d120e244467d86530cee1df423f84ab0aae13ca4d7c167032d261e411868492ef03741a78f7a929323b451748d186820d1450648c99172433a44ec28b00c11c7e04e814b01a11b761ad8a228d0b001c3e444e5949a1bb452843a5829a054469785e50a82188201ac7e918d63ada003c007006a0e9440c87e90fca0a3c0dc8b1507f106e63f48c5f07e22d8c29881b926510e9601a800704cf20643f487e51d6e14b429881b90749020640b8724806b00d47538267006a49d46bb8ecb005614cc97e9396806b00d400380810d5e234471b42e3858e231a040c03514ce2b7c0408a4f07820b8c0038aa3159a3f0c40687f909ca1aec54884870d0a1d8ca1a8ad88d0b20343fc82b7139e4272272c2e3000e3f0c40687f9056e1ce401a8adf04ce2b6c56686fd14ce020452782f1154628d42728057156629f42b98b29213a3bc43b18ad885c700d45704081806a2a8c00380810d5e227471b4081806a299c133800705c61aec04087991565020601a8aa3000e099c533808105c72b7c56d8acd0dfa28d47d8906914f9020635d8684806b00d414d927504ce001c01a86af05c61e6404086b121a23f0c40687f90e72101438f88c919161b7479c933f068625247a98b4f1d9d25261a189770b92252450749779512284455284b122651c7e00386af0f3220343fc829b0ec6134c4d38fc3101a1fe43b182b713da2ca479c91b500224d6a36ec71f145628bc36e8a36929315cc2e484b1217e286a46fcd7d1391230e4c38f2685c7001c17180350d5e1e62171c035053649d400382e300691b763188bbe85c71abc9934035806a35dc01a858124ea40247658eb2806b001c17180350903161c09cc5bd0b76047e40690aa806b020486882e304ce001c09c86bb006a29bc5768ad5155628f455d8a570ae60d0c0ff811f13722a145e08f94823f3bc45734035800e1aec868803515a22a845198ab10ae632c456788df1a9d00d600386bb135e434424086fd129220343fe87f9080a1ce451386fd0c521aec4db85731e92217c42e88c10dba009446189591206243c6348bdb006a09a4a1383c124e632f43ef89db0bda00cc08f8976936f29246988a2e9293297c5238d31145912063148a6b1b3641fc4a44139a632099c04090d105c6001c09c8ad115422a3c55884b10ae642fc56788df1f86203460e413985c6001c040826713f2331437e813914c2297c52e84871482434a09cc62918c23d5437e90d112fa27ac4db8a4714ea2a2458983411c1a25649318f4f2102023409c8481090a2c92662ccef14831ce485449f984ce0b8c003880f0ff21ff420e841b13f215342a392ef2651289e6628d9b0dfa34145138a5b25b22902682cd050ae63d5437e86292592356c4ac89071222217c5ed867905e2086c5124d9b8c5229ac9368a3914a62a0417890b49a6b003c4924cef8c5229ac55b926d152a294c67782f11d15341652482f11a693316553940714bd318637e8629259225644a989071a0a4f3a171c007198a1aec17149d793ae29c2171c08104ce1e6498c90d118c2) (q (ReplayFast.packedGroup 6 0x424e147840296cb0a3c5b250818a6612a2835cb350fc933468358cd0a0ff04a47304cd18c7a1c5c2848cd1259a4aca835c71723bd41a617d88349fbf3f7c5704d0b825e1eec68590410bd1415e05e80e701553d4e5a8801124ee3d4a821cf4103da0a2c04350418a123fba5b2cb650e6d355e3908d56926f190431f801b127e253c4808951268a24da80bc05d202d4076336866f0a66378480bc05b0e650b362c7858d003624fc4a78901059a4d144a84ff58c7a0c040f0903e9be70c045a1812f1be63c1c19180aa9fdb016c0f48b7a9fbf2a1c57a8aef15d228fc9898d21121b4b5c4868ca699a318f438b850919a13f5e1808fef1fe20cac0f480c700c13f1e338802b0cd93e8e2a5880b265e3e248da4fa196a206947a9909c9f2f2d440d28f53213509967b0826495fb12cc57e4f9582520ec27c4c60b1ef710843fe4f6fa46e092a7b5c8031ecb1fa4635915a9ec7152c405932f1c82115c30587fc9bb310847a94b519bb20c240978b509ea704b47e28f529a6b107c93b8421002634d27a9c0710c1639ac9034ef3883e108484d4ebf8d7641ba735c511221d37663b2825f1bb2192428886e89c83107c7204c3b8c9240725e6c51104c201aa548c6af0fa523b623182a908b9138605185f514e2028c2fa8d9709c2261c4768ae0930f206401a48ed814617d45568253157a2f344c3941d0c7a0dc43588a9111d92f3641186a918763dc2270c0a30bea2b846cb80a30bea2f3404088191f7648e440c8aef264e2c146e484e0979b028c2fa8abd014617d45e6862915ad2f367358573014617d45e68aef150e2bd456b83bb0dfa0bdc7b74bcd9cd6028c2fa857310462a1c27082f71876230435b88b7179939ae05185f51559365e05185f514b102663fe80990ff135960f386b30cde2ca489c84911cd5357e0f38b291a3511de23b87c09a37091412082a7042d306e4888f5293730dc46af40b7816e0a5c2fa8af28a033fd437a8500852f02dc4dc829697ab206471f4b418a4e375a4dcc5f513722d0457047d186ee1f425a0c629104e2b5c592ce3b264d26e62fa89b910321f9457086290c6227a656b871515d126e62fa8ae10bea4c9c31485f5155a17cc2fb89b9157a2bd456b86af164926e6318862923922b5c574870d13d10a5e05b85f515c202dc2fa8a71016e17d42f9829710321f943f489b907e214c4312844d0f9926e640c87e50fd20a3c1d9830d1a920fe40a88153137247341298aad05e221743dc88ab117a2d045438bcd9a8228fa5a0c2f121d2313a4dcc8190fd20c343f2828f07f205445568f6b262d23b62e28a9a852f02dc2fa8af50bee17cc2fa8b41155a0a5c47689b9264e1abc56b49b9904e289c5e683c105e20c341298bd51d7d23b6178825310ba254c4dc9074852f2d0455688ed052e2af42e28c1b0d521ad45474c1b983625262b68d65008e3db2476ca27032a0de44318d96852f0f0417882970d6e1ad460d8a13145e23b4545429787820bc414b91b51426346c5458d651291346e4f48d651fae1bac68d8a2e852f0bc42b985c510ba254c83a86eb1536209c2b68f83052e3f5a6cbc6b700923fea5a0caad16822af268dc33f1a65313e54388e714452d062b982f1061a2bd41e0885d12a622ac2e292c923921bac54d89e926262bbc54386fd15ae1abc31e8b4093d3208c35a856d189d23ee20d90b890c70de47eb4457801e004c22b467ba81626c22d2c00f0026004449e44578022255a1e3c81713d10b163548d1a816f028c05b8af3102a3bcc940429788ae1ec20dcc1b90fc902de05b80a315722aa414b82c515ca2bcc68288070eca1d8c96f9281077f062c30f42c58d9230345794297903a17147dc8a96816f028c56e867b0c622b943148ad30c6a18cc5368af115062ae45548573000e17149408a9710c62bac1628297026a02dc2f690291cc2256447d88af0b4a425c1df42c58c522b4c17882690e0a0b141e1895912b622bc67d83c7147601143c385570c3a13f40c8849b00c10a5e57883b505e227344cc8f630bd631cc4ac8953115e22e445f8d97052e37f26cbc8811b2e20d214bc87111360a5c9ec4f63876a0bc44e689ff1332375c41d884b115621cc44c8b1f117e4f6414b8dfc90c7028c56e867b0c622b943148ad30c4e001c4318af29baf212c427882f1102365e0598313062e0d540ea48638e1a20443a687ff0f4e1b846eb856d264919ee0518a6d15e22a0c1da82f115722aa42b98add13fe2664003885d0f7221544a988ab10c6244c4738a1f0fb6225481485270b4217141898317152e0cfc1aa81bf04f228ec41d884f008a21cc4408241258607d40ea86fd15d619ec2b68d9683a31c040e88b829eab0f0c7ef4ba786c62e9a707c8191c1d02d617780b499fb162467e427b861209ea78ec75d101a1fe42fa86430bfe1fec0bb8bfb0d26426415786e9251614b488a48f58672038c070922480ff01fc47a4d158026345278ad4332755230e1a088c2933b008c4ce427b8f7a09ea783c30124893c0618392e69de305b495b4ee78c8e41aa767ce6d23653abe13091569d1720947dc48ad860222b2741c0131f2d396e30b90de9caf17dc91d42a5882a0a9271bc30724fd38d631892049c4b006488f4e1985e242026fec2ef219d34963df8d249bd720549774dd98eca4b2a6cdc2db26f935f6178929c9aef) (ReplayFast.packedGroup 6 0x49f24a4c68f21461a2a0ddc6a5099a2dc40dd49378d2e18ec80e81e116cd230e25e8491134d1b4631d84cd0da22de2431c54d0a921a2a41ec68d0aa21a3a395c27b0f811b4641e868e84931794697852b177d06ee266803d0d1d028e0dd85f501463f0c40687f90e723e6487f82490f921abc35d86b508df0b14166c5630c350b16210841f24ee3bcc009864d001e42748598e9b003618a437e8d28849306ec2fa80a321fe20343fc87391f86108420f8481058a0b347b1932f186a3e8c2d2927700261934007909d2166092449f42cd837617d405190ff058a20343fc87391f8610847cc848122ea11bc210841f0b4a49dc72080130c9a003c84e90b3236a006c37e90d4858b06ec36882c505991b460dd85f501463f0c210841f1f3220343fc848107d2423c237c54d0a8e1caa1f4c37317010b360dd85f5014617d487f8fc31f3220343fc87c90d62197c157c421083e10144f092771de6004c007909d21663a6c461801a852f256458941f380be462a0ddc1f30be206ec4138e21217d06ee0f981bb0be244b43cc41bb83e617c405190ff0b0e16f42dd8297055e12ec1668cab007e0c1c3e081bb244603bc75f8fde859b161c75a9320855f1c8c0f942978b0e17c43918ddd217d07ce3e18297264e07cc15788630d6a25242f98e8a855f07cc41393270fa20abc1808dc307b20db415291a71522118c1958f41032a1c7c1d742afa64e07cc41387d11fb60abc1c39092855f07cc4138b2483e74c9c89681f307d20b341578fdf073f20641f287e8855f45c4237839f055e3fbc39b805b24223782157c5092866401c6e8842b16ea0abc4a086490dd10e7e180839f0c9619244a0812f1a1617cc2fb91c91ba20abc82090c688df18f4668839f0e32441412f86d9286610aa1cfd28b26c60e7c8eb842b0b1e2f34a1942cd87d207cc18082cd23760f947f78fdf0a12401c23786eb15c22bbc5438ad7147e18a469487391bf630ec4a0446f8a12401c8ef802f12810b361f481f3264e11bc16644e98c621b42166c6af060242546e282cd002a163c0978f611be50b368ab8301126e1f0416681e1203911be668903287d307cc5f09326873f4a2c9b1842b0bee462a0f9c387264e0e7c27483e908de424c40c87e90fca41fc1f3915b073214b40f985e70f764a3c95a43e9873e101499383e90c33186492844e9873e10148ab84e915ea26965708aef150e296451f88c387960b1c0ff88c2919f17dc0b491068c332ab455e8a8714b2288c1e580b489d30e7c993846f01d912e68638087060e01b2237c04506f6279c215807509d10e7e076846f00e201d41cf8387264e12e484984e98d7601144eb837b09d23db225cc39f264e20643f487e51b920ecc3758ae1150e2b5c52c8a3f2152233a237c39f070e4c9c85383e908de1aec849446fa64e429c237876b0c3247242f98563168612e44a08307134a0eac5aa861c934b46dc30e44b98ac612e48fe93808c3301cc2fb812d168603c40bc87c90c3217942078d27134911be99390a707d211bc8e485f30a1e2d0c8f089411b0e3f148d990a0a3c317cc80a50a7873e0e1c993907f1d7e424e9988af4a0ff43fc2f985f723910fa640c87e907d2456c2b48f4a873f0e7c07640d781ae431a7caca4f24ae2b6271bcc1300d933e680b9092934b2694279446f8bee44421cfd157264e1abc67c920520fe01d42378e37002e0c2409790c71ec20ec4201805d0a2a0e7a71bc937214e0c1c12d83a907623e5409490930cd911be03a863d04be11bc15a8e37214e304e1848c129c6f38dc6c350a79c8e1244036446f84be18f4599830908dd38de1838f951c6d11be12f863d1bf61ba4723846f00d941fe71d82150d5e206490291c90be62d0c853850f20fd429e49b9209214e4784248849b0cd2481c03751e18cde391c4d191e0a14f19ac33684911346429c1d45209a41219bc335901722c94826248849b214e01bc7ca866d240f245c3994f9593463e548b252058bee44448d8c18b220d33e6357804513ae0dec67c80711ff6185c5a180f524e133e68d8821703b6365467c8244873f096c1cf94310bcd480e2f985f72345478618383a8a39b3fbc1cc852d0bc946ee1808bdd075204a40978f41280946ce09490929bc30a346f051a393b216942e98456a33f365c94f85e2a33301c403a82b121460ec41d4823f0252459266cc82319b1365e5a1825b04a24be403644e18d522e4214bc29709c23ec46cb508fa36a423c2d2519586f2461e0ca8ffaa2eb39bc36087c8a2e32064835515790323d928a8c0430489453e88b866b0a5a018289ac379233144ce90486cea0ff40545a1863d284a41fc2f251258206187288fc1510c39445e337828d0cd5441e096910728653b7e0b4807324f23b7c30e5111a21e04b45a18fc500d5443e03880731cd5441e30e8529081d43fe40c87e90fca456c876c5310c3543a657790df8dfa2b5a86dc3451969435e35b906ea19f161c18087c11d6a00fc0978d0b0c0e44d400780ab0646431a846c6412119431e9d783ae9bbb16f42dd80e9097645448468ddca083410437249d195562b5454c848713a13ad61838eb4a17f161c85f85bc8d8b1b1453550bf9e6e178a85cc4f908e642ba85ac6ed194d42a61a08349144913962728a5298fb0d0463e40d782a6035a853c309060e250284bc28b03e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x456c5b1900689bf191c3228940873b028c08686430c8e191406a85f10be60e7426684df17f6389434844df89be452c348806d055a304a26fcd09056238da1cec0a301aa043430c85f30c76190c32386450f7a1f243e78819073a1a1c01f914b025e401c8638e530a2a13f47ec8dc0873b13ec279803907fa401a152c07100d60c2413241f398da0042086c0d50bee043405180d50be207cc35186a5054907ce5e2810d81aa028c086869d03de07cc63685f7002107ce051810d01aa17dc34e81ef1d1607cc6f9800f074e304a0f9c69d03de004c3ab82a7104618643d741ef8a9e154c345410d81aa028c0868daf03de00641838b5f1ae2176c26f807102ee3f143b889d71f3a269a0f7c0a303de36bc0f9858d22e22d9a0f9c1ef01aa17dc8b880a31b5e1f045b388190fd2456c1ce85050bcd07be08680d5014607bc3df858d0b0e176c0f984df00e205dc1d88fc503661dc47cf44df8022096c1d88e8b056e1a8c25cc4cd1bfd07ce0f7858f0b1a043405192b51ec2272c4a7806b00361a9434b86a30e7210ac0f941ef8146493405181ef0d2e1a94817810d01aa137c39589630ec2097c37485dd0a222d9425c472b8bee124c007909b13c242648598e9b00361ce4741805689bf028c0f786a30d2e40bc52c8af509be4a445888a8686432bd426f87da84cb09941d841ef814640bc08680d50be217dc4a48e8b06421cac1d381ef182600fc2368e4720f603b2395c76104be1ba46098511007d0c862fb8493001e37ca0f7c0a3021a03542fb8e8b129240bc99683a7182600fc23684bd08ea0a9c19081ef0e5a035426f8af525620ecc2f382910252018430c8534854f0aac153868c8c33184c3e444df92b2241c5568aef15d22b5c7758a9a874f0ab4158868c864303542f887cf06f603b2086c0d5014601d4788854f0aa61a2c352810d20da1f02086c07500e61efc96685db203d03560518b930146035432186470c8a1eec0868b4319a201b40358957236a1dc48a586a30b8a1692086cb4300dd035606a810d1046159c30d410d8146035403983210b0e04344138bcf178a1a8c152c049232a32aa0dbcabd14b224cc511410d81460c8408686a30b0e4c9a086c3210b0e0a9400c8015014603540db807500e643fc41e820b035610ac6ca810d126e33e4336410da64e13042b187cf215e1874086804686433f6c152c0a301aa4b340db90ff054a1a5c396802b161a1caa171c27b150d0a9605180d5259a218c2f0427b95de329c51f41b79f46143c96740d581462e4c05180d5036e00641d3858704f6209c5e787c90d2e1a8c26682e3002235ec152909706410b8e1838019002a01c420b8771134d09ee1d38587036e0c1c00c80d501460b8c35184cd04f60c846bd8071025a1dc480c83ae86430c1c0d581ad06421a4a13dc3a70b0e06dc00c80a305c61a8c26680d5060e005413d8d7b00e21dc446789a684f70ecc1d38587036e006405182e30d46133487f80d50d2e1cb4948801503561a4c39c8e2504f6155c57a87db12b633ec3be8aee85c706dc18380d501460b8c26f8d7b00e204b43b883af03661a3226fc307035606b434683219c4a0ea2171c3a70146161c0db801901aa2f3426687cf002a43fc26f82e31fde0f8c1908fd90ad235ec78a8d2709f90b8e1d9833f060e186484b8d7b00e21dc44eb840505c51866183820b023a1dc41558e011c4a08d48cc44df8032005487f80a3126e33e4336866b22ca137c88f43a79fb606de06a80a31ec643fc05180d516862d9c30c86a50d2e40bc0f7872d11f21f042f1812d074e4cb497c85e1052211d40db48f996c21f0230cc0a31ec22d0c6f040d58146035400a80190c321a8c9268587099a23e40088761195923e605180d50c321a8c76f89248c33028c87f80d5124a098418388f90b0e3a2c20b812d075e0ecc5928bbf0c3247348ef8fee8c33028c745816902e6101476f87cf067e1864171c2e314b22b5c5778a871f5628fa669cbc71ac10b8e5768a3d14ae2b54542923d05de0b8a30ccd930c312efe05189251d1605a42c38019002a1b4472b866d0cd606ac30e84df0d1d2c961308307124a3a2c09683af02d2161c00c868b0d1a3abc26681ab18c6254626f861c924b44445df48f99fb603560518b250d4603542c6858f0b0e4c020f9c58d0b1e01ac4808925256a161c02481f312a246548d141f38dfa015c16389e119a60ecc8dd40d581462c9435186970d4a43fc0f9918b205e016c47c8b4301aa40748208761238a44d48d15041a03a1ce43b089e12166426c0098e9b1d06015c00d501d939614444e04b25a1fe028c7b081f3231640747458b43164a37cc38c851100261d844e0501d81463d8447cd10f11f201aa7d5c6fd1f55370602e8dc09f47143c7d14fdb860e2d7c0514fa38ebe2dd27ccc255075d390e5438e43147d3d8e2c6858f16cd3d862c6858f1be53a2e4a48bfb16d61a32712c2b70ee137ce01e803f0d1d37862f085e3025a252423a803e961b131c5864389802600441c44d0b899616ea668c6450c8e0e22655caad153630ee2e98a22964b2d0c88889630026004401f8b24979b1a3c34582b50ee109ee051827b16ce12943e089a70ee2467c6cb8cc70252177c1d4853511392efe6fd876100212c968e98cac952312f471249d78d1a083c0d9927d2295269e3498cad0366) (q (ReplayFast.packedGroup 6 0x29e322864700d901ee03d8831014d087620d87650ffd029e2fa807b0b020c3c6148b170ade2edc7ac807b0bea16041878c29162e15bc00480a704622bc45db8119202a29b496f8765043a18f46d686eb1cc238346f58a82843b002405385810bea08c45788bb702322bac1878a6d15a64e5437e821d1c1a2054541430f814e01ec0048b51129e04ae6ec92de814f17d403d80a70e9a0c3a053cbbf00f617d480a8bb7014e160461a800718da36fc0958719164a01aa636c5f5201230d62fa807b0b022c5c5db8b51025a39b45de92a8977f160403d8b170bea1784284856f176e3d645df4acd95b6293c53393c715992efe2fa8581177e4db403d8581162e2d449544c13a02a17842f18509024a22d46e64bbfa72a4b124a7c7630a1e2dd44a74b69a0ea1bac37090150bc614246e64b67901221225a3d2f50729182e53e8adf1c1a299a02ac3c300aa43da167c153136d01ee2fa80a70b02178480193870bea01ec28188150b02178420c90350b5101ee2c085f50bc213fc5db8231014e002403d8a9715ca2b745788ab9168e2bac4089235059e182a5a3c6310e761bbc8998dca8c17159c693821d0eb63cec30f407b80f6140e2c08e51284216a203dc5f5059e01ec1cb8cc4880710345a642cf976e04b42c085e1102248d42b585670a2a47f420f904a80f74c545a3807b152a29cc5228cdd179248ca03dc5810bea2edc2f0812d168e08c4094812f014e164c201826915f21f144a2894b129a2f1c5fa8913108a0b3c9308b1118e60f2c91982ef0df201ec9e989952059100e97c840300c2140c3059228968f17d411892a28f2b1e544fc933314752ce616e81e304892c9632081df0cd926de5e880610fda0a2c336495581960cc2305c3070022096c93b83a88c0b0dbc89c450b9aa63bfa199cef70fd1029e053850b066618143058d910c86160458b85e31bc605bc14d8e8a86671d74321860505420ccc5a38ece8c1318144db41bb837616f2285c0a70c0a16045f98bb7270e02840b684cb09922ddc01f81bb24ee35ca053c581014e17d45db8b17202a36440b784cd17f640e2053c0a70b0217d4285860b0c1208c437885e08c131d4c3fc8b2510261822378c63b10c6349c3359017229d182e2fa80a70b022edc2f08ecb1bc61ff4886880110221d9c79d8caf0c39182640089b70c12191474546099002108c4db82b3099a1a422c8c6450c8e01aa285cea70de108c64038230814f029c2c085f50de242342c093430b510c861e98e9e863b17845a1831c821b1914086431d90c6191c28542af879620fa004c009055e1a8c4e4430b9df626c2116c4bd09e5002624080088377178428a85e300ba4312004c2af1016160400486430eba06ec18e86090c160c2c84c92e1045a38c433086e2863b1d743218d91136e405426690390d163b9c1598fd4861700240dd82af0b022ce43ae86430c12182c19090990b5e4ed404f918c83770abc053c58116721d743218eb516a20c244a789cb12aa39aa004c2af101616045c080090c761a5c3e085910616125c18e89b70bc64b842ed80a70d1e01c40dd906c863b182430585da86171604337831d035e16bc04f830a8b231604157863b0f821a5c9268f6b205e0c246f984970cde19ac723822920f616bc2c89017019d002693a80091d964e4a004c2af19ea49d42c09395170249d40048581055e493476586090c164b848038b6680131f1c01580090e592d9e3e489490fe2191401e869096cb08343484b6186022e541f0827f075d2c9669b8800961b11d46e749d7899a1a2a4dbc767136d269e32287c092af1d4c5b449558c12182c00942af901a0aba4a7c5810c121d8c28783330bd219248c94937801e004c01c4925801e004c00d48a58b9a2a4a395cfa708462fec8564685817e16b22d2c955116d0abe34289250b023ad45a88f89055e39bc5a585f50ff21d8c00789d90b4a004c452872a858b1bf46ac42af9f860b14492868520d624dc405894f0ff21d8c157494f8c120aba162c9250b021a1475a8b5120d63e2449b880b06021f046ea8c230c4e0b143fd81a51f2e3e8439c90b3001e3a6c7418d2900350b168a687390ec60b12342c5f50d0924ee76586610dc924de49285f51869198676586610dd124962c089250c1224ec3fc493394fa283453b8a730d0e28a2492c58124ea17d484348f9801249d2467c60917fd202e2fa8fc313262e02395c5cd12bd1a1e25881ff069e03747c38c868c331d847da45db899a25222a7cb791c8e07ac02f84a084cf206413344df90c611d44a444c79a8a26d21cec7610dd1041606b810508423f0a082c0d70146041434e880b0a964cbc3a9914a820b041406b84191f850c8600c8011099a1da46ff42a5883e458a150c41f221904363b384c70d15041606b80a31e3a20342fa8fc30ff22ffc87f841f0e7249dc7208ef32166004c007893f00361bbc08286a50d2e1a8c74d8d350b4a329c7a88eea820b272406bc0a301aa043432286470c86035c0968177054903ce31d87bb098642e42df87cf020a011a06bc0a317260c84051810d0c76191c3de87bb01aa17c42f98827179e0e743518049232a03cc150812f2086003c0558dc301ad0a86323864505410e765e2832181aa17cc051839d0d4604343de84df025e003c86380a3021a18ec32183b30a9e4a44190454f9032) (ReplayFast.packedGroup 6 0x49dc009864d00360d3449f84f712791e264088815100e1e242aa9103198d1e264038009155617d43c4858714a120c626593648f13002440392ac849317d412443b78bea341415b87fc837717d40dd89fd150200241db88310f122aa45728ab915ba02dc53685730c62295417b885d12a62b34575875b0ff12b3617b86ef1962369480d8a3b07662a0c16a83690836116a540d34717dd1e2600485f503760edc41889fd000e2a045668afb0f123c2a57dc7d51a2a1d6c3ff82a90f5e15b495c4acd953a2a9c3ad87ff0552172c3d7856d15112a060dd85f513fa0edc3ea800910621ddc68a841b0ff9119e37785f512324bb468f43b78bea06ec4fe800910620edc57884670eb633aa233c5f50012119c95649fd8ed21fe21dbc5f51a0a0edc3b48c0c906306ec2fa841f0ff9155600492ac8377204440a8807106206ec5728af115d62a0c37789910232155431ace0d14d91556418880703762bc44088aeb15ca20542fa82a10c6a2b744ac89110aa926462c389678bea178a31acb8b1b4a0c04815460b85e6075418c41bb9062201c40a88110c6a259c0dd88050c1626444fe8acd14d120162c38a6b15020bdc1a68805116e32344ecc0d917e520165358cb910f62762305c6ef0c1618c4402890f0aa9201670f88048c17161c2fa8e750c152b6e4be89eb1d72297a0ddc58700ea17d467e81ba93b317d453589d91501259e5738a6f150a2bb417b8407069a2b6c56f89670f892b6e0048aab0b0e17d4528cb0f2851271e31d91f28c6b20c42c38009100e205440885f5083e0a846b9873926ca12ac6638adb154a26444e389fd15c629fc57d8ad90f8a25144a58ba9178e2fd467d86270f6a34b431986352052408c8178a51079631cc5a08b1095b7204440a85f5054220c420f9365095635cc39c8cf915022b6c3188ba98cee2ea46244cf99022205440385f5054220c49b284ab198e33e4664890f12262f1c4a58b8b0f8a0c0457c4cf99022205440385f5054220c49b284ab198e29f467c83011f362e2a67cca7d1f363e52663cae715be2a145768c4917523322418c8310012201c40a88111a122aa45728ab915ba2bc45758a830ae618c43778cc71daa29b2663c8311a122b74572881115d61cec4038af10dde18c440a8a8300122aa42fa8b4319f234d45c58d2b12b2256c4888df9123a4b5c17786cf1476295427f83e125f2178403681d9198d34d656e863105da0c046fc8a5512b248ca684c8310012201c40a88111a123456551898113de298455b8a771d722aea684c807102a20446848ab7156a29dc55d8c49128a2f1c5c5923306022922684c8311022002440388151547171c5514cf9883e17d44004b8b8bea36941d98b8a954725f45558aa5154629d455386ef069a1f142e5873b12eb25144a58f5b178e244c4ba807e906300244038815102201d42fa82a10ed2443415988310f2a4a4467c8aa915ca2ae45368af115062b4c2b982f7203618ac7c74cf9a55a33d42e3898113de298455b8eb914ed33d64be89eb14be29d4677ceb9154d237e46f8aaa871b0bc41da838c98db161c69b4389801e0e2262ec3c31d323d525b4c81327c909960d982108493178c12485e51a5e1efc14d852d04ca39341d8466f8cde2da4817488785e22a0c67793ad176a101c3158639110d2da60f092cc96cb04b421083aa96b304a48004b578c7600248178b79162f07847b04acd9d7229fa404c80915ed29360f3836f0651232e4658882924b108493b8924926f191c105883c89ef121c7a3401b8ece1ce496f909b16ee004c008864d126e0d3449f801b0dda3d1c5d38f5b08fe3a6c2ab84f693b30bdc4ec49e190f627661dd8e7692cf252c4a18913163e332419c84ab20b9257e52e8eeb14c924061d9883e91eb01146af43b78eb62d62135c3b7086a09ac1c648318c8a1a4c2c684750bc11e5631d916a8f0b133434944f78d4e13da285c6430d4a1862200c45b08c245848c7828f02a21002276c48312ce2caa201c57b0f6e0d3420188f484631a9c5b2407b8fd2142c3f2400980f64d4c00441d790223ee20b2c173100104c603880751b22190c745411594da1e54541405b808a08fa004c5f5176e4e8c63685810bea1784284800900f63b5c1188bb7202a2c5c08a92750b5611fc8e5805b1c0e4b7c00892c1007e40cc81c84191a2a2d5c864411598da17d45db807b1dae08c42c08b17202a016c004927508fe04c403592a102ca364430e84ed0bea08c42c08c6d162e376403d8bb702ca187c40a83fb0c3a155c0048ed716d205b46df85e10b5602b475890d115f204543e2837f128a252c4828bc717ea33ec4188a4d0e721b540eb82bb0f0a2b349e9413193c239b4703864d25be42cc0088bbd1d0600e401f895f2072427468a86290b9e242473889d91296240466e8c5d2135016e0388765026201b4325805a96d32bac5698af10dfa33d2526c64b1cd21bac8608a4d14ca2da456a4cf594aa29b45698af115ba4eec860413180e22d440984cd199de2be452a405b80ba016c4e087370a224f42656c6b322f131b603d85810bea2edc76b82310bc21cb493a8d27005601cc2b185490c36187427d88150292065c0838e50986b1a6431d9116985310440b78800977f07847e44b8b9b2e2e2a566caed14a60f04535494f95ce18ac56a4831959a2b7a187c4bd08f9))) (q (ReplayFast.packedGroup 6 0x2b4c47485008583006c4cc89ff00122aa457281cb10222bac40a8a83100e2bc455c810d15ba01fc17b82f905f627340ddcda50f4a40a41e6884b113220bc259873b0dde33244878911123224bc2748b7d27fd01fe39d86310ae61bbc29b8ee310be4334487892d123625642f685eb1b9613a46d2901b101201fc1e692cd0f06212c0cc889916f904362fa81cb0ece200400d8ab91022201c40a8073037600247d38381021a0c740cc8647126e1a2c62c868d10c60ba42a181f5035606cc16082ef14aa2d5c39684a50a6a44147f782908583006c40a8a8314760d242fa81cb0ece20047d3840515ca201c578881115d61bbc0048537155227fc4e6899905820cdc31b862b116e2f1c207431d839620542fa876710023e9c966831c8703006c2fa81cb0ece2004202800915522ae44038af1102a2a0c4088aeb15ca27fc4e6838114760d24163855505f60be4304895912ba241c422813f0a3a1bbc37a84ed1bbd182600d8815150620445758a3b058e072c0048aa915ca201c578853713fe27344cc8da50f4a40a41e6884f106a1474377864f09061b1c6ef84d7120a01fc49687868aab006c40a8a83147617d40e5876710021014572880715e2204457586ef001214dc55489ff139a2664160862b0a3b2b4c34c934e881f006c5698815150628ec1a48ae5100e2bc44088aeb0dde00240e58537155227fc4e689990bea48cc6d287a5205229541d983cd060240bc427884b259a20d40f080e106520cbc79a8385021222ec30e8cfb0aae345a160c3490ae6217c46090cd11aa24bc45b85ed0bd60b0419c8faf0a390e0600d824980122aa455c86a7269d072e00d81bb0bea4b7c12481cb18da2fba0e5c01b03764b7c1248f8914da0bdc0048ae515522ae42b9855515ba02dc3188ee314aa243c0e583811506386c0c68e8d18421ce46598a3a8703072c00d81bb25be09247c48a6d05ee00245548ab90ae62b942aa8add1dc622dc2fa89f9143e062c8fc934e8397006c0dd92df04923e2453682f7081e00245548ab90ae62b942aa8add0c62217c4ac8af115d6072c1c045558012006c5548ab90ae606ec96f82491f1229b417b840f15e22b942fa86750ff21ff43c087390ea62a0c57583bb0dde1f6c4ac895312ba155445788b910be21144fc86270c56221c4d58a1f15a6295451d860519e21efc58142498376006c96f8ae5102220544038aeb15062bc437782491322046409686348493006c572880715e2204457586ef001220545418aa9157215cc1248a6d203625643048add0c62399a304c01b049229b433a801b102a2a0c4038af115ca204457586ef0012406c4ae884512a622fc4ac88b9115e0eec5548ab90ae617d444382f7080e27e483e8e0d14aa217c1c78a1f147604641b786270c561b3456985551aca079c3788c1d0bd10926004801b15522ae42b982490376006c96f8421102217d47d942498036201c57881bb25be20445758ae50c9a256c48e89590bea10845a1812d227a200439c824915a618ac5b9885f048e0bb41d8455592b633ec4ac8907194e28ec34d86a715a63bac54b401b8aaa006c30485f5127f1fe42a3854d00e617d45ae8d3b0c41006e2aa81bb0bea006c2c38bef071331b41c4401b927e06ec00d8a51154746d43c08a7694a300240dd89eb8b8e115c3c08a748037006c3048555037627ac00485f514a22a8c54e8a6115660eec17b8407159a3b8c2b889e0959b0d34469843702f617448fc8a8a93c317d44f04aa3801217d452885c708ae359c2e5818b23f22a22528c76f0ff127ae00d86090aaa17d43fc875313d626044f78a611d722ada4f5c01b0aaa18242e385f50ff21d4c004897d13d633bc52f46098aaa3e243048a0da6ce2fba49fc0091a4513de2fa84f68c1306ec2aa8608927b1be437d884e901317d4982460980123e246cf85f50ff217d432f45558aaa06ec40489910b0e20442fa860918520e242fa8de90f3118264c88587102a17d4304838902da2fca404c5550bea06ec2c38991025a0e249b28549280515560048d230aaa2054408801b1012298453b8ab7077636944ac8841102a312453b4809902a00244048edc924b28a41b38a0c9013202440880091dc120261a6801b0aaa1bbc00485c714be2f8c80d45558012155469147a58e063cb22aac7a50aaa14dc40a88110012006c4928981153a268453b8ab70ba21bbc1a68808924b205440887d500122a8a404cf5b0f8a2f2403f47a58aaa006c0dd80091a461d9c0398815102200243d28a9d14ee2adc2e8834d1516457c5588f470b3e251a3d2c7670bea20042028073102a204400485c70b9625f44f58aa714ea2a24377834d0982158c8af938115420ff43e28f47128e2db44a687e10a4a28b442282c11d3d1e2603f8d168aab00240dd85f50aaa46c46b3464d825a17d46d283b316ca1efc2f145558012367a00dc5f50f12006c5f78c6d26cd006e3c4801b0aa913de2f08b590bc5006e0dd85f51a0a1ff42078b6b00362e94a01854d1cd9006e20781bb0bea002400d84f7181a2d6c6cf44f7881e06ec27b92db073317d43fe8d050a9a2d741cc87e889ef17d42078d050012197c22b401b881e06ec2fa88cf0036003c3f48bb10bca2d8c697440f8bea1ff40b7927916c6103a00dc5f51a06233c3fe8d05037600247c48e4110123d9477989250f4a) (q (ReplayFast.packedGroup 6 0x19aa124c7e50a6218920e5c5470aa6188a0ddc5830b0a25020dac0cd1ed1045e0668373228e045a0d2c5cd157905b61a481ff111d056e05a8db3014502d61bb8acb01ae4afc543837114b22ab41bd8a2314e20ed405a8abd14b20bbc5438a23155a035c53883b511ce22ac58f89d91bf904e6180832b1fe20334146806082630414565400b83360a54138820700160b22095c63b0d2e20f43ca410d8f7e17ec09c40b7977642ac2dd4099800e298a049c1b50f7e1ef441e868d0ec21b547598010810f1fc43f9817880ff1d8c3ae84ce807f266c4bf815317a100e67f391bc806705740ad83388037001c9434009955a0bac56b40078012202c0034009801227240034009800e002408285f5101a028c00d80330ff21ce478e826712ae120435286970d464a4401c803f15c649b4568807f152900fe004800701463c7408285f504ce255c40687f90e723f0c4fe8f8b003600cc352869700724a44351867512ce15c401f8a7f1c9229cc03fc62b087100fe80d8e5f12b228dc5198a2b120e3baa01cc8df154d00ce0038009014604142fa8957101a1fe439c8a5f1e3a29a453586ef0f9229ac35286970d46330c7a8895e8037001c2fa880d0012028c08287f90e723c74133895709022a145cd8a6f05ee2aec555857315da2b9c948894f15aa148c3dc8903125622f47758ca713f22a6451e8dc91441001e2fa801b000e01cc03a876300fe4a544004007807200fc2fa801b1a22069455c8009155202643fc87fd15061d943a692df084204345368007016e2bc452a8033274d00fe01c880715e200fc53688151506101c17b808725be024c2c38bf313c2036407588b7191a04561a58a1e8127204401c8807007e2bc440a8131274e17d4003808725be29b417b8a83080e0024554801b157202dc52a80331002024c0b488b713f2045450f8ab9025627d2019c15707762bac39c816d15a63294019416d9cae18f47ab403395ba2bac4ff89cd13322b4c37e80328263021c01f8815003617d46c890cb17e600e4403803f14da20545418af110222bac00d82f7080e1d7404988d320fa28ec45b80870bea36447c590150c864b7c55c89f9143e04c434681f504163c9c7b089cb14aa0c1482b413180720922043c039100e00fc53682f7102a2a0c2038af100122044575801b0bea01c43b28801012622dc469907d1476021c003813117e60364646833f06961cac50f80450f3104c65368a8315522ae405b89f914aa287c08a872b025701149a740878072201c01f8a6d102a2a0c578881115d6006c17b84070eca024c469907d147617d440090150c8604c49db928b0d4e1bac2668e0d0b0e39d201fc03900362d440954039803617d401c90bb003600e401f85f5034a00249578d4c807f006c01c803e80ab07a4336403f801200fc04381a502da015447d89eb154506962fa858717de2a041c4416d810e00fc217800900a9021e2fa83b70ffa043404389712135021e21785f5076e1ff40438423021b34141ff9278810f2cd489387ee8073006c0438038812727843dd89c4810f205403a807f00e6108c0d2407f8a1e1d8c2fa8b75259a462c2f4897b232500e60048807102a204400d803f00fe021c00485f5102a201c01f800700aa161c5f985e10a2203640498a5b14fa0bdc0868e6d0eca35cc2028bfb05524d645148847067e2be48bf8243047a03a40ec8038821b161c2fa816d0bc5024e0048815100e00fc02a8bf301b2161c1a68093021a0bdc2038c8d13c222da086c00910222054403803f00aa2fcc06c809315b60d342c3897313c6299c3e289451296250c4a68905178e244c58f8845021a0bb417782f90f4a40a40dd833d21ee07fc7898bdb184619720ddc7b5080a0cd464a8d72821b0d3406c8339080a35cc3b2911901d6282a049c34d14de1f1417b8b2280ab1b2495693a915b6015417b92e880ab0d343e2894d108a250c58f894510f604341dd840700aa2ed46468037071e0e440d180930cb504369748ada80ff006c4088815100e002401f807f010f2bb455388051e1501fe00d807f102a00fc2fa858700122c3c96885870c8627ec04385f51b221014321875d021a2714625410d801217d42c38b0f10d5021e2fa8587161e201c004942a80ff002400d8815100e204401f92ad275201fc2e3898113de3ae4530407f801233d201fc00916a23d4c6ec8457002639b4007803f174a4b6a00dc0870396006c03f932f15d501fe0e5808700e628340e580870bea24fc00d80870bea01fc57b8a8280ff006c4cc89ff00122aa457281cb010e1ddc0868af1119e2ae456e807f05f20bec1c389cd070200240e580870eee043400d8ae515522bc4467838715722b744ff89cd133206ea086c8cf0bea0e646064087810e161c00d8ae5100e2bc44088aeb03964d9441884ab15ba119c4878cc8810f006c4088aeb15ca043456e873b100e2bc437788151506021c4868a3a810f006c4cc89ff00122aa457281cb10222bac40a8a83100e2bc455c810d15ba01fc1778a5505ee29b417c82fb05da1cec3778537139a0b044ac895b120e244448e8dcb1a3e13a454b824705d20c7456981e7010e0f847f784f709361eec33740878012021c64b43818dde1cec4ad891d09d233ec4ac891115fa1d1c8118f6e863b430457e88e90a350ba66e58a970e7627344cc86b315fa) (ReplayFast.packedGroup 6 0x1f6c19b8a59076616424b3c6431f6d257e038894f04c5255e32191151ec224fa4a7d161082e117a49fd11322291d5e350891a8eab1d5c3aa800e8c07143c30191229257148468b491b8c863ca2486ca131516174e2e98a9c91d3001c56248e7800e2b1a46fc8151f4909f613e82e488e711cc00c805f0a66446a467c8110bf61ffa009c0450025223e1b780450d66079c3028b291abe318c18284911be5221e307860d001d21ae1ba8bd890cb1e0440688fb10c7003c2ff90ba908f3d948c085fb150213744f648318d5e371424e8e930b621eec68948258ef610ea405c5d31519202653c8ed9146120167d387fb0aa61ff23f9cb0515dd1e0e0668b1880df0c0409990c708562f72036c06f00da01ac007476b9516283c2e48a888e572b840fcc007158106a62fd8a808063250c58f81ff06a2252c48986790f6a0cec19b81630c6619f40fc88430b9603740708b0b105e00c40d440138ada1ae427d400f802600440078941000e2792385c99b051e25fa37fc5691ba50bce2e582f283e715e431b88c0807703ac07481f3007516e62dc8175129112fe1818c7123b212fa37ac8651c211bce31d8e310de3447434746cd808e13f2342ce791d0e03ac8e1466fa2ce16aa326c8270fa118e62c18afe8c6b00bc905460993e2001c50142299c621324756863b0d2e3a040d582290a9d14d60038a788a4714d400385228beb393c3a591150dc116462028bdc8ae72c342ae886313ad15763238591014e01bc8a544c7936a026c263425384a6001c19a4555875e0ea40b78dd08a6b37b457a4523957e2b243798ac28a3b319c5574335866a2a7a28bcaaf0a2b2a342e68a148a0f39ec70a45018bf6186a27bc485182e01cc89044af83fe12bc3a0867c89db38649f38c08897f05d42dd44b7950e29648188af4864315fc0f8c5bf0b7605d419040cf80ba017c067801503e1111e7628447090912961838f98891b4e7403044858afe3c945bf44478afe0c840398175182e33ca190d1210b55050e511834505de0c344578893120e28fc1be8383039e10bc65a8311062a2ab41d980ad015e050c2468aef19da2ba4190881b088e2bd44de86fd14e239546c3847f037616b2190cced039e280c4ea899f0642389c5708af513e60f4437e8a9b1caa19542428fa8891b411c4128a9b17f201046188ae088cb16143424439955a10e42e88af288af1bfc81d4439920e10e422b848d15e9115e55685d314462b5c457881908ce38842328a8688732ab42e98a230872115c5438ae10d3a289a246c4d700122b5c57786fd1caa28fc240c15b1595119e40c8e211cde2a1c8618a3e88cb2ab42e88af3076a0d2a21cc439155a2b5c45789071876435c51f8355039e3d345c244578cea11060518aca88730f2c1da8af522a629c2207cb2500c10ffe0fa9050876f2b840ff90508733073c37e8f4e87131a8c3578ae115ae073c5ed4381915e2ab447382f1069704c45384321839e33b45ed8e2715e90c7623284b685e7459c2d4427197061dfc827827104363c4a16acc390c6e1c2a104cf4305e61c2c0c7c63911810626431851481cf35ac0c4906101d2063c1048321007612ec2c485bb01ce0624830818f041203a4190803b09760fbc0758045063a39b416a88211d110c7603a8545042e13d46cd848d00c108261a58389031203ac07480e7063a1aec006818f02660dd4022839904120edc16a82b30476366c0ec80610076123428384bb070211f21dbce6d085a12fc1ec8301075e09641308061007612346de420981d603a41ba8589007607641048f3d08590e6620d8e6d097e18341db90bd1a4a1624220917700750e261a5831d01ce0624359906101d603a435c8375008a1cb41cc803b071207649258a0107fa082473683ff0c1a43d21ffc76b1f7d0ede30685ba8733063c0c4906101ce0c7435d800d0d66011400c84bb0b120e041cc84f5091a463c03081e31b364dec10b418f86ea031c0c78d888733492c23e85290a82145a1c0c1890b1212ec07580450f7a11cc6bc84f50a8a2fec6cd856925c90d2e0c480eb01d20dd40228381071212ec27a856906ea0d2c6c4818f05d50d2e1ba80c701fa0d2a1c4c98b007607641048e6d097e13d42ae918f06510e060c480eb01d2039c1ba8045070203f40c783891cda0bac246803b03b208221c4c0750712006424682171b3601821c4c98b22910e060c480eb06ea01146c480c70696123476181d9041239b42fc8d8a83130dd40228189230d0036003800c83130dd40c48d89018e05cc1a581751b150cd62b98aae8643076418183ef24850c760738375008a0c7403980eb03122f0482c8321003242c2190c375063a06246c480c701d6039c02280731eda346c0f1856900c10c761ba831d032a362218ec0e706ea011406580bd018e03f41908ec3063a13e425d80f4864300640ec8b29188e004407a84bf215d0c76761848d231e018416d832081cf0dd402286a721ba0cd40738e6d09820c7427d84f9019602f47618547092242e45fe80f481cf1a9c1ba804521ba039c0b9818900d6362425e80c709f613e4297834ba31e0fcc0304335841a0b5412143218642085c121432180ea01c416a824317f6116218ec375008a362427d84f9031e14bc175d18f23da0182174c01701e90b064828c9f178e18ac68c8c8305fe0c8214ac63b0d32)))) (q (q (ReplayFast.packedGroup 6 0x7844ef91d11d5a19b419f80470e721bac27d85570f1a3d6c2ca4139a502026c0c2934b053e1234940809b0f7616242c5806d02721a9c023869f030a1efc2fd8beb02ca40e4349873923421e040b381731c120e146c59181201e129c94881ad09ea488c2ab86611eb628720c2c587158d0596341816501dd04e6857868f0416011a050c61b1f761f94298873081374a0424685bf0b7605d42f885fb01de2b1c14f80a10d4e4a0424685bf1c1216ec0ba80170136131c09c8305002a1f144a28bc7030a16fc70480470b7605d400b809b098e0c1400a84bf0db60cbc1c281bf1e8207b402f8285094e13d42a286130c2a003c289845f05661fbc15b86930dca2b5c3139291194506162dd85bf02ea12fc1d987c10db6190c1c283ef25622bd2050c48d25020a7c2dd85bf02ea005c04d84c701420c1425f84cd215e189c32180470d1206fc11a822b065646942a991a1001e389415883b1158e06148c78eb70cc2288a0c2c5f518b64a440c24689802e1234940829f0b7616fc0ba84bf215e011c26686430136131c0508305201e0cbc9ee822f234a154c8d0800f1c4a0ac41d885f51d6e288c56386618baa33d455545f58ad2363c23f82d725262b1a263c4bf0d3e1d5426690af0d22011c117822b23e104e6940848d0b7e0a7c2dd8175027212fe31d8699099904e600a829f091a04e4146850d097e1a9c39885330a6213ca09cc139250212342df809b060a00542dd8175098e12fc6a9872d032e0cbc3f1850784923ada263c305002a0e142634139802e0054940848d0b7e16ec0ba829f0272011c28386990a1a17d42998d828beb026c18293228a1b0a340f64507899a18ec85744cd83de252209cc305002a0da459884bf0e5a1a6c09c44bfa50212342df85bb02ea190c8e28693041a3a12119c4bf0465123694084c3053f0a7c50f8f2b1551115622a8aa91ad2500c54e445588aa35a42e894031515115654b85c528062ae2225cf7d1311105e2e88a8c8803105c1d4431f882e003a175c68d107a1dc2131c353144508ce3df830323b216fa113c58f0b1a01b20c2cad715e6288c1a98ca2827318ec89c406b86d201ac0418533046604e41f7832903b2089a09cc06b010614cc1198cf10a620da40c281390032082c0ec8647037a098c39686d70b5215fc34686930d4e1334788845484c71a84170823c846703142c285ae844f01b42c185a8830b01ac1b4832b065203140ec813980da01ac2c180830a6616a2041c3691c16463c246406b86d21ef4181830500d637cc0418185044e125c2998f7f05d6032c18f8138844f06140358083060a0c0c3de8df30f7e0da4678872d05c2089c296830f0b5e032c18f9150844f0614035808319e21cb41708f7f060a0c0c3de8df30f7e0da48c782eb00c2032c59c8043097a0c3c34584df0f16089a0c2c06b01060c1418187bd1be61c9c1198369092e14cc6a9873105d60a34065813880d70c041b486a10d4e1a9434d82330a663bf4131806b1aa60baca1080cb0642061216bc945120a3202035c78300d5098e353869b0a66128c350872d1f1a2d4c03586830196010c6cd42338f7e16a2113c46302d210020c2ccc5158d020e035831f06061efc0668b190196031432183691be604e4041806105b6091402184bd061e1b5434541398a66123c03080431899020e32186190f7e017c2968f9108fa0c3c3448043048101ae321806b030a1864041913b027106163df85850b064f740ec8df282730da48959349197e1cdc3a58f90810701ac1b486430e2a2c64041871b18b60cc47e781390f7e0c144728b8f0b5e123c23686610d1e1d7c11390a3030a05540b7845880d70da4225826300d62d9c58c80830e360cc40aa8139046611640b7842c80d7112c34d86a106d244ac321873705ae14cc3af85af001e2d143df858327ba0764035444b8d361a9c35083692256190c03a8761041a112c39b85330b5e160c2bf87848897190c38d8c5b0f7e1a4c77e85ae84c7098c1b4800f0ebe0b5c58c80830896316c0a48fcf17ba0c14472850d1bed0b5e34d86a106d244ac32187371f2214cc9ee85af03b216142c189ca84c70da40c282eb0a6616c201ec6a10e962bcc01e826305ae1c442b587aa85af2bcc01e86a10c86246c10582d71ec22b2a16bc6a11236098c3218fb70416141c38988b50e961a2c2fa82d7001d17d649f8acb0b2304942f345078e96190c3d586130ace003c2838f611825141e32185f485af491c5654263905220743ce82dd0e96190c1318df51595098e16e8a87069a2bd4350874b0c86017416b85070dc61b8413082628a0f0aec5438a710a0e07d43ab42d785ae003c6da8aca807b1a843a5864315e600f416e82d70e1e01842c8800f1886159c55e85cf0c4a064451145918e961a8432185910d191c3e388856b0f4d164601e82dd0d42082c3a586430b221b843d3852904c5164645a879f030e1892283ce1117ce141a01ec6a10e962bcc3d48da30f5e159c4b3800f007a1d5c10587130e96190c374826392ae393a01ec6a10e961ebc2b387a90dd622d42b6870d15ae1c3c4b3800f15361c4c6d1864304c61a340c38af503ea082c73f895f007a048c5438c49069a25144a18905178e2c7c2c88c77155a030c6b1815484c71d2c35087a90db21ebc2b38967001e1c4c00c826328662b2a2c8c7b51622) (q (ReplayFast.packedGroup 6 0x225e358867a8b17161c2c5870f0f72471c7e2913f1b0d202e32f880a902f273c40544f58b0e162c2c4870f0f7e1eec13090a10dc6100480185130ee60adc27a85c09017187c4bd81968c1b183487847b98e1e45cc38947258ec61d94007469d8b0e15fc405469b8c622b0a343c80f0b161c3c3c08d7f0bf635dc82491e28cf719048f74447959e234452143c784162e5a110c30523b21852040c0671c1e1f32033c7270cf60204033411f9c2a298a033c69b1332047c34e8ac100ce266454f811f13321adc518811f0d6a2664546811f0d6a1a7422383c70c5243441108a090b8b1a1c5244221878e18a486887251332073c1a18a1503fe010411088970f710f1e033811f0d6a1a741e38a8f1542285c22385cd1561019e03389d3023e1ad42c989991015019e40b867b1396019c2c9811f0d6a171448649cb9332047c35a8a8c8a93101c2a4481793322b2a392c9990e4a0cd40338aca8e4b1c9c392867b902e30bc33d4725902e047c35a869d078e1adc34d8727133227142238a7715622a2c5178ab314c235044da8725149127163db87b3151a28c450a86871581202691c88c08cf726641e38abf023e1a744cc8ac11012047c35b869d0cf6019c34d84c690132664525811f0d6e1ad433d80671536271445d8913108622dc4828629145207fc64381cf0686202411049c59332047c35b8a31136b22ec4898843116e241431481ff190e073c90c880989b62e8233dc999023e1ad45468999078e2afc34d811f0d3a1adc4048a61149229dc517867b1565202608f869d13322b041e3811f0d6e266434d8809096218a46438a309013243c5fa8a4b1012298a4ccc11f0d3a205c9c580a288d71fa423585aa815702ac03649918ff605dc3fc498b94e20bc452c480b953e202c50a49898d46130c587855304551a0640685fb0ff21a042e0497b80ba43924b9c41d001d259e0ca882908c5257e3558d5692af001c518446185b2106c23046f1892e19c230ac6f10d150fde1fb861492932b5c4a0c007157d211e4018846927f29640038a4a923713244e348eb803219045204495892a0182472c63b19d11ebe181830500d91b764cd83f717a225fa0b6c2c702d90306060806c861317fc184460fa30217ec0d4860f13d90d161a28aac881f0dcc75e4345800e2a7a172c45d08c60aa417243098c02003a167c30900d906ee0dd8a7105e2193c3648345147e0b3c37589e91cc22bd41e0907512b222bc2d580ad01921b7418942cf868a18f4186866b093e103c57a87af1ca20b3c755440f8376239451185ab019202fc20748e594e20f0431e866d037e0d1451f87c903763a4c54d82f106b60c4445888430f3b208c4138aef06c22a1a1a2c1bb0c7a0d14335866d093e125c0f281db00c201b406185aa868b06ec53882f10c9e1b2437589e91cc22bd41e0907512b222bc2d580ad01920c4c1a28a22837729c431e857f03762af43ce907b03b6288c634866d15ea1bac1e088eb0f9e25641bb88b913f22a1a3ceca710b020c343ce8af511ca1eba475c7db15e923963868aef0dd628fc3e487cf067e209c54387e7858e1bd23d7c63d0cd619b450c89a319161534371479d8c7a1c54634866b1432268c645854d1821169656b85a5061a48743ce479f950e0f2c375870d1cc22bbc588895d108a390c2028d87029a3f122d2c33f15ae18f483d83771446169475a8c23061201b424b866b1cc22b2c2888f748b4b2a1c31e87bf0afe06ec55e826103b60374634866d037a2bd437581f507961694828479d8c7a3ad46118e470612125c036474f8e9e1d44007478b8e1e32a23c2c74122b21df23c1c77704f628fc29e8d168eaf1c3c2de471b86020eba2a4c2f71ef23852200c7bb03db1b8c2a686e680df1524200830100ea097c86383a9056e3cdc037832f065607b4389c7bb0b12161c301c6e30dd214b428941ed80ea0c0475a87c10b7e07b42868649219e017c2898e1280df0c04863825f07523cdc20f8071013a052c38f806f0be22dfa2a4c401060215247a08261065e1c3c3e0864900da3b0c04e83ab0c06003c0bb85bc8c0701cc215860d0b7915261d483af0d0605bc79b800f0c1a1d8c2de85c10f76152437444018602370c1ec836d1e820cac1d48401075e1054007809d0296180c099470f8b161624036470182ee003a372cbdb180630da36dc7bb064616aa34dc8171f791a4e1b980cb02251a4626581ef19e5103e2d48e8f093e398420789408d131aec02c427183a21c041384683875e0ea40b7842a8cc3332456146159aa61f9a307cc010c1e108420f800e8c1f30043fe91630c1e003a2fad1af0b563a3c2dcc0c300d9165617790da8a8b40545a1806c89eb01746e088eb0755131e5708a87147e350453844bf84c24f02253c81121e512362c2858300da1eec24e8cac88bf12f424784f287df28742e78ab68573003c10791730ec20ae2142c647041e380434642358c8a1324119c5bb0bf208ae2df85b90b75059666293368273026c09c8a1f02ca16142c1857f00da3c8c0f08a970d323a8a0b2c139143e026c7498a9702ca3c8a09cc09b02721a64662857f02c906b60b3861c8273026c09c8e9302ca33120c2c66d0cd607a424f806082cb18ec6548b45046504e62c285830afe01b466281e11d45026e940848d053e026c3dd85890b1601b40c281390d32) (ReplayFast.packedGroup 6 0x1f1c0b38151029e0cba0c3c1e1037905e640687fd0ff61d9418441499392049a095cb451baa01b2093c01b15950496180863d04c207846c3928f0d0503c6231830508b9035630c84e280373984069801b01aa3b5c838816481ab006c0038aad157a001c06992c6803739842c394030be2006c2f185110187049c03640938a7619f200dc0d30022035473087150dd6161c2f885e30292161c2f885e3000e13bc2de87990b7618742738ef1067e2bd45798e93155a29c452c83c11c32168466540118e1a398438b801b0186143c36a80930022161c2f88b0f0bc615bc76440118022083c092409381861b5428780930036006438c8e610e2e1c3431e81870bee444c2c38795035603c45bc8c6312a21a2a078c6992355030e049801b01a61c6406a863d2806030c07886e91cfe0494039915f08a9049600c879481e3006c3af8e570021030e12e839c8127006c730863d0b02491c04985910a89024e38c8581248e006c88986d90022083c2d4863d053619a404981bc80370354730801b01e201b40618e5081e3160428884972455006e069801b00da144446184548037398406981270b1e006c2f140d38e32035473087150c7a034c00a80170b1e049c2f192470bea17c42fb80a30d2e33dc2ed87c113e6027c413861707f60552069c7190c7a034c036858d202a144424985f501461a5c1d3839c81a703540038e610e2e0494069830303c23fac1b9836d084a03c48c180a281e30784181863d0f821a5c1428d710b02157460e80f109c6061c0bc41258e32035473087170c7a1db40928e5101461a5c04987c10bbe15143af91851079034e730863d01a616042c380a30d2e15742f2850f0daa15cc67f8e31025606ac0088c63030e25422aec5f70be617642a2c00f22e60e72069c7191cc2179c2f1924722261b542f8800f0256028c83880d31ca104ae00c820f0255034e06a800701a63a9c0ddc1bb14b1035606a85450209035606a8e610252001c2f885f70be6003c12f855d0a220b3c9138af3157a171c2ccce51155915762ae92b50bcd15767e291c716e9151673081290b02179c28886d9059e489c2d540d59cc204a42a284bf000e1c543868bb701aa1c5c8b0882b16290b3e18382ce845b12441164503832a1872271c00f0ebe3162232c7b30fb2166432943058552469a0b3c61f0c4a17fc2b7411781960dcc0248117199e1a4c0b3846520c203d42d18305093e3e0444e832c88cb1a4c1b98ccf02ce11948f480f489733b2c5a9898f0dc10b4e177862906863302133c1ff06863bb2110c0c90b6106e64748aee81db1a8c73c80ed01d303a48d441b182ee3a2a0c4c6bb15de29641c48a3e829b056c35b88230fa60534053415b814e00d4396924f014e1f3c0a6c37b06e247fa08ecae915ae2bd40d88c8281db26245fe40d78b922af2068c7bd06060882053c00702b500d603385030146001c06b803510322e6c3e68c2f06f201ea01ac81901a2029c00b850301461f9407686970c7600d46358bd10f96062408e837c81db019c28180070fca1fa414783a5280603b2068c5030146001c40d89f31955029e03385030146001c06b80a70aba03449aa82d310362f3c6a987e9181e4fd484b87c10b1a01b40a686a30f8216346b881b9240617cc70084b8829b422c068c50301461574053800701ae034434b814d17a24fd44db87ed0cda1f0458b8d48829b140c05180d10d2e157400380d7029a07bc133414d8a06028c05380d1029a00640518697280620644f986d0829b1a5c2ae814c823b019c28180a30d2e001c08e814d9ec2179c0a68e1c823b1a5c00c867b03b624dc1058b71195a04742718771054f0a9c11f40d180ce140c00380d701a2206403d455d8c8a191c03640d180ce034402e8d532285034605385030146001c06b93f501a201b42c689a681a3140c06880a3014e001c06b93f516be45bc0309423103214c47a540a7a846019c28180a3000e14b405386970e620a3c70e40a7814e2c342ae818889bf13246e740a78a9a1dc46428071014e137a281c503103223e4082469d883e0c22307c7fd17fe27f42c5c421001d15462e48aae89eb200c6db44cf9d7e45d2253c2b3042901fe34e8f0f0d3a01fc25390d71cde203457744a780fe129c033860f15dd129e468807f0b0e2b1433a869d1722208c35487cd094e28fc2bf8571099e29d45398a4314f60bbc2438629039e21745f244cf8cea129c52c8675094e15fc2b882ef0aa2133c3a7879103162e62267c5710afe19d425382ef0aa2162427a84cf0f7203ac2fe85c089eb17e427a45518cea48e446088b71a824a944e844f58cea162427a85c11b72133a27ac1030f25129e2c484a70bf606a4267800f01d6170203fc69d00fe13d440c8e6e89eb01fc3bb88d10cea1a7440c860f22ea0a5c7b28b04852f1f2471f86c080ff23443bb86750d3a15fc2c4870f052e162c3e684f50bf61ff43fc807f216e072c2a8879e80ff17ec03f861f0f3f040c2e044f58cea13d452c458b901a2964406870f0b1215fc34e82970cea13d63bb870f147e2bd45438fdf283a0d0c1cc826115ae1e7c27a84010bfa162a14bce6f112e203452c8af515362a1c21c829715ad183e40c805900ce183c42386c0921b1a5c57048d18d3a161c8ce8acb139217ec4068b810d02040c30f439986aa2c4c1e5839912b1))) (q (ReplayFast.packedGroup 6 0x1ff498f8563216d0b1603d82d5056e20343e685e5058a0e7c1668423077e0df2166c2d500f620344f98bed02a20b3485b42c58bca20344f98bed05aa01ec39c846f101a1f3419f85e513e62fb403d82d5056e02dc39c89410132108c0b486230aae110c0448c2f03723bd41624443950a2b7c51e862908850b5640687fc83530adc9b040b7901a17ec05b82cd016e17ec4e4880d03522eec3ab87fd0d0e49dc89841a9816e2724351880d00f60b5426781a9001d133e208817302f102de406807b139217ec05b87690ece1a04805800e816f203403d89c905aa1f342fd86c106e201fc05b42d58bf61d6c3ac8791001e188c0b48bee80f7203469f807b1f62001c53c8941101a0d0c03d8fb107d21f341b882d5000e0cfc1a781f91e3a026420384f1099e284c55d85ff0aa2211a267c07b07d213c428b880d0686026416a8fb112821f341b88007067e0d3c0fc8f1d099e285228bc007066a17fc56444f1901a0d0c03d82d51f620fa44a087cd06e2001c19f834f03f22e4c78e80990a462b143f38a30899f101c17b8fff0c5622921a7c09905ee19d43148933146218a433a8549138a2aba16ac07b101a1f341b8833f13920fa47d88343013225045f686a305aa02242678179163a2a1456f8a3d15da101c1a744cf80f627243518941000e2b044068bed000e2b1440683431f6227243e6837117da1a8c1f482d5067e02242028007099e3eec56444eb837a0312267c00714620d3e04c82f7000e3c0c45d891325ae2b0a16ac80d068644c2044c007013202242038a78811329e43ea82d501122b14152c6fd203502261dd895912ba22e442286c5086a0b1c64d8a0680f7001c1528ac100f620343e6833f13920d3c152834301322504003862901123ce41bb86c100ce1c740bc88cf099e13ac5178abb0a4634c2275c629138a215442e8913115613ac51589bd153113ae25885cd1191133e5228a090b8a2892044c007149601ec40689c9054a0d0c00380890d6e133c09a85fb0a2d04d63ff8fa7102d02264a0807b101a0d0c04c8007151a28c453c89b51a8101ee40689c906861ad43078b1d23ba2644007841b00f620343e685e50c1e2c744c891dd001e106c1be82a50ff217ec202833f13920d3c4a080070fd225fc1d986eb163204d40c881530c4a13ac27885b1021e2a7c06c82e901ea02244318ac1000e34cc5254863946a28944ed89a9067230cc90b460f8bca272435a880d0f9a0cfc1a782a5068602644a0800710c605e43fc83090372183c5188865101a0d0c04c886b110a0f041cc8d3314f9221656f888b150921ae00386fd1591183e52b8a250dfa183a431c80d06861a762f289c90d6a20343e6833f013225040038a4b10c628c21a7c80d21a20d0e3fd869d0ff10a9615289c90d4a255a152c219054a42a41a783431e72290a152c00714960a9478e880d10d6019c3fc830911be01ea435c2a501323c744a080071726218e5648ac522f62b0a3b7c18d001d1c7620d841d001e0c242b3931f1a1d1aee8ad85b1021209221cfc39f101a3ec4402942300ce0fa418487f9102e028435d871d0edd15460038550908f094c5528a9d142228b4550862b05ee25da41ecc6f0add14560038514869f0d0c1a78a0890272034409454983fe15222a5c80d0a96168a409d1630b45183e529841b0fce290a152c80d0c1e0a94184480f920a194c23f8ec4900715ac7a547d3800e2b0a3e5c82905c215b4877478f8ace1e3a291c7d50a451ee64088cbb0acb0c243fc44fb8aca13ea3c7c8130f1d1ede76284f713b90c6e414875506361d5400782d90f51063e17c818e8f671e7c2df40e98f3e16fc2dd80eb01d213323cfc7bb16021c3a01dc4c9099600ea3ccc7550f551e168c784990b611db618487fe8ed70bbc1a383d31b56332a36cc6a121f91b560ca882910d51b4637594228d771a8c02c4325864a19a42d846939032020233dcddb00d9100e297840283d706ac0f546658f5e1f0231ac4c31b41185e31f806c8bff203404045f5901a45d22f2c80d169516760e4859d1e85177e35c89f68bb71ebc19745d99c06078406243158bfa03ac5f542f585ea02cc18a459d8f661edc2ce45a386121ff204cc09914e1164632286471d8511e633f84788b1f20546dd458d8b5603247fe8bd1235e2c9405f45438b563ff405f44038ade150c2fc8cf284e30144138429780ce0a5a182c57908050b5621783048003000416a45898c521e122c2c0070c6915ce3148d288abb03142fa41878606061a11ac589046904ce0038e22818b160c099406d818a01b205dc0bb00d902fe05f806c817b02f4036412f825e01b204fc09f00d902a6054806c82671614036409d813a01b2052c0a500d90226044806c802f005c0994015802a04ca077c01501dd03d600a80f48803398420045459fea1c3a277c0c9187d139e1678c2289c716940dd4493891a3a4a22ac01b021a2b2a210c88707f73dec007436d901e23ec3fc87fd0ec625ca091c1231f890526064810e824f02b42d8410d901a398438b870d021a064471d8166821b0434432880d1fc1043638c87150e1a049c0a487bf06020c0c4dc886507d204342fa89c90d5e1dac4428305956e2aec5598a61145e3d7453b425d8c7a07847fa8dfb251e08520a8c80d02f2108420f88628293049c73087170e1a052435786651692) (q (ReplayFast.packedGroup 6 0x60631c87ae823b190430b40cf97260222054c30907f5012e08e81971032209c2bf81030086005c76289dd015a3ac40f8846d0946017402f80cf1b82420c7618485178646e405486a50a1608342239291047e060402583ad01322bd470c8a58815304740cb8819002e209c05441f182060c8204ecaf5150e2b5c04e8aee832f15fc08181f113ba1f2408e857f02063b142368efd09ee017433f819683972bd456b8a5920ce2bba0cbd08302f3027c3e0416d8afe16ec2df85fd22421af425185ac823b15fc08181f102061edc08e857f046a1ebc4ee8b5f00d9059e05b8aee823b15fc2d4857f02063bf4236852f0f5e04742fc84790f8104762bf93ef1f622dfc4d7861c820701fc830807f185e20647878017020641ec20789bb283a103c83d8c2f1032005c08e4151950e28fc9fe8ae0823b3f7c180863d18461c3c0f0826104ba380420087728207040c082810d802e2b2a081c0170882026403f8c2f103230b478781b9002e1a9405bcaf5150e2b5ca098a3e80ff022403f88190f9a02dc40c8e6f002e2b5c54d8a59147e073c55686d11ce6242c4598bdf08cd02de40c89dd021218942018ec480ff01fc0448f0f0372005c05b86a514b20bbc57a8a8715ae2a6c57083cb06821bf4588862912b230244838439015a194c23f8ea0816f005c04480a995ea06e45438ad714b202761cc8a3e80ff005c02c8af5002e01fc0448bc500b21f3c0dc906f013a2b5c1c38a8714b228fc22483cb039e047411a864326dd027619f81b901324afc57a8ef5013a437c964409d92ba2114721408980fe022404e863b0466132c41e80b700b2005c3e7863b046a01fc11984cb067e2f144ee80a9015a032405f85fd235e003c59281df0dd60a146bd82ed14b213b457a40b7811241ec04e863b046a01fc2a7941516f102a689285bc813b005c3918aca811341ec0448819104e1a5c03f8017013a50747ef8ffd09cd027600b86970881022600b808917e62b2a044c01714b2005c71081b920f61a5c06c87cd0112455c19f80f715ea2a1c57089d514062a6c51f83b70796269416388b7117622e4206840b17ea244c46a84b7095e10ec42b813d2021022600b941d052e2c1200bc80d002e27243e686af011230bc04e807f1776040c09a409d802e203404484e1037230bc3e6837913921abc3588b9b000e0544086809d02ce2b0486880070e7618c40b680a90a7205e452280b7144905e69ae8a3082db094c1c54167901a02243e683790a6902a64bf917d1335027640680890f9a0de40038a79101a0d0c39c801722ae04342708089037230bc4e486b11736027451a8adf23ca293a04ec01722ae04340a884e1011206e44068c2f13921ac4357809d148a289405b8a56813b005c4e486b1000e28c4086801709c2455c0dc800726ba2b2200acffd059e0ec400a809d015216aa086c10d0fa50546086816d1569043600b880d01121f341bc8b9b02a205e4086863d100a4a2c0b3416d802e20340448c2f149227243588a2f17362acc3e6837914ee13840dc833f26ba4b5c55d891522ae22f49ef41358bf6187a044c089026a005c2fd89c90d5e001c28a8aae826b219440680170f9a2e6c27087f90ffa42dc22281ca8113005c4e486af101a2e6c270808902a205e4086863d1f4e4a2c18488168113005c4e486af101a2e6c27080890bf605b409a8411101505b6406912e8113203400b8b9b000e2b040038a79002e272435880071462005c4e486b1101a2e6c2708089156a2adc4d082c702da4ffc60d892e82db284c00b89c90d5e2a2c55d85ff0ba5022600b89c90d5e001c54687d3002e272435784e1011202648ab9259016e4e0a044c4b10112158205bcf3f1b95022640680171736001c34d8ac080f71d0c6304017901a01ec00b80891f620fa405b8b930ed21d9c18488170ff902de044880d0f9a0dc419f89c907d23ec400b80b700f6250400386c10eb61d643c88309001e188c0b4854b069e07e2044c07b101a02243b487671026059e18489cf001d022603d880d139202243fe82b702ce1d643c88469001d059e40687cd1392005c03d85f50d820ddc32f8816811320343e689c9002e02dc03d860106121d943ad82b5056217d436083770112503440680170bea48e405b894102da4c3c0cb82cd02cd065e2438515151505b640687cd1392005c36082370bea48e44a085ff2522059c23f85a90f761efc275416785de3d22044c0070ae20cd42d585a9221648040b34017800e05b452582ab013220343e6833f0bca005c03d82c506121d943b4875b0c0202dc39c894107d2022422183f7032e141c3f442ab901a005c03d82c506120ac43fb860105560fa418083a91fde46dc2b48624855701ec16283090ed205b42f280170eca1d6c39c8941000e28942728ac1158a15cc53c416d92820aac0e7801700f60b1418487650ed248e43ad8739000e2b04562816d14f10b3637587e525210aae2f28956802f20343e88fb100f60b1418487650ed248e405b8941000e3ce400b87d509ea145c8688a4b05561bac4bf42ab90aa242432a81cf1461005e03d82c506121da440687cd0fa23ec43b282b105561d6c3fb8601000e1cb434e82cd059e4da400b805d03264e1200bc01705a20eb42b4844d0c490b361d483b107ba005c00a80a911b10b1603d880d058a0db43e68bed13e6) (ReplayFast.packedGroup 6 0x1a452c802b1f76016457a8a3f15c207fc56b8aef150e0d2437281bf0dfa15cc39c941d00561f3422083011baa02d409582611bf6129c0de40b58602192c36d806d065d01a602c809f0f921ad405a8069013902d63e486b5005625c4577809f15ae01645708a3f15ea1b7c05a409f8d5e1f2402c8823013e00aa02cc05901ae2e6a02cc0b717261a8c02c8bc5013902de5c98aef0d460164015864314b22d3c05b8099060207e456540d7947e2e4c5778827150e0b1c01586430d46016457a8ebd067e03b452c883101ae1bac38b86f501323fbc180812500e21b5c7d640d7955a425451186a30cda078437984c301ad03b6351805915ea209c54383cb1d7a0cfc51f8b9315de0b1c015864301da0bbc04c92bf0dea338446340ed972600ac351805913e6209c04e864f1d7a169409840b595ea0c340159331013f115431e86af18161102034c0691595022637186e70a9a144a03fc68f03661852038c3a90aaa1a0c159868c80d323e4051403580ea01c4308402b85a201a452c803512b633ec4ac891115d22bbc0158af50dde01fc55e8089155a027c21c8dcb15c203b405a8ebc81db1a5c55e8a3f0102289c7b8409f80d2296401a8959120e2ba45778a9b013e19344138a3f1c7633b456b409f811201fc55e806914b22bd401a895d108a256445c88af15d22bbc54383cb0702027c51f82c706aa10ec25b82ef1d2204f41148d38813f1204044c06914b22bd45748aef0dde00d44ac890701122a6c04f8a8707960bbc1a080cf981202b47b4409f8c9a209c51f83890f91022603f8abd00d2296401a895912222ba45778dcb15c202244138f0f0f9a2e6c5e7814315ad022603f8aef15d200d457a86ef12b633ec0158081147e056c51f8abd20f63dca03fcae915de2bd43778069006a256c67d8959122222bc483802b0112033c025807f008603b40a882e30c761a5c04f820b03b60a9c175415180d20224574803512b2241c45780cf00fe288c52c802b1222012c0768a8706ae2bd41e5804315de1bbc4ad891d11722b8476284e9090a356c0a8824701b20aec358809f0c82076c8cb83ff037903b64138dc7173628fc6f38ae0819f2bd406781891789033e5778a5915ea033c5118a8706ae3a5c25b40cf8afe3c3c75f80ed150e28fc9ae8ae081132bd4034803512b22b2c5568a59115e028c08286350132262c54d83c10872022434b8bc5189d01a601a895b19f62ba4577802b00d228fc0678ad70dda3ec404040cf80562ba401a89591222256c67d8069147e0b445778af50dde02045a78de7121902065778ca7150d01a64dc815a806b00d4556806901021cb41068253041e033c5a7425380d20534565420f81022bd45438aef00d22ba46d283cd15ae1bb43ec81470c5600d4501899f005609ec497890705fe3a7a106c06901021cb401a8aad14b22bd45778ae924662a1c41387c9019f493c565408195d22bbc0348ad7006a2ab440c80cf14b2020434980991e1e39bc543830b147d033e40c8c2f006a1a4c556406980d2261c01a806910321f243588a3f22ae2e6c71d8a9b15d22bbc3f98f0f144617340674069806a2ab45748aef15ea01a452c9233150e209c0d6c7c901e73a9c565406995d22bbc57a86ef006a2ab401581b510622a6c7d88a87137228fc0798ca70d2e18ec75e840f125e24d40c2833f1446224c4228325008241f463180690132125c24f81f50e662e5448b806c81e73ec47ef40cf944629641ad881b15c22ab455e857f25ae243c48a82d3117a2b5c1db8e3b1d8a03642424035841e1f542c98acb020a39f47d893388057005c01a87d501e600ac106801703720b140678ae90e7e1cf401a80f3150e094c52c81ad1fc628fa0d6c95d108a005c01581b9006a03cc543907d069500ae16281b9019e005c574873f0e7a00d40798a8704a6296401582f7057d00ae00b8739005606e416280cf15d21cfc39e803501e62a1c1298a59175e28fc0d688d520fa0afe04c8301002e0cb456541ad802e1f3c1b98a23175e28fc45c81ad03ea1a34323864500da3da2129c017157a1bbc50189d524660f2c177834112b2302445c80ad1d222c247b48229933e27541298aad1066217a106c1311cf900d601a820c841f2b2c01ac007006a2bd2106c02b15964214564415b82b62b2a0f8c06d0655072e4ab8a3e835b0afc55e40cf819e03ce0158bc4819f00ac3e78017019e0b14015873909be03cc0e5804b0c761a34348883d03e22dfc4ee81ad224107c664e89dd041a083c036837c83972ff45ce859113b903ce01582c50e7202d4079802b058a1ce426f81cb0c7638c4740868d035608a438789c68397072c56540cf805601641b9837b0e720b140f8801714b2033c04e436d8f761c3c345868d09961342079c0f317f90d3e1e68ed2865b07e472882d58c8a191c036408190321f3419987e90d760202168c035159500ae162869700560432162c1b9059a001c16242cd9a422b82162cac10e762b0a015c00715de348457086a3006a1cb401592750397001c0ad8a3f006a0414004809903963ec40b342ab890e377a14bc6971c590a161e88ed11e9909761b58c52847f20547d285a2813f15fc04f8ffd2211027e2bf8ec5093a125c24285ab013e32a20c0c181065908de05c800318bd07e666d810483e31a8c5fe87bb01d9065e1d390e10f55))))) (q (q (q (ReplayFast.packedGroup 6 0xf045e38da515890416003860917ea2f1c1e082f10eee41d43ee86eb0a4e046c08286c90df6148c0868137173e0c4c754893d00a624840988143137e0bc454f859b0166054676388c082871bec29382090b362a7a098cbc720ea1bac08d81050d92148c0868131026f2044186833f1c2e0b84356878f0f521d6c007841d0b6904c65e390750b261bec1e087dd0a4e18245fa82f1173e4fe2092c4610611046e00380a3158e14d408d8bc707821f7483a85270eee182443d8bf505e20d644608b9f1d520a147af8f770d96101c1c7411b800e29e45e383c10fba41d42938007014618245fa82f1158e0d645838b9f06263aa413c859b1d3d043605188e6820b001c56188110e9a03ce3fd841b0ac9035e2e58aae814f09e48df80d6814704340038011014e001c00880a30d4a2fd41e082f10b0203ca051c105000e2b5c5fa890507820bc457080a30c5216042d48cb701e5045e0f781b0820b2fd45e383c105e204143e487cf067e41d45c683130dd606fc056866d0f7618ec31e85ab01462b0c377801710462bba082c6b1002e0042081c38f072a058472e40f38f9e16ac19f8d6c81db018c09040d78ca2068205bc821109102d60088a3f06ba2bca04fc695001902766738b9d02ea03ba04cc66b222e1cca044c0cd17a1020617e885c80df220c0ea4067817e16b202cc28b02a6018202bc569093613f2025c2cf0f81010654887ae8073077c030402f8b0616ac2d480c9163210a2008ca3f00b22a6c0088aef00ce208c57a802f17262b8401c811714460694686857f09c21f3454393ef15ae18a4401816d0956277466b85610646243c04c806f0a46203a01cc059153628fc0088aef17262b840338af5104629645c886a915ae073c01c8abd0962027466b8a87121e2fd48484039947e29640088aef005e2e443548ad7039e2e4c570882300b22a6c3e6833f0072288c762804108fe07fc1eb4039805e15fc0088aef17262b845c886a915ae18a451f81cf00b22a6c0338af51046388454383cb05a62eb4448890f04ce136c66b402f80222bbc4118bf9088100460408827150e1ddc015804b15ae2f5457a863d00b228fc01780190022296401c80890dd6115438b86970942391402b873919fd022601c8011005e006404088270eee00ac0258ad717aa18f402c809f020a0c1c13090a10dc60224992854d1b820a5c7f28772813f00e43bb802b00962b5c31e8059013e1a5c51c8296813f110401cc7770056012c56b8bd50102209c008802f0c7a027c22a8039134650740d790a10dc615343b982b71fca3d9c7e2409f94b22b5c34b84e31d7900e601780190eee00ac0258ad70c7a3f1c338849f00720984044403980962b5c3bb802b0c7a02043368697104e2f54a0e4011805e006404088270eee00ac0258ad717aa18f402c801103c20c0c33686710d2e1f1c64883290072169c273941c807318f433880191d824c948508eba805f1ddc015804b15ae18f40178011013e2b2c0828fc7044e00e4332409f818a06d48d781e90b5619c424b806c80231ddc015804b15ae11540088aca805f28fc0408827150e0b1c3bb802b00962b5c5ea8af50c7a016452c83cb005e1bac22a87190d2e15742a78e471ab611b439c8dce805f02044138a87147e29641aa82c70eee00ac0258ad717aa18f404f80b5159604147288105005e02fa05acaf5104e2a1c52c83cb131602d47e38aca816b06fc95f88c6813f1ddc015804b15ae2f5457a8081104e2a1c52c83cb147e0d54163863d00b22a6c511809f166e19c4145827f037e1e74448884317ea1eb446b8311013210d41768c74813f288c3bb802b00962b5c04f8131018a125c273409f80b2027c55693250b922af4a018aca813f1ddc015804b15ae03cc0dd408180962b5c0d68080813b2a6c7108f728103012c56b8b9b0881012e3bb802b0d92016454d8a3f0092267c4ea804b15ea20648b889710fd23eec04c8a870766296416381cf06aa26c445888ab17ea24244218b1f117e234c2bb8361043e288c08192bf157a37f40fb81fb08660364070817b021e20bc41c815310ea227c1fc923f04d204dc126838c8097012c04c87770faa193c0b3804b013228fc7d889388097012c09892751595012e098847f0eee00ac02c8a9b0dfa1f54327804b157a01a4040809d15c243042588903170e335a04ec02b04c2031413e80590096190c25c902f0f821d7c52c821107420e6c970800f013a1a3c0c682bc81030164015864f00962af40348ecb08fe2a6c49d873921a62b84321875f0dce003c4c785330e6e0a242c1902f14b20274413818d129d01a623f864f1536097c49d87390ec24bda02cc06910462bbc04f8ad710322bd437e8827150e28fc26b899f00b22424482895b125a1e0c3c4405980b22b8404f806910462064413809d14b227544cf8a03147e135c56b8af5150e2bbc01586c9016a0c0437e862917b6259432981bf08fe02043ed83b306521f1c1b98fd9213e13e4037900d08ed020651f8aef150e0b1c57a86fd15c2280c4cf89d512b6257467d884501021e1c3c187430a3e156c47788f110ae2cbc0be83cf069210ea05ac2c70dfa18a404c83bb2036397c6d3895912b6254c3a0890719f622fc5ed89650ca61e1c0e2851f0ab623bc478889910ae2cbc126840902360e4a034c06914b22fdc3e486b5013e) (q (ReplayFast.packedGroup 6 0x163a078c2e501e2069c22e937b0612187a0d6c0cb0f0a06aa052c1ad036a15a428180a5036506d68c781ab035a06ce55781b18b8e2a7a0d6c397010906ae048919081eb06541b5832903d2362c97240a5832a4184065825d02ea0ba42d580f50149049640a8195024a2f4a082c3510209069e231828905c902463d787bf01960242082c0e7034e28b42e38a2f032a041451f417d832a0dac30f817d1b7617e42b4800f231e23b20d3c0e7072e28c20d2c3e51335068626186a70f3e2c3a0c4c6a7098603a20bec5fd077d033e0f3836905c21ab45948245047a05f490680cf11ee010c083886082fb0da435681e705c20914594918f07da1c845bd86730c7e47c424d80bd008505b64df800713a9044e0659059014601141b7818b0f5e0ba408940678c8218fc03341678d3218ec2618bfd0d1e13cc63181ab0a8e1c3c115416185f241a20adc69f18ca0aa45e5415188a6090c122820b2281053644391ea8287201c3fd41358e763d6a086c7bb0e1e06ac3364105902a04d2081c5af093e125c75b85da81db1bb47ad40d38d7215b44fb83091b3a1d64832800e815320443dc8cbb0eb202a205ac2e10169033e35981e706521ef462887ae816b0dd485240afa2b6266a051c0a31ff1029e2b5882908c20c2431040a3a0f20764062409f832a333a04bc0170021024624785ac80ef288c00888db15e5015631e805480d301b42d540638f5e020a015c36b12cd00861b48c1e80372fa4030401180221204008801b0c9a2a1c3448af500420f2c0158aef09260bbc1a08ad70dfa033a010c01100362f8452c401b8042006a015ccd900210086565802115ae018c069802a80c70044031816700571384015406383b607942ae4021a4ea1604008864f029a3b2c92393931d66500c0078abd00d21bac85085848037120400840039d2a1cba000c3c105e22fd40828003016a0c4c05680011cca3da4556400197ea0f041788105000602d418980ad01462bcc51f885915ae01dc5778091037e2f1c565800100361f7c2f5859880371be40578ae8800304145fa80a315e6000c51f807715960f0417880b5062602b404883bd13aa18245e3801b0fbe16640118853123e212c0e18e4b016623040008e62803702440118bf5020a028c5798003147e0ef4304883b10e6214c44f884b10b22b5c03b8aef1596027c03183c105e202d418981c313aa21ec74f8e4b0166230473180210c662ba49ec8ae1003604840ab831a80c7028c0828af300062fd41e082f1016a0c4c0488a3f03860ef442c89d5004601dc3048bc7150e41d43ee8527028a20ec7bb88fd012e17bc31b8dd68007040c10c80910046182443d8bc707820bc483a87dd04f2149c41d80a710e623040768063000606745a34103820a028c5798bf5178e0f0418687dd25f63aa2076c09110f607f40ce8062812f02440118bc720ea0f043ee852704f2182442582f11182392c74f406381222f1c83a827907821f7429386090046214c44f884f110220ec439887b05e2075464193d9012e0484031816102d902be3868166804300842f5859b02a2213a048cbf505e20f0418b802100ee182443d8bc720ea1f742938145015e193c04880ed10763ddc43988c10d96040a076cbf505e20f0418b8bc70fba16845fa82f107820c5c43d8bc720ea09bc1ca808d1d4a05843ee81451a3a056c1af8e3281232fd417883c1062e2f1c3ee814520ea02b468e80a30c1221ec2cd809101da09bc752839502c20484438886701720d7c78440ed8122166c2b881450a4e02b4010883b10d202e41af85ab155102be5fa82f107820c5c5e387dd028a41d429380211a3a028c30480af0b36024407680b906be2b4c7a28e9e81db2f1c1e087dd20ea149c082860910d220ec7a28ad6815f2fd417883c1062e2f1c3ee814520ea149c0108d1d0146182446080ed06be02bc4e68ad3187249a2076c2f1178e41d429186c917ea0f0418b8d1d01460c34076937515a503b65e383c10fba051483a85270042182443d82f11e8a3d0c41d885310e621a444f823701da4f6203bc1430b262f1c1e087dd20ea149c7e8860917ea056c086802300ee0d749fc407782b604345e390750dfa0f043ee8fd11b4a21ec03b41678c7a3f1a0adc0a302b5050e051814302b704145794143820a056c5564077828604ec6be8167033a01dc44d414380462f1c83a86fd07821f742938fd11b4a182443d82f11076214c05388731106227c46081d502ce025c0a1415b821a008c5e390750dfa0f043ee85271fa23694304887b17ea0bc48138c5d10a621bc44c888302ce03b4189835d03aa000c0a1c19d276503b65e3902707821f7483a887b05e2166c05988c102420584076410d878204145fa830d25f63472076c1fd24e603b40d341058c1221ec5fa8bc707820bc40038105028641d43ee8527021a056c5cf8b8d06263aa413c883b10a621cc44f8a79158a36940b3808d0242018c204816d84da07f20b3c3c105e20e446be829d04d9056e1ac8a788287001c0518053158d04c640a88fb02b5046e2fd8815043a050a029c105000e0d1c098811b0286014c562415b902a03cc3c08763001d050e40a90bd0f02003a029cbf505e22e7c5e38fd10c120f043ee90750a4e3aa402988ff000e17bc09bc5c7155d046e08d87d28263046c0038ac3102a23ea08dc007020a) (ReplayFast.packedGroup 6 0xb1c1b18ccb0f8a007c4a2894b129a164c5e38cfb108a0f0c112831b0411021e180863d0cea084c7fa812a80eb001c53184191afe2abc11f872b102a04c457b87fb15860c2415882c51496001c04b8ac70b962a3417783470b8e45b454f85711d25016626e8ac8807f0c1c81f4035878e130c38785c2802f3a4c61f848d093a30d434c8c63064e07ac6a7863b1816005c24e872f0f1a03243664017891a127434c83270afe18ec605801704420af407d803f05362bca00bc699064e123431d8c0b00b2005c77c8dc5006a0df40858109020205247304059893a30d4246869918c60c9c0f58d4f171202b4213857f0b0603143df863b18161bac07d808700ea00d438b8e6105720164064814f02460e0c8688af508b213b449f4035891a127461a869918c60c9c0f58d4f084e15fc2c080c50c76302c3b89017013200d48418057020e362a03ac699093a318c61a81eb0c76302c1328075202e02648418c6f09fa041c1848d8a810f123424e8c350d32318c19381eb1a9e109c31d8c0b022e3a2c0b4861d02d205bc0d480ad0e7203ec4d186eb0aae31bc3c680590c3e0ebc04390d1084a3f0457a8af31eb64bc2193c49d018a07846314069818a01a2192c2e108b62ee47fb81690ea90c8e3d7812a857b26cc15e89f286230b543e042a38c1a32ec21040b181622492102c20508160cda016c2a3012e00b456342c3929a21144a18b1f081a00cc21b42a3812e2b1c00f8a9f0bda17ac4c286eb0fae1bbc38286fd158606ec55f863d11021f144a28bf505450abe157859b17ad05763bd815d00f50a8e55f8a31012e2b1c2e885a1151a1acc7ab8a4b0c160c4a0aec43502ba10ea0bdc36303fe1f145909024803f0c441b182c70f8a2534422894b19f60c6c1518ca70fae10ec0ae82251086007c16181b510ee060c07b817b1c7a2b2c6b3855720410c6e1e793ea85470d8c3e2894b19f608941638843003e103415142258e0624aa00fc01f00460892151c2a3080a0d8c3e28945178e0c5c0f7834f034d0c5e54f87410e7a2b0456585c7158636442fd8aae86232a7c1b187c5129633ec4a68845058e10d43eb8ca71a2e14f44a28bc7130a17443c443038ef214f43ed81ef079a069a144c28923e10bce2b6937106123ee2110c22117a10ad6355849d0ada124c36642ad95fe139a10ac08b0671084e1098215094e0ad46fd421d843a195a033c72f00cd099600386430eba1a3434584c1097a180c124c2ad04c906de1818c2a82d70dac4aa4095812a2a6a0a9c7e302a60a3c03082490a62186c0b585330b52160c06281b7236e415484141b78c3605ac0a980610b1e032c08383f90dfe0d0c5bb8df082970a6c3e187ed029605940648ce317e21f144a28905036e11fc93a82f3151906de91785cb15262a3c7a38a9482970a6c4cd814b24ea16a42b89167036e0c3c0658ad715d2296431590770f890c3e2e78a14836f173c1878b1882971fa4410899b0b4e123c1888b1927de03242dc814b097e1f144a18b1f257e06da188c47f0fd2207414d899b05af0b5c3e2430b850a0fbc7a38ab50b9e286a14dc0ad0f860c2c1d9815306223a4c2d491af02ca0fd41f3858d05363ba49b9883f14910c465e885810bb2169c1828a4a86171f0c18583111d2616a40b2858d0cc61fb2188c7bb0b02459c2d386710b9e2f44187c0c914290c2e01f87c30616459c3f685cf17a20324511430b9d2616a40b286670b190c162d880ad0f7619c43f681bf076641143e24067893a484c3dd806685cb0d7417242eb8f7616aa10bc21723ea1d4437142e9898213ea172c1cf17650b8e34f875302b64702169cd75048d0b4623a84c5256504fe4a688450fc21dec09f42c586023f32087c18b21ce043a03ac0750ed21e52160c17721b10afe0658ff91922031215ec81b06f90ace322830e8303032c1b781e703010a9e2de91ad1e310a76066811d1a0e018214bc17518e10a2e5258d8514c50a2631f8641017900860ec8020850b285c2e78ab084ff3fbc863427d84ee09ee0a38208845f148c3ec41118222043c117837e84f32bcc56b921515c1095e4d691810eca1d8c2c540fb9c2e03ec51d417d84ae01820b6cb3f02f905860b6816080f705b4304807a84e31824138426f8c12115a018c16d0c1200c2136c60902da3fa2134c16d0c123e4a133c609058109763048f1284a71824182424d82da2cea123c609109909160b686091aa1090e0b6832680cb18240b68064846f18241ea422b8c1205b426a422982da267210fc60902da483a10ec16d187108463048eb8841f1824894420d82da392a104c6091d3d07f60b6883683f705b441a41f982da182458441f782da182442d41ef8c1205b442b41df82da182442841db8c1220ea0e1c60910a506ee304884e836b182459741a78c12212a0bec16d105904160b68609119903fe3048b4c81eb154c30840d5a73229b2052c6a70c860352006c0a5001a0c5407885fb102a2fac8d087f881e302940068635159500361b580a5032a41843e181050be200346c58d25231e03d40788def065603fc27c83fd28050416052817d102a2b2a07acd2501e903c600380a5020a039c1b587c30956130c25d800d034e2ca407841a7817a360408841258d0a130c4b085bf0c8e3602078c7c51296244c66b40a5814a039c1b58195102a0494078918f0ad2))) (q (ReplayFast.packedGroup 6 0xac525842f130a1f144a2894b122601d455f8133242a301c0538ac302361c94557815715fa12d417780ff0af62302053c7c5128a24140e8894b122633ec48c8ced0dda3d1c367877f0b12088c454851a80eb025c56387c5128a2b2c0158a4b09ba2b24000807480b3014c41480590f1a186c0298acb0eb60c2202cc097158e00ac5258059151a1f2c518835d0f8a016454688290e4e2b24029802b149625140008a63005a0bcc7c18fb9031a03d202cc059014e04d404b84d70d86047c56488290fde49942b587b108a23c6a053c097158e029c36a8158814f047c56488290fde0f7c9328053056e0524098843d014e05dc2164149823e2b24414843f0fdd04d60298755031a047c5648f1b24c904c6414893124c9016602c811f823e2b0c029813115821d4c5654131822e025c56387c500a61ce40158a4b128a252c000891314c6309c0168aae823f014c3a68aca80a7014c56588150ff503ce08b814880a7025c563802b14960d1c0298aca819f105418f40538832107420d8a63001e014c067855f07e2266a067c41b061220547c2862080a7025c563802b14962b240298945029100ae0988ac5105205bc08b8097158e2b2c0678a3101a62b040ff87c5128a252c4a18bc712262c7c079811f0bf60c24557875b05b206ac015830e823f1ffc5b4873924de2b0a079c4050832047a069c0f31595033e56581a902622b144148acb01a62a340b78675019e2afc31481c7012e2b1c08b87c5128a241455f8c93178e26145618523045e320c09a8b2a838f025c5638131158a20a456580d3151a046c06b41ab8766463c3ed856b0dd64a120acc5d7142904d663b827c82632b2c0ac8abf00ea04c456181350c6206a209ac16f02622b0c04b8ac7022e10bc4c2813503532b04079c81501e6237c3c08767001d04d637787c5026a1cec4a2894b199a25bc5e38cfb122614843ed83c30efe1d1c0a3824682b305bc186842f02b204c45614159812e2b1c08b87c5128a2f1c4828943130a36947a3862b165634640a3827705fe08240d38159046e120c17e824282df2cc45644117812e2b1c08b83511461045e0b78117153e025c5638353142a06660659145014506060628b1b00d1048e0ca8f1b199e463c92f81ab0091045e0b78117024629e20b7ca4b012e0d1c563416983ce0a244474149812e3c12016cacb10220a8a002c097158e0d344c286fd02de03940b487c5121233ec4898629000a080c17c8945128643045c18d8d180a2f1c58f81c7066e103403d88dd03023f7401682ff0292164c26c848a83030f3c21881b50a3e1e1a0a4c6fd012e2b1c0b78cfb1a2e28c43c389091706067c82786290292292c0df8acb020e25144a18bc7163e0a945318301069a0cec19b80d9086200b483c8bbd0a3905be4a5810682931bf41ac81c9194504ae20681f881cb025c56386fd130a08445318ac11892252c67d80e50efe04ac786834d128e14840a4412b812e2b1c6248943163e25145e38905069a18bc0ce8655080a10c40e48acb1906292c56183010c861d740b740e59582025c5638c4912862c7c4a28905130a0844531834d0dfa039439e8ac30c8605a40cc862f033a195420281c914960c5c180812a82df2004599825f061105a64c28097158e08445658c49128a2f1c4828a63069a1bf43ea864f0eee2c444a38a4b0602052428c82ff0a42189c314862b02663d6c56180e50f82270429b847a8293261404b8ac70422298c6248945178e1bf45888a4b06021f6c1e683b3069a251c0a3894b19f6250c58f81491f5e24140da888902d22e0c0b78207066e10c4206877f06061e1a0b7c097158e31244a58cfb0dfa329c68b853d01c905a6217816e8293025c5638c49128a2f1c482834d0dfa1ed44a387db0caa051c0a440e5812e2b1c624894512322f1c48289850422298c07283cb079e0f345258301030205a20ced04f05f20cda0c0c6fd19ca2cac6ef862b0e7e14940d38899103e146c369819d049505a61a68947069a312407283cd079e0f2c1d98943163e252c67d8945120a10bc37e81690f6a0be432a82ff02df09740df821922aa007a0b4c6fd1f5e1d241368923125210340da888d066e0894827820682b32f1c48286fd130a339431582ff1182119413d4149812e2b1c3e28945120a09dc37e89850f6a067c17d89470ca609a407cc2ff04f50396669894481c30dbc35988f4811b023450a8097158e060415f8a31067e0dac3e28a79129602640ff891314c62cb40438ac2811b025c56385cf0bae1754546922d153d022e3148493157d009e20383b5012e2b1c1ac8169129a211421b82f1128a2fd4189813d004e38e421a896b160e21ec4c2838f260e06740ac808d0526196c090887110e622040ed81df03aa156439e80ec804f2b141da82f1070e025c56383590292101c0b489451286253407082c317ea2c7c4228b07062634f482d896b086a009c10d808b01f203920b4c09719ba2b1a0a4c097158e0d643e2894d108a31e2070ca63128a00045648097158e0d6417883b517ea0c4c583894d108a250c58f8985103a40dc56181f31a7a416c63c89f90336038409e923f03fa21e2072c0e50596229c4364123812e0d345634117812e2b1c2e885d5151a003450a410b8baa2852083c09718922b1a07dc007012e2b1c4c2821081330eec04b8ac7130a) (q (ReplayFast.packedGroup 6 0x1f7203ac257230226b4208840516d63c8463e405d812e2b1c2ea802c803f2b2c03a801f00ba025c563802b14f228c41b180310f8a252c4898ac125ae2b0c109830100a606945648005157e15146114075812e2b1c0158a7900ba28c41b180310f8a25344228a63159602644d580d31591007e04b8ac7005a00ac53c805d14620d8c01887c5128a2f1c2c9807515862b2c0d28ac9003e339203ac053002a01d45648257159501d61808053006200540158a79000a2afc3c5826100ea2fac7569223238901d604b8ac7082e00b202ec05d00ea1b74565407580ba01d4375811a80eb2afc0458a6300ea2b04314805d04320c3404b8ac7005629e4016834d080e312417b8ca3128a250c4a68905163e21140ce8969159608a44038fbb1011022e03a8ac10c52017404b8ac7005629e4016830107ca041c4a2890501160ca41b7810a811706fc644865480bb00ac53c8031159201740028abe80bb025c563802d022e1f144a5891300ea2b04029801500ba2a343598d25010e1814085408780a600c400a87bb0c7a021c2dd407580a6025c563802d002a068420b405d812e2b1c2e8802c80a7025c5638137005900c65628097158e00b42e385d1155e2a342b68acb10221402014c407076a0bbc4a2894317ea21ec58f83c91bfa34f41898029072202cc0af8121118221c42ba81fa805b00ac53c8097158e00c45468acb005a292c0138a6300a62b1440882a301ad014e0168a4b005629e404b80531592009c5318ac7153e045c3e28945178e2fd49198ac3000a40c455f80ad00ba1efc156405d80a62b240158a79005a292c54f8117012e2b1c3e28945178e48cc5618005157e18f48448aaf012e2b1c0188ee880a700b45258acb002a00ac53c897f100e009c53190ed015d00b65658015005a2b1403a805d14c6014c564870b100e028202ec075157e00b45628acb005629e40d2805c810f12ac3304075805a2b1454f8acb00622a3404b8ac70dba2b240298a630602172c046916719522b02016c117012e2b1c3e28031151a025c5638075005a298a03ac945178e045c6b78ac9005629e44c283bb112a101c03a402d805a035a02ec005159100be02e80c90b6200bc2514075928a253403a8bc7108a09d43ed4075928a00dc5e3862d041100c654f80e5158200c407d8ac48063025c563802b14f20d343e28943163e2b2c018873901162abc03a8a63004e27e46a08a4b142a044c5184075812e2b1c0158a79069a1f144a18b1f0e721cec561808b155e1d0c3a0894d108a0054400840500ea038c06e81ef10ea26b45648005027e2afc0c18493010e47545254075955e250c58f8097158e00ac53c8c7d02f6292c03a8a308117025c563802b14f20d3400a8bbd2202200406c817320b639b420f8a628063025c563802b14f20d343e2894b122600544c280a9011628c40ff80310cfa12ac07940a9812e2b1c0158a79069a1f144a5891312862c7c4a28015130a2ea46598679095628c407985b3096a094c46082ef015103ce55791670b75039654f8017157e19d40158a79012e2b1c1a680f30d3e1a9c5628a3101ca1f14564894d01ea2114202813081e7025c563802b14f20d3454f8017157e19d4079840501f62b1407287c515922534422811f01fe28c4098d1e701a62b2a08fc02b14f2005c55f867501ca2b2408dc97f159503fe5628675002e2afc0158a7901ca2b2400a8ce71596266c403815301fe0ccc2d840fb802a075c56540f3805629e454f8017157e03cc07a8ac9000a2b14565856d10220b8a07ac0151f962b2a079c02b14f2005c55f80150cea03cc2b68569158a03945648acb13361c2c4bf80af1b223adc6a983f881e700540798ac90c36201c56540f3802e2afc0158a79000a2b1456588110ea627dc3b640a9949601d6089830e802b00545654059818a414c034401580ea2abc04b8ac71dd2025c563802b14f20d3400a8811061215b42ef815b14622b040ff80f312862c7c69e80a914c5014e01580fb14f1005604b8ac700ea2abc7748097158e00ac53c834d159618041848ac500ea2abc02c898500a62b24079820f14c6001455f80f50b9e28540d880c509de096c00a40f5805629e456280531592001455f8e93012e2b1c03a81b280a72b2c02c8053028502fe01780be814f1ea430987aa80eb17ec56540599596025c56380a7158a016420285fb0fea107c5578a6301ea28c403a8abf01fe3ba203ac02b14f201d407d8ac881ff025c563802b14f2298c0138a4b05ee0d3455780050f8a2b244a28943163e27e450a8fbb02262b0c19a8e2881eb025c563802b14f22b141a6809915921f144a6884523ce034e1d9899a814f01642028097158e2b2c3fa841f14c60bdc0538a8d0ada177c0ad8a3126b22b02053c097158e2b2c2fd80d680b305dc01583090855014e2a980530e7200ac53c8097158e261402c8acb0bf60c24557875b0ed20ac43b28ac515822b0c0538ac9022e1bbc2e589750f89029e5628097158e18c40158a79155e01d455f86ed0b962e9c5468a31014e0a2c1ac8f4701da2ea423f855709562db44cd897f02a616c2053c097158e18c44c2834d18922ea407689430a7612cc58f822a80eb00ac53c86dd1eca292c0138a6280b31fc45654053856e1c02015c02b1496025c563834700b22b1404b8ac701a62b0456580530e72) (ReplayFast.packedGroup 6 0x234015801f0b6615fc4ee8ec5019205b46718b1900a635241fc8281017218f40f6856f0346187498d81c881733b2c80286e6805f068c151401f811a05b400f80b900ba00ac75590d1076604cc2d580ad107e070200fc16d011a03dc01581330b261f144a1894d163e211452c8a8705de00bc95f8a7118fa0ed463c883f027a48fc100801e805f00bc6718b19076620fc05685ab0b620bac0628ecb1fe5014e8b38eb500a505b6046816d013102e602e80b882db017410380b98b52163424f866322b902660b6805d1e3d0236008802b01324a4c4a18b1f011a0abc015805d0b5216ac2478eb1000a07240ce81a9001e07cc05c82cf218d0236015808c855f00ac04c8110817302e48ad409980ba27740d18eb1039100ae1578099005507ce54381f31445026675b83e500ba061c0fe8098855f0ad401541f394e227e455e402b857200aa072cc550cb100ae015808980ba3fe2015c02b011203920a5c0051ca60722072c0e500b216ac2d8916f093235bc6504089819a00ac04480591d8a3cc4030857f034607cc25281211e6e311469340e58bb23a4a044c08b01ca052a015c2bd0fda00ac08880cb1ff20abc2d8402b811200aa15ed061057a15fc2d487ed131e11b419042bd93ba03348b442b999c6033404c42b78302018215ac3e5040d0ace2d885ab055f11c44c742ad9baa19ec19740eb950e0d8c51f40e581660664075823901c902e602e80991d62001429585a8803f007c05c412b881604aa152c48f05650a8e02e8ecd024108f63f287e9051e04840e48b630f4508ee0ce8120808708ec11e86b9008507c63de864b0c9207c2150ca1903fa0cc214fc1870dcd0a6e09482971a9601d214bc18d0c921b82149c6471a0109963de864900ea0eba116c82104ca36ec2b483f082e308fc0c3911b000a04840b8822c819f0674067428b993a1c3c11a8996850b18f40ca825b019e09e41ed83f284f3065413a818722c202ec0304275a78a428400781830352048212dc19d2142096a11fc6430ebe08fa138c179034616ec090861d099632ba132c8210fdd08b60079173029105d60ca822d0e5905460c48045032a35ac7fd89e702ea1a9c30f861d02a215a41f98736845b208413287310a6208b205dc129097e05540c180bb04db0634002426982f20722099c0070265099616d828f1d11097603081290391096e0c18257833a06940904253a35e03244ee424b830e048211fc19d0dc108b6410862484570174749412f861a0d740974229859a2bba09cc06d27de04e412791ae844f01d40e440818102090a00cc0190c8a1324387847c844b06a40d2800e844706a487142218346187a10fc129092a01d210dc32b065e079c07a42158c7e125c335421382f232a2107c4ff0241049634f812483e701740f9420780ba02640f9c1fd03e616a20fec121274a00120f9ce531a4e507c0e441eb8c8e4dba0efc6310e8a2e8a033c2b509de019a0ebc21f26b103ae1a6834901d505be02e816e809f0174090404d809e01320bbc6a102ed05ce264817283a304c425b402b8bb200aa0acc5f902b100162f380048393178c00241c7a7920012061c0c3000906ce2ee8004825304a4002412d825a00120d8c505000906ae3038004835317dc00241a58be600120d1c5f1000906762878004831b144400241878a1200120c1c227000905e62c38004809b0134138417786d20c920b9c64905a105462278150824b0624092416f903a11aa06ec65d01b905b69418010804b00941344023804609720b4c05f16c10596918801082470dac091415f8d3e0ba20adc645239d05662bf8d0a82af1a6411641538a5611ca0a6c6430c310526321839c82870dbc0b4413f850a037202ac71900a904e63208186826f191c1e3403d800e00f209ad3a901c904ce97d801081c74aac0714131a7ee0042097ce1701d504862f08004823f17a4002411b8346196a08bc1790155025e04b8cd0822b025c13c40d5812e035201ec0970079044604b81648137025c04d410b812e0a7a083c0970271040e04b928081ff025c8aa40fb812e4bfa07ac097070903ce04b882a81d7025c51d40e5812e2a0a071c09715c9037604b8ad281af025c36340d3812e1b0a05fc1d927a902ce04b917f022a2a0a057c47f209902a61b28a228143025c1d140999ca20012005c21b0015023e2dd82970b7d02368ff800481170044003c0070009021e2a985470c3901d6097800480bb1604002403f8c9600fa008c01115e5014e05f866e80633f94341402d8caa31fc134402b8b5e040c24f86692285009e3259062803f023c10a40158c7e1bc2002c02b14f2007c525802714c62b2c00a80050542014c02e8a15029a1c3c0168ac9100e46045ff9276805b014c002805d142a2b2c04b8ac7005629e4018801f1496009c53180150542053438787bb05de0d643e28943163e25145fa8bc72466424456181bf1b2230f401f4005812e2b1c0158a790062007c525802714c62b2c02983590f8a250c58f894b122625145fa8bc70eee0054560805d142a01d45648005246640c48488abf158602b40df8087005a200439280eb031616f4088803f0e1d00b6016801f149600ac53c8097158e0d6401887c5128a2fd400a877700a6009c5318943163e2b2c03a8ac9206202cc84883cb05de2b044a68845178e101487b816d055e)))) (q (q (ReplayFast.packedGroup 6 0x13602e804d0c3903f607e879282a33f4c13d40e58c8603920a6c7b508fe049c17240278e9608fc14b8963004e07b405c40e58e9603943714145841205140a3831881cb15b434f8196816b051c32a82ff04ee0822023c69f1e5e4a9c023875502be3574050c2d9001d01f6003801100fa2a8405a8aa70266007c5558a4723f629d437e897d128e1f144a28905178e00047a287db14be0f4c3f58a2d1fa6082203ec949016a01f40038a59025e2bbc8fd8a8680fb001c03e8a5902662b5c0b3812e80fb02d403e8da902160654138407d826601f42e38029156101f6014801f0b8e296405a80a1020635344c086fd0f8a251c0a689450b3e28bc482800101ca194c91786a706ea29840df862700fa054411f82db04f102d60038011016a0d120b4c3d31d3a332a05ac0070169014e09488b500a502d605a8ad681d305e40d1856d1f7218740e4882916a902d69dc80e914b24cd409780b502cf2b84314899f0f8a25144828bc70b3a3b6c7a29027034e0834809412f803e2bd205ac097025e1ca400980b505821b520acc01f014104de2b68fb90c4a396c64e40e9800e03a2098c829032a0882074c011000e2ab400f808701d204c409985d1226e049409b8a99151e25e4515814d839e38ac4a28905178e2fd42ce8f45204e3f4c17a81a7004a087209bc74b0d420534149828a81d3007c04381310ba244dc0928a99151e038c291862b1ce228ac35080e9007700ec0d181790b7904c604385c70ba229245228125862a1a7c092875506d904b6090818d017100660c68018810f040c014810a803f007c043808a803f1c9c00f4087800e021a08fc16b232206bc2864119892e030a01ac643006a1a9c26181ab099904060bc8c9d020104360bc86430f82023c3d740a58afe0c4201ac179026e190c01a80a51e6e43ac0c6811e820308ec0e4812d001d03be5328a5f18ee2972076c179031a05cc23e40df82f204840e4900326d503168018120811f132404740ad80ba02b2043c01f09ba007c4b88087155a175451185d11536031451f801f001a29641778ad715de2ba43768596818b007c116897102e902de0ac857f19ce0a9a043c01f104236dc05b805d0fca13743f4828f074a0fc40fe913a803f001c00f407f8c860344345868d0f82132c124871280e73cdc76181691e0d01c631586f7039a1952032c1a50ee9007e0088201003e20740bc81a304790146552862b154101365aa81c8805b04b40d481c8803f0044026820702da4afc014805121a2007c5709359147d007e028816d005a007c38a86b30fda31a41d981bf164e2962028c02d040e07dc00f4029898600ca00fc04d040e00b40b6801f00a21fcc0328133133e2a1c5568ae915c229c452c863100521f12032c16d005a081c0f381430d66007c0bc81a3039208f4692871f167a086a028cead0d32130c31d868f04662f34387810d00e631140778bd10322021a026c02d033a01341038a8715d22b84114863100a22ea2026c16d040e00b434c8167046a126c167915b0d32130c31d817f00fe01c2016c01102da0134103802d012e02cc11c88e116320702016c02d150d0146255803382f2068c2dd402d80ca29c456b816d009a081c3e28943163e252c489905b1a7a03640fa802d00662b8460384ab03461702019cbeb018a1d8464e402d82da0134103801f0f8a250c58f806514e234f40fa905b05ee4afc56b8aad133e2534422894b19f6251443d8bf5120a2bbc26b87391b620314570862904061d040bc81a303920464502826b21822e0c02880330586037c1dc802c80a307e4028887f1cca43e2062c4c313050196103816f009901460f7806500a207aa032c1f903de06d41378489218101360b6801f018a081c0088a8715d22ab45778ad714e21bb43158101009a262c52c8131076a0b5c6518065107d0136543830d069a2b5c5778ae90b66135c16b804d0f8a03b423f894b0aae33ec6c790b50d4e28fa080caef15d22a1c26b8739059a1cf40808a3f01d62b5c5778ae90c561bb44cf82d70f8a328c24184891296250c67d81c50336345a080c4c30201066e2ad824311dd04061188c9d034103160b684d7003e081c2d9801115d22ab45778ad70dda18ac0628a59026239c43e282d7147e252c244817f19f6244c1668ae10efa19dc2c48100818b2a1c00882070b6605b426b801f061a03141a6804d95c22bbc1668ae915ae18ac37680110f8a328c16b8115128a252c0cd890519f6244c02690b50cee16240e988cb063905fe26181a1026e1a9c2fe8c9d046a1ecc11882cf23120ac46e883b082030c742ad88e311e503161f28301182a354c113817f065203140808315188a39e46bd870e844f305414683a502c1081e0088201803e02120f5c8ef03d507de38a81c1838205820f6c1a9001d07ae137855b048a1e1a0e0c1872285067631e871504b61fb413a818722b505be0d1817902c207240c3812922b6338a0b6c01f277e00420b0c1a302f2048209ec16103ed03de00482d6818b4dfc38f88ac8173060c11340ad831a0a9204cc5bb0b7a13240f58d80811b061c0028053853604b43a7402b8b5e3b2c002401f800e023400f802b103a15b4312819117e21f92015c011003e0234015813314b20bbc0568053013102b6749849d09de2f44182405380ba16ac05680c91202338a00fc16f0022) (q (ReplayFast.packedGroup 6 0x1cbc0c282150c8201a201cc00100ba18f46ed82570646134c0374015800215fc9f791af00be0fac0f488290e5e0b7c00a82910f5e47d49918139023a32745bd8c570ede1e4a01bc7af00da4c8a013c037157a01e401387c512862c7c01b8001157a172c2e78a9b1446044c2634027804e00dc0ac8001006e009c069805d1ff200e2013cad7000600dc570899f157a29c431482f70f8a171c4a2894313862ab44828bc710f6230458f8a3f026e15c42bd857900fa080c12681fb10fa226c87c8b8316562f6c37585230e0e2bbc01381a707661f7409d93d8809f0164000403d8bda0f143ee403795ae04bc01e92bf009e2b845568a71150e18a41dd82f70f8a25144a1894d006e24145e3887b003a2c7c422813719060e3c1c8811b1c2900f656b804f15c22ab44cf8a7101021bf4577805b007a148a040c6290f8a25144828edb0f8a25144828629178e04dc4a18ccd0fb643041e2827b0906069c2328080809f013c09740578002078c0ec82b6809f00042bf85a908fe3fe40d187c5128a2414570894921821bf40278aef01d23b2a021d0610001009e000836903e20b843e08ddb0f5e085c0c68a1902d6010a001c30d0003022c49f8067000e000401380848003026400080970f8a25145e38b11000e1bac02b800301f202ec9894027800e02dc0008097004e015c00b9298816f02dc0018099000e03e6577899f042229c205bc57f0002025c013805701320f2c65482ed059e20fc24b8126813300040038a8680af001c02b80108127337c09040578006000404b80270c9e04bc52c8ae115de267c5438cdd07960bbc4a2894b128625341618ccb164e05a45e38cfb12262c7c4228fd1162208143818057037606d46c6888103f207540ff80931c79015e412815d028206d2000c007000100ee31e8717030e096c13a400b82f2068c00f825c80030044003812f0266000455e80570076002c00b8085000304cc00080b70075000652c803b0f8a25140008a71034605e404c40b78052042c0d18003016e277205dc963020100ee0338133007501ee382877f04e61f6a01dc03b127d01be0c68e2e8077001c01d8abd004e01e4003805d1d2603ea02bc5cb153500ee0038ae1034603e4003838700f610bc3e2894b1286244c58f803b147e0edc0ff82ef26b203640b18105114619f201dc07b0f8a25145e38fd112862c7c4a5891317ea068c0bc80f9000e009c3278219133e0bbc3b58057017603245118aad0b2a1e9409881c3007601ba02bc007000608a49898ae90c62015a0a4d3131a3e2ba2098cfd10f4a409c0da40f9927e001c0a840db805a095c00740c98afe3a4c06f40bb86ea06541428e6107ba02ea03dc0030371019e003812e8077080c6c6833b01b601ea00fc1790495000e09980070022007c0a4803b157a173c2e38a2300062ab201dc149003e1a5431d80290076025201cc5cf01f1000e647805d000616ac72c8543019200e201dc179007608ca00fc01f0021015e48c820f0d9d007e02b806715c22ab403b9137188205e40d1812f14b22a1c5e38c730392014c5748bf514b2007c177859b1dc501de5568077226d03f602981a304d101de07e805b8262042a02bc06702922ab4097801114b229c400088b7128a174454d856d0d56053c03b8a870b8e40f455e8a3f034601148ed805700c234f40f282dd03ea016a0a7caad0022174454d913701fb20a40d18fb880cf00440a4806715364a5c033805d13ba068c06f81670242053c1299003164a03f42e040df8346037a0a7c72f029e1e6a0b3c1a300ba150c06f41518f8a25140008a708293001c01380108097190c02e802d04ae003c12f8149031a012a00fc01f03a1053600f9290828b007c73e40f3803e03ca07cc01f1441034e00f8aba819f007c39a40c5803e1cb2013c007004e2b5a050c05d00a602840678004814302340299161075609b4167408d8e22023203ec5b71a8d009e003800b00fa164c097802714b21f144a2890518322b8457786290f8a25145e38f45120a1bf44a380f90fb5009e097800b00fa164c01380a10c521f144a28905178e2fd460c813714b22a1c5888c730e0e1dac10440a180162b82013c027001601f406980a11536031494b41378e121f6c13b865481a704bc291800b247201f42c980d3199a1f144a28905178e30645c182ff04fa1f6a069c12f001601f42c9898d149e2b643e28267128903162bf81a3018a00ca050cd9d254e1d3a013ca59004e04bc005807d0b261f144a28905178e2fd460c8f45147e073c7e980a1150e051463940a18f8a25144828ae1147e073c5ed8aef197a1bac0008a7100ba04dc01680d310521d3c3d387a90ace028209bc82900ba00b47dc8f83034a396c007403d905204da013c12f001601f42c98a590a4648e43e28e71128a25b41338a368017001c00f867500fa29640138af515ae47ec37e89470f8a25144a58943120a2f1c0008cfb163e3f443ed83d3007a14842928fd305fe3c343c386590f6a0a6400582c911420cdc82888c502c6104a01ec01f15ea1f144a28bc71fa2250c58f894b19f624142c9899f04ce47ec37e8675007a0bbc0a682d30efd05360e189271b62091c6cc8748807b39540a68e70804f007c4cf8ad715de2bd452c807d0b261f144a28905178e00041338f4514e22ba4013803d0dd628fc3ed81511999) (ReplayFast.packedGroup 6 0x1240c1800501b6061c13f40138002002418080a306de010c02286b9007215b400984fd095611b41fe81611be202e40ec824103ea2b5c01a8d470e550126000805304c212fc3258fef0e220a7a021c00700020024a1780431559006600c89948087000407893b88013001c0048035001201240218e08809300040248043001203c402a85d106a228aa02ac3511459012602180091c12002419f804300aa012404f800080ab06b400040438002010c0048263155a039c9dc40438012098c0cc80008073000435088e100ae22d403b4035869a2a1a019c0a9150d00a651f8367144500560bc81a3105200cc7dc8c57182e16a2004c007001204ba006d3ef000100260048015006a00a40068da8806b00040bc891b006500a60008009002a01747fc81068013001c00440178b5211fc6ef80288013002400b8035001a03da01ac00d00720102004c017001a002401a8c410a4624145e387db1a86010c1dd8a7314f60aac53a404394ca18ac0774041800201747fc8110806b164c00480170a461f146668945120a2f1c22587db1a86010401a8a648083002400b85230f8a25145e3901b150d0026006801700821f144a2890500123792020c00d007200040918110807300040069061012900d631580b480532a3c2eb8a1680332eac2254017802e00343e2801912862c7c0148da90002001c02e80408053001c07981790346024a00cc00d003236a4000800d0f8a25145e380290dd6006401a87db0766047c0884035800200340148019002a01ac6d44029803200346d48015000e005c3e2894b19f625145e389050b2600a402a873915ae2bbc4a386fd1e1a01ec22587db0a4209ea014c001002a017c8c7805d0c860da401c80628033000400680150c8605e40148019000241840864029800205e400a8017001a190c01480d701a21f02014c001002a05e400b800d0c8600a4332800701da054c2544029800205e4321804300be1f040478062802f003400b8da90002005400680170e96190c0bc80290033420400c86648053000401a8014802f000401487c512862c7c00a800700ba005c020cff903e500a60068015005236a4000874b0082015445a80cd05650156000864300be1b8c14b8f410f5e4c8c066817d00d90106000874b00d61b62014c0150052010400088b50e9601fc41481a303261e5c3104041800200540bc874b006b190c14b8664805300040bc874b0c861a847db82931c9e137c8dc87af21d6071c08b4017800205e43a586431bb60c8c0ad84df031a1a841248b6e801b001c00680590f8a0194000801500521a6402a801700b200d495f805b0f8a01044a18b1f00d21bac03740698002005401486990c760a54336849b0922078403081830182030c055806901b23262034c0150052005c9cc405b800200540148143020d00d60008699042600d40684029800e016402d8523005201a4000800d00b2016c03c809101ba1f1401b89450766350c48286bf20bd01e69498065928a2f1c0a2405b801a016403280dd0dfa016a032c065005201ba01ac189006901be02c80698f8a25145e3813520364e6202dc00d15dd00a6014801480b3001c000801500b2016c04d405980d2005400b805b001a017402c85a908fe0c2a02cc001013a0162034c00100b6005404d806580020054321805d015a199202fc05d0c86017c0b8405b81e20002006c0070002005402d809b001a016c034801500de049437581352732019480d406f8002005402d809b002a003403480e500b615b434f812500f201bc03ec0010c763fb203cc001002a0494006806901ca016c2b6869f00de18ec4af88e51cb2055c03081e10306030c0a5406f8a46005409a806f0c3a062c3aa87ab05761bd49cc406f83521d543d582bb0dea0352034c00100b6005434f806900de026c03bc0010ada050c1b78045167213f429980ce80df0004034805b002a22d4470809a80d3000402d80150136015e000856d0d3e0dbc022801321ba057c25e8057017a043a02dc015001a016c026406592b221040b2404d800215b434f845f0f5e01749f7804f1ff216a400d81dd01ea013424c80ff1fd606a4143879880b70054006804680af1d548cd800e808f00042b6869f08be1ebc051805d009a16ac9f7804f03520b5402b801b04161d540de82dd0506029a006c001002a003404d803d8002011c03587ca802b001c00a40378f8a2f2495840278002127406585b0803f47dc000401580020054013801f15c229c455692bf05ee4d6451f85d10baa2a6c0708a22803f0004013805d04563fe406f8110802b04bc0138037155a44dc00a8a7115c22bbc3e28945178e009c01b8aad007a267c1e187a5036a0bdc4a5891319f6246402d8a9b003e28fc25781d6803f068c577899f15c210bc10c8065003e4c4c57482290efe1d1c123406580022bbc8c7934920e61ebc03284ff031a0522032c17903f9016e000800d266900de000805d04563fe406f80fa802b009c03b8015045600da01cc001031a0a8201bc001105200e4034872f006e2efc0f08641093e38148c782df0522093c02d85670446003a02dc8291e2e019430d403780020174034805b0e5e00dc2d7811d00dd00de000849f092e199c01b406f8002017433885af053a01b42b581b11e6501a6000805d03260fb406681550b5e06dc08c405b8002))) (q (ReplayFast.packedGroup 5 0xe003857f001e002c0019239003e00cc0098ad6803f0074004400395ae0024007800b04c633343e28945003a241460c857f0b262f1c3ed83b3001216cc10c80550202000c863825f0c4e15543748083036604b200ec055004201fc01140138f8a251405785a880072f1c3ed8147120a195409b82ff0006076c2be819f1181003e003852321d2001600280088017019c0058007008a0212005c0090026002c00e8043003e08e43e28945178e1f6c1d98055000e068c0bc800f02c20724079861f0a5a04a40388061021200e402c401f803a0024005804900860154040807d07661f6c7cd92d0803b0024021801300161bac007c00701e605e40d1805502c20724016861f0c3604a4294854100be01c4030800f021200e412880690521002e00480430026002c003801d006a333200ec013000e0114556804301e605e40d1800900aa17b40b0802d0c3e186c0c88cd50a52150402f8061001e09441d4922105522a1c6248945003e009400e81ca804b04b4013803e803f007c01290fa8017001c02a86eb029a002c12c8051006100ae02e802a80e7015402e87c0806300c43258264800301cc000408b814a0002044c2ad0001020e05f800081032934000407f8302000203ec143000101ee0bb8000804300840004079a606000203bc2c5000101c67eb800080df1c6c000406b80d60002036c1070001008e04180008007000c0114069984a0002032c003046d018e63d800080bf3fbc000405b983e000202cc32f0001015e195800080ab0c04000405187c2000201dc3d9000100e60f48000804f0774000402583c6000200fc36f0001004e0038001004e004c0048045003e2b8434a807d0071007e000804300120c04009801f004e03ac3e28943163e252c4898a9b150e28fc4cf81ff0b962af40d1802515d238d40ef8d55095612b42e080d9067a0cec206813c804b000401d8053004a002a01cc8eb0072060c4728005043e052a024c001019647a42bf8253093e497201cc0010e1a1cbc1f18129018e06dc456401f80020dbc0f38289003d009e0048013004e02140d181791bb9004e09780450026012402182390f8a25145e3800900a2010c11c87c5128a2f1c4828009000a148c3ed80391dde038c2cf8dde808301046d440259fde096438d401d95ae2f1c482852315d23794232862b00e2063c00e802480a300141174049808a004c0218239133e2b5c51f8165150e2ab44a2894b0b8e24145e38913157a40a409281a315c2335c0ff862912ca12ac08a8edb0b8214fc0da80d9025605ea022c0890001004e00080090602028c00993be8073112c550805101690016000830100a6) (q (ReplayFast.packedGroup 4 0x38243e28945000203d456b806315d10006009800500060314000805d00120104027800d0c8e006c01382e71e02016c1128992802b004c00285230b26002c004801d01664a4c6668037128a051c4828019150e32041e685250411000602e80090016007c03c8073173a3cc4322805f0001004e004804b000500160058003010e001429180130016005405887c5128a2f1c3ed83b30006002402a80f500ae022c0268040802b000c009800b0012011c00f81108027002c00180870006002c009803d0222000c01e80150a46002c2bf8e090f8a251448280171dc9007e2bf805500e6022c03c864500ea00aa00ac009007601ac414807a802702840044003800e000c0048387003e148c91c801315ae005401b8ccd0f8a051c4a2894b120a2f1c67d8c19026e0bfc0328a3f15c22bbca1b8ae8802b002c01440138026002c08580e90205004e02e801f2472148c001800b002a02c4009813f01d200ba00ac05d0012002c00a8829001a04447dc801b009e089412a841500ed007e0058a230f42002c51188db0046007c0798179001600240d189dd0c3e00b488540238016008c08180fd0011008e004800300aa0174046805300be01bc7a080888007001c0058a230006236a010c00b2669007e0048101082a097c03b4003800e000c007c00b2639) (ReplayFast.packedGroup 1 0xe004400380010006002c03640038042003c556800100160322000c067000e002c00180870026002c0048055002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449879 : (runProg 6 (evenMask 217) (s2449879,get4 s2449879 0) p2449879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h63 h64 h91 h110 h112 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449879 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3263 u123 123) u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z911,Z4011,Z911,Z911⟩,Z1532,(R u112 Z2418 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3491,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),Z4098,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1696,Z2626⟩,⟨⟨Z556,Z3756,Z556,Z556⟩,(R u121 Z1249 121),(R (R Z1874 u5 5) u45 45),Z2766⟩,⟨⟨Z751,Z3919,Z751,Z751⟩,(R Z1424 u91 91),(R u121 Z2096 121),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u112 Z3306 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z975 u52 52),Z4030,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1576,(R u112 (R Z2485 u110 110) 112)⟩,⟨⟨(R u65 Z405 65),Z3545,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4116,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1741,Z2680⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3817,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1306,(R u6 Z1920 6),Z2791⟩,⟨⟨(R u1 Z802 1),(R Z3938 u63 63),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1465,(R u44 Z2130 44),Z2902⟩⟩,⟨⟨⟨Z161,Z3333,Z161,Z161⟩,⟨Z1001,Z4049,Z1001,Z1001⟩,Z1617,(R u121 Z2523 121)⟩,⟨⟨Z453,Z3591,Z453,Z453⟩,⟨Z1174,(R Z4134 u45 45),Z1174,Z1174⟩,Z1778,Z2696⟩,⟨⟨(R u6 Z648 6),Z3854,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1376 27),(R u71 Z1988 71),Z2812⟩,⟨⟨Z846,(R Z3962 u45 45),Z846,Z846⟩,Z1488,(R (R Z2221 u108 108) u123 123),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3390,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,Z4080,Z1048,Z1048⟩,Z1638,Z2573⟩,⟨⟨(R u27 Z490 27),Z3644,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1207,(R Z4157 u63 63),Z1207,Z1207⟩,Z1828,(R Z2747 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3896,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1392,Z2040,Z2845⟩,⟨⟨Z880,Z3984,Z880,Z880⟩,Z1512,(R (R Z2323 u110 110) u125 125),(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3294,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z4016,Z925,Z925⟩,Z1537,Z2422⟩,⟨⟨Z368,Z3500,Z368,Z368⟩,⟨(R u70 Z1099 70),Z4102,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1710,Z2639⟩,⟨⟨Z565,Z3780,Z565,Z565⟩,(R u121 Z1261 121),Z1886,Z2771⟩,⟨⟨Z771,Z3925,Z771,Z771⟩,Z1429,(R u121 Z2104 121),Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u112 Z3310 112),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z979,Z4035,Z979,Z979⟩,Z1584,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z412 65),Z3550,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1144 71),Z4120,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1745,Z2684⟩,⟨⟨Z616,Z3825,Z616,Z616⟩,(R Z1317 u122 122),(R u70 Z1935 70),Z2796⟩,⟨⟨Z814,Z3945,Z814,Z814⟩,(R Z1476 u125 125),(R (R (R Z2164 u108 108) u110 110) u122 122),Z2907⟩⟩,⟨⟨⟨Z189,Z3351,Z189,Z189⟩,⟨Z1022,Z4053,Z1022,Z1022⟩,Z1621,(R u121 Z2531 121)⟩,⟨⟨Z460,Z3602,Z460,Z460⟩,⟨Z1184,(R Z4138 u45 45),Z1184,Z1184⟩,Z1786,Z2700⟩,⟨⟨(R u70 Z661 70),Z3861,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1380 27),(R u71 Z1997 71),(R Z2832 u63 63)⟩,⟨⟨Z854,Z3970,Z854,Z854⟩,Z1493,(R u44 Z2227 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3417,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z4085,Z1057,Z1057⟩,(R u1 Z1649 1),Z2586⟩,⟨⟨Z504,Z3665,Z504,Z504⟩,⟨Z1214,(R Z4161 u63 63),Z1214,Z1214⟩,Z1835,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3902,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1412,(R u112 Z2048 112),Z2850⟩,⟨⟨Z889,Z3990,Z889,Z889⟩,Z1517,(R Z2328 u125 125),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 Z3298 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z945 u91 91),Z4021,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u27 Z1546 27),Z2434⟩,⟨⟨(R u1 Z377 1),Z3509,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1105,Z4107,Z1105,Z1105⟩,Z1722,(R Z2645 u123 123)⟩,⟨⟨(R Z576 u108 108),Z3787,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1291 u58 58),Z1895,Z2782⟩,⟨⟨(R u112 Z778 112),Z3929,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1451 u61 61),Z2112,Z2891⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3319,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,(R Z4039 u45 45),Z986,Z986⟩,Z1589,(R u57 Z2499 57)⟩,⟨⟨Z428,Z3568,Z428,Z428⟩,⟨(R u71 Z1152 71),Z4125,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1754,Z2688⟩,⟨⟨(R Z627 u69 69),Z3829,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1321 u122 122),(R u70 Z1947 70),Z2802⟩,⟨⟨(R u65 Z828 65),Z3952,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1480 u125 125),(R (R (R Z2169 u108 108) u110 110) u122 122),Z2911⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3376,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1032,Z4058,Z1032,Z1032⟩,Z1627,Z2548⟩,⟨⟨Z469,Z3614,Z469,Z469⟩,⟨Z1191,Z4149,Z1191,Z1191⟩,Z1796,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3868,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1384 27),(R u71 Z2003 71),Z2836⟩,⟨⟨Z863,Z3975,Z863,Z863⟩,Z1499,(R u44 Z2237 44),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3445,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),(R Z4089 u63 63),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1675 65),(R Z2592 u122 122)⟩,⟨⟨(R Z524 u91 91),Z3690,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 Z1223 57),Z4165,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1844,Z2757⟩,⟨⟨(R u71 Z727 71),Z3908,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1416,Z2064,Z2856⟩,⟨⟨Z896,(R Z3997 u45 45),Z896,Z896⟩,Z1522,(R u112 Z2409 112),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u112 Z3302 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4026,Z951,Z951⟩,Z1564,(R u112 Z2481 112)⟩,⟨⟨Z391,Z3517,Z391,Z391⟩,⟨(R u7 Z1120 7),Z4111,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1730,Z2676⟩,⟨⟨Z580,Z3803,Z580,Z580⟩,(R Z1295 u58 58),Z1905,Z2786⟩,⟨⟨Z792,Z3933,Z792,Z792⟩,Z1457,Z2122,Z2898⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3325,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z995,Z4044,Z995,Z995⟩,(R Z1612 u64 64),(R u57 Z2506 57)⟩,⟨⟨Z443,Z3575,Z443,Z443⟩,⟨Z1158,Z4129,Z1158,Z1158⟩,Z1773,Z2692⟩,⟨⟨(R u6 Z638 6),Z3835,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u27 Z1345 27) u59 59),(R u7 Z1962 7),Z2806⟩,⟨⟨(R u65 Z835 65),Z3958,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1484,Z2214,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3384,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1039,(R Z4062 u63 63),Z1039,Z1039⟩,Z1634,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z474,Z3619,Z474,Z474⟩,⟨Z1198,Z4153,Z1198,Z1198⟩,Z1800,Z2736⟩,⟨⟨(R u7 Z688 7),Z3876,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1388,Z2014,Z2840⟩,⟨⟨Z873,Z3980,Z873,Z873⟩,Z1508,Z2313,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3472,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1076 6),(R Z4093 u45 45),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1682 65),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z528,Z3708,Z528,Z528⟩,(R u57 (R u27 Z1231 27) 57),(R Z1849 u108 108),Z2761⟩,⟨⟨Z735,Z3915,Z735,Z735⟩,Z1420,(R u57 Z2078 57),Z2862⟩,⟨⟨Z902,Z4003,Z902,Z902⟩,Z1528,(R u112 Z2413 112),(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3291,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z913 27),(R Z4013 u63 63),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1533,Z2419⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3495,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),Z4099,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1701,Z2627⟩,⟨⟨Z559,Z3775,Z559,Z559⟩,(R u121 Z1251 121),Z1880,Z2767⟩,⟨⟨(R Z761 u48 48),Z3920,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1425 u91 91),(R u121 Z2098 121),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u112 Z3307 112),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z976 u52 52),(R Z4031 u63 63),(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1581 u91 91),(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R u65 Z408 65),Z3546,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1130 7),Z4117,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1742,Z2681⟩,⟨⟨Z609,Z3820,Z609,Z609⟩,Z1307,(R u6 Z1921 6),Z2792⟩,⟨⟨(R u1 Z804 1),Z3941,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1466,Z2135,Z2903⟩⟩,⟨⟨⟨Z163,Z3335,Z163,Z163⟩,⟨Z1002,Z4050,Z1002,Z1002⟩,Z1618,(R u121 Z2525 121)⟩,⟨⟨Z454,Z3593,Z454,Z454⟩,⟨Z1176,(R Z4135 u45 45),Z1176,Z1176⟩,Z1780,Z2697⟩,⟨⟨(R u6 Z650 6),Z3858,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1377 27),(R u71 Z1991 71),Z2813⟩,⟨⟨Z847,Z3966,Z847,Z847⟩,Z1490,(R Z2222 u123 123),Z3052⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3410,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),(R Z4081 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1639,Z2579⟩,⟨⟨(R u27 Z493 27),Z3645,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1210,Z4158,Z1210,Z1210⟩,Z1829,(R Z2748 u125 125)⟩,⟨⟨(R u7 Z703 7),Z3897,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1393,(R u112 Z2042 112),Z2846⟩,⟨⟨Z882,Z3987,Z882,Z882⟩,Z1513,(R (R Z2325 u110 110) u125 125),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3295,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z4018,Z928,Z928⟩,(R u27 Z1539 27),Z2424⟩,⟨⟨(R u1 Z370 1),Z3501,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z4103,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1715,(R Z2641 u123 123)⟩,⟨⟨Z567,Z3783,Z567,Z567⟩,(R Z1263 u91 91),Z1889,Z2776⟩,⟨⟨(R u112 Z772 112),Z3926,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1433,(R u121 Z2106 121),Z2887⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3312,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z980,Z4036,Z980,Z980⟩,(R Z1585 u91 91),(R u57 Z2493 57)⟩,⟨⟨Z417,Z3563,Z417,Z417⟩,⟨(R u71 Z1146 71),Z4121,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,Z2685⟩,⟨⟨Z619,Z3826,Z619,Z619⟩,(R Z1318 u122 122),(R u70 Z1938 70),Z2797⟩,⟨⟨(R u65 Z821 65),Z3946,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1477 u125 125),(R (R (R Z2166 u108 108) u110 110) u122 122),Z2908⟩⟩,⟨⟨⟨Z190,Z3372,Z190,Z190⟩,⟨(R Z1025 u5 5),(R Z4054 u45 45),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1623,(R u121 Z2532 121)⟩,⟨⟨Z463,Z3606,Z463,Z463⟩,⟨Z1186,(R (R Z4139 u45 45) u63 63),Z1186,Z1186⟩,Z1789,Z2707⟩,⟨⟨(R u70 Z664 70),Z3862,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1381 27),(R u71 Z1999 71),Z2833⟩,⟨⟨Z856,Z3972,Z856,Z856⟩,Z1494,(R u44 Z2231 44),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3425,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1060 6),Z4086,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1655 1),(R Z2588 u122 122)⟩,⟨⟨Z507,Z3668,Z507,Z507⟩,⟨Z1215,Z4162,Z1215,Z1215⟩,Z1837,Z2753⟩,⟨⟨(R u71 Z721 71),Z3904,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1413,(R u112 Z2051 112),Z2853⟩,⟨⟨Z892,Z3993,Z892,Z892⟩,Z1518,Z2346,(R (R Z3208 u110 110) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3299,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z948 u91 91),Z4022,(R Z948 u91 91),(R Z948 u91 91)⟩,(R Z1558 u63 63),(R u112 Z2469 112)⟩,⟨⟨(R u1 Z379 1),Z3510,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1113 7),Z4108,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1724,(R Z2646 u123 123)⟩,⟨⟨(R Z577 u108 108),Z3789,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1292 u58 58),(R Z1900 u69 69),Z2783⟩,⟨⟨(R u112 Z781 112),Z3930,(R u112 Z781 112),(R u112 Z781 112)⟩,(R Z1452 u61 61),Z2117,Z2892⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3320,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z990,Z4041,Z990,Z990⟩,Z1608,(R u57 Z2502 57)⟩,⟨⟨Z431,Z3570,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4126,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1760,Z2689⟩,⟨⟨(R Z628 u69 69),Z3830,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1324 27),(R u70 Z1950 70),Z2803⟩,⟨⟨(R u65 Z830 65),Z3954,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1481,Z2170,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3378,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z4059,Z1034,Z1034⟩,Z1628,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z471,Z3615,Z471,Z471⟩,⟨Z1193,Z4150,Z1193,Z1193⟩,Z1797,(R Z2725 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3873,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1385 27),(R u71 Z2004 71),Z2837⟩,⟨⟨Z866,Z3976,Z866,Z866⟩,Z1500,(R u44 Z2238 44),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3446,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z4090,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1676 65),(R Z2593 u122 122)⟩,⟨⟨(R Z525 u91 91),Z3691,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 Z1225 57),(R Z4166 u63 63),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1846 u108 108),Z2758⟩,⟨⟨(R u71 Z729 71),Z3911,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1417,(R u57 Z2067 57),Z2857⟩,⟨⟨Z897,(R Z3998 u45 45),Z897,Z897⟩,Z1523,(R u112 Z2410 112),Z3246⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3303,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z4027,Z952,Z952⟩,Z1569,(R u112 (R (R Z2482 u108 108) u110 110) 112)⟩,⟨⟨(R u65 Z396 65),Z3521,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1122 7),(R Z4112 u63 63),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1731,Z2677⟩,⟨⟨Z583,Z3805,Z583,Z583⟩,Z1296,(R u6 Z1912 6),Z2787⟩,⟨⟨(R u1 Z795 1),Z3934,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1459,Z2124,Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3327,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z4045,Z998,Z998⟩,(R Z1613 u64 64),(R u121 Z2516 121)⟩,⟨⟨Z448,Z3577,Z448,Z448⟩,⟨Z1163,Z4130,Z1163,Z1163⟩,Z1774,Z2693⟩,⟨⟨(R u6 Z642 6),Z3837,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u27 Z1346 27) u59 59),(R u7 Z1965 7),Z2807⟩,⟨⟨(R u65 Z837 65),Z3959,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1485,(R (R Z2217 u108 108) u123 123),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3385,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z4077,Z1041,Z1041⟩,Z1635,Z2568⟩,⟨⟨(R u27 Z480 27),Z3620,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1200,Z4154,Z1200,Z1200⟩,Z1803,Z2738⟩,⟨⟨(R u7 Z691 7),Z3877,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,(R Z2033 u48 48),Z2841⟩,⟨⟨Z875,Z3981,Z875,Z875⟩,Z1509,Z2315,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3477,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1077 6),Z4095,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1684 65),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u44 Z540 44),Z3710,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u57 (R u27 Z1232 27) 57),(R Z1850 u108 108),Z2762⟩,⟨⟨Z739,Z3916,Z739,Z739⟩,Z1421,(R u57 Z2080 57),Z2863⟩,⟨⟨(R u27 Z903 27),Z4004,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1529,(R u112 Z2414 112),(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3292,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z916 27),(R Z4014 u63 63),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1534,Z2420⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3496,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z4100,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1705,Z2630⟩,⟨⟨Z561,Z3776,Z561,Z561⟩,(R u121 Z1252 121),Z1883,Z2768⟩,⟨⟨Z768,(R Z3921 u45 45),Z768,Z768⟩,(R Z1426 u91 91),(R u121 Z2100 121),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3308,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z977 u52 52),Z4032,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1582 u91 91),(R u112 (R (R Z2487 u108 108) u110 110) 112)⟩,⟨⟨(R u65 Z409 65),Z3547,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1139 71),Z4118,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1743,Z2682⟩,⟨⟨Z610,Z3823,Z610,Z610⟩,Z1309,(R u6 Z1923 6),Z2793⟩,⟨⟨(R u1 Z806 1),Z3942,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1468,(R Z2142 u58 58),Z2904⟩⟩,⟨⟨⟨Z187,Z3339,Z187,Z187⟩,⟨Z1003,Z4051,Z1003,Z1003⟩,Z1619,(R u121 Z2528 121)⟩,⟨⟨Z457,Z3596,Z457,Z457⟩,⟨Z1178,(R Z4136 u45 45),Z1178,Z1178⟩,Z1783,Z2698⟩,⟨⟨(R u6 Z651 6),Z3859,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1378 27),(R u71 Z1993 71),Z2818⟩,⟨⟨Z849,Z3968,Z849,Z849⟩,Z1491,(R u44 Z2225 44),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3413,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),Z4083,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1644 1),Z2580⟩,⟨⟨Z496,Z3649,Z496,Z496⟩,⟨Z1212,Z4159,Z1212,Z1212⟩,Z1831,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3898,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1394,Z2043,Z2847⟩,⟨⟨Z884,Z3988,Z884,Z884⟩,Z1514,(R (R Z2326 u110 110) u125 125),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 Z3296 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z4019,Z931,Z931⟩,(R u27 Z1540 27),Z2425⟩,⟨⟨(R u1 Z373 1),Z3506,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),(R Z4104 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1720,(R Z2642 u123 123)⟩,⟨⟨Z570,Z3784,Z570,Z570⟩,Z1269,Z1890,Z2780⟩,⟨⟨(R u112 Z775 112),Z3927,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1449,(R u121 Z2107 121),Z2888⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3317,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z981,Z4037,Z981,Z981⟩,(R Z1586 u91 91),(R u57 Z2496 57)⟩,⟨⟨Z421,Z3564,Z421,Z421⟩,⟨(R u71 Z1148 71),(R Z4122 u63 63),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1749,Z2686⟩,⟨⟨Z622,Z3827,Z622,Z622⟩,(R Z1319 u122 122),(R u70 Z1941 70),Z2800⟩,⟨⟨(R u65 Z824 65),Z3948,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1478 u125 125),(R (R Z2167 u108 108) u122 122),Z2909⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3373,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1027 u5 5),Z4056,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1625,Z2537⟩,⟨⟨Z466,Z3610,Z466,Z466⟩,⟨Z1187,Z4147,Z1187,Z1187⟩,Z1794,Z2713⟩,⟨⟨(R u70 Z667 70),Z3864,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1382 27),(R u71 Z2000 71),Z2834⟩,⟨⟨Z858,Z3973,Z858,Z858⟩,Z1496,(R u44 Z2232 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3427,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1063 6),Z4087,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),(R Z2589 u122 122)⟩,⟨⟨Z513,Z3670,Z513,Z513⟩,⟨Z1216,Z4163,Z1216,Z1216⟩,Z1838,Z2754⟩,⟨⟨(R u71 Z723 71),Z3905,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1414,(R u112 Z2054 112),Z2854⟩,⟨⟨Z894,Z3994,Z894,Z894⟩,Z1519,Z2348,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u112 Z3300 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z949 u91 91),(R Z4023 u45 45),(R Z949 u91 91),(R Z949 u91 91)⟩,Z1562,(R u112 Z2470 112)⟩,⟨⟨(R u1 Z383 1),Z3512,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1116 7),Z4109,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1725,Z2674⟩,⟨⟨(R Z578 u108 108),Z3792,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1293 u58 58),(R Z1901 u69 69),Z2784⟩,⟨⟨(R u112 Z784 112),Z3931,(R u112 Z784 112),(R u112 Z784 112)⟩,(R Z1453 u61 61),(R u44 Z2119 44),Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z991,Z4042,Z991,Z991⟩,(R Z1609 u64 64),(R u57 Z2503 57)⟩,⟨⟨Z437,Z3572,Z437,Z437⟩,⟨(R u71 Z1155 71),Z4127,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1763,Z2690⟩,⟨⟨Z633,Z3832,Z633,Z633⟩,(R u27 Z1333 27),(R Z1952 u110 110),Z2804⟩,⟨⟨(R u65 Z832 65),Z3956,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1482,(R u44 Z2179 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3380,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,Z4060,Z1035,Z1035⟩,Z1629,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z472,Z3616,Z472,Z472⟩,⟨Z1194,Z4151,Z1194,Z1194⟩,Z1798,Z2729⟩,⟨⟨(R Z682 u110 110),Z3874,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1386,Z2005,Z2838⟩,⟨⟨Z868,(R Z3977 u63 63),Z868,Z868⟩,Z1502,(R u44 Z2239 44),Z3158⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3469,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z4091,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),Z2594⟩,⟨⟨(R Z526 u91 91),Z3696,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 Z1226 57),(R Z4167 u63 63),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1847 u108 108),Z2759⟩,⟨⟨(R u71 Z730 71),Z3912,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1418,(R u57 Z2072 57),Z2858⟩,⟨⟨Z898,Z4001,Z898,Z898⟩,Z1525,(R u112 Z2411 112),Z3247⟩⟩⟩,⟨⟨⟨⟨Z35,(R u112 Z3304 112),Z35,Z35⟩,⟨Z956,Z4028,Z956,Z956⟩,Z1570,(R u112 (R (R Z2483 u108 108) u110 110) 112)⟩,⟨⟨(R u65 Z399 65),Z3522,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),Z4113,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1733,Z2678⟩,⟨⟨Z586,Z3806,Z586,Z586⟩,Z1297,(R u6 Z1914 6),Z2788⟩,⟨⟨(R u1 Z798 1),Z3936,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1460,Z2126,Z2900⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3328,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z4046,Z999,Z999⟩,Z1614,(R u121 Z2519 121)⟩,⟨⟨Z450,Z3579,Z450,Z450⟩,⟨Z1168,(R Z4131 u63 63),Z1168,Z1168⟩,Z1775,Z2694⟩,⟨⟨(R u6 Z644 6),Z3839,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u27 Z1347 27) u59 59),(R u7 Z1968 7),Z2809⟩,⟨⟨Z840,Z3960,Z840,Z840⟩,Z1486,(R (R Z2219 u108 108) u123 123),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3386,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z4078,Z1043,Z1043⟩,Z1636,Z2570⟩,⟨⟨(R u27 Z484 27),Z3633,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1202,Z4155,Z1202,Z1202⟩,(R u44 Z1804 44),Z2742⟩,⟨⟨(R u7 Z694 7),Z3879,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1390,Z2038,Z2843⟩,⟨⟨Z876,Z3982,Z876,Z876⟩,Z1510,Z2317,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3488,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z4096,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1687,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z554,Z3746,Z554,Z554⟩,(R u57 Z1234 57),(R Z1851 u108 108),Z2764⟩,⟨⟨Z742,Z3917,Z742,Z742⟩,(R Z1422 u91 91),(R Z2086 u45 45),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z905,Z4005,Z905,Z905⟩,Z1530,(R u112 Z2415 112),(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u112 Z3293 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z4015,Z921,Z921⟩,(R u27 Z1535 27),Z2421⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3498,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),(R Z4101 u63 63),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1707,Z2632⟩,⟨⟨Z564,Z3778,Z564,Z564⟩,(R u121 Z1260 121),Z1884,Z2770⟩,⟨⟨(R u112 Z769 112),(R Z3922 u45 45),(R u112 Z769 112),(R u112 Z769 112)⟩,Z1428,(R u121 Z2102 121),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u112 Z3309 112),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z978,Z4034,Z978,Z978⟩,(R Z1583 u91 91),Z2488⟩,⟨⟨(R u65 Z411 65),Z3548,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1142 71),Z4119,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1744,Z2683⟩,⟨⟨Z613,Z3824,Z613,Z613⟩,Z1312,(R u6 Z1925 6),Z2794⟩,⟨⟨(R u1 Z811 1),Z3944,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1471,Z2152,Z2906⟩⟩,⟨⟨⟨Z188,Z3341,Z188,Z188⟩,⟨Z1004,Z4052,Z1004,Z1004⟩,Z1620,(R u121 Z2529 121)⟩,⟨⟨Z459,Z3598,Z459,Z459⟩,⟨Z1181,(R Z4137 u45 45),Z1181,Z1181⟩,Z1784,Z2699⟩,⟨⟨(R u6 Z653 6),Z3860,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1379 27),(R u71 Z1994 71),Z2819⟩,⟨⟨Z852,Z3969,Z852,Z852⟩,Z1492,(R u44 Z2226 44),Z3096⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3415,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1055 u69 69),Z4084,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1647 1),Z2583⟩,⟨⟨Z501,Z3661,Z501,Z501⟩,⟨Z1213,Z4160,Z1213,Z1213⟩,Z1832,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3901,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1395,(R u112 Z2045 112),Z2849⟩,⟨⟨Z886,Z3989,Z886,Z886⟩,Z1516,(R (R Z2327 u110 110) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3297,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,Z4020,Z937,Z937⟩,(R u27 Z1545 27),Z2427⟩,⟨⟨(R u1 Z376 1),Z3508,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1103 70),Z4106,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1721,(R Z2644 u123 123)⟩,⟨⟨(R Z575 u108 108),Z3786,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1274,Z1892,Z2781⟩,⟨⟨Z777,Z3928,Z777,Z777⟩,(R Z1450 u61 61),(R u121 Z2109 121),Z2890⟩⟩,⟨⟨⟨Z88,Z3318,Z88,Z88⟩,⟨Z985,Z4038,Z985,Z985⟩,Z1587,(R u57 Z2497 57)⟩,⟨⟨Z424,Z3566,Z424,Z424⟩,⟨(R u71 Z1150 71),(R Z4123 u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1752,Z2687⟩,⟨⟨Z625,Z3828,Z625,Z625⟩,(R Z1320 u122 122),(R u70 Z1944 70),Z2801⟩,⟨⟨(R u65 Z826 65),Z3951,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1479 u125 125),(R (R Z2168 u110 110) u122 122),Z2910⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3375,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1031,Z4057,Z1031,Z1031⟩,Z1626,Z2541⟩,⟨⟨Z468,Z3613,Z468,Z468⟩,⟨Z1190,Z4148,Z1190,Z1190⟩,Z1795,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1383 27),(R u71 Z2002 71),Z2835⟩,⟨⟨Z860,Z3974,Z860,Z860⟩,Z1497,(R u44 Z2233 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3441,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1067 6),Z4088,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1673 65),(R Z2591 u122 122)⟩,⟨⟨(R Z521 u91 91),Z3689,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4164 u63 63),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1841,Z2755⟩,⟨⟨(R u71 Z726 71),Z3906,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1415,Z2060,Z2855⟩,⟨⟨Z895,Z3995,Z895,Z895⟩,Z1520,(R (R Z2351 u45 45) u48 48),(R (R Z3210 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3301,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z950 u91 91),Z4025,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1563,(R u112 Z2471 112)⟩,⟨⟨(R u1 Z386 1),Z3515,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1118 7),Z4110,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1727,Z2675⟩,⟨⟨(R Z579 u108 108),Z3801,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1294 u58 58),(R Z1902 u69 69),Z2785⟩,⟨⟨Z786,Z3932,Z786,Z786⟩,Z1456,(R u44 Z2121 44),Z2897⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3323,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z992,Z4043,Z992,Z992⟩,(R Z1610 u64 64),(R u57 Z2505 57)⟩,⟨⟨Z440,Z3574,Z440,Z440⟩,⟨(R u71 Z1156 71),Z4128,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1768,Z2691⟩,⟨⟨(R u6 Z635 6),Z3833,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u27 Z1344 27) u59 59),Z1958,Z2805⟩,⟨⟨(R u65 Z834 65),Z3957,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1483,Z2185,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3382,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1037,Z4061,Z1037,Z1037⟩,Z1630,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z473,Z3617,Z473,Z473⟩,⟨Z1196,(R Z4152 u63 63),Z1196,Z1196⟩,Z1799,Z2730⟩,⟨⟨Z686,Z3875,Z686,Z686⟩,Z1387,Z2011,Z2839⟩,⟨⟨Z872,(R Z3978 u63 63),Z872,Z872⟩,Z1505,(R u44 Z2243 44),Z3178⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3470,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z4092,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1681 65),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z527,Z3703,Z527,Z527⟩,(R u57 (R u27 Z1229 27) 57),Z1848,Z2760⟩,⟨⟨(R u71 Z732 71),Z3914,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1419,(R u57 Z2074 57),Z2859⟩,⟨⟨(R u27 Z900 27),Z4002,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1526,(R u112 Z2412 112),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3305,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z973 u52 52),Z4029,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1575,(R u112 (R (R Z2484 u108 108) u110 110) 112)⟩,⟨⟨(R u65 Z402 65),Z3524,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1127 7),(R Z4114 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1736,Z2679⟩,⟨⟨Z592,Z3816,Z592,Z592⟩,Z1303,(R u6 Z1918 6),Z2790⟩,⟨⟨(R u1 Z800 1),(R Z3937 u63 63),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1462,(R u44 Z2128 44),Z2901⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3331,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,(R Z4047 u63 63),Z1000,Z1000⟩,Z1616,(R u121 Z2522 121)⟩,⟨⟨Z451,Z3589,Z451,Z451⟩,⟨Z1172,(R Z4133 u45 45),Z1172,Z1172⟩,Z1777,Z2695⟩,⟨⟨(R u6 Z647 6),Z3841,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,(R u7 Z1977 7),Z2810⟩,⟨⟨Z845,(R Z3961 u45 45),Z845,Z845⟩,Z1487,(R (R Z2220 u108 108) u123 123),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3388,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z4079,Z1045,Z1045⟩,Z1637,Z2571⟩,⟨⟨(R u27 Z486 27),Z3642,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1204,Z4156,Z1204,Z1204⟩,Z1826,Z2745⟩,⟨⟨(R u7 Z697 7),Z3881,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1391,(R u112 Z2039 112),Z2844⟩,⟨⟨Z878,Z3983,Z878,Z878⟩,Z1511,Z2320,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3489,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z4097,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2623⟩,⟨⟨Z555,Z3749,Z555,Z555⟩,(R u57 Z1235 57),Z1852,Z2765⟩,⟨⟨Z745,Z3918,Z745,Z745⟩,(R Z1423 u91 91),(R u121 Z2093 121),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u27 Z907 27),Z4009,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1531,(R u112 Z2416 112),(R Z3261 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449879 ok2449879)
