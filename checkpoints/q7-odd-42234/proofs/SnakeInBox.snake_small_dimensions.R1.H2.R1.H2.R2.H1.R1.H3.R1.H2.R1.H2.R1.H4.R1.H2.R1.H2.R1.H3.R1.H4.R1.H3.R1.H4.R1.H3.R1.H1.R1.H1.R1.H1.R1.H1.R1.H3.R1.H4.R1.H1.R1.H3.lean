import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2463485 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445818464107210014896) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 3506553) (lf 55528894308389) (lf 55528894308389)) (lf 846779546229620890) (lf 991257)) (node (node (lf 647215) (lf 1157564759124345024) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 12885426183) (lf 58827831861283) (lf 58827831861283)) (lf 12819325087) (lf 17114587295)) (node (node (lf 10671562903) (lf 3326247) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622121) (lf 116559507521576) (lf 35737416622121) (lf 35737416622121)) (lf 56630151012419) (lf 136904835899561)) (node (node (lf 14832345237) (lf 3342673) (lf 14832345237) (lf 14832345237)) (node (lf 104465954128038) (lf 17046683750) (lf 104465954128038) (lf 104465954128038)) (lf 8707854109071898132676) (lf 139104127639725))) (node (node (node (lf 1335443) (lf 17181909176) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 3506559) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723839311901) (lf 121510733373595)) (node (node (lf 663569) (lf 3547567) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 16912449543) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197744829) (lf 6778806339)) (node (node (lf 720660063086346376) (lf 3260721) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106114751766697) (lf 131953475846196) (lf 106114751766697) (lf 106114751766697)) (lf 127557309087880) (lf 13355938164705535475754)) (node (node (lf 14966595743) (lf 3318163) (lf 14966595743) (lf 14966595743)) (lf 11511308769138242289688) (lf 13893198023) (lf 69826572574827))) (node (node (node (lf 581639) (lf 140754468831420) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 12483338298) (lf 26940786663461) (lf 26940786663461)) (lf 106115557138589) (lf 6241820749)) (node (node (lf 12013723795) (lf 3326223) (lf 12013723795) (lf 12013723795)) (node (lf 15906218155) (lf 14630469649) (lf 15906218155) (lf 15906218155)) (lf 5570601027) (lf 55531981545509)) (node (node (lf 120407194837147) (lf 3522875) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550840499) (lf 125357211287616) (lf 12550840499) (lf 12550840499)) (lf 129206375243971) (lf 1071986469458493610)) (node (node (lf 87045020344130017658339344) (lf 3408231) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136901614280857) (lf 6107603027) (lf 140203907735787))) (node (node (node (lf 9887797121271134814212) (lf 140754603065534) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168319113) (lf 16644087928) (lf 101716168319113) (lf 101716168319113)) (lf 69823350956079) (lf 1135028616763637916)) (node (node (lf 99516339626131) (lf 3522847) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 92369177608216) (lf 4228243495) (lf 4228243495)) (lf 55531042021443) (lf 1062977070778040484)) (node (node (lf 6241361947) (lf 3195205) (lf 6241361947) (lf 6241361947)) (node (lf 11363464594523139899412) (lf 14630568026) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241787981) (lf 68727060930637)) (node (node (lf 11208532131) (lf 3441009) (lf 11208532131) (lf 11208532131)) (lf 11584834534455804051482) (lf 12544200348022960848916) (lf 62129856716849)))) (node (node (node (node (lf 286727) (lf 9445818463007429755056) (lf 286727) (lf 286727)) (node (lf 88255274414894044026257412) (lf 3375485) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738222026797) (lf 51133398278219)) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 96218878664867) (lf 14630469639) (lf 96218878664867) (lf 96218878664867)) (lf 17114325167) (lf 6376103969)) (node (node (lf 1302679) (lf 3457321) (lf 1302679) (lf 1302679)) (node (lf 62125695672361) (lf 128654135607336) (lf 62125695672361) (lf 62125695672361)) (lf 13893165251) (lf 16175145129)) (node (node (lf 2214846491) (lf 3277139) (lf 2214846491) (lf 2214846491)) (node (lf 104465551376534) (lf 139653681234026) (lf 104465551376534) (lf 104465551376534)) (lf 6376005711) (lf 139104396091597))) (node (node (node (lf 1089541) (lf 2072701) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1089543) (lf 1368103) (lf 1368103)) (lf 95509714830349899919622172) (lf 999920078253801626)) (node (node (lf 1712273) (lf 3227913) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 10200743953) (lf 4094009387) (lf 4094009387)) (lf 106115557105825) (lf 6913024035)) (node (node (lf 828750302635262088) (lf 3375413) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 7084346957107568115856) (lf 105565599039546) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829040083011) (lf 131407546245347)) (node (node (lf 12819095703) (lf 3473761) (lf 12819095703) (lf 12819095703)) (lf 16711622837) (lf 16040714439) (lf 62129856897103))) (node (node (node (lf 1630343) (lf 2089087) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 14228168788) (lf 26940786647049) (lf 26940786647049)) (lf 139100905971885) (lf 8389369885)) (node (node (lf 15944596496403) (lf 3277077) (lf 15944596496403) (lf 15944596496403)) (node (lf 12684992677) (lf 835601) (lf 12684992677) (lf 12684992677)) (lf 5570650179) (lf 1603340847750348836)) (node (node (lf 102815008776339) (lf 3277119) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466531) (lf 136352327729216) (lf 1466531) (lf 1466531)) (lf 129207314800843) (lf 62129722712165)) (node (node (lf 864779649745649808) (lf 3359083) (lf 864779649745649808) (lf 864779649745649808)) (lf 136901614182553) (lf 6107586579) (lf 140203907735727))) (node (node (node (lf 1417349) (lf 141304359002361) (lf 1417349) (lf 1417349)) (node (lf 128105521160329) (lf 17046741118) (lf 128105521160329) (lf 128105521160329)) (lf 11732417495893935505438) (lf 8523604059)) (node (node (lf 117108525703317) (lf 3359011) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 116558433779736) (lf 11879702695) (lf 11879702695)) (lf 13758931139) (lf 61029808365607)) (node (node (lf 4093878293) (lf 3211591) (lf 4093878293) (lf 4093878293)) (node (lf 103916265447573) (lf 138553095848026) (lf 103916265447573) (lf 103916265447573)) (lf 7315628109) (lf 110016382146554406048989228)) (node (node (lf 11476983971) (lf 3359091) (lf 11476983971) (lf 11476983971)) (lf 105016045559987) (lf 14295793812) (lf 1657386792661942320)))) (node (node (node (node (lf 548899) (lf 203416228479026) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 3473789) (lf 99517413499043) (lf 99517413499043)) (lf 33539064504349) (lf 50033349713947)) (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 835591) (lf 129204227498147) (lf 129204227498147)) (lf 35738356260913) (lf 761937)) (node (node (lf 2214797333) (lf 3244331) (lf 2214797333) (lf 2214797333)) (node (lf 91882494582086001678942224) (lf 139649252048936) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15638077639) (lf 61030211084363)) (node (node (lf 4228112411) (lf 3424597) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023605) (lf 138555109113976) (lf 66524816023605) (lf 66524816023605)) (lf 7449731147) (lf 9298240007368016167116))) (node (node (node (lf 565253) (lf 208915598639164) (lf 565253) (lf 565253)) (node (lf 10846892702916925472774) (lf 1187973) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 106115557187741) (lf 6241869909)) (node (node (lf 5570207763) (lf 3260685) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 12080021521) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595545776) (lf 15772459235)) (node (node (lf 32437539397651) (lf 3506485) (lf 32437539397651) (lf 32437539397651)) (node (lf 1466419) (lf 12483084346) (lf 1466419) (lf 1466419)) (lf 58829979639883) (lf 130307900334251)) (node (node (lf 35736342749213) (lf 3309923) (lf 35736342749213) (lf 35736342749213)) (lf 12416524441) (lf 62127843434573) (lf 69826438324327))) (node (node (node (lf 6198790635083801870468) (lf 210015244501054) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724715757726105608) (lf 15301910628) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9298023808194401697948) (lf 121510733455565)) (node (node (lf 29139004497941) (lf 3490073) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 16107044881) (lf 1433647) (lf 1433647)) (lf 13624713411) (lf 130307497681093)) (node (node (lf 837756402579759250) (lf 3375425) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 125358553464916) (lf 1482805) (lf 1482805)) (lf 1053962173398221003) (lf 68726792478821)) (node (node (lf 2885984291) (lf 3178861) (lf 2885984291) (lf 2885984291)) (lf 34638710399019) (lf 5704933397) (lf 1144046262788374702))) (node (node (node (lf 918828892453732484) (lf 141304358969537) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 10200743943) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691405471) (lf 69825364451407)) (node (node (lf 7822122132367603810436) (lf 3195173) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 128653061865496) (lf 12819226795) (lf 12819226795)) (lf 125907840311491) (lf 13208364209366475784230)) (node (node (lf 10805813403) (lf 3195211) (lf 10805813403) (lf 10805813403)) (node (lf 828761849185206420) (lf 131956697071716) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832738507) (lf 132507057873125)) (node (node (lf 15235113123) (lf 3506547) (lf 15235113123) (lf 15235113123)) (lf 103916399648923) (lf 1818822) (lf 132507192074417)))) (node (node (node (node (lf 1597573) (lf 25233924152) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 3383707) (lf 125905692598437) (lf 125905692598437)) (lf 35738221977645) (lf 12765561280206010400794)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 16107044871) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238511067168) (lf 1585318752055590944)) (node (node (lf 84122774184073) (lf 3522861) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849709) (lf 119858847760436) (lf 132503030849709) (lf 132503030849709)) (lf 127557309087940) (lf 59930564976683)) (node (node (lf 86441664369572614550798358) (lf 3391835) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35737953443865) (lf 14027448523) (lf 9298226494919463764140))) (node (node (node (lf 1613957) (lf 141304224653501) (lf 1613957) (lf 1613957)) (node (lf 11745435815) (lf 11275378728) (lf 11745435815) (lf 11745435815)) (lf 139100906021045) (lf 51133398294605)) (node (node (lf 10134659219) (lf 3211535) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307651620) (lf 12885426193) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9445602263833815416992) (lf 15772442787)) (node (node (lf 50031738707987) (lf 3227961) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840803) (lf 138550948364346) (lf 3959840803) (lf 3959840803)) (lf 113813212455107) (lf 131407411765419)) (node (node (lf 4362346527) (lf 3424613) (lf 4362346527) (lf 4362346527)) (lf 106115288703129) (lf 14027448525) (lf 69826438324271))) (node (node (node (lf 368645) (lf 141304358887615) (lf 368645) (lf 368645)) (node (lf 128104447402149) (lf 15704563818) (lf 128104447402149) (lf 128104447402149)) (lf 1564735) (lf 139103053766813)) (node (node (lf 83418980732527781374738436) (lf 3277083) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 16912449553) (lf 7449485359) (lf 7449485359)) (lf 15235375299) (lf 130307766132901)) (node (node (lf 1286173) (lf 3522881) (lf 1286173) (lf 1286173)) (node (lf 29140480991253) (lf 136353669906516) (lf 29140480991253) (lf 29140480991253)) (lf 5167996997) (lf 68726792478765)) (node (node (lf 6644097059) (lf 3162479) (lf 6644097059) (lf 6644097059)) (lf 34638576115755) (lf 6241820741) (lf 1144045712696787118))) (node (node (node (lf 253959) (lf 141304224686273) (lf 253959) (lf 253959)) (node (lf 32438613270563) (lf 12080021511) (lf 32438613270563) (lf 32438613270563)) (lf 17114341567) (lf 14967070879)) (node (node (lf 1252017190627065862) (lf 3162407) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 16040583343) (lf 139648178307096) (lf 16040583343) (lf 16040583343)) (lf 15369674949) (lf 136905372803301)) (node (node (lf 10805813397) (lf 3342667) (lf 10805813397) (lf 10805813397)) (node (lf 12416606359) (lf 15704342630) (lf 12416606359) (lf 12416606359)) (lf 15906513101) (lf 139104127639781)) (node (node (lf 55528088969251) (lf 3408249) (lf 55528088969251) (lf 55528088969251)) (lf 105015911211163) (lf 14899789974) (lf 141303419347153))))) (node (node (node (node (node (lf 286725) (lf 8892402629997261095088) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 3539321) (lf 55528894341157) (lf 55528894341157)) (lf 855786745484361882) (lf 189124053729304)) (node (node (lf 9961593105864873607174) (lf 1157564758855909568) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994520702001000833058) (lf 12886007872) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 17114325179) (lf 1144036915530023070)) (node (node (lf 1253527) (lf 3375401) (lf 1253527) (lf 1253527)) (node (lf 62125695688745) (lf 119858042454056) (lf 62125695688745) (lf 62125695688745)) (lf 1468216364241534982) (lf 15638241449)) (node (node (lf 14832607389) (lf 3162451) (lf 14832607389) (lf 14832607389)) (node (lf 104465954128022) (lf 131957099724906) (lf 104465954128022) (lf 104465954128022)) (lf 1695823) (lf 139104396091621))) (node (node (node (lf 1597587) (lf 16712007864) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 3539327) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570810925) (lf 122610245001371)) (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 16912539772) (lf 1417261) (lf 1417261)) (lf 141300197744825) (lf 6778806307)) (node (node (lf 828750302635278484) (lf 3309873) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 132503030833321) (lf 136351522422836) (lf 132503030833321) (lf 132503030833321)) (lf 127557309071496) (lf 13355938164705535279146)) (node (node (lf 10671579287) (lf 3375457) (lf 10671579287) (lf 10671579287)) (lf 12953526453) (lf 14966972619) (lf 62129856929871))) (node (node (node (lf 1122439) (lf 140754468700348) (lf 1122439) (lf 1122439)) (node (lf 31338833174565) (lf 12885426181) (lf 31338833174565) (lf 31338833174565)) (lf 139101174472885) (lf 8389369941)) (node (node (lf 12013756563) (lf 3178773) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 14630920282) (lf 11879686309) (lf 11879686309)) (lf 6644342851) (lf 1603340847750594628)) (node (node (lf 102814874558611) (lf 3277117) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170915) (lf 12885737536) (lf 12148170915) (lf 12148170915)) (lf 129207314784459) (lf 1062978719843958954)) (node (node (lf 106113677910169) (lf 3424615) (lf 106113677910169) (lf 106113677910169)) (lf 106115288604825) (lf 5704933443) (lf 132507192090831))) (node (node (node (lf 1286289) (lf 140754602934462) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 16912449541) (lf 128105521160357) (lf 128105521160357)) (lf 69823350956063) (lf 1135028616360984732)) (node (node (lf 117108525670547) (lf 3178785) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 98966247473176) (lf 7449468967) (lf 7449468967)) (lf 55531042086981) (lf 1044961022799544484)) (node (node (lf 2214830101) (lf 3227973) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608667668) (lf 128657491050586) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315529805) (lf 68727060930605)) (node (node (lf 11476967587) (lf 3457393) (lf 11476967587) (lf 11476967587)) (lf 11584834534455803985946) (lf 121510330671253) (lf 1657386792662171728)))) (node (node (node (node (lf 548871) (lf 811091) (lf 548871) (lf 548871)) (node (lf 95119098552483) (lf 3391869) (lf 95119098552483) (lf 95119098552483)) (lf 35738222026781) (lf 51133398278171)) (node (node (lf 1302663) (lf 3195139) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 14630838362) (lf 102816082665643) (lf 102816082665643)) (lf 17114325151) (lf 778321)) (node (node (lf 1253401) (lf 3522857) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 131952670539816) (lf 62126769446957) (lf 62126769446957)) (lf 14027382981) (lf 16712016041)) (node (node (lf 4228128799) (lf 3342675) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 136355548954736) (lf 1515577) (lf 1515577)) (lf 7449747535) (lf 139104396091565))) (node (node (node (lf 73733) (lf 68726792364093) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 139269) (lf 56627600613411) (lf 56627600613411)) (lf 95509714816837451367415836) (lf 120960977551514)) (node (node (lf 1204243) (lf 3178765) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 10201735192) (lf 7315234859) (lf 7315234859)) (lf 141300197728417) (lf 7181459523)) (node (node (lf 1269787) (lf 3391797) (lf 1269787) (lf 1269787)) (node (lf 8855234388183685070992) (lf 116560715481146) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979623499) (lf 131407546245323)) (node (node (lf 14966579351) (lf 3490145) (lf 14966579351) (lf 14966579351)) (lf 12953526441) (lf 16040845519) (lf 62129856897071))) (node (node (node (lf 1122313) (lf 69826438225983) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 14630469637) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 139100905971869) (lf 68725718556749)) (node (node (lf 29138736029715) (lf 3293461) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 1187942) (lf 15906218149) (lf 15906218149)) (lf 6644392003) (lf 130307766132963)) (node (node (lf 120407194820755) (lf 3309887) (lf 120407194820755) (lf 120407194820755)) (node (lf 1466515) (lf 138551351017536) (lf 1466515) (lf 1466515)) (lf 129207314768067) (lf 68727060930667)) (node (node (lf 864779649745617040) (lf 3391851) (lf 864779649745617040) (lf 864779649745617040)) (lf 9150449853405299277976) (lf 12470404363979179180050) (lf 140203773485263))) (node (node (node (lf 1417373) (lf 141304359002353) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 139271) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11732696719070832476190) (lf 6376087583)) (node (node (lf 117110136316053) (lf 3457315) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 119856968712216) (lf 12819243183) (lf 12819243183)) (lf 14295802051) (lf 56631493189671)) (node (node (lf 6241361941) (lf 3227975) (lf 6241361941) (lf 6241361941)) (node (lf 103915996881045) (lf 139652607492186) (lf 103915996881045) (lf 103915996881045)) (lf 100344827939109294114947140) (lf 110016824881924623630434348)) (node (node (lf 12013854883) (lf 3391859) (lf 12013854883) (lf 12013854883)) (lf 105016045559979) (lf 120960574849172) (lf 1657386792527724592)))) (node (node (node (node (lf 9518817198302440767492) (lf 1859763) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 3506557) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860085) (lf 12765570287955625001034)) (node (node (lf 1695903) (lf 3260675) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 1106022) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568176) (lf 761889)) (node (node (lf 1677893641) (lf 3260715) (lf 1677893641) (lf 1677893641)) (node (lf 91882494649641645491191824) (lf 102266661453876) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 15637995657) (lf 61030211084331)) (node (node (lf 6375596059) (lf 3178841) (lf 6375596059) (lf 6375596059)) (node (lf 31339638497305) (lf 139654620758136) (lf 31339638497305) (lf 31339638497305)) (lf 6375989319) (lf 9298240007368016167084))) (node (node (node (lf 1122437) (lf 1711436585126035516) (lf 1122437) (lf 1122437)) (node (lf 10847144907794593103878) (lf 10200743941) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 139101174472891) (lf 6241869901)) (node (node (lf 1812127763) (lf 3293453) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 12080783412) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595545760) (lf 15369789635)) (node (node (lf 50029725442067) (lf 3522869) (lf 50029725442067) (lf 50029725442067)) (node (lf 3959857203) (lf 128655343566906) (lf 3959857203) (lf 3959857203)) (lf 58829979607107) (lf 130307900137643)) (node (node (lf 2214846493) (lf 3342691) (lf 2214846493) (lf 2214846493)) (lf 16711622825) (lf 7583965263) (lf 61030076833871))) (node (node (node (lf 237585) (lf 1720444884026638398) (lf 237585) (lf 237585)) (node (lf 10920724719606218145800) (lf 835589) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9298023808194401632412) (lf 139103053766869)) (node (node (lf 46732801155093) (lf 3162395) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 16107315312) (lf 3288719403) (lf 3288719403)) (lf 15235326147) (lf 130307497681061)) (node (node (lf 981871590655615122) (lf 3408193) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339638579221) (lf 14227914836) (lf 31339638579221) (lf 31339638579221)) (lf 1053962173398212802) (lf 59930565189709)) (node (node (lf 6644080675) (lf 3195245) (lf 6644080675) (lf 6644080675)) (lf 34638710399003) (lf 51132995625029) (lf 1080995317913600174))) (node (node (node (lf 253969) (lf 141304358904001) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 10201653272) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200686117051) (lf 69825364451359)) (node (node (lf 7822230220957683957892) (lf 3227941) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 131951596797976) (lf 16040452267) (lf 16040452267)) (lf 125908377182403) (lf 1612345298024710182)) (node (node (lf 10537361557) (lf 3244363) (lf 10537361557) (lf 10537361557)) (node (lf 846776247694688404) (lf 136354743648356) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906480331) (lf 139104396091627)) (node (node (lf 8338730055520019054755) (lf 3539315) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399583387) (lf 1818774) (lf 141303419363537)))) (node (node (node (node (lf 1204359) (lf 141303956185273) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 3408255) (lf 125906229469349) (lf 125906229469349)) (lf 35738221977629) (lf 12765570287405265141786)) (node (node (lf 139273) (lf 3416479) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 16107233392) (lf 129205167022243) (lf 129205167022243)) (lf 11806208974138999439392) (lf 1859683)) (node (node (lf 101715094462613) (lf 3178801) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751783081) (lf 125356405981236) (lf 106114751783081) (lf 106114751783081)) (lf 114362498449544) (lf 61030076801099)) (node (node (lf 10805829787) (lf 3440987) (lf 10805829787) (lf 10805829787)) (lf 66524816023593) (lf 14027448519) (lf 9298240007367613317292))) (node (node (node (lf 73735) (lf 141304224522429) (lf 73735) (lf 73735)) (node (lf 11745419427) (lf 12080021509) (lf 11745419427) (lf 11745419427)) (lf 139100906021037) (lf 68725718605909)) (node (node (lf 10403094675) (lf 3244303) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 12886089792) (lf 11879686315) (lf 11879686315)) (lf 1597507) (lf 1053967672365564066)) (node (node (lf 10404224882845128286226) (lf 3359035) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840787) (lf 139650460008506) (lf 3959840787) (lf 3959840787)) (lf 120410416455883) (lf 129207851638955)) (node (node (lf 2214830105) (lf 3457381) (lf 2214830105) (lf 2214830105)) (lf 136902151184565) (lf 16174948559) (lf 69826438291535))) (node (node (node (lf 368669) (lf 141304358756543) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 16107044869) (lf 128105521160359) (lf 128105521160359)) (lf 35738356244527) (lf 139103053717709)) (node (node (lf 86321931657363) (lf 3490077) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 16912621692) (lf 3154468903) (lf 3154468903)) (lf 1017924579749298371) (lf 128108474179749)) (node (node (lf 2214830107) (lf 3547567) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608782372) (lf 138552693194836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755211) (lf 68727060930661)) (node (node (lf 3422904355) (lf 3285391) (lf 3422904355) (lf 3422904355)) (lf 34638576115739) (lf 6241820693) (lf 1974385))) (node (node (node (lf 647175) (lf 141303956250817) (lf 647175) (lf 647175)) (node (lf 58827831877675) (lf 12080701492) (lf 58827831877675) (lf 58827831877675)) (lf 140200686117039) (lf 140202699612367)) (node (node (lf 10268893331) (lf 3211559) (lf 10268893331) (lf 10268893331)) (node (lf 8781505959783715651750) (lf 98967321215016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125908377247941) (lf 16175145189)) (node (node (lf 12684894365) (lf 3391821) (lf 12684894365) (lf 12684894365)) (node (lf 12819308695) (lf 16107044966) (lf 12819308695) (lf 12819308695)) (lf 14832738501) (lf 130307900350669)) (node (node (lf 55528894275619) (lf 3424633) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844221098) (lf 991317) (lf 141303419347121))))) (node (node (node (node (node (lf 548869) (lf 9445818464107209818288) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 3187075) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1548349) (lf 1794139)) (node (node (lf 1302673) (lf 1157563659344281792) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 14227767303) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866543) (lf 778333)) (node (node (lf 10671546515) (lf 3408169) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446959) (lf 125355600674856) (lf 62126769446959) (lf 62126769446959)) (lf 1630403) (lf 16712081641)) (node (node (lf 8117414157133615939732) (lf 3195219) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101167016493206) (lf 136355146301546) (lf 101167016493206) (lf 101167016493206)) (lf 5436465227) (lf 132507057823949))) (node (node (node (lf 1597603) (lf 140754200363192) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 57349) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723570810909) (lf 122060556427466)) (node (node (lf 1319057) (lf 3178761) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 17046683655) (lf 3288703019) (lf 3288703019)) (lf 141300197744801) (lf 7181492323)) (node (node (lf 828746454143238280) (lf 3195187) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132504104607917) (lf 138550545711156) (lf 132504104607917) (lf 132504104607917)) (lf 1663051) (lf 13355929156955920744490)) (node (node (lf 12819095707) (lf 3408225) (lf 12819095707) (lf 12819095707)) (lf 12416622761) (lf 16040714443) (lf 62129856929839))) (node (node (node (lf 1237127) (lf 139104060407996) (lf 1237127) (lf 1237127)) (node (lf 31339370061863) (lf 12885991488) (lf 31339370061863) (lf 31339370061863)) (lf 139101174472877) (lf 6241820701)) (node (node (lf 801725406134829203) (lf 3195157) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12685025453) (lf 15301640209) (lf 12685025453) (lf 12685025453)) (lf 5033746499) (lf 1603340847750594596)) (node (node (lf 120407060603027) (lf 3309885) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170899) (lf 128655746220096) (lf 12148170899) (lf 12148170899)) (lf 120410416439491) (lf 1071985919098699946)) (node (node (lf 106113677893785) (lf 3457383) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184553) (lf 5704933395) (lf 132507192090799))) (node (node (node (lf 1417361) (lf 1153061708313116862) (lf 1417361) (lf 1417361)) (node (lf 128104447385737) (lf 16912523388) (lf 128104447385737) (lf 128104447385737)) (lf 69823216705583) (lf 1826911)) (node (node (lf 117110136283283) (lf 3211553) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 102264782405656) (lf 7449600047) (lf 7449600047)) (lf 11953868503918561476612) (lf 1062975421309026468)) (node (node (lf 4093911069) (lf 3342661) (lf 4093911069) (lf 4093911069)) (node (lf 99517816152213) (lf 131956025983066) (lf 99517816152213) (lf 99517816152213)) (lf 6241755205) (lf 68726792429645)) (node (node (lf 12013838499) (lf 3482023) (lf 12013838499) (lf 12013838499)) (lf 11584825526706189451290) (lf 14765695172) (lf 1657386792662171696)))) (node (node (node (node (lf 286739) (lf 811059) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 3416479) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311931) (lf 51133398212635)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 15301640199) (lf 129204361732267) (lf 129204361732267)) (lf 9371810785588751483038) (lf 778273)) (node (node (lf 2214797335) (lf 3162411) (lf 2214797335) (lf 2214797335)) (node (lf 62126769446953) (lf 136350717116456) (lf 62126769446953) (lf 62126769446953)) (lf 15637995717) (lf 1117024664621449384)) (node (node (lf 6375612447) (lf 3375445) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542185) (lf 138554572243056) (lf 35737953542185) (lf 35737953542185)) (lf 5302214727) (lf 139104127590605))) (node (node (node (lf 172037) (lf 208915598770268) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 1187845) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187765) (lf 122060489179290)) (node (node (lf 1812111379) (lf 3195149) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 11274616849) (lf 3288703013) (lf 3288703013)) (lf 141300197695649) (lf 7181459491)) (node (node (lf 32437673631771) (lf 3424565) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827497287824) (lf 119859250413626) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 50033081278531) (lf 131407546245291)) (node (node (lf 14966841503) (lf 3514795) (lf 14966841503) (lf 14966841503)) (lf 12953526425) (lf 8781650092566125297862) (lf 69826572574799))) (node (node (node (lf 9739988966106397196292) (lf 210015244632158) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10920724719606218145828) (lf 14630821978) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 7084401006900703232156) (lf 68725718556701)) (node (node (lf 46731190509587) (lf 3227927) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906349229) (lf 15704342545) (lf 15906349229) (lf 15906349229)) (lf 97322144410151951708749891) (lf 128108474425541)) (node (node (lf 120409073901723) (lf 3326271) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824099) (lf 139650862661696) (lf 12550824099) (lf 12550824099)) (lf 981897982156300482) (lf 62129722712141)) (node (node (lf 1335331) (lf 3441003) (lf 1335331) (lf 1335331)) (lf 1531963) (lf 1744981) (lf 140203773485231))) (node (node (node (lf 1679517) (lf 141304359002305) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 1187847) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12953575611) (lf 8523604047)) (node (node (lf 117110136348821) (lf 3522851) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 125354526933016) (lf 16040468655) (lf 16040468655)) (lf 15369543875) (lf 1612349146651181126)) (node (node (lf 6241624093) (lf 3342663) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163571364) (lf 15301656676) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027432139) (lf 110016824868412175078228012)) (node (node (lf 15235080355) (lf 3424627) (lf 15235080355) (lf 15235080355)) (lf 105016045559963) (lf 120960574849172) (lf 132507192107241)))) (node (node (node (node (lf 1204357) (lf 1851570) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 3539325) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860077) (lf 12765570287955625000986)) (node (node (lf 1695919) (lf 3293443) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 15704342535) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779568160) (lf 6241787937)) (node (node (lf 3825410069) (lf 3309867) (lf 3825410069) (lf 3825410069)) (node (lf 97318524526761) (lf 105565196386356) (lf 97318524526761) (lf 97318524526761)) (lf 15638077637) (lf 59930565173323)) (node (node (lf 4228112407) (lf 3277145) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119913) (lf 139654889193596) (lf 66524279119913) (lf 66524279119913)) (lf 7449731143) (lf 8855504637150434525356))) (node (node (node (lf 1220741) (lf 1711436585126035516) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 10201636888) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665325) (lf 8389369947)) (node (node (lf 3422773267) (lf 3326221) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 12482723857) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595480224) (lf 15369789603)) (node (node (lf 50031738724379) (lf 3178809) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187619) (lf 131953878499386) (lf 3557187619) (lf 3557187619)) (lf 12175256455500821782594) (lf 131407411962059)) (node (node (lf 35736342749209) (lf 3375461) (lf 35736342749209) (lf 35736342749209)) (lf 16711622809) (lf 7583965261) (lf 61030076833839))) (node (node (node (lf 368657) (lf 1720444884026638398) (lf 368657) (lf 368657)) (node (lf 10920724719606218129416) (lf 1089638) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9298010295745849426076) (lf 121510733455517)) (node (node (lf 46732801187861) (lf 3195163) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 16643981329) (lf 3288719399) (lf 3288719399)) (lf 13624729795) (lf 125909316706469)) (node (node (lf 981886983952629915) (lf 3440961) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538661834789) (lf 128657088397396) (lf 33538661834789) (lf 33538661834789)) (lf 1679437) (lf 59930565189677)) (node (node (lf 2886000675) (lf 3309933) (lf 2886000675) (lf 2886000675)) (lf 33539064487963) (lf 51132995624981) (lf 9372026984762365821102))) (node (node (node (lf 385041) (lf 141304224751857) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 11274616839) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12953575599) (lf 14967070927)) (node (node (lf 7822230220957885309060) (lf 3309861) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 136349643374616) (lf 12819226791) (lf 12819226791)) (lf 14295867589) (lf 1612349146650951718)) (node (node (lf 12684861595) (lf 3260747) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432133) (lf 132507057873101)) (node (node (lf 1351717) (lf 3252619) (lf 1351717) (lf 1351717)) (lf 105015911276715) (lf 1622166) (lf 141303419347177)))) (node (node (node (node (lf 1335431) (lf 17181909224) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 3441023) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311925) (lf 122610379350219)) (node (node (lf 270353) (lf 3449251) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 16643981319) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421881) (lf 6913040483)) (node (node (lf 101715094446217) (lf 3211569) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030849705) (lf 12080431156) (lf 132503030849705) (lf 132503030849705)) (lf 1044949476048404616) (lf 61030076801067)) (node (node (lf 10805829783) (lf 3490139) (lf 10805829783) (lf 10805829783)) (lf 66524816023577) (lf 14966989007) (lf 1957999))) (node (node (node (lf 188423) (lf 139104127525053) (lf 188423) (lf 188423)) (node (lf 783718705347707014) (lf 12080685108) (lf 783718705347707014) (lf 783718705347707014)) (lf 139100906021021) (lf 68725718605901)) (node (node (lf 12013707411) (lf 3260687) (lf 12013707411) (lf 12013707411)) (node (lf 11611234469) (lf 14227767313) (lf 11611234469) (lf 11611234469)) (lf 4765294659) (lf 1876069)) (node (node (lf 10404368998033204142098) (lf 3391803) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11289668610479358230546) (lf 116561118134336) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 129206509478091) (lf 1071986469458690250)) (node (node (lf 4362346525) (lf 3539301) (lf 4362346525) (lf 4362346525)) (lf 101716973658265) (lf 16174948557) (lf 69826438291503))) (node (node (node (lf 630813) (lf 140203773386943) (lf 630813) (lf 630813)) (node (lf 97318121808009) (lf 16107217008) (lf 97318121808009) (lf 97318121808009)) (lf 35738356244511) (lf 139103053717661)) (node (node (lf 99516071190675) (lf 3522845) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 17046683665) (lf 4228243499) (lf 4228243499)) (lf 1613893) (lf 130307497435301)) (node (node (lf 1946378261) (lf 3490115) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608782356) (lf 139652204838996) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497035) (lf 62129722662989)) (node (node (lf 6644129827) (lf 3375473) (lf 6644129827) (lf 6644129827)) (lf 34638576050203) (lf 5704818709) (lf 62129856946257))) (node (node (node (lf 385055) (lf 1157564759124410608) (lf 385055) (lf 385055)) (node (lf 58827026554915) (lf 12482723847) (lf 58827026554915) (lf 58827026554915)) (lf 140200686117023) (lf 140202699612319)) (node (node (lf 10268893331) (lf 3227943) (lf 10268893331) (lf 10268893331)) (node (lf 1450033) (lf 102265856147496) (lf 1450033) (lf 1450033)) (lf 8412670172895966150788) (lf 132506789388457)) (node (node (lf 14832378013) (lf 3178833) (lf 14832378013) (lf 14832378013)) (node (lf 12819259543) (lf 16643981414) (lf 12819259543) (lf 12819259543)) (lf 15906480325) (lf 130307900350637)) (node (node (lf 29140078370853) (lf 3449251) (lf 29140078370853) (lf 29140078370853)) (lf 855787295844221082) (lf 696345) (lf 141303419314353))))) (node (node (node (node (node (lf 155655) (lf 9445818464106941382832) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 3219847) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738222026805) (lf 52233044189259)) (node (node (lf 1433745) (lf 3162371) (lf 1433745) (lf 1433745)) (node (lf 10994736881380318609451) (lf 14228185172) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200551866527) (lf 6376104017)) (node (node (lf 1237139) (lf 3424553) (lf 1237139) (lf 1237139)) (node (lf 35737416605737) (lf 11275124776) (lf 35737416605737) (lf 35737416605737)) (lf 1695943) (lf 136905372803241)) (node (node (lf 1302559) (lf 3227987) (lf 1302559) (lf 1302559)) (node (lf 104465954029718) (lf 138554169589866) (lf 104465954029718) (lf 104465954029718)) (lf 5436465223) (lf 132507057823917))) (node (node (node (lf 873787397950718084) (lf 140754200363192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113757855876) (lf 1105925) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 95507501207548606221221916) (lf 122060556427418)) (node (node (lf 1450129) (lf 3211529) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 17046757502) (lf 3020251173) (lf 3020251173)) (lf 141300197728441) (lf 6913024067)) (node (node (lf 828750302635278472) (lf 3277107) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132504104607913) (lf 139650057355316) (lf 132504104607913) (lf 132504104607913)) (lf 43435877294147) (lf 13355938164155175485482)) (node (node (lf 14966579355) (lf 3440993) (lf 14966579355) (lf 14966579355)) (lf 12416622745) (lf 14966972615) (lf 69826572574823))) (node (node (node (lf 1368199) (lf 1153060608667254972) (lf 1368199) (lf 1368199)) (node (lf 31339370061861) (lf 14227767301) (lf 31339370061861) (lf 31339370061861)) (lf 139101174472861) (lf 8389369933)) (node (node (lf 1220629) (lf 3227925) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 15302008932) (lf 15906250925) (lf 15906250925)) (lf 5570617411) (lf 1603336999258325028)) (node (node (lf 120409073885339) (lf 3162431) (lf 120409073885339) (lf 120409073885339)) (node (lf 1532083) (lf 131954281152576) (lf 1532083) (lf 1532083)) (lf 129206509461699) (lf 1941613)) (node (node (lf 725166411895472272) (lf 3539303) (lf 725166411895472272) (lf 725166411895472272)) (lf 136902151184537) (lf 6107586627) (lf 140203907735759))) (node (node (node (lf 1679505) (lf 140203706269886) (lf 1679505) (lf 1679505)) (node (lf 128104984289417) (lf 17046683653) (lf 128104984289417) (lf 128104984289417)) (lf 69823216705567) (lf 6376087631)) (node (node (lf 99516339658901) (lf 3277089) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 105563317338136) (lf 11879702699) (lf 11879702699)) (lf 11953940561512599404548) (lf 1062977070777794724)) (node (node (lf 6241394717) (lf 3162439) (lf 6241394717) (lf 6241394717)) (node (lf 103916265447589) (lf 136354072559706) (lf 103916265447589) (lf 103916265447589)) (lf 7315497029) (lf 68726792429613)) (node (node (lf 15235063971) (lf 3539313) (lf 15235063971) (lf 15235063971)) (lf 11584834533905444192282) (lf 14765695124) (lf 13577312605488510795824)))) (node (node (node (node (lf 548883) (lf 679987) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 3441021) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504365) (lf 52232909840411)) (node (node (lf 1695879) (lf 3227907) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 15301927012) (lf 102815948431523) (lf 102815948431523)) (lf 1581121) (lf 6376005665)) (node (node (lf 3825410071) (lf 3195179) (lf 3825410071) (lf 3825410071)) (node (lf 91880723694654925561987088) (lf 138549740404776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 13356277897) (lf 1925227)) (node (node (lf 2080595991) (lf 3391829) (lf 2080595991) (lf 2080595991)) (node (lf 35737953542169) (lf 139654083887216) (lf 35737953542169) (lf 35737953542169)) (lf 6375989323) (lf 139104127590573))) (node (node (node (lf 303109) (lf 208915598770236) (lf 303109) (lf 303109)) (node (lf 56628003266595) (lf 1089553) (lf 56628003266595) (lf 56628003266595)) (lf 106115557187757) (lf 1810525)) (node (node (lf 3422724115) (lf 3244301) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 11275477032) (lf 4094042157) (lf 4094042157)) (lf 7121298999747529801888) (lf 106993846205060452603936802)) (node (node (lf 50029859676187) (lf 3473717) (lf 50029859676187) (lf 50029859676187)) (node (lf 8855301943827363070096) (lf 125356808634426) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 58829174300739) (lf 130307900334283)) (node (node (lf 1318945) (lf 3195235) (lf 1318945) (lf 1318945)) (lf 16711688377) (lf 1712209) (lf 69826572574767))) (node (node (node (lf 11342651529) (lf 210015244632126) (lf 11342651529) (lf 11342651529)) (node (lf 10920688686960707141640) (lf 15301640197) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 9298023808194401697964) (lf 105181121517887267174711324)) (node (node (lf 46732801122323) (lf 3424537) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 15704662122) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13356277955) (lf 128108474425509)) (node (node (lf 120409073868947) (lf 3350935) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824083) (lf 119860995244116) (lf 12550824083) (lf 12550824083)) (lf 1053955576194228418) (lf 62129722712109)) (node (node (lf 2617548835) (lf 3457387) (lf 2617548835) (lf 2617548835)) (lf 34638710399027) (lf 5704933445) (lf 1144046262788374734))) (node (node (node (lf 1679533) (lf 141304358969585) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 1187975) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405487) (lf 8523603999)) (node (node (lf 6641530511650192507012) (lf 3178789) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 10201382936) (lf 11745452199) (lf 11745452199)) (lf 117111747289283) (lf 1612349146651181094)) (node (node (lf 85837127663781805736280084) (lf 3162443) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 846777897163571348) (lf 128658162139236) (lf 846777897163571348) (lf 846777897163571348)) (lf 13758980293) (lf 110016824881924623227781164)) (node (node (lf 12013887651) (lf 3473779) (lf 12013887651) (lf 12013887651)) (lf 103916399648939) (lf 14966907031) (lf 141303419363561)))) (node (node (node (node (lf 1335429) (lf 2039929) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 3359103) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860061) (lf 12765570287955624935450)) (node (node (lf 927837191354318982) (lf 3326211) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 15704580202) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238779502624) (lf 663585)) (node (node (lf 84626873552489231146975240) (lf 3457325) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751783085) (lf 116560312827956) (lf 106114751783085) (lf 106114751783085)) (lf 15637979273) (lf 59930565173291)) (node (node (lf 6375858207) (lf 3359067) (lf 6375858207) (lf 6375858207)) (lf 66524279119897) (lf 7449862223) (lf 9298240007368015970476))) (node (node (node (lf 1351813) (lf 141304224653533) (lf 1351813) (lf 1351813)) (node (lf 11342766243) (lf 11274616837) (lf 11342766243) (lf 11342766243)) (lf 103916399665309) (lf 6241869853)) (node (node (lf 5570256915) (lf 3162383) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 12483436602) (lf 7315365933) (lf 7315365933)) (lf 9445602264933327044768) (lf 15772442819)) (node (node (lf 50031738740763) (lf 3211577) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187603) (lf 136351925076026) (lf 3557187603) (lf 3557187603)) (lf 12175328513094859710530) (lf 131407411962027)) (node (node (lf 2214846489) (lf 3391845) (lf 2214846489) (lf 2214846489)) (lf 106115288703145) (lf 12396716465226540220432) (lf 69826438324303))) (node (node (node (lf 630801) (lf 141304358887647) (lf 630801) (lf 630801)) (node (lf 97318121824421) (lf 15704342533) (lf 97318121824421) (lf 97318121824421)) (lf 9298023808193998979228) (lf 139103053766861)) (node (node (lf 83417800140907063963435012) (lf 3244315) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 16644186232) (lf 4228259887) (lf 4228259887)) (lf 15235342531) (lf 130307766132933)) (node (node (lf 981886983818403986) (lf 3473729) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33538661834773) (lf 131955623329876) (lf 33538661834773) (lf 33538661834773)) (lf 5436448843) (lf 68726792478797)) (node (node (lf 3422871587) (lf 3342701) (lf 3422871587) (lf 3422871587)) (lf 33539064422427) (lf 46734814781461) (lf 1144046262788145326))) (node (node (node (lf 647185) (lf 141304224751809) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 11275395112) (lf 1400875) (lf 1400875)) (lf 12953575583) (lf 17114587355)) (node (node (lf 1237015) (lf 3326245) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 138548666662936) (lf 16040452263) (lf 16040452263)) (lf 15369609413) (lf 13208364209366475784230)) (node (node (lf 14832345243) (lf 3293515) (lf 14832345243) (lf 14832345243)) (node (lf 12416606375) (lf 139653278580836) (lf 12416606375) (lf 12416606375)) (lf 14832771277) (lf 132507057873069)) (node (node (lf 29139809902627) (lf 3375481) (lf 29139809902627) (lf 29139809902627)) (lf 105015911276699) (lf 14899789974) (lf 132507057856689)))) (node (node (node (node (lf 1597575) (lf 140754200363192) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 3473791) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723839311917) (lf 122610379350171)) (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 16644104312) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421873) (lf 7181475939)) (node (node (lf 6789122479188201341064) (lf 3244337) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607919) (lf 128654940913716) (lf 132504104607919) (lf 132504104607919)) (lf 127556637982856) (lf 13355938164705535475786)) (node (node (lf 12819112095) (lf 3342685) (lf 12819112095) (lf 12819112095)) (lf 66524279021593) (lf 16040730831) (lf 62129856929895))) (node (node (node (lf 319495) (lf 140754468831452) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 12482723845) (lf 1384489) (lf 1384489)) (lf 106115557138605) (lf 68725718605853)) (node (node (lf 10403111059) (lf 3293455) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 14228267092) (lf 12684992683) (lf 12684992683)) (lf 5033730115) (lf 59930162520101)) (node (node (lf 102815008792731) (lf 3440955) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482931) (lf 119859653066816) (lf 1482931) (lf 1482931)) (lf 120410282221763) (lf 1071986469458690218)) (node (node (lf 4362346521) (lf 3359079) (lf 4362346521) (lf 4362346521)) (lf 136901614280873) (lf 1080978823360118928) (lf 110621361578709332567638062))) (node (node (node (lf 630829) (lf 140754603065566) (lf 630829) (lf 630829)) (node (lf 128104984289445) (lf 16643981317) (lf 128104984289445) (lf 128104984289445)) (lf 69823350956091) (lf 995415378645057692)) (node (node (lf 117108257235091) (lf 3490079) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 17046839422) (lf 7449468971) (lf 7449468971)) (lf 55530505150531) (lf 1062977070778040516)) (node (node (lf 4093878299) (lf 3178821) (lf 4093878299) (lf 4093878299)) (node (lf 11363446580124630417428) (lf 125358956118106) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448837) (lf 62129722662957)) (node (node (lf 87650737709102135901454371) (lf 3408241) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11584834534455804051498) (lf 51132995510293) (lf 62129856946225))) (node (node (node (lf 647199) (lf 1157564759124410560) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 12483354682) (lf 58827831894059) (lf 58827831894059)) (lf 12819325103) (lf 17114587343)) (node (node (lf 10671562903) (lf 3309863) (lf 10671562903) (lf 10671562903)) (node (lf 26941189365801) (lf 105564391079976) (lf 26941189365801) (lf 26941189365801)) (lf 1630279) (lf 16712016101)) (node (node (lf 12684861589) (lf 3211601) (lf 12684861589) (lf 12684861589)) (node (lf 12013854871) (lf 16912449638) (lf 12013854871) (lf 12013854871)) (lf 15906611405) (lf 139104127639757)) (node (node (lf 55528357437477) (lf 3473785) (lf 55528357437477) (lf 55528357437477)) (lf 855787295844155546) (lf 8120868889) (lf 9445818464107210014928))))))
set_option maxRecDepth 524288 in
private def p2463485 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e24697cbd900e234b622388429a5720fc420844517b134a60ce81a909692f6632c8bd89a4f1f1c2dd88069a4b11e44314d2388860dba484c909113e34864ff88189a3f0c9c2584d1d83c20db268dc2370709344e28385f69257344c4954d1989f217b268bca570ea2293a68ac2c900e1344e44d8d1193f22062687c843108219645db4d0d87822082685c38b10413426682882c9a0f0e2c4114d0598a62822681c6ff1879340660c89b499ff020c2348949917a276c4a44cfd84521bd267dc21b0dfa1b8267ac6b1102933c610d86fd0d621dc43704cc98b123322658c31b095d23061a0842d06d9226604188991181317e44d869d18bd329620983e09933204c39f4c8d829e18b261eca5319da293a61dc3a91045242e33288508003000465148918f0a01c2248c4431085043e450890a8003043c07b8001148630cc438887b14ce296c2fa85070be6294c33287a7109a285c4518903075e30f4411822919190006087800119b1092e3dd884c832b27f4483410d98a626d2000c10f021a03dc017802d0002289464c8459032a320c07c8a3b119a224445d824b14ce3294531841d06c617cc4968677113a292c5078c48849711646418a3b14562894230845f010628fc2c1834718760e0c11483b3146e092c4518a1719ea21343dd8a52849700bc016802b120624a4125849106c53266017802d1932299c6588ca5190633c45314c9999f2326451b4cef835a0bd42464c9999de28ec017802b19320ccc2fa85070be628fc61d866510a2285c451890319d133e61d98cf78e16208a677cc23045200bc0158cef146e094448188a3142e214467ac6650be533ce672883099e328ec20e849519960d8a64cc02f005a17cc3328c9899df00c40178c5b0e0e1c0452d8a4f14a61e9c34e884f142e228c4da86c699db00c40178c4699d713e436f4ce98452094265fc789197d339e23c8c6899cb2e9c4964ce38f4e338634e86ec99bf1a743794cdd8d3a1e9c3774c9188da324266dc34709060ff266cc031005e00ac410881d07660ebc38286ff146e290c52d8a53149e0c3434e82550d8e335e660890499ab141c2fa4cd3909a314c4d14cd185ea025a667c6f9103933361d48820999733144a94cc98b162132646c02f00561c2c6464cc787762082631cc6310313316506892a998732bc4264cc1941a26da65fc78b00e123464d688d098ab20643d38c54997b30ac4274cbb995e214265cc705103932de3d886f6996b13d42f24cb3913a27ea469ca0511a532c642d85f2995f285c45189f7103132b64fd89fd12a932ae4aa8ca9913a27ec40c4ca78e16316a652c8691947180452f4ca190a2165c4274c9f810604f445c88d5940e235264ec34708660ff264dc75b182932661af8c979252228c50b8850992b110c1d184b2992710e41fe4c91868e0e0a647c36b0dc932361288a369917285c45189dd0fc9322610d8c878e061b82642c4fb00e1320e19f83a907053206206883098ff227c4844c7d902224a450c89e898f719d42a4862c89df13bc2f24c798f1e01c263bc8a3142e213263ac65b107d31ce4fc8c71941a282a637c6351136282c4184bf984a22fe450b4c6d88e62eca635c66910a131a619f83a30705289e513890898cf152c3164933914224ca632c44500e1318e4fc8a0d12560d7a630c33f074a0e1262fc9b70d8d317643b8820931f28344c74c5b877e208a62cc6c718af2f744974c55909e27dc629ca19142d31463768c4f983227da626c9fb13fa2782625c6770bf1312631a8830988f1a743634a2793ca27fa014ca27005231161a58349004d23f64fa88fc988721dc620c3af103d30fe1ef893b914624ea61dc34718760e2261eca2d144e0ebc1c3847708ea025a61dca2d144e120423f8096987321b441f4c37866630d6017802d06bd30ce1d78820986313fc2fa4c2f89f2148a616c779108130ae4fe8a1c98530eec43d881e92d727d44b54c278d4a2042612c4ff0dd9308e19f83a9070930864368c1f8886210260ec8d91227276c4894c1b8666104c1ad4c19943226fa60bc57b00e1305634e86c49827060c33085710afe1d0a608c43f00e12fde2b88bf6981f0b4c1414c0d92de28144af4c0b8dc61b842be878700e12ffe2d48bfe98130a6c3a24c078d3e1d243904c058d3e1d4438f4c038d3e1d445d7871f180328244e4ca1913912ffe17c809697fb1a7c3934bfb937e2fe650c890297ef15cc41f4bf587e2189a5f9c28b07fd2fc635a881497df1f1c5f6c86b10bd2fae4db8a0d13f12fa64f289c497cf0d6c5f2c1f50dc92f8e243868110cd2f860c183fc97bf053c3134bdd913e26ea5edc73110292f06009820317812f6632b807097af10f45db4bd5869a0d3c0134bd38e7e1d14166857300e12f462a18070979f22e45e6c061111b22344564bcb8f3e1bba5e4c88700252f1e35b854b0e852f1635b86b9004d2f0e0098bc180c2221c50288aa977f28144434bb9977222da5dec86910c12eee4b78bb9940a25f25dbc7810efe01c25dac5490cf618925d9c341085a0ff25d8c75b175f10744174bad8026020c4458a0711712eae45c8082975320b45d3c89d141d2e96408881913d228644fb4ba389a6134439e4ba18762049a5cfc1030be92e7607285e8973708541a28365004e13cc2f44b9981d617a25cbc035017605cc0a8808500e1) (ReplayFast.packedGroup 6 0x2062654cca9141d27ee3968dc715ae2b7c3328acb0f4e213450b88a313ee2064300838b13f62aaa6e3c72d15be227456d8dc70cca18bc5378a311c22208c410870515a62204709833f102a385420284a11906041c5e28acf0e96367c68288329c2b29bc518836f06da03940fa86cf178a2b1c6cb8ace9c272b6c05380a5156637a450b88a3141220c42028413095e11b455b4e118e5a2b7c44e8adb0cca18bc044808500ca018c1d783a91576115c559841d106228244518a1710a2116422f8ab7068e1a0c30f83fc9bcf31c44d24ddb814a028c6aac103076a049a44ecdc70112021432986828e5b227403180670cee1984317872d15ae355460489fb9b8e02a405280a313f535566e3862f113a018c03386770cc21cb456b80a901460e2c6aa881913ee228c4df8ddb1bce146c27c870c9bcf2b4c044806709fe14142a68acb0e1a379c5678e0f8f3e1a943764ddb876230226aac89d0c5e371c03180670cee19843968ad70152029405185230a42178c2f7812118131804555489f8d723022396c86910421cb442ec3b3155d1cb6434881d0cee2b0c39686ff158d1cb6565886910420e2c569889f1c162acc100872d10c20ebc55d84831aaa2ada396cad30cca0224043885d0fa636c4434830d1bb62acc1c581bf0e5a0d6c24d8331101e0ccc4a88815156e228c39b8403132e04ac30a472d880a101c4208ab70e5a38361a383fa9c1721a46664da98e8e210244fc89f13770ea4559489f925e227c4dd8929114626fc34e88690152028c1008df90d8e1d1c3a484dd159e146c6d48e0989fe368a700c0c71c09372e22c87e50f3a21826dac0e506e5369e05280a307160e746e5489d80c6019c33b86610152029c4358da7113a2024402879d1b6a2b2c5678abb1c021a943008aab0e122abc1cd881913ee228c4df8e078dda37ee27f8b9e9bd703ac555489d9b8e381c56b80a9014a028c44e8601155627ee09381290bde26de2f1851a913b0e2c6da806300ce19dc3308783158e381c56b886b1b4e2b3c34f80a9014622746fd879d159620644fb88a3137e37aa44ec38b15762b5c3a387ed103221844fb89f913f6228c44d889d137e26dc4aa86c508b20e2c1bd85f509fe2b2c3798709155e08041208ab309320e9c0df8aaa9c0f018c03386770cc221ac65c4e0589ba17a2701cdc1102937e61008c149b6b019c33b80630cc221ac6da8ded88f221826dac67700c6019c330886b1b4e2b3c05480a7014a1e7442e84b7096a2b2c1c58405107a10cc22186a510122adc55983330e121bec5638acb0152028c557820106b624a449788a3113e26fc4dd86ed1b6a1b1a6e3c06700c6371c33b865e9b8f371c55f8ded1bf22b4a700c70515ad37fe55b8dfd868e0ff26fdc0a9014e201c41b88029bf317ec56b8df790ea32e26fac7d9100537b66e3806700c6197c30e8abf1bda17ec56b4def8f4e21326f6cadf0fb6199405480a30112021c0338a3115961f5c3d38ded159e379c563869d1bde13f428d84ff0dda37ce4e1889d1be328744264def810e019401286b70e8a20541a3829c9bdb1e9c352884d142e2874451889d13ba270c6f686ff0e161bbc5638aaf0e9236046cb4ded8152028c6f5cc250a4137a66e6884c9bcf021c03287790d621d0c40a834706920a726f2c7d70e79378e3a386c29bc3206456b4ddf8bfa2aaa6eec0d306bd376e1da8aaa9bb328746ebc9fd138537563bc873c9ba702940518dd182060eb40934dcf814a028c1c583971b9537363d38aca9b972aac6e4c103024d371e03380630cc5371620383e09b87019451881e5043d27a645189e91021370601080230d7536fe26b84d30a3936f620288309b7708041b14db98402311a6dbc30d04a536d626e8db389fe146a6d8c3af157536be2038ab69b53021c032886110be210441f8da907d60a746d6c1ef1b5707c440a4da98112019c3a0873f0c3a13642a64da78152029c3e087731009369618687e49b471e743764da195a6367e3d0884c9b3b194c3124d978d3e1d246cb4d9b880a21126cccbeb0d89365e3d08d891099365634f86c49b27153c3164d9188be31aa6c7c86b10813636435883e9b171aec40a495994461254450c8a112b1362650b88a3136a1b126c3c7b10dd93616507889d13721b126c1cba71ad9360612087e4974f2e9c4dc4d7f87520cfc1b64d7d8f621bba6bdc3a3097135e631785ea9aef190c4164d7589ba17aa6b9c747108935c61a18345004d35be34f875309c61b0a6b6c751105d35ae202836c9ad302a405387470ea2202443c8ada9acf1a7c6b2c7490d85222e503888a9ac706fc24d4bcf979e020a6b0c2b3055a126a6afc7270e42157429a4d5d8ea22eba6a5c0a7014a0e446a58aba9ab703441ae4d5984521bba6abc3911aab0ccc203835a9aa7199431348ab915601826a7c6650cd2353a5d4cba913f5354623984b49a9f18945614bc9866e22264448bc89a9b1d444164d4b88f212da6a4c41d1061351e069835c9a8b1b0c6a1cba91371350613d82810c2a184c09a81390a6614ac5e1496f940a25ba228c4d10ade13f2227c45100d6113a63ac8791a7e31943c48c749a7f210c420865d197d34f634e8b7c9a77101425c4c65888e319269cc3ab070134de5fb854c9a6b15ec27e4d3380ca019c0548799101134be695878d0f1e34ba698cd2b0f16)) (q (ReplayFast.packedGroup 6 0xe42f44e918df21b9a747c48310c13a362458e8b8d02218a62bc20118ae37e2744ca9f012d3a1e0d485f89d0b1a7434f8b7899af335c12848b7940a22da62bcc5706b53a0e268854e9d031bb468086c29cff00d40bf8cbe9cfb00d401c85ea9cf705fc2f34e7990ce217c239888493b328144ec4e7786660d6a73ac1f5182939ce434885e9cdf21bc40e4e6b8e8e20b2734c30d0fd5389e34e8e269ccf0d1c1c44d71946229bc6b8499193fa26424dcc9fd13711cde3f68e6715ae1cdc3298ddf957e376c6ef48cf93fa233a718ce31143d2f1643d8cc68e771cec316473795b6399c56b872d00c628c4033862f0cc617cc2f88ddb020e39a455d8e6f15be1cdc07785e90a1a39ac41147378fda1cb47338ad70be202140318a3114de02240338ccd067e1cdc40a8151178a135c6c94e718df2208a737cadb1092376c55d8e6b1cdb20844118705110139ae565806314620ea41d98ab301de2abc6a485e9141e13744fe8e3d137236e45634e69875e208443d8e1f15be2b4c27f8acb1c2e38f45634e178eb6385c6714e678e5a39962f981031811398e34d86ec9cc3008c05f8d929cbf1cec2014e5d810a018c726c0c302a131165188a6f1889391e19f88149c570d1c40a4dd5878612ba5cdc5fb157d271634d8e471595241e22c884e8fdb2b2c3968ac317362b1c72687ed15ae241c5698dd515be17c427f85f31c5628c4537869d103227fc4f289c50dda1e743cf8867159e0df40838bc5102937563348acb0d3a1e9c72e4907920e1fb456b8e4d15861cb441d886b10f22b7c55d86691baa369c65d490795962e6c563869d1c9a2b0c396890715be217c3ce87ed15ae2e6c563869d1c9a1cb472f8e4b93fe27944e28e4a9cbf38ac40c49078cd2241c72ec84d143a396e4fe89c31c971bb46d8c4ff0be1241e05480a70f3a1ec44028773159d1fb67268b9b0e5a01940318e4b120e2b7c4318821103a217c6d887ed1cb536c642f886310421e7403280631b621d1c72dc841093a333472cc483089936c65658ad3103a2084563870b155e39644fe89e11b621f9272cc70b155e26e46fc8ccd1565395e71b8956920f39347258b9b120e32e45694e1d814e029422c8e1c9cab02a4053879d100a1dcc56587b1159d241e4838c33157530ae34e87a717b720444268c2b13d9241e5638bdb080a33344108ab307160ed41d98aab155e06fc1868201093625544fe8907125a0954089836297b71f6c5618669158e019403388410e8e1e5472a845908be2adc1a38bdb07f5395605480a315961e9c728885109fe287c4f289e30fca0c34729caaf0e161482725ce4d17362b1c561872d107621a443a887715be2b4c55d86691baa17c427f8e4a9ca3338c6ec88509c9f37cc6714e4b90a2392c50e4e4d80c6019c3304e4989fe3922725c9fd138639266718aca9c8f1e9c3764b9b80c6019c5cd86609c8b32a46404e4389420db271fc459070138f637f8c2e9bff116422f8dfe97372e6c41b872d0152028c0318a3114de019c32f84f90a3613e428285f30bd202e40138e2d8d6a2fc40f286e49bab1164042806308be2adc1a383fd02a602fc2f94b9b97362b0c396806300ce18bc32f8e2d1baa2b4a716c0a9014e38b26eacacb10be2b7c3d380a9014619a44268a1d143627f450689c3133213e428d84ff0dda1a6c40586a50c262b3c2928dd49b630c346d84e3793ca278a6e1c34110292e6e71f8dc3010e022471b8b9a9b87021c0448e3c9737018c033865f146229bc27c88150dbe1b945cd87031b8538fe03180670f0638fc358865f1c831bec6754e3f8f0602a4053808701121f6443586fb101138f635887d29c77117c4274e398e92365271bc7790fa538d61c7840706660d72719c405108122ee45d80829c6327944e286ec9c5f1e0c6c74e2d8f062012715cda7157638a64368d24935726b44d5473789061cda712c74b105936b626a85f09ab3008c0a78d928e6f1cdc3968d591b5a1f044334dad9c1a021c0328dad053d388e0f78814980330043904d598e6e1cb4043808500ca018c433834707f60ff46ac81530042388c40a4d59829e356440a4bd59952352239bc72d0112021c537806700ca018c518883b0e6e2f541a083f110ce115c43986610c5a152c3e9473790761cb4044806700ca018c39b845710e638943304e278eb61b0a712c867102a3564011814f0c5a100c39c854e9ab302240438a6f14622f143e948a38c5e371a39bc83b15b61014396862f10ce20543ce873715ae20c450488a3137e35641d38c089ab32b2c34d8d5907011cde044808714de28c44378c830fa61cdc5e280bf0805388e39b829e9c4318bc4184e1f90e2029c05284791c3b0ebc25b4e1b882620c270cc391103130be05480a3185d385e4df88a3141220b25dfcacf0f822012471c013177e238a5d4c8190eb62ea26e3cca91061285e60c8a0893f7285c44eca1913b9226e1a083fc8e5b1cb456f889d15b619943178dc715ae226c1c58da7157627ec05380a5096e12e422c840510a2378668288309137226c6e38de09c2b20b4709cd05109927ee6e38ad70e5a227443f8dd31811226e4fd8ad30e5a227456d8dc715be199431780a9014e0294044808513ee27e4451889b142e282c4268851106220b43ce8459080a1d1c402887f0d0612bc30f83a31566104c6ff4e119752) (ReplayFast.packedGroup 6 0xe6424d49f3857a087a4f8cba30d6213ec2a6873c93df18d459649ed83fe30524f1c69913c61faa013ca5d004d279652489e493b729144ed49d394ca274a4d9ca61136526c653489b0935f29644d749ad947a26b24d0ca351341267652a899c933329444cc49979472265a4c5ca41131526265268988929f11b464e40979462253a021c033008501460198050809b026c01d804c803f007c04b401d803a025a00dc01b012d009e54d802693cb2a1c01349db9506009a4e9caa3004d26ce54f802693632a9c01349af952e009a4d6ca7b004d26865398026933b2a4c0134999951e009a4cbca77004d262e53f802693132a2c013494f94de009a046c08d004d022e0458026809301240134047808e009a021c043004d023e0478026808b01140134061929e0182009c94f002525364a7894c91ef253c47b4901929e2402041c9a1010522564d0889492ef26844bb48cb9342232a458c9db1161225e4ed88969127276c449497593b625d2490c9db124123864fa88e0911f27d4447493993ea24e2479c9f511e523364fa88cc918f27d446348a993ea22a2357ca070d5d23b650388ec91bf281c46f4987940e274a4b8ca0712e1243e503890e91e3281c47848c5940e2312475ca0511d5251e5028946921b281448648f9940a23e2493c9fd124d26165068e9c8ad728342b54983941a266249eca0d127922fe50c88be92b728644cb42b992b60ae246dc95b11b506664ad819882df256c0b7494192b62502266c9ad099922f64d688bc916b26b445a497b935a267246ec9e511b9077e4f281de902327cc408495d93e22042493c9ed102124964f788108d5f26bc357491993661aba48bc9b10d5d172e4c485ca91db26142e548eb9306172a474c98b0b9523864c385ca8ad725ec2b544cd92ba133219ec9270679237e492833c8573246415c48dd922e0ae20efc8eb03bd236e47681de917f23a40ef419991c2066245ec8df033105be46e816e916b236c0b74083917e020a458c8bd0105018645a8060915f22bc030489791620182009c8970025225644a80129127224c009488f911e004a740c69d1d01380e0618e029a6321e46984f41805e3d02627c69d189d34ce0538d32996f1a9465b4f4987923be2649c3411925352e1c58d4a8627027c1894311813e0c420e0c09d0381036601680d8861f027c1874209805e0822102c02f0409081e017820681f300f407c4231807e08c2119c03f0465140e020850289cf00c427344e580621392026c02b009916de05085b681af00b406b4f478dfe208a7a2c8771e013b7e1dd88c09a6b0edc76f4c0f807234d22dfc0a90b7d03be01a80ee81e300d407840f3806a03ca195c0a706550ca60538328865b029c196432f814e0cba0e5c0a503950146021805097ff0a9460741c7814a071a113c04917fd03d601a80f4806f00dc11341c9814a072211ec047047913f601c84fc844b00dc1124221806e0882111c0370445087e01b821e9da702947694e838ade3a0a228c03908a13d0e1068217053d3d0634e86a70d52221e0098207110e28144774f3f837e0e3c24a4f3d8306198c79dc06f08ad3ce62a486249d9f19d43124c2790f63b3a4fdc9fb109d27ae50689eb184d3cde2a4873c9e6b20042cf88089e6715242d649cf93ca273a78ec04f0251272e399862a925b27f449648b9941a272a456cf1f0f6e020c45c8a07115a3c743ac875700c13cc65aa87b116a53cbe27684da9e5b13dc3734a0b941627e2795c1a707f93ca63ba877700e13c9e3a387e49e4b2edc4204f2385260fea45bc8b701053c86160829e9e3f192421288309e3b20bc41684250846191c0304f1b8cde214278cc0d1084a0d7278bc16b06b922ce03089a111653c563a5882e9e2718d45a749e393c627944d44ec19d821f8a788cd9f1e1f34147124f0d8e02208a785ceb916ad3c2634e8b5092932524041488b9116004a783c6351c4922361878061111a247264ccc9907f53c1603084e5115e258e4fa89629e070a641fd4961940e2582780c43310813bfe3a48b549dfb013c08f4efb83d607a41fd4ef9809e049a77bc63510593bd6682882e94172834505882e9de70af41fd4ef185de100a777c6691ddb1ec44264bb99772020a775c29b07f53ba6332884c9dcf0d041fd4ee589ba1b1a771c4ed0dbd3b863a58b549dbf086c4604edd8cca17c276dc5050be13b660e281289daf19dc4334ed58fc61a444164ed189ba13fc7684ed3833605c40e34ed18b5e146a764cec91d962d62767c707103d26fe3ad8ec2913b22744df4ecd8e162092765c3ab19ed3b261d58c9102063b1e3008ae89d8b151c26d4ec38fca3b064178c7113bd3afe27b86de9123100c1fd817517a51e4e3c388908f231e44037879292cf28144b34ebd8d8a1b2435084e49d77285c3774eb98f4e2d4a75bc06d00d61e5275ac65310863ace3138625059a05d45fb80709c6306a40d685f2997b2034718884e938732f44e14eb18cba196c038426184c609842914eaf894e12841c04ead80da01bc2264ea9876a040c75481271d57144c2fa4ea982f207240d085f29d4f06b42464c4f9032313c3794ea586e20db40bf80f09d472ccc2068b449d430cc440a4e9f941a170474ec9eb10213a6e10786e09d3306a42f94cd1808e334274bc4831ccd3a563e4848510c134fe69f8e93806a))) (q (q (ReplayFast.packedGroup 6 0x2b245488bcea05b0c4c12a502ba0524024815902d071620845be502d84021a7c1999024a057080434f8cc10d8a1d4c3638333130a3e742e687b1109a28746eb8d7d007e08ac8158fc516cd40ae26080310b9222244af84e4a0132dcc7eb881d1042288c450870516e229bc1d79009168140a619985cd072a40a43348b5f14962b0434f8201103227e46608cc5130a1b14363835b06be02c43a987550982104447588aaa0530e54199881913f227dc629884d0f622db434f902784024092702c1df1c093ed640c902513f138165938b9516222ddc7028b931042409c7da8a0d080e33144a99001061a32e45c7500193ea4002813c8210716207419982010d3e40944ef8705171e2e043a4879f1b4a0ebc5a65025998233143638e0106bd38161998b77162208041ca881913f233046628a0d06be3ed4063869f1c0a1b1a809c1030be5077e8098665200a077c3348a4d16062b0c58c8b6916ce0e547fc8b6316c21ec43528e4b1031077e809900514d22e4c5338aa515ba2b7c5888b9516d62c9c7fc83950cce19ac5c48b81103227e40ef89fea0471aac810c5c71309077e5f483330d4a26142e485c720361bbc3da88bb111e0a040fb81dea03708b41158baca02740148098a6917262b7c5888b95164e0e54199881913f2331427c901b0bd22d34063840706b9407e3d88cc2a02740148098b25161e2e441ca8b7f103227dc629884d0f4e1ec45c68b87202b1ac43b88e40a027404c51e8ab316463fe458f8b1d0f621a944268a1d0c02375c7038ae2a027404c80a501b89f2179432d8eb118ca405e3c78840a02b3a4c27c8c2f0bca3ac43c786e705922102809d01520262874511892d1bae32cc45090171c32101c22f8a6115ae2c347fc838d170a124c73b82411af9405e80a9013143a32cc6eb901715ae2d247e487b10d4a1bb427f85f10bea06ac081868300a2167427c851aa02f3a4c40c86010df63e541ca8dcf15c22c2c7d981030f4e2c242fa86a51849405680a90171d260ccc5be8b071596406c1ca8a1d125a13e42f285e91d62031c3c7835f03ea1b9a80ec6e30dbe0b2c10f501b94aa2b2c5a18c751fb9405622f901510a140661868492a02f404c80aca1d19662df47e58b06a0271bec7ee50119f922d22807c10307054036207900b83fa0d6a804c407200f0c344fa50058dfe20727fcc7791ff23ac441f5003875e2c52800c3b515f13ffe2e485c7026e2eb27fec03f066630d41158241111e39dc20888ae9ff70c343f44ff98f1e1ac442082c9057e1b9439f874309e6169469b4ff7924e184c30a8bdb0d4e155c2c281350a6e3fd64b788aa9fbb2144426845f1fba367c3d88b7a9fe71ac43bc873d107e21045fb8fee9fe31ac43bc883f10821b7c2bd8fef8306197a7f6c8a114453fae37c86e09fd30c341c684929fcf0f1c5774fe5878e209a7f1ca1d1436288c496893d11423f861ae83e11e7e12540ad80ad03123f7e09e80d9118e235a5edc6a50f622f6a7eecfdb0f4e2e0c5a38ad314ba3eca7edca5515962d0c7d98b789fb32dbc3528b6c9faf29445638851109a117c5a08fb31fab2dbc3d88b6c9fa7214442687b70ea61d542088fd188ce11945e74fcf90260e0a7e6c7b116f93f2e1ca88189f93298456b8fb317093f1e06c889311913f166198b3e9f8720841d783b515cd23760ff8409060e09ec46e4fc1876a20827dfc84d1f7b1ec458e4fbb82722f0a7dccd9f16153ede46388ae9f6b29a456f8b89169a3ece7d1865d0cb63ec65db8c6510812626561801f003600744c44faf89ce004c4b24fad8d3a2c727d5c33313093ea61e388209f4f256c4e48d410e413e967cd813a91bb1d5446e4fa3907e210c2238bb69f430d2411e4f9f911e25ca7ccc6a11f313e7622f8c9714193e6e46a8baa9f331a8c5d64f9792e214da7cacf9507360e4457d4f9595fe0e5458a4a0d880e28327c9c28d0e813e462f484cf0be93e3e31a8b669f1b19fc340801e9f1716742d385209f133dc426b85f49f0f0a6c4484f858b6a16cc5e74d6395fe358c5704f8381da11041b74f818c6a2daa7bfc089010a1a0a7bec1a1038d3dee17982f703e53de614d8f290e7d3dde794873c9eeb02542d18f738e8a27f414e4f71809201142fa4f6f837e1a626bec6a51af93db631a8b629ec73d8c7b5cb890ea22dda7b4cb89171e2e047b3c79f0e3d3d960d381509ec72e247af8b769ec33a143a886c29ebf1a7c3614f4f9e9e2e0c3a88b709ebb02443eb4f5b8d720d0c40a4f598d6e20527abc4f50a353d56275851a9ea70d0c40a81e706d93d461b78375068608827a7c74b0eb62dba7a6c5e70bca03b47418f4b82a218aa74ec60115d92a6e5478a9b0eb618d45af4a97804a07bc2a6874493df27bc54b882c993b2a8c33085e4954f00e42798a82954717a40c085e494830d1440a472d8e5a19445204a9f820e0e0a54dca8f152f20bc209863516312a4e15d873e946300841a28a30951f386c416875b16352a2e209875b14e62a1e672882e95070114023838694ff01b40a84a7b936607a41c049f18d6227c439f86e513e7078c4f94a77876a2b8a539c201183529be1da8aec9483187432a89fd00e128c60728a1986e20dbc164822093df27bc4164a0d86660e34100835a940f208c0818ea90bea049428785e8940b152c26d49fd8e7a0b043a249f5837e) (ReplayFast.packedGroup 6 0x19b4759865717b2342c8248b511a5e1e3c59e845f080e413c825884f12aa254c496893d06ba0f841ef80ad02ba327e16f8c9ea09f101c1998a1d1436288c496893d1142056e1ae83e109263cfc24a80ad02b60c0406c88c71175412655f8a491f6219947598bd90cb2195c824895513c228748258747059a2edc65f82c716aa2d5c3d0884f1b4a116459e904d875e12c2825ca49157e21042028c65167a117c249830d19722d5a759c8431d6620fa824c20114922afc4dc892d1cee101442088430e8e19645db8fe39b2a2d527d8ca49157e0ccc3028fb116a234bc59e845f080e0e347f188509fbf02b47ef4fb194922afc1008f9d167a34c45ab8d9716aa354e7d186570cb23ec217fc333079a194c421883f059a410c03385e705fe2e5c6a9504782ea05fc31585eb208b168c74150438ca6210c41f82cd1cfa3ad464b817f00e22fdc315904181763d9264bc6530bcd0bfe16684051cfa179c2f28821018e05fc2be838b089a01c41ae8e1d192d077e0ef82ff162e41042fd8b22a0832c5c81fc5fd14ee208281ec395195d40ce4a08a2285ff077c17f8b5d206640ee2fd8b92a0672d74561cfc10d5b17f457c42ff83be2b0c17f86ad0cd240462fd8b4ea01b19143208bcc9fe70e547e9c33320191ab62fd86ac9e630d7c2ebc80b0bae1b1a356cac3072a2d3c5ad881913f227dc6608cc51306314c428884d1e621ab45a84f318f3a3fcc79846ad88be2cf45428abd148e292455f8395040239dc7e9840507a62d547d188410c5e1d1c30a880b0d890bfe17f8b5b16d22e4433486ad10a2117c80846ad8cd218c42e08a6315420ccc50e8a1b1442288c4938983135622842fe86130c2a04d409c81371b522dd440e88211f861be41c5845f080e124c1868b8c85ff0bfc3568669169e40cc5b350398bfa2baa261c4c309cd40ce2fe8fe79f822baa356c85108be11643568b5914c22d242fe8af514df040c1d6871587060e1c1a4834b008e17d42f985090d06024411e46ad90a2117c7f8885108be40a217fca211356286c4c18a1d06660f345378b5914be2a7456a8b670b8218c433489270bfa1854309869b026a04e409b85251b522dcc15c8b851fe61de4420883f0e86060c15f82f30cbe0a742bd81e30dc90ae62658a1b1306288c6a086ad0a5614c438a888b111222ac5d5840f03fa0bfc15c4da989963e7434f86a31116004c472897903821a642ab85850a6d29be5378669169e40cc50e892d141a36a2537ca6f169e3f9c819d00516bd40c62e185c511113f9e7ce8da9967e17f47d48aea94df36a45378fe720523fc62fe8fc29fcf288c4508a1b130624f450e892d0666117c203838d1e7e0f8473b835d092a0f7c2498c35026a04e40fb81fd013a0c341808285122a244446588b301b218cc2e08613124e132c4478a8d152a2a6437c8ff094df29bc7f348e391c607027f3c333104240c42e08bdb0bfa3f9c5a15031875e2cf2537ca23114228746eb892d08be101c1c68f3f092639dc18682411afa20744108a6f0df22dea6d4cf9d1a16080450e892d1cee10146d4869d143a24b4199835f10422d4c0698fe70d3a2d0a6d4ca1d137236a4362502998662cf2561cb0115863efe2fd8b0c9c0b040c0914ac396062c045618aff10420f1c6b1c5fd15c12b0e334845f080e214451188a11e7e40a20efc1df1c0a2b0c57d8b1b147a2acc5928b190cd23efc58f8fb3162a117c4288a231142358c65d8b229ac720846b1882107162acc24c8495061a101469f8b209f7f19a457d869f1f7e2c8c8188819073e2b8c08185f509fe2c743d88df31b0d40c665d8b15156628f44fb8c531b3e31d45904fd78b92223a65dc45f073632ea7dfc66910423f5c7df90029faf365c65c8b209f7f19a47df845f1446228450e8dd7071629dc0df8499048235f458e4d63837e29da561ce0503be358c8188fd7072a2b0c5ba8ac714a22d7c5b786691f662d0422f8cba95870e5440c89f9198a28348198669149a2b0c5b48b631f662cfa819c201072a0ccc40c89f9198a0d6c4fb8c5310a20f4c819903516d140de3638bab0ace2f3281accc506be031c4c185e7204a18bc4058614a06708041ca8cc506b61014662835f018e33042f484dd1b521b227eec2010d3a40927edc76b00c2275a7ebcfdb16ea2b1c5288b5f16e62dbc3348fd710423ecc5118b411142117c2038f3f14dd3f6e7ed8669149a2b0c5b48b6716c620847d98b3f08be28342038cc512a63cfc1da8aea9fb73f745bf8f9d1fb53f767ce8fdd172240466198b4a9fbb3e74808869d04020ccc40e88210716409450d87051fb940c66b18e05161e2abc51c8b03161219a47d98aff08be101c4288a1d144632cc4508f3f20522c34815cf95103140a67e08ae0a0130a1448988c89ac738140ef9009160a2c0c3349029161a2084583838b0d3e29d451b83330f622f6c42685c90b8e287450d8a231bae40944508d7d03f6222c47d838b04620ebc1da82d515fe101c6b150298d3e2c1c33487b1109a28743008dd71c0e2b82804ce0503be40245b48b750cd23e745a58a6315b22a847e98c3317213f4e100869f072a20644fc89f71982331462986c51fa639da804c33320524024332866916be2d9c34f82010be2208427f838b204a27046c38b60a01340a480482011b2e40ac50d884d0f622df465c8b7aa05f)) (q (ReplayFast.packedGroup 6 0x15ac1ae83e1019e062444788af0c8216d434c50739446228449c907186662874496906f1081419e3028527109a287450d893d14462284687892d0666419c837c40520db0d74834c0d31f85419e3028527109a287450d893d14462284687892d20c60ccc61a89b91086210439b86591f3641a41af8747143a26e4833906b8bba1b22834ca1d125a418c1998c350402419e3a38a1f1c6e4134019803914a21e0c832ca5d0fc616bc37f8522a09b1d1c65f8d2f151a2b145b883038fca1f8c1818f849f371d1c32c8a4517b22edc3c78b4516821a7c10086c49a1f24b48318333186a117c2038f9d1e7e124c73b835d07c20f7c1868301060e07dc067813d11ae236448982850ad6223c5388a8d15320ed437c881e8ad7170c35589268a4f342c5578a390ad619947598bd90cb2195c19983cd0a4e1e744258d0f15fe101c6cb8ae11b43034c79f8ccb06b9365e2f985f1020203f40a8862d0b4213542a78f71176e248635c82910e7d149e5578a390ad619947598bd90546195c3378a75146e2ab4302852715fe319442082c71242213c22c904c924328e45578605155a28dc53a856b0cde19947598bd90546149c57f8d2f160a195c63288410f022c2434f8747143a26e449686c520c63e6a293c45f0a4e213a2b5c9211a1e2bfc22f88511a16288c4508a1b127a2874496840708be29d451b8aad0c0a39dc49c856b0a4d343e51c8aaf1a622c2c3d090669243213450e8a1b125a24f4490840f0ad6342c73b49219a162484233884d1446228449c8aff155e28e46988b0b1a5e2c144268a1d125a418c50f8e370666368473b8d97080a343c5844939880e06e424a4921909a287c71b8a1b127a28744968a39155e205c199860520ca016c151840f17b220fc2b58e7706c2033c069892107ca0f7c09e845f11ae24e41d049218e8e0a9413d87e516121dcc585456b881e28e4557833304060a9c58283df1a5e117c57f4527943a24b48318a231142286c49e833308be101c524849307c20f7c73b835d010202b40e8813d11ae2364479888f1242225c10384e106221904293875d0b6a15aa832cd0b20c9419e6a98b08a0cb213450e892d14722abc8318f9b1cee1014203884310822bfc32c8bb7197e34bc5848b0b1b2e2c12831c3330822417e06a835c9f37287c71b8a1b127a287449689b914ea28dc55683330c0a368457f845f080e29241ae83e107be020406781d1027a235c46c88f31226225c1038d6f050936864c88a75147228dc5578aad1a5e34c45828b0b03f63f8c45588af2062249c350869f0d82223c58480cf1f4618bc2f04a499446228450d893d143a24b4199845f080e0f841ef835d092602b409e82d31f350bfe0ef82ff149236845ca5059803e006c0234da19b42199482c505d86ba05741f050599722404c81bc60115ed3ad6390855d0e4d36865ad8b0f172240dc5ba8b5b161e0e5440c89f718a621442328467109a27e46628ff3140226ac49e86051b422b64550833320ba3ad41ad835d03ee417c823906120b22eaa830c8d5121e0a141f280ad0279417e428846508ce213456c8aa102d605740b1904707ca1a641428cc9121e2eaa75ac85108ca119c20284111d6941763ce8adb14ca07d41af80c7208e2e1c35889f30e8a1cfc2a1877d0dba01c432a85ea9d6b213475a905984962dfa75acb5b14c62b645508bab179a155475a90590bca13e45ad505995b6299432a85e300e2411c5c390558d621df43724eb58aaa2d2c5ad85e70f3a2b6c532865500e2411c5c386b10efa1cfc15d828d052227f456d86210a92152c4e9834b1d69411e3d88b7ea06f2e441ca881913f20ccc7ee8b7e9b430e5456c8aa108be3f8442788510b2e19bc40c89f91406331449e88a102b529261e68a4914d22b7c5888b5d1726194c1ca8843107e3acc20282cd20b62ddc6978779208e1132524cda114922d627f1c75d0b6a1f8a7e4c69f0ea61c827dcc2010d3a37e43de90369f63070434c4eb5803634a40624a4996020e545428abd14922afc7d886650cde19b440c8eb313f2280c5ec8cc1198a24f4450815b167a1114697884116a21d1c3c082011fc5056e199845f080e056a6d0c6531cfa3ee46d08395071a2b5c5a48fc91d6634bc698866516e62e2c1008d969b433ee43298843107e0b342028e7d079a41546d086651d6a189c312806701122b5c5cb905b0bd62b1c73dc7791d0536867dc86531086101441f8e7d079a39ec82c905b20ba34bc3bc87831b422b3a82ec6531cfa2b1c7d98d3116de367c5b8505b840224ac73b50598ca639f456b8fc91a62367c5c54e7b8ca6210c41f82cd1cf6113282bc2010d9141563298843080a0ccc829d053143941061008b729f73194c4218405107e39f419983cd155e2c347598fb9143a414c7ca844718ca2fdc2be862b208217aa7dcc6531cfa2abc759866510a2117c57f8fb31a623ee45845053925a41461ae904f818e179a17fc1df0c0a0bfc5878b95133e2074410905120a62dd437c8b8d16fe1e9c427845f209d414e410904f08be28342038cc512a63cfc1da8af6a0a33f84827c3af1695267e1c6899ea0972e34824c7a716fd3f8651188a1143624f450e892d0666117c2038fe0933f0e4c7e1464f80c2267c32742ff879a0bfc56f904316b90bfe199860505fe2afc5248b01157a2a147d886650cde) (ReplayFast.packedGroup 6 0x41c2034c03914aa01a284bc333141e2824496892712760f841ef81dd0e3a0a1402d81fd027a033c1b048258666104c45888b711b2209470d882f0c9619344558c3f9fa60aac61f8928904b0ccc5078a09125a24ec7f883e080d3181419984130c86386c5078a09125a24ec62983e107be213c42882df0cde19b484985fd00d22ab453a88b111b23fc41c58b07104a1e9c3828b0a80d3283c302841300d20b7c49683331cee3f4c1ae8ff103ee174446c892712261c74142509581aa0d82849c665212317ec2fe8a589fe30ccc831835d019e04f252ac0391fe22952836c45f1f853efe3218e1b141e24b422f8333082641b252acfbf08b240fc1c583950726295457a503f8c86386c507892d08be1164199841306ba034c0efc5fb15ea2d241d68a5480730f340ef803915662c9481f9043162d40fe2fd903f1645423e34f8b1ea11b17f4571508b964242263d38b1ca10f210c420878f17b1421622f908398662c5283dc6a30d42222a17fc22902060e1a01cc2ff007241ec840c5fd15ed03e62e185c5111502ce05980f8a0ff1ac4370507d83d20a7283dc5fb1f822e4283cc85120ef1994809403985fe00e40ef507581aa033c45588af11122b0e454822b009a094201cc039158541ce5a68fa915f136862038da0958717ec5618b92a0e33f0457c4a5186920d2c4d8403980723efc528838b00720e541c6839315ae2d2457a8a55020611d423b85f30bea19d4282801d003626ca52aca612099294601c8a511f7e17ec52a506b8136027c12a4a5594c2295422c85fd15ea419e1d6904d82060e0c2fa8349069614145414e5584962df26cbc2330499295652a8d97066639544278ad714c234c47cdcb7d0f4e2e2a72aca1d143624b41af85d11a7a261270ec2d905c609326edc2df179d365e10085fb14ab298456b8d2f16e5294601c8a5100723efc52a86650666117c2038da11a1f17ec52cd01315e929563028a2f10a2117c5284a2f945e29462fd8b48945f28744968fd320c60ccc61a8a231142286c49e845f080e24e424983e107be39dc1ae830103a2033c2fd813d153a149e46b88d9111e244c2b582848073149c4cf80388c83376c5554069871a3f0a01ccc330a4e28bc01c8333079a413432086651096343c528893f12aa01a4421840507c204ac313468d8d1a1252034ca590e8e1e7419983cd0cae19646cb84070926315c1868a5514ba01a45ec4a5594aa32fa687c3cd209a1e74420883f080a3ab432c8e77089a331416289531a1e1e7483780699e7e124c18680689a1f1c144004641879a413429380390c82294450e885108be365c32c8e1d1a1e2d0270ec843080a149c5288a1d10a2117c3a3833318ae2d0a6cbca45197e2edc70e4a51937224b473b8405080e3e6c42146419082101473b892918a63fc4428403983ea08043208e55108220fc222873717b200e45288e9114ba1e9c52a46418c8208041e690670cca41343378a591b2d413603180650e6e11344214a5994b241343c78bd91d65413652c8eb30cb232fc8264d9784021e741e68841107e3ab432c844d058a365c5a0906b20df2d1c834c7a71685365e42082c5107e196439b840510961994100879d079a365c66289531e7e124c834830d20d601a26cbc841058a20fc32c8737080a07f40fb82010f3a0ccc30283cd20c60d7406780d320d241ac034830d0f421ebc2498953127a0f841ef8c1d827a3074142406980d2365c579506b8df22002834c0691b2e2bb2833c85108be292440f83b520cb17f45734d0f8ef21e0c5a28d9f168d29265a08b430df21e9c5a3464184020ccc6878a4908ce19bc3204d0f9a1e395652c9065158e39543bc8ad30f422b3a52cca510ef21e0c52c87a114b941968348d2f1a6241365db8b710f422dba687ca1d125a419a524c6051a1e19943368a489a1f288c4508a1b127a28741008d0f168241c43bc87831c3b2d143d08b46945f149c832866f1c3a41bc1998a1d143e26e44968e37186a418c7e98e77080a101c42188410e6e19647cd906b145e4132835ca1d125a39dc20288410e8e26e4199906b06bd387670e906f909e3fc622f8ff09c3b149c0fe8201005e4194336866f0cca0ccc50e8a1b143e24b449e8e3720c629248338a2f20d2413439b8843080a189c0958e1d07c141a632c8d2c945f1d1c5148a2f14a21e0c1818a5ca0cf210441f8405088a1cdc1ae8bd901a63ea451a4a49943a24b48318a1b127a26e40fe81f7005e0ccc3028a4908ca117c5228abb15722a0445d8bab1d663e6c420840506ba033c830856b111d292650e892d20c626e4100860520ce29245228abb1f363aca524ca231142101c24a8493013a0c345248a8d0f062a62833ca1d125a418c50d893d03fa07dc1998605108210141ae83e107be033c069813d11b223544898fc31446228450e8dd7092a124c04e830104822eac1428d7d152141962938333109a2874511892d11423f4c833846712724194834835ea0cb119c4268a23114224e450e892d06661904839906520de210a832c201109a287450f8e371bae1cdc32c874720ea34bc3c180330072419283ac74714a234c45db8b7116de1f941208d7d16d941ce23390728c8307dc1008a23114224e403c8073143a24b47e99063066630d451089ab143624f44dc8abb168241cc7cd87790f06210c5a28b47080a)))) (q (q (q (ReplayFast.packedGroup 6 0x437e1ae80c721bb386c866c62f0bcd01a6034800116220ccc01c8413219a283c496835d14e62ddc063909f16b943365ae8b110826386c866892f17ba2d7431785e509ba2a9c5bb8db91701433631790cca1b7064484d50d596ba0ccc209905b16ee4354507892d21b30d7486bc0c7213d4356209905b16ee2d7470d90d38c5e2a9a866c33320a1267e46a813c8e3b24ac1ae400180d2181401c80010e3a267c1c590cd10a2286c6388e1b0c5e432c868c38b160228e45578f95072e2b84809906d0cf219d423a801f0036433e00e8996a19b0e2c86490cb90422c32864c397205341dc570499f946e2ab419984131946267c4288a1d143624b4638893d1cee0d7470d83e107be0a9c0e880ad0c8e22bc459889711e6245446c8207027a35b46edc07d0509267e6518a75155a0ccc209866f0cda40a45078a09125a24ec629835d07c20f7c42780ad193d244e19989f913ee331449e8c531cee0f7c42782b51bb51c764cf871d07160e541c683931226214450d8c711c3618bc4108b491d122bd2861c361214702b406c4e8995ae2984809906d0cf219d423a8e88a0bb00744d949139042238683b8af48e3b267c30283330826328c8298a0f141224b449d8c53186a39dc7e9835d07c20f7c427885103ee02b416f866f027a235c46c88c71226036414287b10e3a249c470800b15924312829c3330826386c317902920a62142651c3330826417261fc6050666104c61f8a0f141224b449d8c53186a39dc7e9835d07c20f7c427885103ee02b416f866f027a235c46c88c712260364142871d124e238400590c50c022b5261fc3330826386c417862f0c8e30fc651902910a2287450d892d127a30d41ae8a7307c2225c06380ad1192036430090a2a0531a1470d499fa182267c814505d9e3e283c504892d12764172814ca85157a291c3028333205221448618f19218940a67f090289e333c7c6728f18a18b19b43378333082643145078a09125a24ec629835d07c20f7c42790c78196327a862c66d0cde0ccc2098e1b105e191c61f8bcd11662eac4ea90c5109e287450d892d127a426c1f050c58666104c3dc82df0f5e0f7c3b4893f125a29ca61fc333187d3ede7db80d8a1872ba430290a90cca3ea44288fe11679430655e8a470c0a2d641ca8819217f0ccc20989f913ee31c4662893d18a6386c78f83e110a2191c337909a8003117c0008aff216242f66198b0ca1771c3c7b050b188be1164833c60115fe28e48338ae0800301a401c80010716208485850b9818e0d8285bcba7105d42c601c806900020e4c1ca838b08b22d6457a907721622824629884d216742cc530906ca16b003406c50b38f3a298480981030706204c3968fcd9f9a2e12858cb5915ea298422c8e1b0c5e41b2857c1fd06c141b608183830bea0e1c1a4834b0bca133c023400188be00a40008c3315710006014845f08ca119c3028333082600044968c351cee3f4c1ae8a7303ee031c8368f190222032c85785e70c5e386c5088a091426273c49d89ab007a14a434c8e559f0a42c201eca81215a2a32000c605127e283c50e8e551c3624bc49489310c5e1a143498c7f11a241b400090b3007a00ec542904f022d0006016802b0002045a859c84d08be181435787ad216320841d78cb9168d14a623284670666104c336884b11762eac4478bcd20c214a43ab86ab0e3d42be59e8b51215b0ebc7a350ab8e2e0a12357c46508ce22c45d588d90d5d1ba65408fa914e11abe70d8647082620bc78f846508ce0ccc5e688ad03fa0aac3b382b107ca04f405b800d001e27a437486aea153404c5744e55941e386c3178413066630d41ae8e55018e179c54250a790322b52014c413066600a4507892d06ba031c5398cb31032428a852c4f90dcd428e5ac90a196e6427e27c85e8a13b040c09240298666104c70d862f194600a44968cb306ba031c40c8d978bce2d62651c41315aa2af482d8aa7158900a60148ca30052365c839c6011539365e0148a1d0826386c78f846508ce191c317882f0c021a146cb8b589cab287449f8e1b0c8e3c7c23284670666104c73b8fd3213607dc5e688b307ca2eac48a866d050a22b442640299c3618bc209802915ea2ba482d8aa715d9365e5538b730ece2f3472a8baa954f13e42f249199cee3f4c0ecc1f7178500a670d862f08be1164209802903b22a745408a8520b60eb40818a8d07060d241a58aa70bc900a652f8a471486416c1d68103149e0e0c014891789e617920ecca1d127e386c3238413105e3c7c23284670c0a0ccc8398685109a22b40ec83e505562f344598bab122a27543d682850ed2077463e8a7283b3213422f846508ce0ccc209909b125e24a463f89e9213a07f43b382b103b204f4006800f122e092c48c89011b2d245e04189170dd31ba412641d991ae236447e88b1049609340ec8232a13b2f34459889711f624745d589d511b2092c3d6813d06261da400682011b2d426e1998fd306ba225c05688d9027941ce50e893f1c36191c209882f1e3e119423383330d0a2134456907307ca0aac4598897122a0a1484cc00d0022172a839c46508ce02dc09e88d711b223f447088b1112e004412581fd1fa60ac4119892f18fe0932034c03900d22c4452aca5520e30e541c6839320e62e4a52ac6431c36283c4968333082617ec1ae8b9301a6) (ReplayFast.packedGroup 6 0x3ff2897c1f504022dcc27c85e90dca03bc34d80b9186330c4376512588be40f62038f3e919700e450e8cb311963f2c58748cb807228746598a6f0c0244942e68001207a28e458188cb0fb6220c40c838b2026040c38a85f508ee44b62d386829197288c4508a1b127a28744968333161621e457f8f9508be101c6ab83e107be124c1ae82ad026a04e4169831101b2232c491503da07a00e2892cfcb15c129be01c8a1d196629bc5878fcb172129be01c912514de2bd41e69120a24f179455384dd1b722dca813c38d1fc1193e2b4864e94df00e48928a1b161a0e4c329833314de2a9c34d902716e544961e68601207a2b84890c6530bce037c07485e51cfa404c33a81030bea133c8928048a22b0d24886c6b9102943ae32990cb8c4e3f9e88c85e69f370d245f84d73872a416c82b84051ae5310609a86148073000488a8851109a117c01c8f9a94df20542f2834b069213ac4d94039a22a3f9c000803910fe21f43008af7075a404c57b8a6510a2116438a8af715b62994426879d10a21164081906d0706195430e8b7f10263ddc3d88b8680734454426885108be000401c90ca93e3069c31540399fce44544288459109a00041ca860100721f6c3d687a7110620644fc8a01198a26ac61b8ff313e228a474990eb082231045378aa89883117c232846708b243bc45888e722423ec4575862f188143ae1ca833320b60d7406390ea9f633e147d84a29945229bc53849f1872a20644fc8cc5109a1e9c19986530bce031c1af8201154e2db201cc0011fce44548868601072a21343ce885108be11641998039224e040c74985f50e2a169c1d6888316861ec440c8b4513f21dcc4f8912b9fba2d02894c1c11162239a893c3cd0ca639f42f285e709d603a406f86751ee244967b283490c56205435c8e82a21b445442880010c02443442687a72247404c57751219f0a2f340e086330d31447e11d8380a23305cc05d80eea22b3f9c88a91191721447619984071e7e0f8488dc93d12a54466332866916ce194c31388e1021617cc88c85e6a22b180488a5119820e05cc07751158cca3f9c88a9117a0262bda88ac6690cca0ccc1e69115160643244959110a22b0e5488a8818a21b117c88651158cca0ccc1e689f9198a4444889d01315d544463298e7d0bca179c3138625018e05cc05d815109a215bc1ae8093010a10142a78bb710893c5e1998f16a21f404c573510da02600e264fc33306ba0f841ef80cf0326327a885cb571d733ae442651098cd22d3c883c5fb16cd44165859103a10a2132880c77910893c5e2088f16a1ff2a643d38a90a1fb15a45e650f78bf62b527f3d0f71fcd43ee0fb835ea1f31de437250f78bfa18045ac50f5866610446ad4da186663682879c5fb1601432e57f8879161642163d38b06a0cf27fc5f486f49fcf00047f38851109a117c8338b5b167a21e4785506790a2117c0efc45903bd3e6e5c88b4910f23e6a801c7a716f93f9e33290a91a1f1994687403995ee2b9c43c8af2800300e40008b2720062c6431a8fe7210a419c50d5085963219a48424fe7963218d45918fe7143a286c6598c7119022c5440c8601071641365718fc32026040c2fa847508ee169c01e4fe7963219a4428845f08b22c8c3008b151fce2b8a801c00100722c9c82690cb2006288a878c415105e0aac1ef500391423f048018ae2a1df119c2328baaa0cf31c483350cb800200e4593904d21961a1484250cb9f822b8c8338a151142400a842d08510a142f63b389eca00720841c590032107117c78950679902420a826c001164e2c8c8268a1d1966419c838c60115c5419e591906715f632ec40c8b1507163f0c809847508ee19d401e50678cca18048098ae2a09b00045918b270c022b8c83b885108b2117c58a8fe7875a3f0e51e904c9f33283c504895b0c2a184c09c83db0b223e644934f13881a29560df8494807b2acc00d801f003a26b2000c039000200f45889071162229547c08e1b141e24b45398b7721aa40145c9403d800200e401e838b1e262c0c7df8459219628e41c583970e2a2b82789c03d000200e41ca83931e263f0a7e2cc711c353f0e7df8fe716cd3c4e01e838b104200f41c583950726000422c8a6115ea1c560818714904b190c789403d800200e401e8b031f7e116422f8aff20ce42f201ec001007200f47df8a4b158242fc40c8b671f7e2b045448a4b194620947e08aeb218a39564288a1b18e2414a01ec45f21de00f44998a151c3618d47e2403da1de117c23284670666104c61a8fd306ba29cc87886350cd2386c50989ab1f863c64088803d0d32028472a50f188be3f12877c8250666104c87386351c36283c4968cb306ba29cc0638819214143b60be8128a1d7427c5b650e9875a403a873cb671952117c59f8a4d08b2386c317860115d631061d6906c904b0ccc2098c411f7e292c5448ac1169e190c70d8a091276314c1ef884f10a2328416f866f10493efe31a86691c3634144284c4188be01a47df8b4f167a18d43348e1b141e28244968c5314e621345a88c410df23c2a872c53712f201845358012a1c70ed47a3406980d22d3c5ac90e18c6a32a470d406988ca119c19984130c86386c2fd8a0f14122d9c52f8a9d15aa24b44ad8c530cd2170473b835d109a184c49381f7019e16442658bac80030004588907100d1)) (q (ReplayFast.packedGroup 6 0x19bc5448ac1167e2d942039125223a1ebc4aa88b1125a236487a835d019604f24f8c87510ee117c59f8b47022319a4834884c80d300a42e680010c0a01a408889f1143a286c50f90271372375c71b8b4b10f629bc57b83c7171a41dc530904b186a3a262e68f4716fe2dd434e8e511fc6337436384bd048a13943f4895f0b66259c2814a618666298273dc1af1b9129be19983af072629867a38b7f1fba2dd24f8c8510cca445c428866f1942213c56c8aa10c0a0ccc1c99049171a21ec5a58407224a44744aa8953125a24f487a835d218e0f7a088c0690c0a00a42e68333000221dc3298111109e287481389b9125a29bc57385e70bca031c26e83b5104629844f88361080a21143a386d71a1f415c5a04a6f86660f341c9810b0ca6179c2f29111018e44641af835d0c56080420285a3168239ec4224111800200a443a88770c0a17341e68111204e41ba327cf650c55044632988510cca189c2f39121223101a6014800108ce119422f8069143a287c51089b9125a38dc4d58111072629bc5a58af710f62e348249077186a0e2c199864f08220d8406385e909ba3d1c5bf8c3f988e2dd261ac38b1a1d193e1c58c3f14c62b64550864f186930fe18487e50ebe30fa61ac39314c62b64550838b1f6223945e68fe3187d193e30285cd0c5e193c2f380c7119529be22f8467066621dc43a865314862ae45408b470bce031c83488cb13e20d842028411108a1d1c18149f1871608047a38b4091970ccc20790ae822300040148069144226ac50f8e37143624f450e892d08be27c45a5887b075e2e3408886651196445a088c45f16962b64550846508ce116430285cd022241245378c35082239dc687c201187f3d1c5ba4c359fa60ccc61a8f851f620c0c3f4869911ca0bf40d78bcd095e1d34202835d1cee07dc8304a6f9fa60ccc61a8f170c9f193c181411188be2d2c56c8aa11fa60ccc61a846508ce11642e690f51f0a41243f4830305fa193c34c81af022212bc202835c93e3117c233833310ee21d43298b4713e22b9c1da85e70bca208c0638a6186ba0d7c2028201108a1b5c5a049f18ca62a0455c8fd3066630d487a906906061d1c422840520a101a622f89f100d219948878877222d27c622f810b00d2199446590eb1695232e08581df875e044e2f985f11046041c865865501de14342f44069909a01a45a5887520dd01a643d8877209500e64f886248053000401c882910fe123c0348b0d00520e4c0898b590c86386c5048c5303be232a089c069161a00e4014839315ea0e2c530811312262d9a517c7710dbd044e0348001007220a443f8b0d00520e4c57a838b145e286c63881131c3528be0348b0d007200a41c988e115ea0e2c428884d08b242ca089c62f1d1100a6586811300522d643218e1b1412314c465d09310a1044e58684130666232c7c78e1b141e24b41ae8a73018e4282034c069072a43cc0348397072a2b8451c838b000200e4414887d02262c0c489cfbf11c7116438a41138b9a0e540898a1b18e2386c31790d082270e54864839715c228e4557838b10a2213422c879d0206404c8368b070706195430e87b110263ddc5844069995e00e40348a75146e2ab48588851194219bc40c8ca3082627e46388e1b105e191c4894069807217ec08980291f7e43045a7402980d240fc01441138072044c33488cb21ce20645258ac1217d232e2e68029194617340148c3e82271734428802921c2439a01cc0390002044c4658b0d17222d64517838d07262d2443c8d0f17162bd45a48b5915aa2a7452f8b0d143e38dc50d8983143a375c1998b7d0f4e29bc5b385c10c6226145ed86130c2a238c35486a70272017c18480130fd225e42d985369fef1b944f987429f9727cc3704a2f8226000401c88cb16b22b5454e8a5f17222c3451089ab1436260c50e892d06663f4c8318a2f22122d9c2e086310bfa261430986150d36149409c8137057236a45c28b730ef21d0c39e89f30dc21fbc441848f11c62df2517c039022600044658b91161a2d643028a2f10f22e2c50e8dd716fa1e9c2fe8af514df0eb45be810314de1a6c352869d170a2dcc3bc881506960d244d98bc713e6381e27686e494df2b5c37686ef09fe08a42fc8385070e19e433a834b069211d400f89b2919728746598fcb21e5056e1a58814822700e450e892d06660f3408986650cd2232c5868b9116ce23841c99110822700e450f8e37143a24b4199800114de232c5868b9114c22b5c5b3811316fa056c1c68b4910f22e2c70387a70546103c0fe83091d620d843f280c70ebe34645b9415b95aa2a745c885cd1446228450d893d143a375c49683331fa6381c43c8b4908be101c49c815b07c20f7c2498e7706ba020409a813903ee090406c8d7d2011381e57a8ad5153a297c5c88a1f1c6e286c4c1893d143a375c4418b8b091e1e9c7038bdb130a31044718b850d3a1aa4353862f0c662dcc45588b3220222244ea876d080a04e4181846707c1381e4058e0691c728844d58a1b130628744c28c410c2a3fdc35486a7027204dc4718698988318dc6204ffd970a1a7c5b9411396ce2b5452f8b0d1446228451089ab1436260c50e8dd7125a06544dc83330002042c1c98fd3224a2d2443c8b8b16fa1e9c893862f0cba20dc897835f0196044c088825104aa1a647fb85b50b8e) (ReplayFast.packedGroup 6 0xa415c8913075e044450d8c711e8e2a6a088c001005201a415c811110a211645148913109a1eb4428846508ce00a403482b9000204441d785cd102e264c50989ab0e2a27bc301c8b1132a180a4f7c0a1013a1a6238ac4590c6a293438a8aea93270f3470d8f1f13de191c31a876314962b047e84913800200a403482b9022221ec52e8af316ca0f1c489411190f6104c1998393075e36a41c983331e320444428472d8c6a386a088c11110990ae6014800110f601a420982b90e5a287450d8a1f125a375c6388e371c363c7c417862f0c8e264c3ad83af1cfa2a9c5464e7d882620bc3ad8e1b0c5e0ccc73e90530bce031c1b082471f621e9c34887e89f633f2c4114e7d882620bc3b18e1b0c5e39f478f833308b2119c2328f170bce4124063835d06c2091c3f487ad0f4e3ec2824c0a11f09264e1998a5b15a2179c06388cb06ba0d844598243040227543b48d7d16f51cb643d884d21fe0ebc428884d10f6205c39687ad0f4e2b242328467132540fe1f281f70509264e45b89930b9a180a817ce930c5e191c2f38f17018e232c5e64fcb8dfe2db27d8ce930826386c78f882f0c5e191c3b1902f1e2f41b45194e3194a640ba396c84d0f3a214422c8a5d15e6404c836810307062dec40987b10e5a2e0a15cc06908260ccc1c982b91b53287450d892d18e2437a15cc02900d2000443d884d10a20ccc1c98f19075e04467a382b91532044215cca8b0f4e2db2088c4130666296c5688b7b16e2092c62b90ef0eca1d9c5e64069805200040348b0f10ee2bfc22f811116020ae43328da194ca29be8098ae094cb0e3c6d042b990ee21d45858aff08be214451188a1224a0ae457049f1824a049c0bc81c885730ed40818f470bea2c1c58284ff1ca104460348b0f079a044433286691606194c2f986270bce068c05f911901d20542088c069000200a4587887715fe117c51c8851144622848928ae102220ed48098715020617d4718912c8223288c450912515c20ccc203845f143624f41f0812b0ca618ac31385e70bca13442d180df1d0644544cb406980520004034811116b60ae45a5888108be0e346d08af720ee0e3422f8da115ee3e745ba86f911c70ed441142b990f62e3415c8a1d1bae238c332887b171a17c427f8b7f19c642b45ba48e3943a17f457b83c711c62dfc7a38b751bf63942471cdd708b22dfc7a3810316ea0e1c293c22919b90ae615c85fd20ee2bda15cc87b20922e32088c33310ee21d429388e30222117c203838d061a124c4aa895312a224b449e8c5306ba39dc7e983e110a2213c650815d03ee064c33487af0f422a245609061175504461998b3d167e290c55c8a810cd217043188111143a286c5108927130626ac2fe869b1882184c30a8525027204dc15c8da9168a2d043bc86ff1f961d0a471c33316ae2d9454c8a5b15a22d1c78b86690b8218c422f840714363e744c2893d13062dc434d83df1a82184c13b8b830a4a1de43a145278c0a238c4f88a1d1436288c49e88a10a4e428459e8ae720ee28844d58a1f1c6e28746eb892d032a26e450d833314de2994834838b1502290c7d888230b662d0c37f8b4119ba1a74728822b130a170c07c8ff192d2140a532d069143a24b47e98a1f1c6e375c0ca89b906662992537cae715022ae4521833308ce11941da8a6f20d23ec42d98bab10461bfc5a08b4319ba1a7411580f913093ec641186ff0fd22d045a1824519b929be232846715022ae452183331fa6418c47387ad14cb2b9c1da8a811572290c41186ff16822d0c100869d1fc6338c1af86c7097a41d2473cbab116240344738fb08a4f24b41998b571532296c5a3845f080e0e3449c849306ba39dc1f083df1fa60c0405681f70a4e3fc24f8c605066627c453286650cde443c22f8407071a0c3442784930f5e1e844aa8953125a24f47e9835d1cee0f841ef80ad02ba07dc60e4a6590a2213422f906893e32d1c579845f20f1238e1c988e313e2288c4508a6493e30e4c53789f094cb44945324e8986960d244ed4a6f88be29962fe8b3c93e3213c3d38b431b422d4a471cb57168e117c6d040698666173403489f11542298c5b4866911c62d2c22f8407071a214450e8a1b144624b449e88a11cee0d747e983df07c2449424981f7026a04e4180903e91c7412c50f8e37143a375c4dc8a1b005201a44f8800116d229bc57b83c710f62e34334833311c62dfc7a38b7504021a743d38e892049238e53288e2a09700a403489f10002412c5b44a6fa09629bc50d504b90f62e343349049a09221327eec39321ea3f4c5e649f18b9a00a4000887710ea27c47ee8a1d1436288c49688a12096424c850c45f1fd3101c7f4509390ee2b9c43b83b51576281a825c93d06662d9454c8a5b168e117c203838d092a124c1ae8e7707c20f7c7e981bd060202b40fb903f81b2230c486888920460a127eec9f11fba117c42890098cca19a48894fdd800200a443b88751e2e044459f4f1796ca36445a34c3588be21424f8c001005221d443b810b13e2288c450912515762d1c0289069144622848928a1b07260ccc61a86ff22562d0a61aca23114244945a38a1f1c6e28746eb89b914360e4c1998c350e8e2d0c89584f90dbe147c687c69b184930d63f185af0a46137427c8d0e94c3166c2df49f1872621d443b89f1066621444278ca10cd2))) (q (q (ReplayFast.packedGroup 6 0xae643d8aff1606173451c8aaf08260ccc50e8a1b1fc224b4638893d07160e3c70d882f07c20f7c570862f0e8e04ac13b85e70bca208c06380e90ffa0d840fa82cf00e215bc31541c19f7e0704842884e838328dc55684130666287450d892d18e224f470d8f1f105e0f841ef90f10c5e191c3a5875b115e225c45988f311b224540e0813d001a02b41038360838301f414285e703a242e2089c029022201a4209800108be2bfc43d8b0b02262b8483b81c082270444014800108be2bfc43d83af00d2042c15c86650cd2044c58142b99616104c0e0c1c11c362824629910283832c2c22f846508ce29d451b8aad0c8e19248828a1b143e31c471b882f0ec63f4482488b30f5a248c18787e8822301a420980290666000408881c11f7e0ae443d84c30a52190c70d8a091276314c1f088511942213c0c986650fcd14a62618fbf167a0e347f0860310a1130e20983330a520e4c7df8b3d09863f8442842b99f7e104c15c858b0cca19bc336871b0c86386c5048c53109e1f9e52e8a4d0666282449d83df05be0f84507892d1cfa020c4588bab122a236484b85c501f204f40fb90948e370ae42c586038cca42a22c5c4130666214450e8a1b144224b4638893d135639f470d8f1f105e0f8487889ef0c8e190c3a388af16ae231c3a5875b16aa2d44358858b03ea430a2c5c6ff0dc10ae67df841306660ae442884c30a53190c0ef84cb99ca386a261c393049e0ccc78c8fbf148e2a1486242b98726093c1998f190826287450d892d18e224f473e81df18363f4c70d882f07c20f7c5ab81f70c8e1d2c459909b122a376a0e0c41310520ccc22f81c111022cf43218e1b141e24b44c981df8726351a0e0c87b038219940ef83af057242a45268a5d0cca28a419984131c36283c4968a09127628444e78e371096130c26585290ec60c2434587e68a530ccc70d8a091276104c23380d50cda43bc46a8669019e04f41f28a0f125a39f450889cf0a5207742e8892689970d8412382010d161fa465144c38666104c73e866918360d747e9906303ee033c29442b98c8642a20efc41306660e4c12781df150a190c0698e1b04f333941ae424f8bfa2af20efc33307263c64334841303be386c5078a11141224b44e7893b1cfa306c1ae8fd30571077e19983931e32212c33686470c861a1c523891316ad070620981df075e29145048a1318a626ac42689ef038218d487f8a0918a621341998a0f125a39f450989ab12b6117c2328467102e093c2e08c411f32249c30988e71b52132c38d805f1f2e43ba127c84d08ca119c5ab87ad0c0507065228a0918a6213487f8a45142626ac4f78a0918a6213449d8a0f125a065422f846508ce104c19981c100b6017c0fe88cb09863c2c067858b21de226445d912911aa260445488fd0d3204f402685b707ca1e9c18482790466093a2c5c7ad0f762dea261c6431e1507065228a13135627bc5048c53109a0ccc2098a0f125a39f4524910b0382017406a836103ee08042618da921dd130e4c8896101f2249c26185e0838321341998413125a39f422f846508ce239c1008361019e1744493907b11ca43bc0e0858b0d31239e6d488e7194529263248a4893df2af432189ee9b531eb4651cf4716e1292632386431fa21eb45ab4a458826386c417864316ae1d6c7a38b5083bf104c199839303be283c504892d18a60d7442680d31e15077e19983931e3211942098e1b105e191c3218635148e2af45428b570e961d8c7e888b30f5a24544268a1d143624b449e8c1b21b640fa088c069082620a4014833300021734088888103be1994334866f148a29246d48ca320a6283c504892d12760d747ef83e09b530e348874a498726414c19983931e3219a42098a0f142a24b44508e7d1e262ae454090c4948b117c5228abb167e404c2f885f315ce432c08383930c5e195470d80ef141e17a449684cf14e6306c4ed8b4103ea1ad437c8c0a83bf1734209833303be29247df8851143a286c813892d18e2386c31790530bce0e2c06383610402208c37c8b409493117c4c9cae70e2b0ed4357c7051045077e1c98e5506660e4c209845f03be2cfc31a8e1b141e24b41ae8a73018e427c5a041df8726104c19981df0d5e36a442646af86660e4c78c882308be2a0455c8a4308260ccc5248b4318ae1d9c3dd87651fa1077e22f8abb148a104c199881b03be0d7460d8a73018e07d45a085e70c5e195470d8c0b14121ac46298b431dda2d120efc92918ee181422f8a811572290c4978929126631fc49d8c53142a1abc1258b42822300a4034800110f60444332866903be2d94889866915822a24525866d0cde0ccc1c98f19218a212c4c990ef141e28444968e371fba3f4c3b0830283bf21ec0ef87151f6219b433786690cca104c1998a4d14ba1a1470d8a0f141224b449d8c5307c20f7c42787af0f42020c458891511b23f2c09e805b02ba0a140fb83609f97003405688cb05093ec63328a288e2b19941d78a2914ba1c5433290130be23d1c27f8aef1c2e2bb278bc3090ec61f9273ec02d005e0d8254dc7610fc529768098a708e2b1164749862f1e2e1a1c32486470cca2934425866d21de3f4438a902e949b404c5544a29a0262bca4cac09f0fd1244e8778fd11fba1c561848763125e38dc3f342b9819607dc29441df821619940ef411180d2) (ReplayFast.packedGroup 6 0x409e26e85e4a04b19c442650038b821852800c1d1054e0a1273dce7b14213f860e982069fbf04d445a4fdd8d4e249a7e9c63d0c7e3f427e5ca0912b6184a7e3c94114293f0e40c8a2704a53ec609c813501b138161d68e049f33332c0ef4f97859a113271cc2011c713e162e08bda9e33359c75cc10d1b3d39f65ee89249cf738dc3f14e55820e03ba728c03b007e2a341008250932b02844ca4de788ca376e3d7884e98f31e3463c4da9a0d608045624da198a63ae26c0c69f13d12f463d0884e972f22940264a8f8666104484a4a3d89c61d7482b48cba006213217fc3951a21091e1ca838d169107762039018826328345af4001800207745938afb02620bfc4658a3d0cca19a4337866d163221ec58a845f156229e4123884f163a1ec43de8b1f17562a3c50a88a11a8e41e45714a8f956228ec1e68c81194618bc32386430c4a189c5e68b170a860a8c5cb85e6947b21ec58a845f081a2bec4288a1d1436288c4dc8dd718e22284640882f0c5e190c31a8747162e2c646a385e509ba28f46c08b1d10461be45478b1a947b2b8c31785e701d2037c2f28ab3147a1e7458e87b1163e2e8c4d686b90e7e1cf41488bd09b030e2c6b9c6930929351e1cc9082848f21ec58a8a1b18e232043218b170c8e18bc206882f1946288c4508a1d1bae26e422f8ab114762a9c58d85e50ece13745e68247163a2a3e34e8c470dde09041218492848f117c5588a79163a1eec3de8c47175606e424a8247092d232e17f813110520774593800111022c844658665151d33f632387611059328e324841710612a3e2f885f309fe141c2828b1d0f4e2a3c4278a1d1bae338c8568b1a951f11641d78109020e00f44d68a698692447a465c001026220a444081dd16420bfc59388cb15f5292620a8a078ec620ba465c8cb10a228748448a1f1c6e375c4dc83af163a281c51cccdd0eb6360460a48cb956229e451d8467075e42244268a1b143e31c471b8f1711961924181875b140f3d1c58d48cb9e8e2a3a17fc13110520774593800110fe21f417f8a070cca232c4fb8c53109e1e7458e87b1163e17c42f985050a0e041c08489ad007a08ec18f8475052e0bea503c2ff10a2287465988cb9646232c57d42ff96462bec22c82ff140e27fc5f48a4920e10bfe22c8afb140e27dc62982ff1099281e5918a0710310bfe22c8b2305fe281e1c5839f1f862b8a17fc46508ce11643ed848f16462ac453c881913fe31fc3008ae3075a2c743dd88b7114a246c02682ff04a60944156831285ff0bfc57144098eb220ba098c1dd164e2bec0008b25147221dc43a8b151642117c0988665061a17c427f8b1d0f4e213c50e8a231bae22846718a5d163629dc7a3413195f62c540988408914f18bc6cd4131962a0e2c22f830d10a2288c4508a5d15c6287c71b8a1b127a28746eb89b9156229e451d8f47163a2c6c3d38a451ca21a747f18cdd1b4a1fa4121875f188e12f44538b17026206e424b840b115640c4444833b124d04c62d9822d1f0a406c205813106760f82453cab3140d102622f88511446228457d830d093206e424984090816297450f8e37143a06545588a79147642243f485b51f0a2f34453804d04a608b458e4a5d873206fc24c4a3983ba2c945918a3914ab17ec58b4a498cca116442583ad020617e41c38b1d09fe33f2522c6a904561bba51cc1dd16462bec51c8a45119720641c588ca948b07740008b23147221e45908b27079a27dc6298a4915c629143349121163129260ee8601164529165939089109928e60ee8b2715f62c5465d86650cd22c643298627192e28a6809911891970e7c82647e788be29520eec00100522c440ee84130fce2e4c465838d169a21ec5c78a2916ee1d6c4178a0f137237e45c04a2996221f9c5c988cb13df0e2c7a348e79bce1a62465cb1111962ddc1008a73125e24cc5ee8a151c3618bc3218b5d0bca13746238b809197232c4998a151c3618bc3218aa716b9232e58887e71726104c19988e70826232a4c9c1af122726ac34c47e7872a17ec86a41dd805200045ca87e703b9239e4738b5c8fcf2c4443b8b4d10ea2e3c186838d080e1f9c5bb8201141a24bc6628c7f12a609544fa849b2002012c73d8af891cb194c2f247e7962221dc5a68875171e0c3420387e711ca2d745888877169a101c19988e783be438c57c48e5962221dc5a68875171e0c3420388e50fcf33144a987e691cb2c4443b8b4d071a101c465c33321b11f9e8008f468e3706fc06c41dd80522e4c0ee85298bf62d72261c5b50ace1f8a15cc6ab111d07760ee8665005214a20eec02917262c441ca881913f233146608b950b9a2a94533833309861c6c5bb820120b60d7c20880c705722dac0ee902502721a843518fc68e3700a457c8b11072a20644fc8cc514d20ccc0008aa7106e13e42f480c701be0d7c0fa86e50d661ad47b8458b818e17aa294c4c320262be2261c0290c022e4a15cc6531aea35ca0eeccc504020d7c0638c97206a2daa0e0c653154d044e07485e6822307748554069875e208a014c029000201a408881131602190c70d8a0918a60704428884f0cca4214585887b1b422bfa0e0c45f15fe21ec58591030cca404c6b14113822201a4414802900020f340898fbf16060704585887b089e2bfc15c88510cca40a4085838f1e26432c4a9862f1f89)) (q (ReplayFast.packedGroup 6 0x104c2118469128e22aa8f8c879064e2022346c68d0d0a20c2346ca1511421a328f7c343068a3dc28f6c84f1942469c16c8baa8d9300c401786c8a3d728cc55488b2a3d301844eb8768a3cf20645f58d66a20b441431351e59556007400f801b1341478e0bf80eea3c31e7c58f4e5980ca018c23c8e58982f0c2c5e74015802a305a821c0152085304600a8c10a1b3005486c5035802a40d263cc01518f143ae00a90ea9e4b00547924fb3802a3eca84ac0152129345600a8d14990b00546424eb3802a3aca843c015210d41b600a906c9aa700546a94d2b802a34aa82cc01520b13e8e00a8fa29ff300547fc4f79802a3de27c3c0151f0d023600a808c9eef00547bb408b802a022a022c01500892a0e00a8a82811f00540474047802a011a024c01500913e2600a8f889d6300547584793802a1e4a448c01511213ca600a8f289d4b00547524cbf802a32fa63ac01518e934be00a8d2e98cb00546324d31802a34c25ecc01517b1302e00a8c0a80e300540384bd3802a2f4a5dbc015176d2f5e00a8bd6a3bf060c0bb83fe9e0b31c44c2882d1e3e130432386431e0947760b985e6a3b715bc2a65135857e44d28ecc17502a126de0c089b70cbd475e15e829ca3ab110c0be8842a3a71e2c42051d182fa071a8e7c17702a5471e1c5838693b7005419f91cb1366025c5db844b238e276c8e788191406228419f8773004e471c4ed8015008e01146308389070a265c22c83a7061a29744d051cf87160e741b780e7134147362fd89e4a39700540238045184547261b78373077e08827b8c0151ee1471e00a8047008a0cfc1d18384a38b107441a4bc189c613845e04e938d3a3a4c51a91c3238928d660a89ed1469471680d8bab049a0ac45e651c3845a38743774e9383fe28d60fc8bc2806707ec19a835e803346741c1401782120e0a00ac019002e005401989b30bf63a4a019ce930bfa28d41da80328997132c60d51c18832080c1b14949929211aa8dfc13708ba06628dec4070666315a8ddc67310a146e60848388a36f227401351b5847a45ae17b916a8ffb12cc25787fd10f946ce3d8884e8a3b16bc28e51b188c62f3a8d7c86b10c5207e43b881ea35b1a9c354888ea35718942d5873ca3531f2c33d8866a34f062c0c68850a34b1e9c4ce51a390ce1fbc43151a1875a467e0818c90a33b0bd411e519b875e31728ccc30d083a3b0a8cbc82f232b31c44a9519384520e228c8c3371309463e4398deca31b1e7c3f2518985c246228c5c1d7039e0d6a8c4c2d5092543e635890f8a30f0534313518588720dca8c1c63b1061402e20c900aa30312141fd517f88320d6c8bec2ad092545ee20283fca2f3190c70d51778f8222128bac6431a9145ce14c8402a2e317bc28d516f91e6081a8b6c5930dd945ae177873ea2d30a643a25167853212142015165883a124a0ecc1fd03b1417e20d905ea2c71074069864306ba24b45078d48a2c321ec3828826a2bf1014710515d8f6e22da8adc76520ae45662b2882ca2af02b409d4a078846281a8aac7471c21454e32985eaa2a319a4428861508b204ac1fe44298852453e44b89429a3f21e468f4e93802e005400c8e9313c94536325882c893b0dc424e8372a29712fc29a4dbd9b7a0ff28a4c8971286109a8a3c6ed228b2fa4690514388e6450621983faa27f0e2c135513d85da0caa89dc4590cca219a49cc45d12713c6e2338f1aa27312640b28492a26f1eb4336884ca26b0fbc14e5133847211d41c35131840610641ad512f85321cfa896c5df06bd44ae1008d999b322062893c1ad034e0ffa890c6a10d46222288fc30d049900d63d38ec2806700d4019909ca23b44740134a87950e0d7288ec89d1339444e0948125033a0722530c51f14c2148a881d1030241444606a910b89c613845e1510993d22822882c5a30c55440e0d081c8a1ff1d9c20f88349b2b080c6ca50eb8efa1dec03850e787824386075836ea1bf01b40358798a1b71c1429150d98892112c0384c17908220fc224844b182d3456420883f0dc2060c68a5043a086194c421883f087610f42be8070a1ab283c41750d187fa0afc20150c98fc6431e6268818a18b0b6c0ea8282a187226c20082f11e41430610d86e0a17f10741c68201215d42e634d9027a04e1b0a859cda5216333044ef4e7d8d3e39f471c50af937224b4855c6c5214320341ad509b89060fea84bc55909c9425610d877d0ef60db41b8817f00e1424e3518335124d2f060fd8bc0a113213c842c2291c7d420e2118e178ece20ba51cc6a3066a261244ec75b0d3a1e9c51c884d113a1bb470b8dd713c2258634387e2913b1e9c51c884d0d3a1d6c2c9889d13c2277c4dc8c710d8620b425e8ff10aca25842ec84e4a0f30ea41c05069808241a244ec7a7147221342c98041109e22740cb869d0eb626543f1889912da41e43618bdd14221a1c41650798b2641d625e850294731e9c34e875b143a286c50f89b91bae31c471b8c150d8633b466e8a39105a20bc4ca87e50566073c2b282d502da2f34459891d11ea0c3c5d78204a0d32f3482650618c5e179244ec7a70eb60b8416b8cdd113a1f9282dc3b91181414e4388fa8a09b164c0cb8baaa097032c81fc33706b932162f385e903063212608cf8318212f2e3528bca9ee7204c7b95035803a007c022502f8ce2092a814c39520b5) (ReplayFast.packedGroup 6 0x2a40518deb0a4213fc565806715a61e7c3a48e8080cf353c563872915ae394c05480a30a422b2c27f84dd0d36019c4e08be9198227fc36188191ad2369c55d406780ce2b6c34d80a9014e361c3768adf0f3a21ac4034deb959e1cdc2f38e5309a613743948ad70a1a17d42f880b9012e079c0f68e630e122abc7328bdd13fe20641ca839f1bd62aca732ce5309ba353c563806715b61cdc34d808501121b0c3638747040221146c68ab30d0610e47a64e639a9e2b1c3948ad7014e028c569870d227e479a729c7370bc9353e6a78729185e2b5a6a7c6cd0e522b5c39b8d4e80cf1cdc0334df5829e1002033c72915ae019c7324dcd8ea21b124e2c76510591cbe40983ab0705019e0338adf0cca1cbc56789c515a637346cf874b1b77286c50f8c711c6e3b524e2c72f00ce02a405380870112271456386fb1b7637d24e2c72f159e1ca456b87511ca61ca456b806715be19944da8bdd18a627fc42885fb1032116455f8601071641b4555472f9596019c56f86b1158e227456986b70d72025c05480a71efe27142f285e7017602e431585f50e5e1cd42868802938b1ca45cd8ad680cf1ca456b8829138a1d1c0338dbb158e35144168a0f1372394e85c8b9a9b7702a405186fb0da2148a033c06500ce1e5c358879a938b27146dd4de992fe16da6ddc72915ae353e2f28b9a9a8b021c04280890cee18d44c449c5810e0214044867713122714569863509ba1ca456b869b1a862b1c3668c2f985e2e6a6a1c75b1a8927160428087011219dc4c4863509a6137403389c50d9a2b1c72c850d0bce17d405c80970d722b3c3a88d431ec1271605480a71006215c40449bb880a0d8a394c73713762afc2f284d31cc62b1c6dd8ad30bce031c26e87290d3602a40518087010a022456589c50d72025c06f80e5155600f486d8adf1a9e227456d8de910ee287455d89b9125a375c1c7922519c6080472950db90e221a455d8adb0eb61b0c5ee8a11176127167318ac71b762b4c565873713762afc2f284dd0e522b3c3a4879f138a2b7c438886915762b6c7b08bdd198228444ef8bb11b4a2acc6538aae938b36ec569879f1cc62b1c3a487370e5202a40518d4f113a367c56d8a1d143e21dc6eb8e37157627146d28e5389fe394a731c73713762a9c55f4dff817217d26ddc73713762afc2f287290152029c043808910de36ec56386b10d9a1b446fa4dbb80ce1cdc4dd8abf0bca134c35e870510460e2c394886f15be21d456d887b0bce02a4053808700ca02246dd8dff012e1ae43cc8df49bff2b6c55d8087010a019403180890176037c0728aab007a115c0df841d175e37fc724d195092936ee05480a7010a02243a3875110062b3c39a86b9012e02ec05c862b177f1a0c2f949bb8152028c03385cd177e39644dd90db15a528d63218e24937736ec03385cd177e396456387290e6e204c05480a300ca148c28d881b0e1613fc26b8aaf1596392456f887110d22aec56d8643245a254c4e089df1cc639a43cf85b5159e1ae404b8221146a2f745088835238a26ea51ac0ab155e2b1c409869b14da026451686c31bf213845598a351432108406e9007155548b6409869b198231c43628df9106a07d44dd4e499a9e39245f48a1f1bd1396626984fc9c9302a40518e490a35353e04380850112019c33285f10be619a46a784d71312153c31386b9017e025a6ddcbbf158e1ca439b8087010a02243ad874915b62b3c43b88690d721adc55d8adf1596025c6e68dbb19c62fa450f8e3b156e2134332866917be26226ddc4ff020e17d25dfc6b10e5202a405380a3010e02245df8ad310de1be43ec88030da2436a6b5cedd109934060a7862a977f1ac45678bbf15b61bfc565879f0152028c3218e25141e14846eb8d0e977f1ca437f88230d622b3c56587370d3602a4051887710d22aec56f83b3155e0c3429185210da213fc4228d87080a271c45089f50c8126ee6b58ab28e53207437f88210716207439b8087010a022456389bb15b6210c41f84050e8e0ea401e8729157e179c85c80c7137a1c2c4998dbb155d1ca65638089010e021440e882119722b4c39b89bb15b620fc3a3872915be01940338795075200f456586b70152028c2e684fd0e16146c55784ff1bf2340467149bb8e522b7c65c8ad3158e22745654729903a1ca43828ad290bb02a405387470ea22efa394c81d0dfe20844dd8ac71cb21ca456d8821071621743ad869b1516080455b86c517ba28446a88baf1575354605380a51aa13966394882100ca018c1d48e1f08ad1ca641083a90e6e210c41f80650fb6019c40e86cb0f2a1ca472c8860a45712dc2398454a453029405183a7024d43ee19a90fa867b224c19e522781d6179a912c6c7101a0d7a911c77b09e21cf42d484daa44311b490f81731765487e1d1836ea43b111c5db521b88723b9a90cc7490e3d006600c8384a42f008c0785215a2360f7a909c29b0e85482e1b8836d02fe482a908c34106da483e21a843700e148361a186b506e20db437086e302fe15f4905c2cd00e1376e16b8ddaa41320b44188761082e22aa903c3bf07820142902c97b1441480e35a86e4a40315fc0c180709faf171c7eb51ff868243828fec43b10813e9630d8613032205847d251fb908620fc21e8cbea3f32edc2258842a3ef26e449690a10d8d47d613f8726a3e7))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd726a2c1e30441348621c8844956f2b5c3208adf0132018c4368abb248627e46628d21156e025c5558087010a02241d383b1007a28345574d2187162b5c3208adf0132018c4368abb248627fc63f886b15a6025c5558087010a02241d383b1068e120c01e8aaf04020c34126822902060e22612d14f0855282e612851a8fdb223c28086ec80c7026404b8aab0fda1f6c44283ad01321fb43ed888515b61d6c3208adf014e02940318473095e10145058089010e02144038dcf0079018e40380990fda1f6c442864115be029c052806500c6115423c84ae900f2b5c04b880715552b2e0818ce68fdb2b5c04b8aab100e1fb255fc0eb0bd51fb656d8087010a022401e8ad30fda1d443208adf01322b4c4398abb15ae0e4404b8aab24522b2a559c29b0e7d1fb63208adf013221cc55d8ad7012e2aac04380850112490c4fc8c71100e2ebc01e409995ae025c55580990fda201e2fd8737244e2afa3f6cadb0fda021c0428089007a201c55d841d1416490a536c41d217e4352516cbdd1a41201e3208adf0112021c042803d1a962b6c04b8aab145a0f0c55788071a2128b605380a500ca018c91584b8900f331463887ed0c822b7c5399263105d026656b80990e6e025c555806500c6210c9188dd3089909be11b838081330264569864115be1cdc04b8aab092220fc4218abb0e8e10141378807155d21761de80eb1e39201e1de80a50bf63c740758abe84df190456f839b10320c344ff8a031c6e22846e540a99982331485540998c822b7c39b8067010e021404485fb157e2acc421925b102a179c4de8405066235c40638933007a352c1ae4097815209bc56d864115be021c0428089012e101404c803d083a104c6a88aba812f02a41378adb0fda42dc04b47ed8c822b7c3ad885d15a509be3008ad724c202a43208adf012e180456b89bd0e6e210c92f84051266021c0428089007a1fb4100826f155d1fb60338ea106b509be054825b87662082054c64115be02a443492648153025c5ee8a110c822b7c043808501122b6c3008ad710de21c45698abb01322ec401e409980ce391a04bcacb0d3a190456f825b15a609bc04b902715b6190456f885d0d89025e137825b15a6190456f8087010a022404b8abb10e602a404c803d04021c2455740998c822b7c04b8abb04b62b4c4398cc724c9025e3208adf04b62b4c91b826f15b6201c0df80670132021c0428a2d0112499c40a833f007a080410181fb071e10743f6904f0c5e191c3248bcd123a34cc4aa8953125a31c453684bb012e3514313504f883a1f048e28a151142125422c8ed68fdb1074033881506621fb48278a86a4cf096c569864115be09bc56d885d204f21bc9324d33892a126c16b8310959f11cc43048078e6e09bc56d8acf0ea2201c91b4ab38e6e190456f886b107e1d1c403cacb0d3a409a054c64115be1af405480a7100e1f04699425b959609bc56d875b19361a74361825b0fb6499c44284dd00ce02a4051851b0a4614143858aaf04022acc6b88814a4cf096c3208adf10e2499212dc25b24cb180456b4d519aa22ada931cab7080a354212dcacb04de2b6c3ad8c9b03ea021c0428089199a00f46fc825b155d29b65368099145a0e3c20e904b1e3e2f0a137c64115be1cdc3008ad710d220fc93087471596021c0428089007a37e460a8aaf03ea096e410825b014e028c385826e84b7096c40e52618c82382c56f525d8042497292fc8691a1512464368490a4bb0784752525b89d6179292cc41f105d495e35181cf0d89436e043808501120cfc1a3803d141a2ada604c4791a71190686d8ad70c82302292ac7bd109e0b8492446418c82374c55d4dcf95ae373c40c4e17882a385a929ccc10d85494601180eea1b7190455d8acb19722b4c44e90da997321ec65c50dba3362b6a6d3cde1109d311638388228c83369c39b80670c8217f455f85e509d6311440a4da7a1b62b5c56587a70f6218045558da72453040c914524f85620adc24d5229a48627e46628cc10d3a02940518099010e021451680890242049c91480c7076200f48e08aaf040244ac62383630ace106c20e8fda855f0abc188524d8cde492e2318850a4931a7437750dba1b6117c9188ab6a48f019c40a50dba1b62b5c565869d0c82213c50e8a231bae228437782292462123c4248087010a2adc24691251566491619f9078a1b7436c42752439b4e2062920c7510d3e35b4362840503ea0db291fc1e1044148f61cd8818a4771d7c45549fb8f4227ec6d252398ee620fa91bc5fd157d48d63d787e897cb1d1c5f2523382ce1252918c0671c5548be31f863d179948b614e8e62a44b108489fc64d1061436e6d38cae982f0c1460b50b98ec60c2c3f24fa187063e841c34f7f81ee320a7b0c21506e5397623087bd109d025e0618e5d069a025a7a6c40d105d16262c485970fc53b562a586249b97372c2494e65861a126a731c7d70e7d1ca61b880b91d49019e3948ad700ce2e6a729c879092137ae15884929a9f1d1c3ef8845080a124a033c7371ca6134c2f380670d72025c05c8d4f0be935a61c4825b0705353e6a78ac70112021c04287370bce394c26980670d72025c072803d0d361ca456b8acb09ba037c5558397103227e466086c704022abc0328225014e028c27f850d189e08a41374067959e353c72984dd158e) (ReplayFast.packedGroup 6 0x31e2985c52b179d4c2643593091a7e10ec758530990d647ea983c69f1ada1d44600530588da0e026f5c2b71bd545f6159917ca607054c03881a508764c0614783faa5830fe496052ff8f861f1400d50cfa19e1adc35c8996a19f1cf43a182f30f86433a90ec0df0bcd00f601e921ca40300f49005207807a481a905c03d2415484601e9210a3f700f48fd520d807a483200ac03d0029410e01e9042982300f460850d9807a436263cc03d18f143ae01e90ea9e4b00f47924fb3807a3eca84ac03d2129345601e8d14990b00f46424eb3807a3aca843c03d210d354e01e8d529a5700f46954fa3807a3e8a7fcc03d1ff13de601e8f789f0f00f47c34f77807a3dda00ec03d0039006e01e801a803f00f400f4f8d807a3e32754c03d1d513ac601e8eb08f2700f43c94891807a2242794c03d1e5139fe01e8e7e9a7f00f469f4cbf807a32fa63ac03d18e934be01e8d2e98cb00f46324d31807a34c25ecc03d17b1302e01e8c0a80a300f40284227807a089a038c03d00e12f4e01e8bd2976f00f45db4bd7807a2f5a97ec2b72291473e20083fb034a473a97dc203182a0adc1ad4dc98762372297cc7730e814bde01e86550ca201c297ac0eb25e705f42f352f186660e445d252db81d64b6a977c8af025a22ea6e6c69f1b994bb61d8900ea5d70e3c82552e98d661ad44d952e7807a436442092e585960dca82ec03d003e4172970c03d25c21a0433f801aa5c7222c5e6833520154b8601e86810cfe00747c689b2a5bf21848b18388a5bb00f47588796a18300f410d90c10dc615f4905520f807a483a96dc03d21c20dc460892d985924b5e0c18452a5ab0b341658374a5a7039c1dc8f50a5a3190c6a652cf807a2edc39f50cf807a007c86752cd8b4a18b46258625259705dc9374f2b835a3caa66bccd7188d4b264298dd924914b1e3a1873d05e60a72962c03d003a006c00f898aa5871cf43a086b925830bc414e52bf807a195c32c90d91e4947e601e91f9107d4af601e88771aa54aee01e87831d7e345295cc03d09f22a9c36f86e3154615fc1658070984f0f1461352b78dbe1b9c29186b5009e087a95ac5a109aa1532959c0250a8e0a7a958c107071149be0d1926ea55f06b4956c1a50c4d4aae8d98b1ca553051c20052a787aa1852952c5070be14a8e2d987e2a2af1864309819322ad4a863e3885ea53f0c64402529d820a022a94dc1a901894a6634e8da2a52f00045895295913a2c8269cc2391a714a4e0ae90e4a52306e4824528f84ee1c82946ce3b1a0a3d32945c4ff1b0d4a264c28a1b10a94a1e7098d4c819b190c6a68a11139e301c6028a0912b638dc50789b914261d4434f8d431ade1b143f187e509c2074415385b305a641245d5890f12e203e44458bff0a6a04e40668c41082e1a3c45a528585920fea941c8ab121a0a0a940cb271f7b3ef458f527f9e9a49f66828c34a4f715c42a75279a21220b293bcb2f04022bf293ac62d0c4a05dc0a8527380d6198a938cb350eb62cba937c0bf02a1475e01e886323ae217a81ac03d003640d2936d26916a549ae34e86c2a4d317f457751e19642478458e5267a4ca18b431281770aee198a932c5990ada16fa931c4510c5a18940bb92618af6198a92fc1010be5491e11c8380a48707240e58179009e04927a4cf49009e07240bc8124a46f05fc22b52358766100c0f4823ca46306ac8b141dd941a332c0ee522b8912488a914c67f0f96217a911c7cd10c1486601e801d003e006c4e952138a3e14842ba84fca3e7228479f51d78352089a8e2c4dd0a3d46f60278274a2c70bdc39b514f821217ca39bc03d0e6d44d601e86811f1a007400d9133808e01141c4512b904a20b286dc41d21b544a61a890b6a13708fc84d402986a200a229cc6b70a7136563aa8d94953f0d2c54f47d1807a05cc03847cf8f9e02543e850db884a47ca85bc23f0001426e4248000978300bc5e04029909200a280dc03f203514e629c9222a12f0e54895507d813a44a254bc813152d416634f9218a09f0e348de504d871e458a805c38d20153dd62d58f749b0f1a946c350278082413271ec6b92425387e1d591329bbf12fc84b418f868e426a059c18f0165044615581109ba70bbc83e4dcf83de44d2668c1e323ad2e6e28f859b0a452b5e01e801d0036007c4ce4ac7807a334239bc01d20b100f601e8ac717361bfc39b8ad69b5f087c3724b9b807a2b1c5cd8ad71c7a377a617c43310852e6e01e8c2f158d1cde39b8b9a9ae30e8c23c83808e6f1cdc01e8aa7158d354608380189a970f047a34c29804208547524adf90e2331a56dcca31fa12b4e19b80d89577032c1af4ab79bb648d2557c86910392aae1a384830701201e19f8103074e0e12320c103075a3e821bfc02101dd089619f8ea50e52008400c40a78df230a2052c6f91cdd028e2098a8681330f0441140978cda092a044c0eb077a0dc2043c413105d02161e4882280cf0d1c67a406590e22072031cc71175d00f69238063012e2aac3208adf0d7a029c0518087010a01940448e1f076a0cfc1a48abb007a0894033837f04d62abc86d892d141e3f04031864115be21a44378adb17622b4a033c09715560294051812680c72adc04b8aab014a028c094864115be0264031886d15762b5c0448087010a201c01e8391248627e46628067018e205419883471b5e)) (q (ReplayFast.packedGroup 6 0x51961de836ea8a351449d881a528c7514c2f3546184460b3aa2fc62b28bb053c7b8545b94362142a13c6bb1c5544764e989b1223a26629f9d4272882214450e8cb310324fca691c33f1a4529fe00f801b14fe13f2968cb5916e62e149688b90a8b321e44025457a3b22112a2acb771712359c5c754518c525142a29c0bb282d5146228862b0a1a17d405f837d008a134c40a4d6596ea2e1c6b28b8ca89f3d3c417544d972a2d347b59441174e3d32a25c00128932caca23c5fd15c9511644e8b8aa88717ec5ad54419ec62e52a1fcb39164a2d2c5068b0ea87b17ec5a84ecf80da01bc22946298c523b3c957942aa8772d0420e8b1aa8730844167543790363d4a314cecf255e18a400e5431861a2d02a11c47506f6220441054138c022be27f6cfed1a8d193e7a7942316e918a631486b9285918a604886290042504c9d846299d9e193ca1886b50db650cca1b801d029a06b43148e8305361cfc37d87d6a86f0d3417a9435852a07caa19c485090e0072a18c64f1d9e114431281ad285711fc00e5423970e1d245c653ed972a4fb4743cb11247a2d32327c02500423a1c36684fd08a201b432786249d0f3b3c28694230db650ac741942d003a06b4a168e87003950be2ff8ae4a85b0be4178873ea85718940d6801d158e0bc41a481f2a847009427e8451284a01b4a11542996222e545bb8b8116762e245a68b8f061a1e7c20689be821b04345c95427936a2f7462989ff10a220645c95425835a0694314542380423d2aa10c48b09120072a0fc02916722bf459793ef16655076a0a941b80022cec5978b31113a2cd2a0cc34927fe03b41088070a82f05cc0a8541580022ce2a09d1dd02a1503e5ba940f171950461998ca4a81f359c5c3540d96fa2c345a48b8517220c343cf874b1d8503ce092812702f203caa05c6a50ddd50265988b43163a40f45775407966a2d1c5908a6515e550165aa86a516a54d3623c934ca80737cc5a9540198ca21129ffd33927fb0e8c1b653fb8a1a17c29fcd03717214fde3218b50a7eb1b1c85d8b1f04022c229f9cb8516e642ec5c853f1877243829f7c751212d04365c28b7316fa2e448d9810d21754fb65f58f62a7d73f5442753e98a522e4a9f0d3e117294f9e19493e590fe20129f1c5fb16a54f865c98b1116ee3dac84b8b26a7bf0efc1b653dd971e2dec6f98b829fb32dbc6f98b6c9d0b3a147ec53db972a2e1c6f98b7ea7b31ad47154ecfa20a3b3c2d086230be14f5e19082cea7ab211441f843311054f4e1b68373077a03c29e8cb8d172a2e1c78c8b74a79f2d445ae8b551e322d5a9e6cbaf105a190c59e53cb887a01c29e4c14702fe10029e3c60123c946de8db8998a78b15fc39e53c380e2150c7bb53c186821cfc3ba8f292553483c95453bf8352068c20153bd80da01bc22a425184020e341285145a28a49229ddc21b076e0dd29dcc22d276f1ed43775367803a4d9a9dac31b08ea12da9d9c4b1096a0eb40e351d38892474a8c2c34123094ec68828e830c554ebe3299087107e1de463c817502fe4eb6882862b1d0617aa9d5c7c30f8a40d299dc07126724cea9d4c391274f32a45d853a58122024c3e953a38af64ce29d0c81306e14e7e5cc80eb0bce15ec75890d9042e0dd29cec10120694e6e4a5846aa5234a4424c4fbb826a3eea9ccc39b20314e5e0ba8154a7271a049c9539590d640929c9c67f0e6d4e4607d83caa71f38e43a490b2a71b069c1a384031e560afc14f538b808e0e227e3c413010e3f1c1f053898692022a9c3c60122454e069c08402a70b30e4421844718f14e0e08183ad070d4e061778388a6ff134c2f2537d88263c529bdc1bf083a2ec4699537984720e229bbc5e9154603ba9bac10320260ec47c6937384720e1a9b8c31b04d546e624591b8a6df107424a536d821211dc1c4536b88da0ff29b4c2eb10094d9e00d801f13614d962d581ad05f200729b1c1070bf14d8623b8ac7067e0e8c23a903507094d7e47988aea6bb152c963528fa51e0fea9adc30d1d8531be2068f1318de254a9acd0350912458c4335357867e0e94923535589f61792752cea526a703c40358220a6a331c477b534f85860caa9a6c88510bd4d2e10e920b0dc94d26241886699a7334c34c5347868a0d0c4d8534585d20caa8efc57f10ee477c25a84b102fa0f1c03882c126873b4c1ff51df8afe0b1c038817723be0ff4173834d06561dcc14f5341878a12c4259832102fa01c299fc7410e7a07c414e515d8f72457299ece9510c21f1c81a533b81ce0dba99cc441087e01c28f6c229100d43f63138625028e150c03842b1883a25545078a1d22ca12545d78d49056247b40b390fca66f124c99acccb06b54cce1da83b300a14cc621d8f22a65f0e9419f920aa65b2bc41ce8b44a04b34fc8129328a6571c147375329908220fc32d90d8a64f083c3714df38f6237cc6be532590ee3eca991c30d14b948be421883f204b1e2486c4c7d941a1a7463e4fd393f227dc6388c531bce48bc7e987ad20493f4e2338a491fa622dc904522f93ee314c6f389f918e229244288ca10ce622dc5d5922f24114c86028851aa63f32a4624531d852e0072495c3911256355a98dc84110da00025d2c6a517494c6635292f0a62f10040d28152a62b1f4c4335313886210bc0385311908a4c3e21e843b00e14c36421883f087a) (ReplayFast.packedGroup 6 0x54da53fca5107ee1374a5a951914fe15ec60785e325ee143438483252a224ce4a93953b0fde12d469481a10bed54eea88952d1242022c1a29539820a0312a93c57b2672303c97b832514a20fdca9387ef2a5712d425883b923a1549e2bd8c0f25ee178c49095270c3a4feaa93cf930e823dcc668948e94ff5464a5a8a5109ba29fc01c854308a21c24a9387f10e7254442f380ed01ca4ce403894390115549e5288a7f0072150c3848451296a13742f3951101da0394a95551180022cdc5978afd28f62c4c59883952a4d4bfe20983e494ff52d452883f72a221e743e292ff0f86458c9d5801d26ce26cc53f94630cca471c661551194a21434a8885e72a421524a9995378bea54d605c8f70aa671ae498e873eaa631ae41488742aa331c24a8c552faa42179aa8ec0390a860244a96862703560314a8e93e6aa5b05040a5952baa3a01c29c8c38907024e44022550faa1e18aaa8cca510a1a5464a9155299f2a330aa93c8192a4b2fac62355238bea205408386b900895486312950d0c55547e31394630fa202eca8ec9210115546ea298372aa330cfc1a4834b1d1226b44e989971332262c20690291365545e1c18381008a08ec81a4a5194a253e4a82850d29f2507c9d88c972a1b069ca29541fa9f254429f9c0bb192d411e823838b06ea3e52823d3f3103253f4a8089f913ee330462990bb208e2132528d3fb296a0fdc28687091d0a199426e951314a25454a0f8b37021a0e8c000541f9d0a507ca8655158cea19e42fa8a9f206a29a47b8550d87164fcc40c89f913ee3304629884d1faa3ef41d1950d29f9294626e8b9314a251049f093ed0cea17d431783a31f063a0c937862aaa27303ca88c4fd08a218ac036950fa4de17d2a86c7b121762dfaa85caf52a1317f45ac544196ee2e245ca9441174e3532a83d41901ca0112a82c62529e61142a81cb2f166651ec34f86c6aa032cbc22f8b40a9ff2ce422f8b4a821b2cdc5a4845f021953f6599845f168953ee1008b24a9f3194c60754f7863e2012a7ac01b02a153ce312946301263a0aa78c5fb16a93a8e9f588311a9a3a8aa77d4ef0f4e1e845bc54ef96f61ec45c154ed87760dba1f4c3e929cb0d04a7254eb85e20bac16754e98e962d1aa57cb73170a1a7ca5754e785261d0aa71c4d31c550fde1fb850d08fe538aa58c1ad296153961a68222a9c71204a70c5f10cea537e00e9474a9bb19dca6d822710bd536e33b85f08c530d0431454d7a9ae2e42a6cc3f90c59535e5c28b0d16fa2e2c5a48b2307eb1d2c3cf919887d30fd41f482cea9ab187439e85ab0fad534e59b8e1b1645533e1b68375068a03c2a53c6ad16b95226a67948910590fde1fb86cd0a1a529aa68c675003953265aa94c916b9533e70d94cd9642389458f54cb86e60db41d380f0a99346cc5a954c78302060c1b954c5874a51f29ffc33f27fd530e0f9808ca9832cac5ae8029162d52fe19f83729a5f21b469754bd881a2d22a5dc3a728f951de19f9476a95b104c2068b14a7d72cbc6408b4087ef4fac1fb850d27f606b430e867528a240d42fa53eba7d64fec0d683f7296a52b4329850d0cea17d481a94230e0a4fae9fd8665296a0fdca5686530c5e116426e93eb0c9e4f444168a0f141226e4629885128814fae9fd81ad07ee52b428a8653296a199497b85e30af618bc22c84dd29764fcc1c584eb0e124fac99c8a3106ea08447b854bb891a21fc9b4c2f926d152e64408ccca7d700045998b2f16721d449f554b7a4de18b2a5ac67727f552ce1a4834b011d529632794a4a963024c0d28e830c5952be5b98b911a862e2aa56c3f70af6143472c94a6a9570df440a54a990ee3ea2a53c81506fa17d29f5ce85105a283c50489b918a6510436193eaa94b3304638882d1ac9528e0bb81a502a137fe0248c4a8c53483c1b943f7a55e0fdc6ff862928e937fe23f8dfe87ef37fc1fb862929433b54a4fcbdf293b0114a12c0490bed4ab63a083f90c5537fe1fb8dff0d9a50b431492ad035a51d2956c3f71bfe1b34a1686291daa14349568f39008a17da79ccf39003537fe31483f7284a4abca318dff0c524abca3a5463a8c6189a6ffc62907ee509417c8ba3011a14346ff85e6a88b2dcc5c98b91288a2df2a12c451284a514453f86251eea16ac72c806f258529fe2288a7f0c55514617c8f9325850fde1fb948528a1526e6ec91b2a39b47344d9549997be51fc31254918036168c68054858d9a38aa9becb37170a2e445c5937d164536d61a28db498230cfc1d18c1106d951e659d949117295146a2894850c5251e49fd5497966e2e4c84d8b0ca92b2cc43d38b34a92727e44fb8c7118a6213c59d949197122e3c9be8b26a91f4ce41b9546b966e2c8c19983e0a8a351443149485091a51ac1fb548da8862e42a35c50d09da51aaa45c33f0e520e12a44cb330e962cd2a43cb890e962e3aa28c67728a152160498e83284937161998dc4a907000459d4c37986e28faa40cb4523662d0aa28c3f70d9a18a440a86270c4a030ca3f43f7a8a218a49d8814f07ee20542698f70a8ff3a0c268808ea2370f8488d87e6a8fb0cfc1b8547ba4ee2c4aa3cc47528e951de1d18a18a8eb19d4a39c01f00363dc2a38c5f328df17c481a81070a120122a36c50d09d651ae2fa810701193fb67f68c34a8d3411c5c3546796662cbc59b91e71669))) (q (q (ReplayFast.packedGroup 6 0x53461fd829529a157065078a091372314c7b195bfa9de2132077c34d0c4a189c2288147004220542f381ed2ae603baa7bc7c910e653daadecb851722360c5b954358cea50d280fc6250c4e15bc0a38070935f29441fb94990cca411468089b3133a26bc8e38677203e26c28e3c045008e471a8d2c815069e4692addca5121fa56e621d8844a34b26cc4d680271362265c8d29580ab6f46946614c8b9b3e1e8464555b589ba52643328999004e26bc78c89b09c2753bc7094c018e96300478a4df18402091c3d891f71be153eea7d8b0e85730ae445d5579aaf22d5aad9c8b90e41563620e8f149ccb2e0c5a28e6516113bce14d840294ff29441fb834114fe56342bd85e325ee483c7798628ab1b29fc2f38a5107ee03b4ac6834109ea483c03883fb102a0a3c14986baab1b0d04a5cc6cd102947361a0842d27e13d765a087511689303e27d862894ff29441fb8a7f0af6303c907889b029e52e253fca5107ee3d746808d2109ba562c27e850d00da29fc382870b189638f4ac68405085a3a1432791cd0d862f746608a1113be513c5878b7f171a2e1c5a595b18f3e3692ac6c34107f6078ca4754a58c862d528e6ce850c9e2db45ba8b71160a2d045b793f70f3e0c34a52958c94ff562c5288d2107ee3d74680834109ba29fc38491cd1c7a52d431280390cca19d400e829507f6101421693ed2b5e56c4ad38d839b0642eaad3cb91161e2dfc5a587b12b4d56c6a788b84ab5f2dcc5828b411faa569a53fd58b14a20fdc7ae8d0106821c3431280390cea29fa625c04518964472ad6cb85168a48f458455aba4aa2f3a9f6d3ed172556a63cf935aa86b50d400e55a78736330aac5d48514a153e639e8d6b0fad52e636d834109ee483c44d814729953d761a0856f08a2483c36d83fb113618a40a787d105260a3ca3f4a5187ee2944a5a958b297253e441f8845103621d443b95a71d5a143427e94f32a2a3d72ad3d4b92b1653e45288845089643642b78e4d107e206c38588152a4256449d055a38002559cab48b2f15fa2c4c59487a1271d52e652887052b1652d4528870b283a569ca5c84f514a21c2cac594b507764ce451895a30bc64bdc1ba82112239569e528870b296a562ca0e94b51102333452855a5913a2cbaad1d4b90bce566ca5c85e70a1a3d6ca9b55a180522c6aacfd5350031563e5888b272b1e2d32a5cd58b296a2944382870b283a2944ac5870b0e0a13f4a5a83f700de52e4acec3bb067e41e491f9576ab3754849d88e832b33024ca294de59ad646ac6f2559796da2c1c5a18a0d163956565b88b0b168e31645905593867e0ea4a3e88152b23079c50c558f8eb6413a62cc69d04023164506558d93be1f92ac5c6ff14a15626aad8b52aaf3190c5c6555b8c862dfaa47c37306da0f040784e4d8c5600e47264a5194a21b3436d95792ab6143438186fb296a523ca4b857b002a4ffc441548f8ca6523cac3c5fb2981523e32c8bd90ca615ec00a8449110647bca47836d07160ee407880b90bee19d433c861d003635ac332956f0a5156164508fe8a4fb49f4640528ba51617c2a47d1ef291d34166408d051c75560e3d38e3aab030e54661557f875a3df4692557d9062553ea56954f162555e652894b52ab620fcabc8844aaf730d4837884caaf313dc37d8c651105556e52886fb2ab555de19f900f044955d604a823caae70e0408d8388a9fb2144a7e87b12ac555c63a587e4aadb49bc313555baab652d452883f70db6143427c870309ee4feca8a8665071655b49ff9497290655bea778cc2aadb19949f494ef19865036a068b8aaad72ccc6be8b30aad32cd40148b20aacf2ccc0148b1ea97b02fc022540da81a2cdca5e8b90aacb2ce43218b2aaac72cc422f8b42aac30e6c65751ab8a9246aa18bc317059d4c7698e94c2aabf2c9c1c88b4caabb0cfc1d2836caab752d4528850d09f21c0caad833f2a45547e049951f0cf2189aaadd4c10bf6525aa61c73f22c6530c3eb555987be555e0c8813caaab2ba458090071679554e5a18e65160d55461f283e105ba0a12aa7c41d165155361a5954987562a0aa89c67710c54b8e9718baaa8db502c5c35431a6be0812916d431160929fe1d2951694a329fca7c8a51245a024c01c8e830a862114632883f296a220a916ca7f29f22944286951309ea20fca3194010cee220a6b5c73d05e61d0a53fd3fb0cf229446b58a7f27f652d433a91b70a1a544c27a8517245a179c97b861d2a6251b2916c675236e5534916806b2a920c54146873f05ee548c05e85f52a6e03bc08d820b04d546de00d91b6aa93039410b91b7011a0d0caa451b7a4322b5c00e91b726cd55261469549011948b6aa6807101c648b2aa6c6b92a6d48b6916808d0692548a916c01d2459552e3e68f92aa9308d40f94e278036486456b801d1332389c0135547824204941e181c8aa3f02443eb952c9ebb18942a485e728c63d74a8f5545966a386c59055438f9a0a3439f55418296022aa9dc32103de082c0f582cf094e09aa9c4c34b271135ae52884dd296a54ec31794410a1a3a14a7794a5143635aaa9dd4f32a7554fe10b836caa7b22745a3553b89fa114403686252a4f18ac7018f64a9e753cc9d8950d0bcd54662d28e82a83f0afc1b94a7f8e1a2946528850d14fe53e491c8d31108a1fbca0f84f5192e43640bf844d1242) (ReplayFast.packedGroup 6 0x19941fb86db0dfa38ac1508376a27b13ac01349998c3e4bdc1a390d089fb009c26980ef0c3a35ac8d2402781de0fdc528857b0cca266427e94b90df60d3c1a68677004d266630f92f707e305c44cc90d082e30d34147840281df03bc01184d109a60fc40b8862487e321143158039102a0fc48ec41718cee05c2823cda5161d265e89e886082e3265c82380ef09a2134c1f78171099e009401183f729e613b438585f5020650746668881067e0ebcace806b01e228628d2c6750cf2007a3eac5ab0fa944ce8408b5aa19f433c7af8b1ea19f3d7c82b8b08a08f1c140b8501f9aca000450e89b92a0505c607784d102e218927bdd1d92a353d96a8090bb29fd05c607784d10046265c0b8862b0072515a75cc38b2aed05c633b80ef09a2134c1f7866509ba13b40b8864f27a213ac9e795c11aed05c61fb80ef132e134426983ef09da18ac0118f6502e201ac01c91d92a42199401284dd0ffa1c2475c8221021b411c0864eb9a89a2cea3fec7fd0e120e8ca884e27864e0eac257437786ee4fa47138b3717222d645a48e638c8649f2713cd65143a32cca5f902a9acb53f44264377863e12d425787ef05f60ddca5c4bf5962e08045804a7f970a2dcc5c58749170a2dcc5c58eb91ebd0c5e217828b062d28b611c82fa933b190c70a4997a9c603ba311c59d0b5620121f7c039235635ac00f40ef94a229fc1fb83ef133a03bc5ef862529322fd4a4284510bce38acae191e281df26741f780ef14a20fdc8228d010c560fc4311883f103620547b881ed0701188e528899d07de411431583f1028e34040778a7f07ee188c4cb94b9102a07b451684fd00de115c625c871186528b62f3957323c526be4378e94932f29444ce83ef208a18ac1f884050cca13744cb94b91d0a4b44a77884d143a286c4dc8c71289e3592311c6770c4628b24cec3ef01de29441fb8845133a526480f834d2601267633b9045007226bc4ce8a2da08a3404a42911c935f411401c8623133b0d34a6847d79dda2c22311c6f9284d0fbe0778a5107ee188c1f78bdf0c4a189c87e95bb17ea05341f982c90fae219c39a88148faf1c142a487d70d724c723ebc7050a9202343eb873f0d9a44721f7c62314a20fdc86783ef087a10ec038856f28bd0fbe4cb86230cee0fdc52890cf133a26bc1fb8a51219e168c72f83ef102926761fb8a51219e1b348d583ef19e9188e52883f71dd62114a4f8677132e0fdc5288eeb133a188c4d7cd012239188e31183fd069e44724cec99707ee294477586cd1bca188c1fe8999869e3dc24cbc70501df03bc52883f709ba266451690cf132e1434731899d1cbe340431580391366023404783f3238e20643a089f90fae330442b883f1c4d26767bd856f261e433c4d7899d1895398e51689970a1a0fdc52880ef1332433c7318e5f108a34046254e63945a265c28683f714a203bc4cc90cf2356398c68094f90e7a215c4238c4a9cc703bc51689970a1a0fdc5288999219e188c42283fd069e312a4cbc7091cc60fdc52880ef1332433c5168a7f0a2a265a867ce3d0c463bca4cbc9971026397c68091329cbf204c3118e5e932f13747bd856f261e433c3e0899d0e7e265c149843100e1433e7bd8623068e100c14982990e7201c4218817f132e5474a484e6381de29441fb8eeb0e12398a775c34d1dd5398e52883f71cc6204ca2e83fc9cc728b4286899901de294453f83f709ba398c3e0899d132e21cc4304e638cca433c22895370bcd28b64cc80ef14a20fdc36686db235628b437e91a51ef615bc33b89af9ef6188c77991ab0cca0fbc2018293053201c40bf8027135e52421f7c34f07de023473151a5a34a19dc33294f90c460ff41a780279366009c4d891c72b6d46961a6829b1df607ca867cd0100721cf486789b3135a26c43ce9580945b1bec5164f7b8c560fcc3a14a2d8d9a26640778a7f14a20fdc8d5867729f2188c5168ef3869a3bca516c665234926be0d580c4933b19f41a7814f22ce52424ccc0ef14a20fdc26e8bdf0c4a189c87e95bb0a92053414989af0a1a26643848a2d07f60d344d9808d238e2672516c293029a2f7c5fa82c929b6530c35c911c933b28b47134999935e29fc0778a5121fa0a4c313814d0c4a15241fb84dd0e1a26641fd8c9929ca1fc4167499997be2fd421782c9132e1ae47c38f7b0039265e4d989ad133226744cb902b040254924d7ca5101de43f41498bdf07ee26bc1fd834d293926be0778a5117ea33d2077c0ef0e1226ba6f8c23505f526be4d78a5127ca41143158147296a562c53f88450cca1374202843b086601c427a93e9286a2c8c5c28b0d16e637c45be5435a05627e46608e852a5256bc7de86c704022c1c3d88b08935f03bc38489aea5a32ddc5c48d83172926bea5a958b14fe29449f29045007203bc4d7834d07ee4b441fd8efb13e607c4a1a52d19d0a4f8433284dd080a4b44ad795c5170a360c5c852d1a08a18ac1f98e8527c2051c01c834d085e01c427a8665004220540f68675003a0c7c17d879d109a286c63892d119860e2ca8b53e581de52d452889af069a0fdc312901f0a2a546414783fb08760b1421793e4ab8b40ac4fc8cc11d0a56bc9fa94fb0d8d570e0f6957281df29441fb8a7f2b1626bca5a80ef208a00e49ea95c284c708dc1c0826303e5570e332834d09ba4f44ae0944f080a)) (q (ReplayFast.packedGroup 6 0x2cdc5c895251646098c1c583ab169238ec5f28a1a84c7262c59194930d6253f459b8b910df654941318a1b18e2021ca6987470c5e3da46f291ab0a86547ca26942d14d22a7c5414263ab76524c358898b16fa1bec5c587a729fa2cdca92884f1c76213422c8b490cca2a7cae18e6b14f6098caa455c38d62152c7b48ed52b8318b40bb90eaab77524c358898b29fa2cdc0148e471645524e38186fb13162e44a7e8b3700522c8c5868b8b170a1d2c5be87a726b6524c5a4535b881a4d6a4c5c7031315553635986b52417041c7b8509584361ac484a86e49317482c4c586fb2a9a5602abbc0fb008955ae19f86e506e21acc35a959eaa9b56dc4fb8c5313fe2fa4a7795bf0cca55346878b7eaa9b27dc62995bf0cca53bc71d89ff17d25534ab5874b1a1e2de2ab5c9f918e227fc71b896192c220b2687ce471a1e4c02aa6cb4729270e8cabb520b8e0653f459c898b0df62bf4ac08b31166a1e9c30289f913fe27dc63888b917d2314c427884d2b6e2cc43d38ab52ad62ccc11686a50e96361c712871f204e3a24262855b12e214d286dc6d90ef6482a744c5890b2627846eb8d86931753f437d90db0e06505400087032ad254945988afd16261e9c1ca8cc30cca2bf45898395103227e463886b1131539ae1a4954d1d112f966628c71010e2f9460d498b902a0d241a5898b1daa3da43178e6aa1b753f437d8703282a0004ab395690e9653bc51f8ab516622bf458986a5072a20648648cc313f227fca498c7117d2065c78a8e252772158486d55b78d62391aa6bc0ed29ad56be35886e5102a27cc0f2834b2b472f1c4d9559d88260ccc1ef558b872a0e7c571558190320e2cabbc33f1c8e1acc35a86cf2b3e4e82a92c6d7004d5476661951b89fe3b72a88cb07163a44a45985503a6264daaa7ecf0f0d9638aaa79d4ef109d53a621782c107f54f3e45c871ea6d70d1c9b5538ba5ee189a787ce2b0df63c3c9ea8bd90876421c441846d10264f3c9c5542b890250aaa71c34d08060bec0a6801c9beb0d3c6fa54579a4208745ec5425a85a06b4a264f0f80ce3c3a7b4c54b09b61cf42d494f89e1f1bec1e68f0f17262e54a128b27068238ac35986b50d9e26c47b489f910320e2c29480e506e13da65c08b890d4a521c5c78c71117238947b4862f0a4a3402a12cb8917022e3c3cf86a5290e299c56e92d118e222e47128f152b1a281c7b4872102da156c4598915124643145e58be91bae27fc4f088190fca0e54169830ea5a327e440c8f9f872a1c0c5884f0f8df61814a77945729c61a6c78786652b7e287450d8a1f1bae22e471b92d114be2a745be8b8b17222e14974901f1be61d2c055871f0e421f8c2c28557098a14d40ea8f9ea5a31994367834129de330c1c583710e061acc35a953507160062787c34129de4b447874d099a12213a968c6cf0d6a0d04a74838b242201bc9689424a9d353bc40c89f718a6509442784592931538e6e19456a9af4bdc2f552d18682053c9688bdea9a3141426d54578e06515a787cb8b17222e14974949917be11643178f0f109d509635a86b3227a5092a65c6270c4a051c29f8070a98713fc70754bf96fe52e65c38e0f171952d6317949f8a4a1892a2bc6fb29de515c715869b10261ad49c5814f2932100c86883fd0cca09dc14f840505de527c5c58b9118022e12a4fccc307160e02a4cc14f17be43441fe862d25ee060c2b88662a7171ad43598813227a4e2aa48c27707f5515ea2b846d29ad521697b85e4a8bf11b4706545788b211b48f1544f87724ceaa26c01b20b944be3e2912ea50b4a1410f54418a921f0c39e440988461022a1ac42310614d8e3de88b6a6034d8c98053e5a1a24bda45fc1f7066a08ac45f53d18a8a007a9e7c14f07f949ce0379272a63b531ca655301a27a17e28f1cf95205627dc6598c5323c54b463168571241e4a7e44d840105e20a7a8f1d481109e3ef48f191b315922a4452982b116fd478e5668a9514ae0ac45c351c7902a44f635986b50089407e5be8d8717093ae600f814d0c5936e65be8b0d16e636e45914dfdab7a34ae5a4841d16452fce86c94ca94ff2e4c59b8d05169129462a58f7087ef20c441694cd07e21074a7443f1963e35245a24027804e4fea1bbd31305263bac111810d864a4c4c16740ef857e1d0a013c02701de187c30e857b07ee043433b86750cf20fc428686ff0e1617d472c903529f20ddc52882a1102a0cfc27e4a518cc601ac0c08183283a0ea47a8437794a20ddc5ec4a518cc6060c6fe43f181de187c1fb92f709d60fc452847fd96162e345b88b3516422bcc100839309951b6e98983fe8a2b2c045aa8b51167a4e3c58b44fdab46520a150c8771a550436382802789fa19dc013810d227a13742768665279e17ec53f8b92821b13f415083f701de187c0868bd9004e46941bb913d09a6199426e85150e1234c436d8b931c8e407a36dc6650a523a1426e94352b5e359450e89b919661b1c40c81f51d711456276802686ef10ec5f942a181de04345ec80270cf619f44358515003e1f2494f410da27a13f401380ef0cca18bc26e810d0cee13b49e785fb295d0436077857b227a198c0c1817d030201ac27e8027004a187c332862f07ee137433b82a128821c241108dfd0ffa0432150c4fd0cee009c8d280ef0af644f4331818302fa060403584d3004a) (ReplayFast.packedGroup 6 0x22ec7e4890f12d638ec8e188df1309357640c89f718a646cc4ff8be91b0e27e46608ced18e21ec48a2822b045a330c1a88d5d091e43ec7e4c1970b2622e4116803f010622ec4a5896b08d2470c7f989849abb19943028d5d1eca2b626aec1970b2622e4638803f204e22ec487896b238626146ae88df91be017c1418fc8a387164c8c8c4c70a0543ee56c833f074649027f9c33b07b2406c2628bfc9abb0f341e78d6d29fd237e4b8890f11bd26ee1318b050f620fc4742943d13760e6c1cf8b4115da0cfc9f88b9917934ce42be8026937720644ff8be929250fc61318e850fb60fc44148d5d159a2a5452b8b6f16f22c7c584909704020e543a38819004e27e46608cc50d8e26ec2b38b5509c23a4c5a2887917920a8c7f98bd9166610cc4234bc9872a1dac4e889d51166035487d8bc906bd3a4e1008395103227e466086c709c2425c2b389ff17d231fc8e18a03114227dc6298cc523221eec749846329593a4e1ca88b713a21dac02d92fb066e3a4aa56cdeb0ed627444ea88b71166469c20d8494a32308041ca881913f2330436384e113fe2fa463f91c3072a20644ff8be9148a1bb437789f718a627e4661884f0b26065c813901b01f246426aec26307e23a146ae8b07163a2db484b8201072a1d1c40c802713f233149f189bb8ca617ac42280c7137535761f88d311ab94fbe3fa934b804e179246fc8df001e14d438f87270eaa4312894d0c50e4d357681589ff17d24d2a1f8c26307e2123c6ae8aa115b22dfc5ba8b87161e51a459283951032330c8a289ff13ee08b45f48c532252361a6aec3f1091e098c7428d5d27de2dbc5bc8b1f295a2c22a5ac96509c952b61008395103227fc5f48c7f238627e463890970eca1d9c52b8acd091e1f6c78f8313916622bc49188a906260954300804ca927330ca48d51b0dd94fbe74293ef0b9a3a1430287b1292652446608c7111724fd46e68ced1a9a35b46028565056605b46ef895f12ca25bc0308077229552463d89490a9271ec45628a8d160a2c6c1ca8819198627fc4fb8be918a6361c9dc9129a366164c0cb912919fd35766ae94f09f731eec7dc4d5d9d0a35749f7cb07163a4fbc5b64e3f938227e450d8d7d103246cc114838b1c7d357674287b11aba52464e08a1b1b0e478ea8d884c9abb1ec46608c7111720004a1e8dcd1ada1d44a3d84050e420d1c23694908ba708046e643f184c63a1430291e3205627e44ff8cc111722fa41f88ad916fe2dd45c394ff16962c3cad39469164a35f46c394fb079a11846ca90970b26409c3638753121e25c425e90c50a6a2ff21f8c263205627e46628c7119823e5474285d31aba2dbc5a28b1f16120fc49fa841d040218bc26e94798b160d8a6aec263205627fc5f489f918e235749a5c7b11b0e546ca944f65917231c46a694b51809174e131902b13ee314c4fc8cc518e233047ca934b1aba1ec42e98e3b295a2d0457f90291629174e131902b13f231c47ca8cc1198a4d2c6ae91e328f231c46608331068e27ac7518f650ba62caaa3cc2631f2a40ac4fc8cc118e233149a589ff17d235746be822923c611641c0838902060f2a9a5ce8516de2d1458f8b0916aa0fc49fa841d0402177c1b14d5d963a2d0c6ae8b6ca1134224a05532f820e46ae28280489e1f4d841c14be580de4d2a495d32f1d9e557236cc39b073a2b8229fcb310f622cca131c26312561b6429f94fd0e06520a495c53f1726098ca928b4d17ca1ac43bc8f0f0dca2cec0fa8d0f12562c9a5f2c70317c9425607285ea9cd7222c47d823097cb39ac5f286cb1c8d2f9637d826317ca436432b8883107d39ae29f8b4d0df62e3c588830d17262e045c4879f164e38644ff8e370fca1d1c78794829a1f343c8d5453f84c6549437d94fd0a7e1ac43bc86e51cd62df45c587a7212a083c10c92c717b2150c968c83f2802220a84acb37161a42549688000a12b2cdc5c58b4917ca38ec22f8d0f144656145914e6b8e065494131853f0ef21ac437286fb29fa39ac84a92d1888646ae10e8bd9220142563bc86b113e61d0c2a194010ca6561a735c6b117ca0b24687821f06922052687c2c90ef21ac410a90d90a864b1a29fc7031a1e098c29f86d929fa525a29fcd0f170a53f459b86fb17162df4a778b4908be38ec50e8a1f1446375c71b88a11afa08a47358b23067e14fc10d94c51c8e2fc463086b32a6914fe5a48b8b04c65494586830d0fca1fa43a385af17ca101486c8493092e195c2c0838b073206bc29f956b15ea08541b5812301f626ca735cfe90e062c32687d4fd04c65494735833f0db2343c1d2821b06e2557422590d918f2195c37286b30d6a5484a9a853b1ad231849578ac68db30cfc1d1844306da1b6410e8bd91089343e7358d0f143a32ccac04d0fa9fa1beca798d651cd653bc6875087965638ec59e4d0faac6560433289ff17d2343a735c70329fa098c0e0958697cb220c8434a7b961236945a2498b939e287a131c70304c653f437d8b93131656dca41498b96222e5459d8b8f17022e24a43898b0f3e4d6c19f8b4d074629ec6388f151c4a10143178be506dd29ee3cf89c114f6502a5f2c6a511721c7c292952094f7277c4fc9571048a20624c5cb2728f231c4968464b8c9a192c4554263aa4a524cadd8263067e0e9484a4263931656eca4986b116fa1bec5c587a729fa)))) (q (q (q (ReplayFast.packedGroup 6 0x26824e9c027262643cc3ce87ef0fe2213c22c84b09377009c34e826304863a4c4ff8be9137652444e9869d13fe2fa488b89f9198233b463f8c71109e46ac000941517922c4c85e8f1f0cde3ee28d5c84f0f3a1994a0b92f7124246aaae5c601155146ae2f48edd01ca46aaa49c60115c9524698990f30f3a213c22c9461868e569a879d3130cca55841f490fd064a0a4c490946087d34c4c97b90f306ee0c941f449bb93fe2fa4919869d222e27e46608ced18e2009c74989bb16962ae485e91230cda19bc5d58bcd1e3e2c545cc89ed8c022b9a4ddc9ff17d2009c34e8e93073652444dd839b0d3a27fc5f4911713f233046768a03114232cc4f695c729260004a0a82b11625524e5cc9492ab8f027404f8498a82f189c76a90950bd654b4a0b549393fe2fa4919869d222e27e46608ced206e31c4891931ca9230e6c50188a113fe31fc12182632922027404f8bc90932483c1a084592b4d52461cd89ff17d21a7488b89f9198233b465989ad13a7212ca4849ad804e090c7498665109e1e74ab094931daa2f7c87e8921135a0ac44e954938cca21fc97b82930e7e204c87982c529262012ab0d20f06821794879d2f70526571c3a04e93a7c6558412190f31d25572698795bb8ee62112ac0c001165d43ce8798773004e56027edc69d212e0e6c91e89f9198233141ad900b188e106c2b38fda8b0f161c3765581ab8a17ecadd9580ab8f188420055bba47a32ec4fb8b2b18a6214422c95baab8b1dcc2a185bd0cae1602ae1c5bd0b0156ee1a393cbab4e4cc49e5517ba1b22112749c263287a43cca568e932ac2090c2fd8b5b167a45ec1c58395073e2c5c574833f201e56ec80953c393f227dc6608c712246314c85e8ca304963f44428517b948e2a1434e8819198627e44fb879d0f763304638912318a6378c85e885108b22b6c59595c300da01bc3ba85430b7a4f0c2c08e3d10261adc31789e51062053c8bd55c3950a291c66187bb103227e46389123198242f44fb8c5310a22b6c59584590f3a4c4c8ac8b171bf21d1c64c86010532190457455bb8cea4d82ac2c97d0b6d3a4e34e956104c6090c3ed923d13f227fc4fb8a01198231c45f48c53135633b488b9233295a3a4c5ad92592246092c4288463175622dc4be8ff49d27123c43f923d07361f6c6618e930f3a01bc3ba85430b7a4f9e9f3880505ce1d028acd339068245645d94e93891e1a744ff8be9222e27e46608ced13ee314c38788512b0a42f474955ada41e0d04ad3c3fd22b30fec0a39158ab0b123c4ff8be924661a7488b89f9198233b44fb8c530e1e092c42895851d2747b47498b24ab0b31c48918ff2ab0334c459e42d79c3a213c16b82e1049949663b39258a21f199488755618cca42a62fd86012151547e2f8951787460cfc283850526c22a7ca8b4a058d6e2812a7ec5f10be6141c28281072a665272a56c5fb1579524e28885f0a63b19b43378bab179a4a2e3248421106148ce11687bd249147b622c94ff0682483c1fd8eeb07fa0a4c11087d106e527b650188a113f233044f651eb8ad21b0a8acc29300e144fe50188a113f231c421092331061448e6388cc10eca45649355117808200fc3794bc995620e546d443f1884a44fa121c2631d0a0fc41218b6f29e2445c58495ad10320e2c1cf8af1067e2e645e490e0a22f27e46608de3173243ee3008af0938b191c4e24de389ba378c0134ff5979a16dc32481bd0d31351615e8d449fe748948d849ed9bd627b24ddc84b2925250e008822b0a061bca213c4e30eca1b0a121c3f104c6090c5838b6d1376250c2138b7f1fe634c442895611685250e4fc8a1b103221441c5839f08b22bbc19f900e884f294c5488ac906a233046388dcd217635346b681ff09ba15940b68427143a32cc40c85d9073e2d4c5cc8aee884f225c4a188ab109a21443db915d1fa2118c21349bb96da18147e489f913762dfc9f1865327de40927f9cd3108b2558c19f84392436324c0a78147197e34845ec8653057a4c727e4c66510320e7c89149bb94a62a445648cc118e222e46e690bb1a9a35b4159856502da0184455897908d23014337915c88d3163c8a5424387e2098c74286050f6226ec1218a37155a11a44268cc31be628741148dd71b0e38fc5878d3115fe0e744038ae09c7f213450d88b918e228744dc92871b9a42ec6b68c050aca0acc0b6858d1fea452a234caad14ea19942348d3115fe237c1ce8a6e91bf1ec440c914513f227fc4fb8be918a6361c8d9859308c2065c04188bb11fe25ac11891c303ae2612234c6650f622c3c7b289c12515090e74288df07360e7c1218d3115ce41dc8f68df284870e2c742824308d238fc56c4243873e1ec44268df3143a090c4dc8dcd0d8e2bdc26e8b99288511a61cd87b11d0a18147f989c11436361c8d98fc9136a2f744e484689fe719941cf8c71222e1a146a644698b2611a416e8bfd1d6a1314281853512e225a2234c5930082065c04188bb129625ac23491c30a06249426283d90e4d3f26332839f1afa090c6e691169c7f0cfc71f8d5d998231c492048df8f620d443028819228a330c4fc89ff13ee280c6608c7f17d2314c4508ced1b0e35744148d3111be0154029809d00ae027c55c906b09360cfc71d81f5080a10ac1b68945074e18048f548dfa366065c2c988b9045608b401f87b1204e) (ReplayFast.packedGroup 6 0x1a2459b87ed1fda2d245379339062617942f492f701ca0c944d089b28fdb199418985e901ca1da67ad949c8d1329bcad695610f861f14240944c81af090c5c88263004e2dcc5be8b0d16b21a243b48b37109642441bb869d084e190c1a88ad5153a297c18986790cea51343e29533136602ac7e48a1d143626446eb8c711946018444b88af115625b446480d70f7629143f640d78d3a250c447903109c217f406b85e09f93214422c83a3153d3cce19f83a30701212e1218b7d04c62dcc5868b9116b21a7434483770ed22cdc2138ad5153a297c332866d0cde212c142806d0a8618b45d9d26f0be5212e3368ad5153a297c22c884b15b6283c6eb833f074649241148380850b1a7414287bd138648ca142cbab117625ac1424377a17a1d9c1bb4285921e1c3c5e681591946105c3318a0f1412189c6eb893b0256250c14283e28ed30d042168e932b5a2ecc1fd85430ed2053414c86b72882007a749ce630a921f0c71e92ad0e8249cc9608c7a9cc711bc238944c9b7b1f0c2dd85071e651a265ac8b91161a2d243448dbd1cc62cda6decb0d17222d2416b869d0fb60d043218427130256b403785430b7a3a4c3ce87c30f8a2134a268a1b029a31c46de4e9390fe4f9a4c0c64315aa2a7452f845910a2287450d8a211bae31c44d59233244a01845e6898117d6160c682c48108fe51325f5cbab0b6e2b4e0dc86988d132e4401386650d12150c2de85810c5e0c4c316812b0ed22cdc22f840d19023414504879d12761d0413b83e28ed338f40a789b28d1319945c882d716b2009c34e8ad5153a297c321866d0cde0c4c21387690d122cdc6408a151142351c52c4689ab5a1a24483476985ae287450d8dd718e248cc98e468995aa2a7452f879d0f7a2eac5e6815900e2198c4908bdf1365109e3b2842706ef2e9c6bb42d7a17a2e9c92c424384c6090c74982d7160a0ddc3a387730eee3ca45ba8cbb16360e5440c89f918e22ebc0438b411f722cba1bbc2d704c6090c7498a6f06ee194c8bd95c92b010dde013826305ae2c145b68a8d158a3a4c2e682430e1e1f6c5ba8beb163600041ca8b2f103227e44fb8a0318e2331462988a11e3e0ddc66183e9049621443de8b4108c62eac5d7841d1a9223144c386470ed207f4183900b06c627d4569437784c60b5c5828beb16360e5440c89f718a6090c7498001165e009c53786650d1243cc3ce884f08b20ddc4d6d2f721f91a2613182d7160a2fac58d83951032280c45089f718a627e46388cb304863a4c0008b2f16ea2a345628a4f14de2d044d68baf1a9211843448647249e4c725f5c2d704c63a4c0138b991d392686148943886271adc2a594d085af090c74982d70ca61dcc9a542d784863a4c53787db05ae26843a387771e5232ec0008313160e2dfc58e8b3114da3ee45a1431384c632ec00087470d3a3f247dc831320562fac6f14fc99626425c57e4fb9828e10c49b54cbba5ee274e07685e693430b5c13182431d26009c4e98b0716fe32ec0008b1d166208041ca8819198627e44fb879d18e23314629885107d211645a189a1083a51e265dc027173228c63008aee93a7098c3ed82431d2629bc16b80270626274c518800115fa3046989846d28c10fa6426879d07d128c65cc860115c1274e13187db04863a4c53782d7004e0c4c518800113a620641ca958b1793468458949d380021f6c5378313091e27fc4fb8c7f18a62f24426879d07d251ec5899415072a27fc5f492330d3a445c4fc8cc119da31fc6389123217a274c78f810b116632ec45743e994de0fa42f24a31804e0c4c5cc8c1110320e2c2f48a31067e5064694cf591ee1304634e89f913fe33045f48ced222e40dc4fb8c5310a211648ac95cb13a74f0ca494313862628dc53a8aad161e2bfc3008ae1173240ac7ca952915f627e465987bb0f7a0ac4638912308c6496478f8bce86271a742e689d3000240ac7ca952913f227fc4fb8a0114061eec3de8cc118e231fc5f48c53135622846768bc9222e304458a8b4b04023c7c8ad9083062532ee49188a9009a40b2608c85108b23314660869d0e1e118c5d588b7118a261c4be8c1116722c94a7d9097188e3f6c1a38567066e569c3b5840500b60c1c8e089f501b130466609123217a3fd24e9cb9913a648f44f649d38d3a27e44ff89f7198231c45f48c5319da445c125885108b247b4ad69123217a274c55c8adb1651274e65d9492934318bc97b88310526101464c42d784863a4c537866513a6098c1218e9314de26845838fc913ee314c4ff8c7f13f231c4337866d16fe009c7dc8d29166200046518b991546179457780710c5e0e7c151882d0eca38c416b81f5182134a6013866514de43cc98987ef0fe21f0c3e28ad71a5217ca7dcc2431d2629bc4d08b7f160e2d0c1cd8fb91662558c206868c9f73090c7498a6f13422dfc5838fc913f231c45a19259073627dc6298cc11966294c5488ac9135a11642308347263a569c8ad920f163929be3ba85430b7a13d432885809343090c74986651342274e3bb92f727161f442f349a18cca26843008a6e937727e44ff89f718e2448c5f48c5324b2495498e49a1804e098c749866513762874659923d10320e7c88789a12026562a4ddc02704c6090c7498665137648f440c838b072a0e7c88789d3252e26861c58b99146217a4a0c85f10a0a)) (q (ReplayFast.packedGroup 6 0x17ac84a879d0e721cd4075836b13622be40f9839d127f08a48a247f1972a10146b68b890fe226b43bb8243127e38845ca4c8d8c42053ca9889b08fe32e542028b5d0fe232343a38643106932365ca84051ada2e2476a893f97be26c48c389808fe3457c5ca45d9a2b2283c4aa893f01ae2e545a6826316ee2e4c5338add191a176459d840d1e9a35b43a38f6b0eca1d9c86f85cd0c4e04ac65188ab115e2f3448688c7123a1fc4593955f20520ccc38e937b216a55423f8c6250a86189c76a8027282e1fc439c85eb212a1f44a1c89b0a1bf035c5ca8b4d22b2283c59d8c810c862d723dac00d067207441ef83e508ba04f22ecc26301ae2ddc5c0869d22b2283c64689cd172a2d345c98a6715ba0f349128f6b1712456c5d7882f164e107c0b683410bb2437c31285250ae6301439280710f6a0b2c1b6838b103227e46608dcd0c8e49fa2ecc26301ae009c2f285d8a4ff074494145d9a2b62d7438485d927d948965ef8ed513620a6c1a68eeb080206940a38f29130132365ca8b4d172618bc8ad8c81191a2cea8acc0d722b22e4a8adcb9522b62e4a646cc8d0eee26b42944c8d848648944c091ed136215246465225829a14a49c582931bea10041a689b0a3db26049b389b1053237d28d5c34d0801456e7b5882d141e456665987091d0d443e79889c0a1e70bc41fe5085866627a282ec28b07f539fe3298d3f247220fc65f8e7f02ea4eb2816c9c913693e4e79487c51f253cc66608cc51e62261280fcdc1069e20527fac90d2189347e22c845f1a3e2d227f9c3ab04de2a7caa44d1f98ca0eac68f4fdb8d8e159c3b54fc982ce34ca7dcd0951f721f0c3e292af20b93ee62f5909501da5484794897f0a861524a0b89b30d725092137c34904dd3e762a5897f028e19543154f879c3e51d2749c1fb2aa12b6e70b8ada9c1336545d390829bb3085caae4db98cda19bc6518adb11564d8c4274d7ba10622aa4c0c6b92882260400e4cbb804a1adc9ae49818f8a54ca4bfc6b70a96136c7048f7681af1c2406b48dd84160a4416747f78d6e152c4fe45d7966232045a145938a8638f2213c543030201c21f4c45908050dde1a794992536006a142c1af0a861d0a121c6b70a9651048978eb8835f0d04954807081af098c1218b7d16e62c3406b87470fea06bc3b9878b0f122e145ec87b1050a213450e89b91bf22c8c86c8842850b06bc06b878b17b21dcc3fa824304c619948fd95050b2506be121826316e618145c883e90486175c59b8b9104c6035c3fb87f50e8e2c345b98b7d15aa297c3ed87771e521dd40ac828524fe2d2400088dd035e0ddc65d8b5886ef1a746bb8643084e0ddc5048a13179a314c4d5897f0d32092c2db48dd888235ea142c159166e2c341428cbb00010a163328b3717221a7456a8a9d14be2d64336866f084e0ddc7e882848baf090c5c8826316e618141f482431722035c3a38b0d04c62dcc5be87db0eee3ca446e8cbb16463ee46fc85d7169123761318b7d16e62c345c888dd02b21d1c34e8ad5153a297c5ac8d770c86109c1bb8a0f1412284c5e68dd718a626ac4bf9233049626024a1c18b0d3123760a381590e8e1a7456a8a9d14be19949c58b590cda19bc6bb842706ee283c5e68dd724662eaa2c9c8e5166e2c345b98b590b2634c45a4459396fa2e143d8869d15aa2a7452f8e3b143a287c51189b9125a375c46e88a11ade283480f8d7d27722c8c2c982290cde201c5d58af5179a0e6420587e681af035c01388e504862df44a18b850f6236e44268a1d1bae407c27f8b590bfa2e7c57a4beb92fe2faa6dcc665048642445ac494381ae009c1218b0d04c62dccae289431b72194c63a884522f62d242f58b2302fe3e74038843b166d36e606b8d3104862d6413180d71286009cae28b0d16e62d246dc8b371f3a2c8c86c917b10822f643f789211bb238fe2fe8af49bb30cfc1d3836f06da037415e95a29b73090c06b80272b8a36e41a393cb035a11fca2685490f864be4956829317b136e612180d7004e57141a38e932795035e121826316e618145c880d707d30fa45be8b850f622b5452f8e3f109a376480f47ed9382286c6be90852365175e5d38bae87d3098c5b98b910cca2df45c287b11eca17c44e084ff203d035e12180d7292e1fb4131824301ae2c345b98b230bae250c53785cd1722009c5be869d15aa297c98983e9143a286c4dc8c711b7242f478f915b00c2259427284c1124e0cc423695a68fdb098c12180d7161a2dcc591894316923e743f68b369d27120423f944d0a921f0ca6c87408fdb1fb433c8675289a1f1414c912f08fe397c3a049438cca1fb62f98109275653f22ebc24301ae098c0138b7d0bae250c0008b371d261fb418989b31cc7053c1a7949918f6100c6dec6790532006a4d0c6b9069a3e1a4c0cbab0b6e469c34c494384c6090c5ac8b0d16e62c8c5c88b7d0d3a1f6c5a48f9d05ae2cdc1a383131c561ae4213898113664e440a7884b9de208f22ebcb591722009c5b9869d161a1994000842706ee19b43378b37062636f42eb8e630d1226cc3f6ce3d1dd6150c9894689869e52622ebcb2304022b5454e8a5f169234ac12386890fda26e449685d706c51fb616b82010d3a1a244968dd723ee249c1b1923309c20cdc06a92e28d13283c15884611fe5035e1218b91004e2c3406b8b9915ea) (ReplayFast.packedGroup 6 0x13acacd8de32b6a26d41a68c532366009c038845929d112ae1e18bc70866319401e86570a8620fca9084ab1e392f1e1e1804f178e21145db81c5025203a48af4bc78ca6457a46fc0d711be2e2c5e39219970a1d245be94ef04c61c340278a0b23db41dc776515b9bae35f246fc0d7178e53bc132925901ae4864131870d047e09945e38e8511be013c03191ed0e8e0b3475b80710afa49fca42915aa3db035c441921904c61c3411f8265178e3a1446f804f00c64a0c5a2874923da20fa941c23f009e53bc46f802724fe38644fb8c531c7620fc32b91ed261e1d24599527f963e1d2452a91ed0bc9486606b8bc729de099490c925996862c741c89225a0ee330a90cc0d704c61c340318265178e3a1444188410e8e08fc46f804f108647b63298a5522b7456c8f1c5fb1679456e8ad8e1891bf53bc5688a9916f62d1c5908b830722237a735c7a70d3a2c8c54e8a5f166e117c1998e3b143a286c6eb8927127a337467184c728d60f7c05b81d505b639aa8d8d30f0cae20fa8c3c84100c5282e50e8a1f1372375c71b8a0a978f018c8c38bc7176e05ec13180d70e1a013c6e44bc781ae220c5e3883f00c5461e5e3806301ae220c421515b8f4e27e44ff8cc11c6e2fa4505c7e30b5e1a743d38de31415416e5db8844978f018c13180d70e1a2f643c0905b22b60afc1628bc70762013c135804f046e011c07d8127153e067c921515f8bf62d5a8adc0d700c6220c32c8f24a2b317ec595505b81ae018c4418bd90cb20b247924eb391062b5a132c06304c6035c3868eb30886457c82d915b108a3adc1db826511820db41ba83451c9a0d0c078947f0bc909961329186a0b7110c8ac88451d6e013c1db9227230e416c1b68e4d23de499422884d50a35461e10b820d00e215e42be85730a3618ac2828e031ee1457e0318eb304c6035c3868ed922b60edc8c3844306da0dd41a1915ea30f456c1db820d1a46457e22188450efe2edc3c089cb01c22944a9049cb828e272c0d7515b876e110c3298bd90cb2085ca674ed9876e110c0279159108a2edc0738ed8a2b3195c5ec821727fd437ea4f90589d67018c06b888304c61c3456b90df1d6620fc4218eb7087243645fb9526a1bf195c5ec90d91bb1237e46f8cc29e0b16fc28d4cfd867e404c403900f0cea19e45634ad7a57e47e2158ccfd16ad018e13180d7288a0ac4a0982b104c6035c38680632026040c33a86791c3e4d9a4d6c9fd135926c6638882f06aa3c12031c2b101ae2e3c1318b77172a1d6ca228b4d13622c9c70c806313f126c615880d704c65114a0982b104c6035ca22870d077a17ec4d88b5c8563098c56b82b101ae511438691591d3926c691380eb173226c497b4ad781ae0ac413194450e1a456c86f826301ae1c34a2282b122b62b5c80981030cea19e470f921895af22749c381030cea19e470f8ad6a2b742e48acc04f2026040c6e881a10cea17d470f801b0a0a007402450b5973242d427591eea1bf28c444e9036a173180457950b59732489c9d193f0a13b08d49b84cfd8bfe2bca4ddc29b03e50ac606b8263288a1c3485a82b116e22db45a087a71376330c1c5839d072233f457649bb8f4e2dd45468ac5149e26ec40c8e191d3a0e2c67ed09d163526ee4fc89ff13ee31c471b8c532172213c2308cfd26390ac61588b7b16fe2d0c4dd90df103218041c5839115de427458e50df8eb627e44fb8c7118a64964416884d226e214432386490f5e118c71849bb8cca4e1a158c2b1171a2d2c3d389bb164a38644ff89f717d2314c8f18ce293770ac44dd88190c020e2c84e8af693770ac434e89f91982378c5cc9036856322745688a5b15322d1c86f8b21072220644fc89ff13ee32cc4dd8c7122462fa462982b10496496478f92552361437e44e90df103218041c58af3213b03ac027909ca1bf227434e89f9198218046f18b9915e542d606b8263288a4f8ca1e85fb04853e7635c81f29af305e40bd836e991b3b6c8f7424396ae22745ad40d78e12090c69880d704c62e4c1218b1116ee2e0434e8b4d073620644fc8cc11bc6239485a42438e12090a2ecc0b101b1090e06b8b9304862cec6bc8001191a4fa2121c26301ae2c441218b7717021a745c98d79216a176459393e1072a425c53788190e8e4c4c4ff802717d23e7433a867923d935e613180d716222e545bb8b810d3a2e4c5a691591d0e0e6c50789f9198233146f185290c022be45cc8b27083a08041b180c7089f35e46a44243889e34c438480d7216a090c59d844f17260004646cc8d1a7f489ca094c8d81ae000497b8b930c022be45cc80eb077226c696a80268fe313fc66f424381ae113c1318b7717021a743f88243191a2f7c9128ed5262626c42c9c7750b25090e3f880d7089e098c5bb8b810d3a34fc5ae92f70ca2090c646c70927c1090e21787770526090c6fa810d191a26c410594e5080134fe06b903a8fe3035c2278b93216a17668e69412889f035c1318b770fe234fc59d84051726113c59390290e122c42227c0d7089e1fc42ec90d90f12009c2f290b581ae4fa269fc0d727d2113c3f8843b261e1e2401394848fe3113c06b87f127d234fc3fa88448fe3035c2eccb930ca614a2227c0d7169a098c5bb8b9317022e548ac8a0f0bb210146b68b890fe23b3c86f844f106220bc31787471daa18940139347282e))) (q (q (ReplayFast.packedGroup 6 0x4d3401e92cd8b524b329d5cdb3269a00f49d1c7cd0f96549435883130be6205481a81a3020a011431681e50e561b9265dc54b1daa570465d5371843241529a6c97f268e00f2711c50729b50a7635880950a9227f43a28e2305393d9e3528f66a5533b5c95485f293fb15244fe5347a69a219a92cd34710c536ce6d99258a6bb218c42f934785f23a642f98227259a40d2956c10920694a0e0cf81a9024d46c69f5882d106249c43ad840d168d36ce9568db32885437e8d8830e9b6725fc9ae8791004e3a1495692a50e1a4d1c9f1879d0c9e499c6d989cd141e20b4317957927ee437c9414db39bae1bb46d988dea6bb4a94956803d26ba1f349b8539d8c4e4dee0d185f2a6e3237c9b3d39d0be54d8e1db820d06e94d764bf92a5268d4d2e2a193c4a68f221401e886708f611f4960d0350be54ab64bf92ad254a00f496087d30122518c971c6550ca2364e2f994db24de14146c952c192fe221401e92c108fa3b5a960c97f110a4ab4952803d28c61954328927f08f63b5a956d2a512fe1c3401e92ad11094afe19084aea55b17cc9fd94db0626144c9548ed70f9a40d408281a3293a18b49c586b90e5654ec40a52a988f63a6481a4db3809e36ca5d9c06b176539fe4358e7e90cb1f2423d886492ff1bec4bf4fb995461e4a774c4870d12022a6c1c5710c5933b65ec878b23f929662be85e492ff00f433b897e935b15244d6497f807a33b44bf803d10d645c24bfc03d25523ba401e897f23461fbc76b8b5910b642424bfc03d22e200f43f78ed712fe3ba45c88b73166e2d242068d6d142a22846388d8309ba00f442d845916922e4459b8a5916462e6457a8f1307321c24586497f807a45c401e86771dd22e1495687f5172225fc5a44981891251324bfc9c112a6009c01e87c11dd22cdc5be8b730d3a3b5c22c8e991302296459180d71f722e644bf92f715ea26cc7898a41068a03941c593a1042e286252cc953207a2962956cb3717222d246388c810c5e4fba954c87322e14a6e1ca8a72a2e319dc8b852978c3e4f92941d4a5170d49fea7a801f1b253ba67749259a34600f28f6c48910c1468ea6d867723ae17ca8b8d1a329ba3a6633b8e989dd300f433b90a9007a1fd401394db0bd217cc283850523465084a9a4ed9890a26840464df58c4e514c2f54de3817617a21f7c6b70a960fba39dc14f0e7637d2676c4832345098e32a89d281af01aca6b40638cee217a01ec0d7007a098c0318ced1bc640ec5ae86531db2179c2f2857d2b361e541a3846d29d13b6601e806320762d74329934a9bc700f45c980631bc62edc32c85fb16ba044ca094eb397d238dc3d5924905aa1f926f1cced00c6035c0139171007a4fa2676c03d04c62ddc06b8b8f1726018c4418de317123accaaf91e709ba33b2759cb9304ca14a26f1cb4d16ee2e0434e8ad7164e38644fc8cc11bc633b2735c0cf178133b62fd88e516b909963298843107e10e486c857d0ae654842f5403d84c600f45b98e9d04c600f45b6826516de282e8f68a1d1bae37ec6c34265807a098c5b982651d39103e20782ad1ced099601e826301ae1c34031804f04ca2c6c5058ced176e07146e84ced84c6018c01e8b7319da009c2fd85e516a133b6329943c94172db45b887a716e6220c5a08e1913ee314c71d8b2f230e12ac9ea426580c6098c06b870d1db23aca01ec06301ae099401e8ced16fa2e2c57a8e6b170a1d247748a0aa433452c8d8c977124525664ac91b29dd3194ca844e6b99da2df406b8b8b007a2bd413280631cd61d1c5db8659141717f45ac87a70bca179c28b911914163ba43134f878d3a3e1a8c3cbb70cb23b1e5eb88429cd7018c06b80271cd63b1c8b8c6530bd64f54a0085432a413e1e60a8bc10d853b1e01e8ced2a1539ae06b8ced17162df4132806304c61c3411f88831692461c20291b11cd533b6676803d146133b60318265007a3b1c67688df0bce179488c93b099db018c132803d1f0e3b1c3a38bb702b241c48b88ced10320e2c46f85e509d614349fd95150bea0df4a914ced8f4e27e44ff8cc11c6e2fa46768c1524d626543f184c319c6080c2d98061097a25b4281517181ae00f485c4f87807a009c7c385e511bd3e1e01e80631d8f194c46fc5fb1d8d237631385f3017e47622cfd2650b7e167c39e460396260e5c5724527852637d2288cf71020e0312255c657261e2102223cbd9106e0c84258403d81ae111c5c5803d2431111e13180d70e1a018c46f84ab088e0f0c28885fb16a6179c2f2919f2b35111e1e1804f088e1dfc5db865922e1111e1e1804f0a2221142198c65088e150c315952124de0492288c65327c512ae13180d70e1a018c46f84ab007a180c34e83c3009e042c46e85fb0a22179427a8de30f2a26d419082cb1832149c135460381ae098c3868063095600f4013804f021623742f2860291bb194c301c5fb0a231e9c5aa87491416180c776403d80c6237c46e843318ca111c01e86570a86009c2c085112a1d237613180d70e1a018c46f83c3009e23747c3877f176e45c60e28129024e03a40b98c7b0b7e18ac313845122e13e1e46e884500c5237613180d70e1a018c46f8bd90f020c8446e826301ae1c3446f804f1ba2040c80981c31f0d2f1e0a7808e8957035c131870d00c6237c2558b830d3a17ec5ab8653243a179c2f280e909ea) (ReplayFast.packedGroup 6 0x1b3c06185f3020e04242f885070a0a475c81a949d1036122453446cf9bea1b3a83cd1a3282a2b5c83c958f16ed468eab48b8ea153141c282854f10b141e644e95a09f332e343d38b949e0b2dc43d38b769dfb15fc3cd46cf8d9e26fca0e4e998116023c046927e97cb01240478f048e5753bc3cf8b888d9f1cac06183a9067e3a64a9287010d962f94a4246cb8d9e1b2cab54e9981861cac4df8c8d1d321e440138cf90bca17a4666865111025064a8f833f012211dc11e90789d331c2c46e4e7b9846320c114845929362f2a395c0c30dfe1caa614c34318511cae061870b0e562dd434e89bf171a32345ca87a70186364c32785f109fe33844e08cc10d8a0df60fa83a906f91cae64689bf15ae1cac5b88b770f4e030c38589bf191a2ddc6c985f30c9e17c494681092a2e2d02646c0c30e16030c2f985f1191a2164283850523ae2054438881b1cf61ae49d594369cf754d450c4e6b8f624a32395c0c30e161caa6fac70b01851cae4df8d93018617c42f9872b0212545ca144d9391ba030a6a9c2c3058a0dca697ce7b1059343e580935b16792b5e56b8b3a980321c46924ad7ab4a2cd2395c89d0e562e0a4dfc705018523761d48f5b067e564c40a80190d6e54d2395c7b1067e3d944e08a1b1afa46cc114845920f10df6809822483373f545bb412d96aa1ec45ae40c3825a1c0c4bf80c31716066c5c2837d17221d2c0968b7d007a1cac96685f31cc24ba442c85251ece273c5088e4726f9216631292cb0c591cae061897f03360df401e940d254a4aa21bec12d0e06030c096803d1a5e2d244bf819b2a4a2cdc5c58b0d06fa4e946fa8b5924b24b342f98e6125d22054198885916464fb43954859861a101c0818af51f3227d21bec37d02590a764508810833704b4a9280c30d62066c3bc86e51a1e56bc35887790dca4dc41078bd9258e150c42c419b825a00f49d1812d033600f414e92a8833700f4061934d0f961f34a26897f007a3a644428862825b030c5be897f007a1c3409689bf033604b446e803d10da4962096c9bf11ba4f9c30280c312fe2e2c59b870d047e2d244df812d0cb2195c01e93cb11b927f676a95410c4d26fe06188dd007a1f343e5914f2899260660c895091bb030c4bf870d007a260446e89bf10da468a4dfcb7d03372e442478b7317162e143a4879f166e08fc3028f6513be1f9417e89bf0c5e189c3128525180a27344e789b91422326c9be8f1503ea0edc202837528a611f40cd84ae937f2e2c5c2879f16e61d243f287e3172252bc712855f141e28444dc89cf19363d9c60382ad243126ce06a8e6a91bb00f44bf80c3166e18145c5870d047e26045a4812d11ba030c01e860512fe2e2c59b870d047e26045a4812d0cae19646c980c30c0a25fc5c58b370e1a08fc4c08b49025a19645b98b850e922df401e8f3727ee2f643cf8dc10d76217c43394a303e2079c41b883b0c5a0b3c29282fd1ece1f9447bc9c913b904b65b98b850e922df43cf869d15aa2a7452f8b911e9a10344df8a0f142256f460093ef061626e471b89cf0502326c3f18f670abe12fc2c2914b12f223dc03088990026081422e812d066e3f1a4c0c03d269a354c061803d13662ed4854898093674d345ec8781018600f44d989fd2a864764a2649b3a69a2f643c089210cb2030c01e93ad16b225fc38686b710ce26cc22c8b49166e2b5c85491eb164651340e48a650a922bd431683b101f6514c77e49819302219a9fbced7295617ca9f7c3050f5626fa109c78f04261b929f6cbd9106e4e7610e86e49b67369458a472ba73a1892061c0c30e5636cc9f353e1966a2bf46d28b28a73b4e743134db3807a36cc06193e10e554fae2d2854ea7cb06fc57853d184365312395cdb30e560df601e91d927a218941be85f2a7a300f48ec86590be649bc316837d9dae47ac083837d27a22fc40224df58ca637d290cc58504fe4864187472b81861cac9f293e78c4e18942d2939ca7cb030c3958db3007a4f8632b865927974b346c953c5889237629cec5f324de01b42f885050a9d1cae4bf80c31b6600f439588dd8c4e17cc8ec926f11ba3adc422472b9b6600f4395883723451cae6d986590cae030c01e872b012a364a8f5c48910cd1cae6d986590cae030c01e872b24fe476674c8ed6a153122c433472b9b6619643958f378126008c2a281510c591cae4bf80c30e1a36cc01e885f1076024c013865917b252cc40a8dc10d7605440f881e70c5a0b3c93285a104ce146a061cdb312fe030c38687790d6254943728d0f13e61d0c2a1872b10b3440431382c90e6b05d4038472b9b6625fc061870d007a1ac43bc8f372a4a1b9468789f30e7e1f345ec821323d5030e8548db310b2189c31287350e56205442280c3273a47628f5c5f323d63eb6082903490b300f442c91a2983b124c24a82d30312307242cd0a91b6600f442c8bd90f02009c32c8fad102a0d241a591eb862652727d6c8130e6a52dc6b44d5390da354a2b2c56523d531867d68b1a95af2b5c9e28867176a12242458ac7206a3182854cdb3275a42a29e2cbd9107637629e1cb47080e2c829d6c6530c4e518c76a86250282150c5db952ca7573b3c2a752e38b52169426d808e9e6f1f2c79b4db39b6642a2730c0bf1cc218b42b886269b674d344bf93ab275a1f4c0488db32a4a00f49718df4a75b)) (q (ReplayFast.packedGroup 6 0x1b7a13cc27910613d0e7a18d44a59311649645341a68220f29e0c21b27bd4d2e8ca89f4a3972db45a08b0516ea56a45b75047890609ba7b4cb4b208e2e324e5d4ef10a5164e1a086b90536272c9e087c3003a05342008593241d272e3e2829927811dfe76c801d28663ba2293c4390efe149c8e5477f97b234843bf89ca8487090c5a94de5a69601c26b5c54b1bca3da46b594d524c551e63c28ebea8eb01ac10e8c0aa8c70d04907921106de08740738070835f1dec0d75457a8c610e41a083a90d9648341b6945718f2051c86154638d621de4a2b94618dca009c370544d8e6e40d474b544188362f32a1cd0d1053d50de20e9006a8530d1c1c054258df228ba33ec67d2847121c43154178fca395c24d50b3a16637e26e0cdc102b53996584838d1cc9503618287e4895712ac41f5407890e3ba276cced9069e053c8b34ee9829a3bcc048867d1d723ba2a00c70b01093ae62a58eb89db31f3414c8ed90d6e47ee2a587449dfb49cc77e4ced90ea33b48fd5235868e0e0c91a8388a7f7214442684590f3a2682121c24316b94fdea9e8b40945f1ac45174ecd877e3b329f6c23d04361ca29f3c22924894dce1d89372830b05140c2522388f6488a9e5c3c722c1279600d801f003a27929dcc79f16a94e7e59e8407160255546658a0ca37b1ac43b8942c8af315e42df4321864208648de538d8ebe080c60a49b1805e26c2456c7b911594d662449422a41329249045303809e551a969c10926b12fce19f8bf282af00840ab4d51804235428efc1ad23bd20f641e8f44a5771bec95d52b188824b4a910c3bd273d1cae3ed872a9ff30d2c9584437886e488275ed3af1ff1327e2cb8c9e8607265418149cb939601c21bbc14f06ed2f963648ebc854321dc150404380862f920abd30302ad35461a58d50a53f0d0494f44ad895a55fa8dbc01f236d477e048938c907b20f48ef52e780de4b9a89ac67f22694b4e03592d2a1870d04861509b86a2426a8ecc6a923b10436037810ca76b178cacd53ad8d4a4ee2051c33301454eae32a811299fb0e9c67e4f9380d63e4a76cc7cd1db122fe35488bea5ff0ccc97f537d87564ed296ec57f25b9488619f9220a3ab12948ea4f798d723de2432c87310c9084e35a821288d315642344d238746348a959c0952565452e2ac914aa3b713448ed5201859a48029adc3330c86442470d51bd878646f299bc09d013e126a92cc77920fd47663d5822f0ddd42a63d591890ddd36e63d48baa9b2711843de885289b302b4aa8445181864d6c26c85f310462164932937d08a236e22ebcd93166913669ad91d90bae030c92c887709b2208c2f985f107920f042828507266e13f2819c45f1c7640cc6e244d9a152030c26c86270be602fc89e881506f2208a28ec4dd009613fc28e4bb390723cb486c44d9a1522ecc3138625269a0ea419f959328fa205410684d90d752ece85485d724b221dc9ad86270c4a2ecc9d5884502ea11329d5c5730f294cbe2f9932f0be1364e5a3845f1b2542a62eb86570be642a42f853a388be25629adc5d710ea49628ecd1d90bad471e08391c6a66f4cdc42c45d7a6b6175c06185f30be2141c2828859266e4df6358837910294cde7308e830a9e44f499b53718502357a99bc5730dbd4ba610d955ca41b085490652cd9ad633443a152cb87523d1a7e3c6b30dbd37764948ddc95172d4458b8b5715162c022ebc5d726b6030c93192671b734ccc291494196622d4c5a18b1d25d22bba2ebc5d7018639ba2ebc94126b632942eb8ca507520ecc83c4ca587760f14a0e424384862d424a0d2cb26b625042ebc38b2b12404c2eb4941a6b64b2c4a08b3916b62e545a594ff07522c94a0a8a6507922bda4a0d35b25964cdc1d489410c864b324a0cb5d1656291c55e8a8516a22cf458b833308be189c0958ca51f8e24f44a087650ece286c50a8db918694d6e0618822a5970ebc43d92caa69b02ec0b980f0a66f496443d862f0186208c1d492cca5d30ccc82652cda59a4ba42fe901315c94ba61d98000a59b2caca6083c92599175e5988b7f17022d0cab18aef0bae465478952cd96b62d745748b3d162e55f48ca9124a55315fc95452cb8186209a954c57710114966061881ca4330004a2351d990d249647394ee184024cda701cb2f15fa2c4c594938f166537d658d8749163d32367018c8c9b6736cc57d4d93a80e2d5a646c02327d618b24fdc3a904491b2ea9286ca888f2d045978b1b16ee2d44576845f14c90a865ec86590cae0ecc1508c650642111c25c8477038d030e06185f3020e21642f884d50b4201241a488150d72153c03686572ad91b3e3a489fa86fb2e243a48da521623052061c0c30dfe0df2365c70107521b2c723437d86fa030c3678b7f137e2dec5988b6d0eb6323458e91d9010d3236646837d86fa1bfc061437d8d9e2e0459880c306fa2c74385802886fb37d43678b7f16da26fc5bd875b17020df45988b071b2653bc3c8935b004e2d0c5cc85e50bd20144317865101ca34bc2d7851b0a0a50647b8437d81861bfc367837d163a3b845bf8b310186562470d91d9941e24b43858c012b2d3b863678b3106fa030c385800086fb26fc3678b7b01863b845bc8b7f0e962d4c6bb8a0f0dfe26e45b68dcd0e160df2770d5b71bea364a687cee11a1d1b3e06186ff0d9d247648e830e8d9f) (q (ReplayFast.packedGroup 6 0x5132031c0630f963bf24cec67726b9089e4ce8093012a19ec431885f044e53824ced1cb133a1f4c03151e5ab2e2cc28e5c06305f2544a600c67718013a967528a189e6f18b431281771e6d46de6bc81c8a34b55545ab51718122022c1a791689bc337844265169a872100a4fdc9fb16e944765c78da51621443614987770e7d35660a78d5917bd3cee0368f3a9b070a3c2004d599b063562879cb4d20322c421bbc5d106ed41e638f898b109d3e2643b8c2e9e97007c00e949c9e934e3c5bb4f0d8f0221126c2c64f1d0a20d46c28a049c9b16949ec862d029e39349714efd890e1214a264ef58766491a774c5a10a313ae66768af69ce32dec5c18e658d4a1c82730cb7f16ea2e345a58b2521662c3a72cc6b30d6a0232726c6b30d6a023a709c4051b7b3bd44284d6b97be0a5414594cb011935465978b3116762cd444e8b3899fb1ac414990eb0e8533b65778af3113a2bb2652d3f71685279637182cb0dbd1146150814d0d123bcc04542a18122024c75c4049809219dc22894db0be6141c28291d710d221bc93382a1206a121476b868922c652741a693d924c62792502c64f23962dc24f2cced19f22aac028881b0a4526768b8881c8d9711cc43142a181262f8c2438ee9274901a6084946e80930a8422886790cea01240348cb9133a27948db8791194a33dc41180270d96354423a805114d24474282851b24ca16fc2bb806d1e9527968cd8048933b42b4024483d8d66391a2ebcb1d164e2c9494a8b1a82b7034c1b0406980924af415084510cf219d41d7806902b621ec7d485d7063e11d4a4245d793ca17f48f2415ba36e11d454f8a69223a3d6435b854b1ad63bf4726806d00d61e6a034c049075e0a8422886790cea56dc358881502b60d242eb80692a4a267404684750a9628142f7883c80d301a4024483d870e0bbc17b87449013384c416412d825a2d4a3e7ca57152a2b345e74737949e2a345628bce8cc715fc3cb45d7809216b61e28f0c8543012423682a10b5a0d1c1d7900f285208a454f8c911c5644f40f69491047a3d6417482ef08063b4c25b887b04864cbc33285fd15f22bc46f98aee8b5b21dc41e8c2e854301241d78c91021211b454f9429068e403c2eb924704de1cdcaa485450a1218b431281470542198c2bb857b0afe16b450287cf10f60c9c383880899db040c1da9499201d079e18e823904e501260f3804907521aba622c3a91ce12946adb88dc933b000496240498092079c2ba86cb289525065aa85fd15e11746879840081eb1adc2a591a50f8a45a2024c1e70e0a208c67685d1068e38ac1d49333128203d4909901f0a0e1414024942b03e20fec7c48f3d0bde1894931854f0ada148a07ac3470d661ad407a4941868e1cec7ac80f5a65e3dc407a94ae81fb3dc407e85f4904f1d4458f473b869a44322ebc3b3248e52ba2e8c1e70aeb0ecc62244fd8f261b7a223c5210a3e15d42df432f8ba20d72178c8ef040d079e19781e711020bc46669415088e25048029078888f040c1da84470bea144c41342f183ce220412d41e7865e0bc467c86cb09fa0cfc1d482250bae20546a8959303ce4d4a27ed4830e760e2c7a384fc8e7736f490c8b5316aa2ba458b8b2b037e101c9d146cb82060ed44118eab088d175e1d486cb1045111e67e8103076a354407942f1865e114433a8cf90e762374a41832f19f2114433a873b11ba19e4a5782f10bae111c4ce8a509b7b00045944a51962e4e7c595499d865e114433c94af19f20bc433a873b11ba4862178c103076a17d41788d510a0a08ec023473b8d621de440a815b29f20d2452842f1870a0e1c40983490696123417882f923f602321bec62d24f6189a197c73b06fa22043e78ccd200a090c12d8dbd065e19944ce8b81169a2ddc5c78b111712515c593499d8c9e53bc732899d13f72e1c5928b4b171a4e3c587432f868e17c42f9932f0a0e0424a15801d052a08ec1fd832f05f50df639d8e61203e0df2255c6ed16d90df67a48e610e761f3c1a38e2b19f252cca57847f1f1217bc255837c930314545ab437d97022d345bb8b8f16222e24395938f06fa2c9c0fa89fa895752bc33a866500a238ac4c09213103612ac2bc851b0afa39627c4cf8927cb07b41c452138a3e134c9094e658bfa2bb24c0c47f068e3a14a14822905de486c1fd84051fb226045a18df316892606a7789811be62c745bd938f160d2606a778b79163e4f9437789811cc920e63a38839251d52ce71583470be2135c7b881ed03e2141ca1594e307f60cbe162832ea95f19d433c94dea48f0d1c23f9246a957526c6c34f499b7a404c08183b50cf23d22a52cb7b160e528e3a48da4a8af1cac9c750819bea2c82730ce2b0d6a1acc40994570e763dc40a78e610cea19e400d8e6301eb053c6de810708fe03141fe817f01e9398e1d98f0c9cc317c42f98e610b4218b239dc0671cc61cec1214e6380ce42044148e2b0d6e1ae488e8e63029e31ec23f8481236d527e1648036a30f0b3422b4d1b8206346a840d49f0e7642046dec3472026040c1da900f0cea50ac00c473b9c56461c40994a5029e528c63d84011b7a1ceaa52c6b90d6e3dc28c3d1870955528e41d930f0a863402a4fc3471c560ecc7ac86b929222a7c0a78107090231eca4ccac70709524602280470709521625b84b128ff05ec0e353df89e2) (ReplayFast.packedGroup 6 0x6143e086551e5224843fb86770036022c08285f280370614031804312fe19dc1a2877f0f824bdc32a8f290f3224843fb801b29391e662dd854925e51dfe0c28bb5068a19dc02187c127ee3ce476a89da8c3b4bdc30e8f92830b061433b8063008625fca19865525ee19443bf84f909d6178c3cc833f1c8e1da46a987f32a321f1c35d885928424f923f9c04323d6219c40194b10b7649fa3ccd2bd0085061633b8063008625fc73f877f09f213d40c2886510e61fcc3cc86250c5a195497b83251a4e53d4a5888628f3321cca8c8e830b76349c3ff83250f311fce9628042830b1dfc27a84eb09f219dc0218e7f00c628b43f995190f921f1c312862d10b218bc32a94f5030a27f4a588e99271208dc1c447f3945a1dfc27a8677286619548f5886729621fca516c77f0cee010c51695190f921f1c3168d59029a3d2a516c677269127f68fd927e8eff179432886550efe0d1433b804313fa219c3e3914f24fd27f63bf85e50ca219541a2867709161fce952927e89ab1354316479b853e063a3bfc67700c6010c4bf877f13fa0534243879b0c5a218c26a87f30a311dfe6ac814f0efe18b24fec677068a4a947a5479b890e219a3bfc5bb1dd10d1602186770f9247aa0c2c185191a2c8c59b8b7316922df48278b0c844f0bbc1fd4171890a05c20f3c48904760d241c441cb9bfa2e420c2d02b235227e20a8c3b1009e079a0a5c9f92055035e5588da91559023e18e8a2c8087035c02184f909ea054433b8227068a03940c28b9d03961dfc047814b2a71023e00d8f390f96023c97b477f808613d40a8822701ae19dc0c2901e8397072c3cd41858042194c4fe8184844f010c0a884eb01ae089c7ad808a844f010c0a886770efe035c275822713b740d400e8dfe8eff035c27584f50efe089c27c80911db21f34046953306861e6c16682cb1ef60dcc2f186268eff194c8bd911513b5072e16682cb1b6906160728653274645ec86c921d039606145db41518cee054406b80630efe4a942f981051df2006a5ceced91cf11dfe33b81510ca64fcc313467b8eb62c82189cb7115da2c1491689f51681054606b867702a2089e33d877e82a3010c27580d702a24454045415182a219dc02184eb01ae018ca4e8ef90039054633b86530c4e4dec33b86530c4e010c27a80d702a201ac9d5822682a301c49fa81508087010c5ce83128ed348049724313808619dc06b83130ed13eb65ba8ce116fd285e50b8cde808719dc2f291cb00864a947d685f29cf319eca03801a80874ddc33b85e52396035c329865100861dfc2df8e788eff024c2a492748087035c33d877f280e010a8e5c0d70ca6407e0318ef98f9a472c4334e79818617a429181190be526c64d8926a9b831c0c99345a189124de205ec0bd1ee1035e2d084f901ae19dc0318e79268e37049d2951924e939e62d080d71bc74ed464b489f843209b22d0c5e501ae19dc061889f24ca188428c84d58b4213541be489f8cee18b46f180d70cee018c2f2865324ea4e9444f4e4da74a0694433468987863be206bc6771c9a39e427c80d7203e1a228c0c2152405407e3298c791a4139e633b80631d0a407c5c58b73230213749e38b911cf218bc6a153c78ca650a28c0c063203e2e145b98b8b0e9219dc2e6860511ca2e445be879f1eca277c3f185b320c250fa80fce4d0cee407c27584f5230239e497b85e30cfa18a40a78211293939e627a84eb00c618942a785a51cf1460680f84f509d619dc3298625254a153a80fce4d0682179497b84351cb250e433b8b99254a4f1a72cc48520b935ae6b591809c9b19dc80f84f90bca194c344c4f900c64d1c1a38483102a39343e986891cb1010e00f8042a87f1a7c7128d431422273c6068c04a85350a43125439890e0534868501fa866194c97b867700c6407c27583470906205443186bb03da2214147927aa03f50e480f9376a87317a4a1c8677254a018ca1986530cee1f4c73c54398cee50cc3298063090a4d1c1a382f72ae550ce33b86250bca50a69528e82a83f22e47324c0d9bbe30348a54f73a2f643649724f37941a2c32047c921012a152479b808f0e823dcc0728cd1283d4fde76a86250c4e150c0a08f292a59415610e9054913f3b5c42f847d110919ee3e58549113e19ea9fac6530f0256e29d1c86d1f654e7eaab83e4a6bb464c3795353871208a466f52f38e820aec40152e3874e0e0a95ec48325794b16239887310c54af61a3934921a21f243e3814d28994a5663c8071108a0b24370527b868e3abc0c75267869a007414a943307f5498e24493729f2f3adc7cb521991ee1f8a909cb75164a425c58751fb82960df28e5c85f08f622128d4ccc518e23a8ca1f8b74a0870d347b84dd583863752646cb8516e61d445c84c0190b2153c1be806d24dd281640d802720861e4241ac1bd092919f61a08629086a0af42004107837e2bb2031cc0100c621a44378677202617cc0838109254a4cbc67c942125a640d47cd91151dae49141798e850c9e1e7433e90cb26ee063c730862f09ba10145028835141e26e49fa41dd96962c3c5ba8b3903ba2c925e3c38d15c12816a1d8a04935b26e464d467b8cf61f2c2a489ad0c5a1adc5e34179839205e4979499d8d624ae233ec22700de4e9464692752a324dda113d38b25ee3f9a031c227133a3b6433e80632352))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x6849214c5b8d0219fc00e4bdf909a0b944284a7b8e0633aa47bc6b10ef220fc36f857b1a2921d61d98b0890cb21845c946d389160072098cb3f02622c0a12cd3b916ad03c61dd8c5c81731b4c432843901ba03c429386d310ea02e4010934d11ee0d041d48c2311ba0db412c8c5a8da7037421c834127820144369852701e20084861881519ea23dc0a180bb18f20dbc8c28d2110361b5432f85770a4523de1a0843908024a7c035806f0582197c69048758a4e03c4010834108724724037806b0cbe3dca432c0f101ca33e4ac9472b87520dba369c0f1087203946da821d1d62179a293c0f10046008402492e717be340484a8527208903c6861887501ba0d0421c88651a4235ac36983a906de03c49a68eb708021cc471546d38da62194690877908720d049e08d6b0e8e430c43a886910ee03749a68401113609dc22c926d14f62d345c78b8916221cac73288f72b6129eea77884f1436287c45c8e371cca29ec73846d38682219469091850da620526b5c8651a4235ac63c80ed230a1b742f64d6b9ad621948618d2110ea3f1c52c87949f8f274c5db4d6b90ca348421c806f1ad5219686180dd068210e441b92e7239e219475882bd2589219643281e3057a3dc47e392f323ff1acc40a4fc79ee203c4038836f239215ec40d8fc6a18710e442190c323fe4b9e3298048a18710e442088430afe4a441a0802125e63c9403890c301764b9a979c06b030247228ffc4391082210c2bf92910682473c1608eb100e221940c081e3239103761a08439078247fc1b6836f0092039c06e92e3057a01c497988410afe210a971c34108724b8a979c877236f02648db92e582063aaa971d317243535ae1d48d6aa58b0ea41b652c19f16111a95ecc5312b64542948c341087221044218c2d18f21e3c0bb94c7042a4a7a911c8711d17488c914801d08fa3a2a93fc75b1ded49ee04c91b70206144c2fb52758892210277fceff16a149963ab882c88530d7c1ad8169056e10a2733c46d1ccd497e63480009fef1de43588ff6a47718642ae882c98fb0ccc63e401d803a51ca6c6c7831b1948dea0083b51f82216c7d0521d9042208c3838880a4132d743218b94a1830cfc86052039d6e39e28fdc45927cd46de1e0833f1aaa403c0cf91b6a3d715ec1b994c70bc6197a3d9c5310f661c7a077d20103061adc2bd84d101de01c28ebc4f30bd6480437251cb9582006c56e51c5837a057c24d51a98cf217c286ad0af21a945de0358660a29b2e543348b689f033e045ca4ea5943202e475250e78bfa2d6a7b5cf6b172942765af8b690ea22d8a848cb4b0c762cf2821c40d106540d65ca8f991099407e2f2850d173d302611c8c089ff3434491b83fc9f2f483c27a8b989ef720b4418855d02be4bf27a5c34f07f93ce659a8b2f19c62cc26c1c34d1b053c76a9f80709df31d7491d4ee997023b663a3926a9daf0874038434f869e410a76ac1f506c53afe100875b215d3a6628f85230b3616fc2bb8aa6848330543f29257055a0904a184825904a2da43188b5a9cff33144c28a3906c60cdc444841b1155392e90093289bff13fc8e24bf3a1ce03ac41d8689a1b213d42f644e980e231e475f401f82060f0c02781250d1203740e1801f09d237fc2fb8505293913a600f81031a25007e2748103009e0f0c09280eb003e3e2c38187090e1619fca2285fb0485007e02783c302061a240e18dff003e2fca6ffc20d213a00725f9c04f0786040c092804781ba011c403401f9c3e007a274c103009e0f0c09280dd01d6392c2218dff1ee214142748071042e2fca274c4e90a3e146c38485b90af215dc4224e798afe197a725c3c301ce38fe0e28f1c9c472e2c5be8bcb170900f600d803c9bff08341a1844327a5297695f807086030c0422d8a5c95770e5c19b8aba9bfb03b484f412981da0f0497a81289b5b17045b54da9888621dc4204d6b86820dbc90880ed059601c26acc5cd0091354e8eb85f0952f006c59640c1965a021c58c40a3966e028c59140458be217d433f86810182011481a87cd152d349e35890eb0dca087410a92c70ae201c2687c6530cd22cb2600c1190bed2fb63958b80924324845ab4a938eee2a4c4004bd9858e0b3425a4bb5827a55425cec2771cc92a2e48a8282945b120c43147b58f6a081a4fecaff073e2b9a4edc761229902363e491ec8037006c024808c92ff2a2c59549219a1e2d6a432d4c7291d19de6d28afc811b023400d8b590cee42421bec14d06f921663c38802811b388c33b808d2582006c92f88de8c97292432592088fff219c8bb88628fe704f41f24799a2724a423bfc2bd053d0d1610d83bd06d90c26185874f0fc9061619f80ff25c505ee3a783090fc9023600d804902f619dc048809523d612243e691631ff249d46d6808c82f705ec33b801b16b2024404a848510ce458c1a38389020638fa0bdc67702f61f348f5408d812a30040f3808c82f705ec04a867729b617cc2828c0082f712140bd87c91dad05ee0bd84850122025433b8ed710c6458c179927b110905ee2fd801b0cee05ec0c283451db22d4c5aa9405162e2cf45ab8e190f3e392a22acc0b043201c21a2c48510da218a0c2c7c917d905ee1a084391ad639645ec4105896212dc9899339059a05ec22a408b880e40a2031ce391681010e4218f97107d006e3bf92f70086) (ReplayFast.packedGroup 6 0x1ccc1a78403080211647094377a1d6051c3be83768a731de487581470efa2e442fd8b5b06ef4bdc315854b0e660d3c20093c91909053e8758147029e46ac0c18626829f43ac0a38c67069e1df43bc94a1029e3dc4900818106ed06be87581470efa06bc399862d21d6051c3bd920f06821744795828598f600720d7c6b1035e0a120a7d4a10a9218b40bb814f00e214e47b84ed5908a1b9c2028ed4a22319a4adf50bf83023ac432980e5057a4b8a80fc57f096612c40be82c700e13e5e248857f10813476409838503da0062175c2eb269d2fe6075849107724ca496a8eb0978703aca5d48e58c6a4ee206ec0dd078e414c4728b211f82500419f8103100e403c00c84a11a3923968718cf906a203741e38c5d02063244a0e40dda802037207dc3411f2e4382079d11106c5037607d8b2101ba20a48718b71076a03cc5858b4716f623945b2801b1cd92396100838d083a0d1c5688a9914b618d46a48cf3141e28244078335066e26e449690bf23ee256c85e83630eca08ec33494df171d08ee30a861302ba12fc5e140fb81e603744148347076a3dcc2418e6c81e703cc5c783b501f62c8419f8103100e49ec91b823b003103ee5858b3501e62e3c8718b71076a006c5b280dd168e2dec1c68c7d040217042658b570c5e407c41140f381ba2cd40148b21078221244148e6c81bb2e340798b211a1a03744348cee81e72e34a0083511f8221a48d18b8d1f8221a45c7940116162d1c1c6835111ca2d9433492830662040c1da90e301f6144c1c1838501e62dc422c8229009608045fc8850a5072e347e08869171e23945b2866928022c2c5a3838d16f6040c1da90e3068e144c1c18b7116ae116434e82011e62516a289c103076a0d1c5cf92830a26208a472c04911ca539427a930e81f7008407d8018a9f353d421d8bd71d6220faa7ac8430cba3c92941c383024e049494180e90391539628b8653192e03a482d4cf399e60d6aa70c4dd188d537e241900ea9bb257c4b2890d116e22240308bff0cd6172462054dba5ee17942f393b109ea1f42a6cc0eb2225535638594d4a9af3bb4a8d8d86a9ab145c00d881d29a3208c1e28880a2072d345938f6b175d378e25c84b1033e4742293d1030be5145e28b804886d705fc164836b0899145e28b8de311c9145e3298f890a4e179464b93b1028e053488c81c929a20ed44118517024d534664b85270ca617949d89119023205347c4814703923552a67c4010ba20a7a8fed30d1d621e3c8fe40bf868e120c51688610b564e943e992df05e6063c201843d017e054aa65c38d1762107475f8a0ea98b107458b4ca5994a2d2a367cb1f162a2c843678b1a9d733ae457c54b78ec6107c01a4bc7a9662b9c5e38ae2a96752cc1c9838f15fd52ce58a839915f552c633f92a0a93b419459e54918f961f3400e52038086480ca4853d3a7a62d723ead3930fa94c2e298930aa933007407f84771f4152464208ead1fdd4cf60d5933ca91f19a45a7548596c217045a9545996be17045a844a98952070ca149458a5572cfc22f8b2c818b03147b8508fa11e2c6a8c2cb3b06662c9a6d6cdad16b92b3e4388ace94ef0d0421c9185080202ec0b992e292ef1d246d289df1172301c13b89e1196648f44f388a1271e2c8c589897708b20d1c18683fb080a27d45718a77201d25de3a48da5271e277462992aa88d3163c141891512ee020c3398468a8f31beca3c4c95867e0e0c64a9473833a4ddaa37cb090ea22c129e3c38b1f2a2bec1cb8ae115f64f1c541d00f153e0d24a038a82a8af0bbc11e53c788f211b4588802915f939e64218e7910813d4622593c69b5321dc2218fa31b523c943c08f509d1b48a49158e8d003951364349004a1db039c8765205a40a18527f7c83f1fde2102a25c6b5043d4a4607383a706dd47ae8f588449a4f4a443bc91f9185a00540c18d2681c303847b8543f9dae0db27f5c6b10ee23faaa1cc4b309720bac1954f5183020eec7668f50a86f06ac00e5195a32a126aa19c6d50bd550c68ed85a50e7d50a63e187c5003950868e0835f00660d8c19b841b22152b0e4578ac3221539fe1c682010d3a33046628df90d8e47041af856709c2203c73f54078a0a2e7a677c33f076a403c4038cef24f5161e3d485870fc54fde44584df17994fd61a084008ae71cfc3a285730a994fce1d58c90a2e711fc8b953e7878e208a9f2c093012a12329e9c63116d5138e34e84e109c600c46eb85c119ba1e9c6718927222e21340eb8a1b143e260c45c8e372006184c4ca80b50b1a223c48889730a6e1d246458c071a822ffa120d38d0ebe09029e3ceb710814f063e68c5aa6834c4c43b9340a77319a470a53898caa0122071c0e31ee14dee98983fca06b40d45bf44b7a68a12da9bbcd79038d46ae14d91aaa68f1ef4232884ea64f18d47e5cfcb1ded40863539020a62f11f423d801ca5fb13e46e052f389d6146253fca7f17214b9e37086df043a13ec03848df91be542a962c82d17294a7e5bb866916bd11c6238801ca4db1e845c55243876e3e0c99c8f1ca39f050431551c996b218ec5b340c18c9e522431a80c0a1872ca491e8afca12b2e446f08b929f8f35248ca94369f6f0aec1954f73874e403a738c78319f536d62f4857b030619826b5c1fb001a00cc1ad81691f6d34564ad8a089a03013c80981031b92)) (q (ReplayFast.packedGroup 6 0x3a347014a6fa9ea392c8fc43c7989608ee5698df716620f1c5968cb904762bf430ec3b3243908ee59c8b3b0cd22ca459782d7047615d61d48e6c847708fc59c863516522cbc55a8a7d162651ecaa7957d14da0e346798a0f14121d944078337066a24b48fb895b04760d8a1e3cad30aea0f1c5978ad31bee2ce45988b3b0d3a1874599853f0ea229bc2f284dd0d863a044da8c5309fe17c43328eec94df1d4434e862f105a4a1c50786651cb518761e38ad30c3a1adc2a5952f27124bdc7bb8f93285252bc8a7461d878e23745899115165e2bf45698df7167239340a9920b0be6006433c94af075e50a45948a6d14de1d1c30e87050bca179c28580e310060c640384ad396760f1c5988b2f0d3a2b5c59c8ad3165a145c3298cf90bca48dca9784dd28f6152c3638e4d136a13fc60c8f3895a72cc456b8b3923362cec5988605078e3b0c50e8a1f1bae38dc79c84ff173e2cec59a87a7165e33e42f885f527c2014408487490d062ccc2ce8ac39eaa39321e3d44915a62cc41e383b515862ce43578ad695872ca46fb8cef15862c4a569cc4b00922cb45958c5d167218ec5988b2f16523b34569882110de2cd493891b1142238dc6538afd25064f82766cc5d16562cbc7668ad396522c4c9958ad29d9b0f04a234c5d80922cc46fb8869166a317493b88211c063b349014e0396661e7c1d48e02a4ef52a4a244c5d98ba488c5898df716522b0ca244c5d965621a46869446878f0f1c62e8b3922c22b5a89dc7010dc13cc61f7815319e92b0e2478049165a3cc459d8ec3143a2b0c8718b2e9e6321a47e04ec38cd22902561cb2b02162cc459a869d0d7a28fc55a8a7d13720654496938d28022bf493b838d147a436c3638ac301aa5082569cb351672532c67c8afc952f07ec7988a389293194c96845978cda199c54b8b3a85b3165c16c88b68cef47bc1b9451d8a824b1a116cb2f166a08fc18689490a3a2c4c1168b3924e219dc76189e1080a26e46598c9b247a07d46bf8b36845b2c4c19f8b35061a08fc2478a3f14fa21a459b923d073645144ff8a03045208b471b88a127c21fa43af879908b24a441c0451d966a0c3411f8b2f0d3a0e3493b90b324e22ce44348b370e1a48f44fc89ff198238dc63f8be90d8e1fa412a851d0dd9252600d8b2d10922cd4597869d147e2ad453e87a90f564a0c59b923d1402280c4d588a11292101489d841b083a425c77c8b390e8e1f7445b88450c5e19ac569513b966a1ea43d59283165e1a745898a7d156a2cd44248b37247a280c4508949080a28044d589f918e20e6c3ce830d00362cb42478a3f110a49fc9698d990e8e1d743af87dd108a30943178165227244ec34c52d3867e29f455a8849247a280c4508949080a07d41b69291874e524a4a4c39b061a4e6424d818b12914a0e3cf8b33047e2cbc4348b3929962374589523791ba145a8d1c479075612c28b9c7490d3e36628b8d1232b5542ae3af8419040642aa3d7c7af08c2213a89ec3911b8d43ae1d88d00a1b70cdc067835e9e63202c4078f30993f41ec36286c303f64fda15cc7230e4a1e943d182b8847700b411d4241a0c6327a02fc05f048136164148d84817f006c05f40458036011281ac1532721161e34e85869c9b054ca914d3f9a7e2e4a68fc1a71c99346e6fb8d1e8f671a943d943498692346a80ec14922e13dce19f92909ee34d047c44a9f868e45ca1a5c33f1ee5054e1a4815281cb03947b8414382863dc20a4c1491ee1036e06d8f7081bf037c7b840bb81763dc20a9c34b1ee102ae0558f708047008c0a940218042054a490cb5316560964490448b867e122c340867f158e0e0c54f913d1c8d122e80e848b067e4b4c1c1448b89162b1a80ec0951f1a30a419f93ed0be53e3619f8f730206201c24493930be53b06107870304d936f66de90eb1c2713e45514dbd8ef2053ca464ba1809e2e826d0d14d206934a61a78cf4829f398c0a74cbb963200a45964a41909a55eca4a48cb81ba2bca3bed0e3294d1dee59f85c1167914e67c685f0899f316ca11801c86f32d2c0df8af6829f053c3588815222a0d2c7b883790dfe40721bcc6d7099e208c1bc85f486ef283c0ca8db685d72904694414f867e0ea486d8822820b12e417584b2806b56dc01a40d39f322dfa01ac01b0ef21dc40a7877d21d61dec069837722be205c46f93e30a52510c40b887d0e8e041429c8459006a0f0cac345398f4e213c6848a1b2aca31c40438a54820b1e9caa7882f1d822824629868b109900d63a381c5020a12cc17e84050069034e00d8771029e034c5c78b8b166a2c840f5ccf90051034e00d8779029e1df487580d3275601245ac8b9117262cdc5be949716461e9c321841314fe37846d383c30cca116454f900f19764e0c0f58f7081a71df40698377a5ee2a9a069c01b0ef2053c3be874700922d645c88b93166e2df4a4b8b2315ea1e9c32180d3082637846d380a30cca11641c58cbb035f2a7c1378f70828b05147b8414f829e0ddc024414f8ee2053c33287470a720ddc0d78b8b16b235dc5048c530036232c5c941af8ee21dec875877d035e053c3328779003621f429c83770bf6051c00d874716ae2c5c5ae8e131b7a11648d1882f1b4228228d1c147080a10741ff8b3d05323b24315832b02fa12d26dec01b16ba2c5c6de841d18222cf2709c7470a96) (ReplayFast.packedGroup 6 0x22843628df903ea2c7c62583a928fa35fc202870b16122d1418689f51d522bc22e9c6ff236253bc385879f17022db4583801b16c249fc50789b90ba637348f081f500362d8437f8b6d24fe2854450870b160e0cfc1d48d7f06e2101456f8b43061a27d47548aeea3632dfc5c6879f170d44165f68b8e904f0ea441340dd8036445488283471cbe3d6432992f70ca251745c682931822100406e84350bad441600d8b8f19f22374ab44e5f868e3d6472f50e19e9e164c22c890b2941397e71591152942517454f862b220a00749578e5ea0c30d1c081900f0032347414d942b1a264d942d187449c43138436346cd8f424162082c443020a0db206ece2b1052006c4408b471196037440986cd1c424182366c04906a2037488c85e909a61b3435c945c8d9b207441086cd1409418640980490bce107431792f71a92434450a845923e5388620e8351105244647fc8459090211fc79f801d12a644146388e209e7344647fc459b8b36006c642c8cb045a0ccc5a3904d16ae10741a8882901ba0e2c5b28635076609e486b87fc8b3708b45c783b300510dd61ba821d190a17a41b784f323dd0dd61b88f3906e9136606c800d09b115e627c86ff0a46147c2cd85789ebb1eb43388cc29e9f56b42c985430eea194431583ef28b91cae19f872a9e73204c8eb91ee9e6b3cd4109ceb10892084a79acf3518f203b422585eb0dba13cc33b4f359e6a179211dc6b504753cd627d917a842719747588c79043a084c1b9881323de3b3627986e484273ac410e865d18f2178c1094ea3a3fa0d047518eb10ca620dc10e91eb06e6084e372821304753a8e1a08d2118f21e340768629286620526d7c63528691e1e037878d1b5d1b8e37186e70d6a1acc3c987870862050ca674db98bfa232a6d1cb95169a2ddc5c794cb1621342e928837f2a6d2ee60b981a2934718fc45749998f5636e242ec023069d209e19f8d5d1382286c6be91fb23650c7e6608c710d8620b426e9060863320a47a7849f191a0c6438a8ecc86333d3c414849f191a3ce418c85fd23610c6618f8f5d1e9e20a424f8c8d0e0a30ec413841d246e21240858e851e6a1f6c3a38cf9000208b418c909d0c6a19a46a48de110ba28243d887bd0f763dbc6298a95159a16dc9268bb886330d1c3828c3b29b60c64a57847f0516100c4cc8fe6863301ac3828c3b0be217cc952932f219613fc084837f0c5e00742f48d490632142c50788031bae368a42ec31f1eba48dc7a78829093e32343828f35134a268c6388c5317be493404b8d0b187649c224fc6011d9a127c870480589360bf4402449f90520c7c7ae9291093e27e4638885d1ed6006c84e86351a9248747518827080a0d049459227173217442bd81770cc14a46414885d1ed63d3c38486011d9a0544945cc5b254a4d9a925c3bd29b1217691b831f1eba21744fb8c531cba27e46388f35012e49349458d0aa25344a465b5113884219246e3449f893e206242ec85d21c317ec8d850698a0a4bca42ec31f1eba20a440c838b093e0e741c88ecd104e217402780eb25ea444a7c9c6f305c61bb2724c3a721c137467248830935f21bc4d794b1099d0c7e414831f191a32e47a74d1781be049218fc8291e9e0c7c40c849f0c021c247668993809e404c6e881511f161f260d0801c863f0c7c4148f6b091e48dc7428d171e6a27e44ff89f718e22fa46299117012e1f245b78ac50eb23bb46be91b31b0e19bc1709069194633fa3e4c829063e3dac91b809718e2345c30085fb1d9a46c485a88271e3e3e4c78d91a124950c7e7a78873063e4a847a78873262e218a18fc8290036427431a8f4f10e61d1c33292910b5e167498b8c5b063e1f244008709093e487440c84051402264c25a52919e9e1d1ca7b8c5aa5071d6477691b320d2361a93bd45d018949c678f8826a4972ccc3a88b2e9e6b1d943ab8b6e8fb3200479a87d8a46f2db43a88b78a43b20a424f8dc69e734cac7b54e4384fa357a685cbc516de1d9c3e74bc58eb21d4439b449f9a160cfc79c8bc50716193c3a3834b100e46740f08e43100e0d2c8ce81e1225a040c19f921d093e0db290ec6231a253e4e3a88767159a45c45bc4d0b9f263ce4327946f104e0e54646887b1a1546c65aa875116a13e4e79c838b0c9e2c3c7c98b25072a45846464f93978a3ce47c9912ca2db11d423b801c9e1f0cfc787512da6c20d2a7c9cf93178a44b44038d13045219949ed512d82062f127c9cbc515963ce61c5864f1f262c3c79c8b4a9f270e2c327946f1f263ce45a04f93a8de0e2c3278751168a3ce61cd86af191904a6075812922252f165e2946f1d9a0e647ae8bc51d9a51bc1cf8c8d1972193a413c82716352f163278b0f15ee0e4c1cc839f164a2d2c5e28c8c9d9b2bc43a88aec83473b340d180209d9b52f40d180229d8708441b94e5b81621c6a125c24b0f7645b2339c6732495392e08495169c0710748c146c18d8244b2569cf5b01c908b65698b2b288e438c1164ad3845a42b45694c5d8dfe33aa569cb2915a608b4871900509f21bfc57280511876148c28f81bf0b5e166c2bc932b284a1fe459d853f19d61ad4553932f0c5e2b5e3328cd28af313e42bc85bf19d61b9c037944a95a7398c11643c7a1824f44906823b8d660392116ccf904764cac1e38b2916622bf411d822d078e2cd4598823b1042))) (q (q (ReplayFast.packedGroup 6 0x1b7ca1887428d5b21dc80240f3a5960336000822c813303cc87180f301320334a5381218d621bfc094877919d5026607986ff02422c9c04c84f91e8e37f490387930a463a442de8ed6813303cc0908b270dfe0264a534121824232e45a6412181e62c441c6877d1e8e13e48028df7172a107437f90e326662be42f48523018e16bc3fc8c5d1d221ad40fa8aa7265e0d8c3178665126226ac7b740f396222ddc7128b2701e61ab45a681211bee1c1447180511ec63b7ca414f63972a2ddc7b58a6c9dbf1c144718b27169a37dc5ca841d071a08046d184dd23ee283c418862f1cbe3e026d1c3470bd2148c88c85bb1ff22a7c240801c82431ab40798b7717022c447128b27040203346d18121137a311c26e8edf045a30462f28eb10876304276fce25000130461a382931eb238ac20086b9017617a2090cb1116ee389459380f30d5a2d340668da3171e0c341c68201021e24cc4508255141a012c11694f9068e3d646088eb110760a4c9988e2b0802116424086b9297a4c8c0908af898233044202930f06c613d42c54c11868e3d6482d911501c6179a356c0f319720334356932517291ab67128b2701e632e40668b8f17022c445bb82010eb6326c4d68bdd16d62844043822d1822194472f40f396222ddc7128b2716ba03cc5ca8df7019a1ab41da8b5d0d5a4184a4140f380924f4c5b58b5d1702080456e8a67154a03cc5a689ad171e4f2ca5349ad935a49fa079c201071a10746a48a6d19e6283c3b38337066a24b407991f69c4b0ea476f8e6d1bee38927a4c5770a3526b64d68a0e9dbf32e4712c8dd019936b60758374990b104c13c4c439c362c9a606c0df0bcd2fce0d28020946b1cfc3a185a50a99174e5b48b3f16061d6c8cc41c787f6120423f801c819b2e3c5c481c7141e26e40668b27146a145c67c8b111c722ddc37f85d2946b28d40668b2717122e3c0e38a0f137238e45bb90ad078b22048024129a00a2fcc1e240cd838e28244ad8a11139e38dc50789b915ba299c5528b89171e0f246538b1125962ddc3a48c0720b204a45ca8c431b9a3d8c0fa81f903fe12fc2ac8edf045a09fcab887e30b6603342e68c0d29ba377a066cb950d3e1d2456e8a67154a2d7490480cd00922dac6d6866b1f4d04a605c822d07922e249658b770a2e329c09485cd01e23892621cb8f1b4a2d322e9cc430251071e2e98b5d0252071c64283c5a00a3d1c44083bb078a39d60288578990b2e245c785d302522e543a58b5d15ba299c1e48b7724fe35345b5862f0c92191ca6a8b110bca13747af89b5198227244ef8c05180e3c5cab887e30a4a22cc03085b3122a25e429a801117fe0f34a9741c78ba604a40e3900517e71bfc9f38880838f174c5ae8b89171e04a45ca8b770f2249fc6a68b6b0c5e489c2f29103004e4f9a094cb5d038e04a451accf9162104a65c483c917022e3ca548b4d025204745bb874921662c9c258cd0d067e2fca08ec6ff09f2208c08e85e882532d3411f8b8f02522c9c2bc8f48838f2d741e48b8f17122be467c8b11038e01442588b27233615e47a48b4c89632e045c78b1117120f240788b4d073206fc61d86ff16ee1d243f2941713c210144dc8e751afd071e5c7830d23362d320cfc8770776110c25884b9033e47540e345d3971232142e98a351887173467c8fc716ee310c5c48b8f0e922e0458883c9169a42cc59380b91c4a08b27e3c5cd0ef928d65c78a351729174e5c48b8f146a174a642c5cd00922e2437f8b77171e1d242e683c922562e5438585cd16ee2e3c3a48b81190a2c9c05c83a9045a389443b94a9020938961d48b1127a636b45b5869f171e1d2456e8a67154a2d346d289e113ba26e47d386c50cca07d493d8224990b2c445bb8df91982277c2fe8af9295244745a645d38036145c5ca447781ca0dba1e4d4ef190a2fb41e491b10ba62aba1e4cc8529de2fb42e9847700ca0f2223bc5d311c6174c23b8c3b23c111de642879f15e211dca778bed003638948f58fc70fc333e45844477a9de32145f685d300c90f265bc87e1243a11dc1e491faa43b174c04c91e088ef2c1c64291eb2996438c23b47e1a3d653bc6428bed00361e7c7128aef0fc2487458347e1990a1e7c65385d3010a2bbca778c8517da006c3f08b60a43b47ec1d48fc723c147ee2e988229c4b3db431a879f16c11f868f08c850c6a47ec3cf8e25142628544d588a116860e3c3f051fb963e2d146a4838f142628544d588a10fc31e7420e81bf26de126c22c87e110ce199434c4c85a9de174c3ce88cb171e006c5b28aaf171a18d48fd8b2100ca2d1c6a48a0f142626e44d585fd16ae208c64283b326664d2471586650d363dbc2d785230af2137432786c316e147ee2e98c3aa3e7236409d8618a3db17044f545d3a9de174a8f5cb47168a1e7c5a1412182f2037c09051d79d6248041638de28ba744142e9879d1ce621a464ad1ed18b511de5b68b6f0f3e2dc2082c33f192a041423b937687832cfc31a8b4a82530f040944f7f82c638c2642cc8507522c822e9c5d329de2e3c8d8801b16ca18d43858b0b0dfe2e0c4658b710c9e312c5a3882d14da06fc1cc8a0f142a2c844dc88cf11420cfc1d48dcd03ea51f41b680c7080a27d424a824908b23dfc08b45d38dfe193c8d88e8529de1c2c2e98b8916de2de4584801b16c649fc5078a151372) (ReplayFast.packedGroup 6 0x21c4188d6d0e8e127c3ad86bf0c5e2b444c283271b522b043058fd71b932444aa84da987de00f406f823704d933ae6388bed21ba2af2626c81717da2af46628c7108260ccc1e68c4d1582021c41887470c5e00f42f38c8f818e0d840fa94610dce1ac49da4c4d8c6a3f125f6cc7122f12f9e35f8fe097ab18fc6e34bc1a2ae178255fc33f100e46748074a8b89d649442f44a77842e0cfc1b88a359eb203924f2c01b136333e404c494ba8ba10024a4c09916220e545c948f78bc60dd245ac4eb2415227e2089550910f0cfc9fe403581de2e3c5ca80350eb6221c4fc8c71113e4824962489f81de227c5c98601216a2be244fc0ef006a221c4fc8b95171e1d6c5938cc115ba2e0464d938d0d3a26c2443cb93103217ec3008b5d15f242d459383950f93404c0818b9f1622141c0278dc91c3e1f2201acb9501de2e4c5bb80350e8e521c35893e914f62c444438cb3103218041ca8af9216a2c9a443c6b10e8e33ac01e8f8109f21b9453d8b95141e1794551866100de15c444382150f2d221e51a8e3d043d1e5e5cc85e50bd22a8c02880e500e214147a44527aaee03121acc4bf0a6d00d69f48b7706b22e5401a8b6b1dee283c65985e515461984293806f172620643008af90bca2e642bb8b271f3e4ada293c57f0bc900d65bb888706b2149c01a86510bc9149e1ac8b8f172a2e4c01e882d19d61b9c5078a110d36149c5c08dd7196638dc2f288190dde1f9497b824504322c4201ac359172a2e4c5c780350f2e20b401e89e5058e283c5088b8117da1a6c6eb8cb31c6e206437787e5071608a4122889f1621221e5bb83590c5e17949044769989a1faa293c6b117d90d665c984f90a5103be5c780ef172a2e4c30085fb15f22d741ac8b770ed213d4275852723de489c3178ba9071603ec96d45278a4e2d323b4cb4d1732149e593955f274d0d665a684f9154e2e643178b272abe2f52182c213157d03be077888317260c145bb852909f2084c2f5823b01da31e46478846860b03bc4418b9320762d74537830517ba27fc743860124422be2182cb5d0d7a2e4ca2a84dd0c022e6457c42658d460ce44f440ef84ca2cec5a6888317262c9ca41955f230a101c81d8b5d103227e46608cc51aae0d7418280c729ea3af47568b7701de454c4a484dd1dd103be5c98b4d103227e4662840706ba031c5c986010bce17a457c80ef1d621974900804f057e276cabb8526860b2e241328883164e520c5c9955f230a40ec5ae8b3b169a101c5c7830516ee479c700871c860b08fc35e93af16d62e242038a67154a2e045f68e19263227e44ff85c90b8e331471b8be90612502c8c5888685971c0c47b4265910609945c494f927d109964418bc1172609945bb91fd0a510ae6409833117cd09963878b4d171e1af415c8b27068210e47a88841108615fc03882cb0ed20b049088a77243610041c5826508b220649a68a0306b20ef445090f285731a7c3a48add14ce2a941c8881923ce36644fc89ff1402280c45c8e3711420ae41824359880a17ec1ac8b5c860b0e4440c89f9198a27dc34f83cd15ba299c55289e9060a02c42e485c506ba2dac5ae840506b3194c42143058722479c34f881913ee27a426089ff1c6e27e445c8cc50e9236640fd8203112a004c48a8965060a37f482f84e4860b130c2ac8da8857307ec101869f0e920f34198833706b20d5415c8dfd0986137c2ac87a5112a2a2c39242b98d3e1d241e681bd092a126c45a8459060a04ac0c8840308d609dc4a582b90e4216440414bc197262e3c56e8aa50c5e4c345bb8d63107e210c5c48747080a4c3c21c869f0afa2c9caaf8d991032479c4fc8cc5178217945ae4dfd8d3e22cc4578915111e12fc82c8da98e4a1e941414bc18c8a177c81f8bc09ac73b1c41f4d0d9f0220c45ca4c43830605fc8e7854b01892b2606f85e8946b310c59d49db804a1ae451a49c38eae4a0a4a0c2c902fe01c2057c0af0d5a22046868243107317f475c477da4661ef423089c283ff22745b440af8d5a0264024877d0486209419f83c510721c3c0578db90092123c1a881ff158a2d7c5b68b05151a293ca2c87a71bc221342028a1d1436287ca7689911bae31c44c18e37018e29144ed86150c263c5c2f08f7b097e3eea0ffc049113a1d6ca428b6114a62b24548882d1f9628244ad86150eb620b45048c53141e2644426885117be1eb40c88bab12e207fc2ac84e10a6d07fe6a185e1015a41ea057ca63161e2dd45c68b6916fe034c6d085c10d3a287450d8a1f137226446eb892709c6260c71b8c3f1f5a29142f086150c263f8c0ff84c50b1a02bc949483981321ab4024877d078a2094121864f10122dd45c68b8716d22dfc6d08f1909c628721e2d29f078a19a48a6889d16c11df622188771b523d4473c46ada15a03ca1e2c66916c903ce07983c48bef1bfc0a785218d621df437040f381324b2c02480f30d5a438c8028f470dfe24c4a7780510bee2d5c5aa8b0116a637f46eb85208bef358c37f893129de3d1c80280511c4a375c4a08db924d214861a386a50dda13fc96085f726021484223837b0b5e16e498783fb13e61b843a392191071389650e9269109a19a45b28b631bfb28744f08955012e3bbc776899502f62a2459f8a4b16322bac337830d2b621ebc8038bab0fd2158ca2049318d6249643bc877d93e6)) (q (ReplayFast.packedGroup 6 0x2af485a8aa88d7f1afc40c472d8ed2206238bc09f01360e547e146bf944e41aa325c819195a4cda31fc4eb0bd10c3e6ed830e8bb72e54a348fac85ff021c17f459b81ca179a2cac33f243d0fc6522822b19be165428140b7876e230204cc701078d021e1a881eb0002166c11f8099005e1afc49e8c7108260ccc624808710620ad42b4889713ca23644c283f1016e00340e8939e8b3731c465143f198e2104c4188099127a5674a0881d10c1602da088cc71082620c43248c71010e104c418856901320ad401786bf127a0ccc44b88af116623644798915005208fc4f2898507e2044405b800d03a20f7c1f28467027902de04c8c71010e0ad420988310ad21afc01788b3122a22bc479889711b224f419982071ada554405b813d00fa064461343f1800e01e40048207189235b45da41158c022baa088c09918e2021c15a8413106215a401786bf0b36268a04cccc50666104c1b0802d1cee00f435f893d18e2021c418856902d6044435e811507e2225c8f488d9119202641cb89850e2e0f7c1f28191015a192c09e40998666026408a86bf007a31c42098831010e15a46628361005a044435e816b07e21cb48f443f1998a0ccc209836118e220c42ed8cc50666104c1b0893d18e2021c15583e5015a43c40c8883102d639dc1f8839701b2230c4698c4902790fc604c8b5907e231c40438747022202643ac8b850d6239022ead29d00390456662833308260d84638883102d618bc04380c71cee026435f893d0baa02c431f82ab21e20f940c8860b027a235c46381148c7f02c42ea816b0c5e15a4063802d112e232408ac0d9072e365a088ccc50666104c1b08c71106205ac0168e7702221754058863f022a036231fcc71082620c4043856903d61afc49e833311862324469889721060aac8788b7707ca119c305813c82233314199841306c231c4418816b010e15a40168e7701321afc4c28111072e032c54e8b73224235ea088c333130a31c404383190e1e33142098361106205ac2b4802d007a07ac35f893d0c7e2a345bb91e9055643c41f28b6d015a1aa43538893112a236446489150222192e8c180d88c7f31c4209883102d6021c2b4802d0d7e24f419990831472225c45988d91192245426c95510c7629aa1f8c03d08263314199836118e220a4418862f018e179cabc403d8d7e24f46628c7108260ccc04388311e2a281c2b483f10b9a00f431f864b1cee0d8401688971166232448a811509b1192e01e893d18e2104c0f58f15140e20c404385690d7e18fc01788b3122a306c30588f507e218bc6628333130a2f9c11f909b1292414201ec1eb06a242dc01e87f318e2021c3ad84131062281c78a893d1a1900f61e68c710132021c3a3875b082620c431783f10b9a33141998b6716e600f46478d9687e331c435f809919d6297c0f58b590c96243446983f117262fb42098831010e24f46628333213631341b085d5019e29ac4c2811107c133ae5f68c7103d6021c3ad8a0708263c54418893d0fe633ac5ae909b1a1b31340b092ff183607448b78910989b00bc63880870eb6104c4188569140e3c5435f893d0666225c45989e511b223d448a8985040e306c05b8c4c99d71fcc0178c71010e1d6c20988310ad2281c78a86bf127a331419983f10c9622cc469890d11ea306c535835d072a081c0068c4d83a25562535cc7107e2104c4188087127a0ccc2ea80cf130a04f40c88a6a8fe731c420981eb1062021c2b48a071e2a1afc49e8cc5066639dc1b08397005a05ac44b88b3115e2364464891509b21754067898514d6044455291ad17010446232846702221fca535d59d282229ac0884bed98e2104c04c81eb1062021c2b48a071e2a1afc49e8cc5066618148c1863f23922d745238a85112e22cc45788c9122a426c2cd8e7706c20e5c26c459b98e2104c418863f010e15a435f893d0666166c5f64c27a002567260dc41306660f8497f82dd20012fb64f28984975b2a7452f8bac97631ac43e0873e8e5b27ac5be459b8c163f5c0e892fe83d731c42098c491052006c63884131062209404c8f8f0c5e07ac1c58391072e0f04575847920d907ae00d8c71082620c4662833306ba031c41490cd104902660f5809918e2021c2cd932b17da1d6c3968b5e93cb0ad49af8be683d7166c0f58c71082620a4686459b83d6279204cc1eb18e2398c04c801b0b361be45d88bed8e5a2d925d8cc71082607ac7318099106218bc414801b104a245c0a98f1519ea3db22cdc1eb1cc60264625801b198a31c420983cd104639bc1c5859b010e20c460d8f150e8e07d483f8f6c94d701f409e4a2b8092209235fccc518e2104c1998bed157a1afc56a8a2b1572309c5d78d4914d61d1c3178ad1176256345628acd0bce1ac4063835d06c20e340fa913b1559309e39691ca94d728ac55c86bf15aa3314414884914d618745564a6b88be01dc03a807300ae02740298055082628341c68ac5183607d47f587cf12b238c2515c6bf15aa3314535887b1456306c6138aad0402333c5624a6b98e22b442098c49010e20c478a8ac10e8e1d6c3178acd1e622b12515ca2b15ba309c0144a2ba0a6309c554839315591afe6628413066633ac063835d072e2aa41c88ab900ae014c03a807700aa01cc626873706c207ec0fa838b25362ab440b8bed157a29ac515893d18e2) (ReplayFast.packedGroup 6 0x15403b805300ae38c40908ad5013e026c04e846b01422b6440c89ff140631fc4508253045207cc3ce87b1159a035c55c93370932289c202840d08b22ac455a833f113626841c494bd0d6e370a06bc1c100e601d402a807700a6015c71881f30f622b343ce809f0136048456a846b01422b6440c89ff18fe094c114823f052e0e8c55880d705fe1dc43588ab5068e11b44d088910e7a4db41c4920b0532151c00e4297852e2aa404f809b02422b5423580a115b220644ff8c7f04a608a450088d10d7e07d404e8521156a0bfc558833f07020e1407b8117018e1272290c34726090a5e04f809b02422b5423580a115b220644ff8c7f04a608a450188a1013a0a5c24c8ab9075a201c8cf8ab105fe2ad214bc09f0136048456a846b01422b6440c89ff18fe094c1148a0311421164403938314562ac20f9c07300ea015403b805300ae38c404f809b02422b540e0881913fe31fc1298cc30cca08a45f486bf03ea17c42f984ff0a0a141c08486ed1b0e054c905801d0d362b3414b81f288d70704039807500aa01dc02980571c62048456a8ad10f4e431c4ca40a182422b54484812115aa0284558846b19561fca235c12115aa0cfc83581f50a41082619f844327f902860908ad5047e02740508351041227fc5008a0318fe26ac45080d70f0611ac43c8ab9266e1014422862f0d3218043328a4c88d707040908ad5047e00a455a91fd2959082609090a68383048456a846b15720e6c40c86af02422b542358ab907362b740e08ad104122b6411f89ff140631fc45080d70f06363c20293368d5f048456a8add03822b441048ad910d64094a56446b84122b640e08ad118ea2af409090f68413048456a82091032093e1ca839b08d62ac2104cadd02422b541048ab1049e0e6c1cf8ab915962aa2127c2091562280c45089ff18fe2b740908ad5013e026c04e825304520cfc3258ab90932116412783808c970cfc6b84209940622844ff8c7f03822b4456e812115aa027c04d839505fe094c55a822909060d1c1c48a27157221cc99e86ca83832b740908ad5013e02840e08ad904122ac41ca88950e2e0bfc3968819158a08a455a8acd13fe1ac424183471c6e1fa43f583890f3a1d1c39f873d26920a642d194368413048456a8351041211ae3b48ab88413048456a81c115b201cc03a805500ee014c02b8e31013e026c04e80a10736206435f89ff140638dc63f88a11cd2094c99b84990eb608ac206820908d6251c47741c195ba048456a809f0142070455c886d0c962ac41ca881913fe38dc3f4879d1bd9192e090876915a9070641481c10c96048456a839b1211192e558812115aa0e6c83581f5067e048456a839b0c961014290c36d049f0e9cae541c182422b541cd807300ea015403b805300ae38c404f809d014238644ff8a030d7e38dc45082010fd239a499b84990f3e101c3b6846b129a275a0bcd0131aaa06840bc4121849e2b640908add10d2006c8e58df715a2027c04e80a103821e741e48bbd1ce619942908abd0c62278c3a388411fde01bc5fb874107d64b0a290c24f15b2048456e81c10f3a2ef422c8df7079221a404f807700ea01cc02b805300aa4014a7c93a314de53d44108737156a2ae4558840507160ccc77041c1849e2b640908add10d237dc568823f132a27840ca90051f822aa46668c4b2966035a090c07300ea015403b805300ae38c41278ad91bee2b4411f88490f4e26544ee8c530a422b1435681c102424444560452180e601d402a807700a6015c718824f15b237dc56887a7132a277462989e11bae06544dc823f0d7a337411485211562035c0148df9071a2ad43a38f45157114864839244849f23d43578ad100e601d402a807700a6015c718824f15ba22747a38ac4849f21248e5863511ea148455886af15a201cc03a805500ee014c02b80a11e8e2b7c39b8ab90eb6093c69748f58a420ea4558424f9092472c2908ab10d5e2b443ce83c9049e26944d48c711c6e49fc5628a6b032a1abc7a386ff071623d44f2424f9092472c31a809f013a028434c866510ce116412787eb13be279c63888a124fe12644f78ac4849f1d1c3ad8ac50d62352c62e824f155129ae2908ab10d5e2b44039807500aa01dc02980571c62027c04e80a112aa269c4f087e90f3a0f243d38add2396488c55c86350d3219944338459264649ec55445218d5e2b4444a8ac50dfe14840fa89e513ce22847a3838b075e28ae55c8a27883a4cda4f2cad1013e02843f587e90e8e41fc1e445218d5e2b4444a8ac50dfe0d44039807500aa01dc02980571c6208fc04f80a113ca06544f087eb0fd21d1c1e487a715ba006c29049e59a0e41aa44ac07300ea015403b805300ae38c404f80a104021d6c64d90b10fd51abe3578cb915711abe44a838b0d5d268e22c834a929307844034895912a2ac411f8949266e571c202840d08b22ad41a08d7f248a078411e809505de071a4a4c89512aa06544678ab1013e026c04e906b04a607d4114833f0752308c1b880f7018e045c4038aa8912b08fc1a8838d083a4cdc4aa819501ae2254566841d071a4cdc4aa81951fd623d60fa906a912b10741c6933712a631c4414807300ea01dc0298057112a2f14460cd490c5e2a9c515472d813e02843a5872c912b10741c69197266d1fce2028443266e2ae23b4c5fb0c02)))) (q (q (q (ReplayFast.packedGroup 6 0x3ffa447c007111d22260038888912f001c0298baa912b001c02988ba9123014c00388b69017001c02988988fe7001c02988b08107001c02980828ed3014c44b472d80a622ca030c05300c11c5e02988ae8e03014c5e646e980a622aa357c053203518fe0038f408ae7014c00388ac8973001c0298d40893f2c1c582889d161512767588cb4867b001c19e446b8e1214621dfc7450b4615ca1bbc49f1c21053e8f7814e83d7070c0808122807f110ca1c803f24e9053e023836e80830b9c7db403f89720b1ca1c403ba3de03ac31f4009893e3bda003ca910012001c01f804100761a6c352869d152a2a340a781eb0dea1e741a48aa50f4e333c54c434990c2217ca168c5a80770024003803f0076445c4e089c71982043c0f58a8d06920ddc53a846b1ca209441c98a811fca29c21bbc0090766002400388208693002453c8007199907ae4e3810f0012001c01f803b103a208437c870107162a6453a8db7075e2a0203dcd25011a316a004ca9d001201ec2fd8a8501372e7c27c85051f362b2203dca8d001201ec1c59013173e14142838153201e06b48b68ac71502201c24e407b808200fc62740098c0229c2003c009000e29e41bb8a9d0bf6180454290b514e101e610d955d0dfa086c99c800b8f0a3cb2004c00915422a040038a7906ee2a7401f803b00f22a3403d809b14ea002c4358a99022324246db400b86ee2a740038a7900122a8403c8a8d11061e0c0888a7d1a42084c0054111954a01e4546800714f20cfc540804108be52ac374409b800e29e403c8a8d013629c41bb907281374f441d28349107a011a03dca81153a0e2c1ce839b14e229d4403834924424f44245804711061acc738407980122a84540800714f20ddc54e803f0082313c1ce839b14e229d4910800a80130ddc414800714f2002435789ff17d2001c53c91170d36391a004ca81153a0e74538834b2026216c43f400782222a941bb8a9d007e01040038a810722313c40c8a8d13f227fc5f491170dea1a6c352879d152a002440a400b8bf62a12004ccc5068e054c53e81eb080e36f45d182b8800f04445528377153a001c40c860101360e545388a7508f24dd40a9400780a60444552801b151221b4550863510e62a6403d800b001201e40038a2513f227fc638898303d62fa477b8daf1e0e3c7c88b876121ca225c40591f281370ddc54e88190c020e54538809b14e904461bb8a9d077e2a040888397072a29c453a86bf973e026c282815282230efc5408377153a00fc0208c4f0d7e2a3454c887915421abc4fc89ff02222fa453e8cb7068e1ba667a8a948d7f0ddc54e803f00821e9c83388188d5f0ddc40c8a9c877f123c42483771106010401f8a9d0722313c54683bf150a1abc37e86bf152a1b2e67a8a2f09e6054a35fc377153a00fc0208cb717d2287c3008eed20ee29c2357c377153a0d440008a7d103238ac4ff869b17d2445a1dfc3770bf62a721bbc03f00760ddc54683bf154a1abc35f8a99113a337455089c710ee043c540825119f229d235fc6af077e0ddc5468df710f62a0401f803b0082337c4e3810f04a2187453a46af877e2a941bb8a8d007e010453c86af153221ec54086bf0f622a5466f8aa517d2287c3658a7d186a36443328a89137e30ea365c3410e76205435b86cb151219a442884592416320a365c04921c2517407286510cfa4bda35fcdf715421a7401f80410dee27045f48a1f1c76213c426822d08b219943348a8900923d947a78a948d5f0efc5528377151a00fc44e87a719ba2a845f488770172287c5408e3b14f90efe1bb8a8d007e010400d886910de2a245508a99142e49fa1bbc03f0076398c53a92cb14f20efc552801b10d221bc4388a8915422a645408635071a0ddc6a443bfa596398c01f804110921abc1df887b15321e9c37a8be9143e21343348a89025201221dfca79109229d401f804115020e341df8a990df2000411686bf196e2a540a78a2f1fd627cc358874309a234a235fca7915022a844e08c7111810efe01f803b00821e9c1df46afa59629e47318a75007e00ec0208df710ee2a6454087a7071a0efe37a8bfb1b6d02663808085077e086c04c86778916522a00ac21b002a1b9a254d0a504323ac224ec39114f111ae2358a99151a00fc01d8a7504a239446fc839315021d6c53894a9154111ae546803f00761c1c53a82511ca20e4c540887b0dd10bfe37282978d6a1acc5644253a0722d3a127c48707fa3bac7ac8148827f0a6c1498149027e150403841f38126071a0efc7731bee21e460f8b231082319443c87731bee16f40f98b7303be2c3438491f083e71ac495d41df840207cc6fb88791f662d643ed8d3102b617042198b37066627a44948c650b7a37dc2198b370666101443c8fb316b21dcc0ef836115ea031c2548e0483e737dc69e415b96ca37dc5b340739c36104c507892d02b500ae029802b00762f3a029c07315aa014c55683b300e62b540298cf7155907063cf90c88243084c2f584fb09e6436433b40d78e92432204ec14300e101ce0398053155a18048758aa880e702740a98073280e2aa42ff8abd014313ac04fcaa3151502760298aad2b96026e08192ed0bea404c03bc5a722d901d61d28703078d01ceae58053155a0e943b48d0080af086c1044055a4b6054a029c12115aa093c0e0807300ea) (ReplayFast.packedGroup 6 0x12044cb41ff9362205c082815b16d203cc5b081ff16c633e446e41ff81e6209c5af4105936203cc5af81ff020a21dc25a822d198e33e4000410581e604145a78b5f167e12c43cc80b91632207c5b0869d19f22c0c0798b5f01722c6410083cd13622d843d38977109a2d8c50e8c1113723b9240fc7db19f22c0c0798b5f0cca38ac99786b916c22d8c1e48749216512c667c8b0307320e3457584b116311e664d892ab045a33e45818b3f061a03cc5af8a4b16c21e9c3be8e3b143e288c71b88a11b4a1fa43af8798896b205c25a4105820a2da481c89b101e62d7c1da882316c222743828b64820b26c443780b9020a52a46774105817208b41d4881702b621ec59f8105103d21ee5758cf91606117c991895118a6560c5b0486fa072466c59f881702b626c467c8b0301e62d7c1da8b610f4e000465d897720c22d8a129ce692162415a0ffc1ff16c103ce0798b3f0b5a094c80280f3167e21ec43886ac84a740140798b3f10ee21ec438812881e7401407989b110de2f6458c86ff1a963114028825309f23a62129cbd91632352c1294c4597b2329c58c4bd9a1c62bac5ec80f31362438c1a8900510de398c73a40f381e62d9437c88e31889305e35a8c1681e7123c80280f310921f6c4404c4584a6123c80280f31092220437c8aeb037e398c581839916d22d846228b19083a0004116834700ce2d8c4ac845919561ad436890a519ff27cc94246d18d661ad43c986d101c6050c2f5920107f932ae0798e63188a21245b08001045a2da458c806716c633fc3a38baf141e32ac5044cffa00a03cc24788491c822202622c48f200a03cc4248c45110103ce2478cff1092398c6fb8f3501e533fe424848f19d7398c6fb8c4301e52f662fe8b4e932f069c91a44b596ce12b67a28f890afe11b47b8432b865621b4421884108f221b480f857f095a2dcc63c878f02fa12d41d58996895b1af475b8795095a2f6242ec01b0db60fec68f885c865721b442188411e4a1e040be832b24524c5a195c4b3096a48ac1d5832a88970604225836e999f225447e823099633194880425f98ca4f5a0cfc27f04f62a22082cdf70752082443b819f04be0412656c96b112932ae6eb8c5329ad327e20182ef22d1323e0a9920b003131764b786e893ab1cb44ea876c93bb1d245a04907920e2772626d1270d05310e67c8df7023b15e408e80509873354c2f94c2782a60e22254c703095130963818aa70953384c63c84a884d3135c83482691ea9306e33f92a4982f1accabb8d1c97db01bc8bb4beb867e3922089c83702262eda5f3c4fb18c92f3ea75905c93c713cc1a7411d823a15e23c4c65b0f1213d4ae14847997e211c75883251bc51e1633286691b3a2d9a2c2c4fb0f09155e7b785570b0a1c044f1426189f215fc2bb826121490dd607583a706e90f1e37e83a5078d2f3676b93fe8da712243694bc581da08ec9ce8070976b086c38190a4975b0dac3724bab8df64292556cc391082196c632496183722892348c6b90e85001600282a98d4a1e9c744884d143a286c6eb88b90dda16347b340058f4e36ec6cf8005139e22e450889df12c100165568691032e225447e880b12f2225c3d38f671cca00145078a111bae32cc71b8d7d10321f940ea824504610016417882d02da0aa42ad86070e02001429a46918f4e213c6848a1f1c6e1a443f14aad8d4a1e9c5d58a1f17a2376c16e8aad2ae12eae3d38e3717d21f9416a8d7c95b70f2456d4add8d661ad40234ad5812a0eac8b68cb086fb0d1c1be801c8017086c1d2800b24211e163c286e689ab0d04236842d0746221c773838105de3d0a049d4af09aa17c201cc039029a0244a5784d5235100e604982a10a961adc01c92f70526539c166912686fb12048b441ab863220b2049c14d01264e2c1a7848121a1024e049834f035a06ac94b8ad50071024e1a7809306fa06b494b814d2762179256dd26d17092b665c88d6d16e52b560a683fd21a2150c7798c4300e12b469ec8d292039252e35986b512952b361c2838304524b22562c10324c64b82560c7ab28192af614d8f9c9573054c1088217074e55dc00c4ab58eb21d5c3744ab198822a22556d5b313bd2aa630d861711ea18dc38b4aa582521ab2550c88f112920d620d8834953b3c245a94a998cb63ac46329016952b22243744a9191221ba2029c0531759270e02991e89333014c4e14007800e014c4cc4a8d800e014ca6e4a8980a6001c9854a8580a6001c64f42d980a6001c16c4a81800e014c67f4a7d80a6001c8b84469800e014c234405f80a6017a53cc0531df129d6029800727ed29c60298d6a83b3014c00381d894d7001c0298e7e949b014c00394209457001c029910a8853014c2144799800e1e62513c0071f5d2236029888c944b001c0298c16942f014c0038ada9367014c00389b293df014c0038f8693cb014c8a449e3800e014c5f549bf80a6001c98e49a9800e014c7dd4995800e014c8ae494d80a6001c7e9494780a6001c977491980a63092484c00700a63e92483c00700a63e9a47ac0071fad2346029902681f3001c07c48c1800e40c245dc053201922de003907a9167014c00389188483014c00382408607001c18148b1800e014c87748af80a6001c7e848ad800e41f2455c0072091004e00380129127001c449488b800e222a44cc00700a6)) (q (ReplayFast.packedGroup 6 0x2f9c2f241dd939227a438f8721067214cc295827b152904163a48e391cfa26d42e385c9183227246708a450f66240a013c1050e0a009c4719132820b009c5ad837116ea07745ca8b8d16fe01246d083c519f204144128a1d015e53ec4dc84e3188d1c1e62385dd14d513560a483fc86f319cc5ef8896850b08dc55e4085a42e362a013c1dd172a009c5bf808506e22dd465c861d00a21c141428c3b282a53ec1bc8b8728d23bb450e89b91bae30fc6ff8ce0887f3ca4149945d0e822a7c2a4801c86f30d1c3828c3b1972187402884b11b463d6472f91150bc6482c93b428586e22dd40ee8027197218743828c3b29f62dfc0428665229a17c42f9932f219613fc9c491151caa176c2f489c109ba317a12dccc911225612013c1dd172a0dc4142808504b601440138b75171a2dfc0698da1143a375c6708cdd09fe08a42fa85f118660ebc2908109283a1a0c19f859d1d5e3d547ab95070e550a160ee837116ea2dfc01380d306f20a14670437997d2287c6d0428583ba2e541b8808504b62c3c5a58b8d061a014406984ff0be219944268a1f1c6e36943f4864f0b5e2b0a12dcecb03ba1872013c1dd004e096c38594d0804f07741b88027282a0d1c1428e2b115a536c1d7852108da10bc113c1ed044e08f2142c0390e7638ac35b8263a8ba2a7c142402794a207745ca8371171a2dfc0428b870f2233341d48c3b1cf62204013826309aa1794061926f25ee19447be843f27fe024c1619359095d02161bc81dd010a1c1c0698b8d16fe0dc45ba8b9520262e7c33284ff1c9d0de61bc8aa5068e27ea552c1dd282927ee1da9013173e040c807881d8b4e0e142d6c1ad158d0de61da8371067e03ac5e1894914310dc68718af721ce07741b886ff21c60de44119333172a13e4553899d1f36148c3179469265e16bc56b4371997216b455241dd83ba0dc48718af72656208c1d99333075215e487347aba7a200620eed32b103a2dfc1b8801b171a27ec3ce87a90f56019441183b326660ea40ee8b3909060d1c4d09349226a3e2c960829922ce14140c781431e76461c2a6874093f70dc40328b4b16ea2dfc5c6881d0d3a208c1d983a9161e53ec186882326660e2c60d91150da6111c99784ff0a0a17bc0a98389045209345fd86f0903b0dc441183b31039240e4458ff0903b0dc440e88711cde0f2461d89fa86e3312c1b8481b83c208f21b8c9031772206c3828b4b16fe1bfc5ba869d171a1c2c5878b870c9e22b4ad8833f13c2279c4dc88a10d8a07d46bf8371080a401c7548af692071c2c37f88dd1205268624189a092072ee440d8705171a2dfc38586ff12061e743d487ab03ba2ce4241834713423d6464741dd96962c3c592838d16ea53ec18683cd080e28340ee892f198a117463f8953112209548038b9692072d2c3858b0f164a0e3437f8b7529f62ee440d8705171a0c345bf8a631cc21d7c481822d03ba101c506845d08b624bc6628e3712a61fa424d81bd1155240e186869d20c22aac0288229223e24144818195198230644f086c70de23b443f44bb98e0a1c2c37f8ccd1d1a22b61e489fa89a31acc26886de86870d0c7b0459f921e225a252c1750345128e202840d0e5608b42418cdb1772320a207c0cf01aa2a52187c40f061d09ce5758b2d072e43d20f5d1a71159048e7d9811327464c940f593d508663ac432d865310f60a4c139834f01be55dc1fd84a50946048a139c4eb0a0a1adc4db85e90b3e3134600851a83d709cc5898b35280e3ecc08981eb01d2037c43d8caa83d74e8c59d8c45165a19a49928b371f66044c2f3865d10f655dc59887a719860e2c1ca81eb26062bf24dbc5091d8909ce1e68c4518c60f0c0278827176e32ac43d89b70d6e09ca655d05b196a31924dbc65b10f6167c4db85e9024a13acabb49b781be14144db4c63a7460002413c0e9104d311632993ab2a5e416c2a18c649823031c6ba4bd9901a0cd419b86c7002652d256fc65d197d055e32d8eb10ca64c3c0ab8d82932f13e414b8e4090f7196c75886530522276a2e9c3950ba521de38485bd0a45209e1e18e3e877b013c1de801f104e489a437c04f077a209e876924a903f1cb449145d38402318a227c41d06c6428406386c709ba113a2dcccad0a0512d63cf8f671cca3f8c3f28a8d1bbd09c602783b103fe007411c827100e213d429185770bc903fe07f8ba083ff013c1d881ff00e22e6c2758271046e09ceabb8d1684e309c4161827283ff13d42dc852281e7001c7fd40c181822da42e98b6303fe2d940798b5f19f22c0c25a8b3f020a0f249c78e0b16311e66857895513c2372a2e9c10501822da44348e8c896b04140608b6910d230ca060c0c1020a488c59f8cf9160603cc5af81ff16ca532c58c88dd01810ffe9a5882e818307fc5b280f316be1d6c67c8b0316c60f2434f80c1167e36944ef8c71063e44aa060c0c116322b7c08240c183fe0f245b18b6501e62d7c3ad8105105233e458183511c72174c4da8bdd10e227245088c0701823c5489581ab04ee11cc2028fa90c5e3f9c1ff41ffa65604120b9c175153d056e1a0836f06da35149fa81f3269a05cc0108023008d041667c8105045a07fc000410582b6041465c8b6482b7205c082815b16d203cc5af8cf916062cfc0ff8b190962427453644b1868e3d6472691150a0e4cbc90586830122) (ReplayFast.packedGroup 6 0x124c8d382d911861f7c4fc8cc5127a0d741208dc5037a06fc8514193880e0ccc4aa8953125a24f41ae83df1b8a0b7c0c980ad02ba1caa360c391195d1a865b283cd0d42199436046a18d422d923efc0c11c322d9a3eec0871a211a860608b67072220644fc80870d422da23ccc0ad133d1b060608b670722206459689f913ee021c6298b69186a2dac046c86b011a316c350d1af17de1b4a343c6a9111d0f0e060881916cd047e1e180db023d198e1a689ba8c4744644a084008bbf1ad497e45a38bca179c27a80e300e1164614c801c8b17020c9cd41dd930a0cec0ee4561a3de0baa15cc9e30571133e34e8cdf1f26333a129c63d04a512d648b85e70bca037c07484fb0d6a4a521b1cd4919ca107467984cb06c6203c19a86150c2637840ae85911579121e7b387b3087f14cc25a430589f60c121f7c3ef011a4b848d743ef9d620b1456f86d307d7188c5f742e5890e121400e87c70ee62fbc2d1874107d62102171d4b11d2a133a130d1ed16b1095636c89fc84a7266c507923a84671f7c003818b8926062c24d419586962c5a0b5ca23114235ca0a5c60121d62bba015c14b00562df20a5c23f06a2123c0b58cc5029505ae0ca874716da08041c6862f103205ac4fc8b7f19824f8c422840521420d8c60886c682d70e3440c89f9198a3304100862f14a610743b3835b21420d8c19a83370d8e031c0b58a2b09ba17b45a9402b80560e345b6862f091e294c6fb8b7f0c6a191c32480c100362e041198929198a24b449d8953141e2ebc841874706321da41f78e5f222a236459895630156371449c813c846700ac6fb8b7f091e18d4060955b16a608fc1a891e5087e0c640cac02b0c5e2db4100838d047e0d442478195215e283c1298cc513f220bc815823284a708041c690a1212e29b4119cb7d1bee2dfa0cacb6d080a10745bf8df716fa425cadd8e8480572db4100838d047e294c5bd802b0ac206545be881913f227fc5018cc1198a31fc45090ab223e08cc0b6806112ca094c84b9057101a1a8436084e484a708fc1c682010ac220644fc8cc51406228466090ab13fe31fc88f82332996094a119c48f0465094e3a388a716fd06565bd823f071a18bc24786870d2a06545c082530e8e1d6c3ee8b7f108a1014aa98c7712a1094e34a8561061a08041c6823f091e294c129816d083201844b2825512aa278424c8da505ca118c455425584020e344dc892d17ca415c2ef8a4c84a7554c8578954832b2dec1868201071a18bc00d8b610c6a2dfc434883f10861d1c202879880572dec1868b6d047e08041c6862f091e00ac0ca892f198a38dc63f89f90fd239a440c8e1d0e8e1d6c2b4875f16fa2dfc41f88451a9e21a42028b812aa61eb423181671c6106560158b7b061a2db4100838d0c5e06543f5825313c213744dc86c5101a1b041af858b16a50656100838d047e18bc24787470eb615a43af8b7f04aa27840ca911f108a1014119d189046509561868201071a08fc317848f0fd239a43a385690ebe09545be881913fe31fc88f8e1d1b3608ce529955306c6462c0b1823311fa1c5a12ac747091e20fc4228d4f10d210141728b812aa60d8c3d684631efd00ae5bd830d16da08041c6862f12aa255c4a88195125a32cc71b8c53223e095440c87e91cd20b8c5be87470eb615a43af8b7f107e2114434840517020d8c3d6816b249a00aa10fd44d00362dfc0328b530dfe208c55384f9133a427c95c8aa317da198435a823b0cc6098410f90a492971ad440989f3043e252c5f64acf8bd6031c76a41ff98f203a42f4415183fe054400e40e781ce2b746054ac78b26528231cc52b0c72184a561c879183d1f5e3eb8b06954b26c44148351154a0004116885108b20d1c4ed4abd9a9228244ad885108c62f7c20e8379112a235447a86150f222af24edcf390bce276c2f44abd84f204ee19b813a954b20a430e49fb843242924edc57b0cc205dc5f048ad8c8e499221fc34700721ceca148e5f1eb24e2421f92f690e30a6c7758f3b13b506d60da846312b119ee339902f11210fd64478972867b0c2ca5b4225806200b42f0412597e61002057c405003603042518d7f03ea0fd204cc9a906790196057932b015e312c04c80650036030432185cd19f204941d4822503ea0fd425188dd1b090fd65a38b41135a2d0a092c0af003603040928b4716822d0c58a8aff040226b2092cbc7015e006c0608643014a283c50a88a11b72423420e85fd06263afc57040a59dee20c46a4867b2875026605783b51046414c0818ea91d560492032d0e3015e026437f806520c9026605280af013217f47318ae311962bbc57085f707ea2bc204cc0af0b9a02641d48c29107b20f464740a5814a02be0578cb9105215d405788710bfa1c5457148718c8626c44388d59018219a493e822d068e20e2438c5cd015e1c54a4e48398cd2170432188291a9210745078a091bc22644629895b10a22f7c33986130c2a454422c859102563cec448889721a2257c46a897100e21e440ac85e1027612fc2ac833709ce360429b43718cd2314c4ad885117be025c30a8191150102be2e68371075233dc41480ae86e333e441488391f820dc444048399052173435688388f2302b40ae813a8e5704f446a88968bef006c2fb470b959e21c41d78a2d0a4232442d5923086e300048d0822c84f7))) (q (q (ReplayFast.packedGroup 6 0xcdc12783f516c9003e0a88b3f01822d9c06b8b2d0722292c1fa8b6510322e943cf81c1049e27e44ff85b50b66003c05888b91c6e1c747b38309083611c21fac86b05c5093e35288190f3e07044fc89ff0b6a16cc45c8be91ece1c847078bcb098a14d40ea83f48467054459f80d7165a2dac2418b6b16c608cc127444f802623a2127c24f02a22cfc06b88a716590e1ea7c8837070d0f0e422838799320a4c758424f82a22cfc06b824f165908ce5b58151167e03045b380d7165a04fc5b48b6305ca2d941198391103227fc71b8ac114062284525930f0aaa0e1c3ce94910fc61f940c385b3144a162c41a438782a22cfc0608b6701ae2cb421e930f17ae2dac1c8881913f23304430883b07861a6c3588b5f0d8613742fd83868787054459f80d7165a2f4c39e82990a7a2f8c00e4233827e08cc5b542e58f8221ac17288608467054459f80d7165a120c22780c116ce054459f8391103227fc5f48b6316d208cc259879d29220f0c198880d10de1bba1e1c151167e03045b380d7165a2da49878555087627e4662839114960d6c1e1849d169d0f0e15a89f9198a27dc82f86e913aa1a740fd83c289672da45b1823316d2054459f80c116ce035c596930f1d1e20ec65a9010846703045b38151167e1d1c06b8b2d108a08cc64c82931d624042119c74702a22cfc06b8b2d1082215c3e58edb0465113e0a88b3f0e8e2d8c06b8b2d080a113c259824fa9220d1c12744b3880a054459f80d7165a326414c8c5b10cd113e0a88b3f01ae120c59643c3918227a209fc4b304822d8c0a88b3f083a03045b380d7165a0e441e189f918e233145d78747027e03045b38151167e09041e189f918e23c7c5258d490c8e2d7c841872d12460e449d38a0311423314660841d089e1a4c69946c1866e223a227cb5f01822d9c0a88b3f0722113a259c3c302a22cfc4fc8c711a92090420e84b321a62d7a259c7a31ad905460a88b6084e727e44fb8c7118a615cc4264041896612bc43c804084673bac1a783fd07f6052414c898882a303045b3901104662da41398c7501822d9c0a8812302290ae637786f50d4e140a139c23316d20ae463a8b650d822dac3d3815116322d8c4a491a113fe27dc5f48c53179608a413946c198ea10cc9d1886d08e630bc4208eb10cb61974160885c857303045b390110d822d8c15c8b5f0d3a03045b3815116322cb4199823316d24e8c63a8b6b16ca426c3d389411f6a3154661914503f61194233866d199d1b061208151163203045b382b916be08cc5b4848f12821b0463a8b648d831a743cf86c09283054458c80c112822d9a15cc0c116ce0ae480849fb90da2a644f142b9965a08cc5b4815105722a9a4f1c86d27090ae675884a9088a1e3c98d423382a22c6411982b893770b84540499f9db655da119c0c104662d9a4cec5b5153521ce216834106e60dbc1db822080f721cc03d430f8c5e17944124151861e054457590130b4e44b24abc33f07460d2c6349473095d0c3e0a88b9f15d509ce2478bd108b23ccc58c894913f227fc6628e3704e62fa44ab427381822d9c5758bd108b23ccc58c83971b3e19bc89b848f149608fc1d58521165a09cc6f3889112360c3c3f287e90e9e22aa4abcd9f0cde44dc5e88b0300522a049d68b60929303045b38819128318041ca8aeb0d7e2c0a453c18f26920a6462d41578cba055a446c175004121be11491b88b47496c2d148278e0627ea3efc0df01ca0f2a227c201089d1ed692d859a8f4731cc1e14799868e071c252c4a508051cae45c87268d8320644fc8cc1271a27fc5f48e37117238e43a491e70e3e1f942c38eb321be452a355c06d09f617ac9289119017a0ff2350d3ad0d4a092c8d98eed032e2a022adc84f05ba156a2c7d4bd07110ae6596808713f20f0a09fc2b919e9027614c8293027e007429e92b30139156e39087230d56156c2c7847198ba14d21e1c0ff078511be2378470807b00f468845b18eca1c02277d34d26d50e1e2f28b4e833b0e8c19f916d095e4ddc0ce809110360e1a26cc4ef0b3503fe07f80c116ce1364581839f073616c48088b3f15d603ac5e1894928ed16c60608b6709b22c0c1cf8aeb01fe0e2c2fd8dad169d13660608b67202203fc0608b67077a0452261ced31c4d0b7e34e824b14f90b66437922682a303043008b6681ff03045b38b1907220e541cb8b0315d6090459f882701fe05445b281c30e062d845af889d16d609c60818e1f2515070e41380ff04e10546384815081ff070c07f4241969e030488342338c02468457541938fca130c44641638e062672098c4a507f5035e0c980d7061a090458140d78fbe27e409880d708b611740608b67198a355c1c88333080e0d7450188a113fe38dc49e81931496126c0b181bf05b22c0c80588ab0fd239a45b0833320160e44203835d0f3e08cc462890f0bf6136216cc49b02c61af4525823f16c20b6415a82a70fca0f943cc800685b322ac3f487eb0466235447887b482631f7c4fc8cc5091e04c4120c48f031303045b3860121d62baa06bc40701822d9c1c887df1406228424a833313f233141ae816303263fa4249917f1aae24f452583df1b8a07440c480ad05a6307409e88d711b223cc3b487f3040e16c43d180d68327101c19983cd01822d9c1c8848f0d422dac95586c11c7630d46508193092a) (ReplayFast.packedGroup 6 0x33d446e89da824b05ec1a38125102a06549bf920a832b00dc0bd834710ba120c3858c8307060ed44ed4125806e26bc2418347024a0e240f38efb246a05d468f8020824b00dc42e84830e1605ec1a380b9155649141da8f390bcd02e60f484a51df500de0ca8027006e04940bd8347102a12b405c8df719f2088c36a806b059e1aec2898a8a859f10ec3c08293059e2f3c1964125832a009c0bd80b9188500de1a38bf119f20f140bd8347032a009c0ab84ad017226c400783cd006e19a40928b4316da0fb45834037887a527c786803687db009c6fb8b7b079225dc5bc4125878a065401384ad017237dc4d884b114360494660949f087a0fb45a08aff168e2c5471c8b4487db0f140ca8027017226c40078df709620494a4f843d07da286c6608a1f1c6e22e44c181cd02f617342518afb16162c1451b87a7271a2c243a490590552062c21f8f18887b1ae43314125943e38dc50d88b902f60d1c0ab80b9108a04943c086b9006e198a1f6c347087a0fb40d1838889634fecadf44a3878a065401380b909461ae48d5949f0cc5128e0ca8027095a02e46fb89b1068e56fc50d8a1f144622e471b88a1024a1014251840308b21b3c79f838d2032232a251c3471b550496742817b068e055c2568df7108a3adc09243c5868e07b440a4195832a0f1403383af1922148423683470946205435994bd193d128e0f48efb08064efc2188020878b065465c8195075e3244414800f13620f1431a8363063220221b1c3471eb21cec905419582f60d1c0ca88291362128c1e288811f820d8c7ac8e4d0e763334283932f13b6120434144a3832a26c4007817b09621c543348363801e26c4414831926a2286c4268aa50aea3ef2112c3ed01890656414817b025220a40bd86f909f23d1c99985230b7a32720bdc22502f6009c0328cf9032a2cf41d788ab1c550656247817b004e06544d8822519f201945808a470092003c412948f09462c5c1c68d4914122854629895b11420d8c47481f517ea2d5c7f58b50894705ec2ba819582f6009c032804919f21c2c2418825167a26bc5ab87cb142a22844748b17032a128c8d248e980ca2cf458094cb083a2d4487195548f9701946a4883109462c5a112ccf902f6009c0328b01044a1c2c59e87cb135e2d5a3e5c04900ca2d54007874b1e0e284471b95b116a508960bd8049044a26c40138065104a523c4d8806516aa3c445ab8705025a30eca628de0844b05ec01389b100ca2d540248b3d075e1484a478229280505ee05c8cf9009205ec11286ff1261089605f84ad02f602e4675417b895a02e46fb8cf90092003c47483c91d0a02fc4d88669128207344c086310f9617044268a1d1436287c51189911bae249c4c18e37114208946dc90030c2602d40bd8ce10b1a1314481417b96362d045b78b05245a0e340bd91c50de9250647480bf19f201249978e2b23be1aec282868309a62e7c2ce932091d30124715873b0d6e4cbc9058e4d0a0e23a40488481029248d2474c01d0d0621a491548ab8e76228e35b8c8e90bb21a46b180be86f340bc1bc47e1a4ae121a3e5c065004e37dc1e48b43163a2de42fe8aef21c601942fe8aef004e37dc5bd8b6d271e500458347bf8372118c24a41259bee0f2428b8347108a1d1c09282770e422d145c18da50fc1049609283fa817f37dc43480be8f570dfc9288d8a8f4b08b459b47a384760482391c9b117251bd6299852b15291b764fb8c530dba27a434e8b812ac631aa36eca03114227dc62989f9198a170447a85c70b92247c445889311921b7459d8b4d080e34cc1ae81bf037a036236ec66918d62134ab187bb06f222c459446d59d62168a2d2c7430e7e16940e3468d872244c2182c323059d0906486896f0506452c391418b8f4a50320b4c201212e174c1ad816914f103ce18690a90936062c0de88ab01e5062619f838524ba0062090c5eb024213ec36e917a82b71c046f441518f524a8a08ac6b91565035e6be80c1846207540088d5e801f2d840608b670c022bac0078115163205444fb8c5313fe2fa406b8b2d20120d1c5cf81031c56214427f869b08b24d720a8c0c116ce054470c8b3e822b03045b3811501ae2cb41a080c116ce054459f83a703122c0c1cd815b28c60c145b482411c9203ac27d8405114617aa182c3a701ae2cb40ad830528c5056e0c483a701ae2cb41a0868d087239240ad468d83122c0c0a88b3f01822d9c5af923d13ee314c4fc8c7119820e9c08580d7165a0d040078b69048203ac804924114324fec5b1418982a2062207fc33f21b23dcc78e40d781fe2da40a88b3f01822d9c06b8b190bf618045a78aeb007700ec913865b21b2392229ac3a7067e43647b9943e82d7117c0b58685186903fe0a88b3f001e117c07f80b1881a1a34428816b24f9003e12080b116be003c58c80c116ce18041ba8aea896708ec36a8c0e88e31ad456e9577074e1eaa182c0c116ce0c1480840b181822d9c058901084673e4c3df8ce0827f03aca3240b18d7a003c58c81511c8e062419f80c116ce18045758bc301d60e9cac8400f96c204fc5b48151167e03045b380d7165a0e445b58233001e02c45b288190e9227fc5af8be9179608a4238449d8d663b32238c483049f0d1c0e0d1c7071102c60a88b3f01ae0fd4596400f82a22cfc0608b6701ae2cb41c88a4b001e)) (q (ReplayFast.packedGroup 6 0x2e441c18389071624fa06dc0db018903c6013888510c1037635b87f71bc903360d681a90c5a109c06240c3873a2be2057c29908fe023a04cc0b50a6614ac04c40a7804e297c59b8b85027204d437a4089973215ec09f80892442483c96c4065804e2d2457a8b2317220e3c63740439c560d1c02180c528ba05245df4049972a2be41a39013173e040c71585a709ae010c06f80c5192e05243414043868e07b4a158388806f20643914027809202bc0218037045a009c73186ad014e0002013c0af00860ebc8cd9161004e019412140af808632e402489b119f202bc07890b5025201440618107248a320c06682290212545c2f88edd27ba037408e4107867e33e402190b500a2331c8b684a1254a141c2ce94ed0bea3d5c7aa9506819b010c0788027113a33e49228c8304520424a8b85f10cca29447ec40c3815e0cfc67c804301e232e409489b114a62dec5b68b0701860334083411d8d0602542ce881b1eae4ffa083c037045a119c02180f1004e1d6c18f810713be2f7450889c51492328c50b87ad0605030e0218cb916f602bc078802702522db43ad833f0776208c67c89b1006e033418f8a1b020e2f74508927f001e030c52886651395041e0218cf9216a014466386c50d8607d426e93ff1afe17942bb84a10a36392c64140cd8d362052057ccf9019901266258043815e00dc1168cf90002010c2e6804900ca009c1d480af006e21a48028e8d2405041664a885e8087010c5a9811d020a010c1d480af006e08b458e8b43043e101c0838aef037e0e3c67c95531996479208ec043006e26c4ab18107015e0ea401b940912aa24b467c80510af24792082c04307522dea021c3b519f202bc0218105006e009caa783a92836006c00786351892283c50a8dd71142306c369810706261ff434e8d4309ba2a8c2f48a8b1a1639540a984ff26a5041e47192e502f104161d480af1cc60472021c0af188633e41318cf9075202bc01b801b001e21a460d8fc11d1a208461c86d3178e010c332868110c23364317865d22c62a2c0a983890f5603dc2f484dd020a0ea405780372b2a08b2082ce8507520f240578bc7006e08b40828aff15f62b8443a8b05037e1d247af89b5137a272449991bf21ea067a082ce85020a041c199829d078a31f473e8b44878b2d042038312820f2c5458d8b1f2102241ca514105978e041458a8b1b163e4204a5190b11ebd04162e485c7101e041c5a081051689041e203830d18b22bb41898b6f020e2554a0b892d0e9a43d445943b5875202bc01b8b5719f253041da8aaf10d21bfc74683c90a290ed60578b17167a2c041c683a9006e009c49085f712fd0ece4d482ce875337dc995861d2656098e05780cd806e0332057d1b7015d062600d800e815f4b2c0578aef194e0ea45b68b43076a00dc1168b070312009c18c840d07fe0c34736932b16f5062658383b516f22d0c6fb83c916f6098ca5240af876a3a1401b822d0766003c05785cd00ca18c42e080271bee0f241d4833f19f2062475281cd24ba491422c81a91c16208c24689b105a219a45209289143a286c19d8cbd1372260c68190030c2604dc262858d15410ece1da801b0a2e15d2057c3b51d0a00dc3028ca70766333461d8705078a21a4013864f0c6a02bc4198a0f142a26e445083130d8a1b0c0fa84dd1afe3b3c64e43c5876a0f243028e85006e26c43348a41143a375c37786ed045213fc611924527ca06a434185f087670ea41da8b55167a2ba45a88b01076637dc1e48b570e923694131ce5704c5041e0838b40876b0ea467b8f4711b90ece01b822d004e20940328b3d081a320450a88a119ee208c38291a486cb0d9451a432d837a2582167caa90c66185a0cfc721033e1c7a131c30d006e08b440b932313ea116422f8405081a49143918d7f004e206c17b8bbc844f078c3bf4195a6a227020bdc59f050502fe48a90c480c72bfc0318b44814b49fc0528b40817315fc52c40938afe15c43a040398a9a476c2b885ea806f0d1c0bd80370072024c7ac911504c5024e05c83b5075e0ea401b8517068e05ec40a94db00d62a2c05f86b5213e517479c847f012502fe0bd803729b601ac05c83b5075202fc1bf85e9044e06543828a04844f00dc28b8027003602e40bd83a9076a536c03580bf06fe0d1c40a85e70c5e06ac50889cf0bd213740f881ed039a0c64151869b136200e41e6929707f617c420282c5254a13fca71801d0f3a0b446f0866f0cda225c48782830e422de47408b6e832b02e405f933328560dec7c585f2817f02e41d483b502f600dca6d806b1516509a05cccf9006e145c1a3817b102a006ca6d806f1cda11b42909313044d00de1a38037090602e41d98ef5208e0e0c05f91690346049603581750f3502fe05f803709060d1c05c83b3070605ec8238f59297a54d466d8db50bcd02fe01b80bf02f502e601b817b017202fe43494f9017d02e605c8125006e120c385834717da06540c18223248a320c0d1884a832b120c1a3818f19b605dc0d19457071102e60928037135e120c385817b068e055c5f681950172088c66d8d1f02ee0082111c18308ad02e601b8483068e491405c8c82832b3bac35c829b1825049601b84830e160d1c42e8125032a26847758ef3053652440ba93bf1906461c438419582f600dc1a381251eb22174241870b181a) (ReplayFast.packedGroup 6 0x2e447c793490036003c62d82950532459c2028741025620c42928d150c2d00e6013808f04ca08cc24782690f82006c0078303012a0244a99830f10ce1994045829919321cfc3a0840510261adc292854d22ce01bc79d812b0176088401c93a1104a0e2c30b899b12f632cc509881910622e42045c027061e006c3e0826904ca08cc18188670cca0c4c045834b10c2025404780912a660c7c5c88b37161a2bd4640840d142628544d588a111be03847b789f50f6a1adc2d782fd1c9a2fb4401850d0f2d0c7e30086d915ee3914572408b804e123c0458b23164a2c4c7ca8e448117009c247808b2afa283c4968cb320562dcc79b8b368117009c5c88b3916ea022c5874313804e006c007826904ca08cc189863517222ce45ba8b0f01162c92189c265003620943178303012a023c3e080912a660cfc7ac859a861f009c1818095011e1f04048953300361214a1694510d6e476c2a685710ada4da442d85f30bca55dc46f43038f820aee62d88670576141c36942bb98b617c20b9cc710036003caa78c48811f05cc3bb87750f82023c15d801b020617d495a87451ba60bce28385050da6309a172c0e91f210aee013826527f2009c00d800f04d208cc3a381731d1a1fe43fd87f5011e3bdc31a8a0f137232cc15d80e1166d0aee013860115de2bb434e923d1c221b1446f8ae107160e440fa906904da41c411b856081c3391c032408f9d1a1ae435b80e1011e19fc14ed20b0be5038694e86810be5023e3fd87310d6e1ae4409869b0eee3ca43a3826504d21f0400e829d004e2e44244920b011e0bec91f80e124250a76013801d0ff61cc435b86b910261ddc7948747046609a43e0801b001e3bdc5078cb30912482c0478fcf05f648fc1c5881916e62c345368b2301c303841b98175018905ce79487c102e50a5662d885b1e0505ce9a488a702e6316a119c02704ca08cc03d8b4884cb1f04172886b0ee648e46c78295088a0994632429590d648e414a877305ca1f0400d8183089a0b1415f83eb259e1adc69b92f8852b1dcc43582e50f82474c42091f921b209964308571258508ce00d823300f62d2c1e0826506a21f049a488a718b610140578f951b8d099603d8233162a120c1a589ec81130224913423380f609a43ed8b4300360f045948b4b1682290c00782330b92171c3bd82951032371c70889ff080a553c20b8415067e1d945f48f590dd22b4c4b3888906de0e941f88afe84671a745948a430036003c424870f052a20646e38e1113f227fc4fb8417082a1d944c1898517d20994374833b07aa27644448619098a14b41194295871627b40818b9f202643ac2828c5b03ce323a134c7c1052a219c24187c1052a219c8de87710d6209a466886fb0dc10a563b887c10d621cf400d867f23b61bec51742698ee22ec2121c0270f82463c00d8e8d020643ac43585f5161a2e4428385051f1e1b4c0a9886706960e248078c5b16460bbc1c583bf09961ac48204065804e2c8c199886b0f82463c5c88d2b00363e3c4188a0912b6283c4968269134a254c5a48a5f0fb6003c57a824300ca0e3c0df904d25d643d4332845b19e609e424d8d6116b2155c06386130b8e427c5b98a7303f60c44447891e84d3009c00d8c711f1e20c2121c027231e006c0078867269211640328b36843f13ac26d41cb86323bda0d1c0271bae32cc40c8e228013090c24183470036002404881a30712079c17783fb0806362c0ba80228347002404a82430906006c3cc82ef052a2aac1c5920b020638ac26981a3061e20644fc8c71035640da0d1c0270486002400d809509061e6414a82ef068e3a14715920b09a60bcc9a481030cca2aac1458277001e2e445c28c8d16fa2bd47c78ef726a228444d289cf0e421e7c5c5918f169217f47b78b590b5e276c1348796824b024404a8483068e006c74792df05e61e62004c3470036120c00481251b56087a0cfc027039504c6742881913f222e43908b0916de425c58f4125a2d2068c09840098486120c1a3801b0712002411b9169033e347c6c581250045067e62d802727e60d1c241838307620e941c58243079a006c00793490f3a1f1c00e8187020e0c6477b8a0f19662064695819e820f2dd40838b7e833f009c00d800f10922e445c28b73191a2df45a48f8f15ea20bc98381bf142237444e782dd0f66162a004c027068e120c1c1838b071208a4121801b001e08f474281e91df6067c2018405034e4d243ce8009170a2df475d8ad880133a1440c89f913fe31c45f486ef00122dfa121c483068e08b41c482431df6063c177823d045a0d1c241838904863bec0c782ef1e420a7c037806b05760a741818cda853b0d1c2418389047a35a422a86b315a200743e393490b3a200a121c347090608b41c4824303d20bbc1f991688487090c1a38483080608b414e85a106074fcc68f80f1003a16ac2d485f8853b090c11683470906100c1c4801b1a3e067caba8027068e120c1c192df094e2212121c3470906100c1168243045a0a740ba8793068e120c1c1838903ce0bdc17483030df6200c373850b0be90c0e1b38cfe853b0d1c131c5a10487316c2f9422da7b2482c3598e2a834745a414f806b0345087e9df819e8353009c46f419f87f622342014179866e1bd20a4c4ff18a104fe26e925282530d3c26a411d94f2495a083c0270f3a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc34132850d031207945928065052a371caa783491dfa4f0421341e58d622bec0c490f91fee07d44f9854d049a1cfc3c38229292207948dc41dd95f6026458a8b211cd23fec3a3879d23c21ac439f834913e643e414a41db84ca1c0c53085230aee2a9c52a416784ca13e452a412584ca162c2fd85148133026403d8b20813311e413281251636059c0c489f9013231c493f8b24824b099423c812502cf20642c5838b150504963ed818913f202646388b2500ca3bdca6687470d6211e42c59013270645ac62d409984ca02644fd8a54813321b404c87ad162611cc43088630b56253c09281a70039026643680991d1a2c7a04cce2910da11e443085ab0f3a1994407880d06622c6c4fc88b91306330450089f7147606243a4872120b21b1413b81db054e14c4299809922861854589833b03ba0f6413f888f02ce225445e818701ee18e23d6c189163621b44fc88b9198228ec23c87ad10c22c7c6fa908f0f3a3d7c81189850e4241642e085c90502004c4b28dde8f5b21b40c48fb3162e318474f406998b601a23d5c351072e164c0438af68f37170488491828f331f942b187e88f0b062400d81ca85eb201c17a834a80bf0b4c02f405980b60162012c0250e091dfe1d28a7680070cd400140058e960012341c86d15590d36359834c8c5b21b4316466180d633f2302c6050cc1197e30286828c57181432f40218c0a0082011c6050045154630285508a9b18142a645538c0a154a0aac60502a9003e315800e8c4b189400746278c4e003a3bdd45d001d05160a2800e8a8b151400746518ca2003a32ac655001d196632c800e8c43188400741418282003a30fc61f001d051e0a3800e829b053400746538ca6003a32bc657001d19e633c800e8a93152400746758cea003a29dc53b001d152e2a5800e8a87150c007405f854a2a3202cc05900bd0fc600883f08007000c53846e3945e1b8a364c6c9150900c60188a4c8eef1e844bb4731938a285a07ac0f50f491c5641b91d68da3204c3684073866601ca1c8c39121551c361d694988e17484c15046398da64b7a22ac6fd08a904861098120881f170431c425f80de097a016c02d081d002e37d800a8e0b0e9c55f46ff88723a8a37cc70913251b86518823283b300c453a402f805e076236cc031145519f6037867c8d9f00c451346ada8860a8233fce870e4511c623a8d3881ff0e9c07f434da3de11c2142c34d0509198e35b89b6838f0d1c0e3463387463c3a316c4431f2d1876900901e85ef0bdc3ea460390da2fe22fbc3a521810c8638183208b5b1ad46e0429ba06e0a8204ec29b0139167e32d8cb482af0d340ab42b185620c3a2cdd1590f49164e30187a48b1741c41324579aabe1c8a2bad32d0625158674e81a48a5b4f1c1d7452ba5da16b41c2450d8a260e441cb850d15cd145e316800e8a2b265c58b4513962a0e74571850da1d63e52285c99709f23ee21d8cb2505420e445a5438582060ec41c244d5a9de0c3c1198313034a3bb44c58c068963040c9b940dbaaee036a1c0c38107460eac0004027804e3f32256c0270fbd0fbe01383ee84c3009c13044a5804e1e12195c0270655128e0138ac481df009c0774035804e00d2029c02700a512360138ffc890b009c53f4451804e4252226c0271a7d10fe0138e228147009c051443d804e2192213c0270ffd0ffe0138c8c87e7009c68243ed804e34aa1f5c02728890fa6013946a8797009ca3343c9804e534a1e2c02720690f060139496877f009c9ea4247804e091a1ddc02711c10ed601383ca875f009c58643a9804e297a1b3c02716910c7e01388828627009c5c2430f804e2e2a181c02710f90b8e013887e8543009c5c84295804e2212134c02716b109960138b228487009c57a4233804e2df20d2c02716e50456013870c81eb2cc46278b2e81bb387c23a925e819b009c00d8b9116b21c8c32188df019a2cdc83b927c819b009c5ac801b11be2e443218723091e033480980dd143631c46a48831164610141a08f2b0d06169c5cf40dd804e003c33483cd091e214422c8347069620e459140cd804e2e445ac864300361c8c0668d2b1062282462990130cca52bc07a93fb10a20a64a2e834f07d103361a08593019a03d4a2e80470a4d03362c98341019a2b1ca1492730349033611981152942037406692730446319c7a541158d7204547bc829b069a44340a38401240243f2066d4a101ba49cc1118c67069e0332119c341158e164c93980dd0c5a150cad6920f019903760a380dd28b9033663d85d118ce033400e41a588a2053415080cc81c349345ef889080cb18d45924039a1fe2e9c85e401b852a019401c8265046609a43ed801a811f05cc688401b8e1e006c0d280e08117009c047401b847e006c007808b14c62ce45ba8b7f164a0ccc203869d07221c7440c89f914063304662893d130a408445092fb1aae17042e481fb11ea2224488891f1186554469981bf1f61022e247801b001e553c31a8601091e44f48758ae280cb009c0458e8d052a2cdc1218064852b00e43e09349015e316a045c01b04ca00e4119808b052906967ad801b074a0cfc7ac920b15a603141c1836f034a4e5a14ac48f01c23d6c3da8bed25ae0e9419f955d06ca0dba070c027091e023e87588de81171f0404586652691022e01387c1011e0d04171801b04ca) (ReplayFast.packedGroup 6 0x1f6496869f000620d43b4871711b223d409d807c86930d1c21c8e4884fb0d9c0858f6f0b5e167c283930f108a055c10fce2b0bea482c2698f5508d601420bcc7230cd211844298a1b1172260c50e87a506260ea431786371a421da438b826511b218dc34f807d0c12424c09dc179124d01f603e872704fa23d4167813b124d03de15d86bd07fe09a405387a5053a1c8c334836706261d543a9869f07521d1c07b8531109a287450d892d11721c9c10f862f0c6e211469087690e5a101413288c9122a0a0c006833503a20d6c1b0838f01b1087e3d283130a62160c334884d1436260c45c86170e4e04ac13b859f261e1544200819990260d3c282821e81ef0aec13480a70f4a0a74391866906ce1af41ff83130eaa1d4c3a4874704663bb451188a1069219a477683a90786334c0ad85b712fa22440978a23068e0ecc22c83f3033203dc66a43c3837a06e454843b38cd23bb450d8983143a375c51183a919a6056c2db897d12ce2244231812f0332185c07b85330a06464c65b434986ce0ea43178637108a34843968701080a0994491889708c606e43df8497048e0c4215dc29d004e1c8a053c29d0e460d9c1a4829d0e460d9c22f83cd0cd21af41ff83130eaa1d4c34f83a90e8e24f44c183c305761c6421580a70c5e1834422840507c50aee14e872306ce117c33483a906261d4c3aa83c31172260c1e686bd07fe047434f87470e4e0f3c13f82810c5e18dc1d982cf108a1c0425d813707ae225c15d858321b2154c3c443c3930624f433487b70f721c4c38883c30c6e1c0444b81370c36203c1f340a78c2a029c944442b901e18441f343cf8e4e184c14085c707650f0e3db87b90e22185c09b813515210aee39183670f4a117c3aa87530d3e0ea4132833305760f0c49e83df1b8a1c4c305928887871c8c1b383490f490aee22f82bb0693286c6c842bb866624f44c183df1b8a12e414085c713510a7635e83ff011a0472053c7a50672029a083c1070e8e012c15d82f506920d6408e90b9023a0a742b0435989124d5c0488095067e06243e69533102a1adc9058c8f07120bbc90d87410a9a01b42b88155108a0da4062434989124d5c04880950e8e193c3e68e8d2a660a5432583a3114646d215dc1070096316c0ed82bb0fa616a42f84085874a0cfc422955d06de112c10682171d62021214ec74921f507965a389dd1689076e62d833f222a20540c3c6b70539041e025833f0036023418c818718b64a9408341878096006c18c808d05ea0a6a083cc5b0da600744338109020d0476189830f0e92069204ec3130e960c3a025c2651476062458e804b1636076c00d8b2103ca20644fc89ff130638dc5f4811d013a05443d486670eba1d7c8a28ce103ae061c2c6850107662c4a04ec11d101e0cc40ed801b1642012c58d826501322c540f28819140622844ff8e3713f2260c660834910521c3c58e8c61147606241e1842b1b323acc36187eb09ba16bc2af83590932126c6b08459079e1014589891926620fec1fe815900e202745db85fb0b02196c58b43598abe06e434a868f112e184c4b8835888570f0c08e81db00362c840258b1b04ca026458a81e51032280c45089ff17d238dc4fc8983069220a458e8c61147606243ae875f08ba06f4380872d128a06e40de880f112e001c85487e908561a5434792a688bb076c3a3811d0662099404c8b1503ca206450188a10692126424d8459079e10145899331108a17ec7588b168787076c00d8b2101322c541868afb013243ac2c5418789fe076c00d8b2104ca079440c89ff1c6e0d2458e858302a23bf43a38a550b3e4c3c2f893c1078504760ed801b1642012c13281e5103227fc5f48e3713f20d2458e8c61147606244c290210b82172458b845d023a13fc0c38c1b0be21a049e0851502a21d1ca99828c8a2b140c4b4896d11164764405418783120d242e08b1703b6099404c8b1503ca20645018187037219aca4891bf1626144e60d859f0a2904760c483490b822c5c2e481db00362c840258b1b04ca026458a81e5103227fc5f489f91982280c58e8c61147633847c9879d1836167c08e85130cd646fc58985158e763bf498786d50f020f0a289c1db00362c8458e826500962c6c0f2881913fe2fa467087a90f3a337c1a48a3b0d5e133c0e6828c823b33843d48cdf037206f43578891023a133a146c1891836167c36986d510ce1e0462d954b051a153435b873e88bb012c1328b1b03ca206458e89ff17d203dc2fa84ff19be08a4179434984ca0264289804b1636076c00d8b21164a09940c480651751076e132804b031207941a48b250632076a1a4c04b03ca026458a808d04ca2c7458d8c61164247848408819228a36644fc89ff039e330471b8eb300b2369410288ef11f208c2152c81913f231c43c241e58132144c132418d88ba04dc1f183e1092612541528281101e0cec0d8818d0dea186a092c6a523124eda025c04b069207943a3812486931e0c09241e5813209942898265164a06240edc0651c21059e5d1866282231c0c373404b82ce099404c8b151642076c0288afb0096143408882290206077617985f483b7013c2c5416784ca02640b3850d03b620645908b1d031227e44ff8c711c6e31fc5f481dd0b5e146c27f85070a0a383c58f81e50e8e3bdc6de41e58d62026458a8b2115f6)) (q (ReplayFast.packedGroup 6 0x8ec40a43d783121d1c1aac4f90bca460455182130f2e01bc302418f835203f601881a506aa09a407e8331173e0dd480981030b4e099462d86d306660e243d282ef0012063c715930f09f60a5a1aac04101fa068e08190eb03463e3413241a3875e08cc1b3833106260ccc1eb82470f4a0a84241808d07120c3c114830d0f3e10fc0d189c712aa278408787e9049a1a5c1aa849a81fb1c8c119804106620c4c21c845d280e55dc07e850721d6201c1c4800107e61e92249c99f0be5117611490771be510e601881a50d6a3a821ffc277261e0fea1ebc829101e20349ad835780121e921a2c74f0e9a1ba20a7c06113ae1dba020c031034a1d1c02083570f4a0ccc132834d029e0a8404e8cfb075a0d2c40386fb241a46720a7c7a5066609941d68331088608241a28215004a053a1abd1a1008104ee095862f001204ea086c6510caa01c410e810d051e18a424e80e482771c8c013811c808300c40d2874700820a8404e813b050606a41a9c3a3078e23dc15ed18110790a761d18f8326aa2f32141caa70351089e0138de083e71494312413b80820a8404e8031034a06a413283330f4a11b419887471c822eac35a954d0e5e33fa03ec46d0ca21954989950300e20fec15e828f093a1dea020c031034a1d1c02087a5066609942218845042606a2020c243066210cc236894f108a21041fd812b02ee3b4c317886d10f21c8c56d811d00fa195c52e804080fb10cc422894f066211b41fd83a3075627cc03e828f0ef61acc703411d901e19a4902884c81ff47fc3bd407d9d6217f413440318e8e1af41ff811d07ae1e942bb813b07ae01f4189829d0e461af41ff87550ea61a7c1d4874706ce00c407f833503e6287450d8a231bae22e4450822706ae0d4c06a802d0f7e124c24a872d0dd2265448a8bff0e4e14bc26283c30466462465b422786ce17341d481a921d608cc53583ae81ff01f42e6826501fe078e1d381a88393195c03840ff87ae1e9435e83ff0e8e348421c807d02761734198836d06de112c07f81c9044e078c9a64227a7ea174411341e38662112c21c836d03c6195c03882bd27ea187c80941f3a36608ca0f1c33106da1734315806f02062e8491f880681ff024411381f280630cc43d287230d7a0c4c22c845d006209946908439074e486c649817706da0dbc6a2822703c603fc04880bb0046195a018c36708c6118422c880f06620ea419a833702064bb48078389075e0e2c11482010c6e1edc336884d143a286c4c8892d11720a0c32280d50062178231bc2010216224402988a509c2013466b823285071cb4374891511120a0c2978bfc8c1710e490d8c93269a0dbc1b983a51a8904ee1eb87a500fa1734189829d0e461a7c1198027027611641a381a902064bb41a5900f07120ebc132838b045208048879248827701f430585c30b8a0c4c34f829d0e460f5c119802707c61d541d491b3143a286c6eb88b902760ebc522924919c2223c4888973218a2ff42c68d5e82770f5c3d28347053a1c8c01382330276117403e461b8b1a361a306d49b1af9182e14e872304661af41ff83d700fa0c4c08e87550d3e1d1c4938a1d23661c8c18987a50466009c5ed866d0cde1a7c4c289c1124e27341f1857706ce118444b890f0b9e0a0c0ea8d7c8b9f225c4b8869f17fa357c2628d868aef21e478043e38cd23e121ebc6bd00fa0c4c14e811d07fe1d543a9874707c60f5c2bb82650e4619a4336866f06261a7c01385cf10f212921f3c3e70e4e04ac29285168c130ea444b80530e0207ec54745cf86ce38ec22f8407143a286c493856b127a17142d483de8aef1c8c336866f0cd20f8c189869f07522b0c1b3845f0466009c8d98a1d1436249c2b5893d117217142bb85a984fe160614080528aef0f7c6af840b18b9154e33c8675003914561c58393201e090a252c841107e195c63243d78d7a0ffc1d483130d3e1d5414e872300fa1d1c08e83e3004e129411983d704ca14542a98811210a24949448933136a2fa422c85770b020ebc1008c4724922a3c11486d92706436c2c1c3930485154e24783a90d3e1d5425287530e8e15dc07c88c1126e1ba42c183af0b02215450e892d0aa5160e1008a8f125e2f742e78c468aef1a7c14081fb0aee0ebc1158a4511b6271a2bbc28110f2160442a8a1b127a15da2c0c8791a36195c41f45779c660f7a2afc3a901f2230449b86e90aa717f41d090628a2b099439183670002140622f8a6509a743ac12143d7867e0f5c25cc5fd048512962e08631124e4a244cd846508ce2ac430943e38666099419883e30cca404c22ec5cd03510f8e39185cd004e08cc0d483d78e460e9c1d9c103159901f635e83ff023a09a463a807c870b260c45c83850c22182c1e74385930624f41f2871905020b3a0bcd16d276505560d3815480fb1af41ff82690e8e01f432981790693179c13ec2bb04fa179215dc6252a1a003a13ed0451d06566431341798ca621142cf930e814f194c1898233014e3bb207bc9590465029e33284a50c4e15bc88c85ec80fb0d9c35e83ff04d20c4c14e811d0eaa1d4c3a380a70f4a0aec07b82d102f201f400e859f261e21140ab810923be17ca03ec7230cd20d9c23088531436260c51188a1144226ac45c8a1d1bae1e9413483a904fa090c1a3834904ca01f412383af046604ee92482290709) (ReplayFast.packedGroup 6 0x1994337866d2366379c458808312e223fc0608db1196d037e189823307c609a2053c233002209a418980410062069405387a501be0f8c1a38e2b27b21accaa68c8f0ef6038c31386750aa60fcc9c040e3a7b238ac359877b068e5534062817b06d2038c79e417b868e38ac9ec80ff0ba20df42a9850726010566986884101c7195c98740df891e029c3d283af062608cc0138011008200c40d2846d068e037c0718df3034a08a40e040e384d2170c2e2848f0f4a0ea4337866d0d5e038c540860c81c709a42e283a90cda170c33786af2342090c1a3846d05a2038c13b82dd22820fec15084050c86369a071c6650b82170c2e286a50752038c65b89c111721c9c6af852512f2145c009814d039a03f600e877b0a0e1acc79740e38cca170c2e28347075213fc8e1930112d2370c4458265117e14540fb8ddc81bf1a945ed8927130a19bc3368a1d138246cc9d68a80814f00444248031034a00040f1833f17e220f2008c849006206941898747014e037c150809d0eb21d5c00887a501fa038c37e8e47000103f611982a101fa01e41328087143646cc22c954d0e5d03f6424800110260d4c14e40e381ee212415086df09f6038c00091ef25ce0e8c7c140e384660ea403c845504ca05640438701143646cc04b88b08023037c150809d014e00c40d280410626009c07e823305421d5c3ac87470022038c1d7414f88de33fa008c2330d4a0f342e683a90e8e01e437e826501ee0d3c008810d01561dec0bd8a1d1436053c493417b909a46cc33284590c4e0ff43289312829f1a943ab875918e222e478f8ab50ed224342e584c9098e44a2086c6b51d35004613287570eb217341d48747138231c44f58f1f021a2ad4006801111d5038e35282a101c62fa449285cd075204340068011029d04365f48a1f109a19bc04b91b3138222e435283cd021a0584264872681c7038c6be410d8d4a0f341d489c117d231c445c8a1f109a46cc04b86650cde05843938d5f0a4a25e43128061021a3c7c132416185ba05ea0a7c6a50b96113c4768975045629146f989c10cde19b445c8e43112d03f611982a1034a1d1c31a8eef143631c441889eb204210142e480fd09f239045d583551296179207ec2331dde286c6388a1d1bae1a940d283a90e8e01e437e82651e3e2ad444481cd01ee30c4a9a909e81ef1acc27986de81bf029c01881a50e8e037c21991fd108a21e432986692b7e28746eb843f01c708a4236824e81bf037c0538031034a1d1c13d884481bf1e940538031034a0c4c02082330ca619a475882a30426099431783a90d4a1ec463a830f0e9a367c50d893d130622e41e789850e3214c41c2842b082222ba053c03101fa029c12182a1034a21243a380df0f4a47f44cb831e81bf0a840d280df04260994254802881bf069448b85e702a62fc406f40a781fa0a8401881a50216029c13282130505029e1b381bf021603f41508313008200c40d283a90e8e0d441c7820701ee1e9415b924f01c63cfc22c80a7068e287450d8233004e24b445c86a502c2356c0a741618aaa0ffc75a40e381fa0a841898031034a05841038367037e0ea43a3845701c6158c3298669004e334a15bc0f70f4a03f4150835102161d1c4a88c53014f0c4c1198eef0ca6029c98840f786260d9c1c781bf01ed081e1b3838f037e21243ed831f23fa1e9407bc45f080e03da0b0c0fd054221243a3862f02c20c7c41f416186ce00c402080fd040e09941c78569037e0a840d283a90e8e1f6c22b8161029e0ad499a924e82c30d9c132838f0c5e06fc085831302b2058442282b7261e13ec2f582332232494472a837f017a256422c840322d20bbc9bc83c4856f09943d2912508be254c49e83e8840f15a41508367109206943a386ff0f4a117c994831f041e081c0b0816d2235081e3ed83a9040e0adc0a7420786ce117c0d283a90fb6083c0a787e70556485207ec031034a010418983a90e8e1d643ab80fd0c5e20ac31a86490e2e231c479820702160a0a103c5cd06260694121837504ca08cc35283d7143a286c4968927010e1e942ec836106ba07d41238347093a081c0e680df0ef6149a07ec31306ce00c40d280fd04860dd41328d491412314c11983d787763bb207ec09d00620694020874701f904ee37e813a841f0d9c1cc83c7075d063e776823281fb0d9c84f8e41018e08ec13283ed071e09e2020c031034a1d1c07e818f00820a0c84f821304760a84720809c81c7101420e88450541010602080fd07ae038c018820f0349115e20c841b029d083e00087a5076a117471540e381fa06a401881a50aee027437e87470c6e038c09dc21b19f612cc37340e3806206942bb809d0c6e01041eb88290e460d9c07e8243037e0cc4189874704ca0fb419a8337071e2eac107821901c6115c038823312b211641fe86ab027603fa071c3a902b22ad444484bb01c6050c28846378f4a0ccc1e382648aef0f5c07e8041006206943a382a1031e15dc3d2833304ca086c109955d26aa43622bbc72306ce47f437f831f1756090c132838f0dfa0c4c10c8eb1108a4c3c27d8acf046624a46298eef014d072632c81c88a5f1dec062445daa9a347221cc1a504ca086c1d2867687af03f40208331006206940c783d704ca0ccc3d280091c56120caa68383184a0ed21ebc18f066200c40d283d727a2))) (q (q (ReplayFast.packedGroup 6 0x31ac33286530c4e53cc8ee905a85ef194c424831f12160b3641f8843059a18943138bf70e690bbe2a4862485bb004418987230466009c77686a52816361c125871f1cca19bc16d84c50b7109b6384826c85a7204c35c86b708ed0ade2a18742855b051c1558f790ef50aae2a586b70e7909fe14994e708de188436d427b91ea3f7444742639e3e1924473426182c6038a120c1fb08d1017e50e8a1b143e26e44c188b91c6e359c36285fb0d9a301c3f287e31fc612fc1568ddf05a607442d9895f00be090212fc7a70465093e0a38626848b150c312422f8f3a4b3a115ceb30fc108660a3800e840f0d441ca852c807b2e0c01e8b3283ef002459c40e3984a1c0c27c85e50c5e4ae4409909f0476177c35980bb2a6e13fc28395350be6199407181f70432081c88285df213e1c0c95c86b32a6a17cc62d95370a0e204c98b93788433177c84f870325721acca9a85f32a6e141c40982190e45081e612870325721a6c84f823b09f20a5c2ef86b32a6e13fc2f2862f2a6a081c0714219a62e4de462d4207840e28c437689c118e24fcca44420785422dfc5928af723620e5c8a341f7a9de213450e8a1b1bae31c4a5f8de12912101423783fc81c7177c84f870325721acca9a85f30cca309411d84f90bca18bc07194ef109a286c63883f703cf0a841d88cc281c7177c84f870325721acca9a85f3102603bc2d08c5a80831c0c08685f52a9a3b8c90540318ef6189a008c74700620694008872301c60274150804103c6209c2ef84a90b45078e4fd81b8838b054c256959e837313e40c483551f362a8c09983b51516323a099cb9f0a0a2b22087c84506d617aa082c4a32025037e4368e2908f2041417b93828157062431885c1062608cc187879f0d4a040c056866518b6128c17a81e709120ebc13285f509fe141417980ab02a608a487485150de20d9c4e089c7061a33144c1810f20be184c1268533005d02b608184931a26079c3e986d310cd01060088723006201040c4831304661a94071830f0e9e1d3413486310b82027415081a507521d1c13089e912ba249c4e089df131a25ec4e681a90266178406380ad0cca19ac333849301be0d1406a826523020d0c27b90d881bf17043cf86a511a6259c44880df0c3214cc0dc40df8c1e47d43c840ad818e062431885c10752184c801812b015a057437a81cd0926501c06f9577018a0d3c3d24133862608cc18785c10d4a25744bd89e9125218c43cf81a5075213742ee81c50c26400c299853109ce257c4b2896700c2140c09781330dee224411786ce838b0c4c119830f0f3e199434584930d6a46042d686e504ca0ebc21f87e903ea09141af41b98a06383a09ed47928ea4cea071c0110e4601ec00887230062038c02087470279036e5cc84f323de2e64913857b0c0a531c0bb821501b504f60c481a501fe002409e86fd01ee04340a9920b04c504f6150863506ce1e9420683af06aa09941238cf303ea2eaa07fc86b1b1a0fbc71740e380221c8c071808d0541038e018804100221c8c07181a50df6099400887230062069407f81a9023f0e9c906870481ff09940d285f7069a10e2071c18904d20d9c18982330d4a10743cd40df831218c42e0866518b6400c3098c4105a204dc54440a789da13a40e2811e8023004442480410062069418987470466009c05380df01c603fc09e82a105c6027437e81b9063a200417c84b1035106e61348849004e0c4c11981a501be04f415081e30dfa190c17187d906460a7c0dc84051b4e11641a392ed0351078e0d286fd021906e60dc8da708b238320dcc1a525d20fb209ec6a51092056418f86fd021a04f433285531dda0c7450d88b90372078c32c8657107601c410c828b0609078e422800f261e1494268856d0e4e0d3c401827705f2100a0dcc61f0ef6211435993df261d04f637e810d027a051c3bd86b309a21b7c22a857b0c4904f637e86270a2e196432b84d10a9e4fac03885990646216207fc747006206940208011014e037c071831304661a94013813d0866211432c865700e2086418b825f0aa609dc14780ff08b20fe48d985171436149439540ff990e204c07f83fc827b00c40d280410022029c06f80e3068e11b41d58383248e09bcaa681092416154c8b4801d0a8a051c284862524c2136a071c7a5006206940208011014e037c11f831304661a94013884904d20ea407183671c76117c50e8a1b144615ac493893d114217140e0882903720f7c1f0813d04fe0aac140874d1116223c4a388fb0cda08c46f941b9880a101c9748264827b17141ef83e104fe0aac14088c1111e246c4e888d706221dbc24b805d037204f20e0c2a10c861212071c7a5006206940208011014e037c18982330d4a009c13480e305420274321807904ca0f249ad8413142217142e18de11b4e273c337866d08ca078a071c26904661d1c247823f0d4a129443c830f0e9e1d3407185c50b8607047768a1d143624b46eb893d1172015c132855f05021c9c0fb846708ca186c0f141f787ce0f7c33a86790aa610148b68ad50962474442241e39016014c4bc937083831a94332866f0cda07048d98a1b127a22e42d483e6838319b433786a50752116423288b1115e202c029897112da0a046af89cd125a375c2818cb70452073c7998a8f04c9038e3528927130a2f6c4e68a1d1382) (ReplayFast.packedGroup 6 0x6242e68b33166220644fc89ff1982260c45c8e3717d236540468b3502561d2492b8bca82572ccc59a83cb0e922b0424340458312167c60d80450a9a1b543c0831d2a9617542f9411383121804572859f1836011494581130a9a552c36a4045983606242cf854d0d7220540f780450e8a13fc94c4129837a396a05dc0370b3e306c9878efd017653e4289873b10ae03a6a4885f10a0a04a205dc59f261e306c9848189020215440cc8314809307ec243403b883629e201bc03b00922ddc01091850af22c9c59d8b4d080e00dc4fc8cc506ba031c3918d5703f61a3407787db290608fc53385e70dba194a024c03b004201241b38265034a1e9422f80bb0cd2214450e8a23125a2284506912509a60eba05dc021009209941b3803b0f4a117c0d286530692179c06382bb0a9202ec3328851143a24b45068e35075e090c02a852a8177194c2f284eb0bce0d242cf86270256514c05d87d1028240cc35c8291045d012601d802100922ca400090eb13d90126010850d195e008401d80490cd214344288c352a02084c5989115103227e4660860115ca43ac099947b29c1012602480210a1a00ec65785530cca194c2f284eb0bce0d2442884591c9a015488a85ef26f20712024c6530bce00845148626807700ec39188290c02012201dc59f261e00eca7c831f0ee60c8c14981c706c6335201dc59f261e03a40d2802104ca0044189848d007619a40c78a1d143626e445c83470466009c6fc8721075e09dc8758401038e446428385e70bd217d40ab88b480770084329803a81d303a450e8cb30042143440c40e9842e19a42cf930f004231ac42684590f3a07c41c380e902a907c62cf930f00420d1c71583fb03e21b5403586bb280e2a2a10bc0210ca609f401dc0e90bca00ec2f340e9996a179c98780e9042d09f632994f9063e1dcc42281ed261d087e35b85410e7907b62a1800f03b70ab40a6942882c3179425a84fb0dae4c420aac5e7223205540bf843b06fe1b520aad05b2356048603586d48077446401d402382c2301a010c353004229bc011883703b6008c0108a6f106e0552011c21f0043008c0909395067e0084758865b0581008e5f5802303da194c75885e909d647bc1b98211241617d42f980c50a0e069c32f41ed8046179a01dc00f208a189a011c03b03da09f440c89f718a60cfc32988150046084ca09427d81da07b401d828904fa20644fb8c5304261132151c6692add085e421821710890a261448d2080470cfc32e865302ae42fc072836d09ae17c42fa91df06f6008c44d42138cd235920f6c35303da29bc109821f106e076e1ac81da843f274c82d421383da29bc18f8773108a055643d86530cba010e19f8f5915a639349058507008603140aa85f283db0cfc0f68eb10cb6084c224821f05460b0640a8beb1bb2014419f8c1b0b7e04545308dbf0bc63b0c35d42a386ce00440f68eb10892087c1878dd9075e0c3432983130e4619a4645421f807607b431786531d62112410981a5091a2fac6ec83af06ce090c9ca87db0546087c3d2872308be19a40df831300220ea411980271dde1df44ac90791442102c4d58556843f07b431786531d6211241098beb06ce090c0df93950e4619a471581570d76009c2828cd30b5e087a0f6c35300430d141b581211086211419f859f183620543ca86d30bce1ed416082c7004207b442b82fb18b50dae18f8842868b0d141a9c59f21b10d1642289d3197d0d0e7ac8ad306e50c5660d8e591dfa316c98a4121842604843d186ff01da31e48bd884509f62eb2144c843042f32fc18f403b8b3e00ec19f838b21b22fac1b7836d01da01c410b825480770d9c14483af073200ec121428987164f14758833f051203b42cf807085131a241b7426b9ed62ebc5ca420b802231d43a394ef046a194c422820b18ca4d545b742358cd2330a105c011170620644fb8c5305ee27e449e8cc50eba1d7c4248a570e8e21141df8405166639dc89b8333041622c40fd88af121e0574aa8420b8666206438e89f70822314c53c8f1b1bce44dc44841718cd6225a08dcaf31ace2bc208ccb4103ca1b0a080c795064500862cf8c1b10d616fc2f985f10a0a54d4010811b04164364aae40218be617c4282953510d621b42cf8c1b00420d9c0d2830f0626004411983af0f3e3694859830d13be279c13288b9114203ac86c8109180e090c933932313ea0f443d2402190d604542f985f10a0a54d427f8e850b3e306c2df886d00420d4407590d91ea601441c5837b0a46041c43384dd0f3a20644fc89ff19822fa436184aa804304542f985f10a0a54d403580c70312012c2868e550686040408c928b0042148c0b884dd0795046e0358345051217cc72a9535009e4a2c08d820b046a0c5413543458a0a2a2c0278f5486870ccc815871d13f2101c9e18cc100c50a2662d831506860a2405e434398b6216c42b8df1017b02f46c5432380e23ac42f3817f10890c763408c5b1836552c9e095330da9058e55384f9213e1c0c612826102c6384c2d6862f00224ae415087930d664294413953500e217cc2de88770cca097495488030f3a215c70a8722862f1c3c0088053062e0a04a0f89c0862f29140294305901e0f6c30a42f99dde1c8a03bd01320da01dc5cf42f798d6194c17b82f918ca214442786650c4a150ca7742f990a2)) (q (ReplayFast.packedGroup 6 0x6e632b824482031a7422f8e3b0666101c50e8a1b143e249c4dc892d1bae24f471b85c30b8a4e3466e83df1fc60b6c30440c1805a0c3c12f80ee805b005418f80ef005a349c28680c10f3a040458a823502b22ca4165802882030c7c00a802d01821e740098d270a1a20644fb8c5301de08d471d81590b3503063bc883f185a060c358873f0e7a0afc5fb8070805b004c077802d0182457c2fd850d103227fc5f48b5116a6547467140c1802603bc2fd8f0a806f358c32c8657261e3c92016c015063e03bc00980210cd218042fd8f0b16a22d4c574823507160cfc1d94021a3f2196432b90d91e49005618f80ef002a0d9c187801106262b6c1198021006e287450d8a1f1bae22e471b8e651ece36941548bcb1582383c0ea84c5005900de17c8e3b02b21e92010c015062608cc35280ef15b600440098269061e0d9c1d481a50552008450e8a1b143e28844dc8dd7117238dc7af8d6f0d8a383c5e58e651ece528c3f2830903a241d4196896911e2243c4b8870111760814862914b01aa106c7ef4021802603bc00a8367061e2b6c00894f31c761e94080808b0041005600980c1006e20640d4850d002a0542060c03701de53bc18f89f913fe27dc45c8be918a606e45a28b471686520488895bf226e1a947078bcb05c20564332866f09fe23445948083260225c447f8e47216e03020dcc9f718a627fc5f4803701de53bc18f80131c7606e4888815914822ccc59886651c1e13fc2fc8103035106e65c18b7b166a3bbc0ac4037802600dc8f18819073617ec0ccc08b160100de00991e313ee314c4fc88b901de53bc0098e3b22be00dc0cc8b32806f03bca7789f718a638ec2fd80ef002653240808036833344dc3d08bd1033238ec22c850d073a0d2c5724199a49a1ebc44b89710f42367c5e88e3b0cd254041e5914b0d9900de01b8b5682b34c340ac865918f1063e662832f130905a6096850d195e421a0aacb3100522c720a8c5350e0a1e3427b9180802b1c0c9e8821b25d205fc5d98c7900290516338858d0c2505060cb89ba82670804383412b89320abc24a410f875233046628a3921b622dc710805280c7075c118403b903227e46628cc1112205a466792570076462a016c503046224044b6402180420d9c18981a50eee0eba010d02b1f2a00dc4fc89ff13ee33046628e3718a600845a28b6f163e2c248678391212e080451e84e1101a1a8c016835e804322e466087a11b661f94031830b245a2a5c010410180261164011c341004500de01b8b5481ff289453c87e48103051431340379dfe2d4458b869f0a1a20646cc89f913fe27dc10181fb117238dc629802080470d2c30540219b3e2f443d08589032e008a009c021006e004c07f808101c6078c3c7810f1d620a0a010c01300421de475e86b11c820c7a010c037002608cc391802104ca0d9c0088313004e1a9408087a50666117c8198e3b20f2287400089270a4a12a468c861105750406009802123fa0c7c3c18100806f00dc0408013006e04ac0718aa71d621e3c0dc412b9b1a38bc3c18eb105922eaa087c4f903fd041648686e8806f00840098037162a2d340828b29184a00a2082c037002647f418f8783132e27b201bc013004200dc3c1810509f2265c5d5810f095204660009492820b004c01b87830042040672089971756204c84f859f184a27cc31140f5866a1b02022c66509fe4c0471540378042143400980ef063e3af48fe80e329de00dc0148cc3046a199468782cc806f2c7458f8b1308be1804a558dfb15c5004e01b808d0026008401b804b06ce01141c680f3871e0ebc05dc1050485011601b80450103445414693c1229e5242022c013061e06941198021006e012c1b380bb0f4a101c0c483a900220c4c827879f075e041412181bf0b3e505c080830b00d62a2c0a988150d7607341bf85e909ba3d7c4da89bd139224cc7b390f520961bd2009c0bb004200dc02581890b9a20a4286804516822cbc5b68333080e03d4387801b16e2206438e89f913fe280c662893d204238dc5f488a11aae24e4040801322fa358415a82a708b606fc0a883e50fe623247d840138d36355c0638407149e20540a9801325d62bb40818f908027074c31f801311160c344eb80070fca1e643b640819272101c52792f12152172404088f501e6225415a81508103073c04086f281e7222c44480f305e103d60108037008a2db42868b6f011a2dc440c89ff17d2383c040c4ff173e1582022c0210a1a02ec01b804b031217340408b2916860ccc40c89f913fe02346608cc5130622e45f492fb008a03d2089c33311ea26a4488889f0e2d03d65a38be91c6e2d0c34e8a43168a079408c822b17950206010850d017600dc40c89f91982331461e808102661a740a591e48103008401b8189009602ec286812b003620644ff8be916622cd40898080808b4454022828d0a0a1f3429c408196621a7404081fb1f690206598869d103227e44c285c9204233046628c3d13fe2fa4009888b111225b447d816901ea08c404085031f2503d659880f5228a1ea4281411386623d640898e8c8257012c742881913f2331461b812b0267012c2039029066606242e68cc5130a1a346ab835d0b92171c0fd88f5112623240948819123e031c2038a01140626ac45089391a66125422d88950b66199c86686988257) (ReplayFast.packedGroup 6 0x642b0408585d24d3a00cc00f00be08240fa8131010a014419f8d4502323a1408a80b9292600640f08380817311648b694f3143a26e436384dd17350066042811500a2003c02f83a304120cfc2218221191e00641618109033a025428492c128e10216098805f001e082410684431bb2348c19f8085102a3adc3ca86bb0172485a098c05f0262003c1048d23067e110c7b98beb176e416c0ac8d45030608443488571289d060e6a2804704421adc03787430c56152a0b8c2f51036201a0acc01f001d04c602f81a90237003c1048d230b3e50641b24119801e11b48a0405f801e046402f91a102b22cba02fc119001e0564098811929de3a1408d8b33147e1d2402f8169a0ee213208dc11b023104c608c800f0262056635f8000826304c408c81498236166a098c0b50231046e8d0800e823306a408c8560821f253c88c810e823304c408c811b007e559c000947b22e5046e08c85cd001e048422c916d08ea0bdc9528a1d1436287c33285531372375c4c188b91c6e30f42c586010dc22bc408d8bcb271a1d2464582d50fc1046608c803f0267003c090911522da1b54283806b1516393208cc131023220644fb8c5305ee1164090c00f075606bc1378121151504c6007843308da253c1a391191da645040878131071600fc56a92bf04de0a7a098c00f129e44640878ed3103227fc71b8133103227e445c800f08da0d1c8a0827729de04c4603820b1be904ce007846d08660eac95f84af29de3ac417e8f27077d043e1a3800f129e11b42198eeb26623ac482d85eb09d6050a056c553015902d6091800e815b0bbc313814d003902ae0078433108a416c10c854b0a921ccc1a7846f2281005600a800e807f562c2964015877200fa009cd9f0d9a19940f9400f816a003c0558e2f1b1a060c00a8189002618ac1fa8eac815702d40078189002606a408190eb01561de435881328157043c1b3830f002606a413490eb075e0c34007823303120c4c05681a30202199405589df1306103a087c0b5001e0624009810f0ef21ac40d4808b020604ce2fa850505e6141c8da81e903c21a4487c856f0a99043e00a800f0096004c0d491e3020617ec5a98259280a38640a485f4816b003c00a8013016a02340d481a506ce012c187810f120a43ac08183af048e0804186824d04520772087c23304d206a41b383a9009633048758133075d0406008918d062502d600780150096004c28681a923c6022c0468103103227e44ff8cc518fe17ec5a88bf516022d5c6ab911f0b3608a474b406da0421a1c4c2404d8cce05c2011c3a50436122c403948a801f004c011800f002a01b41b3872304d2099433485fd0486040c875823300020ebc3d28247068e013403381a4809b0ea4100804d143a286c4dc8706809b08043be85c10ce6214481783790cf6116408788a5071224140268ce880db00540078023002614a404580010b360d1c03381a90206022c8f186010a1a40ac4ff89f718fe314c339866918d617ec11a8bdf08b22c5c5a88b0116a61eec44a8389115208a40268250805b2eec2db4015867e004c0d4808b074e040c68e8814801f0054011800f19ea02d4358877302a60aac2a587c50e864b346e792590fde30b2007c023002a004c08083670e4609a40d280b50f4a117c007826514ca090c016806d02a3091c08fd0eb075d01b605a87a5080e0ccc391845f0466214434e818f143500b6080872306ce005401180b50f4a117c0098269001e099453283ba801f005401180b50ee60cfc016838b02b201b432b85430372003c40a855324de51447e7402d82020054011872306ce02d43d2845f0ee605444288a231142056432b8845080a1f9c121802d023d05660808015004602d419f801304d21dcc86c917b0cb217f403882431bb2040c1d38d1d06da2ae42a592cc82a30cfc33288151eb6061a080c5fb0201047e32b8773037245ea080c015004602d40098b2b0352022c0008f5b0e0902d63b981db016a195c0f640b5953e0d1c98783fd08021204149801d00e2152432c8218804702d40118013020206a4294808b02a214342fd812d0469040600a8023002606a437d808b023e02fc060c0010b3502fe7cd83471c561accaa6877b017e00c42a9847f270102fe0ac883b02f5008e01180b58e460c4c0098233141606a2011c013004614a201bc037005b0bd42a940238026478c01180130bf604b4661839b0331008e334801323c619bc33686650026008c2fd850d16aa2d445a9812d02d22c5c8a283cd103227e44ff802d198222e45f484611b2a020c05f85ce8047004c33285fb004500b60169386806f201c08182290fe217e2011cb5516a600b422c845f00462caa016cdb12955008691791d303910056009831f002a00b413480210ef21ac46938c2d107e00dc98785fd17ee15ec1218e3d21d61e1a01bc015063e0084693802d05960f02010c02d046603040098269061e0ea400a870f01de069408080210c6217044268c2b143a286c50f811d016a26e44c88dd709c6260c71b8cdd19c617843098fe300b2075c0a2815d098a4392010c02d002609a41b38015063e03bc0108265006e1e9428083c0806f005418f8036820300b40d282330182004c134830f06ce005418f80ef0cca19a4336866f0042099408087a50372073432c824e839b4c3c00a831f1e49)))) (q (q (q (ReplayFast.packedGroup 6 0x42140fb40bb8ec218f470840b98e7e2a4c40082e7065100560078b75103227e4638882f084627dc62988b91c2219243238a4f002a09cc2b9855b0e6d017e007805f01720694132830f07d6030400782a104d2062431d81a504661d6c4168a0f137237e41d780a706ce0e3c05d40c1861e003c1508269031218ec119869d0eb609946a1882d09c2283c5088a151372375c71b8c9b1bf207ec4d983af014603041b383ed15822a1c19b858713de014c0d8812f02dd03061d59247251606a205fc48d00ae27a205ec423040642ba05cc00f00be17ec58b8b5116b62d5c54e93a90eb62cf484b80a7160101b62e0806c8157003c356405f8156003c02f83670542099413486431a92283c2fe82431372033400881a5046637e408f40b5a342090a055c07b00be099439181a9010a468401487a4811b130c9b5405f80be14342fd8b17040e021637c81a880bf003c2fd8b1716a22d6c02f82a516b9017e00781a916b6291c5a9881913f227fc4fb8c71010e2fa462990831e3e166c04b8a7d249a468459e4057801e0ccc1ab404788da1e92010c4250c9a035413c4019828e3ca40ed40158cda1edc661400f801e005400c833f0746011c00788790042394c561844b0afe18aa023c00f088621e49f88f83108d00962e385c91116226437a804d059d00660078015003231d40078879004a06a41d68c172575006600780150032468463a81a88033003c00a8c75011a00640129586803f06a48098b9f02060eb440e90e88033003c00a81df04ca06942468019011a1c8a00cc015001e006402387a5234231d400f40478cd2003c0ef8011004a0ebc19983130466009c6fc89b518a630644e489e910aa48cc3d985c90b8e119c18b4019808e0056012800f00ae005410483a3042a20f200ac057002a0094007801910da27ec4f1832b04d231945fb857b1fee037c25c401980ae0054012830f0e46006456d801106260214334805f1b3d021600a8025017e0f0202fca1b11720f041a3811904ee39941194057802a003c042805f0156037c02b801e8157003c714886d08f221842d5802524564e8c386801e810b00540d28025001e1c8c0558443041207d405a8adb002212346c4884f08b2255c0428f32816b02ac012800f0412046c0b881a88157005439181a5004a0ebc187826507820d1c08c827700322b6c1898e39205a301a023c00f10f2011a02cc69d00b2064c361405f802a003c221832a804b003c0128c750155011e252878b197e07246964025801e009422180470b3e348c6ec94190da9011e02f800e804b011c00a800f004a09a435f80150971009607180250157003c053c6bf035100962e68015034a1c8c00c83130022099418783a9001e1afc119812108b211b423a916d29e61e949528a1d1436287c33285531372260c45c8e371d66135478c938d0502121a00cc019002a00941348015001e0f048d084b8804b006400a800f024600941e04019801e006402fc6bf002a007e25c82688033003c0918132802b017c0078019003e18b4248886d0312029c315817d002a06a2053c01f001e006461084911d620b1c221886d1872316c340847b2a55017e0078019003e18b42488189076e017c315800f0032007c248886d18420edc30e847b08fa007423984430896060440993bb26c63adc7ba949110bd017e0078c210922180c38a401f801e00644368e8b003e27ec06f81a8803f007c007801901be06a402bc00f10da11e443093a51c52037c2d587d305da1a0c75b817918ca48042be85ed06fe494405e401f801e007c00c4047801e38a4436847910c216ac02393a50fa612c418d937d28fe468a023c00f003f21b47464019803e0064294800f08862faca09401f803214a4023801929060d1c08c89f304ee2e3c5938207103227fc5f489f91172003c4a7846d0866007c0988b89170244147328bcb0e8e08a4422849d02ae163a023c019003e038c294401f803214a400f8019171e2ddc593800f008e2e2434f8749212e1f22023c00f0246007a012c10f001d007ea098019801e00640ac801f00ae348c1048215004a011a00fc05f22be00640ac801f00be02d450e818f0ef21ac405580a7018102d600f8159003203f405a90771bde055205ac019003e056400783210392060ca77816881571de400780ab0392195c05c405f803e194c00c805f02b20d24329816080bf194c007805f2202319427d85431fed007e05a801f22bd02d600f80b5000205240ac40b5803e056405a94ef0cd2213450e818f9bae53c42fd8b9f29862d4a053c0a7001d02d600c86b10ef2003c0ac80a786421c0c027810d0dbe029c2769576803f056400f80b5001e0004151814d840e2f2205ac0b502b1038e02f80e281fb003c4a783470232051c0a68c79077e0724310828b051e03f20c3d099199d05660ac81a883071ac4715800f07561de47d1910118ca111425081af04de14720acc0191e6a05640c186530692194c0078fe7129d060e0ac801f007e0a8a0acc019001e1de4358805f1e6a04c44f98159056e194c658415980321de4358805f1e6a04c44f9873f0f3a00fc11a413189f243e205cc6b104fe1524330405f8d621de453d401f984a00660078019003e017c2218beb22bd017e0078019003e017c8d0956880bf003c35f801fa1720066007805f0032082400f81708033) (ReplayFast.packedGroup 6 0xc0894033801e20644fc8cc1171a4e3461e89ff1c6e22e44c1869d0c9e503c5c38eb300923662015c81913fe2fa4015402d801e123c40c89f919822e349c68c3d13fe2fa471b869d0312173401d870f00660ccc4c285c900b216d43ae8eb30059016640c89f90666408434e898519824e3449e87170226258c0fd84e50d8d00ee0078b8d187a2fa471b869d0c9e46c4759909700b21bba019c00f00562ce2016d0970d9224743f5402b9d1600ac25383631921004e012881913f200340c48013031220644fc8c7113fe2fa431a927f2a8a20c4202802b868e229c3ce949110de4922012c00f001a006c3ed869d0096062440c89f913fe280c6608cc517d2228461e8013170e03046ca880f00562d2c012841b037a04941ad849b040207ec06f8310804b003c0c488190d3a006c06089f919822e1c6ca8a03114227fc5f488b9130633140fb84071aae04940fd802511ea1ecc3a98716805701ec006401398e2072a006c00f001a00d42eb881913f227dc63888b918a600ac5bf8b7b010e1d6c5d4927f1aa220bc317840500262de405680950532071a015c00f001a20644fc8cc1187a280c45089f718a627fc5f48e370bae00d434e824b24aa00ac652924d1122225447e802d1f322e346618fe30dde03fc332803b0836404c03190071d7100b663890831e3e29f2015c00f001a00d440c89f718a627fc5f492550d3a092c2eb848f00563e64661884f0cde00b41e68a80805b003c006881913fe2fa44fb8c53006a1a74125925500be17342eb802b1f32330c33787f3046a1bbca0a823f030e0482015c00f006a20644fc8087113a35448d090b8801b00b40068b1d001e2dfc5a1841d1b8e00ac0a58b06801b003c016805f103227e46608c71187a00345ca8b27169a021c6a4826b167618bc31a80190c4e154c00789f9172a021c54f8b3a801b003c40c89f718a627fc5f489f918e2330434e800d164a2c54087924d22260b7a006c00f0fb601945a5800d103227dc62989ff17d2495434e824b249a224448d8897130e225450188a113f23314660805b00ba106c0de8d33040237e4623835b0ed603d425e8d86801b20644fb8c5313fe2fa492a869d0496493444b88c5140622844fc8cc519821734006841904064bec8e080a9066e1c6c927400d903227dc62989ff17d2495434e824b249a225c46289f9198a173430080af001a036401940af801e2bdc40c89f718a627fc5f492550d3a092c44b88c5112a28044fc85cd015e203c2ec85d31bf6133a057c7011982261419b80f50d9207645cf855d09fe1332032c0af0b9a0192057c81913f231c478f4065801e20644fc8c710d3a3304087912300c225e439689150e2e231c4fb8c5313fe2fa416f86e9010e49541258983198a19bc9268cc310a23bb45a28b290f3a11640c8828727f60d1c06a8065028e2bfc00c80af07fa434411180ac81ab003c0438b29068e261409980f5003212ec7fc8510805b035407e802d026220644fc8087167618048d08af8826320644fc80870d3a3304638810f187a27dc62989ff17d2260c662805f0b9a448c12592551e3e0b7c38b872d00c21da4374866f118e23f44b5891512f221447768287032204c40328147213208c48c88c4e828f171c31a85370c2d019640785d300ca1762098c81913f2330461e869d18e2043c043912313ee314c4ff8be90496495478f82df0cde1c5c4b588fd091e261407a84bb026604c411f8063189e13fc83a926b1c9a0c62098c33100be214422c8131028e00649bd81498ca21dd40f641478632425c3eb41338c6a0dc2098c33121d2524a032c201117e311c55d84c1111100b606a80fd0d3a20644fc8cc118e230f450089ab13ee314c4ff8be91306123c3ed8b272246092c0988065194619245898d4d035620c4202815f02ca00b400c936a805b192433485c70c2e1a64016853682632c9c07e881913f2330461e89f718e21a7406a848f130a0cc40328ca30c922c4c0d58831080a4af4095c01907fa174423785530a92145a032cb270d3a20644fc8cc118e2043c4fb8c5313fe2fa416f866f1e36330c5899281001e448c4f28dc70c5e0194091c0ad00322a7a07ec0d51a222c740438b31234228c206ac00f00be2c945ca80d501fa003c5bf83ab0a423244114914506c651a207ec00f1672003c5bf881913ee314c34e89ff17d2092c92a8f1b0fe627e4090823f11721f6c2e680d70e1e03f484c84cf09fe2e7c14d40fd8b8e03f206bc00f16fe092c44a88fd101625e45c394691dde035a090c00f16fe20644fc8cc10d3a3eac59c83ab08da06bc9238521192208a40849145003a1e74a34866309ba3b645d140d5801e2e545bf881913fe2fa44fb8c5324aa1a7412589f9130633146608b2514c6123c02f85cd161e53ec3858001282a30fc3a385670852035409080192a0619440f64121801e298c247856708520cdc407866918d6242425f8bd8823732a45d74119903227dc62989ff17d249544fc91230d3a3304638810f1406228408c91a708c644fc40f812a82331a74125925505be020c21089231f92371a087c767105e0acc36240fd801e3314660869d14c6202c44a89d701ea261497d88f503f63f6c60a40e3903227dc629867b0dd210845ea40df91ea247a06ac00f170e2dfc6fc8753188e298c5f485db097a2f62060c00f13ee)) (q (ReplayFast.packedGroup 6 0x395439786de817b0d1c23683ab0dfa46840d7924704de33d407b8f210f2610c49a18e26809b123c37e881913f227fc4fb808717d2314c5988b3b012e01343658b32809b46cc77681411af9004e00181a5001a06240548013061e49fc50989ab142238dc50789b914121d6c31a82650752017c2e680bd02960d9c1f690af03f6044c1898057017e3d7c0c58a870b92171c444888b1186257c02681290d3216d4272411381460c3c119870f06ce0624054927f141224ec5088e37141e375c3ad863507521a749f7858702461e949148e8f1dfa4f04089414b800606941328013061e003402f823301521d6c0c4927f141e02f4504895b1422273c71b89b9075217347598c9b24d607ec0a584870625052e0c480a90c6a1d6c93f8a0f1372284471b8a090d3a3acc64d8df91bae161c1d781fb017a24ec60d814b0826056c3d2414b8e1e062405483a902461e9460d815a82470ccc93c88f511323722009c003015200340c48635034a017c00d848d0356283c50a88a1046626e400d801104ca37e40c480a90c6a015c93c85c70b921f6c1d485cd017a30540fd88f51112247c461807b06ce0fb454381291a65003600180e9001a02bc00940e18152021c22f8c3512a640f41dd4013800602a41f683670e4609940d2805f0b9a08cc00983cd01c20044189802702962ebc86a8e0918064c1c5078a0903f6375c629925508d23bb2070c0a907da0d9c13280e1143631c46a4862f0c6a048a070c7db06ce1c8c0548097249a03845368baf21aa0ebc5078a150406375c45092551122246c1888d3322ca06fc22c824302d30d1c97640e186ce1c8c05483a901c2199433481490032189c28b86550a961524038834f07e64342070c7650ece1d1c92680971b26213407083c3112e1e74374802d04c628542d788a1100900b684189c51e3e1c02009c26501521e94009875100590036001800d01d1059e0ad8ff30b7641a20b2c0a9010e286c42884591fe5056e1a393f308e24ab203fc07f036e056c34c402b934e287404b8bdf0055003600181a500be0034119400f801e079a0b0c00f0381036e00780da82bb003c3024159801e1eaa0abc00f1aa1033600780cc82ab003c14d4009801e00220a5c00f033d03c600780f0806b003c01a40d3801e034a0a3c00f236104ce0078eb88263003c652412f801e1142092c00f2121048600794b88237003ca364113801e109a07fc00f1ed103f6007892a81eb003c93940e9801e0faa06fc00f29fd036600793bc81ab003c79e40d1801e298a065c00f170d02d60078302815f003c17140a9801e0a82052c00f1695028e00782948107003c57b4065801e2d6a031c00f171901860078b7e80bb003c5ca405b801e114a02cc00f16e901260078b0e8077003c59c400d801e1c8c13282a107521a7400680110626009c704802d0076283c5088a091372375c4e78c5321761b146028e6524aa0904426403b91ca382434e89c51a9a3c7c317872d0e02245401986650cda19bc31288970a4a41e460282e122b62732019ceed1be6286c86295b2805b1a7419980870826315c4e08a1b21aa092c6be92551e3607ec667400d801e1c8c34e848f04ca0a842e6870f00260f340068669005a4d4477b88e51436283c5048a150f761ef442889b9017a1b1436181fb009200ec0194049801e0a8477b8a0912b60ea42ac84df264e0b3c2e4819100a500ce00782a107521c5c47a8132805b003c3918669079a1c3c34e848f05420ea40168a0f141228546eb8c5304964954428803300772a0400782a1084a18d40d9812f02de034405a40338cd2314c428895b0eca1d9c31a8061004a25e444b8191028e0dc2016c00f05421d1c31a8831080a11b41a391a126d63bac1fd8ed30532389c11e838926da482ca148167003900ae428815b1286225a009c00f0d3a099415083a90f4a0ccc04384131382286c12592551e3622540418897118e2454009802b105e028c86a8a0f14124004493893b25fe05742ec402b88260ccc3b380251e3e1924504827919e624ec0ae8e928027003c15082650f4a104c1d48013004a20bc05190d5141e032c10189b90d9100963b385b08027104c199864901a209e2001c00f00062dd40098b71004a062458d881913f231c40438b2f005618d43a38319014a371c23984051dd6306c01693c101d100b65f18591193100960018b1b16da004c5b88b771e0a003c62a8b75103227dc629884d032e27e46388a0713fe2fa471b8a4f012e3c7c4ce87370e2e0b844b582b88027003c0018b1b16ea004c00d8319004a046c5a0402b801e3bdc5ba402580f6004a00ac819198638444fc8607279d004e007800316ea0054a1d931f001e000c5ba801528762c6c5a0800f16ea2ddc6e380130c5e05ac0918b2e802b003c247800316ea2ddc3ed8b6d1636293c40c89f913ee28046388c5313563c7c04b8015046a19a431a8ef71b5e3bbc3de89c30ac61a6430081ea802b003c0018b7510322c6c4fc8087165e017c0068013801e2dd45bb819b16de0c64661866f002900360a480192a05000e007800d0312000c5bf863517522dec00d83768007003c006804b0312017c2e68025002600cc00182951d19000e0128013001a012c02f800f0b9a0624019870f103227e46608b8d271a30f449e8cc50d3a00b402e802b16720ccc87a89852042) (ReplayFast.packedGroup 6 0x9943d2804f018e427c009400d80ee06a4000803f07821c8c119800d006300b4000830f0f4e02a41a3846d00ce027447280311f3653a496e85a280ef000401f91a1078100fe01f80a6809f0ccc642403f8002058c006403d88ce46ea000c04f02aa013c000809908f200f401f405580ce002201fc1890c6a00fc0018e111b8e1d1c202805500120d1c3588eeb114e46d48dc949080ab00fc0c486351b8e104ca49403d800211e40278ff3014206a2000c04f0b1600f403b804f000200b401a848f0dc200fc02a403d805a00d4027803d072e33b413081a8807b00b401a8077009e1b84001802d000a1e9c62a823508b201cc7f9803d0a961acc0c34077809e00b485c407388da056c7f986750a1217c202ac8190f4e31544ff89f7198638dc629866d0cde1a2c55b8a80809f013c23c83ad1505013e35f8001029a468401680350d7e000424795692a221e9c62a8cc308b2165c337864105a22a02026cc5500c5011eac5858304c900b6026802d0096011c286824701e60d9a023c07b005b01340168265008e013c1218393071e0ebc1b38055068e02f400f4055805a1c8c023804f00aa19a4054863504ca0134121838f06ce0e4c1d78593082604bc01385fd010209a202ac04d071609941218393075e0e3c1b3832700ee02a4091859302c609a4321807303ea09b411c8553017e17e49808109241600742a28186809f00b4119872304ca013404681510053042c054848f23421e940148fbf010e08fc232846714360e8404b88911269011e016872304ca013402f804f04860e4c1c783af06ce015433480470e1202fc83485f50be216ec06c40479fe60594023405584ca0134121838f06ce0e4c1d780bf0be2154c238815300aa1954545404f8716040c8098b9f0b4e023432f8091034206b4093804f1f4102368098103071619e42a9808d048e27c402783ae811b040c8d080dd0f4901de11b8ec0805b00b403b808d0351048e2368122817f1414283916d1fe50236026803f017e143203bc07714aa013428686f9040d00b602f80770b1600b4026805f00ee00fc286838b072e2be4577866902b20d1c00b846d02b614847f982291be62bc435b94290a8e3ddc218808c82b30e5c0418af9007e14342c981591f7e286c22c8eef1fe62bc428284eb0cc617d42f880d98212197a016c05f00ee00b4838408f98e2328c78d82de805b017c03b804d0a1a0e5c5768af915de013401f85cd0e1200b42368166805b1a741cb8a330106562c2c981590666270450d9255012e3c6c44a88970fe625ac0168a0f124e42648c884ce80ef0134286838b0206404c8d08077173e169c8b6900f02a60b9404785530e1a00740ae832701b23752047c50d1c3e03741038b12809b013400981890096060c047801b00ae004418982330d4a02a41f6879b150e435c134408f831e023c0aa41918df6427c27c8aa70302148c2de815c811f060c047418f809a060c025801b0312004c00490eb011e029406580610076012420386a5066648f4060871d0b82031c84f8064811f013400d8009011d062e14083e50c221c920c3c5051e5d060e03d804c802f120400b41798d4a27e44fb8c711172314c416871f0c0e3bb20b5cdc71c2227e44fb841f0842263c4c18c531cba40bc33980e3112e159c2ae88d51781058640c8e111b8e27fc4fb841717d2314c9a38998821b31c445c882d0e3e18bc0f940d5960205e45aa404d809a0434000816101520994391823304d21e94321816b06ce0fb40668d49062600440138a11068e1a9468488e51bc2273c22c86651cca1c7c13b852507f60354312416b82961e920b0c04d0a521f6c00986bd009a04340b085fb162e01945238b53167a2c0420e923d13f227dc5018dc718e2314c45086490c8e1a1434993cd1dda493c4e14161809a043400085fb02c105a63508ae082c32cac0a5d1a103510436026810d01521c8c1348643010a0d9c06685fd0022009c1218d0902c211640b4410d809a022c086804d0bf63b22091d3f302b602347f9954d2626151428484f109b5023623691a101190436026810d14a9044e45791b2821b166c3ee807d8bf60192026c013009a02a4391816300021e9403e83ed01ef0d1c054817d19ea19a431a822680fb0134009816300021c8c3d2823304ca0ea4054816b0626004401386a500fa287450d8dd718e222e4a05840901ee3fd4390407d8f4a02a447280132366116403e40e18152021c50d80e081ef3c7c456811281031bf43588771145e043407b84fb02ca115433286690caa0202026c04d0296048c009417d868e38ac9ec86b32a9a0714297412389f21bec84f92b902462a8c1bf86b30389053e32a807082970134009814b029e520a0a5c04d0002052a0bcc81913fe27dc5f48c530d41052e009848f029e052a03ec0310da238aa018d1a108da0d1c7158f9b00fa1accaa680311fce399c778855282d7019c009414f89f21bec84f812325722a8c9ec8d0b1026141c0a786e282972cc457e881913fe27dc5f48c530d424054599404d8026013405786fd09f22a9c7098793104e4294038887704ba4aa2026c04d0026142c2c540bf8dfa13e40e18e13213e02fc685850722d9013602680130dfa13e409181418c02020a094c62f22a9048e14b8aa309f9044e20486e8809b004c05e804c817f1bf42f48aa30f26))) (q (q (ReplayFast.packedGroup 6 0x27e40008007031231c477b8747176a0d5201dc007103227e463880030312041c77b402f8026001a016c0730351004e7c68000800f012c009806100ba037c026801300ba012c06f8007005e029402e8061011600b2017c01300ba012c06f80a5000e000402e8061078e00b6024923d13ee314c8d980870195004e0098035002600ec0178a53166200b45bd402f802600ec02580070d7a015c036845f18aa296c017406d947e2cd462a80bb067a118407140579652290c5a3802d929a2062009c03b0096004c59d8b4d0c6a3912009c04b00ae00ec025802d00da02340098001000e012c01d802d00da0234595808f04364f4437e80e7285d02365948a43168a04940b0406d800200b401d8007078e01b404680139032117c4fc89f71406004c6388c5311423d34640902f236600f49a38deb0ad21f3a046c03b009628fc29f8b3321862bf44ff817917d21d643ab93ad01c501b6016803b00962d143d88234805b00043ed803b0096001c35e870f19e20234036808f1032117c20689f91406004c63888a123063d346408a470059023e01d804b147e2cac861863b0b8205aa036cb2914862cf409285c11b8e384440c8415082e27e44fb8cb31386314c129902f007a4d1c09c83d500da2252046d015000d00ee01d8529000e021c025803b103227dc6298d650cca404c0d4402f88be00ba02bcb311686558c058404b80ae0174046804b01a608d2025c05700fa012c003408d800e015c02380aa810f1ac401f40818002086c088407789f601da03cc00107461bec19f834d0279011e00083a3067e011a03bc6510bc901ce00092b90476427a033c001067e0e8c0328bcd00de3ccc8748c6902121ca49bb821b096d019600083a3067e01ac2208d7925d250e202fc001069a00fa02bc05700020cfc00f40578076001c000833f07463e0c5e6804f00ab0004553857f06a9013e03a80008097000403c833f07463e0c5e6879309f60af201dc03b000d011e7c18bcd0ca20a7201fce47000100ee00084f9154e427c0078129178900c60008601216a2b92017cc55103239144fc89f71406004c6388c5311423d348d9802d9bd615a44e1401388be44fa003c00700fa001c2948007287a001c2cd881913f2330461e93e3103227e46388e1713ee314c4ff8be9011d003e3288cb4800f001c030805d00b21a7440c89ff13ee2fa46299255001e00a40a0400f80ba00ec40c89f718a63c6c4ff8be913f222e411f80d7004200041d2881913ee314c02e833f24863e0c238800f046a31ac3ce80d308b23ca410f8ff2801f19442a98244800f003c00380290026524a007c007005220644fc89f718a627fc5f489ed001e00b2014c00102e22f0a007c001198230f4638833f074600a418c8e850356003c4178b6d16ee2dbc20b84150496191c089402980020cfc014402d80020cfc5948b3116762bf43508b33005344547ac80e528ed003e0008c71198235745bc8b89021e023a003c001047e0ef400389ed0026003a010c001074a0cfc7ac8815222a2b4c169920b0efe03140ba805a8027000420688191b8e27e43178c710bce17947a684eb15a60c62007c157166228fc59d8b2f0fb60462003c001077a0e9419f92431f0602fc00384f50bea17c42f281090cbe16747be862f08d6146c28c80b504ce34ec6e3400780020cfc23880bf0aa617c2001c351000300b400080030152001c02583670312003c1348e03142238dc119830f01463a342fe809d0626090cad8811e801f00040018367000e012c007824701e5003e001802d015200041f680070096062405180131d1a18d402b90d704f1000e0038029005a00840258e190312000c03285c1005e0004007402f93fe2fa40308007009600b40a3812102361bac0604003800e0004025850d0006015401080290076101c19990d70e3900a6003804b00420004286800300aa38640b989f88043001c016800100960294286881913f2021c5948009001f028c7464007805a00d4003830f04661e9c07480a900020fb400782690bfa190c1219077025d003e054800107da0d9c132802d01c21e9413080f6800f001c0d480010a1a000c003800f00022a9c84f818124a20dfc0e2400f805a000428682610005001e000850d005a00d4007807d00021434016800721164892003c0010a1a20644fc8c71244a0004016800720dd003e000802d2026199401080d3001d0086001802d00022a9c3178cc31b8e41bc20e908a800f45d47854001800e008423c838b000200a41348a83000212e2014c001015200840c48635000e00a402a83c9141e24b413287a508260ccc84f84f902c6031c2f28aa3075e0d840ae804703ea15fc17f4029800202a401081890c6a08cc016830f034a1a746a184dd000209940d2802d061e06240548233135a08041d7805f04e2001c23c838b013e06ba010c001046600b40748001004209a4391800704ca00bc01484b8805f0004010802f014e0f02017c007000246840238073075d008600087230062058c1e0400d885e3c8a003c007007e052a003c00d0312000401f82690b8202a431a802d04660c3c13283a90f4a0f2419980870826132c027935b141e282401089df0bfa033c35386a50d5224ec121827b1116244413883af03fa00bcaa8899d026e001a01fc013007e0154006403f800202a400681890c6a) (ReplayFast.packedGroup 6 0x3bdc01b82b10eb650f2006c007006e029c04f811308e64d340068eeb0279000e0028015031200dc0258255103227e463880031ded012e00380a7013e11cc775800d0442054a00ec06d002b007400a4041806e001c1e6805516ba03545a9401d80963a1418c8005006e010412a8037003a1582025c04b006e0262012c025112d012e00a8041000a001c02480a7222a0d8c7ac81c5008703140a180428093029c0a4801901ba174408580ad0526053a020c007000a005e04f945f1a8a0482002c005002b00dc0d44005800a01040354005809200dc00a80411d0a005c041801d16e22db45bb800516dd005e00380b708da012c12b8138802b012402c80411d0a005c00a807d00b50056742803716ee2dbc7ea80930029016e01b8007014e00740488575011e03cc3f6401d9c22206431789f9027e179200bc007014e01f400b92470aa64a9400e4059800e0c9c025c09f08da04da024c3190083001c01ec0a700fa016c71583630d6e041c1c18141044900de025803d00be001c01b804100f220644ff8e3701fe01d40694037809600dc04d80aa806f017c0258063007a0294068800700b200dc03a805d008201e402488191eba0c344fb8a0318a622843d78673112229e489c8459021d00de025805900c200f40258079103227fc5f4803680c3018401e808a80c3001c088811b0142018491f80de80eb002424180f7292203c2025c04b0c6a010401e805f000e029c03a8013201e000407784590172418420294ef1b4d00060b880008047008c0004159841e000209dc13b0001055e1aa80008087010c000415386860002083c2d30001036e06d80008007000c083415185d600020a6ccf10001051e26c800082832b4c000413d90e6000209ccf33000104de4ab8000826706740004131a0aa0002097cbcd000104ae2ca80008017002c0004129878e0002093c64b000104963cb800082471c1400040b7816e0002090c8870001047e11d8000823b44b4000411b97d6000208cc6330001044e636800081cb0394000411197860002087c34b0001042e9fa800081fb490c00040fb9d4a000207bc185000103d600189e481e7357400040eda39a0002075c6290001039e9ff800081c74ce400040e1a7e2000206fc80700010376907800081b34ac400040d7886e0002067d2110001032e7c18000818734d400040c199ce000205fc3a3000102f6076800081770cfc00040b986da0002058c369000102be1b78000814f0d0400040a1886a000204fc42d0001025610e8000811b0854000408984360002040c3b7000101f61d2800080eb0e9c000405f80be01b600d806b8012001a034c001015e0d043588019225e02342d285530e72145a02fc05f00d100de01b800080d301ac03e8001000e01a401e806b008201e440c89f718a601744d18c6a80d7010401e800700da19fc4fc8c710a5201ac034406d808201b4025406b800203ac2f38b990c5e13d40d5920f02ba18a4035817723560882036c06d0c6a00041d3803d000e0d04807906108b20c64a788d091c221ec404a406d80020e9c07d80068097010400083a7000e0d048078705009650aa034c00101d6489c2f486550ca213ac038862904221dec33e40618002001c01e834100d900de01b806080b7000410682848083000401e82d9011500f68d08006803f000421683410255001e003803d008209541c5801f009b000419f8c1b0da609bc9ab806907050106009801e807b010401e81a8808300040038041071601340008041007a007c673805100f60424a8b8c1b022a111a020c001003e0cfc003838b08f209bc604806919cd00f60008acb003f00f40448001000e00f400f92e927a205fc02d82c50716086c07e8703010209d42878040803f001c01e8075003e020e0488131073a04ca03ac075007a022a03ac001067e00f4036405596020e7c574403d800200f4003838b010601546148075007f323c359803e8107007c03a8007006a020c02ac001225a141c5cf403d807a001c03a80010716013619f8f83179a0154007403d80ea001c026803d003e020e0418ced073e127a03ac0010d7e027c03a81a8813f1afc00f80998c0204ca041c049073e020a04acb0707362d0a049caed073a2d02048c0c31699023e577839d168501e6052839b0091007e00f80790111023637d80b881130004003825505ea0d2c753901280f3007c0038079014a0e74045800105b2020a03cc01f0116000400f83c700020cfc0038021063201b44f68575073a2bbc57c8e6b15c901b60448000803f007c0aa801f0156013685a8000807b2c441cf8af88063374c136402d812a19d42a4851705de03d40bb8f29267d00ae00092ad0c65007e01887db009a007c37d80790059007e00080070c020e2c036833f003e15840d48f8315de2be45198ae10d3a18d4334803d136a282485e81ab194631244e286e90e021c5c20289670056221c6eb81f51a8a0fc436388f509ba249c2f283d5023a05743ce8092807b19a431a869d18a630644ad9255205e00f4635880b112a0c144b689e907e223d200fc001067e00a400f406d80020cfc00f90b5001e3e0c99c93ff00e20b0c0ce80578cea4a92026c001067e1c2405f8085248616f427a8518806300c42cd404b8cea404a017d2270001001e017800702a900ee6448000800f00bc0d4803b1032)) (q (ReplayFast.packedGroup 6 0x1e94206849680170004001800b01d1003e0018001000e003c0938229002202740c48195087d004604380050002000c003800f031218d423c80c10466069434e8d4309ba004408a810302120144a4888670bde147a008c005000e000c0d2800f031218d4119869d1a8613740608479017e02ec604826f2416198c015400f80020014003800304661c8c3d380e9091e003c334863511ca21343a3809d0ec61d8450e8a1b0d62375c4c1803b075e3784522801102ae09a2008c005001a1e9c2e0900302be03d41e989a907aa1a9c944400f800a000400180b501d208cc39187a700ca04bc00780030002001c134864300ce021c22c809d1a11003e001800100ee03a2002c00100060c3a000c001000a004c0d4400580060004007818901b6090c0018007001a00141b381bf001e056400081890c6a08cc00d83130d4a004400481290f4a0ebc821840d1422282450a89cf1276256c45087b31e260c044fa818d112a0c1c00b880f031623d200bc00d0006005c00c8533151204d40b783e50192160200cc61907ba1c9200bc00306760ce41ed80530a661862007c001002606a40018007001a00141b38001003600243d2840d0b9a00440c48233062618d44168a11139e1ecc50a88a11412256c49d8a0f119e26e40d2800f075e00a46e68243217607e41cc81bf060227d426e818d112a0924466896311ea17a46ef80c70c3202cc08b400f8002002e03e804c800b01ec000c00700061c8c00080170022009c47240018002003c002801900150016001800f06ce1e9400b8004801f000c00787230466007404f801f0626004401386a50006001c05382690c8635dc6848a1108b2273c947401d8006003c39182330f4a005c1898011004e000c00680070d4a09a43218d771a12284450489cf18a61c8404b828107b222c407c9278802f021c000400f808e0006001800700020d9c0d280170c6a1c8c334802d019a003c05383631eb244540728042802f001c0018017048600041b3801d075e0e640d2872304661df416b800f079a00840018007001a08cc0d2869d0e460c4c0088027004a118c0da866f1a1205b401986470209009600180070e46009c00883130466069434e8025035600b45078a110cda26e44e7889721761c7c4b8914a804b001c00686490c8e1cb43808915112e19b4019401d8006001c0008367001e0694391801d0c6a19a4016803d0199008602480cc803b003c00b807d248e154c0d48003000e003c0538233034a1a74391804906260044013810d1382286c8444017800e000c0008367034a005c0148269019a190c83b802c802f0004875400f80060034003800106ce1e94002872308be103411981a50d3a033401083af05ae1df401482431a8e3fb40df839912aa254c6e889b918e215944df40058006001c3918011004e4a32000c001002e052a000c003000e069400786350e4619a40168005010a06a405f80bb01be040c08e8001024634743e180b903d203645e94005801e1f6c00e8003075e1c8c11980050052090a002c003000e00340d287a50cd218d434e800511ca21346f087670eca287450d84171bae260c38b9233148a1bb447a81450049001600180070f4a19a431a87bb0f7a00940018007001a1ef43dd81a50cd218d434e8ef726a2283c5048a1b1372256c78d8851182a0c140028894804b000c003800d034a1d9c3b2802f1436288463889ab194601fc012402f800e00343b287671e36214412d8731115e284c0dd8912803b001c00181a5001e18d43918669003a00b600180070e460c4c0139286803b02ec07e877500de0204193847100561f0c29e874119a200c2007c003000e1c8c007801d04d2190c0168a1b18e2007c0d5402d813e007c0018007014e08cc1898011004e06ac8d98a1108b2273c5ce83fa803b003c00bc0ed013e11b49b584c3002d003e0018007005a003c1348643003a06ac5078a111412375c4e78c5305b9007605f80bb003a0474015916d023229a407d402d801e021200ec7c30059003e00e80bb005e02fc065800f01c6039c038832500ae04ca017c0e1005e1944071401d817603f432884710aa600ac29d8624801b000c1d440078152000e003800d0006002200ac0a7090628b474781512922069c779400d802a0034025801c8007021c001401d806e022c12a4015801a000c01b8015009e095200ac0150b9a000c003846d00390056006838b000600dc00380a7002a095406b809f0f2602bc08f8e40801b003401a8819001a000c04389f718a656fc3328003000e08b42f9401d810e00dc00380a7091e027c06180bf01ae04e405c8041003a04bc9a2808d028e02d46f1400d8bf60032005c0a71c564f64359954d0ef60314005803f016205ea00cc7710d6244bc0a6801900d202b42a985170ae2037200ec06f012a033a00ac0890dfa04ec2c28793017a03aa006c00d103227fc5f48003000e00545a98b5d025a501466180450dd9005600a8003006e04a40288007032205f200ac8190006001c24780c3003a00342ff80148097001c04f803709de04aa006c00d0005007600180070186123c00680410df601ca00ac9f718a627fc5f48037000e0f3457c8aef02d22bc2006c037202a06a2002c1f911ea27a2001c003006e0552001c015000e002400e80150312001401b8003001a095440c89f918e2) (q (ReplayFast.packedGroup 3 0x2ec0078367009e026c1d78243061a0e640098001000e000c0c48367014618d40df80170f4a00243588014802f000c0038367081a46548214013800600040038cf5013900360068007000609a400580111aee283c5088a091bae273c629808705b900460008003000e002c043809c801b0014003800304661c8c3d3800b001e0d9c027809b075e090c18681bf073200344729417081a05f43d2400d8002000c00384f90e8e027471681310249002e001800b075e0004002800d0006001c0078367061a03a40c48233034a22743ad80a30c6a49fc01c8a11142a38dc4508da5158239a43ce87a90b6a10f474783c308b2) (ReplayFast.packedGroup 1 0x1c0008003000a00340c4800904d218ec0078011105a284471b800b06ce08cc05180231d1a0ebc186810080130014001800d0016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463485 : (runProg 6 (evenMask 217) (s2463485,get4 s2463485 0) p2463485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h48 h52 h58 h59 h61 h64 h91 h100 h105 h107 h112 h115 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463485 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2907,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z860,Z3863,Z860,Z860⟩,(R Z1479 u125 125),(R u48 (R u44 Z2242 44) 48)⟩,⟨⟨(R u7 Z297 7),(R Z3314 u112 112),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1022,Z3953,Z1022,Z1022⟩,(R u91 Z1572 91),(R u107 Z2427 107)⟩,⟨⟨(R u107 Z507 107),Z3506,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1168,Z4037,Z1168,Z1168⟩,Z1758,Z2688⟩,⟨⟨(R u70 Z677 70),Z3696,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u91 Z1370 91) u123 123),(R Z4157 u115 115),(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z1952,Z2788⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z3885,Z894,Z894⟩,Z1497,Z2311⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3339,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),Z3975,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1617,(R u57 Z2496 57)⟩,⟨⟨(R Z575 u108 108),Z3548,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1200,Z4059,Z1200,Z1200⟩,(R (R u100 Z1850 100) u108 108),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3756,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1400 u27 27),(R u71 Z1997 71),Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z3912,Z952,Z952⟩,Z1519,(R u48 Z2340 48)⟩,⟨⟨(R u65 Z408 65),Z3390,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1093 70),Z3997,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1649 1),Z2551⟩,⟨⟨Z610,Z3596,Z610,Z610⟩,⟨(R u121 Z1249 121),Z4095,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1884,(R Z2750 u125 125)⟩,⟨⟨Z760,Z3786,Z760,Z760⟩,Z1417,(R u57 Z2070 57),Z2834⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3259 u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z991,Z3934,Z991,Z991⟩,Z1543,(R Z2379 u112 112)⟩,⟨⟨Z453,Z3467,Z453,Z453⟩,⟨(R u7 Z1127 7),Z4015,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1701,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3633,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1294 u58 58),(R Z4134 u115 115),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1920 6),Z2767⟩,⟨⟨(R u65 Z821 65),Z3828,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1451 u61 61),(R Z2142 u58 58),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2911,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z870,Z3873,Z870,Z870⟩,Z1483,Z2281⟩,⟨⟨(R u71 Z303 71),Z3318,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1031,Z3961,Z1031,Z1031⟩,(R u91 Z1578 91),(R u48 Z2439 48)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3512,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨Z1176,Z4043,Z1176,Z1176⟩,(R u107 Z1783 107),(R u100 Z2692 100)⟩,⟨⟨(R u7 Z688 7),Z3703,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4161,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u7 Z1967 7),Z2793⟩⟩,⟨⟨⟨Z35,Z3158,Z35,Z35⟩,⟨Z898,Z3897,Z898,Z898⟩,Z1505,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3353,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z3979,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1627,(R u57 Z2503 57)⟩,⟨⟨(R Z579 u108 108),Z3563,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1210,Z4077,Z1210,Z1210⟩,Z1858,Z2727⟩,⟨⟨(R u71 Z729 71),Z3761,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1405 91),(R u71 Z2003 71),Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3211,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z963,Z3918,Z963,Z963⟩,Z1525,(R u48 Z2345 48)⟩,⟨⟨Z422,Z3417,Z422,Z422⟩,⟨(R u70 Z1100 70),(R Z4003 u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1658 1),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z618,Z3610,Z618,Z618⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4099,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1892,Z2754⟩,⟨⟨(R Z789 u112 112),Z3801,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1421,(R u57 Z2083 57),Z2841⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3291,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z997,Z3938,Z997,Z997⟩,(R Z1555 u27 27),(R u48 Z2385 48)⟩,⟨⟨Z460,Z3477,Z460,Z460⟩,⟨(R u71 Z1142 71),Z4021,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1720 100),Z2607⟩,⟨⟨(R u6 Z650 6),Z3644,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1307,Z4138,Z1307,Z1307⟩,(R u6 Z1925 6),Z2776⟩,⟨⟨(R u65 Z830 65),Z3833,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1455,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z3877,Z876,Z876⟩,Z1487,Z2294⟩,⟨⟨(R u71 Z311 71),Z3322,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,(R Z3967 u115 115),Z1037,Z1037⟩,Z1589,(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨(R u44 Z540 44),Z3521,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1186,Z4047,Z1186,Z1186⟩,(R u100 Z1831 100),Z2703⟩,⟨⟨(R u7 Z700 7),Z3710,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1388,Z4165,Z1388,Z1388⟩,(R u7 Z1974 7),Z2800⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z919 u27 27),Z3902,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1510,(R u48 Z2330 48)⟩,⟨⟨(R u1 Z377 1),Z3376,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z3983,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1635,(R u121 Z2519 121)⟩,⟨⟨Z586,Z3569,Z586,Z586⟩,⟨Z1216,(R Z4084 u115 115),Z1216,Z1216⟩,Z1866,Z2733⟩,⟨⟨Z742,Z3773,Z742,Z742⟩,(R u91 Z1409 91),Z2014,Z2817⟩⟩,⟨⟨⟨Z188,(R (R (R Z3234 u59 59) u61 61) u64 64),Z188,Z188⟩,⟨(R Z975 u52 52),Z3926,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1530,Z2360⟩,⟨⟨Z433,Z3437,Z433,Z433⟩,⟨Z1110,Z4007,Z1110,Z1110⟩,(R u65 Z1673 65),Z2573⟩,⟨⟨(R Z627 u69 69),Z3614,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1269,Z4116,Z1269,Z1269⟩,(R Z1902 u69 69),Z2758⟩,⟨⟨(R u1 Z798 1),Z3810,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1430,(R u44 Z2121 44),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3297,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z3943,Z1001,Z1001⟩,Z1563,Z2396⟩,⟨⟨Z469,Z3489,Z469,Z469⟩,⟨(R u71 Z1150 71),Z4027,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1725,(R Z2617 u52 52)⟩,⟨⟨(R u70 Z661 70),Z3663,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1319 u122 122),Z4149,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1940 70),Z2780⟩,⟨⟨(R u65 Z837 65),Z3840,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1460,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z3881,Z884,Z884⟩,Z1492,(R Z2301 u61 61)⟩,⟨⟨Z315,Z3328,Z315,Z315⟩,⟨Z1045,Z3971,Z1045,Z1045⟩,(R Z1612 u64 64),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z555,Z3534,Z555,Z555⟩,⟨Z1193,Z4054,Z1193,Z1193⟩,(R (R u100 Z1846 100) u108 108),Z2710⟩,⟨⟨Z709,Z3735,Z709,Z709⟩,Z1392,(R u71 Z1988 71),Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3199,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z929 91),Z3906,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1514,Z2334⟩,⟨⟨(R u65 Z396 65),Z3384,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1079,Z3989,Z1079,Z1079⟩,Z1639,(R u121 Z2532 121)⟩,⟨⟨Z599,Z3583,Z599,Z599⟩,⟨(R u57 Z1234 57),Z4088,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1879,Z2742⟩,⟨⟨(R u48 Z749 48),Z3778,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1413,(R u100 Z2038 100),Z2821⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3246,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z981,Z3930,Z981,Z981⟩,Z1534,Z2365⟩,⟨⟨Z443,Z3446,Z443,Z443⟩,⟨(R u7 Z1120 7),Z4011,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1685 65),Z2580⟩,⟨⟨Z633,Z3619,Z633,Z633⟩,⟨Z1277,Z4120,Z1277,Z1277⟩,(R u6 Z1912 6),Z2762⟩,⟨⟨(R u1 Z808 1),Z3818,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1439,(R u44 Z2128 44),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3305,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1009,Z3947,Z1009,Z1009⟩,(R u91 Z1567 91),(R u107 Z2421 107)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3498,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨(R u71 Z1156 71),Z4031,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1733 100),Z2684⟩,⟨⟨(R u70 Z670 70),Z3670,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1351 91),(R Z4153 u115 115),(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u70 Z1947 70),Z2784⟩,⟨⟨Z849,Z3859,Z849,Z849⟩,Z1468,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2908,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,Z3864,Z863,Z863⟩,(R Z1480 u125 125),(R u44 (R (R Z2247 u36 36) u43 43) 44)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3315 u112 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1025 u5 5),Z3954,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u91 Z1573 91),(R Z2432 u112 112)⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3508,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨Z1170,Z4039,Z1170,Z1170⟩,(R (R Z1768 u36 36) u43 43),(R u100 Z2689 100)⟩,⟨⟨(R u70 Z679 70),Z3697,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4158,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,Z1958,Z2790⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z3886,Z895,Z895⟩,Z1499,Z2317⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3341,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3976,Z1057,Z1057⟩,Z1620,(R u57 Z2497 57)⟩,⟨⟨(R Z576 u108 108),Z3550,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1202,Z4060,Z1202,Z1202⟩,(R (R u100 Z1851 100) u108 108),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3758,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u91 Z1402 91),(R u71 Z1999 71),Z2809⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z953,Z3913,Z953,Z953⟩,Z1520,(R u48 Z2341 48)⟩,⟨⟨(R u65 Z411 65),Z3412,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z3998,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1650 1),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z612,Z3602,Z612,Z612⟩,⟨(R u121 Z1251 121),(R Z4096 u115 115),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1886,(R Z2751 u125 125)⟩,⟨⟨Z771,Z3787,Z771,Z771⟩,Z1418,(R u57 Z2072 57),Z2835⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3260 u123 123) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z3935,Z992,Z992⟩,Z1544,(R Z2381 u112 112)⟩,⟨⟨Z454,Z3469,Z454,Z454⟩,⟨(R u7 Z1129 7),Z4016,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1710,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3635,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1295 u58 58),Z4135,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1921 6),Z2768⟩,⟨⟨(R u65 Z824 65),Z3829,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1452 u61 61),Z2161,(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2926 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z872,Z3874,Z872,Z872⟩,Z1484,Z2283⟩,⟨⟨(R u71 Z308 71),Z3319,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z3962,Z1032,Z1032⟩,(R u91 Z1579 91),(R u48 (R u44 Z2440 44) 48)⟩,⟨⟨Z527,Z3515,Z527,Z527⟩,⟨Z1178,Z4044,Z1178,Z1178⟩,(R u100 Z1826 100),(R u100 Z2693 100)⟩,⟨⟨(R u7 Z694 7),Z3706,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,Z4162,Z1375,Z1375⟩,(R u7 Z1968 7),Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3178,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z3899,Z902,Z902⟩,Z1506,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z368,Z3372,Z368,Z368⟩,⟨(R u6 Z1067 6),Z3980,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1629,(R u57 Z2505 57)⟩,⟨⟨Z580,Z3564,Z580,Z580⟩,⟨Z1212,Z4079,Z1212,Z1212⟩,Z1860,Z2729⟩,⟨⟨(R u71 Z730 71),Z3762,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u91 Z1406 91),(R u71 Z2004 71),Z2813⟩⟩,⟨⟨⟨Z141,Z3231,Z141,Z141⟩,⟨Z972,Z3921,Z972,Z972⟩,Z1526,Z2346⟩,⟨⟨Z424,Z3418,Z424,Z424⟩,⟨(R u70 Z1102 70),(R Z4004 u115 115),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1659 1),Z2568⟩,⟨⟨Z619,Z3611,Z619,Z619⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4100,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1895,Z2755⟩,⟨⟨(R Z790 u112 112),Z3803,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1427,(R Z2086 u43 43),Z2846⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3292,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3939,Z998,Z998⟩,(R Z1560 u27 27),(R u48 Z2386 48)⟩,⟨⟨Z463,Z3483,Z463,Z463⟩,⟨(R u71 Z1144 71),Z4023,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1721 100),Z2610⟩,⟨⟨(R u6 Z651 6),Z3645,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1312,Z4139,Z1312,Z1312⟩,Z1926,Z2777⟩,⟨⟨(R u65 Z832 65),Z3835,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1456,(R (R Z2168 u105 105) u122 122),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2943 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z3878,Z878,Z878⟩,Z1488,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3323,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,(R Z3968 u115 115),Z1039,Z1039⟩,(R Z1609 u64 64),(R u48 (R u44 Z2448 44) 48)⟩,⟨⟨(R u44 Z542 44),Z3522,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1187,Z4049,Z1187,Z1187⟩,(R u100 Z1835 100),Z2704⟩,⟨⟨(R u7 Z701 7),Z3725,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1389,Z4166,Z1389,Z1389⟩,(R u7 Z1976 7),Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3182 u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z924 u27 27),Z3903,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1511,(R u48 Z2331 48)⟩,⟨⟨(R u1 Z379 1),Z3378,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z3984,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1636,(R u121 Z2522 121)⟩,⟨⟨Z587,Z3570,Z587,Z587⟩,⟨(R u57 Z1223 57),Z4085,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1869,Z2736⟩,⟨⟨(R u48 Z743 48),Z3774,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u91 Z1410 91),(R u48 Z2019 48),Z2818⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3236 u59 59) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z976 u52 52),(R Z3927 u115 115),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1531,Z2361⟩,⟨⟨Z437,Z3441,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4008,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1676 65),Z2574⟩,⟨⟨(R Z628 u69 69),Z3615,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1272,(R Z4117 u115 115),Z1272,Z1272⟩,(R Z1904 u69 69),Z2759⟩,⟨⟨(R u1 Z802 1),Z3811,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1431,Z2122,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3299,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z3944,Z1002,Z1002⟩,Z1564,Z2398⟩,⟨⟨Z472,Z3491,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4028,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1727,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3665,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1320 u122 122),Z4150,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1941 70),Z2781⟩,⟨⟨Z840,Z3841,Z840,Z840⟩,Z1462,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3096,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z886,Z3882,Z886,Z886⟩,Z1493,(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3331,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z3972,Z1048,Z1048⟩,(R Z1613 u64 64),Z2488⟩,⟨⟨Z556,Z3545,Z556,Z556⟩,⟨Z1194,Z4056,Z1194,Z1194⟩,(R (R u100 Z1847 100) u108 108),Z2712⟩,⟨⟨(R u71 Z714 71),Z3737,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1393,(R u71 Z1991 71),Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3200,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z935 91),Z3907,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1516,Z2335⟩,⟨⟨(R u65 Z399 65),Z3385,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z3990,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1640,(R Z2537 u115 115)⟩,⟨⟨(R Z601 u5 5),Z3589,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1235 57),Z4089,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1880,Z2745⟩,⟨⟨(R u48 Z752 48),Z3780,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1414,(R u100 Z2043 100),Z2823⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3247,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z3931,Z986,Z986⟩,Z1536,Z2372⟩,⟨⟨Z448,Z3456,Z448,Z448⟩,⟨(R u7 Z1122 7),Z4012,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1687 u105 105),Z2583⟩,⟨⟨(R u6 Z635 6),Z3620,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1291 u58 58),Z4121,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1914 6),Z2764⟩,⟨⟨(R u1 Z809 1),Z3823,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1440,(R u44 Z2130 44),Z2859⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3308,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1013,Z3948,Z1013,Z1013⟩,Z1569,Z2422⟩,⟨⟨(R u91 Z503 91),Z3500,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1158,Z4032,Z1158,Z1158⟩,Z1736,(R u100 Z2685 100)⟩,⟨⟨(R u70 Z673 70),Z3672,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u91 Z1354 91),(R Z4154 u115 115),(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u70 Z1949 70),Z2785⟩,⟨⟨Z854,Z3860,Z854,Z854⟩,(R Z1476 u125 125),(R u48 (R u44 Z2235 44) 48),Z2900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2909,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z866,Z3866,Z866,Z866⟩,Z1481,Z2276⟩,⟨⟨(R u71 Z301 71),(R Z3316 u112 112),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),Z3957,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1575,(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨(R u107 Z513 107),Z3509,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1172,Z4041,Z1172,Z1172⟩,(R u107 (R u100 Z1774 100) 107),(R u100 Z2690 100)⟩,⟨⟨Z682,Z3699,Z682,Z682⟩,⟨(R (R u91 Z1372 91) u123 123),Z4159,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u7 Z1962 7),Z2791⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3103 u108 108) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z3895,Z896,Z896⟩,Z1500,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3351,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z3977,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1623,(R u57 Z2499 57)⟩,⟨⟨(R Z577 u108 108),Z3555,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1204,Z4061,Z1204,Z1204⟩,Z1852,(R Z2725 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3759,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1403 91),(R u71 Z2000 71),Z2810⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z956,Z3914,Z956,Z956⟩,Z1522,(R u48 Z2342 48)⟩,⟨⟨(R Z417 u105 105),Z3413,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1097 70),Z4001,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1653 1),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z613,Z3603,Z613,Z613⟩,⟨(R u121 Z1252 121),Z4097,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1889,(R Z2752 u125 125)⟩,⟨⟨Z777,Z3789,Z777,Z777⟩,Z1419,(R u57 Z2074 57),Z2836⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3261 u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z993,Z3936,Z993,Z993⟩,Z1549,Z2382⟩,⟨⟨Z457,Z3470,Z457,Z457⟩,⟨(R u7 Z1130 7),Z4018,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1715 u36 36),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3641,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1303,Z4136,Z1303,Z1303⟩,(R u6 Z1923 6),Z2770⟩,⟨⟨(R u65 Z826 65),Z3830,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1453 u61 61),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2927 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z3875,Z873,Z873⟩,Z1485,Z2285⟩,⟨⟨(R u71 Z309 71),Z3320,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z3965,Z1034,Z1034⟩,Z1584,(R u48 (R u44 Z2442 44) 48)⟩,⟨⟨(R u44 Z534 44),Z3517,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1181,Z4045,Z1181,Z1181⟩,(R u100 Z1828 100),(R Z2695 u115 115)⟩,⟨⟨(R u7 Z695 7),Z3707,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1386,Z4163,Z1386,Z1386⟩,(R u7 Z1971 7),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3900,Z905,Z905⟩,Z1508,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3373,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z3981,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1632,(R u57 Z2506 57)⟩,⟨⟨Z583,Z3566,Z583,Z583⟩,⟨Z1214,Z4081,Z1214,Z1214⟩,Z1863,Z2730⟩,⟨⟨(R u71 Z732 71),Z3763,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u91 Z1407 91),Z2005,Z2814⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z973 u52 52),Z3922,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1528,Z2348⟩,⟨⟨Z428,Z3425,Z428,Z428⟩,⟨(R u70 Z1103 70),Z4005,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1661,Z2570⟩,⟨⟨Z622,Z3612,Z622,Z622⟩,⟨(R u121 Z1260 121),Z4101,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1900 u69 69),Z2756⟩,⟨⟨Z792,Z3805,Z792,Z792⟩,Z1428,Z2117,Z2847⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3294,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z3940,Z999,Z999⟩,(R u91 Z1561 91),(R u48 Z2390 48)⟩,⟨⟨Z466,Z3486,Z466,Z466⟩,⟨(R u71 Z1146 71),Z4025,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1722 100),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3651,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1317 u122 122),(R Z4147 u115 115),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1935 70),Z2778⟩,⟨⟨(R u65 Z834 65),Z3837,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1457,(R (R Z2169 u108 108) u122 122),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z880,Z3879,Z880,Z880⟩,Z1490,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3325,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3969,Z1041,Z1041⟩,(R Z1610 u64 64),(R u48 Z2450 48)⟩,⟨⟨(R u44 Z543 44),Z3524,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1190,Z4050,Z1190,Z1190⟩,(R u100 Z1837 100),Z2706⟩,⟨⟨(R u7 Z703 7),Z3729,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1390,Z4167,Z1390,Z1390⟩,(R u7 Z1977 7),Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z3904,Z925,Z925⟩,Z1512,(R u48 Z2332 48)⟩,⟨⟨(R u1 Z385 1),Z3380,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z3987,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1637,(R u121 Z2523 121)⟩,⟨⟨Z590,Z3581,Z590,Z590⟩,⟨(R u57 Z1225 57),Z4086,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1874 u5 5),Z2738⟩,⟨⟨Z745,Z3775,Z745,Z745⟩,(R u91 Z1411 91),(R u48 Z2025 48),Z2819⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3237 u59 59) u61 61),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z977 u52 52),(R Z3928 u115 115),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1532,Z2362⟩,⟨⟨Z440,Z3443,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4009,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1679 65),Z2577⟩,⟨⟨(R Z630 u69 69),Z3616,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1274,Z4118,Z1274,Z1274⟩,Z1905,Z2760⟩,⟨⟨(R u1 Z804 1),Z3816,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1434,Z2124,Z2856⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3301,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z3945,Z1003,Z1003⟩,(R u91 Z1565 91),(R u107 Z2419 107)⟩,⟨⟨Z473,Z3495,Z473,Z473⟩,⟨(R u71 Z1153 71),Z4029,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1730 100),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3666,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1321 u122 122),Z4151,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1944 70),Z2782⟩,⟨⟨Z845,Z3854,Z845,Z845⟩,Z1465,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,Z3883,Z889,Z889⟩,Z1494,Z2304⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3333,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z3973,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1614,(R u57 Z2490 57)⟩,⟨⟨Z567,Z3546,Z567,Z567⟩,⟨Z1196,(R Z4057 u115 115),Z1196,Z1196⟩,(R u100 Z1848 100),Z2713⟩,⟨⟨(R u71 Z717 71),Z3739,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1394,(R u71 Z1993 71),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3204,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z947 u115 115),Z3908,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1517,Z2337⟩,⟨⟨(R u65 Z402 65),Z3386,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1089 70),Z3993,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1644 1),Z2541⟩,⟨⟨(R Z602 u5 5),Z3591,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1237 u27 27),Z4091,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1881,(R Z2747 u125 125)⟩,⟨⟨(R u48 Z755 48),Z3783,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1415,(R u100 Z2049 100),Z2824⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3257,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z989,Z3932,Z989,Z989⟩,Z1537,Z2374⟩,⟨⟨Z450,Z3458,Z450,Z450⟩,⟨(R u7 Z1124 7),Z4013,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1693,Z2586⟩,⟨⟨(R u6 Z638 6),Z3629,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1292 u58 58),Z4122,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1915 6),Z2765⟩,⟨⟨(R u1 Z811 1),Z3826,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1442,(R u44 Z2132 44),Z2862⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3311 u112 112),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1017,Z3951,Z1017,Z1017⟩,Z1570,Z2424⟩,⟨⟨(R u107 Z504 107),Z3501,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1163,Z4034,Z1163,Z1163⟩,Z1744,Z2686⟩,⟨⟨(R u70 Z674 70),Z3689,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u91 Z1360 91),(R Z4155 u115 115),(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u70 Z1950 70),Z2786⟩,⟨⟨Z856,Z3861,Z856,Z856⟩,(R Z1477 u125 125),(R u48 (R u44 Z2236 44) 48),Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2910,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z868,Z3868,Z868,Z868⟩,Z1482,Z2278⟩,⟨⟨(R u71 Z302 71),Z3317,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1028 u5 5),Z3958,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1576,(R u48 Z2437 48)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3510,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨Z1174,(R Z4042 u115 115),Z1174,Z1174⟩,(R u107 (R u100 Z1777 100) 107),Z2691⟩,⟨⟨Z686,Z3701,Z686,Z686⟩,⟨(R (R u91 Z1373 91) u123 123),Z4160,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u7 Z1965 7),Z2792⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3104 u108 108) u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z3896,Z897,Z897⟩,Z1502,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3352,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z3978,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1626,(R u57 Z2502 57)⟩,⟨⟨(R Z578 u108 108),Z3559,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1207,Z4062,Z1207,Z1207⟩,Z1853,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3760,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1404 91),(R u71 Z2002 71),Z2811⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z962,Z3917,Z962,Z962⟩,Z1523,(R u48 Z2343 48)⟩,⟨⟨Z421,Z3415,Z421,Z421⟩,⟨(R u70 Z1099 70),Z4002,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1655 1),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z616,Z3606,Z616,Z616⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4098,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1890,Z2753⟩,⟨⟨(R Z787 u112 112),Z3792,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1420,(R u57 Z2081 57),Z2840⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3263 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z996,Z3937,Z996,Z996⟩,Z1550,(R u48 Z2384 48)⟩,⟨⟨Z459,Z3472,Z459,Z459⟩,⟨(R u71 Z1139 71),Z4019,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1716 u36 36),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3642,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1306,Z4137,Z1306,Z1306⟩,(R u6 Z1924 6),Z2771⟩,⟨⟨(R u65 Z828 65),Z3832,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1454 u61 61),(R (R (R Z2166 u105 105) u108 108) u122 122),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2928 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z3876,Z875,Z875⟩,Z1486,Z2291⟩,⟨⟨(R u71 Z310 71),Z3321,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z3966,Z1035,Z1035⟩,Z1587,(R u48 Z2444 48)⟩,⟨⟨(R u44 Z537 44),Z3519,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1184,Z4046,Z1184,Z1184⟩,(R u100 Z1829 100),Z2700⟩,⟨⟨(R u7 Z697 7),Z3708,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1387,Z4164,Z1387,Z1387⟩,(R u7 Z1973 7),Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z911,Z3901,Z911,Z911⟩,Z1509,Z2329⟩,⟨⟨(R u1 Z376 1),Z3375,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z3982,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1634,Z2511⟩,⟨⟨Z584,Z3568,Z584,Z584⟩,⟨Z1215,Z4083,Z1215,Z1215⟩,Z1864,Z2732⟩,⟨⟨Z739,Z3767,Z739,Z739⟩,(R u91 Z1408 91),Z2011,Z2815⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z974 u52 52),Z3925,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1529,Z2354⟩,⟨⟨Z431,Z3434,Z431,Z431⟩,⟨Z1105,Z4006,Z1105,Z1105⟩,(R u65 Z1670 65),Z2571⟩,⟨⟨Z625,Z3613,Z625,Z625⟩,⟨(R u121 Z1261 121),Z4114,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1901 u69 69),Z2757⟩,⟨⟨(R u1 Z795 1),Z3806,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1429,(R u44 Z2119 44),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3295,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z3942,Z1000,Z1000⟩,Z1562,(R u48 Z2392 48)⟩,⟨⟨Z468,Z3488,Z468,Z468⟩,⟨(R u71 Z1148 71),(R Z4026 u115 115),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1724,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z656,Z3661,Z656,Z656⟩,⟨(R Z1318 u122 122),Z4148,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1938 70),Z2779⟩,⟨⟨(R u65 Z835 65),Z3839,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1459,(R u107 Z2214 107),Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3052,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z3880,Z882,Z882⟩,Z1491,(R Z2300 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3327,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z3970,Z1043,Z1043⟩,(R Z1611 u64 64),(R u48 (R u44 Z2453 44) 48)⟩,⟨⟨Z548,Z3531,Z548,Z548⟩,⟨Z1191,Z4052,Z1191,Z1191⟩,(R u100 Z1841 100),Z2707⟩,⟨⟨(R u7 Z706 7),Z3733,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1391,(R u7 Z1978 7),Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3198,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z926 91),Z3905,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1513,(R u48 Z2333 48)⟩,⟨⟨(R u1 Z386 1),Z3382,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z3988,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1638,(R u121 Z2531 121)⟩,⟨⟨Z596,Z3582,Z596,Z596⟩,⟨(R u57 Z1226 57),Z4087,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1875 u5 5),Z2739⟩,⟨⟨(R u48 Z746 48),Z3776,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1412,(R Z2034 u36 36),Z2820⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3245,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z978,Z3929,Z978,Z978⟩,Z1533,Z2363⟩,⟨⟨Z442,Z3445,Z442,Z442⟩,⟨(R u7 Z1118 7),Z4010,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1682 65),Z2579⟩,⟨⟨(R Z631 u69 69),Z3617,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1275,Z4119,Z1275,Z1275⟩,(R u6 Z1909 6),Z2761⟩,⟨⟨(R u1 Z806 1),Z3817,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1436,Z2126,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3303,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z3946,Z1004,Z1004⟩,(R u91 Z1566 91),(R u107 Z2420 107)⟩,⟨⟨Z474,Z3496,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4030,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1731 100),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3668,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1350 91),Z4152,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u70 Z1946 70),Z2783⟩,⟨⟨Z847,Z3858,Z847,Z847⟩,Z1466,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3100 u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z892,Z3884,Z892,Z892⟩,Z1496,Z2306⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3335,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z3974,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1615,(R u57 Z2493 57)⟩,⟨⟨Z574,Z3547,Z574,Z574⟩,⟨Z1198,Z4058,Z1198,Z1198⟩,(R (R u100 Z1849 100) u108 108),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3749,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1395,(R u71 Z1994 71),Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3911,Z951,Z951⟩,Z1518,Z2339⟩,⟨⟨(R u65 Z405 65),Z3388,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z3994,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1647 1),Z2548⟩,⟨⟨Z609,Z3593,Z609,Z609⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4093,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1883,(R Z2748 u125 125)⟩,⟨⟨(R u48 Z758 48),Z3784,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1416,(R Z2061 u112 112),Z2830⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3258 u123 123) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z990,Z3933,Z990,Z990⟩,Z1538,(R Z2377 u112 112)⟩,⟨⟨Z451,Z3465,Z451,Z451⟩,⟨(R u7 Z1126 7),Z4014,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1699,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3632,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1293 u58 58),Z4133,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1918 6),Z2766⟩,⟨⟨Z814,Z3827,Z814,Z814⟩,(R Z1450 u61 61),Z2135,Z2863⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3313 u112 112),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z3952,Z1019,Z1019⟩,(R u91 Z1571 91),(R u107 Z2425 107)⟩,⟨⟨(R u91 Z506 91),Z3505,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1164,Z4035,Z1164,Z1164⟩,Z1746,(R u100 Z2687 100)⟩,⟨⟨(R u70 Z676 70),Z3690,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1362 91),(R Z4156 u115 115),(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u70 Z1951 70),Z2787⟩,⟨⟨Z858,Z3862,Z858,Z858⟩,(R Z1478 u125 125),(R u44 Z2239 44),Z2906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463485 ok2463485)
