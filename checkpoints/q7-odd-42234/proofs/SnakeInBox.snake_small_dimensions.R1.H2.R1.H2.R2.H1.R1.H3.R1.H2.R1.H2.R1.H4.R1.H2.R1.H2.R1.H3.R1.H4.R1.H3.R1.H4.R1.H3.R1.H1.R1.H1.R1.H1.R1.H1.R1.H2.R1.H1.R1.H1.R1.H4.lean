import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3326223) (lf 286739) (lf 286739)) (node (lf 128105521225897) (lf 131955623329876) (lf 128105521225897) (lf 128105521225897)) (lf 125908377215173) (lf 123710025179345)) (node (node (lf 117110136316053) (lf 3211591) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 7315497035) (lf 131407546245323)) (node (node (lf 102815008776339) (lf 3408241) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091735) (lf 5839151171) (lf 140203907735787)) (node (node (lf 87650737709102135901454371) (lf 100067638165556) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021045) (lf 15101288653) (lf 25502392428))) (node (node (node (lf 368669) (lf 3211553) (lf 368669) (lf 368669)) (node (lf 102816082665643) (lf 136354072559706) (lf 102816082665643) (lf 102816082665643)) (lf 118210990497987) (lf 7181459523)) (node (node (lf 100615582834835) (lf 3375445) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 5436465223) (lf 68727060930661)) (node (node (lf 12684861595) (lf 3506553) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 118761551593620) (lf 1657386792527724592)) (node (node (lf 95119098552483) (lf 109963377180726) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672815) (lf 1008926177527169180) (lf 17249067199))) (node (node (node (lf 1543675923) (lf 3326251) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 138554169589866) (lf 4094009387) (lf 4094009387)) (lf 119311039013061) (lf 7449894983)) (node (node (lf 10330428896601853558792) (lf 3162463) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339638579221) (lf 16040714439) (lf 139104127639757)) (node (node (lf 6375596055) (lf 3506559) (lf 6375596055) (lf 6375596055)) (lf 1116994424494424216) (lf 119311441764553) (lf 8892402629997261095088)) (node (node (lf 3691323431) (lf 125356808634426) (lf 3691323431) (lf 3691323431)) (lf 9371806279240076607646) (lf 69825364451415) (lf 1157564759124410608))) (node (node (node (lf 46731190509587) (lf 3391803) (lf 46731190509587) (lf 46731190509587)) (lf 15906218149) (lf 12175328513094859710530) (lf 132506789159081)) (node (node (lf 7969822186296669536392) (lf 3359079) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366241058964) (lf 123709085573321) (lf 7584211051)) (node (node (lf 1297089471455674396) (lf 139648178307096) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 104466222637210) (lf 9150593986187843240136) (lf 3080313)) (node (node (lf 31339370061863) (lf 2080894) (lf 31339370061863) (lf 31339370061863)) (lf 55530236715075) (lf 122610245099727) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3227925) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 119861129461846) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1026937276964839618) (lf 17248821465)) (node (node (lf 954862087519248530) (lf 3408201) (lf 954862087519248530) (lf 954862087519248530)) (lf 16040452267) (lf 14027432139) (lf 130857723322538)) (node (node (lf 837756402579759250) (lf 3359091) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819292327) (lf 102157552558725185994768402) (lf 140203907735727)) (node (node (lf 93469629776035) (lf 116560312827956) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971869) (lf 16980336853) (lf 17249050861))) (node (node (node (lf 1417373) (lf 3178789) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 128657893703776) (lf 129205167038635) (lf 129205167038635)) (lf 117661570236615) (lf 1603340847750594628)) (node (node (lf 118209782161559) (lf 3490133) (lf 118209782161559) (lf 118209782161559)) (lf 131953275027624) (lf 6375989323) (lf 68727060930605)) (node (node (lf 1319069) (lf 3375485) (lf 1319069) (lf 1319069)) (lf 136901614297269) (lf 47834326425623) (lf 141303419363561)) (node (node (lf 125905692565667) (lf 123157516910646) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309487) (lf 1135030265628426396) (lf 17114718399))) (node (node (node (lf 1812127763) (lf 3391797) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 139654083887216) (lf 7315267629) (lf 7315267629)) (lf 128106595131529) (lf 196819964149798)) (node (node (lf 101715631349911) (lf 3342687) (lf 101715631349911) (lf 101715631349911)) (lf 11363464596172608782372) (lf 53331750412361) (lf 132507057823917)) (node (node (lf 12819112095) (lf 102264782405656) (lf 12819112095) (lf 12819112095)) (lf 34638710399003) (lf 123709622509721) (lf 811091)) (node (node (lf 10846928735012546469922) (lf 138550948364346) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 5570601027) (lf 69825364418639) (lf 1157563659344281824))) (node (node (node (lf 46732801155093) (lf 3195197) (lf 46732801155093) (lf 46732801155093)) (lf 3288719403) (lf 120410282221763) (lf 1080992018976014504)) (node (node (lf 32437539397651) (lf 3506535) (lf 32437539397651) (lf 32437539397651)) (lf 34638441930791) (lf 132505178579145) (lf 7584211023)) (node (node (lf 123705863938201) (lf 1376296) (lf 123705863938201) (lf 123705863938201)) (lf 1548349) (lf 9150593986187708924056) (lf 25233924152)) (node (node (lf 10920724715757726105608) (lf 123158724870216) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55530505183301) (lf 140202699612319) (lf 3227913)))) (node (node (node (node (lf 1122313) (lf 3277079) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 131955757547606) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4899528771) (lf 9445746397715736690848)) (node (node (lf 30238650343447) (lf 3162443) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 14027432133) (lf 1941613)) (node (node (lf 2214830107) (lf 3506547) (lf 2214830107) (lf 2214830107)) (lf 31339772813353) (lf 186922681647124) (lf 1144046262788374702)) (node (node (lf 55528357404707) (lf 125356405981236) (lf 55528357404707) (lf 55528357404707)) (lf 1135011022429847708) (lf 15101239501) (lf 69826438225983))) (node (node (node (lf 385055) (lf 3227943) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 139653010145376) (lf 129205167022243) (lf 129205167022243)) (lf 40136939708425) (lf 130307766132901)) (node (node (lf 819742003801809042) (lf 3424599) (lf 819742003801809042) (lf 819742003801809042)) (lf 3557187603) (lf 14027448523) (lf 110016824881924623630434348)) (node (node (lf 1302559) (lf 3473789) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 1540278906820018198) (lf 132507057856721)) (node (node (lf 125906229469349) (lf 136351656640566) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866527) (lf 69825498701915) (lf 141304359002361))) (node (node (node (lf 82814444134824463330082835) (lf 3522869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686315) (lf 8560226109437932765320) (lf 136905372803301)) (node (node (lf 101715094446217) (lf 3490145) (lf 101715094446217) (lf 101715094446217)) (lf 11363464596172608667668) (lf 62127843418185) (lf 139104127590573)) (node (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051482) (lf 123709622493337) (lf 2089209)) (node (node (lf 100617059360931) (lf 1753174) (lf 100617059360931) (lf 100617059360931)) (lf 6644359235) (lf 123710025195735) (lf 3219847))) (node (node (node (lf 10182981059645553156114) (lf 3277119) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3154468903) (lf 129206509461699) (lf 61030211084363)) (node (node (lf 10404224882845128286226) (lf 3178861) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307680279) (lf 1080978823360118984) (lf 8523735147)) (node (node (lf 123156108116120) (lf 119858042454056) (lf 123156108116120) (lf 123156108116120)) (lf 68723570860077) (lf 1558297154224209946) (lf 16712016089)) (node (node (lf 101716168335497) (lf 136352864600136) (lf 101716168335497) (lf 101716168335497)) (lf 11953940561512800755778) (lf 1843297) (lf 3260685)))) (node (node (node (node (lf 110512261243017) (lf 3195163) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831861283) (lf 123159932829786) (lf 58827831861283) (lf 58827831861283)) (lf 5839052867) (lf 6778806307)) (node (node (lf 47832447049751) (lf 3178833) (lf 47832447049751) (lf 47832447049751)) (lf 1369155862660497452) (lf 15906480325) (lf 59930565189709)) (node (node (lf 4093911069) (lf 3408249) (lf 4093911069) (lf 4093911069)) (lf 66524279136297) (lf 14564368581) (lf 62129856946257)) (node (node (lf 55528894308389) (lf 138550545711156) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148511) (lf 16980385949) (lf 1720444884026638398))) (node (node (node (lf 1695903) (lf 3457321) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 138553766936676) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1477224663142154248) (lf 129757943210148)) (node (node (lf 1253401) (lf 3359067) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 13893198023) (lf 132507057873069)) (node (node (lf 2080595991) (lf 3383707) (lf 2080595991) (lf 2080595991)) (lf 833265998702641304) (lf 14967038103) (lf 132506789224625)) (node (node (lf 1026919682631049378) (lf 109963645616186) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1144019321196298414) (lf 53332690001951) (lf 141304224751857))) (node (node (node (lf 84672462880915) (lf 3473719) (lf 84672462880915) (lf 84672462880915)) (lf 11879686309) (lf 1663051) (lf 136904835899561)) (node (node (lf 119309428007049) (lf 3424613) (lf 119309428007049) (lf 119309428007049)) (lf 103915996881045) (lf 12396716465226540220488) (lf 9298240007368015970476)) (node (node (lf 8191210140627843104918) (lf 128653061865496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 136904298930377) (lf 2089143)) (node (node (lf 100067236438178) (lf 1917034) (lf 100067236438178) (lf 100067236438178)) (lf 13624729795) (lf 140202833862871) (lf 3350935))) (node (node (node (lf 99516339626131) (lf 3490115) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 1053955576194228418) (lf 61030076801067)) (node (node (lf 120407194837147) (lf 3162479) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579666835947542) (lf 6107603027) (lf 69826438324271)) (node (node (lf 6644080675) (lf 131952670539816) (lf 6644080675) (lf 6644080675)) (lf 11658617006051033448476) (lf 14698504347) (lf 141303956054201)) (node (node (lf 128104984289445) (lf 119860995244116) (lf 128104984289445) (lf 128104984289445)) (lf 125907840311491) (lf 193520556703776) (lf 3211535))))) (node (node (node (node (node (lf 548883) (lf 3522835) (lf 548883) (lf 548883)) (node (lf 128104984289417) (lf 136353669906516) (lf 128104984289417) (lf 128104984289417)) (lf 125908377247941) (lf 123710025113761)) (node (node (lf 117110136348821) (lf 3227975) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 5436448837) (lf 130307900137643)) (node (node (lf 120407194820755) (lf 3441009) (lf 120407194820755) (lf 120407194820755)) (lf 12819308727) (lf 5839151123) (lf 132507192090831)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 16980386011) (lf 208915598770236))) (node (node (node (lf 630813) (lf 3277089) (lf 630813) (lf 630813)) (node (lf 129204361732267) (lf 138553095848026) (lf 129204361732267) (lf 129204361732267)) (lf 118211393167559) (lf 7181459491)) (node (node (lf 118207768879251) (lf 3391829) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833321) (lf 6376005711) (lf 62129722662989)) (node (node (lf 1286299) (lf 3539321) (lf 1286299) (lf 1286299)) (lf 66524279021593) (lf 1761367) (lf 132507192107241)) (node (node (lf 99517145063587) (lf 116560447045686) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672799) (lf 1135030266031145116) (lf 141304358887615))) (node (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 139653681234026) (lf 7315234859) (lf 7315234859)) (lf 128107132035269) (lf 6644359207)) (node (node (lf 88520954929301) (lf 3211615) (lf 88520954929301) (lf 88520954929301)) (lf 33538661834789) (lf 16040845519) (lf 139104127639725)) (node (node (lf 6375858207) (lf 92369177608216) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 119311441764505) (lf 9445818464107209818288)) (node (node (lf 3154436131) (lf 128655343566906) (lf 3154436131) (lf 3154436131)) (lf 1597507) (lf 52232909938719) (lf 1157564759124410592))) (node (node (node (lf 46732801122323) (lf 3440955) (lf 46732801122323) (lf 46732801122323)) (lf 15906349229) (lf 12175328519692063703115) (lf 136904835670185)) (node (node (lf 7969822190145161576584) (lf 3408231) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 132505178595529) (lf 69826572574827)) (node (node (lf 88521357631641) (lf 98967321215016) (lf 88521357631641) (lf 88521357631641)) (lf 855787295844155546) (lf 9150593986187843240088) (lf 25233924152)) (node (node (lf 31338833174537) (lf 116561655005256) (lf 31338833174537) (lf 31338833174537)) (lf 46734412128323) (lf 140202699612375) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 123159664394326) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1026937276964864197) (lf 17248821457)) (node (node (lf 954862087519273109) (lf 3424585) (lf 954862087519273109) (lf 954862087519273109)) (lf 12819226791) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 981871590655615122) (lf 3391859) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819292311) (lf 1744981) (lf 140203773485263)) (node (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (lf 851282596235411612) (lf 14698586269) (lf 17249050813))) (node (node (node (lf 1679517) (lf 3195173) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 131956428636256) (lf 102816082649251) (lf 102816082649251)) (lf 117661570228418) (lf 1603340847750594596)) (node (node (lf 100615985488019) (lf 3539285) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 6375989319) (lf 68726792429645)) (node (node (lf 12684861589) (lf 3391869) (lf 12684861589) (lf 12684861589)) (lf 101717107875993) (lf 52232641372183) (lf 132507192074449)) (node (node (lf 125906229436579) (lf 125356540198966) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309471) (lf 1826911) (lf 17114587327))) (node (node (node (lf 3422740499) (lf 3424565) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 138555109113976) (lf 4094009381) (lf 4094009381)) (lf 119311039013001) (lf 196819158614054)) (node (node (lf 101715094462601) (lf 3375457) (lf 101715094462601) (lf 101715094462601)) (lf 11363464596172608782356) (lf 62127843434569) (lf 139104396091597)) (node (node (lf 14966595743) (lf 1245208) (lf 14966595743) (lf 14966595743)) (lf 33539064487963) (lf 119311441666201) (lf 811059)) (node (node (lf 96218610196643) (lf 139650460008506) (lf 96218610196643) (lf 96218610196643)) (lf 6644342851) (lf 69825364418591) (lf 3162371))) (node (node (node (lf 46732801187861) (lf 3277117) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 129206375243971) (lf 1117020815994978472)) (node (node (lf 50031738724379) (lf 3539303) (lf 50031738724379) (lf 50031738724379)) (lf 34638441930775) (lf 132506252353741) (lf 7584210991)) (node (node (lf 88521290514584) (lf 109962437656616) (lf 88521290514584) (lf 88521290514584)) (lf 33539064504365) (lf 1794139) (lf 17249018089)) (node (node (lf 10920724719606218145800) (lf 125357748158536) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 55531042054213) (lf 8265145767599913156766) (lf 3178765)))) (node (node (node (node (lf 40134926082057) (lf 3490073) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 136353804124246) (lf 1400875) (lf 1400875)) (lf 47834058006599) (lf 827491)) (node (node (lf 47830836387863) (lf 3195211) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 1712333) (lf 62129722712165)) (node (node (lf 1946378261) (lf 3539315) (lf 1946378261) (lf 1946378261)) (lf 31339772813337) (lf 1531270608053633044) (lf 1144046262788145326)) (node (node (lf 55528894275619) (lf 128654940913716) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022027194524) (lf 16980386005) (lf 210015244632158))) (node (node (node (lf 647215) (lf 3309863) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 128658162139236) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120453641) (lf 128108474179749)) (node (node (lf 963870386017198226) (lf 3473751) (lf 963870386017198226) (lf 963870386017198226)) (lf 3959873587) (lf 14027448519) (lf 132507057873125)) (node (node (lf 2214846487) (lf 3506557) (lf 2214846487) (lf 2214846487)) (lf 136901614280873) (lf 1540282755446259734) (lf 132507057660081)) (node (node (lf 125906229502117) (lf 138550679928886) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833775) (lf 53332690034719) (lf 141304359002353))) (node (node (node (lf 10134659219) (lf 3359031) (lf 10134659219) (lf 10134659219)) (lf 11611234469) (lf 8560262138234951729288) (lf 132506789388489)) (node (node (lf 119307280490633) (lf 3514795) (lf 119307280490633) (lf 119307280490633)) (lf 103916265447589) (lf 62128917192781) (lf 9298240007368016167116)) (node (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (lf 11584825526706189451290) (lf 136903762026697) (lf 2040023)) (node (node (lf 95668787273890) (lf 1785946) (lf 95668787273890) (lf 95668787273890)) (lf 97322144410151951708749891) (lf 123710025195727) (lf 3227907))) (node (node (node (lf 86321931657363) (lf 3309887) (lf 86321931657363) (lf 86321931657363)) (lf 4228243499) (lf 129207314800843) (lf 61030211084331)) (node (node (lf 10404368998033204142098) (lf 3195245) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 1080987069898670284) (lf 7449960527)) (node (node (lf 1335331) (lf 123156577386536) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 1558295504352788506) (lf 16712016057)) (node (node (lf 128105521160359) (lf 138551887888456) (lf 128105521160359) (lf 128105521160359)) (lf 117111478853827) (lf 193520556818512) (lf 3293453)))) (node (node (node (node (lf 11275534473) (lf 3244315) (lf 11275534473) (lf 11275534473)) (node (lf 10994520702001000833058) (lf 125358956118106) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5839118407) (lf 876643)) (node (node (lf 10256632915856673923090) (lf 3342673) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1369155862660481064) (lf 1941709) (lf 59930565189677)) (node (node (lf 4093878293) (lf 3424633) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 14564368533) (lf 1657386792662171728)) (node (node (lf 55528894341157) (lf 139650057355316) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705591) (lf 16980287693) (lf 1720444884026638398))) (node (node (node (lf 1695919) (lf 3522857) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 139653278580836) (lf 1417261) (lf 1417261)) (lf 1477224663142137864) (lf 127558718357668)) (node (node (lf 18143619768341) (lf 3391835) (lf 18143619768341) (lf 18143619768341)) (lf 3959840787) (lf 14966972619) (lf 139104127639781)) (node (node (lf 4228112411) (lf 3408255) (lf 4228112411) (lf 4228112411)) (lf 1116994424628740264) (lf 14430036119) (lf 141303419117745)) (node (node (lf 1368103) (lf 116560715481146) (lf 1368103) (lf 1368103)) (lf 1144019321196298398) (lf 69825498701903) (lf 141304224751841))) (node (node (node (lf 1220629) (lf 3506487) (lf 1220629) (lf 1220629)) (lf 12685025453) (lf 58829979623499) (lf 128108474212521)) (node (node (lf 6789122479188201341064) (lf 3457381) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366442524836) (lf 12396716473473078771788) (lf 9298226494919463764140)) (node (node (lf 1318945) (lf 131951596797976) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 123709622395033) (lf 1761463)) (node (node (lf 1384489) (lf 1966192) (lf 1384489) (lf 1384489)) (lf 111063963566275) (lf 123710025162911) (lf 3416479))) (node (node (node (lf 117108525670547) (lf 3178821) (lf 117108525670547) (lf 117108525670547)) (lf 7449600047) (lf 1679437) (lf 13355938164705535475786)) (node (node (lf 102814874558611) (lf 3285391) (lf 102814874558611) (lf 102814874558611)) (lf 11437233557518980268054) (lf 5704933443) (lf 8523735119)) (node (node (lf 2886000675) (lf 136350717116456) (lf 2886000675) (lf 2886000675)) (lf 11658900734477227884572) (lf 122610245001371) (lf 136904835801273)) (node (node (lf 128105521160357) (lf 123159530176596) (lf 128105521160357) (lf 128105521160357)) (lf 125908377182403) (lf 15101321425) (lf 3244303))))) (node (node (node (node (node (lf 548899) (lf 3178773) (lf 548899) (lf 548899)) (node (lf 128105521160329) (lf 138552693194836) (lf 128105521160329) (lf 128105521160329)) (lf 954875284611965122) (lf 141302345490593)) (node (node (lf 810733705035423890) (lf 3342663) (lf 810733705035423890) (lf 810733705035423890)) (lf 11745452199) (lf 7315529805) (lf 131407411765419)) (node (node (lf 120409073901723) (lf 3457393) (lf 120409073901723) (lf 120409073901723)) (lf 12416639143) (lf 6107586627) (lf 132507192090799)) (node (node (lf 11476967587) (lf 1474612) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 15101288605) (lf 25502392380))) (node (node (node (lf 630829) (lf 3391779) (lf 630829) (lf 630829)) (node (lf 102815948431523) (lf 139652607492186) (lf 102815948431523) (lf 102815948431523)) (lf 113263121064130) (lf 1876069)) (node (node (lf 100615985504407) (lf 3424597) (lf 100615985504407) (lf 100615985504407)) (lf 97318457409704) (lf 7449747535) (lf 62129722662957)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 52232641470535) (lf 132507192107217)) (node (node (lf 125905424130211) (lf 117659958689846) (lf 125905424130211) (lf 125905424130211)) (lf 11732412989545260630046) (lf 1135030266031079580) (lf 141304358756543))) (node (node (node (lf 3422724115) (lf 3211569) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 136355548954736) (lf 3288703013) (lf 3288703013)) (lf 114912455598217) (lf 7449665575)) (node (node (lf 84122774184073) (lf 3277151) (lf 84122774184073) (lf 84122774184073)) (lf 33538661834773) (lf 8781650092566125297862) (lf 139104396091621)) (node (node (lf 10805829787) (lf 98966247473176) (lf 10805829787) (lf 10805829787)) (lf 34638710399027) (lf 123709622509769) (lf 9445818464106941382832)) (node (node (lf 3691307043) (lf 131953878499386) (lf 3691307043) (lf 3691307043)) (lf 4765294659) (lf 69825364451407) (lf 1157564759124345056))) (node (node (node (lf 29139004497941) (lf 3522875) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488486564) (lf 113813212455107) (lf 1117024664621449416)) (node (node (lf 7969822190145161560200) (lf 3424615) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1499191) (lf 132506252353743) (lf 62129856929871)) (node (node (lf 123705863954589) (lf 100066832859176) (lf 123705863954589) (lf 123705863954589)) (lf 103366643761306) (lf 9150562459341049888920) (lf 25233924152)) (node (node (lf 89462576903014139050622984) (lf 117661166649416) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042021443) (lf 122610245099679) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 3162391) (lf 1597603) (lf 1597603)) (node (lf 8560118005452542083208) (lf 125358687682646) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630279) (lf 15101206689)) (node (node (lf 1237015) (lf 3457353) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 1679563) (lf 129758144315562)) (node (node (lf 981886983952629915) (lf 3424627) (lf 981886983952629915) (lf 981886983952629915)) (lf 855785096552431766) (lf 46734814781461) (lf 140203773485231)) (node (node (lf 29139809902627) (lf 119858847760436) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429913260) (lf 16980336845) (lf 140754468831420))) (node (node (node (lf 1679533) (lf 3227941) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 136354475212896) (lf 129204361715875) (lf 129204361715875)) (lf 1646665) (lf 1603336999258325028)) (node (node (lf 118208171532435) (lf 3359063) (lf 118208171532435) (lf 118208171532435)) (lf 3959857203) (lf 7449731143) (lf 68726792429613)) (node (node (lf 1286293) (lf 3416479) (lf 1286293) (lf 1286293)) (lf 136901614297257) (lf 1540282755446358086) (lf 132507192074417)) (node (node (lf 99517413531813) (lf 128655075131446) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866551) (lf 53332690034775) (lf 140203773386943))) (node (node (node (lf 5570224147) (lf 3473717) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 139654620758136) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443769540) (lf 196819963920422)) (node (node (lf 101715631349909) (lf 3408225) (lf 101715631349909) (lf 101715631349909)) (lf 11363446580124630417428) (lf 62128917192783) (lf 139104396091565)) (node (node (lf 10671579287) (lf 109961363914776) (lf 10671579287) (lf 10671579287)) (lf 34638576115755) (lf 123709622493385) (lf 679987)) (node (node (lf 100616656707747) (lf 1638472) (lf 100616656707747) (lf 100616656707747)) (lf 5033746499) (lf 105784551419033653416149022) (lf 3187075))) (node (node (node (lf 10182836931263069331474) (lf 3162431) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 4228259887) (lf 129207314784459) (lf 1117024664621220008)) (node (node (lf 50031738740763) (lf 3391851) (lf 50031738740763) (lf 50031738740763)) (lf 31339772698647) (lf 132506252353737) (lf 69826572574799)) (node (node (lf 123156108132508) (lf 116559507521576) (lf 123156108132508) (lf 123156108132508)) (lf 33539064504349) (lf 1558297154224275530) (lf 17249018073)) (node (node (lf 10920724719606218129416) (lf 128656283091016) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55531042086981) (lf 9371954918370892693662) (lf 3195149)))) (node (node (node (node (lf 145138219417609) (lf 3522841) (lf 145138219417609) (lf 145138219417609)) (node (lf 58827831877675) (lf 138552827412566) (lf 58827831877675) (lf 58827831877675)) (lf 5302198343) (lf 7181475939)) (node (node (lf 47832447000599) (lf 3293515) (lf 47832447000599) (lf 47832447000599)) (lf 62125695672361) (lf 15906513101) (lf 68727060930667)) (node (node (lf 4093878299) (lf 3252619) (lf 4093878299) (lf 4093878299)) (lf 66524279136309) (lf 1531270608053633044) (lf 1144045712696787118)) (node (node (lf 29140078370853) (lf 131953475846196) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 15101239453) (lf 210015244632126))) (node (node (node (lf 148439304618014) (lf 3375401) (lf 148439304618014) (lf 148439304618014)) (node (lf 1053937981860438178) (lf 131956697071716) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142154308) (lf 130307497435301)) (node (node (lf 963870386419859607) (lf 3490135) (lf 963870386419859607) (lf 963870386419859607)) (lf 3691405347) (lf 14966989007) (lf 139104396091627)) (node (node (lf 4228128799) (lf 3539325) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 12617996332616565440534) (lf 141303419314385)) (node (node (lf 810742502202319010) (lf 139650191573046) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200551833759) (lf 53332690001999) (lf 141304359002337))) (node (node (node (lf 10403094675) (lf 3408183) (lf 10403094675) (lf 10403094675)) (lf 12684992683) (lf 8560262142083443769480) (lf 132506789388457)) (node (node (lf 119309428007061) (lf 3375461) (lf 119309428007061) (lf 119309428007061)) (lf 103916265447573) (lf 62128917192777) (lf 9298240007368016167084)) (node (node (lf 14966579351) (lf 123155503644696) (lf 14966579351) (lf 14966579351)) (lf 11584834533905444192282) (lf 119311307448473) (lf 2039991)) (node (node (lf 100066833784994) (lf 1835104) (lf 100066833784994) (lf 100066833784994)) (lf 13356277955) (lf 140202833862875) (lf 3260675))) (node (node (node (lf 99516071190675) (lf 3350935) (lf 99516071190675) (lf 99516071190675)) (lf 7449468971) (lf 129207314768067) (lf 59930565173323)) (node (node (lf 87421711769747) (lf 3244397) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 1080987069898653896) (lf 7449960495)) (node (node (lf 2617548835) (lf 125355600674856) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 14967070923) (lf 16711884985)) (node (node (lf 128104447402121) (lf 139651399532616) (lf 128104447402121) (lf 128104447402121)) (lf 125907571876035) (lf 193520556818464) (lf 3326221)))) (node (node (node (node (lf 13423018121) (lf 3277083) (lf 13423018121) (lf 13423018121)) (node (lf 10994736874783114616866) (lf 128657491050586) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12027664488512367419458) (lf 811075)) (node (node (lf 10256777031044749778962) (lf 3162451) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 97318524526761) (lf 1695823) (lf 68726792478797)) (node (node (lf 10805813403) (lf 3449251) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 119311307415701) (lf 1657386792662171696)) (node (node (lf 10773132750418941878306) (lf 102266795671606) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 69823216705583) (lf 16980287645) (lf 17249067247))) (node (node (node (lf 13825851550) (lf 3195179) (lf 13825851550) (lf 13825851550)) (node (lf 3288703019) (lf 131957099724906) (lf 3288703019) (lf 3288703019)) (lf 128106595147973) (lf 129757741613220)) (node (node (lf 18143619751945) (lf 3440987) (lf 18143619751945) (lf 18143619751945)) (lf 1482805) (lf 16040714443) (lf 130307900350669)) (node (node (lf 6375596059) (lf 3441023) (lf 6375596059) (lf 6375596059)) (lf 1116994424628740248) (lf 999917878962077846) (lf 9445818464107210014928)) (node (node (lf 2751782947) (lf 117660227125306) (lf 2751782947) (lf 2751782947)) (lf 1144019321196232862) (lf 69825498701855) (lf 141304224686305))) (node (node (node (lf 29138736029715) (lf 3522871) (lf 29138736029715) (lf 29138736029715)) (lf 15906250925) (lf 58829979639883) (lf 136905372803273)) (node (node (lf 7969714099905612644488) (lf 3506533) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366442524820) (lf 114912858317001) (lf 9298240007367613317292)) (node (node (lf 53328528777241) (lf 136349643374616) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 136904298930329) (lf 139654621479094)) (node (node (lf 26940786663461) (lf 2031736) (lf 26940786663461) (lf 26940786663461)) (lf 1613893) (lf 140202833862863) (lf 3449251))) (node (node (node (lf 117110136283283) (lf 3195205) (lf 117110136283283) (lf 117110136283283)) (lf 11879702699) (lf 5436448843) (lf 13355938164705535475754)) (node (node (lf 120407060603027) (lf 3342703) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579666835849238) (lf 5704933395) (lf 8523735087)) (node (node (lf 3422871587) (lf 138549740404776) (lf 3422871587) (lf 3422871587)) (lf 103916399665325) (lf 122060489179290) (lf 1153058409375531192)) (node (node (lf 128104447385737) (lf 125358553464916) (lf 128104447385737) (lf 128104447385737)) (lf 117111747322053) (lf 17248821471) (lf 3260687))))) (node (node (node (node (node (lf 141841429446674) (lf 3195157) (lf 141841429446674) (lf 141841429446674)) (node (lf 6789194545579406164104) (lf 139652204838996) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026932878649893058) (lf 15101272273)) (node (node (lf 954848893111279762) (lf 3375433) (lf 954848893111279762) (lf 954848893111279762)) (lf 12819226795) (lf 7315497029) (lf 130857723322570)) (node (node (lf 120409073868947) (lf 3482023) (lf 120409073868947) (lf 120409073868947)) (lf 12416639127) (lf 6107586579) (lf 140203907735759)) (node (node (lf 11476983971) (lf 109963242962996) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 14698586317) (lf 208915598770236))) (node (node (node (lf 147339658756124) (lf 3457315) (lf 147339658756124) (lf 147339658756124)) (node (lf 129204227498147) (lf 125359358771296) (lf 129204227498147) (lf 129204227498147)) (lf 117661167575234) (lf 59930162520133)) (node (node (lf 118208171548823) (lf 3473749) (lf 118208171548823) (lf 118208171548823)) (lf 131953275027628) (lf 5302214727) (lf 68727060930637)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (lf 101717107974297) (lf 52232641470487) (lf 132507192107185)) (node (node (lf 99517413499043) (lf 119858981978166) (lf 99517413499043) (lf 99517413499043)) (lf 11732696719070832476190) (lf 1135026967093543068) (lf 17114718431))) (node (node (node (lf 5570207763) (lf 3375413) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 138554572243056) (lf 4094042157) (lf 4094042157)) (lf 128107668906181) (lf 196819964149830)) (node (node (lf 101715094462613) (lf 3318163) (lf 101715094462613) (lf 101715094462613)) (lf 29140480991253) (lf 1712209) (lf 132507057823949)) (node (node (lf 10805829783) (lf 100065759117336) (lf 10805829783) (lf 10805829783)) (lf 34638710399019) (lf 136904298930391) (lf 9445818463007429755056)) (node (node (lf 3691372583) (lf 136351925076026) (lf 3691372583) (lf 3691372583)) (lf 5033730115) (lf 69825364451359) (lf 1157564758855909600))) (node (node (node (lf 46731190542357) (lf 3178813) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 129206509478091) (lf 1117024664621449384)) (node (node (lf 1269787) (lf 3457383) (lf 1269787) (lf 1269787)) (lf 31339772796951) (lf 123709085556937) (lf 8523751535)) (node (node (lf 123705863954585) (lf 102265856147496) (lf 123705863954585) (lf 123705863954585)) (lf 104466155389082) (lf 9150593986187843141784) (lf 25233924152)) (node (node (lf 10920724719606218145828) (lf 119860189937736) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 46734412161093) (lf 140202699612367) (lf 3178761)))) (node (node (node (node (lf 13020446866) (lf 3227927) (lf 13020446866) (lf 13020446866)) (node (lf 8560118009301034123400) (lf 128657222615126) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47833655337027) (lf 141302345441441)) (node (node (lf 30238247673875) (lf 3490121) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 15906480331) (lf 130857655943338)) (node (node (lf 1286173) (lf 3473779) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 186922681647172) (lf 1144046262788374734)) (node (node (lf 55528088969251) (lf 123157382692916) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429913244) (lf 16980336797) (lf 2089087))) (node (node (node (lf 13691617436) (lf 3309861) (lf 13691617436) (lf 13691617436)) (node (lf 129205167055019) (lf 138553498501216) (lf 129205167055019) (lf 129205167055019)) (lf 44535120453701) (lf 130307766132933)) (node (node (lf 118209782145171) (lf 3408215) (lf 118209782145171) (lf 118209782145171)) (lf 3557187619) (lf 7449862223) (lf 110016382146554406048989228)) (node (node (lf 1548445) (lf 3441021) (lf 1548445) (lf 1548445)) (lf 136901614297241) (lf 1540282755446358038) (lf 141303419347177)) (node (node (lf 125905692598437) (lf 131953610063926) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 53332690034767) (lf 1153061708313116862))) (node (node (node (lf 3422773267) (lf 3506485) (lf 3422773267) (lf 3422773267)) (node (lf 7315365933) (lf 139654889193596) (lf 7315365933) (lf 7315365933)) (lf 7969930299079227113608) (lf 1612349146315407398)) (node (node (lf 119307817394325) (lf 3440993) (lf 119307817394325) (lf 119307817394325)) (lf 11363464594523139899412) (lf 53331750395977) (lf 139104127590605)) (node (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (lf 11584834534455804051498) (lf 136904298930389) (lf 203416228479026)) (node (node (lf 100617059377319) (lf 1736788) (lf 100617059377319) (lf 100617059377319)) (lf 5570617411) (lf 105785658228184424664121374) (lf 3195139))) (node (node (node (lf 10182981046451145187346) (lf 3211583) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 7449485359) (lf 120410416439491) (lf 1925227)) (node (node (lf 50031738707987) (lf 3441003) (lf 50031738707987) (lf 50031738707987)) (lf 34638307680295) (lf 1008921229322191048) (lf 69826572574767)) (node (node (lf 123156108132504) (lf 117659019165736) (lf 123156108132504) (lf 123156108132504)) (lf 68723570860085) (lf 1558297154224275482) (lf 17249018041)) (node (node (lf 128104447402149) (lf 131954818023496) (lf 128104447402149) (lf 128104447402149)) (lf 11953868503918762827842) (lf 9371950412022486253726) (lf 3244301)))) (node (node (node (node (lf 145140366901257) (lf 3162395) (lf 145140366901257) (lf 145140366901257)) (node (lf 58827831894059) (lf 139652339056726) (lf 58827831894059) (lf 58827831894059)) (lf 5839069255) (lf 6778806339)) (node (node (lf 47832446984211) (lf 3342667) (lf 47832446984211) (lf 47832446984211)) (lf 1369121227842879528) (lf 1679557) (lf 68726792478821)) (node (node (lf 2214830101) (lf 3375481) (lf 2214830101) (lf 2214830101)) (lf 31339772715033) (lf 186922681532436) (lf 1974385)) (node (node (lf 55528357437477) (lf 136351522422836) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148527) (lf 16980385997) (lf 210015244501054))) (node (node (node (lf 1433759) (lf 3408169) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 136354743648356) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1477220814650114056) (lf 129757943210180)) (node (node (lf 963870386419851410) (lf 3539287) (lf 963870386419851410) (lf 963870386419851410)) (lf 3691405331) (lf 16040730831) (lf 132507057873101)) (node (node (lf 6375612447) (lf 3359103) (lf 6375612447) (lf 6375612447)) (lf 136901614182553) (lf 14564384967) (lf 141303419314353)) (node (node (lf 1026915284316102818) (lf 1523770) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 860289795624386718) (lf 69825498701911) (lf 141304358904033))) (node (node (node (lf 10403111059) (lf 3424567) (lf 10403111059) (lf 10403111059)) (lf 15906218155) (lf 8560262142083443753096) (lf 136904835899593)) (node (node (lf 101715631349897) (lf 3391845) (lf 101715631349897) (lf 101715631349897)) (lf 101716973625493) (lf 12396644407632502292552) (lf 8855504637150434525356)) (node (node (lf 14966841503) (lf 125354526933016) (lf 14966841503) (lf 14966841503)) (lf 105016045559979) (lf 136903762026649) (lf 2089175)) (node (node (lf 100067236446375) (lf 1867876) (lf 100067236446375) (lf 100067236446375)) (lf 13624713411) (lf 123710025195679) (lf 3326211))) (node (node (node (lf 117108257235091) (lf 3547567) (lf 117108257235091) (lf 117108257235091)) (lf 4228243495) (lf 981897982156300482) (lf 59930565173291)) (node (node (lf 102815008792731) (lf 3342701) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835947558) (lf 5839167571) (lf 69826438324303)) (node (node (lf 2885984291) (lf 128654135607336) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 14967070875) (lf 141303956185273)) (node (node (lf 97318121808009) (lf 117661971955796) (lf 97318121808009) (lf 97318121808009)) (lf 117111747289283) (lf 1585320401457250336) (lf 3162383)))) (node (node (node (node (lf 13423149193) (lf 3178785) (lf 13423149193) (lf 13423149193)) (node (lf 10994736881380318609451) (lf 131956025983066) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 113812943986883) (lf 811043)) (node (node (lf 87421443301523) (lf 3227987) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849709) (lf 5436465227) (lf 68726792478765)) (node (node (lf 10537361557) (lf 3473785) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 14295802005) (lf 1657386792661942320)) (node (node (lf 10773348923201055662114) (lf 1490998) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216705567) (lf 1135030266031145164) (lf 17249067231))) (node (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 136355146301546) (lf 3020251173) (lf 3020251173)) (lf 110514274869385) (lf 1062977070777794724)) (node (node (lf 10330428900450345598996) (lf 3490139) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339638579237) (lf 14966972615) (lf 130307900350637)) (node (node (lf 4228112407) (lf 3473791) (lf 4228112407) (lf 4228112407)) (lf 1116994424628641944) (lf 123709622509781) (lf 9445818464107210014896)) (node (node (lf 3154452519) (lf 123157785346106) (lf 3154452519) (lf 3154452519)) (lf 1144019320927797406) (lf 52232909938767) (lf 141303956250849))) (node (node (node (lf 46730922074131) (lf 3359035) (lf 46730922074131) (lf 46730922074131)) (lf 12684992677) (lf 12175256455500821782594) (lf 136905372803241)) (node (node (lf 7969822190145161576596) (lf 3539301) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167217803412) (lf 132505178595533) (lf 1957999)) (node (node (lf 1297054836638056472) (lf 138548666662936) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 104466222637226) (lf 136903761928345) (lf 2039929)) (node (node (lf 31338833174565) (lf 2064508) (lf 31338833174565) (lf 31338833174565)) (lf 46734143692867) (lf 140202833862815) (lf 3482023))) (node (node (node (lf 99516339658901) (lf 3342661) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 5167996997) (lf 13355938164155175485482)) (node (node (lf 120409073885339) (lf 3375473) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579116744491030) (lf 6107619411) (lf 110621361578709332567638062)) (node (node (lf 6644129827) (lf 139649252048936) (lf 6644129827) (lf 6644129827)) (lf 103916399665309) (lf 15101288661) (lf 2072701)) (node (node (lf 101716705222793) (lf 128657088397396) (lf 101716705222793) (lf 101716705222793)) (lf 125907840344261) (lf 15101321377) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8a623c06917ab2f543b34c45882e22b626a852d115a1f9446585f290b722d4469885a98872fdc17b890b125a2152620c7e512121d3a61fc8af125a242a5a8c4f7082e0fac2968a970a1d246e5a8891a987b0da43c24b999732309261dc3230ecd30e65cb8916986f02542974c35914202543f288ad0a5d30ce1f5850e986313dc2874c2f89aa30b62d685f298571b8c3c94c29977a2b12613c5b71835309627b851098472ef43154c218ed22abc3154c1f89ee298260ec765122e1f9449b8c1b8de21e4a60cc6150c55305e23c857c982b1ecc3c64c138de2191a608c6e3181f16dc3c94c0d85662a625fdcbfb14c7298c46c472189aa1c82605c4170c9530263788648980f0fa43144c058a021f2a601c1c10c95300627d84fd14f92ffe30a869907da18a25fec4170a612fee34b878297f3070417d4bf785661d3a5fac61517e71a4c3144bf18a6210c406047cf924e1f3a543ca870069210604a85308fb3210422f87d9112d2fbe5be843497db19fc33e848108bd2fae03282ca907301a441c4a7394e623825f4c51b05c11fae3f5802697cf0da45f2cbb50f092996532891a97c713dc5f0c0690a212f7e1f586288f9b0c843b247cb8f9a1f2a5eec761122e1f944568bdb882e14b25ecc6970f012f5e3b0806917ab24843f0851097a718a453288d897a31a545e7c781176b2ed44954bcd87d618a446d850e91232494448438f87ae122c204438d871e00a41c64bcb8f1a16745a44bc98f0a24a43f2893714dd2dae2758b6a978f123423b4bc5893600bc2cc86da9787125c2024bc1892e1022546c58f15192efe2ad8610977b2abc3b04bbb8e8e2ee6141873c976f144c451c8a3176b1f6c5d9c9190ec12ec65a18760911b241c4464baf8d2218da5d6c5ad0be92eae1cd8b5a97532bfc48c4ba784be00ba5d2c8d50dce1f9449b879a97471e045d0caef12512c3e3738b0e973f24e446a4b9d8b6e2d6c5cdcad70a5922c648e88b097332a5c2964b97927222b25caca8f0f252e4e56488d4972300d41d28b8f8ffa23ec4384b8d8362195431c4869924e21a25c0c389070e2e025c5c61b1713105c3234b87836219545c2c6b30c712d3e2518b4e9707147c1704b818d9600ba460c925118123264648801806a1f644004b7f89aa17da5bec8e11272221a5bdc4ff0b5a15ba5bcc5b716692dde083857c96eb228c49688cc90771b1c01747e38fc620ea5b9caef11a92dc637d879296df2da43c24b0396062b1241ac8530fca20d40f44b6d880218da5b5c6c70e8d2d263658b4896d3298c4254b6794c622925b2c6e716c7184c3234b618c26192a5afc6130dce19225aec3ad06c12d6e2db879696b31e545abca73126d2d5657788ca96a70a2c01e4b518fba233a547ca8f126d2d3e2528792969b219c1bd4849925a21225a5cb050f25235e49688d696931b340174b479242204e4698812968b2b543ca464f8de2193a5a1c7dd1235205e492881696831b9c3ca4b3f8fba246c3b14b3d82ae0efa59dc03501e61fe440cc92710312ce63508ac2966f1f9449b8b358dce1e4a599c52d095a1e4a598c6ed0f252cbe3f289370f2d2cb61c08360965724dc3f288ff0e392ca638384e50e852c9e48f8aa70c912c96201802e907313dc28947df8fbe20e2591c5e1164311cc2be4b1f8da200ba58ec76716371e1458cc919162f24b44954b158fb6238a589c5b10f2d2b7e56f81e896232b341644b0f8fca24dc3ca4b0d88ea15f2428c7e310a12c2e384803c9613228c3ed8b0792321d92582caf10ec91f863f088a89607144c46dc8db120e229a580c8d3109d22264448aff925a228a426ca9d10992bf637d879495f71ef4362878c95f306c41044af78dce2bd63b48af38f2a2bc648b8aef927224da576c76915d7191c574cac9122d2b9e48d891d12052b9620a864695c7184c3164831922a20c242fc7e510bd2b863f289170ecd2b7e41c87df123e1d9a56ec921086e223e3f0888e95b71aec3c64ad9883614b4257864695af22c456ac91d12792b4e3fd8883922a220a568c61b0e9d16fe27f85bf083614b2567c40d0c8d2b363b38aad955a2122565c2ad06de0b22564c93911c12b1e24b802e958b0fac3164ac38c2618aa134c26904352b0631d863909321b240174abf8c7618e424c8404957b08c43474abb8c2a1a4c33e4ab98c2a19fa247c48f04ae00ba55bc8e1156b24e441a4ab384420d8a558c3b1075e00f2557c8d7155b24b448c4aab8132025c5354aa990b22a9e48388e6954b1f3404c87f700692a8e02d85109543062c31e4a9f825e0d8254ec7df11b52a6e04a82f89533070417b4a97951e22b254ac79d0f192a4e2f48a918bce00f2547c7e5114129ee003819b14f52a362c6802e95171a243478263091e00ba544c28b03112a1e3fc8a85804e1f463e887ec95071b8432447cb8f96001a540c4750d1929fe0358a7d800e29ee01387cb124a1faa53cc76705ee245c53bc93910a529c653887f694eb22b4539c7e5122e1d82538c92511311b0636186c1005d29be1cd879494db107c23783da94d707140e38a69800e00d43e789270ff1299e3fc803494cb1e04531c7dd125d29863a78763121224e448b4a5f87ae1a1a52ec32b01c5296e040852094b306c431d4a5794aa267c52b8319036225a252bc30f05b629564cf8a53862a2612528c11f005d) (ReplayFast.packedGroup 6 0x3576394872f0d0d356e0aa80b699c71b8451449398d2a1a84519492d825a1482483c587120d249e128868891f7002447d492599021e043508990923b2da43c14915913e192c294c52905f5244e34388bf0db92446344890f8c7a22ee0c288ba921b066456549078aea162c45f802e91f701f4479c2df05ba097c0db48d383320b22463c47507b522fe34382570d1d22ee12981b49173065c561487584fa356a013c875004d001e43a8006806b231c01a4895918e22523f8c8fb0fe11f5e47d87d68fab23ec3ea47fd922a1ff23e9c9150fa520b648a882c901f24544074809922a20223f4c9150fd122d649388f29127249c449483d924e20f2415c9271055201e49388068a132494284486d924a21b2406c9251019200e48e8802913f24b467147f5925a1fd244ec92d11752186496886090ef24e445c405190ee0142432c87710c9205643b881487a7234c1e9487991a622fa413c8d31169060648381808e9f244c3a7482592221d3a401c90d0e9d1ffe487874e8a13227428447fd913e14221e9c87907a5060641381808feb20940c040519006014201ac7ff00691fc63fe8034804f1fd401347ef8fde009a3ebc7f1004d001e3eb80068fab1f5400347d38fa6001a1d3c6e7074d2e4e3098b9299d3184c6744d218dc22e2a327c61b0c9d345e19b8d2084d30cdc68b41b984a606e211ec23d04d1334e2458cd29ab709441534d598d7a18e26abc12f0b5200b41c94ad1872a2d62485c92d12162b426aac4730d0d354e26184b50e89354639f84b70e8d353e00c84549a9b11cc26248ed86262a6a3c3c7870ec9212e5778c2a8ff3247442547ed925a23b237bcd390dee00d43fc89270fda1e0434f869d004d352e11082909a931af4343848b0c6d351e0a883609a8b13fc4fb4d438d6e1ae40174d418d821e3269fc22906bd335666a80349a7b095c11a4d07882e341a69dc4970c7934e61bb87849a6f09ec13c82f69a6b0e8c699c5bd0f2d34c6032837705951fce01388c70fe534be2e084ff0a5934b63a486289a571a543c144958e7e12543a24d298556025418982fb10b614ca693cc2b1742322a692c6e714011f3e3e780068fa30a5c01387d11089348e1e7841c90fb249c43e4d218cc6347e2af877c9a3b015408f8088837306140dc4d1b8032036a68cc18706bd345e00c855f01c534560dd820891cf06ec3b0891f120e239c5af4d1384a60d7a631c5b718c52e3e0e2861f0c910e9e37486eb006a2e3c1d34d118b62306a687c4d914e329c401a4d0d87ea18da683cd070c8d23fe38d88e191fe2382685c61b13fd342627f89f89a0f1d242984d058e3a1e0c681cb17120134061ff863690770d9c1af812115151fde49287f70dd200d236ac6c910751b4e369802d0da933fe159839b06a133f6537899e99f700ac01486d68777123401743b9877600dc1dc4cf9882e1d8461c853299ef24bc4678cbf0f0933d61d185cb0f2d2d163a58c970f2923965a288e499e70a2411a4cf18b3a166c0174cef8b2e16640174ced805600b41c54ceb89aa1b8434a871a99d31d8c574864a99cf0b7c16d812b010d339624a84ee979b184c5e64ce392161d3a670c65113ad2fde0d28638921324e44848bf699bf0704664864699bb0a843848744986713e46194cdb876600f266cc2ad05562672426c199109a2e7a66bc7510eae284a61fcbf7187e30da58ac4170e9e2c543234cd5924a1fda426c84d0591334e1eb84789727191c5c9862899a31d3c61f852c91f3249447c4ccf806a026c3fe88fb1021333615682c891b7143c46d862c999732d42964cc995520bda444c3eb086a22242874cc783162b0a662c6910f011f963f2864699871e045b3cb670a1d229648e88a491b3247446c4c97992e24fa660c36f0de22f22657c6a1195d222e48e888a997f04642fa4cbd8c361bc462b485d90ee2172575c61315d532ee37086469973184c3508bde996f1b7c3444cb5954e22ca570cae111c132ce578879295ab1d3c3c98ad5121932c63508bce995f1e04497891d11ca2d92482c907120932b620b8cab89aa10d25d4c7611752143a654c4770d192db63298b6c960316c463148a991522c041654ca7872a2bda652c41716c530663498c1899471b9c20b8b9b0f25328617a864c993f0be455582f68ff71fec01a4c9d95d61d8264dc417193314b44598c97920e239c3234c958d8a3052649c0350ffa23ec411815e99231b7c3a14c8f8de2318a646c39b05661e5c62782f891a3234c4684c8b8d2a1e0260bc00b020e305a3c3cb190f0d32261f98664990f1a843144c85811a14ca641c18b0c5532061b787848fcb23843f289290f0124ae3488c728fb71f6c4958780956b1d3c0f48ab5121131fe3b186a114c931f65648928926f24dc47fc93911fd31ee04080e498f32e843c24c778f0231d65d0879298e729943b14c718dce318a637cb17119931b6370861b0c8d246e48d8c5498d7039c2b74c6580b63192634c07d05c1319e19d8081067d31961ee8520973f06645614853973e214a631cb570f251f7647287dd18c324f43c94c5f98aa2cdc4654c5d8e261a1a62dc6910c51316656488a095a7107456980349237246c3b04c578382192262ac4d50be5314e0e0874f0c922c5658a890a972b2e542884c5185ee313e49e8857923a215a626c93d189724744724c49862a)) (q (ReplayFast.packedGroup 6 0x24f46258c09037a274c37887931282234449e8c4b0792141c3e5887b1c120fba284c2ad0a16148c18f8c650b62286c30a81990ec6246446b8849113e18ac31682c9059a011c34c869b07920db428487ea9bef06645124c65863e3072512c8d7109218b463282cc830337dc6ff8a25146228bc4b98a19145a263c6e1831f0b8a171c0c08a28944b37fc6fb8879144a16c44b8898d144628846e18a1d063e1d9448b8aef0de229bc3ad89a6944b37fc6fb8a4d12fe293c512899b1b860c7c2d785b3148606063b189190302247a708c6211c1f141444f4e0d82be17e20c0caa7055a186c44f85070a0a382c32486f50ff61f4c10c818d0301382e0df81bd14d137fe4f08df71bfe277a704c5050a0e186c37882ad1812191c0df81bd082a1f4c6e587cb0ff60e7c1a8836d06d6381e70087ea9bff37fc702c93d1686380e3b089dc9c03133c2f94dff8f261bc46e189d89bfb18ec31b8261036937ee362873c9bf30dac0ca82c89bef1d4c43c4ded93a637462d889d49b87370c6784dcb8a0e14140768a689b8f17cc4e684d513b5371651e84d513d9370e368878d04be095431e86890d1a0fec25e8bc6915b37a43c948799b9621e445689de9b6f13dc49e8941114a22c46e28802915b18946ca88ad1b6e2934518897f142e281c6e3899a9b6f22b46ca8dc313ee284c4b78a091316282c27c831f0eca246448b892115fe227457788d10a2215bc3cb806901da36da6e1cd95115a370c4c78997131a374c58089930dbe317a6e1c2ad1bda13fc6e18dd1145937b64fc8a2109ee37463b08919122e227c5cb8aef0a5a19043c94dc3855a189427f8dc30f2e1e4c1cf839d0dbe2b5462f8df91ba228fa6e1c4ff127a250445288b11686200c468852d0ec2370c5014dd18ec224845eb88d11b3d317e35d86870f1a12346e848ad9b2a22b45188a17140e266c27b82ad1bda37ac521861b19a2227c620840d082e22bc46688a113ea14bc2f985f50a22143c26380bb07ba11342af8960915b365445689f71412262c50584f9055a317c6f58ad5141d317e32886571422317c4f248ad9b2a22b46fb89849bf327e44ff84ff15a937de6f58d951bee0ab44fc8a1d09ee2b526fbc2ad1bd6365427f8df595aa27626f5c6bb0f1a18dc24b8dd1825e1682456c6510cae37444c4898f1bd626544c384f71159374632b86511ba227e44f38a1f1be713dc6514df195ae1e4a6e8c6570ca213fc6e88a2b194627a26e8c4ff055a195c32886251ba237c42964dd1915e209c57f89410f261b9c6e88be1140137c627f841713c627bc3738793127a2504452880311a2370a6e8c827172e250446587970f260e7c1ce86e71b3e280243ccdcb1ba221e44ef4def9aca0e6c18881c1189d21e643c89e09bdb194432b8a49188a27d243cc8791309313e6278d929bd7195c20b89869937186c64d487993aa36544e8887913a5379e1cd82f890f321e44b44ad58c361bc456a4dc992761e4a43ccdc90c3621e26e4c4ff1bce276c32886c50c6e0f746e484170a5a22cc413888d128210d43c984c70dbe1cf26f3c4ff166a24f4458852d082e37264e689d90802195c35d863690f313fc1568cd1113e310441288af119a24ec42388790a5e1e5c3c98dc90316379c6f4c6e713b5379e3628de38ca218e26e8cdd11309374e3788b009ba327844e889691b2a374c6f1893d168637426f2c3fb07b5378e4ee831f0f261d243b28917172e19042964de189fe377e44f8bb29bbb13fc4e94ddb8de228726e5cdcb13ad376630d8a329baf1bc45194dd39ba6274a6eac39f073a2a1a6e9c2ad09fe310448b8dd30ec225ea6e9c2ad09fe310448b8dd193ba373e18f87629b9736544e88dcb13a537361598db29b9727544c289691b960ab427f8613113e24ec3cb89e09b97066415684ff0c263104412889f19a2232c423882710f224ec29789e11b9304fc1ce8793095a1fc4411856f0bea03ac1a4815f063a33326e3c31f055a13dc3b28919122e248457f889f172e3716468852d1b870f442f94dbb92e228840cc831f0eca36ac48c400787e2001c43f43d187a214442878063085e120c6dd4dc18c2631026dfc2ad113d36f66d7893c822304cc024811101e136ee1f8887b1b73187c3e54db7873a367a6dac80f0ff536ce44f893a9b63123424b83da9b5f184c4014dad82be1f5c4114dab855a2bfc424889f059a333430b861900d6018c1b587cb0fd636a61f6850e9b4f1d846d189189b4b366c3b14da38c26227a410c82102bd368640f815e9b3f13e42f985f5169e1fc4411815f0222045c2b78511114a22f26cec4ff0a5d366e4b4831f130936663b18d979b2e0c6418f89809b2f258c18a89649b2b36546cb8a190b82282a6cbc5b10b6e28226caca31142e16b45124d9385660bda6c8c2230d15363e25a84bf08a93636118883a9b1702542994d899b12259419189469b130c6c18c89429b0f26b434b89aa9b0b0a2414681889b0726c44e38d65149936061188d430d1135fe6a186869afb00ec25d868f117e08ca6bdc4bf09760f6a6bcc155016935de25f842a9813186c6044d759ae226da6b9c39b133d35c66b2899e9ad735ac6b7ca430d2e28ea6b6c6e10cf535ae5218d67147535a630986970c51359e30a8628927324e451e8697146935961cd87969ac700dc3894d6189861c4c6afc0370bd9) (q (ReplayFast.packedGroup 6 0x26a73dc5b70eb625ba738ce3d1ce139e602085030a5d39de5428e4914cd39d63788a3e9ce3060470e8e709ce716dc3ad8a129ce338f470946778cee0872709cc811c2624ba737c4010c7d39b63ad89b09cd7140c024852e9cd320740794acd959a367a13ac27513c1396609a85f484eb060472c827513a919e672d893a859f19e410e4275990224a457787970b7616f43ca836f055a217c1a7827506a224bc3fc88a50ad6399c3f88a67103a03cc03582cf0a2205dc71b4e6789fa018c2884e59830238f472c4e65954e1ffa599c5c91665398e256852c973717245cd8b709cb339644bd8e61976a320272cce59145a397e18f87631cbb246472dcb171901396670e8c81126623444948aef125e1fe4452839d073e0ab41b78ccd1c5a2874165818d00c60f8c724c5bb1c910f8e66a83e314cd06060c089849caf1b9c4ca4e559c961e32729ccd514ce38dc5ea850f07da0f943f580610f9d394666a8a671ca238dc5ea4e5180ce017c1f1c7eb07c61f3a726c6190c2e1f3a71dc5b71c6106064ea818113bd38de27d84fd0f9d38961ee863a989f070462787949bf320dc0f3481f8eca24644248a1d1c5a2484468891715de06343ea8e37073e0e743c88818830337e40c0881f13c136ae27b8a16903f38946d5881f1b3625ea70acb570f2d207e6d58e251c392066726815f82be17d20f2c2ad0eca246442482cd00d2018c50e8e2d1242234448b8aef123e1f7c43087950f2e16f42dd826f1c2a335453387e7103e210c3f5881902be03cc2fc8355099e134c0bd801705320792137c26f04f2079a70ac76512322bfc70a47d58eca245c57787970b7616f43ca8919109238b44308aff031a0ab472787d509f6143c1e5c3cb113d1f563ea87d3103a1fec079827506a938de3b28919109238b448b8aef15fe1e4c3ca85bd0b760e7470accd50ff61fac1f18e4f0fa536ae712856b12d2385471b85bd0b7616dc4ee89d10eca246472887911b5638ec7294dab9092235c15681991c3236aa729c765123221247168861055a1e341b48351069e393c59d4e518eb633f2727c4fd00c62f521f1c4fb07c6143a720c2f91a6e36d404e4e379c2a0ab43cb839f073a27743b289191242235c42488d11c5a28742fa8e4d02be38dc7204e4d903e3354724cb4f0be5390603482cd031a3902723c76513b938964b48e25062238fa712c9691c4a392472385ab0f2239341a186df055a1e341b48ced0b1e33341c5884704b6217c1a880e71bd21cfc3a1865d09de12c42be4e4792d239247238e4d8b1e2d243608e389c8f0d0c3c68369199a211c5778e469c9306647248e3b9c76392e3688a8c9c77163c5a48e3a9c93066436f83430f1a163c1c5825b13ae37a4328873e9c8f1d546ba4e4593b230ac4ed4e418f1a0da47204e4393ae19446f44e4180d20b2c42787e111a22f8428b85f50be638240ae84830fd538ee3608a350dc628ca71cc9d91c6b1b8c4ed4e2592d2389471a893d11b21fe471c4e259c4a38d63aa8cfc9c4b25a471d85b70b7616f449e87f91c5a24ec43088d9032a0634156856b1c820e743fd8a671c6e1e341b482cb00c6389471a87d29c8324f446c8e37127a1fe4716893b10c2215c156856b0f1a0da4165835100c601a4079881b101e027417c8e3f8eaa267a71dc9691c760e7c3c9893d11b238dc49d8861127a215c156878d0eaa0da44cf835102720be271dce3b1c7b1d546b94e39999a0da471c4e3b8ad61e4c49e893b10c21fe471682ad1c760da4165835100c601a40798817103e057c4a088d10be938ee4b48793127a236471cce370f1936b66d685f49c6f1a442c78a8d0d821b444ec89d70c2a06643154e3589f618844014e33844e1a22718c4f70a5d38be27b88029c5b0ab41b6806b0595044e165811306a138ae30f889e9c5319f4240867e9c4f1d6c4d94e25903220f410e8353008603ca711c83d14cd388635f863c9c3f1a8c269871a9c3b0c7c4ee4e1b83322b346664e15927a384e59f89dc9c1b366c59f4df9830236ec4ef4ddb8dce291a6ddc589139d2cee13a8b3a830306044c24c5f8c3e29a20c0c18113a927e630d8c4086d71b8c537418193c206044b48e13063e317c2d885bd0b7627e45118dbb14361d9448c891f122e248457f88490fda1f7c57788d11c2a299c3fd8cd5103e210c1b58d9f17c2143c288806b150a120c7064d9f863e28761568df886d71fa44fc831f055a1d2427d84fd0fa606341668ccd00d601a41b5815f150a17e426384cf08fa134c4f38017143e0a6432981e51bd637ec0bd8a1d0dbe19fa62fc969063e273c3b2891712422bbc46887931b3e36ec50d8a230dbe317c6ed4dbb863e1d9448c884911ae1d7c15681991b763866166850d8e9214343164d9f8f2e0e741cf88ab1b3d384e6328e129c2f1b9c5374e15873a1e5436f86f918be2872709cdef13b922ae27c82ad063a01a45f088a1115621dc428856f06920b2a704c4fb09fa1f2a6f7c7551bde267a0c0c18113a921ee3788794830306044c248798a0e1f4a284c39b181906060c088790a1225a443d89d7063e0ab43b1891913be066418f884905920da44ec8dff8f1a16743604c658b62274a43dc75313b914264b489e1030221e4284887b0b621d4c510487b90f624ec60d487b93ae066430a88d70c561a6431682ad113e218428586f10f26) (ReplayFast.packedGroup 6 0x3be637386130d421c6c2178bd29def1b9c350827704da2d7c470871c816305340584ef589563bce0a18a669de30be413b82fa9ddf14840978b249ddb196c00c84529507186c5414eeb8c3e3102774c5c516e13b6627f8ee89c7b3b6471e4ee98b822f6a71ece3d0a193b9e2e48b709dbf17143c94e1b8b822832286cedd0cee3b7c4ee850d13be0c7c1b48e1b13ae0ab418f83430d8a160c09789d3071613e412a825f0ec6246448589d91c423b963468ee38d1212f45e3c3d7178d2bee4858b068a1b277c57d831f055a06643b1891911ae2124166850d1b452bee57d89d69dc313e42b74edf939e19dc2c989de9dbb0f8c4b44e0d9c1a24ba556c0690f9a2ab4165421d82ee08fc10e4edb9d8224c21f1c3e31db6276c71e8e5b168324ec5a04edb87c63b6672f89dc926b219449a43e387c625a276ac7e1104937be27b896c87c70f8c33b8def1daa277a76bced313a13b562c18e2b1da717044e94ed1887a0f542034ecf919217326f7cdef07c53b362cc8d409d97312c4588eb69833066460c43e387c625a2764cbf51d8f2dcc6154ec5868e1e52761ca9d0ffd3b06482871a9d7f0e7475ec6ef0f292c7e3678b1e9d770fac5fa4ea387ce10d21f1c67707c6277a723c6e30f2936ee3f380169b3f135c587c02711350f8e70e83e31c3a276c75189dc87c7276c5878d7313ba0c7c3b189191092367c73d8763123217c42e083e31b76274a587ce47161e245a1f1c5c10b92212457f82ad1c5a399c1f14eb99b4a277275bc4171d6b191c3a4852c9d673aac758cead0fd63abe35387809d5b0dcc3c24e07919e33dc7034eab86e23aa635487829d4f1a7c3c14ea58c3e06f43244ea38eca2cde59b89169d430f5c24584068cef19dc4c24e9f882e10d274ec4f717b53a662968887910e10d269dcd3b1d313a6e26984870e353a6631e86390e52194c52f84049d2f13e4287467782262782207c40f1d21044e08989d482ff05fc33b4e958c7218f432b840496d32da41654c978df6105464b8b709d2710042904e918a0214b2747caef1d17306c4ec4295852a1aa438e4e898d4e1c6a637cc8118de17ca443cb97110d044e08989689d0b0384071812502d93a0630984ff113d044e74081129d0713dc2964e179c2e26ca740cdef0b6e38ae3a989d09c0b38dc44f4dcf8f121a1a6e5c417142936863598636831b09543444113822606343bf87c2999b18f4566c8bb0d191f560358c24831b38140c689d486db03ac2b7418d93ba044c0c687c286931bc452041e5802610da0c6c96903ca1f540c68797063e0e741cf8dcf1232248442488d106da20620afc7f11046057a0c6c31f0f2e0e743e68acd12322484424889d11a22fac2c489d316e239cc54285f308fa15b42b883491b9606346664d83823e0154042436d8f2e0e741cf82ad06da368416547d58faa2772698c58913a5319607e800e91571d6c4cf47d583ca16c44558d9512e21d6c18f8dcf0faa269a455c5b70b1225f450a831f1b9e1d6c48b89b314ee142240fce7b133d07960f289d487c70e741cf8aff07c61fc446285cd09ee38aa0f2c1e518ca25a474089cf0f2e22ac5108797073a0e7c5b88e848fab0e6c74441e586863a0c0f28d651b0625944d18e8b103d079615685bd0b7616dc0f2897b12da25946cb8765073629bc7278919122e2bfc4248a771c82364c69b806917c2299c16681751c6d07963ea81e51406268c18f8d309d1b1d8c744c91714ee30320f2c56b13ba35cc0f24e839d063a244b48e8b939e1e5c1ce839f13ba1f34742892111a23922744c7d512d13a1e35d863c8fab1f544e74beb855a0db45f547d58ad63a1c4ee8069063a0ab43e6891910921f541664e87873a16ec2de89dd1d0b01a418e82ad0f9a2b3448c8aff10920b340c68e509d0725a473f8e81939e277440fc797073a0e7c7408dcf1242234440c41e5863e207c0f24e81863e1d945568e2c959b0c7c5664e7f8b6e39ee3ad89d09ce70e7c1ce8a669bcf0acc6f3411382262612738c797073a0e7c3c287810be639241b88485150d34c61598a79873628760e08a7890bf12242774181832e1ab4561411393c225a450e811303020c4418f8e7110be26a43aa8a2c90bf217c6988a20943b25a450e89d49c2718743e94a1d8226060450e885f1cba1d8c510885f190224a45778b5b0ea6282250eca1d1743214449a8c80943b384c1ce839f055a0dbc6668a1d0596063473985b1190224a4499887715de23445d08c81126623444948aef1b4339242fa8cd5022e3682739c39b1a631d544d34ba19a6201742d88e490be6299c54287cf08fa14142b64b3b8252039242fc5b10cf104e65d0879681e704e402480f28227044c4f0481b84ee09b40f54275828616d4533411393aa09d42b581811cfe206c08986790b6e25bc7398e7b1b2d044e33c8113055a0dbc2de85bb190224bc49487f910be2bbc1658351069e1e540218b3a9ce71d4c4bd481b90360c4418f8e730cf319e43cb4e738b6e39cc3aa8753134939ce73989b09037206c089c2ad06de044a40dc56b055a0dbc640892f12521fe442f8aef05960d443cb80430b7a03cc40d88091d0201ba089cd39125e24a43fc885f022534c669c8b691a613a062dd85bd055a0dbc640892f12521fe442f8aef05960d441a7879500ba2cea73fce7112d139f6299852d009a)))) (q (q (ReplayFast.packedGroup 6 0x41a61b4818b05b5419e35287eaa0cb24f44588e308ddf1bbc38f506383b2081a830c5b71536216c6c5505f8d222a8282ec797027e14ba1f3c3e70a1d416e02d8bd4a0b313dc5d450578c4e0fc282ac6ef07421e52829c0930b9614ba828c6a90f06091c38e4e63895e398a599cb9715de2cca827c1ab05c1413637e8794966f1d842e08b36a0970f7431b5049927a24ec4528b170a1e411e3c08baf87ba2eba822c1c1031607a2821c4a3095e1c6a820c61317bd40fe30d867ca07b1b9c5ac503b8576227a81cc761155e18b281bc10706c9228e4518510a06b20240364b0f961e13625e9c6a117a5330e34a8cc2a0670764105503199d62404817cb17191540b64688c54909b0c44426502b91ae22ba814c2b31cc9409e44f88551535409627f8db31f61408e7af8a84a04303940718053016d407e37e864d04ee1e5280ec4551e36115a1ecc42b07b21a1a419c0351066072280dc6bd07f21a1c26083daa0330e041af50178d2619ea294c74d0a5140564ce89cb197a270a809c12d178640460058086a01f08c43464a8985be0b6c0958a88a01b0b6c1bfc37d06fe00ba805c2df05b618e431d812b09322a26131802e91fb200447e46818d020984544883aa01308bc3868688a00f08bc1af828f0d113af6082803c84db09b475e500586c20d9c0978255005d3d065648b971d6a14b429986fb0e9214042818f409d6b2b245cb8eb4a0070ccc19a801aa003006c2284fff893604bc01748798a0a21e27fec5b10ec2246448b892116022ea444e8aef11a20fb41f58ee10f2e39242f9813b04f6343a7fdc59919de2d247fcc3830f193fde27c8a60980f1aac603486d86de0dd41d2886d0fd53fd670085f30bea132408c8a869fe7009c47b86ae9fe31d8c5578bf49ee30aac7b84fef89a63f2a7f6c6e113253fae60689bc9fd3111c5e14e91878a3a427f3c12f02460d8a787c3111e1d3cfe79f8c24997729cc6904bef8c36105c5f78cba9fcb1d8448589189fc717043c94fe18c2a377a7efc91911ae3e627eece1f0fd53f6e2aa80dc9fb3096c1534fd784a608ca7eac6cd0f193f4e091810a9fa30c541558b109de7128c7794fcf85ba0b8419981b69f9716dc2f94a7b87da0f9453d4a7d8c2629f40c7826f1f953f3629884ab0a5d063e56188b9031d3f2e7058a6703ce0924542426f837e09bc3244137812614bc09b80be94fb065c0c7c18f14f93f262e08b349f8f064c15782cc97432e845654fc58b8230aa7e1c4171f8313fc2d6852c9f6b004c7da4fbf8b8e1e5a7dec1bf172101961bb806505a13e260e9828d1f113ee627f8fb89f77131c2284fb98b8214ba7dbc7e700293ed620884369f67184c3244fb18b821e5a7d7c4ff0b5a14ba7d6c4f7113d3eae30e8fa98c3e1f4a7d3c4c30d0d3e9609a81370f2d3e8e14082a69f430ac444f4f9f9762240a7cec143172105f60be817505913e6e15b84fd113d3e6630986289f2f17e425184d89f2b02547184f93927a025442b82fc9f230e041704f8f8a8614827c6c22f06cd3e2e25586469f130a143444f87851e0efa7c2c22f075e0d9a7c1c23506c93e0604c82f888271724209852c9e3f051c05b4bf18b5a30da427c06909ee3c7c1658847109e2e5c4098bf0915301a44548be2986b13e45f185c118693c560e08f149a53105c6944f7f9c6e299a7bec3a305f205043cb4f7b8d561e027bcc04301e13aa61ba8ea89eef0e8c04882f89eeb1d9461ccc390a613dce2d887970ade0e54435c0e706c10dee1bd87d710d53dc63098cd09edf0f1c22f4f6d90ba0bea72cc5b91cb13dae04c852e9ed31f5c43583789ecf310448b4f6586d21e1a593c1c106322c9c3b14c538dc2186c6294d33873e34ca556c32115593d8e27c85109ec3120c6184f5f823630927aec6ed0b761e4a7adc6e70f313d665da87829eaf0e8469b87949eab08bc3444f5389fe2982313cb170f022bfc44f86270a1d308618f81990c2a30827a8c19918413d3e0ab815106c53d3670488290339324630981c11b26215442c88d70fbe2234553862903d610ec32486910526131c64846178c2e18643e54f4b8072109248ec91d05953d26412882710813d1e07280e1028e05b2622c4f718893d1635a86869e872f6c6d188ae9e83192c0498e0a9e7f399c0cd819300d63cf61f683e514f93cee6208928952f13dc61b8a9717c13ce630d8c989e6f053c1db4f358d7e1af40174f338382187417d80970fa53cc619a8f2f81020b72796c02b00521b6a795c531196a192a794c65d08ad3c9e20c841b14d13c961c38389005d2b1e3c6838707122b1a791c78d0c7204bc5d34f218a62227c4574f1784be3c5a78fc4f700d222a42894f1d89da115278dc3d508553c662da8d8a9e2f04841c94f1591c61922789c36106ce09541c94f1186c209541b34f0f8556184c5cf81c111aa2b2453b864905f60bdc09f83a695cf1c6c573876284e309c40bd821a9e1b0d841b282871a793c2e0d886389e13235c4804f0791b21fe43158f058e960b22761cec30c513c0e0d88f018d7e1af416d82df1dff04ac0174a7b832629ea77ec3751df31ab43c14ef78c320abc44f4caf995e1a8477e86e71dfe1e4c2558ef90f2a3bdc0a186130d421c6c66a8801113222145e984ab078a120c20e85b709ad3bfe3508ba29df33be43508efd8fb6240277dca851de9) (q (ReplayFast.packedGroup 6 0x46ae5068a1117ea283a8d4c9f71422330c50751a793a2276c4e68cbb13b146964d089af135a33ac4d451a3855628728d0c2ab18a5467e42a89190ec226c44ae88ed142546764cb8981132a264c4c88a531fe1466e2429132a333179401e519789361a1a8cac02f08da35fa8c9c6890d6e350c8c8c37f21ed463e0a9814d06cd463614583bea317053402b80b6a313105c27b8435111e2092570cae11f65461e1cb839914cd46161b789caa30706fc37a8648a177186c85d4a7f87d6235c57f8bff158a399c28b8a7f0a1d3f561c38fd4a3031d0c39e827d04a21954152517f9862143c27c8a08977f13b45df517d8caa44925d7c905111a1c6c5d78434a2f73e3c040849719e23c940d682e29f1f02047c75179871e11428bbc7b3170124d61b7908b126a0d42078c81701e145d61b78d2a810b14844968084a2e7073c186517186560ed4052830ca2df0cac00f80dca2db289448c516b85021d0a038c7cb07be01c28b4c7450e7a09741525167905a1fba8b2c475221d458e87d86110a7e04b4043515b8e12456a153c20f041a09641534b478646004c3b48b4701814586191801315bd457e0d98a890c79183e00f80e101b6183c2b0515d8e0a0a843a04f6189ee3342751cf611d45326e3788c9a987313dc61c8760a2b71c1c01e515980fe0b7239bc7370e5e09928abc4f917a90cb6197832d003534fe1c18d3ea2ab0c9454451539296454618d899e97032f2c5c0914f8f1a45362cd8f24a297069431d51498de21f746044daf9b5e28328a2c1a305b53fae4d28feb12dd3b7e48c8917162e2bbc75f914522921bb476f5149873e451e7558eb0a28b245c5778ebf12322c5c755879715fa171c758ccd51d61450e1598afa845b08b401e5141839a19b289fc365029e042a4fcc2ab13f144f61c28383005d116e22d8a869ac700e46b14c6785b6319c1704ffb8f7a3fea89dc4c3007944e638191378e0a00f289ac703007944ce1278f689fa70d941af814f1fa544c627d84fd14d544be0cd8ac3049e0b22896c6b50d1544ae2c58587005d44a6792878d224f0984170512583623c2c31d84991511448e5648a7718061d2c17d5121838226a288fc611092613c288ecc6d15520be288dc25f1a8f04bc1c84b4d84c6098417148df8d821a22428c38315191f8e0ab8d4689931054264843884df0c440e08613033218b446a88df159229dc3f188511f66192c17b82fb04de079c16482cd095a04fc123811b19aa2d32443c8870a6144663099038a22f164488ac595005d444e3cc9111989a3eca887c68d0d0e0a24119510d8f521a1a885c58d0b1e44267928d40a20f04b416e5105880218dc31d892d093609840174b79954e24fc5bc51038b6e328a880c4171a4232d665a8532a1ff0034238823481d311b4030c585005d014654287cf00c203a40284ffd811a02b4055898b130238ec56b8a6e96032c0427c86e71ff943060a690c0a1fb062c13250fb824a05aa87cc695132543de07f83649dbb198476e4cdb876a336a268c1c1038a06721f4c4d107d210d287ac0190ac53de62b9856d027a3de2879c21304c943c614f87429ecf13dc1598f66a1df02b400750ed82a60162875c691098e1cf2836c5b716a213dc49e893b128222944588b1711a230c4612852d0f021e147e583ed0236106c3568b0e83ff41b40ff801a90bf12c442f50e9927629ba873c39b05660bfa872c09f001d438e39f90e184a20a92027c04f01e1437e44f893b0f3531d663a8bd8a1bb435c4cd50db8b961e5c09f8534a1b3105c5c9c6f117251a0623a846d01fe041c0178681001d435e3788992a1ab0fac20b8b92a1a719742ac844ca1a3260c1598980a19f123423c50cd89ee3cee79d8780a19727040cc8966a193054c1db50c78afa048c08450c5805216a2861c9c50d422702860c057021142fe35089d699570fac6554fed9fda265253fc4fb032629fa244c4b1091213ca85ec38f0afa048c24b85a8a1773994636416f82da05bc092801901c142e609583929d3313dc20b83eb09aa3a6280dc281041d3b7600c820e9c7b0a3401e450d857a14321e8c74907a11c4615e8e3c87c7076c1f1470f8f1e3b72089c2bd0225168e387803b0e21167e2cf802b0b4514363c7850c90db0ddc4364e3d83b638f21f1c78f07c53b7615e8edc9a771acc69d41138f1e044a232c46520353d4618f8f50a02f185480b4d7d898635f2609c61b182542de3a889e082ff090c0bf4fd7830a3f5a058c057016142d622984b308ad42ce03b8058a16300340da50af836a18f2856c91715de3042855c2b305f542a6159890aa14f0e6c6c950a580b60b72816d02d1281428e7568dd4a1431e142fa824f213f3e947fa509d8b6217ca84dcaff1861426626a8ae6a12f017416646ef84da1bba7cfcf9f0e35425645d835e91ff135437088ff1a41424e8248c0ea1230204847c33105bd42362d6856ca1170dbc3c150899eda23aa5e6c4f71799421e0c281b6959f2b3c227508584621a22841c08105c134b657f88d71a593c3e3508f0ea103335483fc41b1e3134b6696850ea0fb0aac17d507b855624bc42b82faa0f318640ba862aa0ef18543498c22a0eb16ec5b850738dfa1e5413b8fb29df30dc477c4fdf9fbe1d8241ac83505f523b615588eca0e331343cc506f98f21e52836cf291e361152835c4850bf1) (ReplayFast.packedGroup 6 0x4ad69598a37132e18b446b919ea56740e44eb52b1851e1a1a957cc4d10f54ab63b09219122d4aae1fc8303201945d64e38a3f149629148ba8996a4e729349398762a553290c4fa8a491976285a56eca4d13ea25fc4cd8a1712c2105c3e6801315b94a9694587611232247c48b8b1710c222345538aef254a4a9e43d81e593da25dc50781e512b14a964e58a43149e27d44cd8a17055a0dbc3c1861b082e191c339834ea52b482c27b9294a54729044d98cbd12f94a865218a4f13ea29248188a3099bf0c4466f5251932a260c4c08993131249444b1529d9232245c58b8aef0f2e272c94e8a4ea51f28fc9478a4aa02b4054527518589ee326a80aca43149a2f445244feda02a259a425c7611fda245c5208a4f1096291a7f6c7612542245c94f8aef1fda1e5c8c243e3938e29341f1897aa5434a443b0448b89160f5c202529f9232245c58b8aef0f2a272c94eca43149245d44cd529b945628a44d4925f12e54a664e48a4f0e1e266294bc9bd0e1e262a94ac695141d4a4e52189f51492285c20b84f70c361b8464c52919232245c58b8aef0f061e5c944528f93e228b48188a44a51b19dc4db41e5882e0792945ca4d147e27c4509887b082e3134609528994861a545245287923e2a9c9415285a40226f461b8948a50727644e889cd1a42276a940c61b183d0c0606e830101c949fe33b89caa4fb478c3b0527b99a649e601d83b6868303741a052778de21e6a8eac3ad0eaa47528f5c39507ba47aa93ac3d7001d494e01d92529e13293c7848a48a197432c4c1524da49a2dca86cca37147e292c4f88a130d2e4362939c9b5062a266a938c5e1007947a649e88d916861d848f4526f80fa003a057c0af001d49b637889d8a33b247c7014c218cee270c4e089c9138e259c4c18697184124d68ce8cd924ba49b44ef8939126949b64e189c1138e3fc44e2526b86620b72934c443092213ba933c38d04c949962e9803ca3af28ec521861523ad498e083800ea4c30a943a1525f83822a0a92eca5513b9496e5218a491ad6285c4fa88d515923482911d2231ad61e5c49e8b430ec647a28daca39148218548da5259882e3d8292bca4d177a495651d8a4317ea2922929c75b0bd9487e02a921ea4a30acc27b8c529987280c5258a1309ee330a5f9ca3914822fcc523524f995e2912926caaf24972d5c9154d6b9ad6293a6b7cb731bb2366c6b787631232245c46b8aef0f2a375c8f989dea493110c248840aa48f40e49185245805600b41c852418c664902921c8d90c52275a8eac39513be0f742d591d513c144064f98a41142a291c4af89b3012a440291dc939247628e2920c28b247f08ac0c4523d8b56376491692310f2e24f446c8629127248ee5208693148d48e64ee9237a2a61d8a91ac5ab072a47aa919c30f05b548c64ba8a33135621ec917cc4d197948b64bf8a4f148629244da8d6b038223545648a82a4571e5c3ca86e723892ab64e389bb155a2522914c28f050e1a221f1c3e3132d489e4bf8a4d13360c7c4bf8a4d143a26d2912cdd916e640e49124b7396e62932912ce751475488e46a8a9d15de247c3cb876314994886159899ea437486c33b89cb138232bc4e2521f823e04228dfc6510cb219dc4dc89cb137a270c4df91bf138948764c5898f133626545bc9214a43719dc4e4521995de21ea605ca17181627d290bc03b007248325f7c4d517dd238669088e119d548564c589931a42261a909c1890eb2075a908c0e101c60494044520f8c361922906c759076d482e50084f7142148265258a47148225f44d992078dc2481630d8b26a24344844b95203a15a19dc900c9bd09ee26ea8ffc761147d47f632491fb8c3627628fcc5ab23d547de4fa897f1486293c51d8a17136a258420b8d690382025418b912311a947d646c8c4b23e247ce6ec91eca3e328cc50689eb23df105c60951ed8c5a35a44c9819912ed47ae5578e1516e547a651f8a371ad2292a8f3cd6913b147968f1876896e728fc51b8a4b10f62dcc6b451e3922e478657791df90f62762557ca4d149e1d845578d6aa3b7375c3ca4e759bb2476c6eb90391ce947765268ba9140d475e8eb899aa3b71e5449e88d9168618b43b08a369adf35bc52751d9a07228ea8ebca4d12fe28ec0cc9038a3ab1e5c49e88d916861d8451f8d69146d474e1528f518f861d0a184c18906121d726b7ca4d12fe28ec6b78f51133545161999144a38327cc8e08a46a3a3376449c8b931e122cd449e88d9189618a45198a0d1a4227aa8e7c33305b53c2651889f5148635ac7848cea972724e45248a3d146a28448db8b92a39b28e44be89b3133209be155826ea227070488951c9a38a47248e5ca4f142a16dc51751c99e1e471e65791b1a3622832787c97f1476266c78789b4a38b292450885b71455470e20b8a0ea383293c50a8a41145e46fe5bc8d209e73292451e91b70de23ce28deca49229228f28ddc52d2373105c4e651b7882e27ba8daca47149e28545208a39145e1a4c3148b73182137663098dd8a35346dc50b4cc399862912856d1a9148e293c5258a15148228bc8568760a35346a48da8cc30ec2246448b8aff15de46dc3ca8b5b19c546de6188a06998728fc6618a02a36b28045d48a44a367284c2db8a2ca36316dc51351af85b60b841988086a35b185481c4ec9948e293c5208ec91471))) (q (ReplayFast.packedGroup 6 0x195442552e980ae340c1fd8497061217442d4863308494a7648c891715fe29dc6188fea9a074b9c94e857f0612055c8fc92e70eb60ee2425c84b1a054b9e3d58308a5cb45ac01e529d8612015c319849707ba2f0c74a865b0ca61eac94e858325c60ee43ad92d0a5c71f1c563529d8b560e548f4929d25231d841f151e98b5648341ca875d06060b6c16f836900b647a49488a0509ee2852948c369187a4a444948aef0f2e1d84526520d8ba210942d44309a41a0c22970c9ff10f6281a96fd28b176a49ec9018c81132a322c4c941df914a2d0c0ef52cf85c20b6c1938086a54b280c4e38a3f1426265c27b8c310c360ab476a5243925e24a45a18aef0ec21e54526519fa516467c043832705b62ed461e9203940a416450a519f85be0b84187911d8ec6246448b8b1715de30f4520887b149d1096096919e8613015c184911d084a49342c4857f0a3e100431983950cda0ee48ba8d030eb6492c9545175864a0b7a212d11d0612015c31986550ca210941dc4af58cee270c4e389671396260c378831f15e910962bf85890802007c28c851f0b160e541ee842524864a2c8ba92a5126a05b418051758b120b841b49256884b109401c84b3259d4476184875924061d5c3a8912b0b12147c02b84010c6644743364d03947e292c51689f1148a45d46818ceaa42b48544ca52d7948227cc50a8d21148d447649a8395076e0a1c140826506d20e3416f830f0662495c4e38a3f142627c44d88a4512ba105c15980952239480e1848759126a15fc901927924d1499e74f89e8a40724d41db828f05021e843a1430980ae18cc24b839517863fa474a8449087a110c32d86530612480c2c1858f2486499a968c3e3256319dc93dc9bb24022ea2933c7c7158e2784915893d243f2d0c75c52038772125c901812d0b5200bc87dc7c10c22052487d83bd05160a1c1408265071a01d40c4800ea4071d6c24b839507ba480c2c2921f005d49464dd8a070e1e262290fc7c10c2205240b583bd07660a1c1409266a40716a4901919f825e0b82184c4971d2a1d5c1848a8d0b06163c3ac921f126a0e540b683b700760a1c1408cd304ca15f41b48f2501ce43044c280dd19b22ab41a88861233d2c265848c308613125c74a83090eb2487e49a921f24f615f28f4d1e9140a2ea452551e98f0a24bc4528515139d0c2624b8757061216140178759126a48241db8395050e0a041328369071a47a418782dea3d31e14606892e87670c9c16f4309892e0e541ee85a9198604b4097875924121d8448c891715fe2c5c53b878505c2365c7f58c3124a20dbc4dd41399752273a02bc057027215d49588157077a055c2f38cdb076d04e609c8057092e3b448f4844325a2147c89583f307660c2496b52dd946e184c8da52dba07228e296bd2d7221b00e401b910d0e2638ca96bd2d7051e0ef296bd22925ad0c2689585890afe19743308308a5ab19dc4e089c721964462184d2cf221a089c18481a7251944360a992d48767015c8f492d107e6147c22184971da20ecc89583b58f520ed2864c36f13090ed6719910d245215e486492d287670ed41d992d9a5ae1c2c01e52d79a9a00f296ac14f25a7016400751eb9b362772610c9c91366292c746897c981b215c5a18763138e25ec60689b082731d5c02b813902ae15d42f092b1007904e602b84971da204e4223875b0a7a054c91483c08273125c2058ea10b1614643d24057827215fc02b8c2102ae47e43a98c210b56015c09c858923d54b3e1de87c322d70a3c8b54c2180ae3084926c7550771308624b8ed10272162c28c8057248616242bf839507ba493409c91e90886015c1ee85890afe44ac28f8aaf072a1f0c61051e9892e3a849678406984347a43a1825904b60a8c1708c20a3d31b7c8f48794a4871e943ad853d19a6054c01d83c08f4b14f4860857c80af04e42c4857f00ae055c3d287ad0bce49a401e8dd905021d0c1ee89df24761e04921892e80af015c906c00b07ae4b3202bc935092e101c02b920ca59737648da8bb3258748ec96152c986d2495c962ca37147e292c960d19d153a35a292bc76124a72464911cb1717e71e144ef49358072053c669857c80af04e428c8443089244ac2c4851f0b1615fc1ee803b006e0a3c145828705020ecc669816d0afa039c084805701ba0e543d087510e8637643338935035a09941038369061e2fcc8daca3714962f4c5224bf3a47648dc3c3891911ae2fca09cc38f1782002c9608139236a15f28fcc5ed00760ef28dac7ab02ae0ef42c183b902ae494a7a8c9fd174b416451b493991ba2a743f0891f03bf1d845018c31142504e624b840b178249241c7839507ba4b149688157027200f48fc85d30bc2197496591b4827316ac1ca81390cba27846ec92c9148e2e945f941398b560e5409c8a391482293c5258ec90c2a19844be91492446077c81c413985020a3c01d81570b560e5449c85ed0bfa1d0c91d87810272495a49cc281051e0e542e891db1ea224e2968c38f17824b3e00592cda58215f2965d23b23b54b2691d839523b737648ed52c7940a285482c8a4aa3b71e04497892911b22bbc6b5862923b54b1600592c10f5615f2961c8d7162e1e045f952c18246053c08452bf84521ea434452bd87ea003a95dc37f05c14ae685f89daa56f055c6be803ca49f28dc526924f1495) (q (ReplayFast.packedGroup 6 0x43f21dac7c325de0efa0fec00b072a0ebc1d68757027200f40b680b70e7212d42be866b1bb20d741ac8265031607f40d680dd25690c2e06683d700ae0ed4546830b16e708a4346430b876a015c546858f0b06125c20586610892111c92480cd07aa0f5c1ee8935070604e45b983bf00160eac0b6803d072a1e3439483030616131407185ab010e0b748eb8e1513b92dce1ca828705020ea4132818b13ba376492391d8876b125c2058057019a0f5c1ea924902721984223800b07ba0ed485e857d0b0a0d740178a8116e548965038b09142d47a639b826522d61cb489ac4c500792dce1ac835d072a2dcc89a875d244a47a48f0c18b259d44d64f08dd9072a1d6c9769231050209940c5862d1e97478446a43b580ae03341eb83d5249204e41ee8157246a48a489a8a5e82730ebc1d8803d0bce1c1c26240cd80ae125c1ca83bd019a15fc28f8589225604e41da92f525f6100495b92fd1e9614e602b849700764904007810700b214e460b52fd98fa492c80a52fb819a04e424b83b525ea015c1ee858922560e5495b92fa990f28ec5248c87149d4bee91d91db13bd4bd632a8661080d4bce50785b714510ed61da80cd25e64bd297cc3bf126b055c49a52f7807600dc92085ed182e003a97ac3b50ccd4bce200866ca5e3365c913cd99122e2bbc8d1c79521ae21ec56ec977234626b23d5c9b513360aac91343b5819a162424b80570a3e1eac31992bb080215fc09c912b0b160ef41ee87c325de3d2c3ae801f072a0eac0b6830115ba4a9c11483b4a54f4a2c3b0891f122e223457792a69e971d6c9768f4b077d4bbe01d926922d535be48c88d723e51eae24b840708863b4409c80cd2256162428f857f077a015c1ee87c322d61eac976875d072a0eac6b7822925dd0ed61da868ca5df00f489c84730d154bb63ad83bf02a6055c29e47aba2560dfc95d8253034e4b7a09cc0cd0b1215fc02b8497075e0ec409c84010f56195427a8757084e4b9c63e92eba5d21d8263eca3f13e229145098a4b191631f469052e99232247c58b8aa724af0ee496b47ab819a04e4200866d019a04e42bf85892256277402b83ad075e075c319925706d24ba43d592690e7212c495f8264a5d31e843d4918103124b7a09cc0cd0afe015c2c583b102da0eb41d7912b0b12147c24b839507ba3b44203844908861d5c975825f04a64ba4330813905ba0d9419f918b1fb54bae1d683b1075e0e5495d813925d34b2c973c03d1a9b179c3858d4ca5bf498c1b24139868619848e6813904521c04966c3b50d151eb63808688827347ac4ee87611232235c8f989ab12ea468c4c840cd877a015c24b83dd17822f0c319843d0886196c32981390f5a161401780cd256f48a411486890d1a42b62398712819b160c1ca80cd215a0e543ad89dd23d3366c3b1891715de4b84694d05913a103362c1837f201a47a417083030f82033419f47ad9782125c1ee8d290f592146807800e8f5b1eb49148fe910a24adc239868d257f0d742be52b7a4521d7429e815300792146154830b10a216a46ab80ff025a0d9402c924d8462003a3d6c7ad249a2a34938c3830f8e3952926c395215b42b490450fb935a1a544d750ad93ba366448c8917162e2bbc3c091df251134a624b842525c616a23d6c3950eb61f1c181900d0f5a2c8654683831ca91eb68568cc32416366c6d2891915fe2bdc8d4413997822f0c329865b088618cc1de8057092e1d5c09c87ad0b0a4afc01747ad875e0aa43d68b2110a32a34428822904c92c861d883af0b5203fc59043b588e600f209cc497027217542c183ad076a48244ee8d9912322bd658b83b993b2322c4ed43b5875a0dfc80682e1067e1e84066c0cd0c2104e609c8bc0861308940074139875a0e541ee830902722a341c187a11ca904e68f5920919861d8409c89190e9a482c58b8c8b12ee28744d64309892e10942d487a1158d015e1849229076a0ee49268056878326fc4ce89671396260c4dc89bd129207042db8d288773003495b884a80af0ed4184922900ae15fc1dc8157120e130c93885ec80af0ef41da830900ae48a4319849707ba2f0c21e84430cb6194c7f48af50b0a160c01783c10eb643ec92883e320b2443694b8a16a1f743ec9664fe98aea1a1c2618712877b14647f443b9876a0c2402b92290c662bd428f912b077248a4966928d0caa44341de52cd86060b7a57ac633092e0f745e18fe9087a196c3298af507830f040a98d038a7a1d7257ac75b25a210943e38af4876b0c243d6875107691eb62ba87ad0d0d0ed6184884b076a15fc5e18fe9088648a4681529d938e32044cb4d038eb20edc0a487a10c212c86590803c876b0c244258d032256147c3ac83b4a3f309541704d038eae0c2402b8633092e2f0c32d8d030eb20e541ee89cf23d64a746cc89dca33f0c6450e4d038f42109457ad10b0b51212e005847525990c26973924d25ce015c68183fb07ea0c240ab863307ba212c57a858323f12bd6005839515ea4b7c8cf83b895eb002c0ab83950caa0ee48cf8af525cb174c2fe85fb25c9467e212919e90974b9c02b8d0307ea0c240ab85ab0c660e542f085d1007a49a4143828110962a34132878b22d64ba4816ca4d13e22914516902d0f2d4ba63b0891715de1e5c4fa8a3112362922425c3090ba24b9c02b8d0307ea16ac1ca92e915ea) (ReplayFast.packedGroup 6 0x622838c9ab13220c541654c63942a28144cc883912bd03e618292e520e203e492790bd0a3e44ac96c9119249e4ba45238a15145e293c3738c62a23306b48ba9118a5b31d6c96c92e9148e26cc4cc8a4f11f60c5457b52ed8342062296cc1ad05c20b7c1b48255066248dc3448919122e1b7c58b8aef0f0a31264e48cfd149d03e618292e520e2199485e83fd088610f422483dd0eae147c89592dd0eb24b6c96c813101f21b7c88c92ed147228544d989990c26312418a9039123e2b840c58193154e06ec0e386471e4e00fc007822703114bb696e92e98ec2246458b92e8a23306b417082df06d20cc4929923681f304c496e823b0d1238cc07c825504a609440ec800f00b20b84103803f011a027c868830f0ec6446448c891711ae2c5c4248a77172e4ba44e48a39148e285451789b31332257c7cc8ef103262fac3518f270fd63c6466a52e9a5ce249465889c0a5cf27146408994a5b71c341118688a2331d8448c8b1722324b6c3098a38a23344644e08925146946769738a371f662a9c8ce52e7a2a62b844eb4a6394c6422a972c30507ba4b2a966c1ad05b54b067a889dca56b26ac65789aea557275c953c9df24fb32bc4ed526585ba07ec1705247995e280291eccaf145546d62eb9264a0e3199c182c5ff060924361168688860b243483883dd092e2f0428f912b06b2101c97a8443236a00dc91e92470af21a1496a8305001e016447980ab013e0cfa182c1a703120b7c18281d6a48f490400781030afa055402c5241844e1a3291ec7c3246b249c3a151b58f8644e43a18251053e4b3207cc0f9020646d2912cd9b169548562db8b4aa3d31d848edc91715de47664f091d793a2303c4ea51d5844600f28dad1b5005d24363ac89df20e2125c3808bc122564bd428f83dd0d12094c12a82e113ba365c6cc891911ae212448689c121962b8a486c9d712d224344c251b59c66003a03dc07b001d46ae50a8bdb13e5434666c90d0a277247c5538c0913b144061cd89a2a0e317fc66f502d9ea20c3c1718d9a9f0727cc50a88fb20e22e227a8ce8f0ec53c7e3b08e8f9d1e245a47dc9c9073626ca072c0e511f63c7c0704d6b9476290c5278d6b14c62f626e3c9c9148226cc6c3c6f114dd33a64d589ad1b0e359a66fc9dd19131d84548c919126b2c5c06689de8f4706644cc45ff8b122f021acc57f17810c064ec92c11749080e24b840683fb28e44f98a4b142a105c8a98ce8819b275c5ec89d880af125c02b80cd03fa002c1eb8bf5126a0c0431983f507f6194432c87550ea21e8c1df801f0eaa0e5473a836906b20dfc1c1857d1aae1dc43a987730b5617fc05b80e322021e14497892918962bbc90a879704051e8e1ca8a8d005e03fc2c2857d254216ac3cb893d18964a6c4a088d11b8d12d662a89cc8603015c0fe8bf5019a0e541ee83010afe16241f984b524761d448ed8753238112d602b80cd03fa0c043aa857f17ea24d43a883bf0ed64bba180c05703fa2fd41eb80cd092e0f74205865d0cc600343a88301072a1d541da84b48a73174c26244b5a45a48ec6ec91db2586238c95143b587061dac3c64301872a2a3401780ff025e15f425a923c83fb033402b8497027207f418086331d2a44ac3a892b6860307f424b80cd0272015c7688409080e44ac2218301256d0d761d583a900790c2e5bb800e86030ebc1d892e683fb033449a87510eaa07f41df420393ea29244da8a17148625fc30d84170dc20aac66f41fd80ae033424b81fd0c663a543a8851f0afe14e497b41fd892e033409c805707ba1024203857f0a3e162433182030ea207f2101c37f0ee60b720fecdd924760d0c1ca92c3127607f43ad922b23b6293a0fed1db239904e6328865d080d033602b8497019a0f5c1ea8bf5126a07f431983f502722a342c183831caa39d401e820309ea1f1c18587a30989080e066805717ea24d40fe863302722a341c18e75007a163c2c183fb07ea0f541eb800b072a0f7432a8c15076a007c1df816d0bc24aac2b0928b0112366c18092a7244904e606681fd07f60fd4319805717ea24d41ea83d7092e04e45488585005e080c644835d0eb939d6143828104c90d762e8857d06ba0d641328281077d32261fa83950eb64a2c93e92a88407161400583af075a0c2c01e857d06ba0d6413282a904061ea43ab91af098a02dc04486070c1a037463e92e9246d2a461ca85a901fe15f42d5830b202a3854816413983fa18cc02b80cd17ea24d41ea83d7092e04e42c2802f25ca0ed62be835d06b2099439c91e8827307f424b8057019a0f5c1ea8bf5126a0fec09c800d0b5200a407f812f076a12d61d48f8282730ebc09c803d096a13942be81230b5107f602b80cd17ea07f46448a9097eb0f5c346922914be0d742be815722752a460fe805707ba2a445fa8a8d0706160c3e3878c97eb1d5c5a0c939168227f45008bf513fd2d0649c91ab1ea2416451f8bf514892a4602b80cd126a49240fe83d507ae0e541ee923b152239d46ec91db2586291c5a08a4ea1fb28dc51f8615236939d61d7803d0f5213125d2c9fd174a2832557c629153a235c49889010e3a291c5ec8a3c952348d4185c3af152107f606683d700ae0c2c8958b73061644ac06683f30cd60a8c1ee805707ae0f542bf858b0a3e14642c4893503fa0e541da91d5155e15f473a835d06b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4dee4c4819912d93b1e51f8a37148a1a4c7634cb399661d829bad37513d946b63b08919122e235c53b91ad141a26ac4ab899126f3025483e4ec7947e28dc5228ec71acd4dde4f68a7526eb27fc74e8a0e83df08840f78264a6e7267c9b8c31912d14dbe110835ea6db48943c98a3f13e2284c9b5c93d0c364da66258b88a6b3283451a8a3b23e22de451351ed948627b45078a29147a38e45bc8b88a37b46f44f08b3526b227625fdc36913ae47b451f8bfb149547b66d2891911ae37644eb91ed0f4618b299ac9d7239a2fec96b4cb39c7232ca8feca3f14962fec51b51c7a66a47726c2d2691b0945061128c6306be06ec8a08e3586d2471c92e8763123e2a9c71a8e3923f938d65218e35241d471e51f8a45238e292a8d6d1ad1ace1a5c3d152d7947e28cc4c98977135a06647e84b2b98561b8c5954c63844a062260cc2ab135e30644b24c59a5ae3164631510393da28f48818a2896fb4c545be92d683df07bc14847a38f4625f271ace3513c14d9e3f6867ca6cb4c244d2536384620d9a184c05300ae0c2424b851f2256344e1bf8d1325754d864eb935f8d2e2762184c05300ae125c5e08bc306fe0d840838308a6bb0b8406a82da95d3292c5278a15148227cc3b0861b15d12fee5fd8d689b0b00f491f8d8504fe1d0a9add073150d4d6649e8c4b181148fe91f803ca4372a9c65e51958e0246528e8c68725d21c4a8e3cd2b125e29466258a82861318cc1ff837f25760d7c1b0830914a1014e90685ff00a50f8e4ea85b713a1014e02983e3092e04e26afc03b1abd2bb69ae8aec87c748341f1820297273c248e08b93238e47421f1c0530cc60f8c9ad920d2436014c9ac851f22564d2e3b9934b04be0b729aed33d127a23646258fed13b235a4918535ba41a0d629acd20d178148c64d5839b246133a6497892911b2312c5778ce914de3fb29abc1c112d1480e71c8cfd127a37164458c4b253637146098c09240646dc50852039896222c74f92030382105c4b75293a526281a906c0530c660f8c906851f269619442bf8659130a49fc9aac70f136d4d4e8e089e11c7247649a8caf512754d2e3b982dea5c7258c62b8980a5a31c3c4f0520d80a6195c5e1520393da497c4b548db89ee236a1f1c75100a503e617082db066a021a029c0f900a616245e1865b0ca6480c968920d07c54b462c1858907ba4834968927f2652494433b89670dce2ea43a4875b269548362c192e2a407014c1ee875713ba1624694405381f218cc02986531786147c9a989dc8193302451f405393ba480c07c863300a62f0c336851f225615fc06491a58ec2312648c8b17077b49ec4ef40c9a2ea2784170908f04aa48dc5a191a5125e24f43448c3d0dbe3122029c63307ba100432d8d29088610f41de84970f824d4490680c90a7a04b402985a9010e030c30853519b361d8c48c8b1724f64a62064c443087a0ef424b920d0a7a1d6c21282df0b520cfc0648610918b27a45058a2912e6263c30d88c4a407277407c93512406147c319935393be1d8448c8b17187a4d4a3d3c7a7120d4d4e170927aa62b28545238a2f195a27ca93dd3110f09480e24b863307ba16a43ab92031496280c5098c31114a24bc212929ca40749ec3b0920312322bfc58b8c81084a4c529a8c75713ba15fc1ee8d28a69f277c9a6cbb5077134a669489cea6972c9c4ce5349938626e448f86f10c362a9c5c493478eb626f299cc75b2671326e4ec8c9b13a24d1627b89ce993727544e88c9b13994d0e705864aa683278499fc9b70e1e261299ed2a3189a371a992c677264a366299dc9c7147e25ec4d886f1197a31345375339991e29e64e1897714f226b299bc9c7147e25ec50189b114260acc65e861b09ee3992605c9cb148625fc4da8dab0566070430d8c0b0ffd326e2db8c9a95db276437891d8918b0c7c20b8aec90e31bc430d8c1318121e4c13b84ab02861fc446288710b9a0e945c4896b0e22261a574c6f115d22e2299ad30d0ec228fc4f88a03230a284a986c919122e2bfc57787930de2283c61889fea34b38e448f8917120a2bbc6e38795234a0e6c4e189b9261a26fa999cd2b135d4cc634a871ca65f2bbc996ccfd136d4cae18782e2a40f29245268a4312fe481c4da5329938a1c3c4ca532793861c3c4c950f9a1f22652992cae91fd9302e5538c0aa3bb36ac8ee51b3a3662932991cc0f137d4aa69548a4c9b5736ac5035137a26e1f0c8c08688a63f1c3c98f532186de4c7e537898094f30acc18c8a789f4f11cc7d3531d864a0b6a981cd7513c1470e98189ce9b8b27b46e291c308694c6e00e833d040d4c665078c3712b14c5e20b864ca62b262c6188988a6274b6c0175311a19226da987c69513b13a7e4d089a9134a135474f530d99d62712985c33b01b54c265ed89a09d3f3a7c4d0530793ee2f6c4f15305950628a2981cc3113a14c06386803c955b2ab44c15167a2ce067297fc2b3113d03e62ff80f8a5fb025c79352fb922e48da942d28513394bde19f88f281f30d6407c524793fa491c50252ef861a1d72974c68705121a32643c3150642251a182c9c114de26aa07cc30507ba03e492787611232235c9558c86a5cb1b9c4d78d6513894b6692e8762990f28ec3098c86a233088c88c800e81f30c14972866501f210f42218d4d178217a48958575007a1c346c851198396) (q (ReplayFast.packedGroup 6 0x4148c58b7302da03748f5800f044a0d7c1b4825f23fa4b5c0c481bb235907965fd857f0b1244ac24b805707ba10041fd875700a607946af8b7d1e2231f4083876112322c5c0078225187a0d7a6afd12b1abe2dca0f2c58907f60c24200857f00ae2fec28c875700a618cc895851f0b16125c1ee86550eb2401400f918b020e15e40828b7302da03748f5800f044a06241af81bb06d207946cc8a4b142627c44bd89b112ba105c3c28095224624a20f2c919123e2c5c4468aa703ca1e1450a89f3082e186c3254bfb8b12015c1ee8bfb1d8e19941f980531b8a4b2a784c1cb25d93b1e5fd85892256015c319840107f6014c1848d852282498c7884d859ac22dca5fdc5892256162c28c81df092e2fec6c28ed11d8e0f5c3d28b7319bd3b2e11091349d8f2fec24b8d850eb61624895805707ba014c18492f5068640140838579001e2dcc112835f06d24cd26c2cbfb0afe162489581df092e015c319865507f6014c3ad8d5f0afa041c082800f044a06240eb87c3007636126afc57920092fee2c48d5f0afe44ac28f83dd17f60fcc3358ec71ad62ba486c8ec98ec24e4448c4ec787ae297c5408b730dbe09541298ec722ea0b8c18783311d9646cc8ed92369d8f4e3c8f491b297f716246af912b092e015c1ee805306124bd46e28f11020e003c1128bfb06bd371689582291b89357e2c48057080219541fd80530612357c6e28ae906be0da43c2892f18962d0c6d28a4d142627c48f78a3e9b8b44ac3468d618af23c426afc3fb2256125c1129263200932d6328865d08150c0612a868c83bf077c3a981df0ea20c025aecb8b082e32d25aac9ed145231144ff43018602077c2bb849700ae0f745aa8a8d0b0616245ae8d5f001a358420586631fd23c4446dc23905524a347928265031637644eb89cf11b627426b0cb550b06357c2c4830103be16ac32b8fe91ab74a4c71c8793196724f45f7cc4b25052d5618081df0b56125c5aa8bef1abe32cc204840b0cc63fa46e24cb397de44ac5ae83f316aa0c042d583dd1ac232cc6ec91c11e1247b471c8c7526b12d762bb805716b932ce2ba8a5f0d1608a40294bef96aa0c042ba85ab07ba46d49748d6b1bb23914961893a96ab0c040ef85750b56125c32c865716aa35843438bef1b8a10125f7c57700ae0fec8958b5d9e22014a5aac1df0cae0c042ba85ab0afe174c8e892931c8a24f449d8c4b162e495a180c1df0ea21d4c0ef8651092e197420585892256147c32f85ab07ba0c049a593868603077c32884970cba102c2bf81390b56297c36f91d9127a22c462589d11d6e27320efc1df17de178c180938d16ba160c2d583dd16aa16ac65987611d8e2932659c919122e235c5778e4524a92d561fa8cb3145a29144f88a4d18aa2d547224cb399661d8448b8aef1c8a28c448d89f4996732cc5244befa58a2d740ef83dd16822d741808583258a077c9c685ab07ba0fd45f78a2d1406284c5228c4513e12fbe5f790591422282c48d89e497df28044ff89e313f62fbc4fb4b5d83be356c5ae92c5092e3b24205866113ba16ac4f08e8b127a2d0c3b1902da6e222aa764c9dd060219540ef80570aee2a345ae9199156616ac99c8d5b13c12ace1c18ab296bb356c180858f151a4b140ef938d0aee125c02b8b5c9ab70c042c18a8d0bce17a43d99269007a1c248784b5d801616ac1ee8b5d081619846ec8f111ab6280c5098a4d254a28dc46d93371e4a47826adc761122e2bbc7458a1720b2281a5aec5ab238d0c0696281df271a16ac1ee937f0602330c2f18b5d247643f45e78ec896bb0fd49be4301892e4b149bf85a9025e04b401481df271a00342bb85ab00ae0f7418085e316ba102c6b58661036e401496a932b25812d769bf830103be178c24b92c50b5204bc09685ab0c6619548164301892e4b149bf85a9025e04a409681df271a15dc1ee8b5d06024b1a5aec5ab23ba002c1ee863307ea19542b0801f258e2d74986875905c6356c9cac0dd067d4c3695291ff976a49ea5aec01f0ac216ac95d8b5d1ab60cec0708d29132e280c50989b1152e25728eec3dd23ba4b1c8e38ba5127235a498691fea38f0f741fa91c6a6ff0f742e892c526fe077c661cd2919854dfe24b8585005e17ec2fe91b5258a077c1ee829f0e861b7c9bf85d50ba216ac9638d6b0f2624ec9c8cb1701994dfe9c691b50bfa17ec24b8585005e0a7c3a1828903be17542e892c50b560f7431983f504ca4b1c9bf892918794b160ef8589271a0fec1ee8c8925892c6e4cb8a4b138e0dbc8fe41fd8ec22c6c0fe41dfa71a15d41ee8a5f1f4e4ba436f9199007a4e440ef53939aba1e320efc5e90b5647743c981df12794e469c6857525d23e9c01e85e90b122a04895825304aa08a48cc83f307f6147c52f86df0b5619ac9c782e3061e45d4765c9e11aea2d2c49e89f11d96284a9c7c9df24f624bc4948b4315de1d843c98a4ca71b015c0298497271715dc802522d810e23ca8ccc5e1233137163aa83dd1b8a4a8432b922c9b8b391449e893b18962c5c9518dc524761e026e2c3dd07ea37129c3c9e1270e277a9c4d1cd270f47d449e8e8aa70b277471c8761123e245c5538aef1c8a1e544ec81431812173413b88c8a70727b44bb916112b14e06553891f1d714dfe5778b971d1627d450b8dab17b54df69508f1f251d40b64f0902d13b9) (ReplayFast.packedGroup 6 0xf743ad853d0162493c33385a32586131448c803d0ec60a740f7837d24b902c62be80b10686003433081d513ba275c0e88729177e030c68991cd1ade3662064c3410ea214e42c18053019248341fa81df0682163c1eb857d21821d4c24b8cb50cb2002c0848037055200340a28039151a18cc1ee91d104720994792808924fe007c3b8875501ba480c1e0453986821d4424b81df00a6032490683d707ea0d0465a87530cb2002c2be8123021200e48e8875513c20c2499e438d8ee21dac88f43418a720324906800b071a163c1eb81df0afa042401c858307ea014c2b4834123a2326c4f0434180a60e342c180c9241a0fd42b48561092e18cc00683d70016163c0ef857d021200dc0a290c100ae195400f81d30eba0c3452880890681294679292ce8ad3125c31980c9241a0f5c1fa838d0016163c0ef857d0212051486080e70b060f5402987a50eb615a4464808921a2294432a87c70f1a0da44ee8761123221844db8351153f35cc4f04a51803e4c2a464cf2526b90e3629c838c8e5b0f7406a460992de283c4d281c1241d0e36064920d07ae077c2be800b0246042401c805307ea0f54006863307ba15ac1c6866d23a218246948c7c8c13125c09185a90be2042401b90c10a4614f42a4875b2026076480a8e390c1246bc16f830f0e5a0ee452588fb22391cb64979243168635cc91b89c68c13405471c89df263649ec9c28293126224a44828aef13b62d3c38f438d819248341eb81df0afa002c0918109028a014c24b85a9005e0fd41ea863307ba19543048d3b14be2a0439582550c22035424b81230b521524809838d13bd18262be8123021200dc01c83dd0e2a035424b81230b5200bc860853d0c12181c2a487432026277c12d838d85c20e3493d40c981921d4439647399d960d7a396c0c90a73014c1ee84078eae035669489dc81930324319805303be125c02b83dd01aa196432b8e950916002c1ea87550afa048c082802f16e6110c20383830ed63952203c123005e16a43a9918b080d110e1bf80f8880f168c00681d50016022420384c5007a0884148843d84b60d7a203c01f0c0e183406e8c5906130ee40fecbef125d035606480d5151a160c93840d5892e015c06a802f01fe2a7a06ac0c903be015c06a843d088636142d181fd1ac213120fec057019203541fa8d850612196c02981df092e0f7460b81fd258e277470683b883fb196c1fa875b001e4824112835f06d20e343c240d580a603241ee848b16e6330c02b81df00a6125c01485a9091610140648b731e22041400583d501aa17c42b585230eb619b44ef83b903fa24bc71c8b4324e507f62d183b9125e24c44948b43120a2bbc9398e4513b607f401e8221053a0a440f781bb1c6907f63ca8143093a1314263871f0b9a09b446440c980a6077c24b80570ca2195432980c90916101400683d50eb2401422481d50246041401e802f0e120a7c6a540c98c66014c0ef84970ca6122c202800b07aa15f40918105005e035406483831caa1cd43948ecb0e6d0356319837f25764b3c806808701aa031c68140c980a6125c329848b03be10142be81230b5200bc5b9810507aa003432a863300ae0f742b580c90eb607540e886df0e5a277c1c6878506d207f4132438da43e24ba0fed38104760f0c109822103fa127401e41fd83fa29344bd8a3f197a26c20fecd9912322bfc58b87ed0f0a276430d920f1c5219fc22f889103ea145c08d87ea83eb25b40e089a283a315f408281d103ca352c01e40c980a6194c245849703be10142be8123005e2dcc32a863307ba4b1c06486df13a207d44718aa715fe247c6d28c31140507d60fa8b8b13e241644f141f5947e41644ff40c980a6125c0ef857d024616a4017810507aa015c0e881e5007a0884148826503760da43c2892f18962d0c6d280c914990796272853883a31ce414f913480a707943a88052827306b416f405383ca077c0fa87530afe04e42c4858b07ba0744029800b07ae0fcc2be8109007247445c941d183ca077c24b81f51da21d4c2bf81390b1244ac28f805707ba0d0c6898dc50b4637645c98f111ad64b0c22183f30cc6041c2bc81051276003c2628e45044a00f48e4835f03a2096c14841f583ca15fc09c85892256077c24b80570c66195c1fd84f500a636142d18f11020e15e40828753084e47040fa84c5001e088491f835f03760da48de8785238a24bc52889d883eb168c2139134827307940ef84970ca21d4c32e865f1d4215fc2c4912b0a3e162c28c805707ba15f409c81f513c21d5457641f5803e0d0c3aa8105231605b406e8d1323ee275c4e891cd23ea4e2449785b717b228a209cc1e50ca2197424b8753027215fc52f86df23b224f462589d1139a07ce65289d683cb162424b805707ba07940f9866507e6014c6af92ca83e72fec0f285892256147c2c581df07ba101c005800d07ae0fcc2be866b03e6042401b81f5047207f40d692c905c107f66ec866b05460f741c68b1b04ca062c95941f58e02297a0f9c05703be2fec24b81e51da2101c1eb844922560fcc33582a30a321d5c3ac857d2316162428f83dd16e6041401e8709044207bc1488369037607cc0fa91fd01c207f2224c7070f5e1cd4262440797f6015c3ac8519092e07943ab85890afe44ac28f858b07ba014c184840725ea401422481070af2))) (q (ReplayFast.packedGroup 6 0x30c2108a45149628fc34a8a4b0f4a003c1e085790f020f6c497840d18960322210ce3915a210823d2c107078110860d881ab03661ff41e0857900c21d843368919122e2c5c5778e450842472c8e2930f0f011086007842107b511a63d2865b018638e44478469072a1e5449e893b16862c5c3b08a451496322c51f488f8b56391449e893f18962d0c482876113e229145258a3f1a4233ac50985d1145911a63d2865b018611a44478061251d11a63d280c300a6223c0e881a50ffa11a42be848d200911a607f802f001e11a41ed840d0ec2246448f8b17154e0ee45208c6d148d223e3d2805310e306bc31e47fd820e3c441b0857d22560184097848d0b511eae07f81de8f4b0d040e888bb06be3c5c1b3457b94da003a0e8c0530c7903a645d81d10369030e07480c30e5a1954029857b0c7a06ac0e987a502ae05542f287e305a64bba2bdc72d0a6e243c346857b007a055c1b340e981861cb429b865500a600f408287ab0c7a06cc0d5857d01d244ac2368475200a16a4007873982a61ce23d5c5370e5a00f431e810511761a3423688bb0f5600bc3eec12f06c91eae12f83648f4b1cb429b803c8e7304b402c473789ee2ff2396c7051ea914ee1d08cd480c31604030453788e61c0c34340c393c214dc06185ab0ca6195429d89f1147e284c37887dd171514ee2d58761123e245c5538aef172e1e4c3cb8b710de227b45078977081e105c67c853b17b515a61ba8ea68a6f195432980c30b56174406a897b147e45240e08e6c85af0dd43c241d58f2e1e4c13d912b0f0a17d411d909e81ab1d8448c891712422c5c57788d10f261bc43cb879304f629044f68a2921421e02061c9e103aa030c329865500a6035429b82d713e228fc5098a2d0de24dac60742d785ae2ba229dc13f0e92140c9a142d78ec22484468891715de246458b8b4322561e0411d853b13da283c5148b5b0b6e0b5c72c8ee71c0e1bf466a453b8ec2245c577891f154e246458b86f11826302443d869d05ae1e4c13b898b1a723bea06ac0c300a614dc06a453983664aea29bd12b089306cc31e40d58ca6030c3ad852303aa142c32a856b01aa25ec4f88a3f132e28b44d8861b06220aac0e08cbd2292238c47488eb0b7616f444f888f10ba41f417b804d07421fec40787fd013a0f247da40d58caa014c06a429999aa210c14c444784be44aa0f7c02d218903563ad863d1b3222ec48c891f162e2a9c951878506d20d7c1ca92f0818727840ea81ef0ca6030c50189f1147e284c8d991848187195432981d503de014c574876112322c5c3c28369122e2bbc06a87c301861d7431e81ab0782048c2d48493080e0d7c1ca83a90f2a1b7c8e9440799e6460206ac9e101aa101c51f91b30de24db2203cda5122e2bbc4e882d70f221bc49bb42d7981e2312121c9e113ba366c6d282d71232247c3f68aa71ea21e440a189d90c3627346098c090cfe19ec20a827702f6090c711821a83df0754329865500a607ba1a0c39513ba0b5e8f18da48523200444b41ef803e030c3ad863d031607bc0d583c105ae0d041488a4c86830d044ee43c18afa12341bf83b586c20d94143823485af041c0918579020a05b416b853707b6003a16bc00f07b614ec06e82d701c50d0619f92371232247c58b8aa725461e141b482dd025a00bc043848d16ed07be31e8d5703de22ec87b42a990e221ea148c97f13ea26d44b081c122c108e64bb89ad03824e0a0f7c75b0c7a22ec0ef835f072a27743d5925d244d077e12f839283ab014c32a86530b021614061802e83a3097c1b140c38c7a06a40d988bb04be0d941af81070af20e5406180d5a51636944ec891715de21ec4f040c3872a1d6c00783db081a030a064cc13147d030e9c087ab0163304c4ec4057807a04142be405380ae1d44058805703be014c24b80c9081610243a98663196a0e3c2be85830b1e2a34006800b07ba030c0848039006e474446d40c380ae02c41da8a8c80af014c1ee840700a603241c784970812077c058857d0b1e002c20584471da20f7402b87a5021200e406191d11681030e02980c9071e125c20481df016215f4005858f00ae042401b85831da2102c22387a5151a030c54082552725030e2058661081200341ee8dd9047224e40618ac71e4a1cdc0c5862d1749030e95892a480af014c064838f092e077c058857d151a4924768805707062dcc08280c30cce168c262803d053a07ba061c05301920e3c24b81df016215f40828a8d0706492476880570f1a1ca439c40b181621d440618053092e032420580b10cc632d4204800d0016111c924838f03be015c1ee90bd0afa16148608109007200dc0a291d103a618443bb8d6b061a4cf471c8ce90199030e0298497019202c465a9249071e3b440ef805707ba42f42be8585020a00bc5b985a3098a00f411085a3247637646b592c31c72238c480864903760a441498aaf0e3a28d2058c0530192125c204800b0816111c924838f03be0f7485e857d0b0a02c43ab80c30212051430887b71a524b72061c057092e014c06481df217a3b4405887570b0a00bc1c7857d07ba04145b98b4108921edc01e87090f5d02c624b80530192077c85e8585071e102c2238ed107ba02c43d280d48163014c396849700a603241c7840903be42f42c2802f16e637642be81050816111c9248ed100ae) (q (ReplayFast.packedGroup 6 0x25ec38883cf0f2a24ec58b929c89b7218c49e834f0f2a084c65b434781aa011c35986530caa18bc1a384db0ec2246458b867f12fa32044b14911882e247c5538af3171219341ce839f10db187c419467f8ec20f3c57987111309136e4dc8967130626f418f8763123e245c5538aef14ee136c17283cf063e1d8c48b8aef1dce2e5c48f8aa7082e341c3ca8b4b0c9a05047de44db9dce105c4c1831f21a2267450e8f7d18060e843fd84378c3e3cca1a3c75b1b32245c5778347079e1e5453789650e2226021a3d0d11b2e366448c8849122e29dc48f8aa712ce260c4ce81c1143a0bec1d08347079f1b7c488434796961924752864d1dea18743e7804115420b32154c4370872120c26d404793c2277c15480d50ca61954317804713ba1d843299349122e2bbc48f8aa71232276458b856b0de2304c43d87930f0a12ac30d86f10fda0d141a3890b0cfe38a41e7845f112639ca023d33b008e1d823e0c96706322672023c919123e245c5538aef1fda1f0453c8cbd0de2304c604887b13422e2c20a8411073e269470582bb121613f4023804d03ea2d1c7c789468c5f18bc02947c192ee361c4b242a981aa195432982a88a1b366448f8917154e2bbc7f6850d1326260465e89628a1b29e4378887b14de1c444b242a9855229344e58a4f12fe397c4cd42a9855227244be850d13310d06582887a85530aa451f929d12f6265c4e389290e224862154c34105ca15ac3b089190fb6246448f8917162e2a9c57787850f82260c4c986770be20aa23e0c36f12ce270c18f86f10552186c34e918310f62d2c2de886c8843434451f897b132e26c44e38311197a07041cd8cc886830d044e58a4f133639749394341a67a0d046cc8a3f132e26c466089c68683246448f8917162e2a9c57787851fda4c841b790d681ab02c4348863101aa0d0479a86bf084a10843ad87c10cb603fc097806106c20e5475c89e1122e2bbc48c8b170f02291c8e58f5a8f831d6c34880ff025e0d841ca8937148a293452589f10dce1f0249bc06124962782210c0b106821afc06a84210cb627743488d99121f246458b878113bd108621089dc8f8301843c08a2d1262135476047398d060d92210c69124ba01844f0876312322c5c3c089f3148e28bc37390988683035405886310682108424d87388f43472c72247398db20dfc806825706060d7a210c34101aa02c431784210cb62774259802d22be0df412b830f06be0e5490384f18ec62bc430744218682035405886310c5e19b425987c1005a457c1be825725760c3c198903706be0d941ca8105077e00ec3ae84f10aee458c2108a2d148a29345258a3f13e221ec49b8cea88431da448c891715de183c2108a4e8c1f38e43ca44df84ae0d7a1a0c0d501620d0432d84df0966095c131860e89bf035426f460f8eb60d7c95483951c722d6494544df93be0ee44978b4325b227721a0c3410967126c36c434193c20d04121c25704c60d7a06ac0b10c621acc32a86530d921b1c36a80ff048616ac259837f257640341da83610fc60d9403f822b072a0cfc01e875b0ba64a2c06a89e0896716ac4ee873913c1090e21280ff068615f422c8242880f105c5ed864b09ee07d21e0c76126ee246458b83c086b71eac1b342d395620d7a11cc6530caa02c4029863d0316101c25981b3035644ac26f836905b20b4c1ad87a106ce1d643ab918b0c1e27743b08919162e08e41e0c78507821e7e6e589f28783247c5538919162e1e144be89b30c36300a1adc35b0f3e0f0226fc3b5020e15e43ab87a106be08d401d800f08520f6a259c7b70caa22ec259912b1aae1e841af44b38caa097c3d09094880f014c31e8655016212cc0d981ab09be0dfc2498407121e0d9c2bb810522b61eba26fc3b501fe15dc017849309be243e1d787a924c1137e1af87af0e1208d2259c655016222ec48784b32256355c1b2835f01fe0ebc558802f054a1c1c26f87428967195445d80b104b2097c0d481ef206e42541d783b1001e00f4383846f0e8612cc6f2490f8caa22ec030825904be0d7c061c3af07622ca401e40b180a6030c058863d01922c8446288db951a4adc6c248c58caa1ca4447c8bb0d1102c606180530c7a02c439ac1af151902c606180530c7a02c439a863d019206d412f87d99caa160c3e347399b363d42058c9e113ba014c061863d01621cd60d48a8c81d32bbc597887b25e502c632a80c300a618f40648d9b117606d412f90370162003c2d58f4f0aee35ec01e80e907520e5460e8738819306cc54640b180a6030c31e8655036a097c72a87350e52003c6d2891f154e06d412f88bb016203243ec857906c91f666d2891715de0e546cd80570752468a39ccadd132503260da825f212902c623784c5081a02c2061c0c901861ce47d3857523a11ce602980c3019218f424f873910a21f642368473046206a4344802f0e2648a47f34739820e1ff42be92b7245211b4239802f0e7200f23ecc0530f4b003c24fc47507b61a1c26091d088fb403c118818908e61a2414687128193030c064901488d340bc48c4421948640bc524423d97461e52064c469018638e41a180530ad618f40d884210b56391449e893b127e312c5a187ed120a1d844bd8a45149628fc0648ea50d2a186c595867b0cfa1c6c11e849f08fa0f343ec442188d2014c31e81ab0366) (ReplayFast.packedGroup 6 0x2a9c83988d703022c5c57f85f10ad62c6c57e8ae915960c6440f4acb9232235c0c0891714ee2bfc565881e965f08a40174b299502003a593cb171ef50016309891911ae2b440c0891f154e2c5c0cc8d390c5a2a143f587ef07ca22040028e091f421f4a58dc6131232235c568891715de247c5539073162e2bfc3c881430c8e12ac588cae91d9d2bce24387809107220c002489b804e2a1444d8a6709b23e942fb4af187ba316c029487384a6421a178ce31183e13dc09f804b0a5a0bc401a8f2710e60ae41d24aed8f0233dc73891330f0929b653689d895d3172c56eca67037a2a12569c5bd1ca52b2e50e81c1056a2b2a0decf5f0f09001600281bd083a192a568c3ed0d5618a2565c2fd0282394a557c4a91edd29b6023866b14ca29b44b44aa194b62462536cc8f176637642168761123e245c5538aef1812304c43d86f1028612ac3f681c1037e00d43fd887311060e9453c8a6d113d29e625585251a4529b615d834d1c160f3455c4a65808e275a52dcb1717b11f66016915e88434554922931c81631bc44e1404793c2108405880470fb221c62c68f248163011c72580b1008e18bc4388a8c81631084058933e8f832d5c9964711933e4dc43b14469938a29bc4d740b1808e392c0584421808e18bc3628421019218f21f1c3e31d15108602385830d8a02c432a862f08d2108433b89c7138626fc6cd86f1169616dc9a344698d8a18f44628e5504be2a32210d3250841011e02389e0879f2ec4477434788ea127c2be81231e690a561cf8ece808f011c4ee40d58aaa296a023c347052a011c31780d5064a0c1c2348760860f06c4781863c81ab0f3c1a3829501aa011c18387608143028400743078e22277c3178a650d22127c31e81b30356443c2368307005d1c4648b8aef123e2a9c48c8e390c1e39141ce839f0e2225f4520875b1d4a186c6098a150a4a40ec793471193b629943ad8919162e3aac1cf839d122e2bbc34a8a0f1dce3ac214ac34701aa011c3178711085a196c3e082950ec118c63188f008cff01fc17142958cfe245c57782951c2e291a14ac91715de0a54972879114da1b9c4d74a6d85661b9c8cf8978852b245c577891f154e241448c8b1714de1e543c98965135e0e7414a8ea50f0226bc34886a7093e18f40d981ab221e003c236803f005e043c3f78efb0fa620d630e86468f8327144b3899d0f821b9c59387630e96247c48b8aa715de29dc41a467f9c724cf433f8910926f43ec18c89790d2a25da481d0430956240c6258c129223259c4e1920513391c461a380d5008e18bc33681b10c7a1a443888761122e2bbc6f48cfc8e232f3c4e4467f8ec238e448c8917162e2bbc53789ad191626ba1a3c0d5008e0d1c388842d0cb64a6448889370cee15fc3ad925125324ca494892971232245c33f84f7162e0e741cf8b33228d24de32d93290c5e259c4c186e7063e2d2c3b1891715de1e540a193290dce259c4c1831f0ec6245c577879512322c5c216891105ca1d6c94b8ee7198a18f445d86890d1a11cc38982671721244699490d11b2e366448f8917154e2bbc53b88350e1e395c98f483592ce26743738b27038241547be87930c3a0bec326852b09562b4a388c76101aa011c1a3866d0e2224dc17281db0eb619fc41a891094a3422c4c24911922e2bbc4f98a47142a1b9c77389108cff245c57787950cfe0ab472b483581aa011c3368711126e1d6c48b8aef05ca22b448c8b1703b61e446408987106a262a49cc849162e422c82f8aca926f076c4dc8761138a1b9c172891f122e2a9c57787950f26050c3ad89bd082e2e242e4864d0c3e09dc4194711808e0d1c06a8711079d20d62e489108e2343443b08d730cff245c57787951cae376c48c8b1716860dbc845869109b5143620b8ca11a0d0f3e06a89b6868f03540238347079e132e3b0865b250d0f3e06a8047068e196c3ad83ce88d3247c553865b0eb64a0a1e7c56b079e1d8471c8919122e2c5c5778dc7264229bc99989ac879f38e44e489b9138a270c4c1899d19761a5418a876315ce2d2c94f84d509960e8c1d08ece868f38e49949299264e14341a386770afe1d6c9289299221a4a4427b8919253e242c58b83451a550d1e993932912ce260c18f84690ec5011e06a862f0caa194c02386b3068e29344e5897f13ea0f3c31e818b036606ac887846d08ea00bc007912b01fa01e45038059011a19fc3ad8a17082e30e233fc08d149a26d43ae82b303820c640518835002625821e7ca4f13961954359862f13360ab41b7863d149a25fc4cd831f03162c421a3c9dd0c5e0d1c02386b30c7a06cc06a81ab0ca619541e781b3035619fa183cc65001e01e40978059060e0b7233fc6b3221e11b4017853708ea003c03c80fd00c213bc02c80ab226d0f3e3ae818b221e11d4236802f079e19fc4b2800f05660e6c07e80790ec2016448b808d014629dc6c482f88cff19fc18c899e8cff443c236802f08ea062c1e78d730cfe3a344d0467fa21e11b40178475031630843b18c0d1232245c497893d15fe29dc3ca8afd0dfa3194007912b00f2018402c8785011a028c1b88de7128e268c4d491611a6606f472843cf9372259c007899d0f8203f403c81c10ec6016448f875d0fbe028c0f4801312910d1e06a80470d6619543178347079e292a154c80111360aa21e7c997138e)))) (q (q (ReplayFast.packedGroup 6 0x50c3fd883d112620c45f6817b03920e6c17482710d3e09043c347dd82e6011c6ec80050cc2076c2b587dd148227cc1a487610d37246448f891711ae1fb45538aef1812304c43d827709563bd420881430ff620f4449883117da05ec0e4839b04e21a6c11f862a8fbb05cc3ee876095430df496647dd95422762185cbbd176105de6048c1310f609dc25581431d9d05ce02381730d2205dc5e78a3882ef05cc35c8691000a198489587611232235c58b8781176105ce5328ae9061619bc002866103b61c5c895817313e628143098c290ec2246446b8bb1049a05dc15e88f482ef28144f9861318521d8448c88d71762093448f8aa710c20fac4e4856b0fba28bc2dd85bd17521d3427e8f4d02ea05dc7d987910dfa0d541a787f1022a39a23eeca0513e6184c614824d0ad617c458d41738ec20c2c5748919123e245c58b8aa715de05cc03087850f02093c3ee4173800a0c2c5748919162e30342d581730f0a0da460e846d005e07ee09681fb084930762be805524c907ee0fd82dc981b00348b241738616246458b8785000a198415e8ae900c21e0460683730d56093c0b985bb0b7a245c577891f154e4d6a0b9c9e913f6003c1f587eb02e638245d44c0d8d56246457f89b913760fac28b811b22652bae69489cd07d6273a574c04713ae277c1858ae90afe08ec0028aeb0ec2246448f8917162e2a9c57787dd8f0a1e043558bfb0b7616f43ee837326b52fee4df8c81131d1f763ee898295d706b43b08919162e30f463481ad054600a40298661187a2fec98e847507b614dc6bf840d08521b7c7c78aeb246d2ba657481ee97f730f45f7c00f16230684113826495d308ec185866f000a19840ed8717162247fc47ac9f3140a266430983eb18521d845d481931232247c27e84fb0fa6382457f8d2d111a23d43f385170d6201a45744b11976a2c425d9c475117d2c462b5800503b61984185823b0be20af458d81ad054630f413282230a6e2c4258dc9f3140a272430983eb18521d8482c8ba91232247c3a68861154e3d340ba81771f661e4425786fd06aa04f47674b11807a04c43b089cf123e2a9c48b8aef20e6246457f87810d562c4458d8afc8617011c002866106161a4435c912b0ec2246446b8b17198a28e45d8c9f320822812185c0470616275a570c46d201d2b4e096802e86170014330830b0afe44ac53e822915c216ac8958a7d054608a40168b93001e041c3fe90370afa097c23987c309de1d0c8b5913916ee0eac03b81d926351f7669c935a86172b4c2d58b930fba08c41178bb1061616a25d8c12d01fe15f4239800f16ef1ff4876803c8fbb16ac5c987dd16ee16a23eec0ff0fb92e96591846d0d192e4e23a85370e5a015a5bed107005d0c2e236830a96ef11b45a3d00f06152c8e8c8802e95a7001403082a315a52b860d08e3303121b7c0dd81cd24ba2b82569c22915022b4c4ef4ae9802a121421d4ad397ce099481b81a1001d29f61be82a3045206b41324a6d947e22e63788c748303041c3fe8b2306ce1794117803c800b277402389d7000a16240c0489b8d7244aa0c0c0470e2e19ac53680050b0e22e42bf8969085a06046d292251232245c49086fb0dfa2c5c57788d113aa26144ef8d391ef63bf444d41818ec2246448b88d7162e2bbc5b88797072a277c0f68b270302428c4db48b992d21d8448f8aa71596246446b892111a22c5c023866b000a15fc216871713be27540c08b2716ed207e1bf8395032d005e03b800e800b005c023866b000a207c4eb48838cee270240fc583139e10b43b0891715de1e4c37e87611232248446b88d116e2184c38b89d5013717d42f98fa519aa226426c83ed090a18a2002c04713ae25a404d8017008e19ac2168717000a28144fd87611232247c48b89211686235c5938aa715de234467b818115962dc444d42f196e237543cb40058ec2005c002831f0136277c48b8aef123224844688b1716862c9c57689d4800b026c00b80470cd610b40024249a14626fa002c6130ec6245c5cb891916961bf437d8aef0f2e0bc449088d1162e2d0c4ef89d5164e0014576409b802e092418c83230c261d8448c891f122e2a9c5778b971596273c5b887971156274471884f7027e227c3fd804b101e026a124c04714da19ac00b89cf0ec6247c5538acb0c26245c5cb8aef16e21e5c4ef824905e22742124c91715de1e5c1ca8b710b0210b4291875b000a35d44c281ed86fe065e1b0835f01fe2cba00bc0470cd6299440f89690b06065c00b8762832f0c645be4017939e247c5538acb1232235c3ef8aff0b0610b44418021004a22e40cb824915c607b41f289d50b7616f453e8cd509fa1f9c00b805f0a21220e2c18882903f25a43b0881f14ca011c335871715a60c645a38ae91c4e472a574c91f154e2b2c48c88d703022ba25a3c9fb134616dc3ad89f695d32464593892111a2245c5778b1715fe10b42b58b4716362e4c57e8ae914152d1e2dd85bd19aa2d1c73b4b938eb626a25bec9d51cfe267a569c71713be246446b8181164e247c5538acb1242234458b842d15a627ec5bbc5bb0b7a299c66a8a85168f226426c8785023217e2569c91911ae0604441c42d13aa247c5538acb0c26246457f85b70b7616f456988830ff5207e3b08a65103e277a565c1bf0dfa3eca40fc9cf12322c9c48b8aef123e) (q (ReplayFast.packedGroup 6 0x1d5c34489cf00c2095412982db05c20c3c02d8bd5155b13dc4e84a7b954e24143758fb304d61c7253ccbeb0fd529960318a7a907b1a8c41e400593c20014532454b8c26152a473c58f0d81152e5618a7b0c51011e27b88e6800b277402380050cca10b45748bb10a962ab4348856b0b122a342c186c314f238e44ca898f132626243b08919123e245c46b87ed1a5a24145538aef17fe405c38e8b651c8a21ec7ae8f6f04da224c77a4a7993b61d8448c8849123e245c5538aef16ca252c4e7832100d22f5c7e38e37166a220453c4aad8a962ec45748aad0ec224642c4894b130a273c57f8be313a1307624484f3096e1a1a608c98306422522603c229206d2ab60028bb115d216242c187c71656276c373854b0eb61e3491b90d106d2245c5568aef19f92cae2c6913d0f190a4e3498e4522922cac49e81bb052623646638206830f0a140c381d897df24f43cc48e79b7e37222a5c9dd000a2fbc02386670cca2ec447389db00322ba44ec86930a952fbe00288e713b62fbc567c69313b1152e2c4854b139e27643b090771232301c567454b931e264c3b08917159e2bbc2a58c11131530363a68510980f34b457f854b1e7e2742473c8e713b9300612f825b040d2fbe02380050cca156c33380190ec22b3e3738919123e235c4828aa70e36131c30986e715e22b3a473cae9008e00143328667151a2fbc600838304b6239c187832b0ec6245c5778de92659239e00c820711ce276a600c00515d2160c3e3858f1a810a763618875053a237c34684bd0e252fbe0028ae90b061f1c546858f04be35025d8cbb113b92f7e3b08917177b2bbc1f14bb195d2160c57480050f8e011c3338bb1221638e42c68a8d1e4a06b43c6931d04ae48dc48b8aef0c1e4cb41ca901897632ba400280470cce0cc42c68a8d1e4a4b3258dc8bf22552ba657489e095db1d8448b8aef11592ba602389d7000a4a9a092c125024e0b72570ca11195e2852536c6b715c123d60db81851749001600289e08d370aac3098199062232f405e88e288f70a1c1b042fd855a3102138c4f70c2623644588c4b1006359c56c905318120aec1f28e0a8303217417e41739a861c146c840bd91ae212470c889e800b277402389d7017a011c0028dd903b611ec0b9856b0ec21bc448b8aef0d36306a0b9c9d9017b27741388173000a011c0c089d70cc21ad454685890aea1d8448b8aef16e602f20c0c27102e6001402389d70cc216240c042c7858e2eda403cd8d001d06063b0891715de060405ec583151a08ec337877f0e2e1e5c5b889cd136e39cc4ea89cf100e22d405e427193ba011c0b9800513ae1624138481f93ca16dc4f442718b06198413889cd0b6e27ec21dc3eb20b109c63b089cd0b56184c0c0891f154e245c57782710f2a191c7d9814304ee12ac4e783eb18522ea40ba8f7e84e32a3415186130d6a19bc2b58791095e1bf413885bd151a08ec3bf87170fe22004533880b11ee273c05ec6130ec2247c48c88d7124223444468aff07d630a45ef8ba90a2e1ac427e8e370046133c8358193087602f403642718ec2246443089bf13f63b3c1f58c29027a2ea40c5874d06a20d541b490f283031ad45c98a8d07060a8c1384173808e05cc0c0881f146e29b452548b9917227b240fc18102e63c7a408c417225608ec408893d127625044588c4b162e234475b85330f0a17d437e81331fe9204620b8613192e1e4c3cb8d651a661bf40ea87f1115e23344088e010bea39f40ae8dd483ab235c58b8c0715d106064ee8b5708f606040b9881f0ec2246449088d1162e277c0ea89d4903f15fc0c0430b9cba26da178c2290d11092620b8d8a830327740b98047000a19840ed87170492060417889eb13fa27043b0891715de2e5c6b28e9d13561d6c50642f18cde184c47a82f1061626ec73089888617184c64b83eb18521d8448c891711ae2bfc58b8b2715de2f7c3cb86ad0616428c4c142f19372261c3b08919122e2c5c5938aef1df234e417841818cc2207c4f58a3913fa1d8448c8917162e2bbc5cb87930f2e1b7c1ca8d8d1d3a28340c0800f08ea3314343481f8cde19840ed87170c26207c47ac9f3140a2664614819b11e9207e33087611232245c4e689cf11ae2c9c58b8aff0c260fac6148bdf049a2614185cd3903261fac7048c41058e144a124c9df008e275c18582bd02e6184c23d8c97103e1d8448c891712422d0c58b8b2715de23443cb824913762ba677c90a284931e5c5938b1711ae184c5ef86ad15da092240fc47b061605cc2c0881f005e043c5ab8613192e1e5c4e786130ec2246446b8b2717be1ab46ea89b6903f2d5c11d8613192e1e5c4db876112322c5c59390a288f7001433089cc8617011c002866108f627cc50287611242234448b8aef14720c2c3098c29049a19bc0b98717192e1e4c40f86fd145e380435888f119aa29f67d285f488f705cc0238a7d057a1d8448c891712422d0c58b8aef11a21e5c1ca81ed08f616045768a2694fb05cc53e481f8ec2245c57787970b02207a53ec2bd0ec2246448b892116862c5c5938aef11a21e5c1ca81ed15da16044ea417382e6277241ec5170a1e01ac60047dd8d7229f2138c229206e2fba0b9c047000a19840ed856b02e637643ee8dd713d628cc51c87611232247c48b87ed154e2bbc6048c1310f609dc2558ef50822) (ReplayFast.packedGroup 6 0x76c6bd8a1d1222325e3ac89b2943b18bc038866d0ec2246458b8cc50c7a06c493d4937a2560d160d78e2084eb355c03880050eb20d1413a89370cb6482249bc071068a291c4f98275148235ec65d8a1484eb355c3178d6b068a00143ac89b3126e25f418c81c113920acc5178a050ec235ec50e8917142a0e641cb8a77172e13dc17d80971882187430f87cf1e4e09d42964937868a001403887591366355c31781db0cb635ec6b5891193e6285420b8a47145e135450287611872247c48b8099012a025c4468aa7172e4c5421c8c9707be00542da8a6b0fce36e43254345800a01c43ac8d571ade361432d8d03122235ec3b08919122e2c5c53b87851d5a330c3c08d2306e2121c49b90fb068a352c6458977141e331c21b87ee9a47245c53b8d3b12221e0449b90fb0566348a488c911138a1b844e14d8580e21d8448c891f162e2a9c6818d7b24ad340e6ab862f000a01c43b08919162e1f243d78cc51a0535ee3ab80049adf01c46ab862f1ad64d326b6c61b1ad9352e5088a3d135e352c4bc4d6b8b1644ac79a8e2104a61a226b3c473117d358601c92789aaf277c0388d2996161d82674c41b18fb10645554c75835a0182632ca8b04aa0e425c5c14902a6038a585c919162e275c3c086a113b524563528c23048a1c72487c11b0a2124261598fac8e5f482c97f89ae8e5311b48cb43c18a62140453542399392281450a89b309ee24220c6ca05142a2f8c4cc407193ba063432a8653000a01c4397890f0b56179c2f485e30e52245411c86d501fe1d6401e83af06c20da41e0491599d200f2394c0050e5e1ca42038238921f00140c68071122a08e43b08691121d245638086b320122e4c3448537046200f4483c3b118e91cbe3d98b20880f1b248954071831a194c00280710bce17a42ea84070d8a1ecc60a8a8d0b1a096c2778b0b0e85101e0028071031a194c2f185ab0c5e101c4ef91ff1842231436a863c8e531c0448344078ec2245c5cb89cd13a23a744e74071831a18bc00280710d8a3054546825f0c7901c60c686530caa001448a80710f5e1c0436f87570eb21d8448f8aa70c1227343b0891f154e2e2c4ec4071800a1d5c3ac818d0ca619543db87290e5e277c3b08919123e245c57f8b17154e2e5c4e689d1234a01c469489d50f021e1420b8487049e276430d8b8b0c96101c37a81f5204609d2038c9d10ec2245c53b8919162e2bfc3c2807106d2016c52b8c251aad1cbe4ef818d0c5e1cbc31e91ff118b06cc8954729831a18bc002872f0c7a1ca43ab86530d121a1c4628253030a11d48ca800f18ca44ac03c80590ec2023448b8b97139a274439b89ce922b063432a862f000a1d5c6838c7d139229044be8761142a1d6430d89151365352e30d89149a47245c53b89191a96348c6ab4c7d800a31f40c64071857a1d8448c8b170f0a01c41b4830f05b9357e246857c80e31d8448b8a771a761d8448c8b170f021e14127891714ee2bfc6a5869d0c36355c5848f5f184a307c3f787eb1ed20ae415982bb101201c44d04d57937607d46c989a29a97331c4bb89ad0e96287269dcfeb12de0c644d24c7d872a19543b08919162e1e141b4875914ae31f2691c4f71215341e38086b31a0748a4679c6891fae18f2675ca8d0d9a3fe2674c72d1a8603fc7c24b1b88e62c6a574c6b515d12136159836f109933266a18536831b06344ee4cc793fe283c3b089c31ece26b248ac91714ee247c553891906320704159891499830acc44f85010a062aac53585b919f107ee7ea8a8c831b06340fd8005196f2a3436683831829328665089ea996b29ac3254aeb8c960bcc6204a7f8a0629aa0f7ca910ec506360fd858314fe198400281ef03f616240c68dd9151a3f546cd87570eb2434465a89d094ff00140f781fb0cd629fc2f385e916162baa65acc1f139d32864fe8e9d1419326e4de89b924022f6a575ca8d0d9a2baa53fc00503de1d5c33581fb0b121d8448f8aa7031a3764546823b0d9a3f543ac925d21a21ce457586df14fe27ac5c48a0c94ff1d8448c891f154e226c60f8a0f131629fc4f2489b93ee32944f14739807200ec38383b70f5d07ee4ef818d1d9107be0c680050f6632220c6c1ef0d72018400281ef03f6350c07f8f850d6a063444d8a930afa355c39c489b913607ba403c3af100d07ee0f786b50d2206343b089df12322c5c52889b683df07ec00281ef031a16243ac925d189331243b141fb83de07ec8954aeb951a163415184ef0e8507be0f78661000a1d5c57589d6992f3a745024ae995d22a3263ac7fd001d07be0f78a8d031a369448c8b17077a07bc546818d03de00140308d570e0214dc3438ab1091a065a0f7c00503de2ba6014870111be095460a41ef800a19ac0f787010f6e13b491a41fb800a1c04178418d83f6226c0fd818d15d23086014912a95d30014574802d23292ba6017870115d209545454ae9835a38cc34382e108ea49ba0c6c1fb225600140fd8701031a1d64344825318cd07ee00281fb1a861a44574812d025e0b74187890f0ec507ee00281fb15d31ecc88541fb95d2001463a866b184204bc0fd40a38146003a647c563089d31d63308ae918ea001263ec99f136e3a344b44c7583de1c04610812d025e1a2484382e098b706dc2124c5980ea003a610c1ef23292ba60028ae917631ae40304ae98e02))) (q (ReplayFast.packedGroup 6 0xd1c331829503aa04e42bf87531bb24d648f691c1040638e445c8a5b15c1080e52489f5142e18c452d4139840a0ccc33181d50272080c02983f70dba147c5a64139840a198c3a9833303aa30843348139001e068c8a2858722562a2488c9241215a319209cc07d027244aa334c8c7068a10a21a3c2050ea20d1a227cc69001d0d1e14a81d50a4e113c1a34305860a28ea1a3c9e113ae38e44ef8caf068d18c671c86e11485113e0ea8669040a113c02983fd0dba09843b98a88889f07546b482050cd2154c2bf80d50a42006c2c3912b00fa1dcc31882db1512095460e849f0d1a113c239842a8c6309840d387a4852b348c14a446993fe11a44f14181882e13dc0e0818088d327ec47089f6852b35a414a4347947a25e44d7922f08d10a564ef8347040a324432c865703aa15ac3aa863118160a544f289ed0c3625aa14ac9b71c721f642f8930f1286283c3048c4d0529250e67989d88fb3271451e861b128518c695086311c721f6430d86951b8a36948188d96852b1e4c3ca8ebf12060a52679c61b1a42238c5538b170fda24fc6958ec50cf91f668f68a0f0e92440a318ca112416471479c4347840a1d4c64881d501fb08143aa86590cae007c31787730ee20d1c3ec86310c7a06ac887847308da33cc0178037001e049403c80fd2042371e05a80589b8b207c63b4cf38e2633ca6dccc4b116227ec4fb85b71d6d36161f589f49af7096412d82e0992332444ef4d5787d635ec6524ce1940e27d41f5925a9923275c10287511921331e76d8780992307544ed8a25995e27824a1c979135e1cbc78a45278eaa08120eac2050ea227844ef82050ea21944293857f0ea6275c32f86510cba26dc00f86770eaa03944e889cd12d2105c6b9894b03aa267c18b906113a9039604083350aae0392472ca2511c5075620b86130e9a0acc5cd89a90b6e2e7498481d5115d149e10286510a4e275a0c0c841012a0c5c0c088b68a4f08143a98527139e184c4e884f70eaa4344408c803125e49ea293c9b7040a197c4088ce10cba1d4c3aa89cd13a235cc30987bf082e273c9a288e50dbe149c475896512862c0e1598f4891d70fac4a58c91133d149e19a85270b0a3192293c613082e2c0c6c284f71346355c60188eb154e217449f85271ac92c0e3098b0312da331c4d14b0387d60b7416d805b03162c0a670c2050cba33846b489cd1b7227525cec417173936e64e78d8913a1365e4b98a0b13f626a420b84f7198d36166f7896e9ad31d4c1024ce199c20812408cd851a4608143288dd90cba204452783490ea6472c3aa8f829023348c40889e094b72e2452d88e29023081432e86510cbe348c6c28d691b2e1d4c45c8db91386283c51485b7102136e6102865d1b0a194432f8d231b2e37643a988b90de2476449e936913a122e640f88b89b4b26f45c48aa7127e4c8a6cbca3b13821d549184c9180260e6c18b8c909b1316dc5a84d87925e1e026c2c57f1ad308143288d230cba1d4c6ec89cf1ad2285452789f31472105c1a483eb0c8e35ee84d88e29ad327344eb89cf13b227441f58d6911aa2b2420b8c1313c135be1f591f29aaf44044dd496b92d627b44f189b9134213dc8148cbc91cb23945c445279376268c0fa82b305fe149c3ff4d559bae28ea6a5c9ff0de2281a691c7510409340e159861309ee1ffc3a78ec3154e0fb41f286470c922e3c20d81c7155601445334cc7856633167328c029987312c3264a6580d62992431c86306a1081610289dc89970bf44c243d9897a11e213ac1b122e9081613a858307b218bc54686d1089200140388275040a160c1ec8d7b09961d646cc891f154e323e4ed8969133e497c4ec4b41823a05b250ec9db20ee275a1ecc3d900e2199c13a8a8d070e06b498e823b0b1208140028757168248cc50e8761122e2e5c48f8aa712322bfc6ec89c1138a26fc4dd89c3133a26f4900869307ca1b845c78a7b15062b647298aab0b7214ba237cc1f13a10d1601c800b08de04242be420584ea01c41028667000a1aec317863d019222ec3448a8d04be2a52102c275040a18bc1a28a8c840b09d42c18005040a09d41ec879d2215287650e874d05660b8482d89a297c3184c4eb4939934626045f089468ccb184c4c84205800a09d42c480710cca08141ecc00504ea162449c90d124ba1d5c1ec8c8e943b273c4eb8a1d13a1323e4e089bb137a28763098c1e92731d6400243d993ae273c4c289d10c260ab460f42058eae442c0028a8d0b1a1e243c581ad00a638cc49c803909e60f64463800f05c20b6c03a8205191d24e696d89379ace00f2488ca8d0f1606b498e427593be01c49a689df000a287436f82751aae01c449c857f0c5e1d643ab8af500c218f411d81b31b32365c8688919126e366448c8b1725ce1e0435387851b2e43244884a1d84ea355c3178a1d15eb161479a4a1d8c7a1a24129806092cf1c2c6aa493984ea355c317834500c109d6038893904ea00143b0891915ea1d649044939800a1d5c6ab865b04ea01c497549118ec2245c53b891f154e246457f8967137626747528c1f1ebe24e213ac9df1aae244432d8275000a1c34385862f0eb21d8448c8b17007a331431e8fd715021a3423691ff035606cc007802f020601e402c812f013e0cfc16e49399e661fba49bc9bd1272262a488c0051aae18bc038866d126e) (q (ReplayFast.packedGroup 6 0x222471c889b19fa24f440188e189ee2de4506489ba1a2250c5bc89c0911328ec50b8a311b5622244fa45ff940e352c44d89fc89b704242c681390ea2112c4548f25239e2382225cdd90ea204e43a990d1136e273c54f89d109ee227c620893b114248ac288896100d2266a09cc751021203f43dc8e0d1c0e1d54065c6b50f721e3454682551502160c711875304b63544215873f0e0a097c2ff81391a2e157c0eb877d08a6032c068868d031215e496941398f721ad43c68a8d04aa2a042ff81d521a2160c711875304b63544215825f06d2163c04589b7153e1a342bc86770e7e1b7c3a38a8108960c3c3ba845303e20624007913900b202344e78139131e3ff44cd41398272136c4a888a510ae1d2417c893888971df422582109c1b04242c18755021207543dc875101fa38347118e19136d388e2c6858f151a2d243c6825b1c2d386668b86769c1b1d4c7064e178e8e35442774e0d8212075486887510f7203f44db8a9f1c0e07543dc8677139e37642c78a8d16920a8c3c6873f1aa20da412f86df0e2a0a34104830f130a254609c8795127a1fe440182cb09ee01a44a84e078b1a1b1479141098ea604226abcaa90c9930f661e8d569bb706c498e4c058a0630126dcc6e71b7133a624b8636959b13dc2db904925ca303a084c10913bd213e6ed8acc8a8f157442741098eaa26dc07e854719d204243a88e07139e27444cf89e11bd213dc8248a6e9c0f1d4407e87bf03fe2f244db8d738eaa32444f08d730303273c4e8899f129627340c08968992306c4199900a9793157419a877c85a301a445287f91072324416841098eaa04243a889b72192267c4f08de91791042667485470eaa0422566c6b30c6e18e42458acc821303f43a881ff02122742427c3370ef904268688def1a3a462c08489b7139e252c4e6899f130a432404a8313109d04263df855d0efa0cdc00f80dd02d2059c36a81090c6e002c5e14def8afa018424586c90c6d07fe3df855909da1df430881ff02d201846f2cac10daa09643a34ce999d2277a6edc6b30c6e18e424581af034a443a6ebc1ab157d35a62458d23a5d23f5c3464ce9936e03f42a38751139e1d544ea8bab93a2267c4f084f720922eaa5b3c9cf19d2348c35987490c6e0f745b34ce9a3f6348a648c18b1c492d9e5b3927a96072f8c4a545478a8e277a512c4f70c2632424a6c7bf0ab21df44a681fe8a8f275c2a389db0ea22892475c40d098e11322a3c7530eaa26dc4eb8ce90a8e2c0c4e88613139e1efc07e84f711d60cd4868889f11c625346b489cc929b1efc2768bbf01ae3ca422a83d506b123ae309830f0f7e03f43a881ff11d625320ffc7bf09da1844094806102d600e401b81ff1b971d1c3a286b90e292c0e6748547139e03f44e887bf0ab215744a68613061e1d44475cb031ae6372486882b30666268447589649b9313dc309889f10aa238c54d8d691341151e2a389b6929b251c159894c8a8f1d542a34b039b5627d450b8961136a105c581494d8c2625344a884f7192339946b4454793ae33a407e89cf0f7e1df42a385590c26267c15989d1139a13dc6484dc58626252a6d2d0cd13a133a63a88ce907ed365e717893c9b1328bc513923d146135a627b86130ffe2a741f58ca5231218a436f90ea823f015408f80869aaf1d3455182dc9a47261415689df24f624bc556880299d31c5c3aa875319d133ce3098c9099d327544db89cf13be27846b989d116b641b44eb420589360812670cd430b520816249874681fb03f42c482049113105c26a888899230fac4f24b15931226444c58bcd130d2ade4eb899f12d2184c0e0819903d22adc62b452780160f642be4205840a1d4429348a98b1a2a3479282610f19149e07e858301fa081429388718cb24a343b5881f90e23952293c0fd0b0608143a98527103e081445486630cbe43444a18b79138227ac51d89fd144e28344d5839b1921250e5008a350c262c52454c527040a250c32e88a896f3184c52d89cb1336285c4fa8a0714620ab41f584d52311226e4fb89fb16f2226a58aca11238a46dc7b049e59daa143a4a1c0fd0b06207c441927f0cee26f44dd89b91b1226fa40fc0fd040a160c29389e51286198c6b481db03aa0af44b5881e93cb149c10280fd03aa271451a89430c26198c6b48b1513dd207e40f935892d7338415e910b0f76207c4f58a3b236227f46f98a0c903f2784373881f137a26e44b589be903f1b9c3098cfd127a22c4625889b0c8e1924679881f13ca26846748e3099e7222c46c83eb158a3a7c314824d02ea0acc7a6880299c307544e28a3513de184c58ac1d5135e0acc5248a010e5e482c50888af162a3a7471c91c50f76442a648c4f717392d362db8e9894b71b9c4e689d113aa25ae5bc8ca49287081407e81d50a4e160c470c753115122e64ff8a0f1c7628a2138c9b713c2275c4e889cf12d227644a583e30d2609c449e48a9936e27544f089d713a2267c4b48de91ae616dc88941d58f7207ea07ec2050ea2075407e8205192226144db865925a121369948a488fb3338451d47a5947227cc50a8d570cd3291c3738a4e837306e4111887520c50fde4ef834793b628944eb418d831a257a14ac49b0db9080e350884c8273281c50b88a912c103f61028751040a0a5409c857f0cae07543a980fd26a504e61028751040a) (ReplayFast.packedGroup 6 0x276c4e789d50ea227846f485b70c2613dc64c8419083631844588c4b1c762d7c5558e3e9957105c6554d1391ae2bfc6894d71807a241e1d8890699d72ac4483803d100f201c0838f84920f04149b180370bd2241c61ec47500ad201e386822f100e11d4347409b8ebe0b4404d87b919d5026e4c289df13a21d444f089cf13ae1c5c3af82d10686275404d906d16b6396409f8c3d119d026e27b8b1120da2d6c607827b01362e426a7c7970f260e5436f8d8c81372d6c2db8b5109ee2c4430982ab100631041d088cf11aa026a5d5c47524992b865708a0c90e34ad44d945fd81324bf2237d247140d011e4db89850bfa011c3dd881e808f1d542378bab008e21c44e889df0b5622b449d8b17127a22c442b861f0c3a267c4ed8d4f012e1f2c7594d4f8e9214d432190e688df1d542374c6f939a3a744e8446f808e16ac43889cf08de27425d5c0470baa174c3df8651179235cc3df855909da1df4801901c8bfb27445f085fc959b49f44eb4871808e17544f045fd939e011c2ea85ab0eaa17f2237c4f708dd213e57f8b17208e30c2168c2d113b90a7635d80c903a20a720fdc7b303f50b464db884f0c36184c3a58749008e16ac1688bab0ea2261456689d710e20a746fa8a42959b184c3a489cf13a2275c3aa8a9f13aa27844ef8b9d159a195c4e64bab8ea226140ea89cf0eaa184c4eb865113aa2eac4ef484f909e26da61ec8b11c752eee4b4925f133d213e42789ce94a32bfc58b8c3d113d213e02387510eaa16ac4e885fd89ee2784237cd71127a4884401444b865645ca168c9dd019711bc065844b136e160c2d585d5139e1d242e982bd0c26186c16885fd13c222b438789d7127a1964458884f142a3a744f9484f915a24ec58b82bd14a21a4431b848b23a228f45078ca313d917f64eb8651109e2762168c6130b5617544e785d30bae2eec4f088ad0e1e24f42fe86630ab21df468b830f13ae27444ef836f05a2252a5ddc61b17c22d9c35989d896cf17fc01e48838efa1d5419c45ff8f7e19742768bba85270a846a740cb88de112c4db80cb13a106e635d84db1fae1a22065c751057a032c33b87490c36184c44182931b8617fc32c81b92206290a2ffca3b0bfe28d2149c2bd0cee27844eb865905262762441c9cf0c2616ac63789de81971d4430982bd16ce365c6ec88830eaa197c0654b67857a19dc32f82bd13ae2d9c4ef4c6f93aa1d2415e927b18de24bc45288b107a214b2672c74519ca1cfa6e1c55f0032198c6c785ed02aa052c134444b889626da6dcc6b32451112e23789cf0b561d44156875513c2112c6ba4d978f7219447034d699cce152a6a7c65f0e7d3346280841919a1352e2ad84ed1a9d344e6d486f9150a340e03585108df31a940cd8ac28def1be437b4cfd8f1e48aa61fc5f102253076198917a973713e42b946318e2e18c25bcc5891b852dde3de8fd519dd014671b8050969b195c8df4b29820e2dda588c41b17351a063418680955f00b48944aad8382448a0e1c61f0385296e0168d1292d7142c94a49518c36460a06fd16f01bd250e6e18dea82e700a40b948078e1a201a488c4ed21a511fe23f8aae91c30af492e488b807643fa444c51f202520e61318ffe8e6b2a143f58a6703861f2a37ace9b07e1136e35d863888df011c4ee41c38dd6070c32444638dd2299a1e9c82707a614b42da846284e31bd40e3920e82731acc29b410988de2772023c1090b061d4c09c810904e21d4485b804701fa06e426d875513b61cd43738cfd127a222c62589cd1b7225ac4eb861307d6315c74f4735937626fc4de89b9169a270226dc4db0bff222452d89fd236237cc4f544db8bfe26520dcc6bb0c6e35a431c404784e20424023910b03720cd4546878b0f120b7416d807504a6069c59441b9a16e04e44ed8755136e273c4e886e719fa24f4458894b09b6267a023d0b70ea20424138813901fa011c0dc829393b626dc37386bb0c6e0f743aa89cf19fa24f44e888a511620a4c41c894a837306e49464047a16e04e44ed89d7136e1b9c30989cf130a27544e885b7008d0a7635d80c90c7106e60dc86bb0e6a18e20dcc3370abe1d5400c8d170b1a163c546878b0f120a745888c1d0372115c1c7868c9193376444f48a9881a3eea26dc0951c762752149c98f128a260404a8e3a84e3042426d81390ea21e2c14982710eaa1d4c4db833513c238e467e893d139e229416e805b184a2742138c29309b604243c48a8d01fa09c444dc1b30c7109c614984db021204e43a887530f7609c43aa89b71c72276c4e789d119fa2504468893d189622c44ea84f70b6e38ec7e5852d099a226c61b899e9137251c4ab8c7d1f6509c63dd8dd9151a08ec51d8a17140e272c4b08a43146236ac52486310d26226c4da891104e1226e68185b9187d0a4e3aa82929113296c50645ff938a0ab44a1444b9b2e2742149c109151a136c3c487bb02721d4407e844b11121d4c4f089b71c724a3419b8dd921a233f449e893b10061cbc149801911c217fa149ce3919fa376449d872f155a27ec4fb89ff13fa16dc149444b8ea2136c0848789151a1eec07e844b111326dc33b81af0c71112e08484db0f76112a26dc1090b061d5408480fd0b1a163c26d8b1f1e45136e084858d02721d4407e84db11120cd445488c90ef922268688dd9251a345c3a989430bfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d1c02b87fd032e07b46f5800f26c603fc79a81df1d2937ae23a806110722dca3eccacd0fb1370e5778de90f2936268dc89d0871b105c5a241818aba06020fec0570b0600e4082857d0b020184802848b02920e34674846f0f4a355491d81fd0f01355695b822910720d92674c63b04c218da438c8711369338661e81050ffa4d8c0074c3d806e00e461e4cc99e220182641c2a1039e083a23dc47b06c931e63a3873d05060a92628c58f16912fd65028a3913e60fac8e64bf38daa18da248c45508a612442794bab9bce26da414c829033d2e9615585a89733433c2be4b7d98962d8a5b4d2af18252cae4cf869b930a25a434d89d8953b26ac4d68693135d022e095808a94db267c4b0c2ab1309015e3a9805691e731e445648e784c60e4a453c49908151f164738b2a86c70d8c5b945a998a21e52145cb690f090756439835e831f419460d41398afa03fc2d4405780ae274204dc1b1239d015e4e78751114e04e404d828b03aa015c4ef84f71bb227543e2833513ae4d7c8668781125e24a446c88a515de30c46d48c2507ca0114479897f12c2019c0c748f3984e2762453c751139e026c14581d500ae0ccc09c87c59bb21f1445389df0f0224bc46c88a5184a016c64182de914f1f149af89de8f8b13dc6ec8a27147628e46aa87c5181d1e664ec8c8b125e127e6258bba85171d4402b8139093e0a2c3af82d101360e04004858f151a069c07c428b80ae04e4145849fa47636244ef878112522bbc4f083578b6e22b2145c75f05a2026c1c080570516041c81b83b51e1a094c674878c85171d7c168809b0702015c09c828b0eaa273c1ab80ff01f2062c43981b7203209841ca878d001e15e44ea876f11e6016c24f8c250b6e47144508a43136a25fc564925e893f30945cc88a1114e10345778a9d07b60f7424f8ae31475127e71c879886af0ed41b2802d005221cc221428b8ebe0b441c08bab239d015e3af82d101360a2c16c875100ad0b66118871323261c0c01e810506ca29b41bf42d5882e2e6202bc09b0516075409c875f05a21d5438982d900ae041c1ab849f007223d45be8079174a1dbc16a8773180e0a946704ba58e260d5c01c810711ea2df402d8ba505b52e6627b8b9885b31d7c168809b05161c4c3aa81d506661f7402b810706ae00e447a82d916fa473c02d8ba586d2273c61288a5125e2fca1abc107077e00f41b088390a6d0b66083803911ea2df416c90370fc60d5a5bec10700b235e459448f580ea027c02c40578ebe0b4404d828b0e261d54007934500ad1c4e382822f2325015e23a809b051607543af82d10e2600e402b85ab0fc60da41bf8497118e10342969223115d1c4e01e83bf199200ac0f6428b8ea20a2a16ac10706fe0b5423680591af215f224fc873036e097c81b447d980e003a145c1390ebe0b4404d849f04621c4c23e818911ea1d540eb828b051a20ea47ac839239d1c4e3af82d1013604e424f87130346069c14a88f48e2708c40048381203245141b280ff0d8203e495b88f4893f1d7c168809b0eaa2fd45be8ba505b60b8419a811f06ca0d84114822f077e127c01c800f0e2601e4394802e974b0dfc1be846d093e003c08382950afa3e9c8e84b7d8ebe0b445be81b710e6098412f92b706bd2df63af82d1066606b424f800f052a2e941ab8fa70bda47443f1846d06fd0d5e08387fd0afa0d5c2368b7c893f0a5423a849f25d23fa485e4bf58702442c5fa8ce98ede0b6a5facbab036e098495b8d3e975706b45464b558d8e340209cc75102712c8601580290db111a647f89cc82731d7c168809b027211a43288b21035610945604b2194a2207c5184a51805206cc5604a3186fe00bc07f83b4903f1b1c67447c594a224ea234c1390ebe0b4404d881f0eaa27844e789d50b6e391449e88b108d216dc27b8b21186e252a234c7c5066a2eac8e092a1146211a45004a3193aa13dc71c8c0f146224ec51e861b14a128c660785b7127640bc5aa41398ebe0b4404d881f0eaa28c4328813918c21acc3968639035606cc24b81ed06fe00bc5fa83bf0fc6003c03c8b289463026c3af82d11922207c3aa8b21168e07b41ca8d731b860c3c3b98a311bd6273a518ca31224225547c98cfc9bd713dc4ed89e113be1b9c8494dc386fe403416e81b315a535ce19a8d1e968f1af423692e923a23fa42328b46992319646484d1f86fe403416e81b300fe00ba5d5c6571a3d2c864d989a3135226d44d784f70b6e328c45689a10cae412240fc81f07022c8414e87550f1216342c78a8d019203e48068107206e1ddc596822125f218fa46dc63d00a618e204dc09b13a10d8e2bc8362813727543af82d1013635cc46d89cf13be26143a88baa9b2f276c37089d897571b7c27b862513c216dc37e86f11bd2390c4ec86b30272318439686870d12213c01e83dd115e04c45d58c310a5a00fc45086411e4e0abc62048fd91fa1bfa46dcd971642370c52488db1c71370e5908d9711b618c26b9cd73127a275460790b691b71aec59088da9ae7273c04d88a510ae22c462589d5130a13dc3a889e10b6e38ec5ed852d081a35cc4b48ea50eaa267c15583110132070404b82f707423c9a6b9c9cd1ae6252c2af8eed07ba470a6b9c0951c7d20d620c883499331a4434a8a29100e259c6b84c618ca23682590c7b11641026e4eb89d10136) (q (ReplayFast.packedGroup 6 0x40dc014838c83cb015c0c0837f09d6090a0c0c36106be03fc083887301f1022602981650196015c7fd81fd0686022436f87050eaa2fd44e689cf13ae27449b090d4811302242d58181072a27844e78797127a22c463741d5845e20ea0c0c0890b56014c0b280cb00ae3fec0fe834303021d545fa89e1139a273c74582d91279060611786891a8603fc1b3408980a60594065805703fa1efc04481d507520a1c4f081e50e62267c344818083cb0ea44f081e522d507560448053007610a40b280cb00ae3fec0fe87fd048649240ea875513c2273c59589d685b323646258d6f23e1090e3df806104420a7c3a1883906bd02260298165003e032c02b81fd0f7e1d544f0808905021cfc0f2c99f176206064e7869b13ad022602b81810eaa00dc7fd87bf0ffa02dc2c2860d0c0e022406e888283ab3634463800e83031efc3a2829f00c1014e0b281fd0196015c7fd91b5048606043aa81e500a60efc3fe85810b0a0dfc0ea844280a71c8c029803908521c5416c8581118e0dfc0078c0700c1079602b80cb03fa05940c08755236a090c0f284eb09ca00f41bf810506ca161403088730452305c07c41e59ff61efc0f282f1077e1ff414987430b021614030838d84c2110a178c7bf007210f40a486110b021614030855d0ef6305c22181a72459079616c858117620dfc3a18b9308fa0a920c0c057019646d412187bf03ca06043958755077e05243b88610830307941ca8057019605948da87bf0eaa0efc0a482f103021842178c34302ca07f406580571ff646d4121875517ea27840f283950e62018417889cd139e275c1f591f5127a477a0f2c05701963fec0fe8165236a0d0c0f286df071a1d545fa803d0e0627344e789d707d635bc46a88dd15921f84618860883cb015c0658ffb03fa0594237829300ae0794272803c83cb015c3df874317623cb4473835f1a7a123c006803d084e0792237c057087b0414664424382ca032c02b87bf04861d5421e83bf007204142378715187a0b64007858100c20dfc603446fa2d213ac1bf836521c6095c030443d80ae032c3df8243179205940fe8ffb0ffa0a4c21e838d007a35443818f2d00c2021c52d443d892a1cfc1bf81ed0db63cb413080f88487059406580571ff61efc21e88830eaa090c1df8039020a15f4030860722d2372c38a868504b60d9221ec165003e032c02b8ffb03fa0d0c3df855d0eaa2fd41218395077e00e40b3815301ba16042c280610112305c6038d4306d2096c39f86df20de42da121c243052710f4152424385260e3401e8d51048601821c6c03919c21c52149d169092a139475e900482cb032c02b87bf0cbe151c00e81650ba6175c01e82a105260ccc3be820f0c020a343a242938196015c3df87550cbe151c0b285d30bae00f4150801d03fa0a4c7c38745098e273c4cf89d109ee17ec4e68a2513ad0a4e7fd87bf0542197c1c68293092a11bc7898367045e3cb20b2c05701961efc32f8547003a059415087a5066631d410847a581960594150803700ae1efc32f8547003a1d543d28f87231a0a4c10587ab84c201823d2c0cb02ca015c3df865f0a8e00747fd82a10cbe0e341498495200a11be07f802f11ce4dba1c6c03700760a2471e836706be1eac105416580ae032c3df865f0a8e1d547fd816506661df41c683bf0ffa31d4673438d8072018430382a31b95059602b80cb0f7e197c3aa8ffb02ca0efc01e858500c20a8c6a8825711ce0d7a0b2c0cb00ae00e40b28715020a197c7fd87bf0b0a0184151873f04ae239c1b2416580ae032c5d88057019605941ca810500721efc32f8547003a1d540fe8061054608a46e5873f06ca131c30386df04be1df4105830f037642dc1c689cf13a213dc5d2846e8bf70aac237c945130e264404a841707d6221a1c6c9a5134626844d58947071a37220b2c1050f7e197c2a387551ff602ce3fe80b302b2059478941fd80ae032c3df86510eaa07f42e985d708de17ec01e87a517723e1c140828716d61cfc3648b229773318407f811f0daa296c01784eb17722daa630c36106ce0dfc13e8b6a8f4b175c32887bf110618043d28f870fb30a043a245fb88de015c0fe85d70ba61d5406586510f7e2f2401e87a51f0e0a042fd87448f4b3fec3d280ff1582077c84a47a58b0a3c4a237c0cb00ae07f42eb85d30f4907f63aa80cb0ca2015c3df81fd08de00ec1df858500c21b546a8843d84a210f2237c057019607f423787550fb231842c0858500c2305c7064c6198c219447fd87bf007a220c6f780ff0daa2b040ef88bb06be181c8b54c61803e19447fd87bf0aba2f246f780ff2316347456080dd03be22ec1af8f87077e0a0430687448fb3015c3d2c6510f7e151c00e803d05422dac2c282a10ca21b540178293035e38f4105446f98c21acc5c98bc283fb194402b81051bdd032e02b875f03fa011e065804683fb015c0fe85d70ba616ac2bb8583197200f423787a50fb223cc1b4847a9973015c03081fd0b0a15d42d58d5b13eb08a479a868c8fb3285c6d589f5149228ec5ed902b19711a063dd87c48613256c657895683fb015c2c181fd0eaa0c2423787a50fb2160403082291be63e1c1df92b71aaa1a044894df3832e401441c85790d190c2602b858303fa1d546f983089c1b06cc22143098612277a6f9c0571be60efc57a92289be7) (ReplayFast.packedGroup 6 0x241448c88d7057a26fc4de8713218627044ce84170b6a1c8453d8ac316c21fec122882d09a105760f284a50f4a03f42c48427080e00f451789f3142a291c09884d5082e1d8448f8921111a2a9c27a88d1262a10e436f86e90dd60f743ac87fb19aa26cc3f4912b1ad617e411d8a390c260fa460187eb02ba00523d2c75f080e0794895837d005a065c1d885a9007913d65538a2f13e628545238417194a13545d78a38884f12940f28473068a161c21384f51a991d7e3af85890ef71d6452a8c488ebf07942c4875f0e1633aa3afc75103ca12942c487c90f5e2c6c55844078ea2079438684a5100e1d5c2c4875904ce1f244e687af24521a44203875f13b61d8448f890512322c5c82189b713aa274475985b919a91d7e3b08917172e247c5538919162e1c4c4e889db133e3adc67c8eb30dd22a92391c61d19a11c4e4df891b13891b6e34886d98ec2246446b86d88a4f1d644cf44a583ca179c2ea84a50e021d44038858b2256161c2ba8d4309de1a2c1288740894b1d444ee85d50b5627344ea891b13b511be3b08917172e247c553888d082e33e42078bdb086a3ad402680990e92129465a43ad9d3e26ba0f2c57f03ca0a7e3a889dc83cb1d5c1d6829f03ca03f42c4846f080e2ed42934681854606b41084527a256294406644078b12277a1d6c589234a07962c3912b0b161d4438985190a3e07941bf8a5b0c0e4aec16e83b1075a462c0d6816d003e4e520f2c7130ea216242c3912b053e1b6c0388723075a1cc420383fb0d02003c08381e50a4e15f4258874104a2096c81b47238ea201c414f87fd0eb21cc420383fb0d02003a389c7510b12161c89586db00e21c8c1d6871306fe1d7c20388c50c7d1d7e5488765246e0c3c79747138ea201c4389473194aa07ba391c75100e21d64389837f14b60d7c040822104a60944112801d2066319a389ca550eca246467489348db716242374681835218e214fc75113ba1a043a880710baa179c2c384ef2256162c2c48a930e120a7c3a086d519111b667cc89d685a70a8c10882610e8108ae01e822b05a51a063a885e30baa1624975868088df11bc4ef469b86624492340ca3f148a292c34a89f1142628fc51688ff148918d60818b98840728dc525897b138e26c410189968c171a4c7cf4607a5760df412983648c0b146c02c457b8af640822fdcf1b0921174e79380951e3229ac83e45a98e162c6a2bdc12902d9151e30982ab1806066447243b79ac20edc5a9901a89bf01dc2904495907209845c1448f86662a82234c9db08d2276223ec94b13a227344b4840b133d11be4ed89d90d2a11a64ea846913a1110e20584170e922102205c41703820c5c04a908918050e3623a90c6868b15f40918344824b04940b64363892613ca1adc49708150bc650689ab11da255a16cc0d7003507fe11486b90d1107960838d5f182d077e23d8b288303264415589aa8197163489e8a8d0b1e1b04114836280a71d4402940b3882e3dc2044c7bf0cbe151a029c753008f015c3af804700ae014c2ac80890f7e197427687550166032c2eb81490c2102ce02b805301121974059865d03fe174c2eb8b670d920182093c12706c1032e7c387d9077d02ce4a685812715022602b80b30112032c0c0805300ae160c0ef8b2103ca0dfc36c8e0d04ae40da0f2c58100ad077e32b835a8303015c34081e503be16041bf86dd0052301c1c640cb8196022416c818107020fda16cc0cb0112015c02985590cae160c16c835b0886139c1ff845705e2006a221c37f09be1b621adc6390c6e06ac0d983ff14610bc602b85811ae50b665a381ec8197022402b8053019627846488acc8197156433183330efa1eec4ef40898112032a147c1c10b51022602b858301120e544ef828f13c24d44307428f80ae02240f2caf503bf4adc03040898112032e02b80b38b060fda045cb7d125d022602b80530ab2195c044808b0036220c059803b0c164072059c08b0112015c2c180530cae032c3aa81d7016600f42e987fd03bd032e02b85830195022e044805700a6195c3aa81e5006e02d4147810700b2022c23d428f806e00ec147800f0396069491f428f87ea33a40304287915a090e49e88b103fb273c4e8899f1f2a252a0f2c05300ae1d5404485830cae032c059803d0ba61ff40f28243034a2c840fe863b1a320ffc631802e84872fdc0f241fd9642239a0f2d2bd0af502ce2c185d7020a02ca065c0cb03ca00f2065c5d719c1022602b858300a6195c04481fd0196041c66440cb848608ac1af8367019603fc473863884874af46fe41fd8cae1d542c1843d03ae00f42e987fd03be160c5a3803d032e174c2398deb10721ff442841e588e616144fa806083bf077c0fe824307ea0ffc31a81e5001d090e84a863a83fb425431c41df83fa18ec31b8b2103bd07f61fa83ff001e032c31c81e598c61b62065c8bb06b502263aa865700ae156400c8547066e1eec0448037204218143fe80b72421022615381d9034a34647ec821080a7015c3af804700ae014c04480cb05120a3c1af81658b020dfa065c05701961efc0fe81650112014c0f2839505020a1c121871305b213ac398837f164639d40c589e11bb2275c4e689cf1e962b1216cc0cb00ae3fec029808903fa05943df81e50e2645ac7968287107240dc3d580f88487125439f837f1646))) (q (ReplayFast.packedGroup 6 0x28d4513899112ae28e450689ab05e21294759431b92fa1a844bc40c5938a272406289c0845b276c36c89d70d42277a101c29f0b521d440ae807708020fcc1ee829f0b1208b4483800f0eb20e9c10187570635080e14f815d00ee0fcc116800f0eb21624483808b0ea21d5c10143a7948a28dc52586a1074d0c6e895823b026210041ee87611232247c48b88d7162e21244828a77172e0f0436f831a840703f420083fd07ba15542c585fb005e00641018d991232247c46b8b17154e0f0436f833d867a184c971862d0332432c3d1892512f10f0671986911f3226444e08c81147108b62c4875102ba01dc20083f307ba0a7c675800f007a08b438686890d221b641d3c997138e28dc5258a631f3103163508fde81171d440ae829f00ee17a42f3930107e610041ee89dd001e1b6c4864077853e05743a884cf2256161c2c4807701aa022c005807d0a42150406280fd19d206841c683a70e160d121d3c4f30856109a1c6c1ad18d20da49298e02834320e489340c5900e16a4594408b8eae057403b80d5053e133c2c4858722561d4404580fd03a633a427980c5007a04c40d086df071a113428d83a6871b10343ac838d148a28dc52586a10c261f921c6c7611232247c48b8b17154e29dc5cb838c874f33a44638451084e003c0d6822705be07c40c4438d871a191c3c0874b0c26430c51a84f5144d0e365b18a38834344ac2c58bb3001e10ac0d38227089a2a2c5f440c5806e0e3421584c9084d022e2c4829f100e173a03bc4cf00ee0a7c2c4912b039603f4674875702ba0a7c26780c5001606842c48077039603f41e0808b074d0f0628d8d830afa11cc24484d081171d4414f84cf02ba03140d0858900ee072c01f912b04761b7c385808b007a04c43ac8665132e292c509895d253a26c420c841b125e0c4c04a8a6b0c090e9e3a8829f099e057406281a10b1201dc0e5803f225608ec3ac90d1090604c40818397148a28b44cb89c7146e292c509895d253a26c41b786130d4224bc49889290626310453d885711623c1c28081930ba50e5e3ac803f0ec217e41cb8919122e2c5c5cb866500b202341e092e7124a0e9a1e0c645148e28544d986e90781120e49b829e872f43443b08919122e2c5c53b839725ce24944c189bd129223b44ce4397942a257c4cc89b306422a6a0d0c55509bd0316267912b072e03f46748587053e133c062808502ba15041cb81d309e61d4403b8589225608ec01e813103421b7c045840d084e076c3ac8665148a265c4e38a371496257494e89b106de184c350892f12620c4c5e98cc71a0a29ec3fc8beb09061f42332c7611232247c48b8b171092241453b8b97063743443328bfb25ce1e144928983137a25244ce89c106360ddc7ee4665a1a2291c5178a39139228544af899913660c6c70f832114f1022e3328761146e292c045929c8ccb246448f8b17154e191c309833d946a27044928a3883431d442c484cf072e0a7c0e9858709e603f4895815d0eb22ecc215800f084e38cc0d0825d067a06ec2fc8997149626c4509895d253a0c4c04a907a8c0b215c83e45f98ec2246448b8b1714ee17e49738925130626f44a4899d18224de22fcca1512be26644d9832126f10e5e14f84cf00ee0e5a062c4cf00ee0a7c2c48587225605743a885550a42173c07e910503a61d5c06241d3807211cc86340c581fa016c279901d089a031400c80d1081a10ac00684751096074c45f830d0dbe17e4101c203148917e686887611232247c4248aa70c8e2d8c33289c114720dbc83845cf853e072e2d48d7080ef0a7c2c3912b02ba00ec01b88070e1a13cc07e87591ad601dc0e5800b0eae22fc05a842b0af2181422641cb853e00ec01b880700ee03f4386815d0ea20e34042800f0a822434215826104ba109c0e5833d867a082203bc0fd02ba1554290844d00ee0e343ab842a89eb255c4d58a0d06363aca268c42b0899133e3d3829e8993003c1118f08894b0e6418d44a38cb6452a237c1ab0c79113e1d7936e853f0a7c2c4934e84570dfc1154439890617ca21aca410c2a28e2213c667200107963708a830e3a0914268415d8ea227742bf81e50ea205743808071086a109c01c858b2256161c6a18e3309de1d04128825b04b22a042274427886a057421381e50e0212942c5912b1a8610e41a2ce33007611cc1a2800f0d1601f47eb91f8886b10d40ae842723fd10e60ae81e50b1644ac6a1803d25b6079221ac1e502ba2ba44ef442783ca1c04203c1ff22550fa60d98e20875b201c1cbc5a90b1235c20aec7570ebe079425287a501fa101c213815d007a1d64098878f072e273218dc09506363bc484043978cde15ac1f4839707ba231431d43978c4a1d8448f888d12322c5c1d68397142228ac4e291b71d5a10d426787850f020dc47f943978ec2247c446891714ee241448c8b17087211bc26a8eb3086a105c20a8cd50dd60e5c38d8d3b0d223c2a237c76112322c5c48f888d1416499c23784a30b9e23047594439937e32b44de43e98ec2247c4468917172e2a9c48c83e9142228ac4e291b7146a26bc5b08613056633040e081c5113e132478c8c051f6d0fa63b0892111a2247c553890512322c5c1f4843909aa3acc27a8a0d0d421c6c53d87f689eb105c62a8cb10b6a26ac66a86eb038e193221cccb1144d0fa63b0891f154e) (q (ReplayFast.packedGroup 6 0x1d8448c891f154e2c5c3708a83191605d451c42a1958206bc017423b85e6192a0e5c5b91ed506764ff8bd11401064648c8917162e033421a823881b30164291815d09ee072c16880d905e226dc4ec87610c36246444f82b30a4d0366081823b13b60164291815d09ee072c168810304761d8448b8b9712322bfc53b891f154e223449080fd04ce00dc01d856b033a19bc3868759136e27544eb899f0c2632ac6d482b315b227341cb80d3072a467c4b481910b72200444b82a105f20c3c06c9152854316e430984f70a56025c32582a114d50e5e4cf82b309ee261452a8d1314ce461c7c0419d93b2148c02c82d10ec2247c553826703390e3615988c8868b1d8408e89168397040c11d815d09ee099c40389d513ba276c4ec831b0ec2186c3708cbb0c4a247c48b8905154e2e5c56c8c6d106a072c19ec29f1c610c6e4ec8761123e2a9c0cec6e11506275c0bac761123e241448c8aff11ae41dc3498bff02ea1c740ee8245052e1f4442287d51056067211dc70900e208ea178c6bb25b62a3206cc019076d034e02c828509120e3c23a846d08563c94131844d0ac6034c06c82dc85430f941e9429f8b72200443f86f520b108ee3d9823b0502314439f42859b9e1eba131c48922f108ee38487b30f5d064627b87611236246448f891712422ea457f8aa7172e23447488439184a38c47418c371cf217d404c841b022e324c0c881c3000d040e0818a928323025c20d8419013229ac3b0891f154e246457f84f70c2636a40c886eb1f6508ae48c891712422d0c57f8b9711a233dc6128e831c6217cc2fa84a10455080e4e489b305661d8427b8919122e227c5cb861f1d0617f4718410382ba1d6408141d18d76074426d410380b216ac08188070bc60b443b08917172e099c4db820313a2267c27b8e310566025c04c8eeb1e4d080e02c85ab0bc6040c40382d104761d820f8cb1709ee322c30d8759040626ca093c72f1389040e02c80530bc627442f1805902060b442d58127139e1d8448c891712422d0c11d8b9711a238c44ec841b15fe099c30d89d503e217d467b8c25045704cc05d8c9283e31d6411c41278bc6016408182d103e207ec3ac8a550eca276402c81f1020607ec4e784f7122e186c08ec4cb136d040e4ee85e313a207c4081811d00e2049c64485e90bce2d54528822b1461049e14f80590b5607c438b89cf023a10b41338919122e248457f8b9711a23a0c71889d5186217cc2fa8439094213640998a70823b178c4e880590b56178c08e82d1139e13dc3b08917172e46ea08ec9dd0bc627440ae8127075e0d0c02c81f103f60af42f180710bd216ac27b826305421d94187811d0aee0d9a08ec3af050a09f43ac923715f20472150c4f71232245c4908b4315fe2c5c5cb88d1015a46ac6188cf70f0a1e0421c913284c71d8448c8917162e2e5c9ba91ab17b23282093c5e300b2098c16891a504c607c403887090bce1ecc67282a10eb2381c093426393ba178c4e88263053f1d943ac8a5484c707c413180590206273c0388919122e2e5c2f185ab09ee213c8d5426393ba040c3ac873082070ebc081423b922e2e5c74189d0824f01644e785e321a227644eb91eb0c2a042208ec01f0ac240840b6811d024d07c602c805303e108b66458a1484072b6463e8a828323106404c80970e6a3c9c3528191184507c64ee89db13b2178c4e885ab02ba1d8448b8b97123e2a9c7418e3103972a0c20d84191556149a0aec059139d040e5468577156503164fb8a011a42278a056c9fb13d23a745054059a256016405687010b16350c7198bb3018a1624081815d001e31943448fd718d105761d680ac820702b43a88589075a1dec4ee40c580b202b42c3858b1a864c4a056c15d018a100405640c58ea20164038912b19d202b63a8858919bd027e36a8b6c8117479c4eb40778656006464140598afe0a7c0ae875100ee10041fe809f0116031403e8589039603f40f88203045a00e4081912b11ea016428c80ad0bf60e3400d422d807a1c2c1a2912a8407057403b840107fa027c062829f0b12109c0f8c2030db903163a8815d00ee100404f83f3053e03140f886df001e44ac3ac8227034e062490981bb212246720f8c077013e022c062829f02ba0fcc2c485a9007a241c007912b0eae03f40148227034e2a2c16d82e10312484c28e81f10bf5031614f815d07e60ff42c485a9080200dc386800f121a125436e408b813e0a7c2f385e9011601f401e870d0189080e131826118d1031689585750342364204fc7570eb203143a88077045a0f740ae84010b120a7c0e583a701fa027c36f870b007a04c4895823b0a3217ec10180190cc9080e6cc8919123e235c58b8aa70679027e062858900ee080c04f82f1090644aa178c75100ee0f740ae8401053e080c0e583a70262040c895823b0a3e0e5a04fc15d07fa162c017815d07fa100414f8d67122600f42bc809f216503163a8807707ba05742008589053e072c1d3875921a20c6c3b08919122e2c5c53b8b97018a109c3488fdf05e1109e96d912a8637057403b8401053e0ff42c48751007613cc0e585550636275a0e5c80703950c6e1ee83a707ba1d8448c88d70c262bc418d83c18032407218dcfdf20720c6c3d181990d422652116c07707ba0574200829f0bce17a401e88070b121d4411683a685e3) (ReplayFast.packedGroup 6 0x18609a813305f1016600889e080a3281c6c28a3a8023016402989dd00e200442ea805100761c2c0c8810280a301c40ae8051002217540b280fd13b61c0403081b98d72249c39f405180e201640f287570eb201440b2c1e519d505760388165032200442ea803b02b90646239870b0022175455e80610afa2ecc93141658eb200443db807113b6016400887b519d61d5c028c9df133e27444db89cf09ee0acc3b08919122e248c58b889f14ee2e5c7558eb31d5e187430f87cb012e30e40288fcd02c901c603889dc82cb190c8c382fe80e31d5c4ec89d100e201643ac89cf09ee26dc4cf82b31fc901c64ec822d03722f440b2807113b505960b28191007901c6008807109ca1c1c39e874504ba01820e9c9690646252a0cec6e115cd064600883b1087905963ac875713ba059402c819c82cb016411680110baa074c1d787af0eae1d64384828906be0da40c88a03147e284c52289b109ee34ac30d892918820aac0b289968323074c11680110baa0ebc3d7828906be0da4384877f0ec2246458b87830d2248ec0c888da845b277c0f2c5830021074e4ee81b980221ed43db934e833b27444e7899f09ee27643b08919032f242c15989b68323018412f844e8307194c277401180b2014c00840f9884a03e2008c757002105d63648740802301640c1801105a10576385810388e6359c34781d3001208ca008c15d00b200440c1810313a2273c07e823913bd05763ac805903060362084c6eb086903664e889cf09ee267c4eb80d3936e0acc6d340118212060c00881030e1611cc90b8284802327443ac81090206060c02c80fd00221aec14e863714aa0f743b2891915fe30c44e7401182122ba4008818302ba1b7c4cf876112322bfc27b8917172e247c5538905124627540e589b70566276c4eb8175171e20d47d981c71556184c6d48a67122a0142008c1830212036408180111096057407e842b0372267c02c810902062ba43b0891f111a060c07e80d91e6e15f41ca89d513b6275c4db8cab056627348cf826312d100464cf8059030604240818ae9050a036423a80fd0856273c0dc87611232247c48b8a77172e22341c7848913aa05d44ed89d7136e32ac15989cd08a2034c131801114aa0e5c4c28d37156d060e084810303061ea40c88473257e1a3a0c8cab1030704240c1870b12ce20e439481968307060c081810919c206420c1c1830211064606c803c8307060c3858ab10195060e06c8483007a11cc6e787c4824f060c0ec410993ba1d6402c8127033a276c03881e513b227444e784f70322277c30d899f136e0edc159869102122794408937107ba06c431f41e593a2267c093819d13b601c40ae8c890686277c4ec861b03ca29548a9869b26e107963b2810912320aac57f8b170f0a1e047af83ac833b049c3b08919162e06741168a0e833b01640938717033a27640f289d4833b067450241e58ec2246458b8c8b03ca26ca093c759024d07ee1298234824f049c4ee413783620cc416d412793b2274409b823b02ba0a7c30d80590eca246409381fb21a2307a11dc137047632dc4d7423b826e08ec14fca5503f6276a11dc15d13aa1d9448f8aa704e213dc3b28917172e072c48f8aa70c364a0415b82b51e4e08ec2984137826e27620bac41b084d04de02c813713a2273c3b0891902ea267c0f2c761123e241437084f70c36245c5cb8aa715b220d45418cbb1232072c0e38aab14ce38c4415829f0d2641dc68981e482eb186c20c413793a20c6c1c0805902ea189452b87691232247c48b8921120a2a9c5cb8813139e13dc19e84f707021c5c4d48ce325364c1430d883515b23e6c0d88a6b1f220b6c02d8331026e25520bac059139e1d8448f8aa7133e275c3708a83038e05d218dca550eca247c48b8905154e2e5c18d862502ba13dc226833d933e32ec370861b106a2a0c56c81c715560cf2226c9a9131e186c1558c1e8637016452a8765123e2a9c4e7831b133e11344eb4483820a0ec42c69004889b1b8421ac1c71f65109e2da8e828833282c4df890913510f9602d8f9087a70fac5db40d980b2014c06c43b793be267c1598da4874f2a9c5b04263871e122413190f5089907c675d89d682731d5c4e840d98eae27444ee8059020604e407e81f1139e13dc06c8759136e1d8448c8aff040630c4359904a84072764854899e81b3016408180d90272273c0f880fd0eb2080c11cc761109e2462101c4f70c4a148c1338a47145e26cc3b0891f122e24145cb81cb040616d453382390b6a187430f87cf012e1cdc61c8641053d0bc64df8a29215226a20f8c13901b205743ac89df09ee1d8448c89d7136e267c1598626832306443b0413980b2036401d8103100e0ebc0f8807105e20e9c31b8cd3092e04e21d3c6d50d8e03fc80242f1900e32220f8c0d9100e0ebc0ae82f10c4a099c3b0891915fe2c5c1d381f1148228f43c0878504561a9c3548f5f0b7216d454341f18ec2246458b8aff09ee0d0c0f88a4712161e1461287811ebe0b141d6c69d226507c627b8761122e2e5c48f8aa70c362b643708cbb18da20d40f843a78fda2c5c5178a2b193228a467183a7207e0da4109835e83e313dc3b08917172e246448f8aa7120a0a7c0f8852e874f28bc5158c990f050bc613382f1148228f46588a3285e31d8448c8b1705e2291c5ec8a3485e3)))) (q (q (ReplayFast.packedGroup 6 0xcd404080e082df157c00c8663242209a4005816f007210ac24841dd8df21a940ee436382063b320b2c75300a6167c0b287b10f7201d41b189e1130a273c4e989d10cea24f44528b028ceb37a47f143638eaa014c2cf81650f161ec43dc89cf06c6365433a414f86ca0d7c0a783be86c70cdc33180190abe0d8c01c803b077e40845a0836086c70d8c80e467593a227544ed8c45139905964e780530b3e01d433a87530eaa05944e88985133e2a5c4a54165939e014c2cf80750cea05943a982850cbe1d5468b875113a227344c289d3133e278476c82ab16a222bc48589d70b7227620b2ce3f139e19d4029859f00ea1a4c68b8753050a1b640b28995130e31144c541659a2e1d4c36c89cd02ca1b6c1f5917f11422bfc5cb88cd17b6315450846db941a311451a41658cb21d442dc82ab1bea059452446d9931e28ac50589e90556105c5a890bb144e1b6451446938ea61a4a36cc65912851a4e4e7867500a6167c03a869312951a8e46b8aff1ad11a4e34989d08d3733ec3c64693952e261233ac7510ce91a2e27c89d28ceb27840298dec8ccf261c74e898a8ccb16c463b46458b16014a320c23106c90e7637e839d0f2918b630e8e0e84c318e431b81b3164906de13081b68c471e04527405180a246a2310c2850f1e36544eb8cd91b7a35d230bc9bd05662692302c5b11a6a17ac7fa44df8ab6006426f45fb9f622b5c7dc4509997a2aa428445f993c217b600889d2878b1f3c71b83c50a2517ae3c9827b0f2d17a61c185e78b322c7a2f1c9b51fc626922e9cbc901024d2c88b45b98d7616a631b84971e4503e65f08802813700e40868dc6810f00ec1df407581f21754043800b001216e43dc87b10f7601d41c0809b0b52006c3a985d308f60d842f186bb0eaa1dac3b683bf0c6e00e42fd8bc28ba716e41c0808700aa174a2f1c381076a00a401685a08b53021c1c08c69036633c207cc5a90b71021e2dc87bb00ea0e043c485d51fa6021c678825305b60e3c3bb863f0b51021e07c818504a6021c09685d38ede0b72043c087005e0b747e784970eee18da2dcc5d30b7217562c480528ba70e043c6849b065200242e78d41005e3c3402a8aae8b9f00a40968fce8b730e043c6849b06523f4c12b8cf1005e03e409681851f9d01d61c083351e5e0b6c16e805300fe01d42da8253005e16e424d878c8b730e0419a82dd00fe3cbc02980750b6a0b6c0c282530f621d542dc8037046a1b04007802f00721ee42358c5c8b73042c23d83bf06c116d61c085b88b531ee43d887bb070227544f085a9066a3cbc16e8053139e016c4e985b109f237a45ca45a98b5216d44e945b9a27e40622d4c3810f7627543d889e10f72276c2c485a88b6b1eec4ea87b113c2252c2d885b90b6a38aa2dcc7b113c21ee445645b5927a22c407e8e3e8b53275c02989cf13a616c427c85a9139a16d42f984c70b72228457788771ee516e6287851107ba016c16e90030eee1de422b45b589f22334465889d15de3dca2d4cc5516ea30ca194c3810f1a2b6c58f86d1024610940d583b4818327344a5833312d2004c194899f061e07f44e888b3116e02543ef88150182016c2d490451f2116a60fe88b710ba252c4cf89d1012a26dc1598bf88af31a843c045778d3a1e021bdc2cd0592046c127837a887310e4287456380260aa2284c3190a1114ae0e0851d96e21bec255864c8a371d343a48c570f22467a09ac7b50269143635d8ccc89eb245c53b81c10632247c55386490e960bec17b813f0c3a19347528b970fbe143404a80971e4e1f2c6dd881a875f0ebc1c144f38ae612043c044df89da198422a44c98b7e13fc5ed841717fa170c26444d999961932268cfb90b8237c2221c1c106220aac04a844310b641f2267c5590cba3c72265c0290452237a108c663024f155c00c8d17066e15ec01c8037203a1cec76e81270421132604b8aab0c9a192c3758c5e898704bc2d3444d968648da1efc44d1d2e288a1c7c49705c2109428f85a082d7407401c8d8f0c2204a40b54301907204bc31e849707ae0c04017433d907218f2021cb1715fe13e43c287810a1e093c08d84870fd61f5c013880b10fe23dc02183df00da0b1419e838f113d0f7e001804520ad010e57f84f90a1e121c44e83eb07be1abc19e806d008a010c44f867517350cf657f850f090e399c19e87ca896f000c0218b9b1dc212a423044a58b8213fc65144a1892e1692244cdab00220a12241c36506be053c7c3443d872a0d7c2274285887a0a144fb444f953e26da226c9f307d628e221ec2851a1110d654f8d92884f00ec152441b9e2242e41b04419925e22f46b284ff0ade15b420ac7810f0a120408a91328823155c26f43b78d46419a1d7c6c319dd0eb6208841514d10776561871d20f209140ee9166872f0c541558ff687071e341c18cee871f185c31086ae867b3bdc15786af0647188c44f431b9072453a17cc15505390a7e0178b1f1a010a762f580110bd900160088004850b13e427b8a08847316b411c426395c2285a12ec00b016d08ee19082b1212d08e648c891712422bfc5cb88d118623f042f983dd115108ce25b84c30c2108b632b85532209079604183350aae2cea0c8c2a504fa0a041af41658be2285c6ca8c4482bb1eec09ac78d0207165c79240fd89fe2fc2038cf350c7a06cc0d583bb221d) (q (ReplayFast.packedGroup 6 0x2c01c863484ff391c4ec426f99e21b447fc42378f7617a2109c985055625a462989d883eb26a44b98a29234228aa0f4c70b2601076607b836682db37144c240cf80a6274a060c45d08b5015e3aa875300ae2742059c9710b8225fa02bc5d513a6033c02b865f051a197400f80c10ea6039405985c1216d033e06789ce818303043dc8b81018201d406780570cba197c14689fd13c625b44d1894f1376184c159840b0ea627da060c0cf02da015c32e865f03b207a406089e312da268c4a7898926f607d4309831d00260aac55a41e980ae19743a981d90c26434432f847c83b3015c32e865f051a26444ba89eb1356255c3a984431419033e3a880570cba27342ea89d3019e076403a87530eaa267c4f089d1136e0acc30985c124b1076614689d6819f1d5406741a38b822742067c0570cbe0a343bf89d712d2267c4c283eb03820c44067843504dd05b62ea868b139e1d540b641919bba27420b6c5d500ae197432f801f051a05b42ab875313a2039427f80b3143625c44c689a70a4a05c6188854682db015c32e865f0baa38ac0b2c74d0e9213fc4f3897112a6102c4d340b38ea602ca067c859154e1f7c42a88d70c2625a44cf81c11806066418881e908622b8a059c0570cba273414689d713a2267c02b865f0baa033c0608165082e184c601897112c613fc05941659bba2a9c30990d10ffd033e02b85d50cba197c1468285019e27dc4fe89e312da268c98381c1082e0e9c45940cf80ae19744e6828d13ae033c02b865d06861754142865f0efe0fac8bf88a1172e4d945ed866704de25ba067c5d500ae197414689cd050a275c8688f4313a103063dc859f1795026e01c80370e29015e3a88057169204b43668cf1151a0a3435a8bc510721d4c04d875502ca113c142828d019e37648688803127a05c44f0409b851a015c35a86cd178a2a343a98d9519e2026c3998b49025a20e43aa816d05ba400c3ba82a500764074060416d9b2a0a140c8816c815702ac00740db8d16273a04dc057169204b43668cf1151a0a3435a8bc510721b2c3a887531b2a026c06d85cf0e0e0b7406780c1001a006c3ba84091e51036e3dc809b0e8a1b7c02b86cd19e22a343a9828d0d6a2f143a88755169204b409188390d22068c1428d95051a37643dc816501b64344401882513c224f4413879b26ca0e6c64d409b80ae1b346788a8d0ea60a1414686b5178a1d446ca8dd90eaa2d24096812310721b2c3dc809b03b213bc01d80c1042605944f090d1046e200c21e893d02e1084e3a982851bb21d543a88087200a4344605844f1b6605c2060c70701820b720ecc0570d9a33c45468753050a0a3435a8bc50ea236546ec8755169204b409188390d221ee427180db0346173c38382dd001a006c3ba842b08a5068e3a982850ea236543aa816d06c20d941ca821303461b6c4cd41a39bb21d543a88171127a24ec46c88030fda06040d182ab173e25920d1c99321ba19f20b8c7510ea63654936879a82db37648688803127a4c0a092c39b24ed036e0b28d1713c2033c8688803104a24f43f0882712724a141cd92772631033e19982dc81371d4c1428bc50ea236543aa812d0252048c41c88a717821104222800b001a1df42e790b70136059431089848137376419c80dd011a02dc0a9900521a2113c07c8825127a209c3cd86f11171015e14687b90f1a0da409787510eaa1d4c02b8ac7092e00bc89e825504be096c868844f0e8e1cfc6a886df0136162428c85930a3e36545e381d90efa385c346830f216e111438a879b041600dc49e833902da1fe442b8fdb08fe02345d5409b892e0d6c02384ed0b41015e3a887b90f1a04bc02b802d091a08142cb859b09261cf4141827f00ea31e4199877d13c2026c09281710072033c38a8d2305bd026e3aa87510ea601d43dc858d0b2e365422786df0f3624f42cd8285051a026c30b8dae813722c4452833300ea166c2c682850b2e3654246878d025e14bc296808d081a36c404d805b184a273a04dc28305be348c0d181f70e2a003c06d809a84ff1ee40978c7902ca0e2a02bc7530eaa1d443dc878d025e0da4146802f1e4a44f412d844f21a21d1c39f86df00ae164c2c184ed050a42dc07c893d0f3609fc309889f11c6273465289d084ff386c50d40f9a1a203e20ecc27f03b21c540068ca880af1ee439f86df0eaa43443a8844f0ea6385c02b85a11b2a154c3be8521061e42dc02d879b127a1fe4165898488ff26044d588d312c9015e2c48056851b1b1432887b90b5109fe146827f0e7d086e254821b107e225401a85c708fd0e3e3298b5483a33a1c0e8838e8cff0cc433f438987121a6a37acecd10720572286c50d0de91c6e2d68c448e2701fc59d470d801a375a14fc6570e120a7c1c4870686531eec0ae85e707122c7a081c1030f6a179a038c3290d762b6c563812f00e1179e2f3878c80f301e400747098da2226a370c5dd0dc11c1e19a91588df31acc6f146f58d762b6c097802f04be0c0474a450d891a125c286429f8cae0a7a370c5df00791b7631b86391a4622ec771412182424d8a2fdc95b135e284404a85fa810f00e404346db947626d44bf831105562e7c4298a988d271c0435a86928db30acc62146a5875626da349c9df13c21b7c3488395047919d634484bd0d190ea61d48f8c8b3f166c89e42698aae) (ReplayFast.packedGroup 6 0x15c3a8875300a6130c2d3802902d231e430882930d661b6c8b482330e290a4e0148c7908123cb425f800d1afa00ec6a98087052512fe2d582850bde00dc3f1916913c21b7c07c449b805a126c63c449f92221efc27685590cba1df42f18f2901ae184425f85ab01a20cbc5e487510ea6014c6bb90b7050a17bc006803702ae05446fe91690dbe1c5407c849f0d6e401207cc44f01f22fba068c5e30ab219743df877d09da133c29080d11e51133e3df865d0ea6178c2ac877d09da1d441f983fd0bfe133c06b857f222e184436886db807600dc2f746d1a2d208cc23b8dcb0e2a1c9c128868c8bff3c6c01d84c122d1178e27687bf0cba15640b5c01b0ea605aa24fc4ed0f7e17fc1498746819f178c285849f019d178e4e7855f0cae441224fc4f913c2276c6cb875513b2127c4ef8c8b12522bbc7e28753131627e42f1449f93b61d54648879913bd07d62ea89d30eaa17540fa89e10b62076c722849f127907d60ed8a1909f21d540fa46cd9d06426c457463191422e5c7dc459f8c622922294c7bb075d01e603c92d2891f0b7c0d98eef05b909262d685b70bf107b637685c51695035671f82e503da24f406a8e2a83db00444f081ed00a5035600889e100a6215c458859f0afe27542db824901aa44ac4a580951b1630dc29483330cc606b424782db136e096c68a90e68a530b944b48435038214a22cfc8b111b20b9400889e100a60f7428f857f0b1227544ef85b7049210044eb81ed12762c5c3c2836905c2062c571424985ca014c4e682491296167c0a341ed9d1635d43cb83950b0e07b21c3ccf1070e33c40d986cd05c11b3e1fd863c8d9b33c40d9859d163e147c31e46cb805a1b3c857444d889a24f234dc8ad127a215c9ab82fa88c71bac231468b91b2200c60c82ab13590dbe1b4836f06be26da286c0710a1919a6420894a818b03144ff46678f7e153c3be409389fe170c049852e85970cc416542798c9609e432340e1864e3cba00bc01701c104ce177889e81e316b448c891712422c5c5cb88d10f0a093c44e84ff0a5e32fc2fa889f0ade04cc02587eb069603c2332c69f183621ec77d8c128c8b0da4435432382ce038a15ac2b50645190e2e5905c8c771b843d7463596e21bec7c546218ec22c6469c4617862a0aac7be45fb8c26235c58b889f16720b0e16187828b6b04fc3cb45a98b922cc22d0ca990e96315a18dc31b1bfd167e14680528aa71d2c32182fa817b064c05e8ef68a8f198466e451d835e33ba254c06717a910de3b28919162e2bcc5844419964e4d6a0eec5bd14f9010e57f80431ec5018e1588063059902f63a4874d017903d679a8260815702ac07a92d2804b00940ee42118b6e1062085c74b086d03ee0448210808f0044023400f81f6003a07ac0f5001d0406080800e80e701cc007405580aa003a01fc03f001d002e005810a8013002408540b7801202da23fc01914b911f62e180991c61110e08386bb0d661a443a9875113be276c4f086e713a627442e08c768883252c07e89d081b71d5406d412180b63d8a06dc75113c21aec3a886910d66041c0d1812101b6277c4ed89d30dce19944ea85951e69036e4ed844301b6277c4f086e712d2267c4e687810382331c497842f1985048635987510d76068c0838691045a04841ee89db0882036e4ef898513c21b9c4e78969133e036c3c083a1055607041888c771e76331c497861f0c3a3bcc45288570f9e1454020907c88831acc35d875113b61a4422041218d66276c35986bb03461d4479a869108fa195c6fe863b030a11fc1ca8121087911fe34886bb088111f642689e113be4c443c189290dce4cba22ec05b011a038222dcbdb13cd11165ed89d0886b252c4b48317133d068e3a881a2850f143c4e741a38eaa111435e8d73020e3cd43598753086a16544f089d303460a1a220c44113c1111e6f489e0886b1af4222837f1e6a10d40918360886b1aec3a989df0d661a441ca843513c1111635d86b30d221d54227844393c2276c220c9df0dce08f221acba319f90b462fd8a1e820f3cd43228af5086a1d6c35d80110d66041c5238a4f1496472c638410795ea10d43ad81071e6a1a445e782d0886b1a443598107086a11043488bce888300445228a4d138e26c43738ba314dd0b4661082d0886b004435d86b3020e293c52588fb149e19a45ac44318f263bcc3ca41078d7e041c0efd12b00a5041e35981070b561a440ef8431148a1e044948aef00222cd4526443183be041c21885ab00221a444f08ba30f2d10c679a80ff072a10c41b483608863077c3488f5883bf1aec4ef41079e6a03fc083812f0c81041e79a80ff161a1afc35d8107001e20e409681de820f11cc2be8123020e00bc232800e882316c4722407d825a33c42c4807d04a616d2115c91704562bbc2f5440b8ece0ece18c891f122e13d45538a77172e2ab460180990e921d2c21b8e6304d334dc3fd41e5855633ca0a3c081066a007c0f281470ea603942018f2f174e0b7a0a3c269066a155c63d814708223e3c05b43a781020eca1adc2ab0c260c446fb41e7838220dc42a88e31276079c7be8acb0a3a0a6219cc59f1bfd057e2db88a115fe22945778b33119a33dc67a85eb02bd0c765b782c8859702047a3428d86660204935844705bd0a0e95590b682db05b44cf4085850615f493a80848507))) (q (ReplayFast.packedGroup 6 0xa0e2ea828283b31a343478d430d26076489c428f8ea21d5412f84828513194436a82608467022406841f393c2434422789b712d20a3c4c08e5b12764cb204dc7bf0ca2220c04d87530ea20a2411985ef03e50a2630681290936379401741f38f7e1944441809b0efa015c1198611007a1c9414486370c7207cc1c190b1178507ce0c58751061e1d4c36f911704be120c21e90d1136e036c0aac97d13661e7c21540db861e2e844c2409b8aba007c3df875300ae1d4436f80390136059c205838d0ee6036c308872502ae055437c863711762f1c34641578afe011a0aac75113c2275c3a989d1139a1b7c6528aa7127e022a06dc75d0aba007c0b389e10b56175c0ab815502a2037420d844f0f3624f462589d1139a07cc06d86dc871b059c3df855d01c60e343be440b82ce1efc2ae83351792038c1c6c72b02aa18421aac41726e2102a167c38d123109068ac802e809b21841598a6f1aca0e6c6f38f571efa12bc7208035009a012441f889f19fe0d5412082ce8b4317ac67b88188b330d3c1aa811501e5165e8528f628a6b39bc0d78cf08a1b1e043c2856d0ade093c24081151fe50fc61e3887d11260fc434b846081ef0ec41af836101ee04043608a950d0d04061188229020203dc235802e89cf00dc01c816b029d133e73380970c6113363508a2689871504200892c897f196c88244bb801e00ba259c3250943196c89241b7a12206b488b40c989b6032438486bb0c6e348c0db8cf10915127e12a8cee852f09b414b44999f2e17d224ac6370c72100c0d79114851b0cdc0408f2f051a148409784a0891f1b2488b40af815e4b4a229c613141910d627f89d088572a640e08d56881315fc4e943cb862632321e4c3c907950e0e01680290b4d0d7632f828d003a1a02162c2c518190d6626685af0be50cbe05192d2865b2c5c69c43098c320ae462042d9899a1b9430542d195b616e474383010cb62f0a14acaff107a34b2059c00d01650a1e34e866483eb097c77f418d93a23b4c0fe408b9dae1e4a029c3f700371d4c0fa8287003627840458053031a0a544ca898b131a43e44c98ba31f8906365118a47142a29047e2893d114a063214ac9d113b6274c4e7894b13b22f8c5478fc48117014c14386570886022a143c28700361d544ef879913b50a1e3aa82868527139c1ff8456850f036c32b86390c6e06cc0d5829307fe00bc1fa8087050e0dfc0078360850f07d421a89e1050e26da149c053178e4742143c44f12d2267c6f48c4e83eb006c32b80cf03ea036c02986390c6e0ffc1fa8d730166348c13fcfd700762f1a121c43f01b907d600d80cf0cae036c029808b8c7218dc45d83ff07ea02ca00dc75313c2195c1218053050e38e4045801b0116195c1218053050e27844ed8e3904fe273c514897303ea263a143c4db0d7622ec772863684ff1d542af80530116365432b89e11c8a24f44a088a51162312c46889cf0c12098e61883dd0be623ac741401b9b2a0a1400d8263143227ec4aa8a0b131e3f8c5478be284c71e4c5478793127a250445888d113a217cc29684c7081a11441ee82868117195c3dd808a848717543aa83290cae01d40db829f0ea6278422782d11b2a090c13f41b789b61aec6918637178e0ffc1fa803b1fae02ca0d1c081091d05760e0831103320d6c6fc40d78f762de428640b38d121a3425e84768117034406b808b0706057425f408b81a21d440458053045a0fda045c75113c203444ed86e713a6277c2ac87530eaa035c05984e109ce1df418781a3130a0cd4801808b13a20cd43a987550b82090c7f1408b81a21d442ac822d0b2a098c4388309005e17047f184ff012a24f434d88d911620acc29a89b7081a114c1ee8bc716e6022a0d1c75101a215643a9875501ae1df418782bd13a217047f1893d10ae312c9558969133e18e447985a111760da421e40d781a2035c2ac877d065e2f2405984e7216e068c95587530ea2175499f8529227a376436b8593130a095c142843d0c1e275c345893c83471d4406880db019e261411b935482d70d741af40d79072006c05984e10ab20344441875301ae114c215816b19d2036c2f384b282d7003441c87510b9e06dc170901101f3164c1fb40d79072139c3a880f901ae168c0d18ecd0812125414a40f9907200341fa83f30b9e06dc80882e081af035c2c983291781035e27084e701ae08b406d80531642169a06bc6d3052a0d6423b88be816715640b580d113b615643be832f17920b643a880b313be035c221934106864aac78740d7819e1b4a059c7510ab21df45e490b70ea6034419782d9061e20e467785830b2616646a085e704ae0a146cb843d0166053c01d8037052617bc06b8610816737644db89d101f2267c36c81c101650b662ac877d01a2127c196861105b2115c22a83d5052612e426089db0932164c7918bc089331d5426189de865b15643be84990036400c06b832d01a212ec1c184bfa67e42da25dc0d113b615644ef84bf097608cc261c6870f3112fe4ef85ab216e22b449d8b1724f61e143cc8369200e1f8c01e44998ab2126224fc5590efa03443a8849708ae400c19689db0b2e12349a089df216e00b43cc900f255606d46ac44999b1e0a4e2ac87532039034632e87bf09da127c068802d093231e2068c49f01a2156432e87bf0efa178c1978bc909da) (q (ReplayFast.packedGroup 6 0x3654456894111a224f445888a51c7e187c30e8613000e0a7c4ea8b9d1399001e51389fd14361c6c71d8fef1862025c00340cf8ea6011c3aa8751001a36544f088ad127a22c40c640b780ae1d4c4e8809b8ea21d4c023800d1b2a2784456893d0322200c458861317b6275c11689cc8117125c19e4089848a0a62029c8bd125e24f42b7856d1aca1052006c08b139e011c4e9800d0116011c71f875113c21d4c3aa8089072a3b5c22789d10136277c0298985186a252c1198de9255623cc63b86570036033c1b4836f0d22006419b9007030e0a9a04dc28500ae1eec03a8529046e276c4c28dd904260aac44f8d17115e0632044c75113c200343a9804701160a1471f875513a2170404d80570f7602246f489850f360aac49e893b21be22c4485861303fa27644eb8d1701ad026e3a889e10ea627442e0800d008e022c1428e3f13be014c4c282ab186a252c11989db1bd24aac4798c7721be195c00d837706ea1a44353861f0c3a18dc31c87eb0f960fd40d2803e80a70034045875113c2026c9558c9100a5026e2ac87bf0cba0344199877c81131eec02b875113c21d4c023808b050a38fc19480750dea26dc6cb8dd90566437c40185c1127a28441b58a0e801b02244b489cd0ea638fc0458047050a00344e8816d12950226023808b0ea22784715808913a627344e789d70b822d42044ce2b001a011c0458e3f0ea2278464889d31296273c61a8984801b003404489db0ea2011c3a9809a801b157404580471c7e1d444f08753001a0cd405b87bf0efa1944023875113c21d4c76b89d1139a273c5a889d6816f276c373828513a2274c4b489cd0b82070420b84d8801b011c3a88753001a276c04dc9e113a6274425289cc801b1d4c023808b050a38fc006898513a2275c4b489cd0556049a006c7bf00ae007c2ae808b0ea227843a987550ca21df4187809b157e2b0437c8639001a113c05b90d1020d00360b4855d001a04b406e400d801a1d4c3aa825d006e34f48c740b7930a27844db8e5b1276477a04dc55d0f7e19443be830f0ea2015c04589e10ea61d5445d809b0d22110c36380b703ea016c68e843d06ca43440839311123a261204dc6510f7e022c31b809b04b231e40da84eb001a101205bc8bb031615743df86510efa0c3c02b801f0ea227843a9875508861b543648169036a037405b918f136e434422780db020f0d240aa409b8f7e19445b588bb0aba1df4187805701161d443a987550c6e1cfc20286df001a06d412f828f087a43440f981548117011c3aa854f01161efc083822d0ca2055c0b28089091e445c31c825901361cfa0b2c1570116041c32887bf0a9e220c247849482af041c04585950511041e045810702ca055a0b6c4170382025418b88411e5622dc3a58f6c82cb197c199866682af25a44eb8e3f011603443aa87bf020e174c0238e2b139a184c0b28417180623a44138668820f022c2a78753020e022411989d713a227344c284171c7e05c44b44127882e184c66241079c562f843aa816d222e1d4471f89e1020e26144a585c109fe0aac8138803072a113c45e8c6b1e21041e02389d281171d444f0808b01cb164c95540d58c264092045c22d008e1d444f0875301aa196424a84431b2e32cc04540d58ea627441168751008e38fc4f0875313b61b9c045893d18964d5c8dc864c810b2a644b440478ea6055c3a9804701d20352023c753008e16243a98047010a08b43a889e1255638fc3aa87530ea2011c042822d020e2614155866301ca2784093816d13ae27544e8894b01d2184c04a83cb0e4626dc1c686df2272303c098893d10ae22c440182fb20fe29fa083c753008e0214116875113c216244eb92a70ea6011c89580e50ea2162433b89b7045227843aa81ff03b21b7c89c84830aea0da4670839520de277a072c753008e021411680e50ea227849b0878113a224a45778e8b0b6e2752074c9d504922742072c5d513bd0216072810703be021434886c90ea611a2042c1df020e17540728753008e38fc3a889e111b6062c0d781b304a6097c04286370ca21dc46cb8b4d243a4704290835f0556016c1ca89db01d208f44238695059a0c444bb408583be039446d81af003e097c0d4825304b206cc01681070ea6011c3a889e10eaa18bc1fd85190a3e06241b292d3136e075c70b876f041235e404280b484131d4c3aa90e50af5075e387921c83131d4c02380e507f6077c46d81af035206cc3a892632519041e3a980472256039408388db0ea206bc0d982530352097c54092df251903963a980470ea21d5414182f5080e1c0c21481df005a1ae4277818916e61a3492089b71a46061c12a825103ae007c33b80e505c22224463926e83af197c3a3876f0411062614182f5080e44e436f85d50ea227843a98685031204141b38365072a0da48378a15239628e44f98793189a32920c4c2f5080e1a14750847505061c0c0ef802d09de1ae438286df0baa1d4c0238e3f0ea227844db8a6f12762c5c2058521077a1d4c023875524de069c0c481d706660d72205c7510eda1dc43ba87470546096412d82db0ced101e17a82830ea6011c89586b9117e1a2442f82510e861dac3a0438d8ea6101c02342f59c5627542ea8e3f0ea227843a985b7071a27cc1a48a410f3e2d748a482f516d10e369b0875113c216dc1c1cba31d15) (ReplayFast.packedGroup 6 0x27c45018a3703ca265a13fc00724ba1d9c48c8aff139e010c1ef426b8e02004417485a684bb001c50989f114062f3451b416d86ba1edc38086b30d0e0f5c008918109ca2f1c0b68db9007a0ec4683416d800e0d743db87010d660f5c8c084e50d0e004427584770eae09ac3ac878f03121ebc31d85ab0c0618042ef822304fe0dbc12e86550912007c1f08a1313e2280c16a816d00b603721f0c78f09124dcc3b38917172e11144e6427f8d6618e413f8da086bb1c0435986870eae0f3c22c80e90022274c3b08919113a0d721ebc6b30f590f4648b8b971b390f3e00389dc82031a240808686865701cc96941898f6e062200bc0190cc20cac00884ed0ab61b84071861108ae04a424b80170b4d0f2e7c7849705f2424460e837f22350ef600392388727001c4f08de916b227721c6c55522090e164e88fc3139907ee56789d6818319f4060867a830b06140fd436f8d0e297c235892d005d0dae22c835d886a15b21adc0b525a50d260f48f86867b0ab4076880310c50cde3b28193122e370448b8aef0a0a141c3e789e1066b16c458987930df639cc4db416ba00e1a34344814f097a05aa199c2a304c90ca626a819c863b1acc3448b6d06331a1c42f9180809b352432a86ca80032bf4159804d00023902188c5411d250be6040926a85eb0d7c1148cf085db123434342eb8e021ad460a913d070a0ba62468d7e852b0ac43e9419b87d6184c3b08c291232066c0c9829485bf09dc5c842cb89a63a2214fc3a1209904661278867113223c41bc802302360464357851707d61262020c0410f9d0a7634e8c7285230acc7f0428f87da3e62146c91715de247c55386e70b52105c5c4886d0c990a2666a8fb70551068e2a883270345084632d8210850b379c7bb808f14d50a0e1558f5684d713b4329873c845f254430d8635197a21ec7ce8c1a820308bc1148101007a119c44584ba8037006c3b3416180c20582134cebf228d098e3b08919123e245c58b8aa715de3ab477c82599a66094e3098635083106a62aa81a8802f1554330801684a3046c7b442498eca245c5998437150d091e8958d9480eb2d0c0ee8074848b184c5b08279106508f61f08628846f233c497893d19ee17cc3c087851ce2466a119c8bd125e13ca116c1b117ce4c7200bc01700ee00f2113c07f1581085628e84da83bb2484468891715de0772109cd4f1d1508460d78e6e841b1a24870874281c7059c05280e284133a0c1e88c2c83fb16c457788770f2e17ac83a856f02762e420fac7850c8a15ba0f9c0690085079e5a78d0e83c30f5c31b41df8d2a361a0ecccd50135075e79088e305da2d820eac2711e4d073648c89170c5a29dc64f40b38b3633c42c48227016507267f88a2a836b198427484568353006419887130595065650a8a0d0af228420c6d16d0ec505360a2814d01c5005e00c832b031a00bc85a83f30322073405080168323083412c820e831b0ff426e84568297363c17c829d0296038a0c4c1d50c7505e6888879482e30a04672416d92f626c44ae8cd702da27c2006c74d15922e5c00640c1842e0854060416f852211820b2c65b0b3a2c7c29a415fa1ca4b4a0aece7526dd055e040833103620b7a0aacc791c2e109c27740db8806036a0a3c655064a4492093c1cd1801042e0418449005d041e691863c81fb194c737405780ae186c37389030f2624f449d8c4b0fda191c2538d6c80af2d5c61583cf00ae40f40a187fb10621b9c81f8781125e24c46258b43120a30243b1871d05d205ec0f081c880af186c37380fd127e391c136827300ae4cc207ec6e7120a2a9c38e826b181103ee373891f122e2414577826d0e39036e363863e81af06541ba8fd081a33a2c4f040cf820a02de7888361025e0e4a056d0ef25a5026e34f869d0fd501be5168a13236616b40088a2080af4d9c48040478e96245c53b831909ea042c134401b922e2e5c48f8aa7001b2bac2984007800e277c00689d5003602e4715800d0ea2011c3a98d951c7e27844e984ff00de273c0af80571ec62614029805b066a22c416e8fc306d2273447987850abe197449988d104c501be02389d3003602e4715800d0ea21d4c6ca8e3f13c21d542858557015a2614155806f0136273438b822d01f6275c4b48199062205741ad81e7048e0c72056c01b0aae001c00680470eaa3cc4040828d025e14840a383fd0b49006e00687510ea6001c4ef8e2b008e365471f89e11296274c05689d500362612056c2bd1c5600343a880471c7e278404a89d313aa3ebc458893d0421006e15584ff15aa025407e801b09a222bc30986e7162e2274286406f80de22bc4588b17119e24f43c282d70c0901be155801b09fe103c2098faf039601bc49d8941162e234469c82d71c0236b2037c09705562d6c2f5807505d61fec3fc88090fa605e478282cd06ee01ba03ac8cf0b41015e26784ff16220aac391801b0c3e184c6db87d319ea17ac3fd401b89fe409444f8803074622bc466893b01fa1682003ce3f000e0acc4db807512c1001e02b87510ea6011c0068d9513c21d54456893d116202dc1428803000e06344f08d95115a24f4458828513a214bc0468803128223444ed801b260e02b422d8c2f130e184c6db401b819e006c5f040cf866e05ba003c75313a2015c03a80cf0ea2278400680470eaa113c4ed8753050a))))) (q (q (q (ReplayFast.packedGroup 6 0x275c4ed8a7316c900ee0038011130a0c844a5855b1b36276c206875b13a20a6c1f682bf1dda00ec07c43ed89fe149463885f8857f0a6c20089d707ba184c4c29039057e377a14dc0071b3600444c28321129610343ad89d10ab6273c3b084f712322bfc14d861313ae3bb4160c3dd0a1d0a6e003829b0eb60a5a14dc007130a1d6c3b0891915fe27444e784f70582144214bc9d1139e13dc6ef42098b5a0822012c297053500860108024809f1d34027400d8e960032115c5b704550ece20b83b28203421408040578d2a015a1f0c1b703510f7e2b585a487af15ac2d340098ad60022005c56b00150f062b58476821b15ac08643bda4c6274a1bac58713a50c562c589d2854f163c4e940ff81fe274a082c10513a50a862c689d2850717944e942818ba2274a11cc58513a5083e2c189d283f316044e941f588e6274a0e7c5e113a5069623a89d2832311b44e94163862a0a0a0adc6550541053624383f081cb124c24d40d5805a181a03bc66100ed029619884a080b31afc44d403b8eb2001a002c0071b362614190894b00221d6c4e881cf0ab60064187875913c237a4002830d011a30e44e784bf01c900161ca8281168a083c002865b13a603544eb4011800e39ec05289d5007627343b08917172e247c5538fc31d6e00444e986fb00b10046052898513aa00ec4e68761122e2e5c577891f154e0c8400382e5082e33e47e18bdb13a61d24281801104f227842da8cce825b3f0c73d40a5800e01ce3ad80e88077366c003875b01d200ec330814c8077366c00389850642252c3ad830f0076073c039808d014a00f407489d113aa04b43b08917172e2bb47d785f880e726146cd80070642252c3ad80e913a200644ea830f00e600e47428555139e056c3b08aed13c2004411c89d282b701cc4c28d9b000e138c190894b0eb6274400c80e90ec20c3c01c8e850aaa056a039c03b1b36001c0e7803d0eb603a4039814d95da033e3ac89e080e7001c4c2875b01d2274403989df0ec2246472d86a513be2c5c44e8e5b136e033c4e984ff03e900ee4c28d9b000e0c844a5875b01d22744187803b00ee0534186839502c6336c01e89e100e60eac4ef8679136d058e18780071b362614190894b029a00ec00c875b01d2274401c84e31d0a15543b0815b939e13dc48c891715fe2e5c296840d08a20f746184159951a274a0a6c03b00ee1d6c04680a5007a04b62718a7501d2274471881f90aaa273a01dc0190322083c3ad80e913a20a9c7d187610076112c48b808d172e38c429989cf081a155424840cb8afa274a039c0070eb2001c190894b0a4603a44ea8131006e366c172830f13c2037c4e6814b0aaa273c27b807313ae184c3b08b011232245c4e98dbf15de26dc61380cb13b1037e3b08417122e2e5c75a8e7d0df61bf46da40738a162d5c32a89d50a46309c4ec881f0caa136c0d28da1014a0a840b18073067e04b406f407387ea01cc68d414b8cc201dc00c837513aa1d6c4e8814b01d21d8448b8921172e23440fc84c709c617dc01e815b014a2e2c0a6815883f3006433081f908aa00e42068c851d090dd633080770032038c2768d4b0f7a00f4260873d1bf60b4c35a8bc481971ad429b803d0756032a00bc66100ee1edc00b432b81460caa003c00724b901be003806e86df001c97b4005800e00121aec00718cd0d6e0038e1c867f001c2b0433b800e0cfa17fc0070f8d0bb60038a3e85d7001c19d42e9800e26c216ac007148909fe00387c284d7001c525425d800e159a106c00714250796003895c83af001c3ae4189800e19b209ec0070cd5013e2b68573027a013a0b6c91901e21f6a042cc591a3500c6003808500622772042c6b5182a02141758701025e0e2c12a88de810b1ad43d987010f1a0bb4792403182da19bc38b89d713be00c43ac80070c2600444e9878f133e23841558b1d18e61d8c1bb83750d56246448f89170fd61fbc44f8aa714ee23e443c81c5171e2d842568d370dfd00c60eb808502da275c018834313be1d5c074876112322d0c58b87db19ee06243c241d7810a27520c4c6ab226500c60b687170a4e275c30989b70022274c3c782b31bbe275c30989b7056602d429189df0cde141428382b305ca2f943b0837306e2246448f8917162e2a9c53b87810d561fac542880d11f21f2c0e28b8f16c212b437f9187006234dc17f9151013902d66f089d0810b001c0b687010022274c3ac87b70eae02140c4863b13ba26dc4eb899f13a20acc30984ff113e075c48c89cd09da151c3884085800e27741ca80b5156226dc3ab89d102da1d641ca80b5156207943ab801113a613fc276899f0566275c309889f10aa24641de855b03f24dcc04241f98cc20f020f2c7570022274c1e7899f136e27444eb82b3139a075e30984ff1ea6105c0eb401b882e006a0ebc89f03ad0736003915313b902d638087590f6e177439c81ff1ff6139424e80390eae05b400889d30f1e445c244826b025a04a4091812f0c22190405a8687098a1a440e68bbf083e0d6a0e6c007025e04b42b281cd24d6316a0e6c00704ba497458a8767133e246415581cd08a6227a05ac00709ca17743db87590e723fec38081ff222e09ac091812f06ca1904096878f0eae122401d803902da00444e9871708e21a0c96987430e7a083405a866103f2423c05c827f1362) (q (ReplayFast.packedGroup 6 0x1f4040855505c202642c98cf1034e14841f987570bda1da448c8917113a2e5c4ea80a393a23ebc04692d301ce2dea04cc07d00720be40688081070e0b84439855501c20c6c1e78097033a164c6988cf10b3a166c17f81a70a4202641f980b301464b4c0a8810d0a7a0514121407d80fa1d6404b83cf0b26034403e8763122e2bbc48c889d063634c417f875b13a2278427f85c1016a15b436f84591e8909764cf8769122e2e5c12e407d8b2634c41e7807d0eae0db697d8b9713aa11044cf432981ee07a4265407d80fa034601c83cf070e034404085552106062c6ec852107ba4aca068c0d10eae03443ac832886d710d444f432981a2164c1e7899f25f62e5c2f6825d888227520cec3952032113a05acfe30f2616c4505403980721d5c1d6403999e20674361831b070e166c2ce8d310b260f3c04b82ff007202040708099016a3e3c7508d23210502d622780b38ed2245c57780b513c1026669f822901aa139c043800b0782026201cc19d007202cc67886c3070e164c12e85211d422dcc69182e08073067401c80b38eb6067403ec59306360bfc1c38d31079e025c03e836c807333c42ce831b0b260bfc36180b324de0f4401c88891a620f3c04b89d506521d94214891907b622741b543d1a27235fc46f847123a906761e78097070e03448bb85930ed2247c553814b03390eb61e7809722ee164c3b4892111a2276c4ea80e909690dbe1d8800a86db27543b1844f122e2bbc58989e081a3025c1e785931a621d9448b8aef13aa03442d889e0865316b42d88a16839327ac7e18a0c833b06744ec89cd0652276a0cec1c9145227a45158c6d085e067205acb131f62282a03ec6b501660c6c3c58cf10fba0d7403e836e813344e489640978b360f3c04b830f1e4a038416e82db010600bc0d681d2812f0f3c0e6835b0b263074074830f075a025c1ef89e113a20e341e885ec812f0fb40e6835b183a164c074830f075a0f8405c838713ae27844e889d5133e27341c689b70bda45dc04c809705ce246449080b509fe276c44e88d11c9a0db44108b7e87db07341ad8c1d0b260c3c1d683cf07bf1e3c1ecc44f01d238521d6c3811e5d0e363b083ce86b74dcc1e743518c261ba4572434f8b622d2a0e4ca290392289a18bc9d7029618a2189c1910d190bb607f82ed1b020ef204eca6b0ff6439c407809c85db0694343417987421bf40e3817885d3396c87442d58322474215fcb8f1c262e3c3248647038e0eb2135d0550861091e01985cc841b1a1c0ff8191005d01d648b8aef0b6201d20f2c6e70ec232746ef8c71123e13ec27b84fd095616f455380f883bf13e44514141997e093c3f7406f82ca196c88281df02820afc2a689e100de0794108876113c2245c57782471c8907964f0806f0d220794008876480df0bb416a826b00de349a0f2c9e11232245c58b8aef0f021e820efc65b080229620a0c5ed057e0ccc4c2831703ca077c10684ff028231ca106c1df03ca0afc4c283330a4e0aac57d8a0f12b21d8c04a891714c23dd453b855283bf0afc4c28333062e17b417682d5041a186c27f875905d20aac40181de83cb2614199834f03ca0c4c293434f930a1d6464343338cb60e3218bc5ed04d62854520895f09fe0c8457d82d38556325a15fc541097d0a6e7b1820e851b2e34276865314a231e2144c3271a3d0a0e016802907ad09360fc8217847200ba092c00b00a903b6009831703d503ae126812501d6171434c8cd5105103ae1a8834f01da03ac33982170fd61e6c2e28cd484433e3c1fd8f8f092e0f7c212812303560caa0f0c2dd05c206c419d41758f1e099c17f817502d20a9c150878b005e06bc110833282eb19540ba80ff0c6e125c0ad41758caa032c15382a103c211e41ec802f09620a8c0ba42678f1a0a8489e423787f618da0aac403257618cc0d9815483f716c411b418586ca11ec0c241cf94ce224c30a8ab917da0f3460941698506073c01e415182a204320a5c1fb13b505065088a0f0d2a285207cc41d110222143e781c31001038e27f801a819f186c3798ae4813f165404f40478c6e18f432d88ba8077245c30e8b971592132200cc099008d005e38e84850e3d00160038e7b0022001c6cd89850642252c002803b061e148c06789cd0cc2006426f855b09da115c80e84c102960b4c1ee801713c2038c88b86cd139d038e4a584df097213042e08409139e13dc4a5855b00761d8448f8917154e2e5c609853113b2023423f81691afd033e00880071b362614190894b000a00ec1ad87170be21d8448f8917111a2a9c5778b970eb2278406787490c6a09e414485cb0b6a33e2067cbdb17fa104c0a0901f051100ee206875b09be3622002c007000a273401d84171cf500ee0038e7b130a001c5298d9b06b60c8400289cd019e099c4ed8761123e245c5538b9700762f745fe81410eb20a344f040cf93b61d6c4e88761123e245c5538aef172e00ec5ee8bfd019e00f407185c90b7e17e2071c1411296038c5c4864d0c3e06ec419917104ee1e544f040cf828212740718b890c9a187c41982770f2a033a071c6e7019d00ee3a484ff0c8e17b437389e0800b2614190894b1b36001c008830f0076001473d855b0032038c01e829b07ba0afc07c8401139e30e422e8bb6857f148c3a4874d09fe102414b429b89c2115c32d80f9819e) (ReplayFast.packedGroup 6 0x4409780d10dbe27544c2834f00fa26dc1c58c3f04be0b42068c6bb15b604bc344868704aa0eea060c0bf00420bfc4f08039139e27544ed89d71bd22c040608011130a2d2c0cd8761123e2a9c5af891715de184c2de85bb0f2a07941778277055a2e42060c2a70542442205fc3cf0ec202fc01089e11c720bfc48b8aef13aa011c208807d01a102fe3b08dd90042278471c80391232247c48b88d70fda2a9c57789cf13b2276c4eb814b062e02fc7228abb202e287407d8649068605ec11f821a817f275471c89d913b6275c4db82d90ec2246448b87ed15de2aec6998ebf0f2a0d3410c8a671c6e3f82058c3810f1901f613382a7163d011e4f08e3923ad00861e78021008e02c4047807d16ee3fec4eb89b7130a00143098767123236fc27b8e7a816300847fd820f0072273c27c89d90c362ddc1a2409789f2340a03ec07d041d011e1e78021008e083c04b807d96ee1ad43de8ffb15b601f467680bf19dd025e010820f16ee00e44e789d7133e2614309839680fb1ef424f8ecc808f2784010807d089e025c02383411359011e0108047012e083c03e844f0f7a00e44e789d9136e13e45bb85e705661424378861b121604744c283690e9e200c36c893b108e38b419e82c902fa219447781c701d60302023c07d089e011c95689ac808f083c03e8039008e001c6ec8763089e246448b8aef25c24cb427c92ff016102fe12f86750d1a0c041e0409796ee001a03ecffb0041011e5bb8021879e00843ad8112804302fc227807d21a200844268047136a467c4bf4047800e2bda010c047004204b404b407d808e008405f8097089e032432d835b00f9025e05f844f023e03e404b89e0823f113c4f0835b09e103e60238021017e113c01c80a5039a083c2788a07136a290c4e584f9228502fe08980f9017e358c0b2875b069103e6089875b008e044c2a2802101f2001c08f835a81f327840a281130a46011c21680391c72276c4e789d9133e261457b861b0ec60aac1d18919123e245c57d8f9b154e2bbc27d863501f2191a0a2c04702261514010811f028a26d4521897f0b3e48120a2ce3913b2267c9028968823f0e0401c865b014a06c40f0811f165a0d9423d8087167a21d40c3803d0416054c29e843f09463c3431f412d8cb6085205fc4cb19dd02a61558afa80430f3c089802113c2275c3ad80050072273c187899f26e637a410780a90c2613e44db8dcd265902a61c0812d05b500864ed80470226151429185f100721d8c48c891f122e235c4828aa715de273c4f089d702a20b946f4861316ca2d7c010840d033a26dc75f88ad0f2a18d42d5839f0a7a3b3c0a280a9004602fc4a5419d8ec6245c5778343041e07b43ca8793031b050c16f415193ae278401c89cf0ec6245c577891f154e24644ed899f088e083c27c87950c2604cc5af411382262782096c1ad19dd044e09683ce802f005c089414594ce335454283b7051d04b64e88761122e2bbc6f48fe3041d018e59b89d0808f0f3c4f08761122e2bbc1078de91fc627443ad8047139a04b41078039139e1d8448b8aef1bd21e4c2e28145028613e448f8aa7123221244cf83a10ff60afc03183dd1751018e35d8039139e3a1c31b818b031206c40028063130904b601c89cf13b61d8448b8aef13ae0fac0a2818d1bd21e4c21d8151136e0e7c3b0891715de3afc48f8aa7025901065cb84f7081e38c41e98309008106360a2839502cb34fc677415189f22ea2096c5f1025905163b08dc3122d04b61a88ece8227367c38f40fd89f236a2026c1b10311011e4ec89e1009a011c4ed83cf0dc61d8448b8aef01a31d6c99640bf89f217142548dd4808f0f3c4ec89e113b6011c01c89cf041e1d8448b8aef185617147238143123e2a9c3718343017e0b945c88277241d02fe3b0891915fe245c5778c2b0b8a13e4723814314ee26144cf82ab02c60ad470887fb1cce1f4a023c0bf011e1d8448c8aff008d02fe4ed808f139a1d8448c88d703e1023e01c89ce809b469c1e7404799de0a6c0d983e480730f3c0688039009a02fc200808f0d762de4023879d0d11023e01c85930022034402680bf011e276c3b1891f154e27640378759177502fe2c989d5007201342f68011139a1d9448b8b971f8604e2047cc950d8a33c412f80fc809b00e42c980d1130a278402689b70226023c0b289cc811f164c01c89e1009a27540088765122e2bbc5cb8d310b6204b46ba404d8b26034413782ff13aa278401c80110ec2245c5778d31069e2c4c68886df072a27646c682f5227a100c026405d80ba023c05f4105855e0a52068c0d10eae0f3c08289d0821b064c81c410593ae03442c9803900221d9448c87590bda13fc5368da281a30f3c06881050072164c008810d1a6226144eb89b7055a27542a08613066e0632086c0390b2600440688765123234c44c289d7136e27441568e80813302643b2410593c20f3c69880d10072164c3bf80111ba227544c289d7136e27341c682ad1232245c49088d710922bbc4688e011d1e19bc45683350e2e0cdc45a8613225e1ac461140d193c20f3c01c85930022041419c8765122e2bbc0688797072a1e2c17a4105879e00e42c98011160a3a2c068c5931ba234c2059c2ed020a44e204cc917172e46e46974097800e13c201cd14d007101f64ed8af713c100e61e780970072))) (q (ReplayFast.packedGroup 6 0x17b450a84ff02121d9a00ac0bd195e1d8c48c8b27162e3bf400a4065816202a44f084090ec6245c577891f154e184c31a891911ae2c5c0898b9714ee261405f8d3913a2019420c41138d5a1e0c125862a821f1d8c48b8aef123e2a9c48c80bb021b0dcc58e40bb962e3be43098635164e10646ea8fbe80cb185c45540158c26005405d8064817f184c27f889f056202fa020c0411f610426004891905a6227a081c6a718e503f639e885f0d0d03e6185876481ef1a240dc873f04fa0a92047c4f9011d034e3508a2a81a307cc48c403380120fda00bc03304da005a054c0a9079d01ae1bb806b051500563b0891f154e245c57790730c6a246458b8efd111a105c03285010a062d84064841919aa0aa470580bd0fce0c8400a40c98b96385409f8cf8815302a44e740bf9dee2c5c77e8b27113a170469c87eb083215b43e583cd21b502ee2808503017502f61bb8b1c8177009c3f5887f0f960fbc08640658ec2247c553891715de41cc31a8919162e3bf45cb88491bbe3bdc32182ab05623c9c20c8531048a333c0cc831f00c902ce07f8d43016502a64eb8985000a02a4058c00913bd02a63b08919017a184c3b08919162e3bf446b862115a21fac7048ddf05623cf41639038812f025c3b0409d8eca025e0218918812702547dc407d8392289a039c2b30c260e746ef8f9b09f60272020c093172100e64d789950556368a010c4f91a8900261e780210a4e00e40048021130a001403989cf00821d9448c85ed15fe24844688917172e189409c82ab0412307a039c0090042261400280410bda00e44e789d509f21ed42f485e7136e0da43b382ad1232227c4858aff10923c144ec818b05823a1a030c5b300c217d2020c3cf00e60024020802100721dfc00889850bda01f44eb408f8c5a3ea444f407d8eca246457f89cf012e13e4424891701fa267c8ab850f0556184c3518a6505fa0dea020c3cf00421d640048021000a1e3c01c804100fa43443ab8767091224645f0889e80fb1ed41d7404180421d5c6ec80090042261400285ed0f1e00e424480411ff6434453040419bb200143b38919122e235c57f803f012e31040c082ab05622a742a5403f93fe02a44d14009879e00843ac80210eae00842f6808f09f2002402086bb020600fc3b08919113a27545d483dd020e116484689d0807f00842f6808f09f2002402086bb02060af41a1838120120ca407b8a5703a207a401e876503562f54343847108ce246401f805b08b200bc44e81e1021e02e40368805102e3de2020c761008200842f6808f1232276427c8197133d010601085ed011e13e40048381192a295c3b28bd5123e016c5538f910362323a006c47d0c360032004c0210eb2275c00480210bda00e44e784f901a6267a004c9d700421d5c1c0808f001227540108041006217b44ed81df00b60b741878761124223441ac8917172e247c55384f9133e097407489d1017217d40e581170212324a020c04100e71d64010404193ae008402087b300e617b401c807d13fe26b44e1876109f20b3a03ec0210bda185404784f9133e26dc1598dde80e70e040588b49084a048c0c2404193ae00842f6808f00e6276427c804080e727644db80210bda276c04784f90ec2246483b818b15fe2a8c7c8400980421ed41b180210eb2275c01085ed011e13e45bb87b5071200244db89d900830a444cf4009826a17b41c08cef04ae068480c8365076200240924021879e278402080bb0cde008401c89cf13aa1d84038c5b109f2246448b892103ba2bfc44e8aef11a210e4287856d0bd63ba41e3816e808300e403e80bb008201cc0388021136e19dc32a84db035e0562038c0710192194c6ae819109160fa4068404180820f3a039c2a1017601f435a80b301f1010605f89d700fa278401089d500721d8448b8aef0c26247c55386351242234448c89cf05ca1c5c0898073008239ea089c02113c201cc70a40fb895e23f207cd13d06ca08a4068c2a7005d02fe4f08021007202fc0088765122e2bbc53b80d1089e43444e789d513ae267c4c289b70c260bdc17e8d3320ea44c2068c039004202fc0088765122e2bbc05d807d139e27544eb899f130a0aac06883a10746184c3b2891715de246483a80bd1efe377a068c6b50f2a1b7c153820c817f02ec03e8021007202fc4e7844f13aa275c4cf89b70ec2184c15981791c2a377c48b85bb0b6e16f427d84fd14ee44c404e9151214d02fe35a80b307020d9415382a1165d02ee1e789e1017602fc6e989d88177276430d89e101761d6c0108bde81772784047807d01761b1401080d101f200443b28919123e245c5538aef1d16267c4c291df0556113c44f81750a3625a207cc0210176023c068807d0d8a267c07c89b70a122e344b440f9933e01f405d86c500420e040ba8a5712d203ae3b2921b123d0346074899f13a23a2c27b818f127a24ec44f82e7167d02ee1e780bb13c1003648c889f123e2a9c48b800d1f360ad40ea40bb81a23c7a020caef0bd62e5c57f84f70c8638ec741889f1b52299c5c882bb0572010466783c503ce02ec2fb40d18042374401c80bf0b7616f46ec89cf13b2275c3788761193a246448f89170fda2a9c577920f23be09dc77a80c11722073c1a682191c0903068988132817f00844ea407d879e02fc01082ff13c200e4060807115b6) (q (ReplayFast.packedGroup 6 0xa675680ba801f2c5c756825880130f3c03d8009130a00c4007808d0ec9003e03d8009130a00c42f68717001e00843ac8071007d003e007817b013e01ec0349117005a00a40ad809993a2267c4e6835512d1003e0048985006205ec38b807b0eca003c046c5ed022204bc27f861b0211003e3b28919162e17b4312800f1a721d644cf809b05560234283890a811b0aac70887cb086a0ad203dc757001101a63ac800880bb283c4d689ed12ee0ecc3b3400f9452283c2d684ff0eca24645a18b17113a1f6c67b82d70ada12047f94009879e05d4004800f13c200e604c89d0801f05d4007817b130a02c438b809f00b900264f08985001205d4058871700b900264c2800f007214fc3ad800902ea1c5c03480b105d61d8c48b8aef1dd21d8c48b8a7715de247c3ef801f026227344cf896901ae070414f829920fa03b40468323129501a6007817d02f500260588985001e05ec04f8653007205d42a285db139e13e4623894b02ce029c29e800900d210fc495863680d30a4c56980dc807327844c28039028a05d400780b10e2e03ac3b1891900f601a44e7407b868601ec080c94b12d2027461d82e5123e245c5538aef02c501ee03d911681d71c5c05c80eb01fb025c4e740eba22e1d6c03d809d92d2267c07589d880f744e40ff403981fa05140ba800f01621c5c01c805d8eca24640c389ce807302742f8875b02f619544a589cd133e1f341558919123e245c49080bd0c5a2a9c5778a7710263ba414f86170ff61fc4411816100ba0afc53580390dbe41f417b8e8b042602341ca86b3020208dc03d409d82f61c5c05c817d013a273a0bec5910b2a056a07ec985001e05ec0ba80fd02fa13e4623894a82fb027c4e740fd816205ec00780fd028a1d8c1a18919123e245c58b8aa715de1e044b48691045e27640be9139111d03f604f865309da1d6c26f8423007a0634058876501fa273a0c6c6b322b9061e57f81f31ec506063b18c73163a247c48b8373154e2bbc1ce828682fb194c5c24175879e27844c280b1030205141a18175139e1d9448f891701fa2a9c57782e502c705f44ec40fd922e2bbc7458919162e34e453b891f154e267c4ec91df0556058c2bb856912163bec07e87ea8303003c0bd81450d6602cc11c824d041a08a436f816b06ce0da41ca906f016105f630d863502f905160a283ce82eb102400740d1837644ea055c22b13a1026e04d878080e31d940688bd480d313e45eb8042801f0f3c4f089d5001e05144e780b10eca05ec3128c73130a246458b878506d2093c48b8aef1242234472481dd15fe1fb41a1832d058a08ac4e8806913b2477c30d86f11a2202aa034c92111a2246457f87170cde01c47f980b3090a121c32085f30a2e16ac02d80690196252c0d2832e828b1d9448c8b1724f602c207ece09038a193a055c90b015603f45c884fb112209cc5f6400f801e0f3a07ecd390aee0602055c919122e2c5c5778d390155003e4f089d5001e19dc4db817b0ec604b448b8aef01fa02c448b8aef1d16276448c8b170aee245c577891f154e186c378887b0c8e26149078d390ad209dc77d40fd863a1b7c3c987950b620e541ba80b3200903c60788780815b0c5401740ab8ad215dc0ba87ea801f003c4f0407b828a4b4a007c0ad001e1d9448b817b03ae2bbc09683e30caa1acc6d0863901fa2fdc11b8403035e44e4017807b015503e636f831c815b003c3b2891715de05ec32a84011b420f8a007c985016227840bd812d0eb603e40c389d5031a100c1fd80ad001e1a4436a83150b620e0a007c18d08060fec056865517ee385c151802f062a003c2d8832b089a3a2a056c6550d6603f40ad8bf72272003c03d80ac830f19546d08187246e245c57789d51d1616c40c78193862a1b520c7c63f035e062a0c6c6550802150426186d5042239bc01781b503ee0812030c78100c207620c5c31506ea00ba0c3c543125a2fca0c0c5690fd505f643d8c1b031a30220bdc015079d05d669a86f70f261e542dd853a80130024141416f801208820b2c00907ad0566004819482a3002488d414b8012188a0a2c009083504fe0048d468277002421041398012472a09ac00911f504ce0049244825f0024520412d801209fa092c0091365048e0048a04823f0024517411d8012293a08bc00913e504460048a14820b00241c840b7801228e2057c0091391005600a89d680cb3ebc5d6811116f500e653582bf0f220bda00ac00913be01943b18919002a4e4433789850bda1d8c48c8b171a72184c46b81131cb6245c53b891f154e04742bc87ef0fe620fc3ac8039135e1d3443c8193038a2e3c17b87f504f6087a032c009002a00c40f7401580120fdc03280a913c2261400489df0ec6245c577891f154e184c31a892111a2246458b88d70e2e142c0898b27017a094c7d280af002a16f42fb89d101922c3a057c0bd13aa00243b18919162e184c46b8113164e009c44b87ef122e29dc577891f154e094c30b8e5b0c6a22742de8797183627644db83950276353c0578117016602da057c0091cb626dc4cf889f03fa041405983c3083602ba08ec6ab18e5045e28284610ae1005600a8a0a817f07d4065406580ca02c463f89da807300e435085fa80cb019401880bf26c21d5c4c285ed160e184c46b8b1715860b0c1b540bf80ca26143ab80090c26) (ReplayFast.packedGroup 6 0x2ee0028653064e0e3c528813f048102de00280010bda1d8c48c80b902de02a602189ce801b008400689bc814f282c27f82f080c3000401887170bda029c3b3892111a2245c53b891f154e246458b809713fe268c4fd89e305663ab403040a7812e26ea04dc005074e038412f9116812b00040188048801f003c4cf408d933a26f407189b8801f2744007894a80934d84639400d922e2e5c4ce89c3001a26ea000c0b113c2000402489b713b63b7c3b1400193c20014046844f000226dc4cf82b3233e25a45c391e4811b026c38b804900021894337808d136e273c27c8b1d18e61d8c1b883731232245c5a18ff315de08cc77480df073a03bc1a5808f0ff5023600086b316da01243ad803880932784024808d089e0e4a02bc9d900ae276a046c0490eb61d8c48c8917162e2bbc4db8ead13b6274457b8eaf1d5616a46ea404993c201240eb80a70be2148c05480a70092113c00086b3160a012e29185f1265a35d457e86df0dfa1a243438ecf03ea04c401e822304990126002875b05ca029c046871700021d8c48c891f122e2bfc58b8861111a2bbc5cb80b7170e02bc04a80b9136e0e744e889cd139e3b9c04884170e6e3a8c0de8ccf006a33543f5804b009220fc1b8829706a605fc3c340b78ec6245c577891f154e24643f68b1715fe029c2f8808d015227647458ee70de2186c604887b0b96273c41a8277100215dc0de8897050e117c33d40af800a194c02c824c81531d8c48f8917154e2bbc745817713b1029e4f08001025a029c3ad844f0ec6246448b8b1715de1e04996887b0d221b7c05489d906321a22054c001025a029c3ad8763122e2bbc99686df12322c5c3c08691089e21ec32980a901ee2762054c00500022e1c04d40a7800a1d9448c8917162e2bbc3c091d70d221b7c37889d9170e1a2434380f72302194c42f409b936e06044ec408d8812023204ac765122e2bbc48f888d0be226dc1ce89d112d2252c4e68ee70122105c2b1408d93c20254227812d00021d8c48b8aef10f61e5436f808c812b0004096875b0eca245c57791d70dbe1bc4046c31d13b10046002859501ea01ec008818880f700b488b4011800a1004008831080d7001c0fd40158dce4142008c92b0215000605889e113ae1d8c48b8aef0c26247c553891911ae2c5c0898001136e2744048810d04a5003e15980950ece246448f8917113e2a9c53b8b970a06140454d90ab1de20e640e28a6b1e4e191c6c586f301f500064eb89e10eb600444db85230ec6246448f8917162e2a9c5778a771df20004007806b133d00463ad80110a4602bc08e80b7002a048c09286130be20acc3b18919122e227c27c806b87360acc5778a771aca3d5c57e806a80e3001c3c282511ec501ae7be8ece80230044058400181be043c77489ab060a0acc1cd90a7000218b41424011936e00444f0810f13ad00462048010802b02bc08e80b7023e049409a8613056605e43b18919122e21845778a7716261e5457e887b1a66429c6f380350fe20004142883f103a0f242cc821d20710046058800993ae26dc4f0826313a9001e15e8005879e00440038005130a17b400480b113b6267c3b182ab0206246405e8b171d521fbc00a807b139d00560028757000a2614058800913b60044003876312322c5c754891714ee247c5538849133e0aac05e85ed0c5a040c00a862513a213fc0128019139a25a40468333129500463ac8005879e27840028007002217c40048985016201c4075899f1bd2273c04d8763055613d421b806b01ad026e0038009133e37a417480c9019d01c6002800701622614008800913b6267c0648408800b2784058800500e20b943ad8763130a03ac00885f115ee246472d8b1715fe02a431289d1139e029c0de80ba80e302c44c2800900e21c3c00280150c4a00442f889db014e1022038c75b000a0054008809b002200e42044011879e02c400489e1002203b44c289db0ec6246448b8b1715de3aa445689d51a7216f40388109a0aa267a076c75b13c227440088765122e2bbc4ea800906ad03ae00489da81bf0e7c7df40c98ec607b448c8917162e2bbc53b80c920aa185c53340719eba299c7578a84807707b40818a868033070448c891709ea227c53b86e900320bea012cf5300761d9a001c763122e2bbc14f8cd51132210c53388930ff6247c5538b8f10f2040c4828919113a015c03880250e3e2c7426b8115057e15cc001846081bb08a412640a78ec6246458b8d3902063aa448b8aef123e2a9c3ef8905113a212402b86e715ee07b43c98143150a1fac3f987ef10de299c40b8891105e41540e18277014e21e4324819f0e96187416684611ef102ee48b8aef12322c5c754891f154e241406480178dce1e4c0a1886f01760e9413b9317002d0236155808c81af1d8c48c8b171d52245c577891f120a01c2067caf70dce2d2c0a1876312322c5c754891715de247c55389051d5e34e406783a11d9e14ac03840cf817603267548eaf1a722a1205dc14310de230c12383a4814f1b9c57b8b4b0b8e0e9437781bf002e206c219864c80e31b9c82a80708137153425f40918b960e7c3cb408d8fe61fbc542882f011a067c11d87d2811b07145c782fb0122118a030c271019e018203dce4f011d01c654287d104d61c7a004c009000a0f3a034c1390222045c01fc0c901bd)))) (q (q (ReplayFast.packedGroup 6 0x2c741b4908310e60d7c0a78483010e05c2026c03d13c20124026805193c200f4028807926e602e43b1807513a901e638b804b00ef0014038cbe701c1014601e807100934dcc028804880e300040388761139e1d6c039c0ab13a901c600280810aaa148418a837507e600bc95d81a7077a035201ec03d0161018604b8a06807b00f403080698e2e012a030c00506622f9c797403d816200f40008ec9000a1f74126403d807a27847648051800200d4022c0050166011201ac761122e2bbc00080b317ce0d9423d8361072a2cf41df87950196054c36f8034807b00f4026c001009a1d8448c8aff009e1d6c028404f9d92009600080b307522f9c012404d800a03841ba837e806b06943418035041900f63b08919162e03340028001016600f4022c2310c820dfc35b8312807b001400080b3007a0cc45f3847b06c22cf41df81490196054c0d28084807b00140d4875b00ee273c00380b90ec2246457f8b17007a285c51d8489029606f43568627184a36a43f78045206900f63b0891715de2f9c1f18025800202cc1b083950756385401e85ab017d002657f8b1700e100060008009004a1d640e6404b939e02e404b4025800200949b98759001100960588005004a055c0d889cf000a00242f68001061e2f943b0836912320b8c57f8120805308b40024025816234a400480311d9202c200dc761122e2e5c03e8919162e006c46b891f154e02540308613145626a4505823d099100760028f5920d2308a004c02913b602c44f0800913a21d846388919122e172c2e48b1715de09a44db4009800240b40028001061e00240e689e1009600940d882751bb604cc09581052022096c026801d080a081c3b0830701a101360028001001207342598024809700140008009039a0c3c01281b104ea12cc6ed813b0d9e020c00e926f024e0412004c00913c200a44ed86e70f8100260028009004a06c413a813b00b618f41ee876112322bfc28b89ce804b00a40194009800a0b9405c802502ae06dc1f089e1001201a201ac079000900a6000830f00524dcc22789e1006a012c02680bb01b1013600281cd036e4dca025c3d913c100d6000803526e60734058804d22a21c5c4e78761012e246448b8b1715de1e048ef8691009501360db8004806b148c01a804d000a00040e69373061e19540d88a51044e04fc171404d939e00048a889b713ae27544cf87611c2a246448b81dd0b762bbc53b8072806b00040e6802526e500a6000804d0052074c4f0875b13a2026c05880010ec2245c5778ee7172e247c553888d1232218458b8aff03a6013c05c85f105ca1c5c4db89cf12d20e74048809709ee06f401a87f114ce20fc40e805f139a105c39b83e70552333c0798a8503c60aec1b8864b0f0605fc1a9405f800a194c1c78a51042d013e3b08919122e2bbc7738b1715fe26dc4eb89cf1df20e740488b2715b900a605880290eb62784000830f0ec2246448f8917154e2bbc05d8aff162e26dc4eb89d1139e3be404881bd04a500a6002804d13c2051c20487611232247c48b8b17154e2bbc4db802913ad0136058804d13c21d6c027805e80cf1a1c34480f7032207d40c1918080bf27443b089d50456273a027c0050002074c0708151074d01360588005028e0022012c3cb000900663b08917172e025c4fb8ed913c5003e3298d0c801b335408c40018162001400680010f1e009400780190ec6246457f8b17014e1224064850f0f020f74348863d009a18da00cc00d001e009400085ed0f1e00644ed80a709121d9448c8aff162e22740648bd50a1e1e1475783b912961e04033805f07ba1a4412787d70fde041c40e808f08b22e6c1a5804e819300944e74019800a00340078025000217b43c780b9014a029c244876312322bfc58b80bd019227444db8969133e0acc00c40c9800a17b419389cf0f0a0da42cb40bd80862802012c00d000217b405e80c913b61d5c4db89cd133e2744159802481931d6400040bd801e003405e84010ec6246458b8005222e0fa41dc40bd8162003400085ed0ec6246448b8921162e22745cb88d10f0227544ed878502061d5c4e880e916f605b40a08e6b1f5502de00280810aaa3a4a04fc0971401003e006800e812b246458b801b122e2e5c03e806101a502362668a2a8037006c4f54061922e2e5c48c8b171f86056200dc57913dd003e5858762801b02c400080310e2e17b43c7801b014e00343ac800f1386186c046400d800200c400d80a700c2025438b85ed0f1e027c3b38759001a003e4ec861b001d018600085ed0ec6246458b89d913aa274414e861b01e1006e04a8001006202dc03080a7017a017405c80010bda186c0468767123e245c5538b9713a2273427f84170b7e2f6c7a9801b17fa09e42e182bb199d02f600281b10caa2b04785867f0d223d92053c75700010186002800100c202e404a87170bda068c07e4061800a02dc05c8095000200c42f687631232245c5cb875900c205bc1c280a6817745f400240b7800a025400080310ca6029405b87b7013e02ec05e80010bda00843b3800d0406246205ec7b70bda17645df80e50252059205dc0050ca60c9c146838f14a22a240a88240816f025400080310e2e17b43b18919123e245c58b889d154e2e5c05b80bb13aa27443c084ff0b5a3ebc4cf89d9121615b41798671241d) (q (ReplayFast.packedGroup 6 0x4d844ed800d800202ac0c5400581622f3c00c801f004600149b9871112322274006802100961a5435386a9163a009c01189ce801b008c00f80050e224dcc2f6801b0d5225a44f0801912322bfc48b8aef162e0034456802913a206f42e584f702120922014c9a313ee349427a401b801a276a002c023000a1d644f0804b0032018a002c01b009e0012011c01f00360064002800d01aa02dc9b9818900461a5402e8059222d008e00c800d12f226bc508835513dd007e00d869100320034000806701a601d405280cd013a18f402d83dd07f2122c3b080c31232247c8078aff154e03144b585128037003495c40198eb60064030803c803302e4000800d000a008c348875b0036006404f86a70d2a01849b987631232227458e824f139e13e4013401b8a9217b414081f9049a023c066807d02ba02640a780c7044a14f431e83d50185001600680b900a6006c002801f004200a49b9871118e6246458b889d017a1e1435386950d52273c013c0b917aa046c01387ef112e202425b806c8053017c00f8053001a1d845e78919122e24840468b17113a2e5c4688064803f17b402981d7000b006c029800d01721d644f08761122e248457788d113aa2f3c002809f016a1c6484e4005979e0034029801b00d200043ac804301c200a400f8b570009007e01583f907fe007c19f81891e8e02ec061400580a60034000875913c233f41ca8043005203843488005008e01a47c482d5061a1194050401b80a601dc00d9373013602a405b808112e6039c4d44081801a02dc0c48765122e2e5c48c889d162e02043c087850d220da411b80d1014502a6029807700364dcc3b28917013624844688b971232227458b89d500cb0034000834302b21e045bd80650f0a16b427f8115103a093c2b684810fad026e2f681d6803701dc0408053001a0004069809b019e023c00d837480a701843ad937300a602a400083430eca31cc4e78b1d123213e41278aff0a22143c003c11b090e001a054c0610eb64dcc00685ed13c2014c3b18919123e245c57f8905154e2bbc456899f17ca31cc12789cf13aa00345f28001068637a44b489db0596146c487800680c3008c02fcbe701ad014e011800d01a602dc06f875b26e6062418a8c730d2202fa021c00d068d008e0068757068d0036058800d0f1e0004030875700be1224018875900a6008c9b985ed0e2e02e43b18919123e245c5538b97008625b44d189f71a1627fc0e0895115f60ad432582b71e4e17f42e18d9c80c300343ac805300464dcc2f6871701721d9448c80a900a602dc011800d0eb24dcc0308765122e2e5c2f680ed01ba25cc073ca0b06aa27a206ec00d0bda0004018875900c2014c01193730eca246444e8b170f0a0da406e818501ce2dec4e840ed934226a47e189a4800b11bc00240eb971a0012072cddb0009038e0f0800481c30a2400240df82de001206ed083000903665c3800481af04dc00240a5814a001206ac1a30009034e0ab800481a3413c00240cf83520012066cd1f0009016602c8004819303d400240c398b2001205fc261000902ee3868004800f001c7b440ab8fba0012053caa1000902768478004813749ac0024099a576001204ac35d000902460039132811f0dfc0024087a01a0012041c083000902060408004810b0b6c002406d800e01b203fc37d000901f60d9800480f306ac002407583620012038c325000901a6193800480cf0cc400240618eae003202fc0050f6e020488b81a114b635ec06140538162003401fc0311d9100f69b98c72801b0034058400f825a02cc396806702d605a434280ca801b27840068001007a1c5c01f800f0096075c00cc00501023e3c88b84030a71003e002803f001a003c01e87170172068c3ad8018807f0014006800f007a008c38b812d007e4dcc3b1891715de012c0b78bbd01f202d201fc0050e2e02e43ad807100310036007803d0046003401f8099009f001400081f905110136000834302c500fe00681d7001a003c17280b913a203a401f89cc801b000401e80230eb64dcc3b1891715de003402687950dbe477c0ff824c809b4dcc0008395013a02cc788824c801b00f4011875b26e61d8c48b8aef001e1c5c096804d001a1e5436f91df0d66019a006c9cf000e4dcc3b1892111a2245c577891f154e246457f8001068627544cf8969045e31cc0ee8e490742003458e404d800a000401180811f1e064c0aa4023800a0cc405d400f807a1c5c05c80b7001e0184002803d014a00040269373001e02dc21689cf0ec6001c48c8b170f021e1412784f915fe245c577889d168600041a1899f00fa014c14f8ee90046171c533886906f1003e01e805f007a02dc0008069000a04b4052804f0d660114059800f00ce31640af9138809f0014329838f14a20dfc01780ff00fe413c1da404d800a0e3c144403d8162013c01e8079009a1c5c025807480fb001c12780010686273c4cf8f6909f20a7c7748053023604542e385150ae60534533404f807a01e4027804d000a4dcc000876312322c5c88b85950b2203341be822906be053c2738365010e05cc00583c080f3013c02687170136012a027c04d007a013c03ad3730eca246458b800117ca03341b4805181660142027c04f13c1014606e8364809b1c5c05c804d01fa001401e8051027a01dc9b9812d0002) (ReplayFast.packedGroup 5 0xc02b8003001a4a24639400393c2001c0eb8007001a003c00189db0ec6245c57788ad0b8e247c4828919162e00144e78de9133e252c8289055004200ea001c00f001a001c4ed8763122e2bbc45685c50b8e16c448f890512322c5c0048de9133e2754828800303b60042007c00d0ec6245c5778009000222b42d589db0026329c007401383221af416a900f019611941de4007800e2782007c08f0025001e3ad800f0ec6246457f82e5001a2c5c0008343002a1e143c08f631d2e093c00340158ec6246457f891715de247c5538905162e00041a18de913a2276c3ca9215037a10dc00a8a85002d003e4f0800f139d004e1b0835f01fe2cba007c00d0eb61d8c48b8aef13a2276c6f48fc916961024074400d801a003c00989e1003a1d8a009c01b001f2784006800f0ec61c5c48b80090026008c0578072801f00343b18009001e27843b1875b003b245c577891f154e24644ec91df133e186c604863507460302007c919162e2bfc00280010eb6003c3c283690242038a007c6b30e5a0364059801d001e05a4065848d011d00360068027139d00a6016807d010d009e0048001004a2784002800106860402012c0750caa03ac06d86d50106026200dc2e513c21d8c48b8aef123e2a9c026400d939e003400486b30ec6245c5b6801380120364002800113c225a44a589d1139a00e420b801d01d23d02006c0090d66036438b8763122e2bbc48f87df000a00044f089691296273c5b6800d0eb62734774899f0026006c14f81c103d6022456f40238ec6246458b8aff00020d0c27c8785012e31cc74b84a9090e0242010c4f909510076126807f00a1002605880091a5100663ac8094801300fc76480330032007c4f08009004a012200cc0010012006401083750166023c1b2836110e60254181808480331d6c004800503a600046398b1d0d220da4803814f10e60252006c3750166023c1b282290159002600c85ed001200344e740199d9200cc00e80010042011400c802513c10076019800d003a007e00489ce803b0004022875b003300d44f040098ec2246458b878109f200041a1876117ca2ea448c824f090e0022006c00d00321d6400e400d8032003400ec005003d003600680230032000403880a7222e37643b0801d122e28ec5198aef2362306a006c033004600840064023803200143ad801f839a31ca00cd0bf26c2006401889da8033276c00c801f004600863b0891f122e2a9c5778b970041008e002875b0399008600289e112962744049800500020d0c4f0894b13ae274477490730081007e00c800126c202ac3b18b4313c201ac88b89d48037171c1d187968033))) (q (ReplayFast.packedGroup 2 0x1e4005818506de0152005c5ed06be0d8411a8055006e002a009c369163900463ab8002801f000c00480050002001c006875901c6020c03d80c91e6a00bc03e8229005209941008018801b01ec047400780061d5c2f680050eb20db2001c0b10006002400281cd03a60004072830f00ea022c0434003801a) (q (ReplayFast.packedGroup 1 0x1d640088009000a48dc003800d001601bc94340138002000c3ac8009004a002c00281cd0025002e000800900061d64002833b005217b407180950106) (ReplayFast.packedGroup 0 0x1e780b10002000c00f85ec8003003c00980010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h51 h52 h58 h59 h61 h64 h96 h105 h110 h115 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z995,Z4119,Z995,Z995⟩,Z1733,Z2466⟩,⟨⟨Z463,Z3644,Z463,Z463⟩,(R u71 Z1144 71),(R u6 Z1915 6),Z2729⟩,⟨⟨Z618,Z3827,Z618,Z618⟩,Z1354,(R u57 Z2078 57),Z2834⟩,⟨⟨Z814,Z4048,Z814,Z814⟩,Z1514,(R u110 Z2357 110),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3470,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1032,Z4137,Z1032,Z1032⟩,Z1774,(R u57 Z2505 57)⟩,⟨⟨Z503,Z3707,Z503,Z503⟩,Z1196,(R u7 Z1965 7),Z2764⟩,⟨⟨(R u70 Z667 70),Z3863,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,(R (R Z2167 u105 105) u122 122),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z872,Z4065,Z872,Z872⟩,Z1552,(R u110 Z2377 110),(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3525,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z4160,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1836,(R u51 Z2606 51)⟩,⟨⟨(R Z551 u44 44),Z3750,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1272,(R u71 Z2003 71),Z2787⟩,⟨⟨(R u7 Z704 7),Z3885,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1427 u96 96),Z2251,Z2908⟩,⟨⟨(R u51 Z907 51),Z4083,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1586,Z2394,(R Z3312 u96 96)⟩⟩,⟨⟨⟨Z428,Z3591,Z428,Z428⟩,(R u70 Z1102 70),(R Z1875 u5 5),Z2692⟩,⟨⟨Z577,Z3784,Z577,Z577⟩,(R (R Z1320 u89 89) u122 122),Z2042,(R u51 Z2807 51)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4031,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,(R (R Z1477 u89 89) u125 125),Z2270,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z956,(R (R Z4101 u32 32) u96 96),Z956,Z956⟩,Z1696,Z2419,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3415,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,Z4123,Z999,Z999⟩,(R Z1744 u66 66),(R u110 Z2473 110)⟩,⟨⟨(R Z472 u66 66),Z3653,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u71 Z1152 71),(R u70 Z1935 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3833,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u123 Z1366 123),Z2086,Z2841⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4052,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1526,(R u110 Z2361 110),(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3488,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z4142,Z1039,Z1039⟩,(R (R Z1797 u67 67) u115 115),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z510,Z3713,Z510,Z510⟩,(R (R Z1214 u72 72) u96 96),(R u7 Z1973 7),Z2768⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3873,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1405,Z2185,Z2890⟩,⟨⟨Z878,Z4069,Z878,Z878⟩,Z1571,(R u110 Z2381 110),(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3564,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z4164,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1841,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z559,Z3757,Z559,Z559⟩,(R Z1291 u58 58),Z2016,Z2792⟩,⟨⟨(R u71 Z720 71),Z4018,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1431,Z2256,(R u57 Z2926 57)⟩,⟨⟨(R Z919 u3 3),Z4088,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u1 Z1649 1),Z2399,(R Z3316 u96 96)⟩⟩,⟨⟨⟨Z437,Z3599,Z437,Z437⟩,(R u7 Z1113 7),Z1883,(R Z2696 u115 115)⟩,⟨⟨Z586,Z3791,Z586,Z586⟩,Z1327,Z2049,(R u51 Z2812 51)⟩,⟨⟨Z778,(R (R Z4035 u32 32) u96 96),Z778,Z778⟩,Z1481,Z2275,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z975 u52 52),Z4105,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1705,Z2424,Z3353⟩⟩⟩,⟨⟨⟨⟨Z141,Z3427,Z141,Z141⟩,⟨Z1003,Z4128,Z1003,Z1003⟩,(R u51 Z1749 51),Z2486⟩,⟨⟨Z480,Z3661,Z480,Z480⟩,Z1158,(R u70 Z1944 70),Z2753⟩,⟨⟨(R u6 Z635 6),Z3840,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1377,(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z2854 u115 115)⟩,⟨⟨Z852,Z4056,Z852,Z852⟩,(R Z1531 u96 96),(R u110 Z2366 110),Z3231⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3501,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z4146,Z1048,Z1048⟩,Z1803,Z2580⟩,⟨⟨(R Z521 u67 67),Z3719,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1226 57),(R u71 Z1988 71),Z2777⟩,⟨⟨Z686,Z3877,Z686,Z686⟩,Z1415,(R (R Z2194 u44 44) u59 59),Z2897⟩,⟨⟨Z886,Z4074,Z886,Z886⟩,Z1576,Z2385,Z3291⟩⟩,⟨⟨⟨Z391,Z3570,Z391,Z391⟩,(R u70 Z1086 70),Z1848,Z2684⟩,⟨⟨Z567,Z3762,Z567,Z567⟩,(R Z1295 u58 58),Z2023,Z2797⟩,⟨⟨(R u71 Z727 71),Z4022,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1451 u61 61),Z2262,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z935,(R (R Z4092 u32 32) u96 96),Z935,Z935⟩,(R u1 Z1656 1),Z2409,Z3320⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3610,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u7 Z1122 7),Z1890,Z2703⟩,⟨⟨(R Z601 u5 5),Z3810,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1334,(R Z2060 u72 72),(R u51 Z2817 51)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4039,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1490,(R (R Z2300 u46 46) u61 61),(R u123 Z3086 123)⟩,⟨⟨Z985,Z4110,Z985,Z985⟩,(R Z1716 u2 2),Z2435,Z3376⟩⟩⟩,⟨⟨⟨⟨Z187,Z3443,Z187,Z187⟩,⟨Z1022,Z4132,Z1022,Z1022⟩,(R u51 Z1760 51),(R u57 Z2497 57)⟩,⟨⟨Z493,Z3689,Z493,Z493⟩,(R (R Z1187 u8 8) u32 32),(R u70 Z1950 70),Z2759⟩,⟨⟨(R u6 Z647 6),Z3859,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1384,(R u110 Z2154 110),Z2862⟩,⟨⟨Z860,Z4061,Z860,Z860⟩,Z1546,(R u110 Z2371 110),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3512,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z4151,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z527,Z3733,Z527,Z527⟩,(R u57 Z1234 57),(R u71 Z1997 71),Z2783⟩,⟨⟨(R u7 Z697 7),Z3881,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1422 u96 96),(R u123 Z2215 123),Z2904⟩,⟨⟨(R Z896 u66 66),Z4078,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1582 u96 96),Z2389,Z3301⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3577,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1095 70),Z1852,Z2688⟩,⟨⟨Z573,Z3778,Z573,Z573⟩,Z1312,(R Z2034 u8 8),Z2803⟩,⟨⟨Z735,Z4027,Z735,Z735⟩,Z1457,Z2266,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R (R Z950 u67 67) u115 115),(R (R Z4097 u32 32) u96 96),(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,(R u65 Z1679 65),Z2414,Z3328⟩⟩,⟨⟨⟨Z453,Z3629,Z453,Z453⟩,(R u7 Z1129 7),(R Z1901 u69 69),Z2713⟩,⟨⟨Z610,Z3818,Z610,Z610⟩,(R Z1345 u59 59),(R u57 Z2070 57),Z2821⟩,⟨⟨(R u1 Z802 1),Z4044,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1502 u32 32),(R u110 Z2311 110),Z3097⟩,⟨⟨Z990,Z4114,Z990,Z990⟩,Z1725,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3410,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z996,Z4120,Z996,Z996⟩,Z1736,Z2470⟩,⟨⟨Z466,Z3645,Z466,Z466⟩,(R u71 Z1146 71),(R u6 Z1918 6),Z2736⟩,⟨⟨Z619,Z3828,Z619,Z619⟩,(R u123 Z1355 123),(R u57 Z2080 57),Z2835⟩,⟨⟨(R u65 Z821 65),Z4049,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,(R u110 Z2358 110),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3472,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1034,Z4138,Z1034,Z1034⟩,Z1777,(R u57 Z2506 57)⟩,⟨⟨Z504,Z3708,Z504,Z504⟩,Z1202,(R u7 Z1967 7),Z2765⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3864,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1395,Z2170,Z2886⟩,⟨⟨Z873,Z4066,Z873,Z873⟩,Z1553,(R u110 Z2378 110),Z3246⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3545,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4161,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1837,(R u51 Z2610 51)⟩,⟨⟨Z554,Z3752,Z554,Z554⟩,Z1274,(R u71 Z2004 71),Z2788⟩,⟨⟨(R u7 Z706 7),Z4015,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2253,Z2909⟩,⟨⟨(R u51 Z911 51),Z4085,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1640,Z2395,(R Z3313 u96 96)⟩⟩,⟨⟨⟨Z431,Z3593,Z431,Z431⟩,(R u70 Z1103 70),(R Z1876 u5 5),Z2693⟩,⟨⟨Z578,Z3786,Z578,Z578⟩,(R Z1321 u122 122),Z2043,Z2808⟩,⟨⟨Z766,Z4032,Z766,Z766⟩,(R Z1478 u125 125),Z2272,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z959,Z4102,Z959,Z959⟩,Z1698,Z2420,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,Z4124,Z1000,Z1000⟩,(R Z1745 u66 66),(R u110 Z2475 110)⟩,⟨⟨(R Z473 u66 66),Z3654,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u71 Z1153 71),(R u70 Z1938 70),(R Z2750 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3835,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u123 Z1367 123),Z2117,Z2846⟩,⟨⟨Z845,Z4053,Z845,Z845⟩,(R Z1528 u96 96),(R u110 Z2362 110),(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3489,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z4143,Z1041,Z1041⟩,(R (R Z1798 u67 67) u115 115),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z512,Z3715,Z512,Z512⟩,(R u57 Z1220 57),(R u7 Z1976 7),Z2770⟩,⟨⟨(R u70 Z676 70),Z3874,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1409,Z2188,Z2891⟩,⟨⟨Z880,Z4070,Z880,Z880⟩,Z1572,Z2382,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3566,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),Z4165,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1843,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z561,Z3758,Z561,Z561⟩,(R Z1292 u58 58),Z2017,Z2793⟩,⟨⟨(R u71 Z721 71),(R (R Z4019 u32 32) u96 96),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1434,Z2258,(R u57 Z2927 57)⟩,⟨⟨Z925,Z4089,Z925,Z925⟩,(R u1 Z1650 1),Z2401,Z3317⟩⟩,⟨⟨⟨Z440,Z3602,Z440,Z440⟩,(R u7 Z1116 7),Z1884,(R Z2697 u115 115)⟩,⟨⟨Z590,Z3792,Z590,Z590⟩,Z1328,Z2051,(R u51 Z2813 51)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4036,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1486,Z2276,(R u123 Z3083 123)⟩,⟨⟨(R Z976 u52 52),Z4106,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1707,Z2430,Z3372⟩⟩⟩,⟨⟨⟨⟨Z161,Z3437,Z161,Z161⟩,⟨Z1004,Z4129,Z1004,Z1004⟩,Z1751,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z481,Z3663,Z481,Z481⟩,Z1163,(R u110 (R u70 Z1946 70) 110),Z2754⟩,⟨⟨(R u6 Z638 6),Z3841,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1378,(R (R Z2141 u44 44) u58 58),(R Z2857 u115 115)⟩,⟨⟨Z854,Z4058,Z854,Z854⟩,(R Z1533 u96 96),(R u110 Z2367 110),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3505,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z4148,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1806,Z2583⟩,⟨⟨(R Z524 u67 67),Z3721,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u57 Z1229 57),(R u71 Z1991 71),Z2780⟩,⟨⟨(R u7 Z691 7),Z3878,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1416,(R (R Z2195 u44 44) u59 59),Z2901⟩,⟨⟨Z889,Z4075,Z889,Z889⟩,Z1578,Z2386,Z3292⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3572,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1089 70),Z1849,Z2685⟩,⟨⟨Z568,Z3763,Z568,Z568⟩,Z1306,Z2025,Z2800⟩,⟨⟨(R u71 Z729 71),Z4023,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1453 u61 61),Z2263,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R (R Z947 u67 67) u115 115),(R (R Z4093 u32 32) u96 96),(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1661,Z2410,Z3321⟩⟩,⟨⟨⟨Z448,Z3611,Z448,Z448⟩,(R u7 Z1124 7),Z1892,Z2704⟩,⟨⟨(R Z602 u5 5),Z3811,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1336,(R Z2061 u72 72),(R u51 Z2818 51)⟩,⟨⟨Z792,Z4040,Z792,Z792⟩,Z1491,(R (R Z2301 u46 46) u61 61),(R u123 Z3087 123)⟩,⟨⟨Z986,Z4111,Z986,Z986⟩,Z1721,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3445,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z1025 u5 5),Z4133,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u51 Z1763 51),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z495 u3 3),Z3696,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1189 u8 8) u32 32),(R u110 (R u70 Z1951 70) 110),Z2760⟩,⟨⟨(R u6 Z650 6),Z3860,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,(R u110 Z2156 110),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z863,Z4062,Z863,Z863⟩,Z1547,(R u110 Z2372 110),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3515,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4152,Z1057,Z1057⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z528,Z3735,Z528,Z528⟩,(R u57 Z1235 57),(R u71 Z1999 71),Z2784⟩,⟨⟨(R u7 Z700 7),Z3882,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1423 u96 96),(R u123 Z2216 123),Z2905⟩,⟨⟨Z898,Z4079,Z898,Z898⟩,(R Z1583 u96 96),Z2390,Z3302⟩⟩,⟨⟨⟨Z421,Z3578,Z421,Z421⟩,(R u70 Z1097 70),Z1860,Z2689⟩,⟨⟨Z574,Z3780,Z574,Z574⟩,(R (R Z1317 u89 89) u122 122),(R Z2035 u8 8),Z2804⟩,⟨⟨Z739,Z4028,Z739,Z739⟩,Z1462,Z2267,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z951,(R (R Z4098 u32 32) u96 96),Z951,Z951⟩,(R (R Z1687 u105 105) u113 113),Z2415,Z3331⟩⟩,⟨⟨⟨Z454,Z3632,Z454,Z454⟩,(R u7 Z1130 7),Z1905,(R Z2721 u61 61)⟩,⟨⟨Z612,Z3823,Z612,Z612⟩,(R Z1346 u59 59),(R u57 Z2072 57),(R u51 Z2823 51)⟩,⟨⟨(R u1 Z804 1),Z4045,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1505 u32 32),Z2317,Z3098⟩,⟨⟨Z992,Z4115,Z992,Z992⟩,Z1727,(R u110 Z2463 110),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3412,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z997,Z4121,Z997,Z997⟩,(R Z1741 u66 66),Z2471⟩,⟨⟨(R Z468 u66 66),Z3651,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1148 71),(R u6 Z1921 6),Z2742⟩,⟨⟨Z622,Z3829,Z622,Z622⟩,(R u123 Z1357 123),(R u57 Z2081 57),Z2836⟩,⟨⟨(R u65 Z824 65),(R (R Z4050 u32 32) u96 96),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,(R u110 Z2359 110),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3479,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1035,Z4139,Z1035,Z1035⟩,(R (R Z1795 u67 67) u115 115),Z2541⟩,⟨⟨Z506,Z3710,Z506,Z506⟩,(R (R Z1210 u72 72) u96 96),(R u7 Z1968 7),Z2766⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,Z2181,Z2888⟩,⟨⟨Z875,Z4067,Z875,Z875⟩,(R Z1555 u32 32),(R u110 Z2379 110),Z3247⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3546,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z4162,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1838,(R u51 Z2613 51)⟩,⟨⟨Z555,Z3754,Z555,Z555⟩,Z1275,Z2005,Z2790⟩,⟨⟨(R u71 Z714 71),Z4016,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1429,Z2254,Z2910⟩,⟨⟨(R u51 Z913 51),Z4086,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u1 Z1644 1),Z2396,(R Z3314 u96 96)⟩⟩,⟨⟨⟨Z433,Z3596,Z433,Z433⟩,Z1105,Z1879,(R Z2694 u115 115)⟩,⟨⟨Z579,Z3787,Z579,Z579⟩,Z1322,Z2045,Z2809⟩,⟨⟨Z769,Z4033,Z769,Z769⟩,(R (R Z1479 u89 89) u125 125),Z2273,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z972,Z4103,Z972,Z972⟩,Z1701,Z2421,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3422,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1001,Z4125,Z1001,Z1001⟩,Z1746,(R u110 Z2476 110)⟩,⟨⟨Z474,Z3656,Z474,Z474⟩,(R u71 Z1155 71),(R u110 (R u70 Z1940 70) 110),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z630 u69 69),Z3837,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1369 u89 89),Z2126,Z2847⟩,⟨⟨Z847,Z4054,Z847,Z847⟩,(R Z1529 u96 96),(R u110 Z2363 110),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3491,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z4144,Z1043,Z1043⟩,Z1799,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z513,Z3716,Z513,Z513⟩,(R u57 Z1223 57),(R u7 Z1977 7),Z2771⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3875,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1410,(R (R Z2191 u44 44) u59 59),Z2892⟩,⟨⟨Z882,Z4072,Z882,Z882⟩,Z1573,Z2383,Z3257⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3568,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z4166,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1846,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z565,Z3759,Z565,Z565⟩,(R Z1293 u58 58),Z2019,Z2794⟩,⟨⟨(R u71 Z723 71),Z4020,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1439,Z2260,(R u57 Z2928 57)⟩,⟨⟨Z926,(R (R Z4090 u32 32) u96 96),Z926,Z926⟩,(R u1 Z1653 1),Z2404,Z3318⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3606,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1118 7),Z1886,(R Z2698 u115 115)⟩,⟨⟨Z596,Z3803,Z596,Z596⟩,Z1330,Z2054,Z2814⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4037,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1487,(R (R Z2297 u46 46) u61 61),(R u123 Z3084 123)⟩,⟨⟨(R Z977 u52 52),Z4108,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1710,Z2433,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3439,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1013,Z4130,Z1013,Z1013⟩,(R u51 Z1752 51),(R u57 Z2493 57)⟩,⟨⟨Z484,Z3668,Z484,Z484⟩,Z1176,(R u70 Z1947 70),Z2755⟩,⟨⟨(R u6 Z641 6),Z3854,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1379,(R (R Z2142 u46 46) u58 58),(R Z2858 u115 115)⟩,⟨⟨Z856,Z4059,Z856,Z856⟩,Z1534,(R u110 Z2368 110),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3508,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1053 u69 69),Z4149,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1820 u44 44) u52 52),Z2586⟩,⟨⟨(R Z525 u67 67),Z3722,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u57 Z1231 57),(R u71 Z1993 71),Z2781⟩,⟨⟨(R u7 Z694 7),Z3879,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,(R Z2196 u59 59),Z2902⟩,⟨⟨(R Z892 u66 66),Z4076,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1579,Z2387,Z3293⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3574,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1091 70),Z1850,Z2686⟩,⟨⟨Z569,Z3775,Z569,Z569⟩,Z1307,Z2028,Z2801⟩,⟨⟨(R u71 Z730 71),Z4024,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1454 u61 61),Z2264,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R (R Z948 u67 67) u115 115),(R (R Z4094 u32 32) u96 96),(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,(R u65 Z1670 65),Z2411,Z3323⟩⟩,⟨⟨⟨Z450,Z3613,Z450,Z450⟩,(R u7 Z1126 7),Z1895,Z2706⟩,⟨⟨Z607,Z3813,Z607,Z607⟩,Z1339,(R Z2063 u72 72),(R u51 Z2819 51)⟩,⟨⟨(R u1 Z795 1),Z4041,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,(R u110 Z2304 110),(R u123 Z3088 123)⟩,⟨⟨Z987,Z4112,Z987,Z987⟩,Z1722,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3446,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z1027 u5 5),Z4135,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1768 u3 3),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z496 u3 3),Z3697,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1190,Z1958,Z2761⟩,⟨⟨(R u70 Z661 70),Z3861,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,Z2158,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z866 u2 2),Z4063,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1549,(R u110 Z2374 110),(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3519,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1060 6),Z4158,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1828,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z538,Z3737,Z538,Z538⟩,Z1269,(R u71 Z2000 71),Z2785⟩,⟨⟨(R u7 Z701 7),Z3883,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1424 u96 96),(R Z2218 u105 105),Z2906⟩,⟨⟨(R u51 Z902 51),Z4080,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1584 u96 96),Z2392,Z3304⟩⟩,⟨⟨⟨Z424,Z3579,Z424,Z424⟩,(R u70 Z1099 70),Z1866,Z2690⟩,⟨⟨Z575,Z3782,Z575,Z575⟩,(R (R Z1318 u89 89) u122 122),Z2038,Z2805⟩,⟨⟨Z752,Z4029,Z752,Z752⟩,Z1468,Z2268,(R u123 (R Z3050 u115 115) 123)⟩,⟨⟨Z952,(R (R Z4099 u32 32) u96 96),Z952,Z952⟩,Z1693,Z2416,Z3333⟩⟩,⟨⟨⟨Z457,Z3633,Z457,Z457⟩,(R u71 Z1139 71),(R u6 Z1909 6),(R Z2722 u61 61)⟩,⟨⟨Z613,Z3825,Z613,Z613⟩,(R Z1347 u59 59),(R u57 Z2074 57),(R u51 Z2824 51)⟩,⟨⟨(R u1 Z806 1),Z4046,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1512,(R (R Z2328 u105 105) u125 125),(R Z3104 u122 122)⟩,⟨⟨Z993,Z4116,Z993,Z993⟩,Z1730,(R u110 Z2464 110),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3413,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z998,Z4122,Z998,Z998⟩,(R Z1742 u66 66),(R u110 Z2472 110)⟩,⟨⟨(R Z469 u66 66),Z3652,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1150 71),(R u6 Z1924 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z625,Z3830,Z625,Z625⟩,(R u123 Z1358 123),(R u57 Z2083 57),Z2840⟩,⟨⟨(R u65 Z830 65),Z4051,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,(R u110 Z2360 110),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3483,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1037,Z4140,Z1037,Z1037⟩,(R (R Z1796 u67 67) u115 115),Z2547⟩,⟨⟨Z507,Z3712,Z507,Z507⟩,(R (R Z1213 u72 72) u96 96),(R u7 Z1971 7),Z2767⟩,⟨⟨(R u70 Z673 70),Z3868,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1404,Z2183,Z2889⟩,⟨⟨Z876,Z4068,Z876,Z876⟩,(R Z1558 u32 32),(R u110 Z2380 110),(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3563,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z4163,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1839,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z556,Z3756,Z556,Z556⟩,Z1277,Z2011,Z2791⟩,⟨⟨(R u71 Z717 71),Z4017,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1430,Z2255,Z2911⟩,⟨⟨(R u51 Z916 51),Z4087,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u1 Z1647 1),Z2398,(R Z3315 u96 96)⟩⟩,⟨⟨⟨Z434,Z3598,Z434,Z434⟩,Z1110,Z1881,(R Z2695 u115 115)⟩,⟨⟨Z580,Z3789,Z580,Z580⟩,Z1325,Z2048,(R u51 Z2811 51)⟩,⟨⟨Z772,Z4034,Z772,Z772⟩,(R (R Z1480 u89 89) u125 125),Z2274,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z973 u52 52),Z4104,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1704,Z2422,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3425,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1002,Z4127,Z1002,Z1002⟩,Z1748,Z2480⟩,⟨⟨Z477,Z3658,Z477,Z477⟩,(R u71 Z1156 71),(R u70 Z1941 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z633,Z3839,Z633,Z633⟩,Z1375,(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z2853 u115 115)⟩,⟨⟨Z849,Z4055,Z849,Z849⟩,(R Z1530 u96 96),(R u110 Z2365 110),Z3211⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3495,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1045,Z4145,Z1045,Z1045⟩,Z1800,Z2579⟩,⟨⟨Z516,Z3718,Z516,Z516⟩,(R u57 Z1225 57),(R u7 Z1978 7),Z2776⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3876,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1411,(R (R Z2193 u44 44) u59 59),Z2896⟩,⟨⟨Z884,Z4073,Z884,Z884⟩,Z1575,Z2384,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3569,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1077 6),Z4167,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1847,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z566,Z3760,Z566,Z566⟩,(R Z1294 u58 58),Z2022,Z2796⟩,⟨⟨(R u71 Z726 71),Z4021,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1450 u61 61),Z2261,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z929,(R (R Z4091 u32 32) u96 96),Z929,Z929⟩,(R u1 Z1655 1),Z2406,Z3319⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3608,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1120 7),Z1889,Z2700⟩,⟨⟨Z599,Z3805,Z599,Z599⟩,Z1333,(R Z2059 u72 72),Z2815⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4038,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1488,(R (R Z2299 u46 46) u61 61),(R u123 Z3085 123)⟩,⟨⟨Z981,Z4109,Z981,Z981⟩,(R Z1715 u2 2),Z2434,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3441,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1019,Z4131,Z1019,Z1019⟩,(R u51 Z1754 51),(R u57 Z2496 57)⟩,⟨⟨Z490,Z3670,Z490,Z490⟩,(R (R Z1184 u8 8) u32 32),(R u110 (R u70 Z1949 70) 110),Z2758⟩,⟨⟨(R u6 Z644 6),Z3858,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1383,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2859⟩,⟨⟨Z858,Z4060,Z858,Z858⟩,Z1545,(R u110 Z2369 110),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3509,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),Z4150,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z526 u67 67),Z3724,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u57 Z1232 57),(R u71 Z1994 71),Z2782⟩,⟨⟨(R u7 Z695 7),Z3880,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1421,(R u123 Z2204 123),Z2903⟩,⟨⟨(R Z894 u66 66),(R (R Z4077 u32 32) u96 96),(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1581 u96 96),Z2388,Z3298⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3575,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1093 70),Z1851,Z2687⟩,⟨⟨Z570,Z3776,Z570,Z570⟩,Z1309,(R Z2033 u8 8),Z2802⟩,⟨⟨(R u71 Z732 71),Z4025,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1456,Z2265,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R (R Z949 u67 67) u115 115),(R (R Z4095 u32 32) u96 96),(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,(R u65 Z1673 65),Z2412,Z3327⟩⟩,⟨⟨⟨Z451,Z3620,Z451,Z451⟩,(R u7 Z1127 7),(R Z1900 u69 69),Z2707⟩,⟨⟨Z609,Z3817,Z609,Z609⟩,(R Z1344 u59 59),(R u57 Z2067 57),Z2820⟩,⟨⟨(R u1 Z798 1),Z4043,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,(R u110 Z2306 110),Z3096⟩,⟨⟨Z989,Z4113,Z989,Z989⟩,Z1724,(R (R Z2460 u44 44) u64 64),Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3469,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1028 u5 5),Z4136,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1773,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z501,Z3701,Z501,Z501⟩,Z1193,(R u7 Z1962 7),Z2762⟩,⟨⟨(R u70 Z664 70),Z3862,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,(R u110 Z2161 110),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z868 u2 2),(R (R Z4064 u32 32) u96 96),(R Z868 u2 2),(R Z868 u2 2)⟩,Z1550,(R u110 Z2376 110),(R u123 Z3243 123)⟩⟩,⟨⟨⟨Z368,Z3524,Z368,Z368⟩,⟨(R u6 Z1063 6),Z4159,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1829,(R Z2593 u122 122)⟩,⟨⟨(R Z550 u44 44),Z3739,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1271,(R u71 Z2002 71),Z2786⟩,⟨⟨(R u7 Z703 7),Z3884,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1426 u96 96),Z2250,Z2907⟩,⟨⟨(R u51 Z905 51),Z4082,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1585 u96 96),Z2393,Z3307⟩⟩,⟨⟨⟨Z425,Z3589,Z425,Z425⟩,(R u70 Z1100 70),(R Z1874 u5 5),Z2691⟩,⟨⟨Z576,Z3783,Z576,Z576⟩,(R (R Z1319 u89 89) u122 122),Z2040,Z2806⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4030,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R (R Z1476 u89 89) u125 125),Z2269,Z3052⟩,⟨⟨Z953,(R (R Z4100 u32 32) u96 96),Z953,Z953⟩,Z1695,Z2418,Z3335⟩⟩,⟨⟨⟨Z459,Z3641,Z459,Z459⟩,(R u71 Z1142 71),(R u6 Z1912 6),(R Z2726 u61 61)⟩,⟨⟨Z616,Z3826,Z616,Z616⟩,(R Z1348 u59 59),(R u57 Z2076 57),Z2830⟩,⟨⟨(R u1 Z811 1),Z4047,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1513,(R u110 Z2356 110),Z3158⟩,⟨⟨Z994,Z4118,Z994,Z994⟩,Z1731,(R u110 Z2465 110),Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
