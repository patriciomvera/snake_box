import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 123156577386536) (lf 286739) (lf 286739)) (lf 106114751783085) (lf 14966972615) (lf 1657386792662171728)) (node (node (lf 117657945956498) (lf 131954818023496) (lf 117657945956498) (lf 117657945956498)) (lf 105015911276715) (lf 1745053) (lf 141304359002353)) (node (lf 106113677893785) (lf 11806208975238779568176) (lf 196819964190758) (lf 3195173)) (node (lf 128105521160357) (lf 127008023060679) (lf 68726792429645) (lf 3457381))) (node (node (node (lf 368669) (lf 126455917625396) (lf 368669) (lf 368669)) (lf 12550824083) (lf 132506252353737) (lf 1859763)) (node (node (lf 7969714099905612644488) (lf 128657222615126) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738221977629) (lf 17114603743) (lf 141303419248833)) (node (lf 12013887651) (lf 141300197695649) (lf 128108608659625) (lf 3506485)) (node (lf 129204361715875) (lf 128107132035271) (lf 139104396091597) (lf 3408241))) (node (node (node (lf 10134659219) (lf 2031736) (lf 10134659219) (lf 10134659219)) (lf 846776247694688404) (lf 188022327394326) (lf 1153058409375531192)) (node (node (lf 4093911069) (lf 138553766936676) (lf 4093911069) (lf 4093911069)) (lf 139101174472885) (lf 193520556703776) (lf 3482023)) (node (lf 99517413531813) (lf 1017924579749298371) (lf 136904835670185) (lf 3375433)) (node (lf 15906218155) (lf 13893198019) (lf 62129856897071) (lf 3219847))) (node (node (node (lf 99516071190675) (lf 116561118134336) (lf 99516071190675) (lf 99516071190675)) (lf 101716973658265) (lf 136903761928345) (lf 2089087)) (node (node (lf 12819112095) (lf 139654889193596) (lf 12819112095) (lf 12819112095)) (lf 11732417495893935505438) (lf 59930162274341) (lf 3260687)) (node (lf 127004935774371) (lf 125908377215173) (lf 1071986469458493610) (lf 3408215)) (node (lf 11879702695) (lf 15906480325) (lf 140203773485287) (lf 117657945423896)))) (node (node (node (node (lf 1597587) (lf 131952670539816) (lf 1597587) (lf 1597587)) (lf 106114751766697) (lf 1712209) (lf 141303419363561)) (node (node (lf 10330428900450345598996) (lf 117661971955796) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 855787295844221098) (lf 16980385949) (lf 141304358969569)) (node (lf 1008894837821505688) (lf 11806208974138999439392) (lf 131407277777095) (lf 3408169)) (node (lf 8560118009301034123428) (lf 127008023109831) (lf 132507057873125) (lf 3408231))) (node (node (node (lf 1679517) (lf 138550545711156) (lf 1679517) (lf 1679517)) (lf 33538661720085) (lf 1080987069898653896) (lf 25233924152)) (node (node (lf 7969822190145161560200) (lf 139652339056726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 95509714816837451367415836) (lf 14967038159) (lf 9482770504547611443392)) (node (lf 55528088969251) (lf 9445602264933595545760) (lf 136904835915977) (lf 3277119)) (node (lf 1053937981860438178) (lf 128107668906181) (lf 9298240007368016167116) (lf 3506545))) (node (node (node (lf 12013723795) (lf 109963645616186) (lf 12013723795) (lf 12013723795)) (lf 35737953542169) (lf 122060287959190) (lf 1040491)) (node (node (lf 12684861595) (lf 136354877866086) (lf 12684861595) (lf 12684861595)) (lf 139100905971869) (lf 9445746397715736690848) (lf 3178761)) (node (lf 810742502202319010) (lf 46734412161093) (lf 9150634525732254580904) (lf 3490121)) (node (lf 12684992677) (lf 5167996997) (lf 61030076833839) (lf 3441021))) (node (node (node (lf 954848893111279762) (lf 126456722931776) (lf 954848893111279762) (lf 954848893111279762)) (lf 136902151184553) (lf 9150593986187708924056) (lf 69826438225983)) (node (lf 14966579355) (lf 140200686117051) (lf 1603340847750348836) (lf 3227925)) (node (lf 126455515504802) (lf 1026937276964864197) (lf 62129722712165) (lf 3318163)) (node (lf 12819226795) (lf 6376005711) (lf 140203773485231) (lf 128653061865496)))) (node (node (node (node (lf 40134926082057) (lf 1474612) (lf 40134926082057) (lf 40134926082057)) (lf 864788446912544936) (lf 62128917192777) (lf 141303419314385)) (node (node (lf 119307280507029) (lf 128657088397396) (lf 119307280507029) (lf 119307280507029)) (lf 855786745484361882) (lf 69825498701911) (lf 141304358772929)) (node (lf 2617548835) (lf 141300197744825) (lf 1071984270166999238) (lf 3162411)) (node (lf 1400875) (lf 1646665) (lf 139104127639781) (lf 3539303))) (node (node (node (lf 148439304618014) (lf 1638472) (lf 148439304618014) (lf 148439304618014)) (lf 11363464596172608667668) (lf 186922681532436) (lf 141303956185305)) (node (node (lf 10537361555) (lf 131956428636256) (lf 10537361555) (lf 10537361555)) (lf 139101174472891) (lf 17114587295) (lf 3195139)) (node (lf 55528894308389) (lf 1597507) (lf 132506789388489) (lf 3522881)) (node (lf 3288703013) (lf 8560226109437932765320) (lf 9298240007367613317292) (lf 3424633))) (node (node (node (lf 46730922074131) (lf 125356808634426) (lf 46730922074131) (lf 46730922074131)) (lf 66524279119897) (lf 136904298930391) (lf 2072701)) (node (node (lf 12684861589) (lf 136355146301546) (lf 12684861589) (lf 12684861589)) (lf 9298010295745849426076) (lf 15369789603) (lf 3195149)) (node (lf 1026919682631073957) (lf 11953868503918762827842) (lf 13355938164705535279146) (lf 3342673)) (node (lf 1433647) (lf 14027432139) (lf 140203907735787) (lf 3359103))) (node (node (node (lf 47830433718291) (lf 138551351017536) (lf 47830433718291) (lf 47830433718291)) (lf 1116998273120764072) (lf 14966939803) (lf 141304358756543)) (node (lf 8191210140627843104918) (lf 140200551866527) (lf 1062977070778040516) (lf 3522841)) (node (lf 10920724719606218145828) (lf 56630687883331) (lf 68726792478821) (lf 3440993)) (node (lf 16040583343) (lf 7449731143) (lf 9372026984762366017710) (lf 139648178307096)))) (node (node (node (node (lf 110512261243017) (lf 116560312827956) (lf 110512261243017) (lf 110512261243017)) (lf 12550840499) (lf 132505178595529) (lf 8892402629997261095088)) (node (node (lf 119307280490633) (lf 139652204838996) (lf 119307280490633) (lf 119307280490633)) (lf 68723839311931) (lf 69825364418591) (lf 141304224555201)) (node (lf 11476967587) (lf 141300197728441) (lf 1071983720075411622) (lf 3375413)) (node (lf 102815948431523) (lf 1477224663142137864) (lf 139104127639725) (lf 3309933))) (node (node (node (lf 13825851550) (lf 1867876) (lf 13825851550) (lf 13825851550)) (lf 103915996881045) (lf 1761367) (lf 140754200363224)) (node (node (lf 12550627475) (lf 126459138850916) (lf 12550627475) (lf 12550627475)) (lf 139100906021037) (lf 53332689952801) (lf 3326211)) (node (lf 99517145063587) (lf 15235326147) (lf 128108474212521) (lf 3342661)) (node (lf 7315365933) (lf 1663051) (lf 62129856929871) (lf 3539321))) (node (node (node (lf 46732801155093) (lf 136351925076026) (lf 46732801155093) (lf 46732801155093)) (lf 66524279021593) (lf 119311307448473) (lf 141304224653501)) (node (node (lf 2214846487) (lf 138554572243056) (lf 2214846487) (lf 2214846487)) (lf 35738356244511) (lf 15772442819) (lf 3326221)) (node (lf 56628003282983) (lf 125907571876035) (lf 131407411765419) (lf 3473749)) (node (lf 4228243495) (lf 14027432133) (lf 132507192058063) (lf 1245208))) (node (node (node (lf 118207768879251) (lf 123158724870216) (lf 118207768879251) (lf 118207768879251)) (lf 11584834534455803985946) (lf 2072801) (lf 140754602934462)) (node (lf 53330676293657) (lf 1144019871287591070) (lf 1062977070777794724) (lf 3211553)) (node (lf 101716168335525) (lf 118210990497987) (lf 62129722662989) (lf 3539297)) (node (lf 62126769446959) (lf 14966989007) (lf 1974385) (lf 105564391079976))))) (node (node (node (node (node (lf 548899) (lf 125355600674856) (lf 548899) (lf 548899)) (lf 132503030849709) (lf 16040714439) (lf 1657386792662171696)) (node (node (lf 117658348617879) (lf 136352864600136) (lf 117658348617879) (lf 117658348617879)) (lf 105015911276699) (lf 2072781) (lf 141304359002337)) (node (lf 123708011454621) (lf 11806208975238779568160) (lf 196819494158374) (lf 3162407)) (node (lf 128104447385737) (lf 118211393151171) (lf 110016382146554406048989228) (lf 3506533))) (node (node (node (lf 630829) (lf 128654940913716) (lf 630829) (lf 630829)) (lf 837768498751226002) (lf 1008921229322191048) (lf 1851570)) (node (node (lf 7969822190145161576596) (lf 131955757547606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723839311925) (lf 15101321375) (lf 9482770506747171700960)) (node (lf 15235113123) (lf 141300197630113) (lf 136905372803303) (lf 3522869)) (node (lf 129205167055019) (lf 128107668906183) (lf 139104396091565) (lf 3441009))) (node (node (node (lf 10403094675) (lf 2064508) (lf 10403094675) (lf 10403094675)) (lf 846777897163456660) (lf 122609976533143) (lf 1040509)) (node (node (lf 4093878293) (lf 139653278580836) (lf 4093878293) (lf 4093878293)) (lf 139101174472877) (lf 123710025179345) (lf 3514795)) (node (lf 125905692598437) (lf 1613893) (lf 9150666052579048063176) (lf 3408201)) (node (lf 11879686309) (lf 15772278987) (lf 69826572574799) (lf 3277179))) (node (node (node (lf 117110136283283) (lf 117660629778496) (lf 117110136283283) (lf 117110136283283)) (lf 136901614280873) (lf 9150593986187843240136) (lf 8523735135)) (node (lf 14966595743) (lf 11732696719070832476190) (lf 195720318328900) (lf 3293455)) (node (lf 127005338443943) (lf 954875284611965122) (lf 1062978719843958954) (lf 3424599)) (node (lf 12819243183) (lf 1941709) (lf 131407411994831) (lf 123155503644696)))) (node (node (node (node (lf 1597603) (lf 136350717116456) (lf 1597603) (lf 1597603)) (lf 132503030833321) (lf 62128917192783) (lf 132507192074417)) (node (node (lf 10330428900450345598984) (lf 123159530176596) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 855787295844221082) (lf 1135030265628426396) (lf 141304358969537)) (node (lf 1008911880453079196) (lf 106115691421873) (lf 128108608413863) (lf 3424553)) (node (lf 8560118005452542083208) (lf 963883583378350274) (lf 139104396091627) (lf 3424615))) (node (node (node (lf 1679533) (lf 139650057355316) (lf 1679533) (lf 1679533)) (lf 1387141674337476644) (lf 22817710148) (lf 25233924152)) (node (node (lf 1270031589472165906) (lf 125359358771296) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 106115557187765) (lf 17114587351) (lf 9482761497348356702400)) (node (lf 55528894275619) (lf 9445602264933595480224) (lf 136904835915945) (lf 3350935)) (node (lf 1053944579064422562) (lf 128106595131529) (lf 9298240007368016167084) (lf 3252619))) (node (node (node (lf 12013756563) (lf 116560715481146) (lf 12013756563) (lf 12013756563)) (lf 66524816023605) (lf 118761685827734) (lf 1040443)) (node (node (lf 1286299) (lf 138553901154406) (lf 1286299) (lf 1286299)) (lf 9298023808194401697964) (lf 15504023779) (lf 3211529)) (node (lf 1026915284316102818) (lf 55530505183301) (lf 9150666052579047833768) (lf 3162443)) (node (lf 15906218149) (lf 5436448837) (lf 69826438291535) (lf 3473789))) (node (node (node (lf 954862087519248530) (lf 128655746220096) (lf 954862087519248530) (lf 954862087519248530)) (lf 136902151184537) (lf 1827019) (lf 1720444884026638398)) (node (lf 12819095703) (lf 140200686117039) (lf 128108474425541) (lf 3211543)) (node (lf 1384489) (lf 1630279) (lf 68727060930667) (lf 3342687)) (node (lf 16040452267) (lf 5302214727) (lf 140203773452495) (lf 131951596797976)))) (node (node (node (node (lf 145138219417609) (lf 102266661453876) (lf 145138219417609) (lf 145138219417609)) (lf 1080961229026328744) (lf 12396716465226540220488) (lf 141303419314353)) (node (node (lf 119307817394327) (lf 131955623329876) (lf 119307817394327) (lf 119307817394327)) (lf 1548349) (lf 53332690001951) (lf 141304224751857)) (node (lf 2886000675) (lf 106115691323553) (lf 1071984270166999206) (lf 3195179)) (node (lf 10994520702001000833058) (lf 44535120453701) (lf 130307900350669) (lf 3391851))) (node (node (node (lf 1433759) (lf 1736788) (lf 1433759) (lf 1433759)) (lf 103915996995749) (lf 14564368581) (lf 141303956185273)) (node (node (lf 12550643867) (lf 136354475212896) (lf 12550643867) (lf 12550643867)) (lf 103916399665325) (lf 140202699579599) (lf 3219847)) (node (lf 55528894341157) (lf 5033730115) (lf 132506789388457) (lf 3547567)) (node (lf 7315267629) (lf 8560262138234951729288) (lf 1957999) (lf 3449251))) (node (node (node (lf 46731190509587) (lf 126456320278586) (lf 46731190509587) (lf 46731190509587)) (lf 35737953443865) (lf 136903762043081) (lf 8389500989)) (node (node (lf 1286293) (lf 138554169589866) (lf 1286293) (lf 1286293)) (lf 9298023808193998979228) (lf 15772475619) (lf 3244301)) (node (lf 1368103) (lf 11953940561512800755778) (lf 130307900334283) (lf 3375445)) (node (lf 3288719399) (lf 13758980293) (lf 132507192090831) (lf 3383707))) (node (node (node (lf 47830836371475) (lf 139650862661696) (lf 47830836371475) (lf 47830836371475)) (lf 1116994424494424216) (lf 14899822746) (lf 140203773386943)) (node (lf 1318945) (lf 864796144299262110) (lf 1062977070778040484) (lf 3244315)) (node (lf 10920724719606218145800) (lf 56630687948871) (lf 59930565189709) (lf 3473761)) (node (lf 8781505959783715651750) (lf 7449862223) (lf 8855513644349823500462) (lf 98967321215016)))) (node (node (node (node (lf 11275534473) (lf 117659824472116) (lf 11275534473) (lf 11275534473)) (lf 12148170915) (lf 132506252353743) (lf 9445818464107209818288)) (node (node (lf 119309428007061) (lf 123159664394326) (lf 119309428007061) (lf 119309428007061)) (lf 33539064504349) (lf 12913288357382309134366) (lf 141303956250849)) (node (lf 15235063971) (lf 106115557105825) (lf 132506789404901) (lf 3391797)) (node (lf 129204227498147) (lf 119310502125765) (lf 139104396091621) (lf 3342701))) (node (node (node (lf 1204243) (lf 1884262) (lf 1204243) (lf 1204243)) (lf 846777897163571364) (lf 52232641372183) (lf 140754200363192)) (node (node (lf 837756402579759250) (lf 128658162139236) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021021) (lf 193520556818512) (lf 3350935)) (node (lf 125905424130211) (lf 13624729795) (lf 136905372803273) (lf 3162439)) (node (lf 11879686315) (lf 1486230763086635074) (lf 62129856929839) (lf 3162491))) (node (node (node (lf 46732801187861) (lf 138550948364346) (lf 46732801187861) (lf 46732801187861)) (lf 106115288703145) (lf 136904298930377) (lf 17249050813)) (node (node (lf 6375612447) (lf 139654083887216) (lf 6375612447) (lf 6375612447)) (lf 69823350956091) (lf 15772442787) (lf 3162383)) (node (lf 56628003266595) (lf 125907840311491) (lf 129207851638955) (lf 3490133)) (node (lf 7449468967) (lf 1712333) (lf 132507192058031) (lf 102264782405656))) (node (node (node (lf 118208171548823) (lf 125357748158536) (lf 118208171548823) (lf 118208171548823)) (lf 105016045559987) (lf 1843357) (lf 1153061708313116862)) (node (lf 10625612834976808796184) (lf 1144019321196232862) (lf 1892455) (lf 3277089)) (node (lf 128105521160359) (lf 127007083520195) (lf 62129722662957) (lf 3375461)) (node (lf 62126769446957) (lf 16040730831) (lf 62129856946257) (lf 109962437656616))))) (node (node (node (node (node (lf 141841429446674) (lf 126455112319016) (lf 141841429446674) (lf 141841429446674)) (lf 106114751783081) (lf 16040845519) (lf 1657386792661942320)) (node (node (lf 117658348609682) (lf 138551887888456) (lf 117658348609682) (lf 117658348609682)) (lf 105015911211163) (lf 2072733) (lf 141304359002305)) (node (lf 123708011454617) (lf 11806208975238779502624) (lf 1612349146650951718) (lf 3227943)) (node (lf 128105521160329) (lf 127007486173379) (lf 110016824881924623630434348) (lf 3539301))) (node (node (node (lf 147339658756124) (lf 131953475846196) (lf 147339658756124) (lf 147339658756124)) (lf 1482805) (lf 1080978823360118984) (lf 2039929)) (node (node (lf 7969822186296669536392) (lf 136353804124246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723839311917) (lf 140202833862863) (lf 9482770506747171569856)) (node (lf 8338730055520019054755) (lf 7121298999747529801888) (lf 132506789404873) (lf 3391803)) (node (lf 129205167022243) (lf 119311039013061) (lf 139104127590605) (lf 3457393))) (node (node (node (lf 12013707411) (lf 2080894) (lf 12013707411) (lf 12013707411)) (lf 1515577) (lf 122060287959238) (lf 1024107)) (node (node (lf 10805813403) (lf 128658296356966) (lf 10805813403) (lf 10805813403)) (lf 139101174472861) (lf 141302345490641) (lf 3547567)) (node (lf 125906229469349) (lf 46734143692867) (lf 9150666052579048063144) (lf 3424585)) (node (lf 12685025453) (lf 15772246211) (lf 69826572574767) (lf 3391869))) (node (node (node (lf 99516339658901) (lf 123158187999296) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280857) (lf 8265118743802991411352) (lf 8523735103)) (node (lf 10671579287) (lf 106115691405487) (lf 195720318328868) (lf 3326223)) (node (lf 127005338427555) (lf 1026932878649893058) (lf 1071985919098699946) (lf 3473751)) (node (lf 16040468655) (lf 1695823) (lf 131407411994799) (lf 125354526933016)))) (node (node (node (node (lf 13020446866) (lf 138549740404776) (lf 13020446866) (lf 13020446866)) (lf 132504104607917) (lf 62127843418185) (lf 141303419347177)) (node (node (lf 10330428900450345582600) (lf 125358553464916) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 855787295844155546) (lf 1826911) (lf 141304358904033)) (node (lf 1008911880453062808) (lf 106115691421857) (lf 131407143526599) (lf 3457321)) (node (lf 8560118009301034123400) (lf 1035941177416278210) (lf 132507057873101) (lf 3457383))) (node (node (node (lf 13691617436) (lf 1523770) (lf 13691617436) (lf 13691617436)) (lf 1387141674337476628) (lf 22817710100) (lf 25233924152)) (node (node (lf 1270046982769180699) (lf 126458870415456) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 106115557187757) (lf 14967038111) (lf 3162371)) (node (lf 29140078370853) (lf 9445602264933327044768) (lf 128108608430249) (lf 3408193)) (node (lf 1417261) (lf 8560262142083443769540) (lf 8855504637150434525356) (lf 3375481))) (node (node (node (lf 801725406134829203) (lf 117660227125306) (lf 801725406134829203) (lf 801725406134829203)) (lf 31339638497305) (lf 122060220711062) (lf 876603)) (node (node (lf 10805813397) (lf 139653412798566) (lf 10805813397) (lf 10805813397)) (lf 9298023808194401697948) (lf 15772459235) (lf 3227913)) (node (lf 1026919682362613922) (lf 55531042054213) (lf 9150666052578913616040) (lf 3195211)) (node (lf 15906349229) (lf 7315529805) (lf 69826438291503) (lf 3506557))) (node (node (node (lf 954862087519273109) (lf 131954281152576) (lf 954862087519273109) (lf 954862087519273109)) (lf 136901614182553) (lf 1826971) (lf 141304358887647)) (node (lf 14966579351) (lf 140200686117023) (lf 130307766132933) (lf 3277079)) (node (lf 26940786663461) (lf 56630151028807) (lf 62129722712141) (lf 3375457)) (node (lf 12819226791) (lf 6375989323) (lf 140203773452463) (lf 136349643374616)))) (node (node (node (node (lf 145140366901257) (lf 105565196386356) (lf 145140366901257) (lf 145140366901257)) (lf 1080969475564880044) (lf 114912858317001) (lf 132506789224625)) (node (node (lf 119307280507017) (lf 136353669906516) (lf 119307280507017) (lf 119307280507017)) (lf 35738222026805) (lf 69825498701903) (lf 141304224751809)) (node (lf 1306066984232058915) (lf 141300197744817) (lf 1044962122311188646) (lf 3309867)) (node (lf 102816082665643) (lf 1477224663142154308) (lf 130307900350637) (lf 3441003))) (node (node (node (lf 1695903) (lf 1753174) (lf 1695903) (lf 1695903)) (lf 99517816152213) (lf 14295802005) (lf 141303956054201)) (node (node (lf 10671579283) (lf 138553498501216) (lf 10671579283) (lf 10671579283)) (lf 103916399665309) (lf 140202699579551) (lf 3227907)) (node (lf 10773132750418941878306) (lf 13356277955) (lf 136904835899593) (lf 3178821)) (node (lf 4094009381) (lf 8560262142083443769480) (lf 62129856929895) (lf 3473785))) (node (node (node (lf 46732801122323) (lf 128655343566906) (lf 46732801122323) (lf 46732801122323)) (lf 66524816023593) (lf 119311441666201) (lf 208915598770236)) (node (node (lf 1548445) (lf 139653681234026) (lf 1548445) (lf 1548445)) (lf 1564735) (lf 15504007363) (lf 3260685)) (node (lf 25841275035683) (lf 112713432342723) (lf 130307900137643) (lf 3391829)) (node (lf 7449485359) (lf 1679563) (lf 132507192090799) (lf 3441023))) (node (node (node (lf 1252017190694215698) (lf 116561655005256) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1116998273120665752) (lf 1843413) (lf 140754603065566)) (node (lf 53330676293663) (lf 1144019871287689390) (lf 1044961022799544484) (lf 3277083)) (node (lf 10920724719606218129416) (lf 12027664488512367419458) (lf 59930565189677) (lf 3490145)) (node (lf 1450033) (lf 14027448523) (lf 9372026984762365821102) (lf 1376296)))) (node (node (node (node (lf 13423018121) (lf 123157382692916) (lf 13423018121) (lf 13423018121)) (lf 12148170899) (lf 123709085556937) (lf 9445818464106941382832)) (node (node (lf 101715631349897) (lf 125358687682646) (lf 101715631349897) (lf 101715631349897)) (lf 68723570860085) (lf 15101321431) (lf 141303956250817)) (node (lf 11476983971) (lf 141300197728433) (lf 136904835916005) (lf 3424565)) (node (lf 129205167038635) (lf 128106595147973) (lf 132507057823949) (lf 3285391))) (node (node (node (lf 1543675923) (lf 1917034) (lf 1543675923) (lf 1543675923)) (lf 846777897163571348) (lf 188022797295686) (lf 140754200232120)) (node (node (lf 1286173) (lf 131956697071716) (lf 1286173) (lf 1286173)) (lf 106115557138605) (lf 193520556818464) (lf 3416479)) (node (lf 99517413499043) (lf 15235342531) (lf 136905372803241) (lf 3227975)) (node (lf 11611234469) (lf 13893214411) (lf 69826572574823) (lf 3187075))) (node (node (node (lf 10182981046451145187346) (lf 139650460008506) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 106115288703129) (lf 123709622395033) (lf 16980484285)) (node (node (lf 4228112407) (lf 138555109113976) (lf 4228112407) (lf 4228112407)) (lf 69823350956079) (lf 8634112179769926238370) (lf 3211535)) (node (lf 1324083581899038754) (lf 125908377182403) (lf 1071986469458690250) (lf 3539285)) (node (lf 7449600047) (lf 15906513101) (lf 140203907735759) (lf 109961363914776))) (node (node (node (lf 118208171532435) (lf 126457259802696) (lf 118208171532435) (lf 118208171532435)) (lf 105016045559963) (lf 1745101) (lf 140203706269886)) (node (lf 10625756950164884652056) (lf 1581121) (lf 61029808136231) (lf 3391779)) (node (lf 128104447402121) (lf 118211393167559) (lf 68727060930637) (lf 3391845)) (node (lf 62126769446953) (lf 13893198023) (lf 62129856946225) (lf 116559507521576))))) (node (node (node (node (node (lf 1335443) (lf 128654135607336) (lf 1335443) (lf 1335443)) (lf 132504104607919) (lf 8781650092566125297862) (lf 1657386792527724592)) (node (node (lf 1253401) (lf 139651399532616) (lf 1253401) (lf 1253401)) (lf 102816351084699) (lf 16980385997) (lf 141304358969585)) (node (lf 864779649745649816) (lf 11806208975238511067168) (lf 131407277777123) (lf 3309863)) (node (lf 6789194545579406164104) (lf 127008023044291) (lf 110016824868412175078228012) (lf 3359079))) (node (node (node (lf 1417373) (lf 136351522422836) (lf 1417373) (lf 1417373)) (lf 31339638464533) (lf 1080987069898670284) (lf 3080313)) (node (node (lf 7969822190145161576584) (lf 138552827412566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 95509714830349899919622172) (lf 140202833862815) (lf 9482770506746634698944)) (node (lf 1351717) (lf 9445602264933595545776) (lf 132506789404841) (lf 3277117)) (node (lf 837765199746654370) (lf 128107132035269) (lf 139104127590573) (lf 3482023))) (node (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (lf 35737953542185) (lf 999917878962077846) (lf 1024059)) (node (node (lf 10537361557) (lf 131956831289446) (lf 10537361557) (lf 10537361557)) (lf 139100905971885) (lf 123710025113761) (lf 3383707)) (node (lf 125906229502117) (lf 55531042021443) (lf 8855486620552901755048) (lf 3457353)) (node (lf 15906250925) (lf 1053955576194228418) (lf 69826438324327) (lf 3416479))) (node (node (node (lf 117110136316053) (lf 125357211287616) (lf 117110136316053) (lf 117110136316053)) (lf 106115288604825) (lf 9150593986187843240088) (lf 8523604031)) (node (lf 12819095707) (lf 106115691405471) (lf 195719848296484) (lf 3522835)) (node (lf 95668787273890) (lf 1026937276964839618) (lf 1941613) (lf 3490135)) (node (lf 11745452199) (lf 5436465223) (lf 140203773485263) (lf 126454038577176)))) (node (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 132504104607913) (lf 62128917192781) (lf 141303419347153)) (node (node (lf 88520954929301) (lf 126458065109076) (lf 88520954929301) (lf 88520954929301)) (lf 846779546229620890) (lf 53332690001999) (lf 141304358904001)) (node (lf 1335331) (lf 106115691389105) (lf 131407143297191) (lf 3522857)) (node (lf 8560118009301034107016) (lf 1035945575865442498) (lf 132507057873069) (lf 3506535))) (node (node (node (lf 385055) (lf 1572928) (lf 385055) (lf 385055)) (lf 1387139475112755220) (lf 186922681532436) (lf 25233924152)) (node (node (lf 10671595675) (lf 128657893703776) (lf 10671595675) (lf 10671595675)) (lf 106115557187741) (lf 17114587343) (lf 3187075)) (node (lf 55528357437477) (lf 9445602263833815416992) (lf 136905372803301) (lf 3440961)) (node (lf 7315234859) (lf 7969930299079227113608) (lf 9298240007368015970476) (lf 3408249))) (node (node (node (lf 1220629) (lf 123157785346106) (lf 1220629) (lf 1220629)) (lf 66524279119913) (lf 136903762043093) (lf 1702429936700964922)) (node (node (lf 1319069) (lf 131957099724906) (lf 1319069) (lf 1319069)) (lf 9298023808194401632412) (lf 15369789635) (lf 3178765)) (node (lf 1026919682631049378) (lf 55531042086981) (lf 1925227) (lf 3342667)) (node (lf 8707709976289488486564) (lf 7315497029) (lf 132507192090855) (lf 3539325))) (node (node (node (lf 1237015) (lf 136352327729216) (lf 1237015) (lf 1237015)) (lf 864792845361676440) (lf 1663131) (lf 141304358887615)) (node (lf 14966841503) (lf 140200551866543) (lf 128108474179749) (lf 3490073)) (node (lf 22542605918217) (lf 56630687899719) (lf 62129722712109) (lf 3408225)) (node (lf 16040452263) (lf 6375989319) (lf 9372026984762366017742) (lf 138548666662936)))) (node (node (node (node (lf 145140367032329) (lf 109963242962996) (lf 145140367032329) (lf 145140367032329)) (lf 1080969475564880040) (lf 123709085573321) (lf 9445818464107210014896)) (node (node (lf 119309428007063) (lf 138552693194836) (lf 119309428007063) (lf 119309428007063)) (lf 35738222026797) (lf 69825498701855) (lf 141304224686273)) (node (lf 11208532131) (lf 106115557171361) (lf 1071984270166769830) (lf 3211569)) (node (lf 129204361732267) (lf 1477220814650114056) (lf 139104127639757) (lf 3178861))) (node (node (node (lf 1695919) (lf 1835104) (lf 1695919) (lf 1695919)) (lf 103916265447573) (lf 118761551593620) (lf 136904835801273)) (node (node (lf 12550660251) (lf 139653010145376) (lf 12550660251) (lf 12550660251)) (lf 139100906021045) (lf 9371954918370892693662) (lf 3260675)) (node (lf 95119098552483) (lf 13624713411) (lf 136904835899561) (lf 3227973)) (node (lf 7315234853) (lf 8560262142083443753096) (lf 69826572574827) (lf 3506553))) (node (node (node (lf 46731190542357) (lf 131953878499386) (lf 46731190542357) (lf 46731190542357)) (lf 66524816023577) (lf 136903762043033) (lf 17249050861)) (node (node (lf 1302559) (lf 136355548954736) (lf 1302559) (lf 1302559)) (lf 35738356244527) (lf 15504007331) (lf 3293453)) (node (lf 56627600613411) (lf 117111478853827) (lf 131407411962059) (lf 3424597)) (node (lf 3154468903) (lf 15906480331) (lf 140203907735783) (lf 92369177608216))) (node (node (node (lf 87421443301523) (lf 117661166649416) (lf 87421443301523) (lf 87421443301523)) (lf 1531963) (lf 1843405) (lf 140754603065534)) (node (lf 53330676293661) (lf 1144019871287689374) (lf 1062975421309026468) (lf 3178785)) (node (lf 97318121824421) (lf 113812943986883) (lf 68727060930661) (lf 3514795)) (node (lf 62125695688745) (lf 14027448519) (lf 9372026984762097385646) (lf 102265856147496)))) (node (node (node (node (lf 13423149193) (lf 125356405981236) (lf 13423149193) (lf 13423149193)) (lf 12550824099) (lf 132505178579145) (lf 9445818463007429755056)) (node (node (lf 6789122479188201341064) (lf 126458199326806) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738221977645) (lf 15101321423) (lf 141303956119745)) (node (lf 12013854883) (lf 141300197728417) (lf 128108608659657) (lf 3473717)) (node (lf 102816082649251) (lf 119311039013063) (lf 132507057823917) (lf 3375473))) (node (node (node (lf 1234000593027235859) (lf 1966192) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 828761849185206420) (lf 188022797295638) (lf 136904768684216)) (node (node (lf 2214830101) (lf 136354743648356) (lf 2214830101) (lf 2214830101)) (lf 106115557138589) (lf 1585320401457250336) (lf 3449251)) (node (lf 125906229436579) (lf 15235375299) (lf 132506789159081) (lf 3342663)) (node (lf 12684992683) (lf 15772262603) (lf 62129856897103) (lf 3195259))) (node (node (node (lf 86321931657363) (lf 109964048269376) (lf 86321931657363) (lf 86321931657363)) (lf 136902151184565) (lf 136904298930329) (lf 140754468831420)) (node (node (lf 10805829787) (lf 139654620758136) (lf 10805829787) (lf 10805829787)) (lf 69823350956063) (lf 1876069) (lf 3244303)) (node (lf 96218610196643) (lf 125907840344261) (lf 1071986469458690218) (lf 3359063)) (node (lf 11879702699) (lf 1679557) (lf 140203907735727) (lf 116558433779736))) (node (node (node (lf 86871620378770) (lf 128656283091016) (lf 86871620378770) (lf 86871620378770)) (lf 103916399648923) (lf 2072789) (lf 141304359002361)) (node (lf 106113677910169) (lf 35738356162593) (lf 196819964190790) (lf 3178789)) (node (lf 128104984289445) (lf 127007486189767) (lf 68727060930605) (lf 3424613)) (node (lf 11215908654132681343016) (lf 16040714443) (lf 62129856716849) (lf 117659019165736))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16a401585aa8b5b1ef439d42f78052009c2d642f585ee00cc17a4a7f882216d42b5860094f708fc11d80d100d129e61ee842287270e4c25d49bb94f61a1c25586790cea26ec2ef803901ce03ac239844d090629e253ec5df05de19da53dc4b3126d29e619d83c694ef14bc27c46db8f7a1b6a53ac337078d29ce27f89b509c529c633e867505d21aaa537c03100ea1b843ce86ec8f0310ac3c084e694db0d341ca896d085529ae343863893f707f430347cd93f61f323abc7b30ead29a614386228eff1ecc3bf4a678d1618f2532c26f0c7d298e2ad84728e8b1ecc3a24a618ab60a4252fc04b01752976133832494b7011c1454a598d02175c33a4a57887a13fc3c6876494ab088c31147a78c0a1e963d387a494a70dbc528c4110729293e31389c9939210aa526c21d0c4525be26581450a4213d23adc75b12de08b2525c56909c91b7e36f803092cf259c313499b933612f2524c4c10eeb1ddc3ba4a1d801202e450e4a47878a24341438472948b15dc271479f8fa61e7a521c5b509fd290616a8676944b0dac5124a3f85aa180c2d98676947b1d543114a3b8262139251cc56709c528de51986bf8d7e189a51ac059045d28ce20884ba8f171ecc3c5476d86de1b1e208843d0ebe1b1c3b684ba9463026c04b804c8eab001c00484dc8d7b1d5435e876f0979248e1b7834d087a248c2154a2f867a0ce41d84a2d93fa18aa3d8c4bd0d7f1afc3d849b9937210b2515c13109cd28a64db87ac944f07f43014a258b6613fa4ebc9d712a5288e131863a9443275c2724a1f8c5e24d42724a1d878e11ca50dc6810cbd18b612b862c8e63137431146c58d8a1cc250cc4110c01285e2088606942b0dbc281434b8696138a2b9c573069e138a509c56909c51ac63e086b0942303dc36ec6dd0061241601289050e05283e4d6839491fb1f4c47e4a0d80b210ba47fc8ff0f0d282e1258a09852a08aa367c6cf0049281e02c842c940b0d342714a0384a218aa357c97109c51ab635786ac94030dbc21e49ff8c4e01644fec7b713f71b0c21649f980b208b24bac34d09c61e04215471f8e3e13923a5c7bd0e950b3619b83d306cd0b2e166802705950b16162897493ef176c0b28512890f121c4c0865f091225d24fac6750cf20bb44a749cb8712272a4f9c3df06c527c61ef836693df176c30e49ed93ca27ae2d389e293d327944f3c5a313c5279632f82c38586278e242891e93c3099c08280a693bf117426449dd858208f238dc37f0a211c26384871a928f176c4a349db841e0c9a4ecc24b0c55275e49a862693ab04e44e9c15f0315274621787550d7a1ebc31349cf8faa27364c886268e8f1e9c3a349cb8bb214424e4c96b0f5d271e0e4802c938b197c4e1c4850b2d2706132863c937f099431d49bd88ae18fa4ddc5d112851c263e387088ec71ecc3b149b9924610f24dbc7d30ebd26d64ab877a85c300c417087298dc21e7439449b386de13fa4d8c4cd0c4525e612d89788dcb0864155823a8d7700c435d86e4935f0c1c2ff84be935b1e1c3e98740935718842af49a9817211ca4d3c7550f8e1dba4d2c0b9052116762ce802c8e1f1b14387470b8f661c2a4c9c4950cd516862d08992934716f427f49a18b7a14024cfc5eb0ce926761c0851093371f443b6499983da00e235fc6bf0ee1265e1b584fe8e5b1cb44cac7c70e351df63e3877c9327168c01646ef8eee1bba4c8c6bf0f61263e39786bf0f6218a24b4c54112d1263607782f89317086414549898aee13924c3c20f06591c3615b828a8d831b0438649858952260e1e184729303169c016497f8a5609a431d47c58f8e1f124bec25f0c7525ee256844c92f3083c197497792b208aa391c6c50e4525d6161802c92e718b43d787c70e3608ba361c6c30eb525c621787818f021e9c3ac496f8eee1c824b6c74312d71f1c3aa496984c618fa38fc9310e3d1f463e987d092cf13fc4ab87ac92cb1ec43d987a292c712ac22647058f561c124b0c51d0c71257e3db83970e931b0c3a4495d86e610f41f984fe8e7b1eac39e495b86de0e5a4acc62d126724cc38d49578fa61e1a4aac3df0059254e1a684e6857b0afc15e802c92a313d427983e106c5253e2018944929b17b42018038929706942b2494982c214ac28a49478bb200e24a2c1f10071250e34386749283133c268800c927f02dc01c493d832a0a3249dc2f105de00e249cc4d70c4524de2ee86810ce924d63be89338f8e1eba3c6c7a70f1923ce4798004896b0bc425a867c821b043407849318d821e02497c34d0855248e491875e925b0f8c2ae492b890a00b2494c4b1124f12bc01c492589a6188a491c6c70ea5248627b84f10a6e0522483c0050266241a48fc483005924761e1803892370a3c48cc21f122f088400643d78abe15940e683d70059245633f8678922702e400646dd8dba1b4601286b38d661b42488c1ef0071243e2da85008d5b1ab4002490d89b20f142b1490b89b2136c0064909800a241e01286ad120b1ef436749038cfe19d2480c75f11ff1b1c3d6862691fb1e1c27f45978b32165c01648fb84320aac14548f9869a21e247bc37711eb0f041a048f380621ac43e086dc91e31b7401848ef86720cdc2ae443780ce10da475c8eb11c923b6125882e91d7239c0a2882f11d309543fa48e7848a08ec472c82f04962042471c0c70059) (ReplayFast.packedGroup 6 0x10b25ddc0c308592ee622a8448976f128433c4bb580aa08b25d9c1a30abd2ebe1278bae976304141964baf8262287a074c0ef01d20a32316c0f906061cbc4c8862c92a704c44a94bad84da18f25d5c1fd02e11af607c86bd140d2ea61a681310f012e9e174868b0cf12e96073847297472d34099812b00b60d3c1a389089743039c1794b9f81c6042a5cec13309c9164e2ca8593005923ce1b8837311e50b2616382c90059255632f82c7059225524e3c65f09e603544e3442f8eb610ba5cdc335071d2e663e4877f09c52e5e065828e972b0a2c0df829083af2594314411383ae044c0c94b93843e00325c8ca27171f1df43d04b8d81a200b2483c12b120d2c5e2698b168dcb09743724b8b896617ac33e4b8981ca01fa5c3c4d5170b135c0064b838a722e0600c83b296ff083430d4b7d93d22182499c059140624cc11646b580aa1ad24fcc24913f1292e1ce833506c926060988a4a891315a441e44878912121a2d2c5a513012dee1a68a1296370d241ca4751804a1d422bcc34f0af22c6a5bccaf50c512dde12980f9060d2dd62bd860296e7055c2804b71866e0f4c1b24b6f86de0e525b6c6cd0da52d865b0839496d312ec06d84c0953f133454f8b6896d7103c1e7860096d3133427b84f30c1214c4477836296cf12a401c4b6581ee12f23b3c4610ecd2d8e27984f70a6a0d8a5b0c9b70e812d7e1248b3a8f3b11843ce4b5d88221812581c29516052d6e2c484f095f3016c21640d9897a12ec06c80fb081e2be25acc2db16af0a5455d440d881a15b43004b5580220e5a37dc0fb0daa1bea5a9c82f0d2e20fa282c1530f6a1e342824b5187a2108a4acc95904592d3e01e843e966326445984b4d80aa10b21f8c3f108792d2e41185b710492d264f5865e80a71b6c4788a2d08560d3c1a386cf00a61ac25a3c491087d2d1645885b7115d2d0e26684f2968304740d34b3f8686293a59ec64b10892cee14a8b28965f11845974b398eb610b20b7c16f0a052cde0ea81db02e12cd636d86cf069e10c2599c05514592cc63158840965f14d431c4b2d8eea12f2595c6030c0207dc5754b2980b22aec396822c964f136c0cd855e964b0a54591c0f506050a6e14d8b2180b608b258fc4cd0b2a13da1ccc01107312c762bc840f0c012c6e09884e8963311fc4194afb8906121457d4b178b9e14424d1c36b13452c5613587d896271614012879a811703e40454b1182b2055c4794b0f89ea13c40e58148961b07f41804b0b825a08aa584c1fd0c092c1e467841110fd2c161b78a56960707f41238300960309ac3204aff899614742884afd8ade1b4257dc597058a197a002c353000a1ce257cc6b90df52bde1a7842a95eb2bd412a824b0fe52bd63fc824f10292bce3148af18fea093c4084777852a1dda577c1970ac12bb61fc8401076903260d280c895d7103c20586dc84b31fd412c87d895d320f42b8883895cf038c0844ae582ca1462571c1a5154e157a570caa70ab92b7e292851095bb191c322885495b703b40414ad988020e3a56bc64910792b562b884e28f831f04467857111792b4e20285f715a300cc25b4acf89b62b3610d862295971824306855c9593191c321885c958f13643114ac581da0212561c4d50a211f1e11e82430436052a3e1c7f504a61f623e0c56b0aee22ea3dfc1e700711eee23e87ba80c7001c10e80628f7b15743a685b08e57046439547bb88d612043a6802c80c7018c3d5c23f047a07240a5479d8a5218fa3bbc247026208aa3b4c3c506811d9e29a863e8e9b15740e085648e6703e412983088e5706f40a44725825e1392243c699090d00963958024800b1cac00240318ed200c236ac79d0da91ae63ce86b88d6f1e7435b46b58f561ad2374c7ab0dd11b363d586cc8dc31f0437047138f821d32388c7c10e251c063e087008db31ef436c47038f7a1c4237ec7bd0e0504563e381148de31f1c392403f8e6600fa373c7330de11b8e3bb87668c9f1f0c32746e18f7e193a36cc7bb0c9d045637e8114807f1b9c01f40318dc600c236ac6e10061009636c80248da71b4c01246b98daa0092002c6b900091ade35b80048d6b1ad4002494b89b6252a51ec04b147927a634b89e8958316d44d94a9584da2a52544c26d15111c3610c870c93ef135c4fb494989ae2522547c1bd151d2a5e34a8a96957f097c3724a7587a629d255ec139028206a255dc0f904920c0a55cc0d5091600ac1694ab78032029a55ac3c30ac52ace08b816895630f0c2ae4aaf8786134c2f1855c955b0f0c20347b3803202a238ec7b30e392aae0a184f28f271f1c3c94aa981d20a2a553c58d0b1e00b2552c5970cbd2a8e0ce82888db71b6c0184aa1838206a254fc3df09ed1b5e01287690dad27364e687a2953b185c1ee861c95371f143b047298e5200c2358c6b100091ace0ff80250d661c5a4d5c9ab05111cde3d58736953303942394a978562197a54ac54108c21902549c5410c752a4602180c700d52a3e08c814e951b006404f4a8b823e04741444a89803211840534a8788c218fa542c1bd05112a0e2f0867c8b3f167c3134a81834a0a2252dc21905111f4e1108a5a8f3f12ac33e40c581be031408447878c06049c0fa81868ebf14dc31d473b8c0216ae3cf87868b3f1eb43e9875f087d0f5e3e287a081930a4414480c907ad16762cf859c8b53)) (q (ReplayFast.packedGroup 6 0x32062c3e30d2a33f41958327019e09ac01681c1051a11e40624cfd87c6071c01680cb17d60a2c0ef821f0426162c0d441a784d20c9c1948209019e00b2091c5610aba048c0d34b1b977e2c6a67dc2ed0ced28a651486268c27184c30681ce937f26fc4e084610a8d33e6180872d0455113e227844495470ae45514cf78fb2095c4174cf58fd2095c4354b7783fa2dda679c5dd007106860d0803899e31464289851f071533be2f6867699db0abc156802c99d7147c38d42bb85760ae40164ce98576169260ec1b918392db60da8b6c99cf101401c4ce5850a32c2671c5d30baa00e2670c5d300711b4e115822f09ce030c1e786d2826704cc27281b90455337e2c5856099bb120423e802c99b707240a74cd989aa003266bc2c90cbe072c1204cd5896200e22b8c57112e9109626483db0849334e0e681cb04853346032825d0f8d333e29483b1075a118400d4ccd8b2e157a03fc445089a115403f4ccb8572278a664c3ff198f11cc4b18cc5819631e2661c62710813306020807e997f0bbc14481eb0cf92aa60778aa8997b188428a8ac303de059a65dc8d90c86236a65cc5630aba07ac0d34cb7810203c25bac1fb16e932ce2ae8cb30ac132d62e88ae10ac219dc659c4db196307a40d34caf890612141648aa4995b1a5457d4cab8f1e1b8c2488a00995311ec0164ca78bda19f263cc0e518f117c629f85f08dff04d40ae86fd0dfd329608284c899470eb41d88ca18032119a64fc5dd0ce9080e101861a993b0bb46334c9b81d6013264cc26d0f6515662ac8472992f312c3b74c9581ea2baa649c161031532462288444991f10044cc4c8d893e00e2645c3c5071532261a68a7386de29ca643c3d5078d321642881310fed320e12387f4990303ac1794c7f88e6032c05d4c7d804e122a63dc8570aee214263cc0470175318e33c8c630ce929461a68a5097e320945f8882098ef0f6c24543f587ea0f442134c75859a11cc06583df09152f6602c824917b131ce06882d2896712cc638c5e70ce92d861b7834d08222d845004c6f83e217ca636c38f18d70ecc1da83d906cd31a632288ba98cf0bac01c4c6583c60632631c0eb129d318600c818e8be300640c641b7845206da2bac575173917be2f780370be12a7e2c48a9e98bf198459e4b0b848e2c2a572c4d715c9303626d8c0c97c717845f14b4183ce2d02617c3fd185d2f9608c8be49713011c5c44c5d87660fdc1db471b8e3600e262dc8e1168e229a62cc21f0c45315e07a8a1098ab092c1518976939b2734300473b882216d439d8ac098a7098411f4c51823e059a627c167189b047c31147278232052a154c7270551265e4cb83ae989725ac2154c49800e01aa623c26108b2019c3d94c458ba21a3c174867698871a141794c418222139261fc5690c050a9e1e782a6987b15a40938a2098771df427142538022094c07c81fd082212fc3b887730e161d143d281750732138450b4c39869e293a1e6c3cd098130de3658014978b09245e24c35822e052a619c2550c5130c60c7818d022e053a617c33b071930b610c86229857076c4784c29869210aa5f6c1f917d9309e2bf81fb0c0530961b78c0198021d021f8c3f307e1308e034824098430fa41f98600947f28fc1804c1f8ad228822fec33d07190c162fe8304983b06cc18049358c4e24d42734abb85aa2aea3a8c0b9051d026e04d806c882702fc3a88412983718d40c64c1986720d9a5c7c411069a18045c784e2982f0ce41b241f79516059a0aac1f702aa05ca60ac0a7015201040424b9b876a2e6c1db4c13871e0cf419d855c9823083c30b471f82621c7c3bb4a5b856e296a0dbc6450f8a25ac2158b4d00b606dc32a4c0f907a19244224c0d834a158a602c23f047603446024c0b843208ec604c2b3056a00b2603c21b09a208fc11d84f309ea03441f08c05839a00b2601c2ef0bd219f2600c9b708792ffe131826500352ff6232801b07612c5612f8b15140e20424b2c1fd0c5225943014bfb87c6035401645818572197a1a5c58106952fe6176867897ef1a142f682eb0ced1e6e1bd800c8b0726543e2896b04960a8c5ef8b4d0c8a25dc5278b21036f06dc48383cf004a1e6c2c14bf58c5224d450949a780b62d944d3842c97e7103c5f04bf18b6a208a5f7c3a913e52fb60fd86dc97d70354065828c97472e8c21648ff91fe2b02507c36f141e290a5f4c45901412f9e0e282148c5b095c3164be5837a069a5f1c4d30a31126624c82df0cd52f8624884ba97bf0a8c32a4907869e0d1c4834129921204a459b8bde87df11041f7843e82531394392812897bf2c44478817103661b4259bc159166e1402484c12f025304a44844bdd826208ba394c0590e512f6e26985e5176525c62f0867692a71a0433b4729869a25c44a942e38e520b8a5ecc0f901112f5e0fc8aea97ab1a0433c4bd3880a15725e8c5e7095e19f25e7c67d0c1219e25e6c1d917992416482815c979b074c1804bcb856e09025e4c1fd16b92c2e14f8b0a96db06c4180403f80aa00fa009cb6d00252f1e0d182ef05212c861508b20978b0a8c3adc0590eb6281a5e1c1670a3128a65148440854f0a9c393c6b90e4d276e34b89da86670ccc1dd4bc185560a22592c1e504250b6616c8b249267094449949938b86264a060c30701820c025dfc3cb08552ef65dd8303017e) (q (ReplayFast.packedGroup 6 0x19cc2ae442f85ea364c27583431b4e18b423d847508f227cc5f783ab0a7236e459880eb01c20bb413880a7108610bc3238dbe9663356c6e349c98476090c10e80688c5b0bd46d38da91b2613ac6ad89c906c2120421a843308fe33745988c511aaa18b41768dc78c46297e52f8af48c5b0b541798c810c5a038405081850145355617a8d9309d6356c16a854b003e17442ae855f078606ec6b6861b0d1e18b41388c81014931462758aaf0a4224942f08d7318a21462598c2f51b4e364c2758db893930bd46c984eb13e62fbc1d585390a6236e46ad83df13920bb46de848b01962bd648e847293930b541a1827105e6320407080a715ea2cc439789c910961ff44498861160620624e4caf516621cbc6a989c915e621646aa880a9b530bd46c984eb1ab6188c6d38d510866337422480eb009236ec0064da780120f146cb4d5193e62fbc6a84d818d2a27b26acc8b7113220ac43986bd0fe10bd617a8d66941b0d0c6c047df81de12a44cc803903e2146217acd9305ea002c00487df09d619c4311822312aa359217acda70fbe03bc6c984ef09d60f7c4f98bef16c60eac29c8a0d1ab2278c17a82fb13da0b1418a81e9039d283607783430956128433886231b5212146de8b4912aa2e7c1498dc7009201141388811013e28326e3c08504e220440668a0c9b53349c3f6cdbf0c4e1ebc4b586470856225a3efcda90fbd10be42c8827053a093644a880b0fda209c02c824d085d371652788969b87034c06a82408fbf369c3ef4dc191a6221445388cb1582236268dc2bd1a351f7e6c984ef09d627cc5f783ab0a721f7c6c44d819b022cf46dfca4f109535564378b03104d1f7e1ef8b631aca278c23c84851b7a1f7c6d282f31aaa00dc6d14dbd8d0a27b23efcda50686042c179803703d2078c53a81cf08e60a4c1648c79102202845064257949e224c44587fd0fbe218410ac257042932963488ca49b3335d42394d939b263664235895f01de0bec07789269b77066c01c84db156936666da8d98949b29340064db9949a2b3c006462d9b72216c45a887111ba20a43f782950c5936e6323884f108e1f6c42c8813054618b26dbc04d001936d623f8db295eb2bd43e1886e9b67210c6d8c647105936be32388509b5b0af411e4d0183e234026d5c0a104dd36a600483371b2d364e6c98da788fe35926d2c03501ce368e53a84729b270f7c16689f1183200246c98d6508e6359c00580090ce2197c6d0c2c914a9367e4468a4f117d36763c189310d861ed43138d9b885622526ccc2cd13e200246cbcd9308e5365644b8a4f11b9364e06580e7017536461ac800c9b1f302412048df91be363632188dc8f831f04501c8bf1a5e139a4afc1f115de32ca466c8590c8e2372008c8df110e203c41588cd11521fc41b78a030022257a5aac87f100e23144508b550fd1362e32388529b1321146c3cc5f10593616226844508ae2e226c1caf31b0134c669888e096972d2c41543d387a60cdc1b14d8190b2317c46f4d7f91aa221c46d88a9119a0dbc2da8a5696ab0dbc5aa4d259a4a210a6bec86310be21a4560886c9af719144114d79967a21726bbc03705e535d619b800c990b32144094d73873a35c619a838a9adf098411e4d6d874e0f642114d6b829a073a6b4c87f1a9f353c4624bc38a562f0a476c8ed1081359e6b3864b0c9221526b3c85d0c9a23526aac0431aa9359656e885b0c9a234a693cd2711b9358e46088d3142623626afc3a707b20da23e0c9351071067e3e08d5f118104960cf81249ac30bc401c4d5f91a615a446c4d5d99ee18a2691cd331a952836691896b132a357444a8a0d0fd9357657a822d0fb201644194d5b83e207a42af4d599592352e6a588e09a93352446f4d57959229fa6aac0c7017529fe59e885a942b22a44668a15110d283e2088a0e8b572b042d58a7e989b313428c4b57900a214c4348b031041033605280a7019a01aa3f3c8ad10a621a44108b570fcd354e42b886d104a22c45af87ea87530ea46a8c39d0889353e50088a095ab139c56a8d4d904604c44034d4b8c8619244694d498c9223426a3c8df149e22626a1cd431055351649a88c09a87237c40788c3026224d269ccd33110a34e446c4d4184c608ea69fc8e1114e124445a4d3d91b6228c24888b09a770dbc4504d3991c2229c46988b5119632ac5604d37918e0dbc4404d3589c620e2699c6431a63191446a4d2f92621ed46614d2d8476090413080689a572264694c6491121349e32288d09a4b1ed43d28831107e20f441d8a7f106d348e3d78cc29a43236443888d31182092c5fa43a5874a0f641b14d1f895a00e268ec02d077e2b825cbcc09172d039607280470109346e0a2825b048517260ac85c90a0134662bb8a208a4f083c293818c9a2f0d346254d15858e168c32f4bcb84322f2a1e8c35507620f441a04c938272324a4efc42113bd344e310823e9a23132c28885190a42059a03ec07d0899075e12a81fd03ad32560a08242802703dc07c8012942f325418341d783ae285a586c2551619343e16683b09a1b01643ec4ceb899633aa685c9810ad22e424a9c5df12a5342610281869a0f0f142ae4d05870e0032681c2a3060534060f1861a99730f1465c4b77871200e24c7c6ab0cf108564c78b76838706340c581c30429084e0e1821299ff0fdc1c54cfd8436) (ReplayFast.packedGroup 6 0x2d400640498cf21aac104867d0bd22334311811f14be0034024804b02d203c41908187024e351449a8dae823f08240908137023e073c18c81868c1714b430544e996ce323412b83430a9a15141ce84e90cdb19b454144e98a8a134c2748d8d149919b62698aaf12e212c43368be30f7e157a274cd8314fe2cf43d78c7b10a232143be84e89b2717b40b185189b1b086c49c4a7587fe29d2646c2f519190106020800c9a5f136c0d0855e991b32346ab4d0189b6066c2b14ce7815e02d4673802c991b32341ef8a4b06ca0e9c55685d113e2337468084b108d62bbc01c4d0184ae2f3a673cb270019323617a8b6691db23b44084b678686210c6978a0390722ba4271460b87be0d9217ac47f13e10ab623a89f084af0f7c17a8257055a0cdc19c8ce70d4a280c277835d1b1a182c0138b6700720be454b8d010915171e2e385bd0b6e23122e3c8c70b8e233a5b3cd9d0572348a501c2f5055a339c3528339066e2d9c23f8a0296cf0bd41568ce70d4a0ce419b825707be0da42a08d8d0c16348c54b82b905f236740a686228c17278c69142ad84ae0bd41ef827b055a182c27584ef0a3a14dc5b18cdd1b523142305c2ad07be0bd4525836706ca11fc1d3860b1353210c398c643108918564d4800c8c170bbc1788d8e855b0bd46da82ac862b2d9c22742ad87be095c13d82f506860d9c1b2843508fe3374294819f055a348c1748843062a35ec3228bdf10d50c563e4877f09c631a2156c219050204f4398414d8432053213dc52f0a760d9212bc2f507be095c19b83350672339c35282ad09de0d6413d89e308f20ae45a48d9d00721854214860b0d520c546c9460b8c1619bc203461584ae0bd467386a5055a13bc13d89e3057236744f48a1b05f109ee12b82ad06ba13bc17a8ce70d4a0ce419b83df0c2a11ec0168623050609ec2398d9d1919340624f8d009b3b07a40f181ce9b1b182c6804615891602cc30a84729a9311cc065848a855b0bd412b8ce70d4a0cd419b83df055a363423a847f06ae10a42a18d491a45339e19c83370ac6356c477828508e603bc6734d8d855a0d0c6afcd9d1abe22344498a131121357e6ce8d9f149e234450988d69a930bbc01c84af0bd6101a501c6151a011f0646c8645119d1856691860b85de249a156c25706720cdc17a860b19ba348412b860b06ae337423f8335066e0bd41a186a51a460bbc17482ad0072185430883f9133e11cc2a4828504fa073c09381411406351449a886718aa207a305c25706720cdc17a860b13c61f04690c19d0ac51f0630582f513c6357c12b8335066e0d0c35289e905720ab417c81e903c6073c09387c08c170bd412b83370672182c680c91d08e533862038038923b0a0c311460b85ea095c19b83351abe0ab419c80ef1a46356c67088ee855b0bbc1788039095e1774203425785ea0f7c12b847f19ba24743058d01055a13ac2908c511a450ab612b891d07be182c6808435085e0bd41a18a4b06ca14b46a48cdd055a11fc691819d18a2136c3108d209a9311fc23a8cdd0902348c62884db0c4235246c682f901d602dc6db4d8d9a4600cc0f88aef001a042c237804d01061ecc1228da3108a18a46c64da38f5e1df46aa8d6b8c86210a6aac8c311b629144704d4999ba37240f88aef08d61112680c5330a7e0d92305c2f51b6a182a56ac2f90d4b03bc6d2460b85ea095c48e847f0c16151469184d317d1182e12b847f123a337417a8ad509de182c156820d039e0674691460b84ae11fc17a8ad509de13ac23a891d19ba1a9468082f9006a02dc077860b1b45340601b8d6d1a012b5612b847f123a337421a82f507be0d0c6aa82e505ce0ab41068ad5043236fa56ac84315aa06746dd8d6a95ab2b546a44d5587be0d941d3891d04ae337423f843508ea0bd43528d011b8e0be407580b701de36946aa86230c16053610f814c9aab188426d8db68c170674311855f0c1635526e4c2f901d603bc2234dc799ba08646048dbf850206f409e8d20923b247417a8db589d62fa648c8622923b095c23a82f505d21204178810b05de337423f8435085e0f7c1a18a4b06ca0eac1d38ccb1b7e07240de891d1b6a06f40e4821902822fa248ec53f123a08645f4c23d051e09d40728be89b7f0bc417482ef050224746dacc3b1b1f00e4556c4af0bce2ab2690c913051d247629f88431b1e06742e8891d0ac130ee40888ed1a4e067c69086290c8a1ebc61d88ba9b530ba417782171b25363e4208ad58c4e1ebc3be8ad51071332e2558444850308646c7425785ea27c44f984eb0a3e14c412b828098a3356c0ce855f0ac60f0c2fb4af588f2348a140c9f106862bd46ad8bef05020f0c2b1828508e50a066ad85f70abe0a044d84af59082293c695456b907a15ac41f462d93c60ae45a4425793e227cc2988539075613bc275842f05ea0f7c17782e9042e314412b862d08f600b46aa89b08c5b0bbc17482170c5a2bd44f18ccb033a073a57ac2f105de122c0598af484af0bbc174821707be095c23d802d1b27188c6aac28104f6073a6a8c1990019095e17782e9042e0bc41ef82d5068630b412b89e30572073c140862284af09c42458257019e3052628c4ab1aa1095e12b8d2697df11ac2ae84050bed10be2198bee85eb362417a8d9309d613bc1ef862d1b4e10bc6da8b629663191c421462d88d6)))) (q (q (ReplayFast.packedGroup 6 0x2b4c6a1cdb711b622dc461888710e6203c12987f09a7322d44428a3311b12b4e1958633064923be1568cdd1a3e0d5c1398ad311de34e268fc46d04ae283a477c46b11de15840ce842e855b232423582ad06723774611c4e91a452326139801108d613ac28e88c915a615746914b6788da095c1ae8cdd141f245c21748c980221474275827308d6127c13dca991a4509ce008825704e609ea459cdbf108509ce343827284f7004429783df0a760da423f8d23002214bc1ef853b06d211fc66e827b1bc624323b6c647109d00466a380110956095c2368de51846278a101c1eb03ce1462008cb670022351c1a18d5f0022379423c89e316ce351c6da8339066a123412b834309de0d6410184af096200e43b685ed19de146432d81e71ba11db650788b3114a232446b876d1105283e5278893112221d44458889141e223a101cdb506b237940088d47066a002c12b8d6713c611b449e8ddf1a22360a008cd470406095c2368de513c60044611cd1f127a359a515c0f511e124f615c893c8023080c6f28479090a278c5b38d471b6a11b41ef82570021080e6f2847913c612bc25886811ada00e42ef820280230d0c00883690a7e359c15c898b1a8627a4515884080230024246834306b214cc28d89e908c62e7c6b3801f0572262c0358271015200443248c229bcb2d9c6a38dc7868637166938dc50c4e1ebc4b586451b8d25b6322896c96cf11fc6da835d16ce351e6da833908d60d0c4868bd309d200e42588de5141a12c40ce89e31a8e190c6ca4de59b6a11ac19c84e917a600e4258847f121a33746f1c19d1aad36d612b842f07be378c6da83669bc711b466e89179bc2245c5ca4de1843e06641484ddb9bb620a2592c68b06562c9433b4d1f8952347a18ac4ad0629377e20285f49bbb127c6794ddb910a225c40688c10e521fba6becd7d10d509fe0ca85470c4609fc0a681cf03ca078428c4dd990fe201c41188910e521fa26ebc4ef06b6080667682010059375640c81310ff9374e411889110d622bc5ec87e89ba307840e74d4f949e224a100c1950401240643f89011a9d373e3c589b29b9b231446a887f114222bc2e38cab995626ca6e5c68714f9308e61188a094d329a42b14a618c4211c45304a81843e2a02542c21f15093726108861a94572de43d7877d0c9222ec4118a2b100d36fe322883c9b4b00e405b82909aa3003467ec2210c4533ce251803898bf135c62c4b558802101428c4125843e135c0928165007125b65aa896d1b8d309652989ad1b812a160d2829091c710bc12b821911c60f7c21a8cdd18122a141404c2390fe23146128b5491c710bc12b83df13e227cc604898b0172238a3d0c19f176e138c498877d0f961e8432a880d1196236446988710b6a289a5dbcc6911812dbe5ed80389607013c4e84125824a00e256ec21905561b946114ad18ba2347254cc55d09d217da471c4ef04320d7c60482810512262c6a888e294072cf46df8c5f10a21fdc40988470b6e342a466c03715a11eee3e4877f1405182e41f87f5160620ba217cd89009336cc024867f08fe197c1ef89f113c607242758b6287f322e440288690eee2082139c677096212bc12ec5df007105be120823b04ca01a208fc689176d01260248343108211fc30540499aae233412b842f023e0124275851f13e605bc28d8475086a148431387b50f6e1d1c3ba8add003e0d0c40688d9116a22145198411091a0e64260867d194e1fbc07985eb14ea00e454c80a082df2a0c2f087ba823f355c4208257085e01246e487ed06c20a7466e8435090213bc2758343023e14cc313816f0f6a1e341fc85b304ba373446588a71366221212ec20d0d1e0cac193825d072e03fc13943f98d1e2dfc33d83f91ad90e5e2ef8cf284bb09745738bce82df210c31387b50f1a1d1c6e68b6f0c8e21243fb88531026211c426836f18aa05bc1cb4b6f8482090c53fc21d19f9047e12b842f009237243f68361053a10d41ef8343023e152a14ecccb0f3e100c1c6411f94fe346c31387af0f6a1f143a3878d14a6047c5b7829d1b47191c426429d9b460a746d24b6f9b9619542fd86471092214c5b7884c9b9b06fc6e585b30abe2b7253fc6ab14fe3592529c8cb114e236445a8a531109372e323884910a626cc42647ed86861fb44664dc9919a11d41a1860a9b8f10ac4484d259a4a189a62fcc5f10ad36fe62f88549b771d243d44db78c96190c42d4da98bca00e2100c201039d2f4e1e18bd29a7713ac3114395918a21fc5838d3b07293696424884f14a6214a6d1c817103a294c4104d9f8c9a22ba6c6c605036618026c1c841106220fc41d883d11fe20d263dc8410c4e1ed43a38831106e20d42088c7a94ff19e453f86769a8b09c404f4cfd99fa09c2646c831140220ea63dc83116de20ea577c42b106529fe2f4892894bf2104305ca4f10650bd601c8ae50019012617a82ad009113a62ae81eb0ac50c6612887d8809332341a18319191a2d9c274860b0a8601241ce83a7155a27c42588a4599ba1efe2358039075717a45774049991a01241a1831991be0c6453f4049991a2d9c274860b0a8631d41d3839d0756095c1a184810092337218cc6270f5e1df418c43218caa191c63d4319823e191c5228850823f191c42b40f18bd2065c2af4049955a19f42f4804909b6155c23980390097) (q (ReplayFast.packedGroup 6 0x3064166801118ea11cc23d832089d7012414ec34314bd08061ef804901463064166801118ea11ec14e40a38022095c0518201122a13aa100c0a3040210bc19b804900220f7c12b84eb023e3522275c3df00220124100842f066e028c139800909d611cc0658321817600d4329424d819611ca051c201085e0d6419a833700120124008825706860c84242847908e631e405d80df0ab2331c6de80a318f617ba051c35908c600241a185330d02286c00f867b12aa0a4c2d9806b0142093441a8a4f0146223a2acc201085e00241908485066e004423980bb006a13ac2ac86539532359a2acc0490642080421784ef00160cdc4f18009090a004423980bb0066156454f890d037e197a2acc4ef09d606ac1ef8a551b42184c4aa439d803e3512190c20100921fb2100c04900220f7c12b8201064214d408f867907a619fc6a4432184ae0e744f1801110ee11bc1908359072b00441ca847286430e744f182b9040211e419084ef09d60124008825706860f4c23985590c4517be6a788d68ab319f414385b3039e07d441f88370ab22254441842b08221e9c3ac45598c4e293c3da87a7074f222c2088874873b0804275804900220f7c12b8343073a0d646e283a7091602cc5f585590cf90e9e23d831500590e76275804900220f7c1a183d308e6032c0168d211b890806275804900220f7c100853507a611cc065802d1a42303a1b0cc09043205ba100c32109de13ac024801107be095c1b089e3090a11e415c8b490d520804464839d074e0d6418a85ef0f420d6450e865291930f4c1b184291a420cd42f78473080e24fa1b0c01107be095c1b0802d01660354145821f044236623ddc3c500191e86203878388de21da1b0c25709d60d841ac8b628ca700e405b8de100190d8602484eb07a609ea190c01104ae2f3c277804900220f7c29883d306c60cd423980cb016e00b419082b9169218443048b250c250c8602483df0a620f4c0088473019613ac14ec02d04f7348469140a381461e243c6896b0f6a2de46cd40a39366220c5278874809300441ef8257068610cc240843519ba11fc23a829d04f619e45e7867d0c6616cc4648a4b089e0d840248009066e0d5c239854718f202ec01a803301be17cc051890d003a06ec0de818702a60c844538885119626cc4d68a52864336bc6c585010f121df43e284e30ca60c821b0c29d00220f7c4648a4b089e09ec12b867d0b662f3c23f8cdd06860d841d38357122e02e43c1819f1726188c26e819905120a4c42187bb0ca91e0e05b8c031b1d0d861a18b71182e11cc534819f06c219144538885119629cc4604361917621fc4628a73114109ee008836108fe12043c1842f00120cdc19c8473017600d413d478388fe095c6918cdd0f06067448643958172003410f8d3a86c311fc691829d0a5e14ec5b883df182e11fc5078cdc853b11fc66e801107be095c1a18a03053a2d9c2a18357085e238c1b088770172003410f8199051233b461d436199ba1e844c7429d940611d423f843300220f7c12b834309d60d841ae829d085e2d9c4c78c251a4e189c3da87470c8a0e5441b498f88ea11fc66e819d1a4211bc274898e96cf095c5018011179d2d8e6918315862a3482592c19519c1280e23f8cdd1406348c19c8337141f34846ab4a0388fe095c21787831a4521de2398de1172a08846ba478399ba06743c187a18c42136c4898b948f0733742b1831588de245a156c51d0a520da2139c52f0a760da2008c01108d60f7c13982ad095612a418a87a10a6a14a460c87828f430c5415684a909560044139846b07be0da4275851d0f072a64607431588da095c66e831506ae283a18ac47f00220ab4255846b07be2d9c5258c1718460c52274cced05190ab600883df055a13a44f1867f0cbe0ae4024800900160ce46d047738ffa224444688611a162062336c8a3113621dc3ff8863146610440fe87a70ee513a615684b1095e095c008811f04e611b423583df068619b42458027019e03543c18c1906d215042948039164a13a46b2828b04321e844218d7b054625b6322886a8f070f7c12b8011055a047c336848b096212bc139846b068613ac277851d0a6e14d45b18009007213a46b28c25003e033c0698beb03d62b1433b8631014225b2336c2ad095e35cc25882570022047c139846d091a0f7c1a188c9140614a43368c17007217b428c81e70f0635923e5c2530fdd1e0e0cf828d052634d43c189310eea1f2c32a8d38940709cc15688c919ba10d400884b1095e095c236846b06862e64024800900160ce41ab80390c46151c1d5822304c60504501824297332e543108d21068600e40ca828d14070a4c0cf884310722e6432a48c99a760d7448c842e855b09cc008846d07be095c1a182ad13c611e423f8d1f119a002c19c88c906d215042948bef17a606ac6a382170f03280c16481cf024e20e43c088329407280c6bc4d478d2a27925e9c70d11df211441c88330c9235343c048c9855a09cc008851d091a14d423c89e31a3e0ce44668bef1afe19246e642ad84e600441ef88c9055a23344778c1906d214a45f78d2291df0ab446683df1192292c139801119ba347c005833911de2f4c6ef8bc297a70ab466e8d1f06ae0044477852b003e0ce421a8433119209cc2468257121a2f4c0ce81bf037612dc07680e30142) (ReplayFast.packedGroup 6 0xc1b2893f0e7a277e3258850927f11fc29f893e935b0324006498f852a092c18040df81be00e249fc6270f5e25ac49f89558c962124497884a927f162c3cb89e30572082c0cd46098b1e18220cdc19d085e066a2eac4db04fe175248dc0d31b86060411e49178016136465c45d580721754697491589b20f141a08a2515c1066e0068137826e066c0e7490189b20f143a648f78c8e2122477c3bf18190d5e1108357193600e23fcc669077e158a3cbc4d9078a09fc15682168ed300b460480d304851ad605984728cd308645cb802c8c130acc105819d06bb05040e74089833a2c9c486835c80af015c04445cb89b2341a2c2c0b904420d5c4c2829109cf12b40d180388193136c10f80c8882708841ab4003800621021f3c4d906bb10bc00642db89b20f141ae4003800611fc6b5422b8b1e3372001c83b00060d9456b85491ad620e4241847904561ff440086270f5e25ac3258af70fee0b6c3f983e713d21fe21f3c6270f6e1dd43d789950efa19442a785f916ca092c09986d70f32161427184e51666241a115c479090619442a783910bf2192c1f3884b05b620646ea8b7d175e095461987af0efa26541158b0b09ce0a841e78b1285b70b2410c8caf13c618240ce82db19bd0f9e41b85f90c4e1ebc3da87b712d61e343ba8af7079a12ec2e583e709fd0f364f1842d097a12ec0d6841285b711bc14741b3841a0a720d5caa7035504a6321889680a3302410c802385160a2405988ee80070d9456b85490f2e35ac41d87f50046000c314402384aa27a44174003800620ca010c7b70eea1ebc3be80f9079a13041e584e280071ed43c688f70f5e1df4360896b08f20e442fc80030042008c392812f0366139c0ba834705b61da424a849702521b6c364801500a210b216dc7af0efa1c943da878d0f721b14360896b0ca2153c35a8c1d0cd20b6c40e400388f2000a3b4c9e910c90b6e16a82db109e086455189e280070e44001883682af13643b440038f6a1e3447b87af12d6124424a849702ae000c36f48f782b2173428048ef833a00b2471c90d00191cf62c589e3033a0ae4486842f001a136c10f8a8104fe0ab414780e70071000e39e800280930d0c51c80488e671b441548b2311e11b360de87268cd3095424b84950cd20b745b981570dbe1c9409781b303721b340ba87330029055e24b80528007000c0ab83750a050fb61f683328f2f0d9441c46d38d4204144ef46b58262093c31487af0efa139c5d783cf0f6a1e343608b370f721b144ca86b50b961b4c16f8c1d0b0a1e6459086d68da7093c36d87970266161235ac131049e18a43d7877d09ce0d1c3da878d132a2ebc5b98b0b0da61ad411748c986f200321b2c3651b11225647984fe8fdb233c4578b070c011e86325881284b309143d082588f4f20fc3fa8b0d105d0d964d489eb06c910de22c84368f430194121456b8ad6210a1d1c44d074611223c1c4ed00911e061e2891a8ea310bc5c94653834a00322f7c3e30b5d156603282748a4b2f3c29884ab091a210427789008a3729f401c4507895e327a227c44f051513be322884289d70a0c1e08472889f11b45e74365802226a460784cd09ee0e64316844f06ca0c564f184cd18a20c52227c4cd0a661824395855e88670b9c1728038885f08843a84399828e278a1cac64911890d961e283410aba100c54c4257843202e412b435d86f20d021abc0b9172a0a2c2398cdd053a03541ea848a866b23dc006432197d6122a156c5d517650a7623b8ca8850f30bc226427f8786174c2ae427b878200e2139c02b18f9095e23983d51812088e4c5828f03d206a20ddc341001906ae5bf802c81472504311401187be01240518011055a11fc12b81ab03762a0c6b241bf9b760e620ddc049014614a4295801f07be0ab4240851d16e2004423981ab18f210d42198365001202ec06f80a1006600d460b800b1496113c23a847f19ba148c12b8223121a06fc0dd8ad31a862b2469f42238a4608062fa8bc28357012405183df055a14742948c1716e200442398365001611fc66e8a4b0a56148c534827f1786085c2f58d22814701240088257068608045418bcf035611fc0518d5e8357095c024801104022a0c33e8a750a0e17ac33c8bcf194e0f7c1398217085e00240058039035611cc057802d1b8e11d41ab86230d561534104822302820af40e7427384ae01240088201150619f453a85eb194e0d0c10b842f06ba371210bc039016e11ca100c20108fe2834100847f13c601241ef8343042e0b3460c83691a4214946af42178402278c15c847f08f21214024801107be13bc28d851f0a422d2421483d306c61aa42398009066a375c56e80b70072101c2d98d3b050e073c0fa884115e61ed43d2883f0c0a20dc20888308403355c0088257040233743c182010092004466e8473017209ec19c8b848403028c1ef801106860b3460c8c751b2a11ec0168d210c8634c2051c01104ae0a7466e835d085e1e0c14e835d072a10ba024c01104ae08042758915040213ac6a3801100920f7c051836906ce150413982cd08e612144f1800b001230641a18321017600d40198a99042e06ac3c0432180920f7c051836909d608042a082cd13c630641a18d210c46086447742018092028c008825709d6080408f8c748403080402483df014613ac13983670012))) (q (ReplayFast.packedGroup 6 0x1a0428386750cee12c4235895f0071033e00188e304e5022600185d1033a157c2b083c31276018e5308bce80a30144115805100c602240138cdc8113000c23e802d0c120982031c01100a2000c2e8854908fa11d421b8cdd004e018c3478cfb057a08345bf81090832319c19540638006014423e85d10112018c33a8507019d018e00185d1164e00440318bd1179e033e25887be80c7152421b80030ce2369c006827500c5014600180cf0b1a06840288260856b19dc2838c6680a30ba402841a18006033c5538559056a163c553860d0ba229cc33b86750a0e12c42358565034232c215ac219056a246a2acc003019e1564130c2611b6519a625586748ab316342c78aa704320ad43348727180a156412047698ed200b22eacc670ced046e6d188a68113302404440cf938a000c13085d1023609cc34787c711f60354067897915a6157c2ae846b0cf632c417685d491f709cc3b4848a8f8f0ba433d846d11f509863408cae823727140018261112e046c2a486470f8e212a48bca7d0cee141c6b04261938a09cc001811b0a9209843e3891714d2035453f821b123523de47b888494ff0354006821d123529ce06a8621123529a613989170c4e1ebc4b585d115a2122c31084db077e32cc5e7879f08da003456d804d14a7013c21649ff8c8e229a3e3c2190f8e035448d47c784e61744568848b09b60efc2b081a313fe0bc44ec82cf8a0e00e2130c27304c21f1c48b82cf01a6035406782430272060c054809f132e118a167c273122e2b44167862109b629cc6b747c784321f1c06980d51add1f1e10c826104e61744568848b09b613641df83db0ac21f1c5398c528f8f05fc0c1861b13b22f3c3cf84b1173e118c60a411b938a09cc00185d10a7e1f1c08d8a5301a60354569855f0e4e09d41214a5384e6000c2458a530ed30efc65a411b8a7e09cc001811b14d2294c01482750ed1294e308853f003609cc00880030ba22b4424584db09b20efc2b089d9179e1e7c56c846788ce0eba3e3c53f138a000c5298273122e174454f80d301aa1f1c569855f0e4e29fc1204ad38c42136c0a58dc2953f09cc48b8ad1059e188426d814b048229ce030800c94a7000c4e2853f04e6046c5298a698432370c13985d10916107c53e8dc894a714fc4e282730236086400185d11b862b4424584db077e15840d189d913ff2f4466a8bce93b319c46728472938b000c471c5d109421a3433a47a199ce0a1417947878f1a1e942e0850103a6180a37ec5c10bf62da44784489833a0b0c471436589121cd20cdc055120d000e4228365000620e2024c4e5120e138a001c841135229a4024819b0005122637e815c833711fc4f185990335000e001804914d226a423f819b95c2066c4ff8d28833719243f44003809229a44d483650006151423f848313c6189c3d7896b09120b14419819b0c96204c50387da83370674486819a891311e431387b90d8a1ebc23f86a901b2294c3d08489111621845ac884a891325ac503419b8412066a1cac00d0587067421740d989060aec32f4049908220ec02489c506ca000c2a28543072a099c00c86270f6a1e943c689a102a612243c34049938a0d9400185450a8626a41ca8479003229a4024845908aa0b0c31387ad0f6a1e344d081530f5e1edc3ba89b701b11e1e2de87871441036613382fd010e278c0d68599041204dc0c38a8f121a20d4419896b13b212445a3842d097a02fc06c49d9801a10bc325884e809327141b280030a8a150c4d4839508f2099c00c8a690906278c2cc82090c4e1ebc3da877d0f1a2684024815307ea109c0c383fb151e15824e2c003107d265e03c800c872b210441d8003072a2b4c1b285450a8629a44e289a90032171c539864b0906265c15d856910a90e564e2839506ca000c2a1845d15a6151453489c514e600644d48a9f0ad221ac41189d90f5e1ed43be878d0092192c20e82bb10a92b4e41d800306ca15142a189a914d2271454c86a90cbe159c53985c70032265e23f89e3035a2b844cb886110d6189c60f8add0f5d265e4ec87ad0f6e265c3e8877508aa2b4a570c64910452b76625896b17452b4e32488af114212445f0849916ca19ac16e8aea953f0d94001854308ba151400c8627132f16f43d787b50efa1e943c68601081201262de8049132d27164d489e3138a0ae46c349c5800626a423c86a9138929a642089a906ca000c2a1854514d2272400c895584b60b044f181410412255411d821b02d207b40f383270cae073a4e4c25b058211fc4f184850282272254cc479135129a64d4847908fe26a400186a9195e29a46b386490432224467a848313c628b40278cd694e719244674a699352000c3548caf06ca1514130848313c605046058d6694bf1d3466e42298aee189c68c87af12d61f1421682290ca9057e0af8d0894a7192c3ed4a4b8c86229a512c61b16a215823fcc94b0019046e0a5811b02321fe2001c0031089283e10f828e941b07a41454a03832a0a224f5cced05ca0caa4aac25b0282061a39ec75519f9000e4208d6b06ca000c29f873d08fe189c4aa89df8c9222ea4aac7af12d62554324892f11212556324887e8e7b21046b5800306ca1cf44aa89df0b1624fe4f1846b08da24fa4aac53f0b16278c23f846b08da189c3d7896b12aa24fe15c819d1a421884147473d9ad6) (q (ReplayFast.packedGroup 6 0x1fc248dc8790f7e226a12fc82b110e2ea4407409984c6351c34a89c912aa278c4e0809919a501161a58d470d2a097c24282c113c626fc0e58cd3008a08ea1a5c693069501160228068922f294c05444258d3e117c082826b084a00d460a407d80fa011a48ac34d11011da64498769117923ee0f681688b630f8c2d848f784be23be33c86750c2631ba471c5c70b6a23522d5c89110ea222c2d588889027020c026407d8e4e18c433c868d0cea01f425989448f8f0d3444347bf869a26cc62587888f4322d445388d9110a1e5e1b7876d882229b23b4c97511011d3608b800c8e4f1c9c224473d8922248a393c445185e193a379c8c50c8a232a374c78b136620c2346c6750cf21754637464f998a11ca0cdc05b0335154e309879e808f011c4204545944e20522a1c3ff078d119e00584cf14a90ea63f28bd910cd0e8e458889310da20945ec87ea869f214460f88568607227c2da88a2808f011c10642db8c9a20f205dc03500120f0405d84728267207c5f88c3f1049011e6d98013008e15140018dbd099a16443c184f7024e0e645bc882d105e1ebc4ca864e808f36cc02387830b1a278a023cdb308f236cc001805d008e36cc4f185990266189c3da878d0006179c2f480110b6600e416d815706d613fc41d42db9b72155c02541339b6611fc001854f0ca2198431387af12d604cc476883310222d341814241906620440c2ca070fb1011e6d98003008e01763428afa808f189c0018db308fe004c2a1805d008e32bc00189e30906195c32d814100222c9c16d8035084e304c0ab800d043a090411d8061030a119a16dc1410cfa36741794047995e0ea416d83a30f3e2b3c640800d043a011c31184730aa6278c32d81411b3901760018db308fe0172181c8110f5e26544178a0b10662c845278907107101763d7899511da1984328854f026619d433e82d50d1a0bcc06b89e30cae04846d3865b001a00ec41787af132a193c09388110f721b140d687af0de2263c14a81f5060625640e780bf032209e405586f30dea1ba435c805d149e0d3c41c405d911a222c010805c8d1b278c32b865b1b3a049c417864f94162042099c99512d61df4428884b1026211c327824b15ee04cc59086b88377100c1ff81ba8c3700d401985f28c2700d46bb46118a620a72025c4731a02012a304c5e7156117562018cc88b470de403f458d82862c7a2c1c37d199511f6266847c8ab31fd441e85b5165514c61e1874c8a4b3054053c0e101d6029a12dc25b0272090a28dc25b1b5910de1df892c872f0824192419785da00e2031c0351aee19f2009c8410026000c0cb8397086e12bc258851b00c600e228dc5250a36000a292c003072e19c429244378006004c0cb88b3099a17442c48c030f2e157c13f81a500720ad617882b4872f1a04316427f899a09fa0cbc0130a62000c0cb84af0962128421b859b0d02286c4f18483038a0e5a12ec25d0c350e5e21183970c3510de0018197002614c4255848d1086189c3d689b711ee10dc08d4197802614c43c180030ab2166c23c8681059636f450d819713c6120c0e281c9084613dc30d84cf0bbe2f3c01c83c7174915660018bcf00061564009458187aa11ca2acc7831aca17442c484e1899a356c23ec55f17ca13da156c9e30b461602031c0630c1a29f2031c1a30bbe0bbc15680630ac109361e1824d0455113e1e18a5e865b07a42358cde85971a04227422b954e09fa009c841002627a4165401380260cb411584ef069734544f14013802620f2115c4e10456004c2fc834b0a7e2de43d7855909de11f22acc54900050d2e001822b069615264f185a30572286a1a5c4e10c4e1ebc00985f90695138623f82ca8343068443d448184e6095a23ac37d0e7a01fa1a5c475069611f6469882310d6160c4484475918222344338583103d0d2e32288971a2e2212196c0030d020b2e00988b28457004c106c83d0357193441641a19172280444e4197806a00dc2ee82f30cf5033e004800b067e2952044c4ab0cd2141c5e785df007201f625580eb01ce11cc1d182868047099c19640138006004c306802314fa1744494867480a30bbc4d640238026162c6d940138026033c009802300061a3c2ac85d119f611d424081ab04561632009c00300461754001844f0046000c2ea80030d02210c00180510022008c340868d0c220224106854902d611f42e88cdd164e065c1658035035a189c3d787c511ee12043dc86c50f6a1e343a3877d0eda362c6d78647069606844098847122a2f7c125800d071a13845e782d51a0601f4009895b10990b2e2e88039155a0f0c13f833d0ac211cc3d08bd08343191c0d041978046337404480510006189c3d789950d020b2c0cb812711da36c4438885b141220a20cbc1970c25175625884af14890836001868100a2022429f820d10850226011808919b9163622784af08451566014802b0ed1113e2e88674886f28046c542b588260032130c0b914c610ba011c003004617443478cfb056908ae20c85d4819f31140014023819e278c011420d8c8e32140d0c81318aa211a090c4db0abe048431140239b66033c4f18051019e000c2e8829d1572245c00185d1004600a41df88ef15a2158431089d9089d008e001802d01660684338846b0046188456541a180062f3c4c1893a819f000c2e88089019e) (ReplayFast.packedGroup 6 0x4260848840865b0cb44a945cd820a117c60a453d9186164446a41098b9a0424250853d10ba11e46db453d821211e4598432b8b221ffc5f2855e838b187453c8616821320ec2e681c5105a2cf434584b1095e14f424685d10d86213442b884f00720bac33b85e9021209ac6b28d8114ce21442308b611091042634582eb0cee17a46b2832b090a0422361c4af09621a2c24686c304d61c6401c82eb0cee079419389ff11ee351a38cc719007209ac5338461195a1a2c17586770b66295c1b7864d10fd1c66135868b0c8e3274533867708c216cc52b836f11091b0e25884af1662121457380390657351c34582eb0cee079447b832a8ba31a2c425803905d619dc2f487f08a7b20b44f48b30879b1a1c2ef8676838b20b40e28b3c81c7118400c854115da12dc07680e3151107162e681c5106636c424684af09620f3429e88348b4316d4063453d905e14f4421867f165e20fc418836f14ae16cc2da8677107a164417984cd1ab514f6421867f107e14f401c88390fea255438f82d50ad219dc2f4883c8a7b2a5441b883916c220c21e6c833079a20ba211c2490fb10f3648d87d884bb09b43af41c5905a2cf46d881c50132210a0e2c5cd1b6220cc1e689f5091a36c441984af09621a1c29e8687090612144f184230b42286c0e2825c8a7b229c01c88c1110a177c1a68a010cee1d840f181e91aca1df451c8a24879b1a1c25884af091a28244178687052a1b0c2e8846514d618f429e8245079a06843f28761132a27e21e6ca0b079a1c644db8a008d87226c01c87e112a60b544d645d18d0e14ec31d8245072217441e688ab0d7a1f921e6c2950bf2282c38c8721136e1b0c3ba843d06e61d6c57b83cc94170a544fc87770fad174634382db0b1617444f1820b0c2d282645a88710fde00e414a89ad0bbe290204cc6930a5e026431c49f58a76118453549ed969a01224e4c209028623ba4e2c35f0059270657b89bf15f21b424dfc57b1739255614a895492cb09544b240c5818a2a5a4c1c2bf13051f7e1c387de89f717e427d49bb8bc219a24aac24712a90d5e05c8356935b092459442238432088a32ec4d71899031632e80c49307009c668424d895e093212cc25915e11f7e26a87de92f3002c65e48e38956331a028c5e900a113ee27d88e288a3136c57143ed893a11421e4c3c907d90cce1e4833291ef07345fd47298da21b3c47887290d5923be1338c608dfb2dac1a940538af6000431387b90d8a1edc3ba87ad136e1ed43d287af12d62d3c24986fd00a60b5c0fc88198c0a12e41834803881612ea3ffc59116851fc632688908f87016c59c47bf892603d425e47298b82056c280461f8b822f3428045cd809621022c4c2dd0b9a19aa13fc58904fd150e2668591073213ca259c8b9111e22b446388c5018e21f2025c04b1b110fe6432886b018e217a1d2c8bd104a1fac440872910110cfe3f888c2818f15a45c740998d262d242cd84b3099e278c0e481c514ee0e9430f404b9b66006c33f863b0132012c65788f6809736cc00d867f0c720264063863b048a240c33c81f105aa150c65682f3090612144f184791b4e2a942cb82930096155c4e3833f04da118441f881110660fe442988511032213a1fcc3f90f7e1f0c4aa87fe8f7f219c3df88648f87255440187c31001150e6d9867f013219e448188ef18de27b42a18d46813336cc4f4834b0cfe240c33c81f105e6039c04c44b38906166c4e3433f905a20bc4198811106e2cec3ec40998a0e0b2c23980990906121431b83c70b42002c19f8da11435031e33a868d0cf212cc2f480c692eb19d433c85070bbe031a4adc13f028a063c0c5820502d104fe09f8c0692b3118464c491b852a01641248b388ecf09943b347fd806a186c33e80e70d4a11cc13983d50b5e0f1c26784f088cf09b43b3409988e60f541e3809908cd1146228844919221a2463144578d3e117c58042879196115c23087a0818f114c01c80e701d60a1c2394069916a190c45b40438086031c034473d84da18fa396cd3f10e21af43f7407d908a20c441a873d1071011e548809e803736cc23f8047003614bc6c48db30cfe2d246de878313c6072458f88ee803736cc23c8db3008e362448185b30036150429e807d10761cb43fe8838903321343cb88488ffb20cc48d88350f871e5c41847bf90be1e5c431472d9146220444987bf1179150e1ff83e30c6e365a022c819103e25d440b401b808a36cc0238d890cfe19e416a85430a8e006c477883f090a2a94149872d1022118441687c3105d1d6e3ad87e28f871f0c4aa87fd10022d7c3eb472d808e36cc6c4867f0c7a09140228543003619e447782d5090a2a94149881112b220fa1fccb570e5a0fe24acc82f0fea25560fe8839026233e24a2c81f0ad2208a31bca3d013115162a287f28177354c449401b8a86151c6c48db3008e19fc33c89031a8e27d42428afb05da31bc1fd89e30cba071c4a2863704d6006c1d780bb13e1251631e832f08c204222a1c0451b66011c6c489030cfe19e40f8853b13760b2c4f4801f090612141798c8101c2039c04c806b0a8618dc6d545438c7a027c23240998012150c23940459b1236cc023867f069632bc022809911dd01166d980471b1219fc1a58caf008a23ba496c48313c60b240e5865e92472d2424182c88fe320ac443880f0e52))))) (q (q (q (ReplayFast.packedGroup 6 0x91c51381fd0922192424c858917e618144d3840b00621b6c3cc858716161c2409640019022044c41980050f4618940848001011a005c0b582a106de2be44d9878f0e921b8c4218b1b14022f14247849300e214ba046c01704ba1a1c046816b8ea6255c4d9408d95f20dbc4d9878f0e921b8c58d8a01091e124c41f80718822023200bccab10890006419811302d600143ea87c90c4a042400b808700e205d43a98957136e21142488b47093210f42c48373000105d63128109022620cc00287c90faa005c0388845092212642c48a5706e61b7c39b842b000a124452b83710c861e8c08984df06861bf40ba873d1101000601886d50a021c1c376815d000201d2046cbed0c0901c629b82a108ce22145ef86450ace21fc26680510c1213cc01c813b0569005e0b587d900b2092407c81850ea61d744ab86e70e46153c5ec808d00e2005c36486ad0a02044451a41758132141c6a54005905e204441b883309120f5c3b181130aee17241dd8004825b1b243678015025a05d2002c78b0fea2dcc0fe82470ec61d5c38584df08562d342a780050d5a1adc07a86c90dda005403a817307de2c422bbc3d70ec6172441985770e7a20c22e4ca010af3124442243d787ae2042002c6ad0e6a001437e840f14921ea21ebc6250212044c15088430912044c41988370eae2d34215878b07ae0a1c2a78dcf09be00145b987f48a9f0dc427f43d787ae119c374452f8a861faa244c8330912044c2978559108514be3ab865108560d0c6998cbb0a0f14bc2e844898c4a042427e86250212044c24488330a9e1d5c2158343107e14bc53586870a0e18ec2bc8621099e134400680b9146115e627a84f1161e1cac2ce893b043e02cc148454f8c4a0424089848910660a84421878b0eae2f142158b4d0fd61f5c1a1852f1b961a1c5b985d10a0e1fa401c85c901ae2252244c489022620cc2a78559813220fa2a7c5370eae10ac1a18d230ba232ea244c489022513f62a18824897f12c4178867889131e2c1eb846704ba1a1c69b84fe87af1d5c12043c9899a0144304895285ff217401c42a18cfe18b2143c57d081e18041eb8bde8227204441c8113105d05c63ea87a30ee205c425f4113906a044c41d41718cd60bfc3024113906e156441982a1050e18940848693022612442de89a716c205c43f041138e820e4408941718fea091c0fe87108227194413b880f048e07f4388872f0f46044c2a78171091e124c1e485c10dc223c21e4c1fd048e0f24302856709720c24183829305aa2a0424489e282e3091c0fe87110ee204c44d387430b8216fc0b88a3b0af226fc2fd86d1145612fa0b8c77b0f0a26dc387843d09fa05c23a1c9a7048e07f438887a307922c742bd87158db21b3a388c1310efe1d5c385871d17ba27040ba8059186d1a4e419855905421a4c38a87110e83221c5b08713091e124c3a187410efa25ac4ab89c1142a30ac4d947158e8a20c4389c36f14a11a4e419855905421a4c4228711892216f4388411389f6044c2488711934e1f82089c7a309f62c743ca88d50ad2044a349c73d0aef0eec3ec45598d2620fa1e4cb9114750a8641c8811050e1894084867f01b2270c2b38693105e20dc150883487771d5c50342a1906609dc2bb872f0ee21e543d1883f107619fc1dd87bf19060f2414f82a10ab10f2651f81fb03f207f41e48806877719fc3cb87bf07762a54388887e87771efc389875912621e1c4df871501f20eec26047158fd20f262da83c90c011c4e50387e90e2316d4301860103f607e41e445778efe1d5c57c89ec877703e43df84bd15d612341508abb0cf10a1e349862502120a1c41486431056246c6bd42878d260a1c3ad8d6b11c10a1e3498625021209dc2bb88a7116a232c44b8871118223643d0891b11a6067c14385b50f2a1e8c58e81138c0618040fd81f908160f2424989a714ae1b5c01283710e2a1d3c1dd85510326044c0008501136a01221e4c40b0b6a23c457587110e26016c4d38af90d5e0f243a9855112ae044c487495380721fbe178885c850f1e2c3ab877f1182232c46c88d31ac626045218343101a281c1b585410fde0a1c5c045778d261894084857718d2246e3fc87219276217401c805180a2088405c8bc68aef1a4c4198625021220fc2bb87210f92191432a8bdf052621ac3fc893b15020ad401c81a3085e014215ac03309621ffc15a473d88c2150439e47218eae1dfc57c8b4d0e41217601984b1016e104c542800d0fff0f1410b40518bd2068c02884d9078a15923fcc4af17a20f0c2f3847304e616c43f2c2850ac10d96542800c86a314041b289b309fe2c741b883508fc3295c1b987710f461f545f9858909321b6c5ba86ce8eb7190c44c88731186236c15185770caa1f243bf87571aaa2e8c4c447218aee012235ac2730b611a4e31281090d6a0ab634982ac8ba70f0c2e98ac70ff11c7e1108aa9172a31cc02646b590861ad439847198a762a1a35ac6250212150e6e586870a0e33542a1422b87861ad41154653806602dc23983d5157209cc245828f01a60d5c32983c7001606a2329c3c50ca5150e3438dcb1ac219e2094c129113111ae2c883990a861e0c27b418b831e062c0f08168875711ac4f186570755042608488408ba313345ad4109905a042459e8b310cfe1742361c263152517464088caf05b5) (q (ReplayFast.packedGroup 6 0x186a0a4c0350ca50076255867f1206023433c84bf18de253c1ff8248802f000404384ab00960a841348273003a08dc0a482b5002d052600080870956012c1508273046e17bc0d481491282094c55c842e856b26c45e88283130908de15084ab05de014420985ef1282052200ec001010e12ac0258269054214dc11b812d003a0ad419c803702d2070c31a866907fe100c1244339895600e4177879f0cf224440f28c1a856b09a401a82b50ff9026e11080b90072013413180d101350526134862304320524279878312410c564c488c2860b230446c8b8f11090bfe0b4818c85ef00d401980b7042e06a41ea84e8850f02cc3dd847284d3134462c4263941a0a3a129c4d109022502124cd8508e504b62228449185e04b2123c3b507660f642134239909e222c43287e3103a0a544fc423784da26f2043c0871b11088e45588b110f22dec45741df916a191445741cd83520a320e0cc8708e506fe467887f0fd2201c583834d037e2f220dbc175106506be20384830851069e3b9889283130ecc19c8c6a830b22bc467887f0fd2094c4034175907a20e441d8837107e1684418416b90da0fe4433415b907220f42b4883e810f021c607415581a201b20a5c811105e20dc5ec87d8828f12144f185a5155504b65c48472810f1cc4043411398b2003206cc1cd0b61021e0008843010e0234310890b0172196c4c2828f09ce0982043c087011b270c06c40878c46087c110800d0cae24fc5234015802a3482000c0011069015655e86cc8003015431281090a86015400089e91351015600086250212015404388b305d21a2c1588483034e0312043c0551a4620dc41980010c4a04246a389e3038e0154422808704d2031416a812d0faa1d5c58a40878d2a0ac4193832f05aa03cc248899b0259015602a80010c4a0424656891b000232b44d440558002360445980011b02189408480550e6200046c08842802f0ad401c4001906a005c31281090a86000203ec8910c8a225a000c001002e0d2c0468d22802f023400b86250212000403e88b304320adc33f865f05ee278c49681c1085e05ba03ec08d1a4601f431281090002086415b8007090a278c09e816e80fb0234691808d002e1894084800104320adc0aa875509ba0cf40438113016e02cc0b786cd0296296c01581cb05aa197c69582f9106e00dc213807d0f56013c21687530fa22114096c491025901f641b8d2b17fe18d4319883b076a01f2043c6250212021c000412d8b8e19aa089c21904460a3c01580270d9a0d82043c2b70432021c6a0408d8c4a04240468543000202341a589a8811b023400086250212005c48d867f195d023631281090002055426c84db011a26a204cc6cd02960724217408d856e0e544f140878282278a00bc6250212021c2a180870c4a0424000801701320554268814702b614d40898941011a0864689823b009e0a4c2b5812c82b7134431281090002005c4a0815b02d60236132808c82d71344267862502120864689823b181618fc03082b308ca095c1af8ad909f20f745fe415b817208646a082630ebe0acc12b84af096219c401c829103be079c0c4414782aa134431281090002021c04c8017128220dc0a386250212086405c8257044612342588239009a01bc041843f0ece1d943b1878d0ee2370425d8645160d05563128109185a0002096c8370de604b43e68654825b2364442873b11a5045627984f507c20d8401385ae8227223c44985ab112d026600b8054811b09cc10c825701722b6c11182370099021e0008625021226a400bc21912460adc15080170cae120c24289e3073205bc60580b9085e18cc386819515aa13e200bc4cd0b220e6427b801109e50056237828c800320d441d88370c4a04240898001002a005c43880870a86015443685b510d5021e3218872802f18940848113000200542d98833002e210c043808d095e12c401c8dcb107d02364a1883e810f20442da80870eae10ac5e28b4d06860234266883c811b021c3b187570b7e1704046843f0882124c1b788f3048220c4087853508ce2c3a046c2a314de03d43df80dd0ede1de43e286c5060a2f7a043c5bf0b821dc43e487bf17be17ec2bf857d1422130200bc7310c4a04240898001108600562d980990542005c46d85c7099a164400a4017854202642d984df0b6a16f427d853d099a005600a855d0abe0f4c0ce81a51241000608986250212000400b88710c8621cc4b68055899a00c449d84af0bce14c41e18675129627642b2403180a22f4417f401790ca026415088730c9212444358015160a217a00ac591099a0a8429a84f106b20c52000c001106d00165ca81a8800318940848113002e0a8400080050f4600543f984fd1052289c6bd85670791005631281090226005c15080050f921e8c3b88833002a0dbc4218bdf0f7e2c144d98bc5091e1e243c7896b0dc62be4614842b169a10b42208071068a01d40db86eb0dda1b4435886d5035e056c08a40158226005c00080050f461dc439788330c4a042401887bf178a1fd400a852f106227d441f4015978a0a8c1438c27048e07f43e18b390c0a0c2402a84b915d61b443678a570c3e1b2c1b88791002a1ab4387815480630a8442140179022005c4d48001000a20cc08985590ca21f543d18771006215e435e87d88063137c04387f5108a) (ReplayFast.packedGroup 6 0x40258523055a104c0408b871396317c08681f68103012c15684130002148c5c380810bb214441c2811281030ab420980010a46020434e810d043e27dc01c80b7051618ec1358317196d043634e82ad08260004291825d001a09cc17b809d00720dec10385db0389020615684130002148c0fb800b043e27dc01c80b7172a0a2c1488119023a14541c580d505a6085c13280810219085e38c8a7a83ef0ab420980010a46097400681f70676085c23985db0166144c24581e107c60f6c30c425d882600741438aa683ef0ab413980010a46145428885db122206a405b8c2d02df2ae414640c9915e233c0fb88ba8097000402580c50826080c0b780c918b20972137c37f199d09761018001001a31d4118c38511e9032601b82730a3a067c06485ef09e613c408b83df03520c82064c5e301922bfc1c2800c84072e1c00041f3843e24e4000416f82de000402581bb818a348a0b7c001009603140b786b5003905be062801d0b2602cc5f5855508e50316062869512fd053632188d280970004025814d02de104c35a8c75170e07cc55781ba83e700040a6816f08262e1c0258c750d6a00740ddcc5904e60034682834107aa122c5f58203035105be000814d0096120c15d816f0712111422684530fa62e1c0dd416f890607cc269816e83e7278c24180150c46287410f891903e6341443b8231038d07ce311821f1a0a36120a6c001029a188426a84d7001a02e42098b9513c50536000814d006e00d40f985290e36178c60741f3829a012c00081bb082607cc1c2800d123224e20f9c04b037600dc01a8be904f631d41a041bb800200dc01a848306d2188c10f8221123206ec1c2827b035d0536025814d0d6a348c000801d803a2dba0e3c5150a2207bc2fa41959b5203220a6c00104fa05320b7ca1d170d053612e80010c4624640a6852906f625e20a6c0150002278c3118919043e12142418a1d0096097415d816f00d6007c1b4814d0462142c284833b042e11cc019819501ca042c0f981c70cbe18c4050815b051108c64f18015068211bc49e8200829b005400089e30c462464025825d029a120c15d816f04de25e410b836b032a0a8c28985b303ca073c2b38230854706540f081cf0ace08c419e82a3112622642db8890867b2d1445b42a396960a8c40488bd17522202151c2a30b6e097e12f88c2854721fc3b688ba846308c441f41658a26059408e8da485130a241b782a3112616dc44c42a3867e16dc1d24289834e08c41d2425d800209f412e80010a56188c00a891906f609bc28a8163042d005624182bb13c612142cb819d00290976000825d04fb134c5c3848314390976000852b00961214311821f0442003408a825d04df278c19d846f0a2224f42fa425d800214ac10b81630a2616cc129c83f0493056c118c833106e20c45c7883883ef294443f41158b2e291a04ec51512221442025c0010996147402582690c4608840068d050a2a1444124897902c60ffc1e285f48097000428e84cb00961a9c209863b013a00d401b819f03ee0dfc59783990e36252408b85e3022a09ba0fbc0010a3a18ec4b0846504ca097455c81f6813b000428e804b0d4e18ec20984cb01122cbc04e8c2d04dd027602586a70002104c044851d09961b0c1398ab9013a17bc27984f10276364204ec413150200341bd835902ad0226000851d0c762584265846504ca0974044800b161e188c1ad809c8113132c1c5808912a1012e000851d0996012c0cf8037008a120c15d81f6833f144c2018514820f0a2467484f080970004025851d0996278c0ef835917d1012e02580010a3a132c24189e30c46077c04ec3631ae225e2044c74d0a29012e000851d008b132c0a3400181120004250804b023e0bc43448675129e2e9c23c804508b618e431e85350a7624ec20b85e7099216a423d8011020e02741d7404580020224250804b0a86000404484a1009611e41e486890cea16cc08f8ba707da094c022893b0bce067c1a2833d08ee11ec14e87690c6e0d84093814104621dfc272883884631e8c5138645100d011625086750b6624ec2f383ff033e16a41a2833d053a01141518bdf0f921f3c38e86c5084620cc23982d5050a09f418081f5039e049c68682308793000404484a10096047c344867512760ffc051c47301720a0c05143bb8ea2098a0aac15504c50e666c88334872b08844d2428989ea2c3c395828886e3070c0b4813b15162f9c0c7436f9bb222ea0d9c41b03650a2610f8288836706cc30e416f8432262c14480b301721b340b7436586ae00321a5c831106620e42b88dd8868b2184434886310be3224433433d914e225c46588c11912221219cc1cb029d0c1613585cc854313340ce85930ac50a4e5bd883084a7117c5d685470c7108de23784e883bf13d40e584f081132a64000401d802e02dc2098364802f00cc01a87fe8003000404384ab0096005c2298ccb08920dac1be837918c619fc343823700720bbc028879f082616cc006821f04d232fc0cf82930de613fc3c487c50caa210a00bc001010e12ac0258ba7002e1a1c04489750c71005e00b8001010e12ac025801d03be1fe40db41df8002021c255804b003a08dc00b803905de01443cf819f0b6607ac2598beb09160f54124836b09fe1e2c3d181df0fda19141828896846f00d425a82f110ba))) (q (ReplayFast.packedGroup 6 0x329a04dc1f30135036631a809e814302cc548810b014103262328a64813700740008b87001a020408c8ca7007102062f583850a21011e00e811f00021284344899f12750076000801d008e135426b84d3010202dc077804a81030204000804709a6007404d84a900720b940dd409b8002026c040804709a6135c26a801d119a00346918d4705622a84217409b8102000402384cb09ae188400e849d093e1a7c4bf809b0a52007c1828083170e02e404c8039009a2afc0aa409b808e007424f80810d3e127400084d709aa115c31d863912fa020c04d800c8103000402380c9170e02e426984d70c4202041318001008e134c69182b7057203564f18ab88193000402384d315e9020617c8004808f00740408046809700cc0a440478002007402585230112011c4fb8038808f011c000804b0a461a7400e8089013a035425b838702320664064800c81ab022467985db040e27bc54e84c713d503161ef83688097007402580818002011c07780c51351012e0238081195a007400080d501da147406c804b02a200e2025c001003a011c0408cad01aa03b428e80d9007232b428e80d90a56012a076c089013a047425b40d5800232b424f80d50a3a036401c40d5893e04640ca849f022633ca040c047003a000469180c505ca11b401c8ddf024a10045e180888097059c5aa4047803a00040238523055a022402589f7007202dc0778a851a45012e000801d008e148c04482ad091a30b404085cf162e012c1b58d1d0166035425680ed001a0f142ae85671ad622a4439882b11c210f454d8bde81d310f441a40d58232044c01c40818002011c61682ad003a020401984a304e62ae40d480e88103148c04481190102003401c80c980da0e52040c5230112002401c81b30bb6035434d80810c39022620084050a21011e0008c5f00020224023801d091a30b40f08033094612b407780150bea071c5e1852b0a3a14a41b580c904be22620e3c089003a011c0f084ad0946000467e800d006612342fa81c70a260dac1bd8167028e032445488b711b61b1c44340c98c92228460080c9112107c621e88a283c3000400e8cfd001a00e423c84b70fbe038e236893d13c502260008c5f000230b4023801d011214740718d2301b200e405b80ed001a0f1435a855d002214240ab411d870e2fa2071c00101121474023801d1a4633cc06ccbdb0bca068c2b28471078a03641dd4089808e0074000811d0d4e038c3118221001a06cc256808906f60d640ab81c6836712dc682809c81c70474023801d0002303c07184b7013a04642c28d0481c7303c08e8c2d003a02dc07780ed001a0f1435a8ab90aba0a2c2d980010d4e18e431d84ad091a20cc071836b06f61194136866d087a20e43b0896b085635ac3e340e38002038c4bc40ed81da03bc38f40e3895a12340ab83df10660da407181b3116a1cb441441b38c8635620ccc4b716ee02720a4c919000b0014148411d8002011c00e84a3023233cc60781138bca068c2b283950f7503560f281e10a25020626184c50c7101b60f381eb0a25011e00e8001006e2d5420084050a2214ac627401d8002011c00e84d509ae134c03685230d36020406a810d001903562ec81b28103134c26b84d5029211e4089406d808e000400e84d30996135c26a8621023a1a7c4bf8149000200d406a800d0172026423d89f1157e020400f842500da204a08ec001003a134c08e8149821a2e1a08ec04708f2000400e84d709aa044e01a8037001a0be420940d587123242040c41704dd007602384790002007469185e30c210076000801d008e2bd42e7829d009706742c7855e803b007457a8046803b07cc000801d0a3a011c23c8477053a012c04082c3007223dc5ed40819b5200341e287bc803b011c23c800108ee0a740258119082600740068595078a00e42f287bc8097005c6a8404780020204156804709ae134c5c380b9021a11cc1398037077a0352023c0010102148c0258113000e002c10f89f7029200d42ec89cb033e1c6c2888161022e047467f801f05f2021455f869d0c3a0c4c187830b0c820a3c02384648293000404085230226087c156814900950456287861882270204156804b1a460ab400085230456000408c82e7022902060008081006e044c26a84d709a6003405c847307aa06640e2c27301ab122c0d480d5085d066604081130002135c26a800d017211cc1ea84d3006e00d402582bb085e2a8454b82f882a30f0c2f1894a822731640894125843e120c4f182bb03320a3a089c04b010233f431184eb00190206000808109a6080c086c0b90b022872040c04b0866020400081c50a3a14ac086821f000230b4089812504e605420e2c04b021a087c0408001029304641738113985a194a086c04b0866012c48e8001009605240e2810d08e60f541e3833b022608020e2c0010a3a020402581c501720a1400686b512190716000851d0102012c23983d5078a1ad42458d5b01a60d920a4c0810096000408c8115038e02dc616814908e60cec48c4115816e045208cc09d1332253c2894115985a11cc55c83d5078a122c00680d30442098c1ab4081800209f4025800118be0202086c1f10be9020667e80810c460a0c2398485021a003419d820103e2044e0f68518821b04540064081801a188c141848508e6045419d81c68097) (q (ReplayFast.packedGroup 6 0x2e1c28c836b087a1b8c3db8cc282330cec63f40e3899633c2023c929023e033424684ab095e12c40e880e300a217a4023800109a604641e689710d1619fc0fb8647109e215c423884d02920dac21e87610ec625ac3e287711006046a0a4c85715fe0274428852910920d3464b8a32823f038c02380cd000204640a489708233033400084d30bd212c425784ab03da07a408c8be30aca14a4645404781c6011c02e826e808f038c02880471b65046e427885710b62d9421587bf0976078457581a10afe1952023c1f7008e20bc08d84ab106a033424684ab03a2038c02881090c4e1eb44db882d0f721b143d78995106e20ec1b9811f075632ba08fc43f11ca204414a8933045a0b645a78a6e8237033424684ab01c6014408f8108808f06ec42080e3008e0dac0f380510956123408d8626808f134c2f484b1095e12ac58b8adf008d079e2f4832c8377038c26984ab00a212340dd86ab12e207b46ad8be30ace0dac08d8627114a21bc42c88dd087a0a6454d865483772104313883f0f5a26dc07184ab091a06ec0f68be306d603a20ddc0e3095625c441a80e30f5a26dc26985e900a212c4257848d087a0dac5f18d9302a6079c666855f0aca009c2c88659078a30d431182f504b2087441787b50d821ebc4ca81bb107220443bb87f483771fdc6428baa83432d943df82a50db9046e3d689b7087a046a0a4c67f1085038e41e80e3035504be31387b70eea1eb44db87b50f1a1e943d7877d044635f40d081bb1ad209f421e8b650ae634dc2b485b5121e289c3018c4103f62412039c6270f5a26dc21f843d06d61ebc3db87750f6a1e943be85ed106e2d9432681d110a20d3c2b48b7b142615cc424834702921fdc48489fb025e01cc57542298fe2212a071c2ef0c8a038c42141f7819a20ca0cdc1d1107e04ce31387b70eea1eb44db87b50f1a1e943d7877d0336208c40e8bf1128a2054410881f103604cc2808b1d0a9e23f45b28373087e07ec5f68c410d9e01cc356419b84ee189c3d7896b0efa19840cd8891117608a457c89bf15ee1c520cdc6270f6a1e343d287af0efa092c41c86270f6e1dd43da878d0f5e1df450985750ae60d1c0c9889f11360c0c4318a43032a2d9420586cf0b5a0dd20c9cc1f0256189c3d7877d0ad215cc2ba8a1304ee1eb44db879312d610f421f819b15f2241c36780730e061d2c59a81930b7207da125c88b11122184446888f049615a451d8c1f17ea16d40958350829314b40a44281920e307a0f8c8af115620744c0880082ab189c6af87af0f5a1edc3be89b70eea088c25d8b07050207c40aa828683e322041c981f082ab15a40aa42878c4e1ebc3be8289146e0a1c40b42899102281445e42878c4e1ebc4b5815517462882140c3a7112507de2a881f709c509f6444889310ea2b0444742238446222a08fc6270f5a26dc07440cd823e11fc0668db284df01446d9426d806600dc54184d3023109ae0738263841611ca12fc2e90cf10976178867c84630bbc33e422b806a0f0c63f42218632204210bc21d0479077e28f84cb03bd082e1fe833b0381081e1338ab684070bbc50142018bd600e20fbc3eb066507ce0938a21107107861e584ba822714b40b1811309ae144a0e9c37b0681033602880cd08fe254a0e6c0b508e5071e26681de819b179c1e1894b0199036e20885b5146e10345ae8a43121e130436881d306da036c47841c5841605040c741bb90fa22b451b88c68367082c0c781cb0c31011e2f084d3008e0f141c58be31332079c4b8860d0abd011e2698047159607a44b8417984120c940bc81ce8333234445f880b10de342c413401189da00420cac5691399061626a8231007105be5c2862281031354040416581fe29720aac8bf10f628dc45541518c9e0f1c0e0802918f105260b18516823f11fc459411d84320a0415981bd051d03662f58062819f003426a8622819b12bc2f383c3089e11cc26c89128193184c179899918c90286179867301ce11cc06781c0813716d441d4099895e267a03ec68b09622fe2036c3c518fd011e2f28564803b000400e804709620bc425f8ba71506047c33f8c5f000b02dc1788033000a086455c82730399011e00e80470d0e372c1674047808e0074000868b05d22e9c6778926808f007400080470136123425584af00da14ac28e8529010601f411080b90072026413182ef00a233bc33f8633157208fc03087c1176e0284322818510d50286438880d110a1f2c45a4083801600e41c585ed15c901f600e809b09560214000806d0a5214ac00f851d095e00e41778051001a33bc26a867f0c6218cc61680cd0696376a036c01d013612bc255848d008e0004050806d0012088405c803904c617b4177805119de0e5433f81e71572145c1b5838b0192020c03e40c984ca1e72041c0b90442020c026804f09de26e445040a189ae087c01c893b0bda0592036c01d013612bc000806d0cfe00e41778cee80db011c00e809b0956047404284af000200e42f682ef001a19dc26a851300da30b40b1801f02de03240598a9101422e7c06c411d803a026c25780010072044e2f6800d06f62b0a04dc0470002044c04d8c5f000214740238113170e011c0898001003a03b401c801d000217ac0068231120631d2089c001003a03b400380b9007211cc2f583c3077a240c0e240ed85de) (ReplayFast.packedGroup 6 0x14445e8881069a357a028c0cd008e2964028824880ab087c038800c80a3011c52c80cd00a220cc02a88d7117a22041a689d713a2049c0278bca80ab011c028821900aa00fc02582f1007201b406280070172059c239820b0a2d0316040816e80db03340238833010202f400682570172120c08e804f00d902f626b8161033d0156066846300960bc40238a59007e15340288219056e20cc05e828f00aa2f2c027806d11ae22f4440834d13a101b6062862711a222fc03685690d5d03163d7877d107a0a4c41c40bd843202cc05c810b1a5a06040c1823d182a010a028c04714b220fc066803f008e296402582d505e220cc05e8473024a278c241827b1abe06b41e3800d00a201b41f2803b11ca189c0aa87af0f7225ac36280c5113a22ec433887b177a124c2dd83490db903161a6887f10be205c5de8280817b0bc405c828300e705bc038c0cd018a0612025c0470cfa17ac086804b00e209a428f84cb185a04640068359020d01c602580470cfa17ac08685b304ee296432880cd007e198410080b7170e11cc38681c10416278c3118331035a01cc038883e80e705244bc4071872214b46af81a7033223943138a2d0f5e1ed43be896b0f4a07c45b58071169a016c01286cf0e721ab41a9812b183e1b62038c9450a89012e023867d0bd616cc33c8a59007e01c413484cb007202dc025847313c60cdc32b865b09ee06f41464071819a357c1248893122a22f2036c883069a22fa028c88b11f222aa01fc047019a00fc0008ca70bda250c481805109a609b46ad851d0d690146066803f000217b4023801d12063592024c0090b4500fe42080511b66011c039883f02da011c01b805100e601c402e85e9025e032401f879f05aa078c0fb81e90cea0334024806d0286195c4af83f5077e0b3405e808b808e006c41b882f011623940ba88e88117189c3db86ef011611543ec821516be1fd4408817585920d744f1408b88920edc0378079001e022c3ec40bd819a17f4393846900f2258a024c5e90f3e07a4064805d006600dc26d8d2f199a159c05e8acf11ca20bc31487af132a1df44088839052a2ed4024416d80a220b20a4c2cd07ea051c65083ac828717a433e86750cae356a036c03300da0032097c04700e217a465384d303d21214666411f90be294443340ed902e294440f40839096213c4288a51109101ce52c808280e320f40d5805180e604bc0fb804700e203b4041811f05de0144019803711ca20dc31587af0f6a1edc4b587a50f1a1dd401f879f021a16cc0f581e502922504134800d0b46278c0d682b90b4e073c0a1854b020e0d0c218881100b605b441f882f179220c20b6c8071012036c3fd414985de1e7c2d98037008e014408680ed006613fc1b5807f02e900fe01f8834825f011c076883a807f04bc01f8db2826b189c3d7896b17761b3c0dc81b5144104be01f807389de014441e403f80e604bc0238083007e083402e882e825f011c0398083007e20bc08fc2ef02231a1433c40f18c4e1ed43d287af12d61df460f85690ae60444301816d036207fc359871715f21c0409a40ad8c4e1ebc4b5877d118a22e441081490325020e2ef8013010500fe01f80ad019313342c880f113c500fe41f81d1019a10e403981f7007e011c00d8109015a17a441b883b0c4e1ebc4b587b90d8a1ed43a382fd0066047c249848f105a20e457b8713106219f416a811b048a095467b87f50032032208fc1d1019a10e403981f70212011c41b86270f5a26dc3d7896b0f6e1dd43da87a50efa006c21e8b6506d60dcc41c8c8d15ee1efc4788bed0da215ec27187250c0e0d0c3fa84091945046e08d88f0815b20f40d5803f807e2102038c219056e047a01fc12f05de011c11881eb072a250452d85b303ee014413b807303a2189c3d787b50f7225ac3d2878d034201c42a781e711622094249848f0a0226cc57c86d509fe220437a843b023202b401f8b111011079e31387b50f4a1e342a787ad136e137c0e889b312ba20dc0f0c4930d761ce437e8a4e80e3074446288ad118e2084249848f15f201c443e8119100a289c584856f15d501c620680708343014441e883f0872189c3db877500e6014417787b5106e2d94023812f046216cc0f5839512821e940e88d8302321fd45138b090ade1efc575412f83ee0bbc02882fd00e603340e881a103d6296c09781bb8c4e1ed43c687af0efa25ac3d689b70292257441b883f0926189c3d7896b0efa23c441c89c11021052646288b90ae605220d0c2ef0337011c33e4149918a22b445c88210926123c2ba8af90db904be21c81d1025e0e440cd40838d02020c0f189e70c2d051e1fa8d0e823f080c4f141198a72051a041c5df0d0219ea039cbf7105e17b40238ca703da00cc076811903ee296441b807301062102071c7af0f7225ac3628af70235020e2478493006e10e42f681ed01c60b545fb81d1010620fc416883911e2189c3d787b912d61b1457b811b048a239467b821d00c2249411f8c3d1079046e5de811397da1b4414b8300810700dc21c85ed03da038c16a81d10066003404181130c4e1ebc3dc896b0d8a20b441c87a711e22bdc5dd82970da1046600484d502321462039c1f70872011c65381ed14b217b40768037023600240718841107e189c3d689b7087a0dac5f180731079046e65381ed0bda)))) (q (q (ReplayFast.packedGroup 6 0x16cc0028039019a005c0a881c112c6112406f80b5015e0e042868d0508d22b34035839d008a094a00fc84f10aa215c42880c71091005e0fb803f001e1e7c0238bd50be619e434285b3000a00e406b80cd070e238c4bd844514ea01bc03d846919ee35744f181df0f6a1edc0d687a50dde0b6c427885510ae211c3ed885101f2015c0254005801e00fc02380cd1ac21e7c33c8017003e17cc3478039016e001400581c0803f011c01f8d61019a00bc01c80b70382002c13982f6802f011c01f800f0f3e2f542f98039016e19e432b810d170e11cc53a89e30cb60a340de84f70322082c4bd807b00de0ee4066870d0b6602b46ae81f70f5e1edc3c986ef106e374c1d185510ad20ea44a2400f9082003c00b8db2801f011c00f8017001e179c02e8062801f20d400f8047002e033400785e1003600c46de84cd0b2211ac27888e5068618ac3d7896b15dd00c600f805d003e011c165800f0bc200fc00b81f70c4e1eb44db87b50f1a006c2d9882f106e20ec41f882d007220e402889b30a02035c418815309fe0dac01882d70f0e05643fa803d048a01c467b403d8f721b142bd87af12d62bdc3da878d0a9e1eb44db805101c62ef43948053085900c6023801f006220dc31387af12d620e457b80d7107e1ee436288f10dbe1b6c3828135018a095401e40c5819a1fd40ae8149021e01d60e6800c807b07f44b283090af603dc3684031967e055a007c017003e00fc023819b1b4e07dc018801b071e003c266832a801f005c023801b003e017401f82f3174211cc06b82d50596033431387af0f6a1eb43dc896b0d821d1c4db86c5105e20dc41d883f105a20e4028871315ee20c40a4814711d21fd4007811b03fa05640b94031802e007c01f84d300621644195801108f900c600f84d303ee011c0cd805d007e005c1798da705aa0b2c4178837107e20b441c86270f5e1eb43dc896b136e1b1457b80310a2614441b5843d091e00f447288e902c2293201ec0d7177a2fb44c78074806307dc00f80470596005c0cd82d500ba00fc1798da7107e20e431387b90d8a1ebc4b5882d106e20bc06b803d071600c429688e8807b011c00f805d007e005c17984d31b4e0b545f1803d003e005c41684d3008e0174165860b00eb36e4408403d81c20334296817b02c205f42318525149a0902018c6270f5a26dc1b5838b087a1104296848f0fea038c10a86eb00ea00f45164017802e007c02380310bce0f0c538824d08e6188405c85d2806324ec01840c1807e00e205ec437091500c600b8031003d02362f3808d0ce9005e00b801e811b0f0c4f18657033a158200bc03f008e02f42f38015927600e400b80b7150a0234006865b04c2005205ec047007e097433e867500720f0c23986570fc901b655988ee805f19f433c85d70d55007e459802f003e27a441f401f819a007c023802f1b7a02b408482fd00da20f431387b50f1a17e42da890f1066056c41c878701e101b60368852815b1a1412f409b8182285a038c019038501b632688c4805f210441e81ab005e152441f402f805e20f2028c37300e100be0d5883500a2007c04d882f056e086447580cd0c5e1ebc3da878d0f5a26dc41988370f721b143d2896b09be089413b86510cc220ec2da89b30a9e25740648bbd017a00bc30f806d015902f631787af12d61ee43628bbd0f6a1e943db877503c212f407a80c48137014400f882f0bf20adc10c809b11ce056c0f9409b8c4e1ebc3da878d0f4a1df42fc8225107616d4487815b1072287c3c38a270c0631040fd86fe80a320bc00f88e5008e18ac3da878d0f5a01440fb8837136e137c3d28277007e198405e83e501360324408862b0f5e25ac3dc86c5177a1ed43d283e50f1a20ec2a780fd015a15b42b78b330e5103f631587b70eea1efa064c83b11fe153c48781d903c210fc06e82e2818b23c4056856d15f902b63018601177e2fb204dc01f01350146066801f106620bc06688e5106e194401f8047017a0f9402880ad1072239431587b50f4a1ebc3be85f90ad22dec30181f9037604ca056c1dd0b6a02b2028c8390c561ee436287af12d62ef43be8277183e15cc0288b6d005e124c0c98732817b17e42f9825d0071007e01f8047003e1a1433c899f032d0206060811280e3123c21e401f803e0832028c62b0f721b1460f8b6d0f5e1df42b987ad136e1ed43d2896b177a012c36885bb07e223c2025c569032a2f5c301401f808e296401f80cd00960b5417880510c5a132c337803919d60f940228c2d108220fc2318271106620bc41e8b790f721b143d7896b11ca09dc328801f103a205c3f98bbd00e2075a00fc8e516f21ee436287b50f4a1ebc4b5801f010200bc2dd81f90c06181418380c10ada15bc0798c150da21be405e841101f21f7205eca0701f902064728b790f721b1400f88370fea07f410a8b0d060e030414f80f301ea305447887dd0da215b40eb40458a420112028c04b05e200fc100804714b2014441f4071961a01b62b6856f0551014642088390102011c52c804b05e20144036893b107a0dfc15b82190c4e1ebc3be8c1f1426049c1a18bcb047609d40308070810303344198839107a239431387af12d6307c5fa8ba3102101c632e8cd9066901b601f8047019a14b401c808106fe02f40a4861480a3012c178803f040203340238a591066) (q (ReplayFast.packedGroup 6 0x28bc00684dd002e2a9c6718618808b04e40a2812708aa024422e846100de0114006804906aa011c011404982720114006845501220064160808501d605940bf802f07a1011e00c853f083e00bc1d84045828a049c22a809108ba11840378267003208744ee80230a7e107c01780448047008c03488df0c4e1ebc3d6877d136e10fc62d8b47062a34f2022c3df076100fe22a80e5027205040a284610122024c22c845d04ce006415e8033007a083c0a3803f07620d0c1b38009010a00d407585f706521a8c6af870d0cae048a01fc45508ba109c01a8085043a146a01ec2ff006700dc0198205031a2664192403b84ce00643d983b5076604041ec8031857a3254016402f84ce0064017807906fa0de403d800d13aa00e2017c267003200bc0c688ef022e00860b4803700660082017c36b00de00c418e832304b62564017821d04322b14006833b0c9d00c603782670032288c017821d0436062c042823301d603fc194402f84ce277446f8a290047292c4544021871e0024042401f84ce00642968c93003e003426a837b0a2214540f7802104ce006410c83d1057a090c0a08177005a040404f832501d60bea010c267003214b464980cf003f099c10e89dd047a23841558ac8802f01dc07f8a8c80270dec1e840118996147c278400f908a000600980010942005c63880130022003c39040178026005c0008691006e007c01a82f317a1007e1e185e7000212844a5829d08e6240448940178026000434187211b6500466d88010802720f432280119086003e23c8000800b03fc0114001819a001400e8db3019a001400080470cfe240c33c85e10022004c00b800e802714742658b49090623dc4e3400f808e001433f86790022039c03e800f019a000448185e10b66267c52c801d007e1a94050847313c624b41fa82c70cbe159c00986c3199d004e114801f02d6367c00984650c7214ac41c864d037d004e1328243009e10b43ac87a50c9a1fb2008c0cd000a0004023867f133e0302007c0cd000a000402389030bc219fc33c826b129900164208047000a003c00985d5002203340108031130a133411580b101790086023800f000a004c2ea8675005e1a3c3cf8011019a00c41e182730b6232ca009c011000a011c01d80130bce09fc53840138076004c0078005006a011c008802105d2104c03f879f0bba2e2c6924021801e011c01d8011000a00843cf86790bba1aaa010c047014609a41e0802080270044002800f007e011c066837d08060ff41c4838307ee1e7c538847305d2004c13989f3016600842ce84f90c3204ec108403b8022001400780cd0062179c1e1898517a21fe44a580b301720a140068aa7121900c600888b2804300fc02380cd001a09cc0d4825701aa10ba008c0211b7a00140078047005e0ad4008402f8baa154a008c0211b7a00140078047006a0334134803d12c611140378011009211540208b89005d00460078047000a008401e844512c600fc13480311b7a24dc066803b012a025c03c8941001a30b41e089e311ea23940d780a3035a0d0c008862b0b660dc43d7896b106e20cc218883f11ca18ac3db87750f6a1e343d280451022016c41e80db10610116434887d1792201201ec40307fa028c3cf4031871217ac6884021800a003c023803f004226145e8808d00ba2e82010c021000a003c0238937006a00fc01885d50d1a310c3cf40318042001401a800f008e00c423a803b819a11a40964031800a003c01884550b0500c60238005126e008406681b68043003c02380050712258c03780990d0a033401a803f01b200845c48cc1005f35743db89e309061bbc08e804a80430e242228963006a01e422a805500e500561a18430800b001401f8039002a1fbc6d94015800a011c01f800f00720054017801b007a369c07589630892278c1c6839b038e003c01f8039007a00bc075896306d600842d980308043003c023803f007200f40758005002a369c0178963071a00ec1768d5d0f6a1e341b5802109fe0142010c047000a0b2c41f800f008e00fc01c803d01d6112400280151b4e00bc4b1838d00760bb40668d5d01ae0b2c67b89e30b322c9c00681f701ce198421c82d506d606b40228db9105a01443da878d0a0620dc0ed84730ab61ee4362839b073e120c2df808b11e207d441788390fb200840404051805e20ea022ccf71aba1edc3dc86c50eea1ebc4ca80bb0fce00c411c85bf0b8220b435d876b093612ec2ff809b15d60a6c40a403d800a011c066800f0f3e017401f801500720114471897b078a01bc03d803d1aba1edc377804b829620ca022c02f001e1e7c2d9836b006100f66dc8acf0aae01d201dc07b177100c64b3883a805f011c01f800f000a0054165803901ae033454185e109a626ec16a8da705da03ac4b189e3090a120c32b812106d60e0466683631b721384006819111ca00ec31587af0f6a1edc3dc896b132a1bc43a387750d8a20cc0178045006200f40258881125e22f2025c62b0f5e26543da87470f4a1bc44b581ad01da0a5414d8279015610ac37a8b6b0d710116432811f10d900f6018883f01da0a5414d898f04f207e42ff80ab09761bd41f986d4806322ac4978878805f020c42b4005808e003c01f8039002e0014459401781d6039c1318962800b00fc007879f008e2f542f986790d0a) (ReplayFast.packedGroup 6 0x1aa01bc32f0652078c109403380f22e1a018c0011351002e41b800b1069001e000800680531294014402b808608f2014c4a70071008e10c828e80431df44b589ec803f0694507401b8112027200bc17f065d004e34c82c50651003622e8019001900461338986801f25dc2728935045e030c0dc82a6801b108429f83b480171244007400788fe26a2002c9c91389000e00c82670096000c107852711de058401c80ff000e001401381cb037a07240bc832f014e1a5c35084590915001600c8003041e099c29388ef02c2001c07f802d029e002c3a6837b06b20ec40068005065e03ac068809e801b183c008400b84ce017c00b4007805200ac20f814f06be167408a83b08007099c00c80070082000c296804b192600f4016800b041e149c477800d007203fc04f806100460dec3a6400d883e01242ec83e10c31002e00d84590016010401e802d000e000c00c82670a5a012c22e800d043a018400b8039007e2a341bf8049028e0f84009818d00420aac5a0801f0ac2359200fc019000614b4133804b001a018400b8039008a049c01f801b08c2002c2f585e3003e349c0a689df183e20fa010c267001a018410b4013863608f2006c041007a00b40018267003214b464980210f36000c13380190a5a324c006801b0032000c296845908ba25bc0a384d503a5002e020803d005a000c13380190a5a324c02583db00660184006837b06aa0ec2001c01b08c2004c018804100361164133801900060824102802d00660184005800d07b628bc3118235031500ce160800704ce00644ee8a8d04b6087407f8036800700c400d845908ba099c00c88ef0272000a018c03b009e099c003801b08c2117422a8a8d01e600c446e88b50c4e00043db8d3f165900c601d804f006208740038001009a02e4564403180361184009800704ce00ec0278a8d01fe01040188019008a04e4019818d040a00de0068355006e00e2019c00704ce00ec0278a8d01fe01040188019001a0d540198999006f0ddc02340338036118422e800704ce00ec0278a8d01fe01140bb8051006601040188327005e1a8c0f7841f07c61862019c01b08aa1174017803703de07b4019867c80a300ec027804502ee001c1338a8d01fe006c22a845d061a0c7c017803703de00cc33d89a8808b001c1338a8d04860c6c4774041800e099c0328101151900ee00d845908c2000409488df13fa189a017c267003201b40c6402384ce00640e2802d0032107c1d8802186aa003200dc00704ce006405289e10042081c033806101fe008c017803b0082006c0288001010e004c0224051805e001c10380ff0032099c296804b007101165cd83b3048e0f640e2802c8037001c00c8267014a0184011820701fe00bc01d80410036019c01089e1001a0dec0008087002631dc5cd40419192111a017c02f0032099c00380a500ce00844f08001010e004c0208209005a10541ef83b6808300bc003801913c2099c05280670002021c0098061004206344778117001a05140a0837703120f44016402f80420064296837f076a10540168141041223ba011c019005e008c576402f800e081c07f801904ce029403089e1006600ec4648019000e081c07f89e1005d00ee09c815f007100be22580328037001c10380ff0032099c052806100ce00844f0800b001a006c01d802f005a00f60a0820911de008e296802280770de41bb8033800212da00dc01904ce001c052806100ce0084005800d13c2006c1bd80038002021c4f180030282062a00dc01904ce001c052806100ce0084005800d005e00b40a086e5041223bc296801a805f0d541ed83ae800f00bc00380238a82004a010c26700ca04043d940138002000a005c13904360b046964007805e004c1338019000e00d403d80ff12b6311c010800b18d900860098267000e03fc3d9806500f600bc00c80351736062c0a083db0059001e017801300de099c00c80330f6600ec022810512d2008401c837d15da100c0428007043a27740c58169024e06341078323062619ec0114021802600ec017826700320814477818d0272008403c88c8806700bc00982670032019c0308065011e00f4020803307660de4042403d801604e409f89d3007202141be8c6a806701041aa82bd005a082401e402f8026099c00c852d1926012c017803906fe00ec1da83b300ce018402083fb06b206244ce8084805f14b413380191926004c03b80eb01fe00343d9837b00ca0ed41d983d9057a0e5c016401384ce0064017852d1926014401a803300260af2028c01904ce00bc296804b00020244049845508b21174230803906fe014415e8053048605dc28a86210a35014e15e852d009600e41bf803f010a002410e89dd06ce0cbc1d884190d450146017852d00320f7c024404b82c608140c6401380ee00345c3801280670244017852d04ce00646498093048600cc01c807701d600345c3832506f605dc28a404986fe011e20a83b0807f346c1af896e805f0004133809108aa1174230806f005e090c16082ab007d011629c895a807f01a446f86270f5a26dc5648c5a805f099c037846108ba024422a80470092049c0a2804500460af44ee821d010a03ac0b2817f005e00fa024c6211a26277409381450045011e049809104ce0064107853f0be223bc08b8145007a0af415f8045083e))) (q (ReplayFast.packedGroup 5 0xdac01c8205031a1414313400b803a0884004800b001a03cc41b87b10c4d003600e8003107e08840048001108a001c17e8011107616f4006883500160152006c0011352003400e8221007e0064003824508aa081c054847f1892015a008c01d0442002401f801b0c4e1eb44db801106d6010a008c01d044200fc00d852d0006002400c82450022116460a8035048d0046000801d0442002401f801b106e211431387ad136e20d42968019048a20cc0318b47076201bc1a18b0315190036242803080070074110803f001a091400380030b3600c2001c04b002214fc0208019041e063c08b803d0c321a5c20c841f1086000c01688fb02020c941578db0801b001c01f801d04420044122853f00820064107818f022e20e46188cdb151e0ce40064011808214fc10781ef005e1764001400d801a010400c820f0a7e063c08b81270366106400188fb003a210c5108ae9135636c2006c0410032083c29f818f022e17e417e8b5313b60cbc02288fb01fe251a004c03f003200740038245020a117400680110152002420e8013002e2114348805d065208240688ced05a1005e330803f000e00740088245001a002420e801313510046110845d15320884003805f00523292004c45d048a00fc00c8007020a02a44f080eb0022002401f8007048a107420b8039193a08144228999031a061c0198d6b0d32005a004c45d00320ed41d780d3086a14e400489f0802300fc00c845d048a001c08289e101d630541be84430072266464e8205108a06341d08d6b0d321322006c221007e001c00886d3001a013c0204021844220d422a803f00320e4440882450c4e1ebc3da87b70efa25ac3c68775137e019c03284c108120fa4207806900b6089c0108025126a17ec39f834706ea13fa034c431068600041d789a31089019631387af12d60884122806480cf12f4032c0f3122d018e20486bf00022f844224061819604f448f40118442004401f405f807e1a44175820500bb09145d88220804f009c15040058a720012001c52d0005012e29c89c8800f001c476403f800e012a01bc0070d5100760038840802f005c01b40138d320b140098327020600fa003c0070039015e0048996803b007402340558c4e167c3da87ad0c961e343e889b712ba268433581d901ba0b82029c24f026225ca028c2191781013e0778c8e809b1b5c3cc858680972bc4420404988f220da023c82d00022cf200dc52d0702115400d40458a7e3042021c00b01d1010610782670be100fe104802c807b14cc608403383922e3200dc44b088a01ec019801a8023041435080108077104450c86071842075436d40098012) (q (ReplayFast.packedGroup 4 0x674495400d8b16002c15d89e308e606743c04007803a11e401b8007001a2112003c82f139e20e40088049163220fc6078479006e211465786270f6e1dd43d7877d1322001c335817116ca204416f82dd137e2baa003c6270f6a1e9458e80070cce125c24a86270f721b143da87a50f5e25ac4088af917da2062008c83f1632189c3d787b70f721dd436288390efa21142e285c3009200440038811137e198c3328c3918ae26ba008cc0f08f200dc657400d8c5a361a005c00b016e338a005c0b30b961144489400987ce2ad4002c19d1a4210cc11b400380620014001883f000e0bf45a9859b13c9000e0018831003a002c41b8a37000a001c17e8811003a094400188310012002c41b8001108a190c42186270f5a1f44324883d0f6e1dd43da87a50f5e25ac20884df007e11fc419848509061304006802d017e00542c6400d892e264c3248411098203ec37d86f70b8a00ec6c6804d079e293a005c007000a121c0184009800a001c01884870062000c418801d000e20dc51b82d5091a199c0888844800b20e400e86270f5e25ac0018831006211fc4978832800700044d4847f000e0074110800d0202002441b8001108a002c01f801b1076000c41f80ff0b7a001441c8439004220ca002c22108aa00fc00c8007048a14e40028b8318ba) (ReplayFast.packedGroup 3 0x31003a00044228ad7167a001c001859113c6120c41684cd000a0f0c0134003808e2b5c41c800b0012003c0068002801f002413b800b000e0bf432886290f5e1df44ca800d0fea2044098800e801b001c15889830dca165c3668051004610cc03083e71569002e6c48ad708fe0034005847f107220cc40887d90fea0164029400d800e0ac410c8caf090a120c016819d1546008c188802a80172b5c6c38009800e0ac424284830b2e00b40ce8209026e0022003c0011b12120c60780070b16002c15d801f001a00444c681a307ce356a008c2bb051a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h64 h91 h105 h110 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u109 := (R (R (R Z4068 u27 27) u45 45) u91 91)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4040,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1191,(R u71 Z2002 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z4109,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1465,(R u110 (R u109 Z2362 109) 110),Z3292⟩,⟨Z777,(R Z1609 u64 64),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3489⟩,⟨Z992,Z1780,Z2770,Z3780⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4057,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u121 Z1261 121),Z2054,(R u121 Z2943 121)⟩,⟨⟨Z575,Z4127,Z575,Z575⟩,Z1493,(R u109 Z2411 109),Z3310⟩,⟨(R u65 Z835 65),Z1632,Z2677,Z3569⟩,⟨Z1043,Z1831,Z2793,Z3827⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4074 u27 27) u91 91),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1320 u122 122),(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3104 u122 122)⟩,⟨⟨(R u6 Z647 6),Z4151,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1520,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3335⟩,⟨Z882,(R Z1687 u105 105),Z2693,Z3652⟩,⟨(R u70 Z1093 70),(R u109 Z1889 109),Z2813,Z3868⟩⟩,⟨⟨⟨Z450,Z4091,Z450,Z450⟩,Z1415,Z2269,Z3211⟩,⟨⟨(R u71 Z720 71),Z4167,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1555 u27 27),Z2560,Z3386⟩,⟨Z928,Z1733,(R Z2750 u125 125),Z3718⟩,⟨(R u71 Z1142 71),(R u70 Z1950 70),Z2843,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1200,Z2011,Z2890⟩,⟨⟨(R Z550 u44 44),Z4113,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1476 u125 125),(R u110 Z2371 110),Z3296⟩,⟨(R Z787 u72 72),(R Z1613 u64 64),Z2626,Z3509⟩,⟨Z999,Z1789,Z2780,Z3786⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4061,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1286,(R Z2063 u72 72),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z579,Z4131,Z579,Z579⟩,Z1506,(R u109 Z2419 109),Z3315⟩,⟨Z849,Z1636,Z2681,Z3610⟩,⟨(R Z1053 u69 69),Z1839,Z2800,Z3831⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4078,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1387,(R (R Z2219 u105 105) u123 123),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u70 Z667 70),Z4155,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1526,Z2486,Z3351⟩,⟨(R Z892 u66 66),Z1704,Z2697,Z3658⟩,⟨(R u70 Z1100 70),(R u6 Z1912 6),Z2819,Z3876⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4096,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1419,Z2275,Z3231⟩,⟨(R u71 Z727 71),Z1564,(R (R Z2567 u52 52) u58 58),Z3415⟩,⟨(R (R Z950 u67 67) u91 91),(R Z1745 u66 66),Z2754,Z3756⟩,⟨(R u71 Z1150 71),(R u7 Z1967 7),Z2847,Z4027⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z4048 u27 27) u91 91),Z161,Z161⟩,(R Z1210 u72 72),Z2028,Z2902⟩,⟨⟨Z557,Z4118,Z557,Z557⟩,(R Z1480 u125 125),Z2388,Z3300⟩,⟨(R u1 Z795 1),Z1620,(R Z2641 u123 123),Z3517⟩,⟨Z1004,Z1799,Z2784,Z3792⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4065 u27 27) u91 91),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1295 u58 58),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3095⟩,⟨⟨(R u109 Z613 109),Z4143,(R u109 Z613 109),(R u109 Z613 109)⟩,Z1511,(R u109 Z2424 109),Z3319⟩,⟨Z860,Z1640,Z2685,Z3619⟩,⟨(R u6 Z1069 6),Z1848,Z2805,Z3860⟩⟩,⟨⟨⟨Z425,Z4083,Z425,Z425⟩,Z1391,Z2255,Z3158⟩,⟨⟨(R u70 Z676 70),Z4159,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1532,(R u121 Z2523 121),Z3373⟩,⟨(R Z897 u66 66),(R Z1715 u2 2),(R Z2723 u49 49),Z3696⟩,⟨Z1110,(R u70 Z1935 70),Z2834,Z3880⟩⟩,⟨⟨⟨Z478,Z4100,Z478,Z478⟩,(R Z1423 u91 91),(R u109 Z2317 109),Z3247⟩,⟨Z735,Z1576,(R Z2588 u122 122),Z3439⟩,⟨(R Z973 u52 52),Z1760,Z2758,Z3760⟩,⟨(R u71 Z1156 71),(R u7 Z1977 7),Z2854,Z4031⟩⟩⟩,⟨⟨⟨⟨Z187,Z4052,Z187,Z187⟩,(R u121 Z1249 121),Z2043,Z2908⟩,⟨⟨Z568,Z4122,Z568,Z568⟩,Z1485,Z2401,Z3306⟩,⟨(R u65 Z824 65),Z1626,(R Z2646 u123 123),Z3563⟩,⟨Z1035,(R (R Z1825 u44 44) u52 52),Z2788,Z3816⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4070 u27 27) u91 91),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1312,Z2170,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u109 Z625 109),Z4147,(R u109 Z625 109),(R u109 Z625 109)⟩,Z1516,Z2444,Z3327⟩,⟨Z873,(R u65 Z1676 65),Z2689,Z3641⟩,⟨(R u6 Z1077 6),Z1852,Z2809,Z3864⟩⟩,⟨⟨⟨Z437,Z4087,Z437,Z437⟩,Z1395,Z2264,Z3199⟩,⟨⟨(R u7 Z691 7),Z4163,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1537,(R u121 Z2531 121),Z3380⟩,⟨Z905,Z1722,Z2742,Z3712⟩,⟨(R u7 Z1127 7),(R u70 Z1944 70),Z2838,(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨⟨Z504,Z4105,Z504,Z504⟩,(R Z1449 u25 25),(R u110 (R u109 Z2358 109) 110),(R (R Z3260 u123 123) u125 125)⟩,⟨Z758,(R Z1585 u91 91),(R Z2593 u122 122),Z3470⟩,⟨Z979,Z1774,Z2765,Z3764⟩,⟨Z1172,(R u71 Z1993 71),Z2859,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4041,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1193,(R u71 Z2003 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z4110,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1466,(R u110 (R u109 Z2363 109) 110),Z3293⟩,⟨Z781,(R Z1610 u64 64),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3498⟩,⟨Z993,Z1783,Z2776,Z3782⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4058,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1263 u91 91),(R Z2059 u72 72),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z576,Z4128,Z576,Z576⟩,Z1494,(R u109 Z2412 109),Z3311⟩,⟨(R u65 Z837 65),Z1633,Z2678,Z3570⟩,⟨Z1045,Z1833,Z2794,Z3828⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4075 u27 27) u91 91),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1321 u122 122),Z2214,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u6 Z650 6),Z4152,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1522,Z2466,Z3337⟩,⟨Z884,Z1693,Z2694,Z3653⟩,⟨(R u70 Z1095 70),(R u109 Z1892 109),Z2814,Z3870⟩⟩,⟨⟨⟨Z457,Z4092,Z457,Z457⟩,Z1416,Z2270,(R u61 Z3225 61)⟩,⟨(R u71 Z721 71),(R Z1560 u27 27),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3388⟩,⟨Z931,(R Z1741 u66 66),(R Z2751 u125 125),Z3719⟩,⟨(R u71 Z1144 71),(R u110 (R u70 Z1951 70) 110),Z2844,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4045,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1202,Z2019,Z2892⟩,⟨⟨(R Z552 u44 44),Z4115,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1477 u125 125),(R u110 Z2381 110),Z3297⟩,⟨(R Z789 u72 72),Z1615,Z2630,Z3510⟩,⟨Z1001,(R Z1794 u67 67),Z2781,Z3787⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4062,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1291 u25 25) u58 58),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4140,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1508,(R u109 Z2420 109),Z3316⟩,⟨Z854,Z1637,Z2682,Z3613⟩,⟨(R Z1056 u69 69),Z1841,Z2801,Z3854⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4079,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1388,(R (R Z2220 u105 105) u123 123),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4156,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1529,(R u121 Z2516 121),Z3352⟩,⟨(R Z894 u66 66),Z1705,Z2698,Z3661⟩,⟨(R u70 Z1102 70),(R u6 Z1918 6),Z2823,Z3877⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4097,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1420,(R u110 (R u109 Z2304 109) 110),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z729 71),Z1569,Z2570,Z3424⟩,⟨Z951,Z1746,Z2755,Z3757⟩,⟨(R u71 Z1152 71),(R u7 Z1971 7),Z2849,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4049,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1212 u72 72),(R Z2034 u8 8),Z2903⟩,⟨⟨Z560,Z4119,Z560,Z560⟩,Z1481,Z2389,Z3301⟩,⟨(R u1 Z804 1),Z1621,(R Z2642 u123 123),Z3519⟩,⟨(R Z1025 u5 5),Z1800,Z2785,Z3803⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4066 u27 27) u91 91),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1300,(R u110 Z2154 110),Z3096⟩,⟨⟨(R u109 Z616 109),Z4144,(R u109 Z616 109),(R u109 Z616 109)⟩,Z1512,Z2425,Z3320⟩,⟨Z863,(R u1 Z1647 1),Z2686,Z3620⟩,⟨(R u6 Z1073 6),Z1849,Z2806,Z3861⟩⟩,⟨⟨⟨Z428,Z4084,Z428,Z428⟩,Z1392,Z2257,(R u61 Z3167 61)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4160,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1533,(R u121 Z2525 121),Z3375⟩,⟨Z898,(R Z1716 u2 2),Z2732,Z3707⟩,⟨(R u7 Z1116 7),(R u70 Z1938 70),Z2835,Z3881⟩⟩,⟨⟨⟨Z487,Z4101,Z487,Z487⟩,(R Z1425 u91 91),(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3257⟩,⟨Z739,(R Z1581 u91 91),(R Z2589 u122 122),Z3445⟩,⟨(R Z976 u52 52),Z1763,Z2759,Z3761⟩,⟨Z1158,(R u7 Z1978 7),Z2855,Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4053,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u121 Z1251 121),Z2045,Z2909⟩,⟨⟨Z569,Z4124,Z569,Z569⟩,Z1487,(R Z2408 u45 45),Z3307⟩,⟨(R u65 Z828 65),Z1627,Z2674,Z3564⟩,⟨Z1037,Z1827,Z2790,Z3817⟩⟩,⟨⟨⟨Z368,(R (R Z4071 u27 27) u91 91),Z368,Z368⟩,(R Z1317 u122 122),Z2188,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z627 u69 69),Z4148,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1517,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3328⟩,⟨Z875,(R u65 Z1679 65),Z2690,Z3642⟩,⟨(R u70 Z1086 70),(R (R Z1874 u5 5) u45 45),Z2810,Z3865⟩⟩,⟨⟨⟨Z440,Z4088,Z440,Z440⟩,Z1412,Z2266,(R u110 Z3200 110)⟩,⟨⟨(R u7 Z695 7),Z4164,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1538,(R u121 Z2532 121),Z3382⟩,⟨Z911,Z1725,Z2745,Z3713⟩,⟨(R u7 Z1129 7),(R u110 (R u70 Z1946 70) 110),Z2839,Z4018⟩⟩,⟨⟨⟨Z507,Z4106,Z507,Z507⟩,Z1455,(R u110 (R u109 Z2359 109) 110),(R Z3261 u125 125)⟩,⟨(R Z760 u8 8),(R Z1586 u91 91),Z2594,Z3472⟩,⟨Z986,Z1775,Z2766,Z3775⟩,⟨Z1178,(R u71 Z1994 71),Z2862,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4042,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1194,(R u71 Z2004 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4111,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1468,(R u110 (R u109 Z2365 109) 110),Z3294⟩,⟨Z784,(R Z1611 u64 64),(R (R Z2619 u52 52) u59 59),Z3501⟩,⟨Z997,Z1784,Z2777,Z3783⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4059,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1269,(R Z2060 u72 72),Z3052⟩,⟨⟨Z577,Z4129,Z577,Z577⟩,Z1496,Z2416,Z3313⟩,⟨Z840,Z1634,Z2679,Z3591⟩,⟨Z1048,Z1836,Z2796,Z3829⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4076 u27 27) u91 91),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1375,(R (R Z2217 u105 105) u123 123),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u70 Z661 70),Z4153,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1523,Z2469,Z3339⟩,⟨Z886,Z1695,Z2695,Z3654⟩,⟨(R u70 Z1097 70),(R u109 Z1895 109),Z2815,Z3874⟩⟩,⟨⟨⟨Z459,Z4094,Z459,Z459⟩,Z1417,Z2271,(R u61 Z3226 61)⟩,⟨(R u71 Z723 71),Z1562,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3390⟩,⟨Z937,(R Z1742 u66 66),(R Z2752 u125 125),Z3721⟩,⟨(R u71 Z1146 71),Z1958,Z2845,Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4046,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1204,Z2023,Z2896⟩,⟨⟨(R Z553 u44 44),Z4116,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1478 u125 125),Z2382,Z3298⟩,⟨(R Z791 u72 72),Z1616,Z2632,Z3512⟩,⟨Z1002,(R Z1795 u67 67),Z2782,Z3789⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4063 u27 27) u91 91),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1292 u25 25) u58 58),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z4141,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,Z1509,(R u109 Z2421 109),Z3317⟩,⟨Z856,Z1638,Z2683,Z3615⟩,⟨Z1057,Z1846,Z2802,Z3858⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4080,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1389,(R (R Z2222 u105 105) u123 123),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u70 Z670 70),Z4157,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1530,(R u121 Z2519 121),Z3353⟩,⟨(R Z895 u66 66),Z1707,Z2699,Z3663⟩,⟨(R u70 Z1103 70),(R u6 Z1921 6),Z2824,Z3878⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4098,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1421,(R u110 (R u109 Z2306 109) 110),Z3245⟩,⟨(R u71 Z730 71),Z1570,Z2579,Z3427⟩,⟨Z952,Z1752,Z2756,Z3758⟩,⟨(R u71 Z1153 71),(R u7 Z1973 7),Z2850,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4050,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1213 u72 72),Z2038,Z2904⟩,⟨⟨Z562,Z4120,Z562,Z562⟩,Z1482,Z2390,Z3303⟩,⟨(R (R Z814 u25 25) u49 49),Z1622,(R Z2644 u123 123),Z3524⟩,⟨Z1032,(R (R Z1820 u44 44) u52 52),Z2786,Z3805⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4067 u27 27) u91 91),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1303,(R u110 Z2161 110),Z3097⟩,⟨⟨(R u109 Z619 109),Z4145,(R u109 Z619 109),(R u109 Z619 109)⟩,Z1513,Z2427,Z3321⟩,⟨(R Z866 u2 2),(R u65 Z1670 65),Z2687,Z3632⟩,⟨(R u6 Z1074 6),Z1850,Z2807,Z3862⟩⟩,⟨⟨⟨Z431,Z4085,Z431,Z431⟩,Z1393,Z2258,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4161,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1534,(R u121 Z2528 121),Z3376⟩,⟨Z899,Z1720,Z2736,Z3708⟩,⟨(R u7 Z1120 7),(R u110 (R u70 Z1940 70) 110),Z2836,Z3883⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z4102,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R Z1426 u91 91),(R u110 (R u109 Z2356 109) 110),(R (R Z3258 u123 123) u125 125)⟩,⟨Z749,(R Z1582 u91 91),(R Z2591 u122 122),Z3446⟩,⟨(R Z977 u52 52),(R Z1768 u3 3),Z2760,Z3762⟩,⟨Z1163,(R u71 Z1988 71),Z2856,(R (R Z4033 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4055,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u121 Z1252 121),Z2048,Z2910⟩,⟨⟨Z570,Z4125,Z570,Z570⟩,Z1488,(R u109 Z2409 109),Z3308⟩,⟨(R u65 Z830 65),Z1628,Z2675,Z3566⟩,⟨Z1039,Z1828,Z2791,Z3823⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4072 u27 27) u91 91),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1318 u122 122),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z633,Z4149,Z633,Z633⟩,Z1518,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3331⟩,⟨Z876,(R u65 Z1682 65),Z2691,Z3645⟩,⟨(R u70 Z1089 70),(R u109 Z1880 109),Z2811,Z3866⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4089,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1413,Z2267,(R u110 Z3204 110)⟩,⟨⟨(R u7 Z703 7),Z4165,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1543,Z2537,Z3384⟩,⟨(R (R Z919 u3 3) u27 27),Z1727,(R Z2747 u125 125),Z3715⟩,⟨(R u7 Z1130 7),(R u70 Z1947 70),Z2840,Z4020⟩⟩,⟨⟨⟨Z513,Z4107,Z513,Z513⟩,Z1457,(R u110 (R u109 Z2360 109) 110),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z761 u8 8),Z1587,Z2613,Z3479⟩,⟨Z987,Z1777,Z2767,Z3776⟩,⟨Z1181,(R u71 Z1997 71),Z2863,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4043,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1198,Z2005,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z527,Z4112,Z527,Z527⟩,Z1471,(R u110 Z2369 110),Z3295⟩,⟨(R Z786 u72 72),(R Z1612 u64 64),Z2621,Z3505⟩,⟨Z998,Z1786,Z2778,Z3784⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4060,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1283,(R Z2061 u72 72),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z578,Z4130,Z578,Z578⟩,Z1505,Z2418,Z3314⟩,⟨Z845,Z1635,Z2680,Z3602⟩,⟨(R Z1051 u69 69),Z1837,Z2797,Z3830⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4077,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1386,(R Z2218 u105 105),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u70 Z664 70),Z4154,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1525,Z2470,Z3341⟩,⟨Z889,Z1701,Z2696,Z3656⟩,⟨(R u70 Z1099 70),(R Z1901 u69 69),Z2817,Z3875⟩⟩,⟨⟨⟨Z463,Z4095,Z463,Z463⟩,Z1418,Z2272,(R u61 Z3227 61)⟩,⟨(R u71 Z726 71),Z1563,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3410⟩,⟨(R (R Z945 u67 67) u91 91),(R Z1744 u66 66),Z2753,Z3722⟩,⟨(R u71 Z1148 71),(R u7 Z1965 7),Z2846,Z4026⟩⟩⟩,⟨⟨⟨⟨Z141,Z4047,Z141,Z141⟩,Z1207,Z2025,Z2899⟩,⟨⟨Z554,Z4117,Z554,Z554⟩,(R Z1479 u125 125),Z2387,Z3299⟩,⟨Z792,Z1618,Z2639,Z3515⟩,⟨Z1003,(R Z1798 u67 67),Z2783,Z3791⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4064 u27 27) u91 91),(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1293 u25 25) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u109 Z610 109),Z4142,(R u109 Z610 109),(R u109 Z610 109)⟩,Z1510,(R u109 Z2422 109),Z3318⟩,⟨Z858,Z1639,Z2684,Z3616⟩,⟨(R u6 Z1067 6),Z1847,Z2803,Z3859⟩⟩,⟨⟨⟨Z421,Z4082,Z421,Z421⟩,Z1390,Z2252,(R u61 (R Z3129 u45 45) 61)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4158,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1531,(R u121 Z2522 121),Z3372⟩,⟨(R Z896 u66 66),Z1710,Z2700,Z3670⟩,⟨Z1105,(R u6 Z1924 6),Z2833,Z3879⟩⟩,⟨⟨⟨Z474,Z4099,Z474,Z474⟩,(R Z1422 u91 91),(R u110 (R u109 Z2311 109) 110),Z3246⟩,⟨(R u71 Z732 71),Z1575,Z2583,Z3437⟩,⟨Z954,Z1754,Z2757,Z3759⟩,⟨(R u71 Z1155 71),(R u7 Z1976 7),Z2853,Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4051,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R Z1214 u72 72),Z2042,Z2907⟩,⟨⟨Z563,Z4121,Z563,Z563⟩,Z1483,Z2392,Z3305⟩,⟨(R u65 Z821 65),Z1625,(R Z2645 u123 123),Z3546⟩,⟨Z1034,(R (R Z1823 u44 44) u52 52),Z2787,Z3810⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4069 u27 27) u91 91),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1307,(R (R Z2167 u105 105) u122 122),Z3098⟩,⟨⟨(R u109 Z622 109),Z4146,(R u109 Z622 109),(R u109 Z622 109)⟩,Z1514,Z2433,Z3323⟩,⟨Z872,(R u65 Z1673 65),Z2688,Z3635⟩,⟨(R u6 Z1076 6),Z1851,Z2808,Z3863⟩⟩,⟨⟨⟨Z434,Z4086,Z434,Z434⟩,Z1394,Z2259,(R u110 Z3198 110)⟩,⟨⟨Z686,Z4162,Z686,Z686⟩,Z1536,(R u121 Z2529 121),Z3378⟩,⟨Z902,Z1721,Z2738,Z3710⟩,⟨(R u7 Z1122 7),(R u70 Z1941 70),Z2837,Z4015⟩⟩,⟨⟨⟨Z501,Z4103,Z501,Z501⟩,Z1428,(R u110 (R u109 Z2357 109) 110),(R (R Z3259 u123 123) u125 125)⟩,⟨Z755,(R Z1583 u91 91),(R Z2592 u122 122),Z3469⟩,⟨Z978,Z1773,Z2764,Z3763⟩,⟨Z1170,(R u71 Z1991 71),Z2857,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4056,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u121 Z1260 121),Z2049,Z2911⟩,⟨⟨Z574,Z4126,Z574,Z574⟩,Z1492,(R u109 Z2410 109),Z3309⟩,⟨(R u65 Z832 65),Z1629,Z2676,Z3568⟩,⟨Z1041,Z1830,Z2792,Z3826⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),(R (R Z4073 u27 27) u91 91),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1319 u122 122),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u6 Z644 6),Z4150,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1519,(R (R Z2460 u44 44) u64 64),Z3333⟩,⟨Z880,(R u65 Z1685 65),Z2692,Z3651⟩,⟨(R u70 Z1091 70),(R u109 Z1886 109),Z2812,Z3867⟩⟩,⟨⟨⟨Z448,Z4090,Z448,Z448⟩,Z1414,Z2268,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4166,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1544,Z2541,Z3385⟩,⟨Z925,Z1731,(R Z2748 u125 125),Z3716⟩,⟨(R u71 Z1139 71),(R u110 (R u70 Z1949 70) 110),Z2841,Z4021⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),Z4108,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1460,(R u110 (R u109 Z2361 109) 110),Z3291⟩,⟨Z771,Z1595,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3488⟩,⟨Z990,Z1778,Z2768,Z3778⟩,⟨(R Z1184 u8 8),(R u71 Z2000 71),Z2869,Z4038⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
