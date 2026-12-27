import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 69826438225983) (lf 286739) (lf 286739)) (node (lf 128104447402149) (lf 131951596797976) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117023) (lf 8265118743802991411352)) (node (node (lf 810733705035423890) (lf 3178773) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819243183) (lf 117660629778496) (lf 12819243183) (lf 12819243183)) (lf 55531042086981) (lf 1843297)) (node (node (lf 837756402579759250) (lf 3440955) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107859607) (lf 2064508) (lf 101717107859607) (lf 101717107859607)) (lf 113813212455107) (lf 13355938164705535279146)) (node (node (lf 1008911880453079196) (lf 3342691) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 855787295844155546) (lf 132506252353737) (lf 1657386792662171728))) (node (node (node (lf 368669) (lf 141304358772929) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 131952670539816) (lf 58827831861283) (lf 58827831861283)) (lf 11806208975238779568160) (lf 6510305309)) (node (node (lf 118207768879251) (lf 3277083) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446953) (lf 128656283091016) (lf 62126769446953) (lf 62126769446953)) (lf 1026937276696404162) (lf 7181475939)) (node (node (lf 10537361557) (lf 3195205) (lf 10537361557) (lf 10537361557)) (lf 66524279136297) (lf 663629) (lf 62129722662957)) (node (node (lf 55528088969251) (lf 3375473) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810925) (lf 1744981) (lf 132507057660081))) (node (node (node (lf 1812111379) (lf 3162371) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 136351522422836) (lf 4094009387) (lf 4094009387)) (lf 141300197728417) (lf 53332690034767)) (node (node (lf 18143619751945) (lf 3408169) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187603) (lf 123159664394326) (lf 3557187603) (lf 3557187603)) (lf 117661570228418) (lf 128108474179749)) (node (node (lf 6375858207) (lf 3457359) (lf 6375858207) (lf 6375858207)) (lf 101717107974297) (lf 6375989319) (lf 139104396091597)) (node (node (lf 125905692598437) (lf 3473785) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971885) (lf 1540282755446358038) (lf 25233924152))) (node (node (node (lf 46731190542357) (lf 3211529) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 139650191573046) (lf 15906218149) (lf 15906218149)) (lf 5570617411) (lf 123710025195727)) (node (node (lf 6789122479188201341064) (lf 3391797) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447573) (lf 125359358771296) (lf 103916265447573) (lf 103916265447573)) (lf 128107132035269) (lf 136904835670185)) (node (node (lf 53330676293663) (lf 3539287) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184537) (lf 53331750412361) (lf 69826438324303)) (node (node (lf 100617059360931) (lf 3473791) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148527) (lf 136904298930391) (lf 2072763)))) (node (node (node (node (lf 1335443) (lf 1720444884026638398) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 98967321215016) (lf 101716705222821) (lf 101716705222821)) (lf 140200551833759) (lf 1794139)) (node (node (lf 30238247673875) (lf 3211543) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452267) (lf 1572928) (lf 16040452267) (lf 16040452267)) (lf 112713432342723) (lf 123710025179345)) (node (node (lf 1286173) (lf 3277119) (lf 1286173) (lf 1286173)) (node (lf 101167352037526) (lf 138554169589866) (lf 101167352037526) (lf 101167352037526)) (lf 129206375243971) (lf 1941613)) (node (node (lf 3422855203) (lf 3457381) (lf 3422855203) (lf 3422855203)) (lf 35738222026781) (lf 1080987069898670280) (lf 1657386792527724592))) (node (node (node (lf 1679517) (lf 141304224686305) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 100067638165556) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421873) (lf 8389353549)) (node (node (lf 100615985488019) (lf 3244321) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849705) (lf 139651399532616) (lf 132503030849705) (lf 132503030849705)) (lf 43435608825923) (lf 7181459491)) (node (node (lf 12684861589) (lf 3162439) (lf 12684861589) (lf 12684861589)) (lf 66524816023605) (lf 14027432139) (lf 68726792429613)) (node (node (lf 55528894308389) (lf 3482023) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187765) (lf 5704818709) (lf 9445818464107210014928))) (node (node (node (lf 5570224147) (lf 3227907) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 105565330604086) (lf 7315267629) (lf 7315267629)) (lf 7121298999747529801888) (lf 53332690001951)) (node (node (lf 10330428900450345598984) (lf 3162411) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840803) (lf 131955757547606) (lf 3959840803) (lf 3959840803)) (lf 44535120437257) (lf 127558718357668)) (node (node (lf 12819112095) (lf 3342673) (lf 12819112095) (lf 12819112095)) (lf 136902151184567) (lf 14027448523) (lf 9298240007368016167116)) (node (node (lf 1026915284316102818) (lf 3219847) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9298023808194401697948) (lf 122610110881943) (lf 141303956185305))) (node (node (node (lf 10182981046451145187346) (lf 3244301) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3288719403) (lf 117660227125306) (lf 3288719403) (lf 3288719403)) (lf 13624713411) (lf 140202833862871)) (node (node (lf 7969822190145161560200) (lf 3522869) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103366442524820) (lf 136354475212896) (lf 103366442524820) (lf 103366442524820)) (lf 7969930299079227113608) (lf 1117020815994978472)) (node (node (lf 10625612834976808796184) (lf 3277149) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9150418326558640242840) (lf 62127843418185) (lf 132507192090831)) (node (node (lf 100067236438178) (lf 98966247473176) (lf 100067236438178) (lf 100067236438178)) (lf 69823216705567) (lf 136903762043033) (lf 1925339)))) (node (node (node (node (lf 1122313) (lf 1153061708313116862) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 109962437656616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371810785588751483038) (lf 50033349713947)) (node (node (lf 47832447000599) (lf 3408153) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 138551351017536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907840311491) (lf 141302345490593)) (node (node (lf 237595) (lf 3440961) (lf 237595) (lf 237595)) (node (lf 35737953558581) (lf 139654083887216) (lf 35737953558581) (lf 35737953558581)) (lf 981897982156300482) (lf 62129722712109)) (node (node (lf 6644097059) (lf 3391851) (lf 6644097059) (lf 6644097059)) (lf 68723570860085) (lf 5704933443) (lf 141303419363561))) (node (node (node (lf 647199) (lf 141303956250817) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 116560312827956) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691389089) (lf 8389402653)) (node (node (lf 819742003801809042) (lf 3195173) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 132504104607913) (lf 125358553464916) (lf 132504104607913) (lf 132504104607913)) (lf 1468216364308684866) (lf 55531981545509)) (node (node (lf 2214846487) (lf 3408201) (lf 2214846487) (lf 2214846487)) (lf 35737953443865) (lf 15906513101) (lf 132507057873101)) (node (node (lf 10773348927599370608674) (lf 3473779) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 103916399665325) (lf 14497259668) (lf 9445818464106941382832))) (node (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 119858981978166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9445602264933327044768) (lf 69825364451415)) (node (node (lf 101715094462613) (lf 3309867) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140480991253) (lf 123159932829786) (lf 29140480991253) (lf 29140480991253)) (lf 1477224663142154248) (lf 132506789388489)) (node (node (lf 14966579355) (lf 3391829) (lf 14966579355) (lf 14966579355)) (lf 106115288703145) (lf 13893198023) (lf 9298226494919463764140)) (node (node (lf 25841275035683) (lf 3441021) (lf 25841275035683) (lf 25841275035683)) (lf 35738356244535) (lf 118761685827734) (lf 140754200363224))) (node (node (node (lf 117108257235091) (lf 3162383) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 1523770) (lf 3154468903) (lf 3154468903)) (lf 42336097181763) (lf 122610245099727)) (node (node (lf 50031738707987) (lf 3473719) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 128658162139236) (lf 1499191) (lf 1499191)) (lf 8560262142083443753096) (lf 61030211084331)) (node (node (lf 123705863954585) (lf 3342687) (lf 123705863954585) (lf 123705863954585)) (lf 34638710399003) (lf 12396716465226540220488) (lf 1144046262788374734)) (node (node (lf 31339370061861) (lf 109961363914776) (lf 31339370061861) (lf 31339370061861)) (lf 106115691405495) (lf 136903762026697) (lf 2072701)))) (node (node (node (node (lf 110512261243017) (lf 141304358969569) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 123156577386536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356162593) (lf 122060489179290)) (node (node (lf 10256777031044749778962) (lf 3522841) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 62126769446959) (lf 119860189937736) (lf 62126769446959) (lf 62126769446959)) (lf 125908377215173) (lf 1153045214564909216)) (node (node (lf 4093878293) (lf 3547567) (lf 4093878293) (lf 4093878293)) (lf 35737953558569) (lf 1679437) (lf 68726792478797)) (node (node (lf 11476983971) (lf 3342701) (lf 11476983971) (lf 11476983971)) (lf 35738221977629) (lf 5839151123) (lf 141303419347177))) (node (node (node (lf 1695903) (lf 9482770506747171700928) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 125356405981236) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115557171377) (lf 12839492374438240485404)) (node (node (lf 18143619768341) (lf 3211559) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080969475564863656) (lf 136353669906516) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 118211393167559) (lf 1603336999258325028)) (node (node (lf 4228112411) (lf 3195211) (lf 4228112411) (lf 4228112411)) (lf 94298575369917379513745432) (lf 5436465223) (lf 130307900350637)) (node (node (lf 99517413499043) (lf 3375481) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 1761367) (lf 679987))) (node (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 128655075131446) (lf 11879686309) (lf 11879686309)) (lf 5033730115) (lf 69825364418639)) (node (node (lf 119307280507017) (lf 3211569) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363464596172608782356) (lf 131956025983066) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128107132035271) (lf 128108474212521)) (node (node (lf 8191210140627843104918) (lf 3359063) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280873) (lf 16040714439) (lf 62129856929871)) (node (node (lf 1324087980348203042) (lf 3359103) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 35738356211759) (lf 119311441764553) (lf 1153058409375531192))) (node (node (node (lf 99516339658901) (lf 3293455) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 138550948364346) (lf 7449468967) (lf 7449468967)) (lf 55531042021443) (lf 8265145767599913156766)) (node (node (lf 120407194837147) (lf 3227961) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835947542) (lf 139653278580836) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 58829979639883) (lf 61030076801099)) (node (node (lf 123708011454621) (lf 3514795) (lf 123708011454621) (lf 123708011454621)) (lf 11584834534455804051482) (lf 132506252353743) (lf 1974385)) (node (node (lf 10920724715757726105608) (lf 123155503644696) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691372719) (lf 123709622395033) (lf 16980484285))))) (node (node (node (node (node (lf 548883) (lf 210015244632158) (lf 548883) (lf 548883)) (node (lf 128104984289447) (lf 136349643374616) (lf 128104984289447) (lf 128104984289447)) (lf 105015911309487) (lf 9150562459341049888920)) (node (node (lf 954848893111279762) (lf 3195157) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040468655) (lf 119859653066816) (lf 16040468655) (lf 16040468655)) (lf 11953868503918762827842) (lf 6510338129)) (node (node (lf 981871590655615122) (lf 3506491) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642742935) (lf 2080894) (lf 105015642742935) (lf 105015642742935)) (lf 120410416455883) (lf 13355929156955920744490)) (node (node (lf 1335331) (lf 3375461) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 1008921229322191048) (lf 1657386792662171696))) (node (node (node (lf 630813) (lf 141304224751857) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 136350717116456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238511067168) (lf 6107603021)) (node (node (lf 100615985504407) (lf 3408159) (lf 100615985504407) (lf 100615985504407)) (node (lf 11215908654132681343016) (lf 131954818023496) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1026937276964839618) (lf 6778806339)) (node (node (lf 12684861595) (lf 3227973) (lf 12684861595) (lf 12684861595)) (lf 66524279136281) (lf 630853) (lf 68727060930637)) (node (node (lf 55528894275619) (lf 3408241) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 5704933445) (lf 141303419314385))) (node (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 138550545711156) (lf 7315234859) (lf 7315234859)) (lf 106115288670369) (lf 69825498701915)) (node (node (lf 10330320810210796666888) (lf 3424553) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959873587) (lf 125358687682646) (lf 3959873587) (lf 3959873587)) (lf 1646665) (lf 130307497435301)) (node (node (lf 86441664369572614550798358) (lf 3178833) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614297269) (lf 7449731143) (lf 139104396091565)) (node (node (lf 125906229469349) (lf 3506553) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971869) (lf 1540278906820018198) (lf 25233924152))) (node (node (node (lf 46732801155093) (lf 3227913) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 105565599039546) (lf 15906349229) (lf 15906349229)) (lf 6644359235) (lf 140202833862875)) (node (node (lf 7969822190145161576596) (lf 3424565) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973625493) (lf 1835104) (lf 101716973625493) (lf 101716973625493)) (lf 128107668906181) (lf 1117024664621449416)) (node (node (lf 35736342732825) (lf 3391835) (lf 35736342732825) (lf 35736342732825)) (lf 136901614182553) (lf 62127843434569) (lf 69826438324271)) (node (node (lf 95668787273890) (lf 3506559) (lf 95668787273890) (lf 95668787273890)) (lf 34638576148511) (lf 123709622509721) (lf 2089195)))) (node (node (node (node (lf 1597587) (lf 1720444884026638398) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 100066832859176) (lf 128104984289445) (lf 128104984289445)) (lf 7084410014100092207262) (lf 6376087579)) (node (node (lf 47830433718291) (lf 3227927) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 128655746220096) (lf 12819226791) (lf 12819226791)) (lf 117111478853827) (lf 141302345490649)) (node (node (lf 2214830107) (lf 3350935) (lf 2214830107) (lf 2214830107)) (node (lf 855785096552431766) (lf 139653681234026) (lf 855785096552431766) (lf 855785096552431766)) (lf 129207314784459) (lf 62129722712165)) (node (node (lf 6644080675) (lf 3506533) (lf 6644080675) (lf 6644080675)) (lf 68723839311931) (lf 1080987069898653896) (lf 141303419363565))) (node (node (node (lf 1679533) (lf 141304224686273) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 102266661453876) (lf 129204227498147) (lf 129204227498147)) (lf 106115691421857) (lf 8389353501)) (node (node (lf 118208171532435) (lf 3277089) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607919) (lf 117661971955796) (lf 132504104607919) (lf 132504104607919)) (lf 47833655337027) (lf 13060772240729089523746)) (node (node (lf 846764701413228692) (lf 3227975) (lf 846764701413228692) (lf 846764701413228692)) (lf 31339638497305) (lf 13758980293) (lf 110016382146554406048989228)) (node (node (lf 55528894341157) (lf 3359091) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187757) (lf 1531270608053633044) (lf 9445818464107210014896))) (node (node (node (lf 5570256915) (lf 3260675) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 109963377180726) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595545776) (lf 69825498701903)) (node (node (lf 10330428900450345582600) (lf 3195179) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959840787) (lf 136353804124246) (lf 3959840787) (lf 3959840787)) (lf 1477224663142154308) (lf 129757741613220)) (node (node (lf 14966595743) (lf 3162451) (lf 14966595743) (lf 14966595743)) (lf 101717107875993) (lf 14027448519) (lf 9298240007368016167084)) (node (node (lf 1026919682631049378) (lf 3375485) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9298023808194401632412) (lf 119311441649815) (lf 141303956185273))) (node (node (node (lf 10182981059645553156114) (lf 3260685) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3288719399) (lf 119859250413626) (lf 3288719399) (lf 3288719399)) (lf 13624729795) (lf 123710025162911)) (node (node (lf 1269787) (lf 3359031) (lf 1269787) (lf 1269787)) (node (lf 101167217803412) (lf 138553498501216) (lf 101167217803412) (lf 101167217803412)) (lf 8560226109437932765320) (lf 1117024664621220008)) (node (node (lf 10625756950164884652056) (lf 3342685) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9150449853405433495704) (lf 62128917192781) (lf 132507192090799)) (node (node (lf 1384489) (lf 100065759117336) (lf 1384489) (lf 1384489)) (lf 69823216672815) (lf 123709622493385) (lf 1925307)))) (node (node (node (node (lf 40134926082057) (lf 141304359002361) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 116559507521576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9371806279240076607646) (lf 12765570287405265141786)) (node (node (lf 47832446984211) (lf 3424537) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 139650862661696) (lf 1450033) (lf 1450033)) (lf 125908377182403) (lf 141302345441441)) (node (node (lf 2214830101) (lf 3473729) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813353) (lf 138555109113976) (lf 31339772813353) (lf 31339772813353)) (lf 1053955576194228418) (lf 68726792478821)) (node (node (lf 6644129827) (lf 3441003) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 5704933395) (lf 132507192074449))) (node (node (node (lf 647215) (lf 141303956119745) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 117659824472116) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744825) (lf 8389304397)) (node (node (lf 963857191877664914) (lf 3227941) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 864788446912544936) (lf 1736788) (lf 864788446912544936) (lf 864788446912544936)) (lf 1468220762757849154) (lf 59930162274341)) (node (node (lf 4228128799) (lf 3424585) (lf 4228128799) (lf 4228128799)) (lf 66524816023593) (lf 15906480325) (lf 132507057873069)) (node (node (lf 95119098552483) (lf 3506547) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 118761551593620) (lf 9445818463007429755056))) (node (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 123157516910646) (lf 11879686315) (lf 11879686315)) (lf 9445602263833815416992) (lf 52232909938719)) (node (node (lf 119307280507029) (lf 3457325) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538930286629) (lf 125358956118106) (lf 33538930286629) (lf 33538930286629)) (lf 1477224663142137864) (lf 132506789388457)) (node (node (lf 12819095703) (lf 3424597) (lf 12819095703) (lf 12819095703)) (lf 106115288703129) (lf 14966972619) (lf 9298240007367613317292)) (node (node (lf 30239321546787) (lf 3473789) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244527) (lf 999917878962077846) (lf 140754200363192))) (node (node (node (lf 99516339626131) (lf 3211535) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 128655343566906) (lf 4228243499) (lf 4228243499)) (lf 46734143692867) (lf 122610245099679)) (node (node (lf 10404224882845128286226) (lf 3506487) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638307680279) (lf 131956697071716) (lf 34638307680279) (lf 34638307680279)) (lf 58829040083011) (lf 59930565173323)) (node (node (lf 123708011454623) (lf 3375457) (lf 123708011454623) (lf 123708011454623)) (lf 34638576115755) (lf 12396716473473078771788) (lf 1144046262788374702)) (node (node (lf 26940786647049) (lf 116558433779736) (lf 26940786647049) (lf 26940786647049)) (lf 106115691405487) (lf 119311307448473) (lf 8389500989)))) (node (node (node (node (lf 11275534473) (lf 141304358969537) (lf 11275534473) (lf 11275534473)) (node (lf 58827831877675) (lf 125355600674856) (lf 58827831877675) (lf 58827831877675)) (lf 35738221944865) (lf 6510305365)) (node (node (lf 10256777044239291965458) (lf 3162395) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 35737416605737) (lf 123158724870216) (lf 35737416605737) (lf 35737416605737)) (lf 125908377247941) (lf 1153045214564843680)) (node (node (lf 237589) (lf 3391811) (lf 237589) (lf 237589)) (lf 35737953558553) (lf 5167996997) (lf 68726792478765)) (node (node (lf 93469629776035) (lf 3285391) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311925) (lf 6107586627) (lf 132507057856721))) (node (node (node (lf 1695919) (lf 9482770506747171569856) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 1474612) (lf 1417261) (lf 1417261)) (lf 106115557171361) (lf 12839492374438240419868)) (node (node (lf 13745439023113) (lf 3227943) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (lf 118211393151171) (lf 1603340847750348836)) (node (node (lf 6375596059) (lf 3293515) (lf 6375596059) (lf 6375596059)) (lf 94300641436780481776779288) (lf 6376005711) (lf 139104396091621)) (node (node (lf 125905692565667) (lf 3408249) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472885) (lf 52232641470487) (lf 203416228479026))) (node (node (node (lf 46730922074131) (lf 3547567) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 131953610063926) (lf 12685025453) (lf 12685025453)) (lf 5570601027) (lf 69825364418591)) (node (node (lf 101715631349909) (lf 3244337) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363446580124630417428) (lf 136354072559706) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 128107668906183) (lf 136905372803273)) (node (node (lf 1318945) (lf 3408215) (lf 1318945) (lf 1318945)) (lf 136901614280857) (lf 16040845519) (lf 62129856929839)) (node (node (lf 96218610196643) (lf 3383707) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956087) (lf 136903762043093) (lf 2089213))) (node (node (node (lf 117108525703317) (lf 3326223) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 139650460008506) (lf 7449600047) (lf 7449600047)) (lf 46734412161093) (lf 9371954918371161129118)) (node (node (lf 102814874558611) (lf 3277113) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437233557518980268054) (lf 1917034) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 58829979607107) (lf 61030076801067)) (node (node (lf 123708011454617) (lf 3162467) (lf 123708011454617) (lf 123708011454617)) (lf 11584834534455803985946) (lf 123709085556937) (lf 62129856946257)) (node (node (lf 10920724719606218145800) (lf 125354526933016) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691372703) (lf 136904298930329) (lf 141304224653501))))) (node (node (node (node (node (lf 548899) (lf 210015244632126) (lf 548899) (lf 548899)) (node (lf 128105521160359) (lf 138548666662936) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866551) (lf 9150593986187843141784)) (node (node (lf 954862087519248530) (lf 3227925) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11745452199) (lf 123158187999296) (lf 11745452199) (lf 11745452199)) (lf 11953940561512800755778) (lf 6510338081)) (node (node (lf 981886983952629915) (lf 3522875) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104465954168998) (lf 131957099724906) (lf 104465954168998) (lf 104465954168998)) (lf 129206509478091) (lf 13355938164155175485482)) (node (node (lf 2617548835) (lf 3391845) (lf 2617548835) (lf 2617548835)) (lf 35738222026805) (lf 1080978823360118984) (lf 13577312605488510795824))) (node (node (node (lf 147339658756124) (lf 141304224751841) (lf 147339658756124) (lf 147339658756124)) (node (lf 10994736874783114616866) (lf 138549740404776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208974138999439392) (lf 8389353557)) (node (node (lf 118208171548823) (lf 3178785) (lf 118208171548823) (lf 118208171548823)) (node (lf 11216124835161333678124) (lf 136352864600136) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1026937276964864197) (lf 6778806307)) (node (node (lf 10805813397) (lf 3260741) (lf 10805813397) (lf 10805813397)) (lf 35737953542185) (lf 7315497029) (lf 68727060930605)) (node (node (lf 29140078370853) (lf 3441009) (lf 29140078370853) (lf 29140078370853)) (lf 95507501207548606221221916) (lf 5704933397) (lf 141303419314353))) (node (node (node (lf 5570207763) (lf 3195139) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 139650057355316) (lf 3288703013) (lf 3288703013)) (lf 141300197695649) (lf 53332690001999)) (node (node (lf 10330428900450345598996) (lf 3457321) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3691405347) (lf 1753174) (lf 3691405347) (lf 3691405347)) (lf 44535120453701) (lf 129757943210180)) (node (node (lf 10805829787) (lf 3211601) (lf 10805829787) (lf 10805829787)) (lf 106115288719529) (lf 7449862223) (lf 139104127590605)) (node (node (lf 125906229502117) (lf 3539321) (lf 125906229502117) (lf 125906229502117)) (lf 7084401006900703232156) (lf 1540282755446259734) (lf 25233924152))) (node (node (node (lf 46732801187861) (lf 3178765) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 109963645616186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97322144410151951708749891) (lf 123710025195679)) (node (node (lf 7969822186296669536392) (lf 3473717) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103915996881045) (lf 128657893703776) (lf 103915996881045) (lf 103915996881045)) (lf 128106595131529) (lf 1117024664621449384)) (node (node (lf 53330676293661) (lf 3440987) (lf 53330676293661) (lf 53330676293661)) (lf 7084382990303170461848) (lf 62128917192783) (lf 13503521126143666798638)) (node (node (lf 100066833784994) (lf 3539327) (lf 100066833784994) (lf 100066833784994)) (lf 69823216705591) (lf 136903762043081) (lf 2089179)))) (node (node (node (node (lf 1597603) (lf 1720444884026638398) (lf 1597603) (lf 1597603)) (node (lf 128105521160357) (lf 102265856147496) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751548590) (lf 6107586587)) (node (node (lf 30238650343447) (lf 3277079) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 131954281152576) (lf 16040452263) (lf 16040452263)) (lf 125907571876035) (lf 123710025179297)) (node (node (lf 1946378261) (lf 3375425) (lf 1946378261) (lf 1946378261)) (node (lf 104465886920854) (lf 136355548954736) (lf 104465886920854) (lf 104465886920854)) (lf 120410416439491) (lf 68727060930667)) (node (node (lf 2886000675) (lf 3539301) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 5839167571) (lf 132507192107217))) (node (node (node (lf 13691617436) (lf 141304224555201) (lf 13691617436) (lf 13691617436)) (node (lf 102816082649251) (lf 105565196386356) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744829) (lf 8389402709)) (node (node (lf 118209782145171) (lf 3293473) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751766697) (lf 119860995244116) (lf 106114751766697) (lf 106114751766697)) (lf 47834058006599) (lf 1876069)) (node (node (lf 1302559) (lf 3342663) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 15906480331) (lf 110016824881924623630434348)) (node (node (lf 10773132750418941878306) (lf 3391859) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557187741) (lf 119311307415701) (lf 8892402629997261095088))) (node (node (node (lf 82814444134824463330082835) (lf 3293443) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 116560447045686) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595545760) (lf 69825498701855)) (node (node (lf 88520954929301) (lf 3244331) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (lf 12101424440460528091144) (lf 1062977070777794724)) (node (node (lf 10671579287) (lf 3277139) (lf 10671579287) (lf 10671579287)) (lf 136901614297257) (lf 14966989007) (lf 8855504637150434525356)) (node (node (lf 1026919682631073957) (lf 3391869) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9298010295745849426076) (lf 122060287959238) (lf 141303956054201))) (node (node (node (lf 86321931657363) (lf 3293453) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 123157785346106) (lf 4228259887) (lf 4228259887)) (lf 111063963566275) (lf 140202833862863)) (node (node (lf 50031738724379) (lf 3408183) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366241058964) (lf 139653010145376) (lf 103366241058964) (lf 103366241058964)) (lf 8560262138234951729288) (lf 9150666052578913616040)) (node (node (lf 10625756967207516225564) (lf 3277151) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1531963) (lf 62128917192777) (lf 140203907735759)) (node (node (lf 26940786663461) (lf 102264782405656) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672799) (lf 136904298930389) (lf 1794235)))) (node (node (node (node (lf 145138219417609) (lf 141304359002305) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560118005452542083208) (lf 117659019165736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1581121) (lf 14967070923)) (node (node (lf 47832447049751) (lf 3473689) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416622121) (lf 116561655005256) (lf 35737416622121) (lf 35737416622121)) (lf 117111747322053) (lf 1153045214564909264)) (node (node (lf 4093911069) (lf 3506497) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813337) (lf 139654620758136) (lf 31339772813337) (lf 31339772813337)) (lf 1053962173398221003) (lf 59930565189709)) (node (node (lf 11208532131) (lf 3457387) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 6107619411) (lf 132507192074417))) (node (node (node (lf 148439304618014) (lf 141303419248833) (lf 148439304618014) (lf 148439304618014)) (node (lf 1053944579064430763) (lf 119858847760436) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691323553) (lf 8389304349)) (node (node (lf 963870386419851410) (lf 3309861) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1080961229026328744) (lf 128657088397396) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 113812943986883) (lf 1603340847750594628)) (node (node (lf 6375612447) (lf 3457353) (lf 6375612447) (lf 6375612447)) (lf 66524816023577) (lf 1062963875027697860) (lf 139104127639781)) (node (node (lf 99517145063587) (lf 3539315) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 14295793812) (lf 811091))) (node (node (node (lf 84672462880915) (lf 3449251) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 125356540198966) (lf 11611234469) (lf 11611234469)) (lf 1597507) (lf 69825364451407)) (node (node (lf 101715631349911) (lf 3522861) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538661720085) (lf 1785946) (lf 33538661720085) (lf 33538661720085)) (lf 114912455614661) (lf 136904835899593)) (node (node (lf 14966579351) (lf 3473749) (lf 14966579351) (lf 14966579351)) (lf 136902151184565) (lf 16040714443) (lf 1957999)) (node (node (lf 30239724216359) (lf 3506557) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244511) (lf 122060220711062) (lf 140754200232120))) (node (node (node (lf 117108525670547) (lf 3244303) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 131953878499386) (lf 7449468971) (lf 7449468971)) (lf 55530236715075) (lf 140202699579599)) (node (node (lf 10404368998033204142098) (lf 3522871) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638307581975) (lf 136354743648356) (lf 34638307581975) (lf 34638307581975)) (lf 58829979623499) (lf 59930565173291)) (node (node (lf 106113677893785) (lf 3440993) (lf 106113677893785) (lf 106113677893785)) (lf 34638576115739) (lf 114912858317001) (lf 1080995317913600174)) (node (node (lf 89462576903014139050622984) (lf 117657945423896) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691405471) (lf 136903762026649) (lf 208915598770236)))) (node (node (node (node (lf 13423018121) (lf 141304358904033) (lf 13423018121) (lf 13423018121)) (node (lf 32438747488291) (lf 1376296) (lf 32438747488291) (lf 32438747488291)) (lf 96716463925156082222497824) (lf 6510305357)) (node (node (lf 87421443301523) (lf 3195163) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695672361) (lf 125357748158536) (lf 62125695672361) (lf 62125695672361)) (lf 954875284611965122) (lf 9445746397715736690848)) (node (node (lf 499741) (lf 3490115) (lf 499741) (lf 499741)) (lf 66524816023607) (lf 630859) (lf 68727060930661)) (node (node (lf 1351717) (lf 3309935) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 6107586579) (lf 132507057856689))) (node (node (node (lf 13825851550) (lf 9482770506746634698944) (lf 13825851550) (lf 13825851550)) (node (lf 3288703019) (lf 128654940913716) (lf 3288703019) (lf 3288703019)) (lf 141300197728441) (lf 1826911)) (node (node (lf 31337759301653) (lf 3309863) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959857203) (lf 139652204838996) (lf 3959857203) (lf 3959857203)) (lf 113263121064130) (lf 130307766132933)) (node (node (lf 4228112407) (lf 3342667) (lf 4228112407) (lf 4228112407)) (lf 106115288719541) (lf 7449747535) (lf 132507057823949)) (node (node (lf 125906229436579) (lf 3424633) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472877) (lf 52232641372183) (lf 2039929))) (node (node (node (lf 46732801122323) (lf 3383707) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 136351656640566) (lf 15906250925) (lf 15906250925)) (lf 6644342851) (lf 105784551419033653416149022)) (node (node (lf 119307817394325) (lf 3309873) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464594523139899412) (lf 138553095848026) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 128106595147913) (lf 136905372803241)) (node (node (lf 35736342749209) (lf 3424599) (lf 35736342749209) (lf 35736342749209)) (lf 106115288604825) (lf 8781650092566125297862) (lf 69826572574799)) (node (node (lf 100616656707747) (lf 3408255) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956079) (lf 119311441764505) (lf 2072811))) (node (node (node (lf 117110136316053) (lf 3391763) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 109964048269376) (lf 11879702699) (lf 11879702699)) (lf 55530505183301) (lf 9371954918370892693662)) (node (node (lf 120407060603027) (lf 3359035) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579116744491030) (lf 1966192) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 12175256455500821782594) (lf 13355938164705535475786)) (node (node (lf 864779649745649816) (lf 3195235) (lf 864779649745649816) (lf 864779649745649816)) (lf 11584825526706189451290) (lf 132505178579145) (lf 62129856946225)) (node (node (lf 10920724719606218129416) (lf 1245208) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200686117047) (lf 136903761928345) (lf 140754468831420))))) (node (node (node (node (node (lf 141841429446674) (lf 210015244501054) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104447402121) (lf 139648178307096) (lf 128104447402121) (lf 128104447402121)) (lf 140200551833775) (lf 9150593986187708924056)) (node (node (lf 1237015) (lf 3277077) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 125357211287616) (lf 12819226795) (lf 12819226795)) (lf 11953940565911115702338) (lf 1585320401457250336)) (node (node (lf 981886983818403986) (lf 3277117) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104465954168982) (lf 136355146301546) (lf 104465954168982) (lf 104465954168982)) (lf 120410282221763) (lf 1071986469458493610)) (node (node (lf 2885984291) (lf 3424613) (lf 2885984291) (lf 2885984291)) (lf 35738222026797) (lf 1080987069898670284) (lf 1657386792661942320))) (node (node (node (lf 1417373) (lf 141304224751809) (lf 1417373) (lf 1417373)) (node (lf 96218878664867) (lf 139649252048936) (lf 96218878664867) (lf 96218878664867)) (lf 106115691421881) (lf 6107602973)) (node (node (lf 118209782161559) (lf 3211553) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783081) (lf 138551887888456) (lf 106114751783081) (lf 106114751783081)) (lf 1630279) (lf 7181459523)) (node (node (lf 12684894365) (lf 3342661) (lf 12684894365) (lf 12684894365)) (lf 35737953542169) (lf 893005) (lf 68726792429645)) (node (node (lf 55528357437477) (lf 3457393) (lf 55528357437477) (lf 55528357437477)) (lf 95509714830349899919622172) (lf 46734814781461) (lf 132506789224625))) (node (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 102266795671606) (lf 4094042157) (lf 4094042157)) (lf 141300197630113) (lf 69825498701911)) (node (node (lf 10330428896601853558792) (lf 3522857) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3691405331) (lf 128657222615126) (lf 3691405331) (lf 3691405331)) (lf 40136939708425) (lf 129757943210148)) (node (node (lf 10805829783) (lf 3293521) (lf 10805829783) (lf 10805829783)) (lf 106115288719513) (lf 100949364644900102929465414) (lf 139104127590573)) (node (node (lf 810742502202319010) (lf 3187075) (lf 810742502202319010) (lf 810742502202319010)) (lf 9298023808194401697964) (lf 12617996332616565440534) (lf 25233924152))) (node (node (node (lf 10182836931263069331474) (lf 3195149) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (lf 13356277955) (lf 123710025162959)) (node (node (lf 7969822190145161576584) (lf 3506485) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103366442524836) (lf 131956428636256) (lf 103366442524836) (lf 103366442524836)) (lf 8560262142083443769540) (lf 1080992018976014504)) (node (node (lf 53330676293657) (lf 3195229) (lf 53330676293657) (lf 53330676293657)) (lf 9150449853405433594024) (lf 53331750395977) (lf 13503584177088541343790)) (node (node (lf 100067236446375) (lf 92369177608216) (lf 100067236446375) (lf 100067236446375)) (lf 69823216705583) (lf 119311441666201) (lf 2089147)))) (node (node (node (node (lf 13020446866) (lf 17114718431) (lf 13020446866) (lf 13020446866)) (node (lf 6789194545579406164104) (lf 105564391079976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751548574) (lf 52232909905995)) (node (node (lf 47830836387863) (lf 3375385) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 136352327729216) (lf 16040583343) (lf 16040583343)) (lf 117111747289283) (lf 123710025113761)) (node (node (lf 4093878299) (lf 3408193) (lf 4093878299) (lf 4093878299)) (node (lf 1515577) (lf 138554572243056) (lf 1515577) (lf 1515577)) (lf 129207314800843) (lf 62129722712141)) (node (node (lf 3422871587) (lf 3359083) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 6107603027) (lf 132507192107185))) (node (node (node (lf 385055) (lf 141303956250849) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 109963242962996) (lf 129204361715875) (lf 129204361715875)) (lf 106115691389105) (lf 8389402701)) (node (node (lf 118209782210711) (lf 3178789) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607917) (lf 123159530176596) (lf 132504104607917) (lf 132504104607917)) (lf 47834057990211) (lf 59930162520101)) (node (node (lf 2214846491) (lf 3375433) (lf 2214846491) (lf 2214846491)) (lf 66524279119897) (lf 14027432133) (lf 132507057873125)) (node (node (lf 10773348923201055662114) (lf 3424627) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139101174472891) (lf 14497259716) (lf 9445818464107209818288))) (node (node (node (lf 10134659219) (lf 3326211) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 117659958689846) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595480224) (lf 52232909938767)) (node (node (lf 84122774184073) (lf 3260715) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661834789) (lf 139652339056726) (lf 33538661834789) (lf 33538661834789)) (lf 1477220814650114056) (lf 136905372803301)) (node (node (lf 12819095707) (lf 3375445) (lf 12819095707) (lf 12819095707)) (lf 136901614297241) (lf 16040730831) (lf 9298240007368015970476)) (node (node (lf 1368103) (lf 3416479) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 122060287959190) (lf 136904835801273))) (node (node (node (lf 99516071190675) (lf 3326221) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 125356808634426) (lf 7449485359) (lf 7449485359)) (lf 1613893) (lf 140202833862815)) (node (node (lf 50031738740763) (lf 3424567) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 1867876) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 106113677910169) (lf 3318163) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399019) (lf 12396644407632502292552) (lf 140203907735727)) (node (node (lf 22542605918217) (lf 105563317338136) (lf 22542605918217) (lf 22542605918217)) (lf 96111964126363120197550110) (lf 123709622493337) (lf 1144052859522465978)))) (node (node (node (node (lf 145140366901257) (lf 141304358969585) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560118009301034123400) (lf 119858042454056) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356260913) (lf 14967070875)) (node (node (lf 10256632915856673923090) (lf 3490073) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 62125695688745) (lf 117661166649416) (lf 62125695688745) (lf 62125695688745)) (lf 125907840344261) (lf 1013431976446263456)) (node (node (lf 270365) (lf 3522881) (lf 270365) (lf 270365)) (node (lf 66524279136309) (lf 139654889193596) (lf 66524279136309) (lf 66524279136309)) (lf 1053962173263995074) (lf 59930565189677)) (node (node (lf 11476967587) (lf 3309933) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 5839151171) (lf 132507191877809))) (node (node (node (lf 1433759) (lf 9482770506747171700960) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 123157382692916) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197744801) (lf 12839366270349736509468)) (node (node (lf 1253401) (lf 3162407) (lf 1253401) (lf 1253401)) (node (lf 1080969475564880044) (lf 131955623329876) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 118210990497987) (lf 1603340847750594596)) (node (node (lf 2080595991) (lf 3490121) (lf 2080595991) (lf 2080595991)) (lf 66524279021593) (lf 1695823) (lf 130307900350669)) (node (node (lf 125905424130211) (lf 3252619) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138605) (lf 118761551593620) (lf 811059))) (node (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 1490998) (lf 12684992683) (lf 12684992683)) (lf 4765294659) (lf 69825364451359)) (node (node (lf 119307817394327) (lf 3178801) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608782372) (lf 128657491050586) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 128106595147973) (lf 136904835899561)) (node (node (lf 14966841503) (lf 3490133) (lf 14966841503) (lf 14966841503)) (lf 101716973658265) (lf 14966972615) (lf 69826572574827)) (node (node (lf 1324083581899038754) (lf 3539325) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 69823350956091) (lf 123709622509781) (lf 136904768684216))) (node (node (node (lf 117110136283283) (lf 3260687) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 136351925076026) (lf 4228243495) (lf 4228243495)) (lf 55530505150531) (lf 140202699579551)) (node (node (lf 87421711769747) (lf 3211577) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579666835947558) (lf 138553766936676) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 50033081278531) (lf 59930564976683)) (node (node (lf 123705863938201) (lf 3490145) (lf 123705863938201) (lf 123705863938201)) (lf 11584834534455804051498) (lf 123709085573321) (lf 1144045712696787118)) (node (node (lf 10920724719606218145828) (lf 119856968712216) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200686117051) (lf 136904298930377) (lf 17249050861)))) (node (node (node (node (lf 13423149193) (lf 141304358904001) (lf 13423149193) (lf 13423149193)) (node (lf 58827831894059) (lf 128654135607336) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238779568176) (lf 8389402715)) (node (node (lf 100615582834835) (lf 3244315) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446957) (lf 1638472) (lf 62126769446957) (lf 62126769446957)) (lf 1026932878649893058) (lf 1153045214162190496)) (node (node (lf 10805813403) (lf 3178821) (lf 10805813403) (lf 10805813403)) (lf 31339772715033) (lf 5436448837) (lf 62129722662989)) (node (node (lf 29139809902627) (lf 3342703) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311901) (lf 102157552558725185994768402) (lf 141303419347121))) (node (node (node (lf 1543675923) (lf 9482770504547611443392) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 131953475846196) (lf 3020251173) (lf 3020251173)) (lf 106115557105825) (lf 53332690034775)) (node (node (lf 18143619768329) (lf 3375401) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187619) (lf 119861129461846) (lf 3557187619) (lf 3557187619)) (lf 117661570236615) (lf 130307766132901)) (node (node (lf 6375596055) (lf 3440975) (lf 6375596055) (lf 6375596055)) (lf 101717107974313) (lf 6375989323) (lf 132507057823917)) (node (node (lf 99517413531813) (lf 3449251) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472861) (lf 1540282755446358086) (lf 3080313))) (node (node (node (lf 29139004497941) (lf 3178761) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 138550679928886) (lf 12684992677) (lf 12684992677)) (lf 5033746499) (lf 123710025195735)) (node (node (lf 119309428007061) (lf 3375413) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608667668) (lf 139652607492186) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 119311039013061) (lf 132506789159081)) (node (node (lf 53328528793625) (lf 3490135) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184553) (lf 1712209) (lf 69826572574767)) (node (node (lf 100617059377319) (lf 3441023) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956063) (lf 123709622509769) (lf 2072795))) (node (node (node (lf 117110136348821) (lf 3490067) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 116561118134336) (lf 11879702695) (lf 11879702695)) (lf 55531042054213) (lf 9371950412022486253726)) (node (node (lf 120407194820755) (lf 3391803) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091735) (lf 2031736) (lf 105015777091735) (lf 105015777091735)) (lf 12175328513094859710530) (lf 13355938164705535475754)) (node (node (lf 1008894837821505688) (lf 3228003) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 11584834533905444192282) (lf 132506252353741) (lf 62129722499121)) (node (node (lf 97318121824421) (lf 128653061865496) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117039) (lf 9150593986187843240136) (lf 2089087))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33f63e38b5d0d6d33ee2c68b2c98ab059c62a4cf98d421ada67bc3d717b133d619a87c4922f32ec23f895490b7216c48b4cf393061ada678c757083b191c40141f38662032c0f9841c99df2cbc66a4ced812233ae16182f8965f2cbc4c34ce986860b9a673c56d0f01339623e86b499c711d425584ce99c3165c4204cdf812233761e882f899b720a43fe4cd98b22164c5a14cd78d421c5424086b491d723ac4ed888e99ab1c4c3fa4cd38fb61dda668c2c30f75333e3508ccd8e161ad2263c5c3098e031a422c9c910892d460b38424908f211c23c8b50969b2d3401a4ccb85760be2664c05f05b12fd60318bf4998f0e142104cc586520af41c282d699871c2c65d486590ca0092660c63d0d3532fe0d48b7c997b2fac3e14cbb88fe1ad265cc32f0f85210e4aa86b49083210c4204cb787fa114265ac06305b1214e42989cc996700d43b2887912de2672658c4fb09ea2d0a657cbad0d6d32b61eb88089957018c0d4832b05b50f26234852b09450f1e1e48027078d0c060ca830105d532a642e89d91671329e16d82dd061e0e0c2294c438afe310a5e1c3bf17853296298852f0d89328e1a28304994305e434c4c9f81f2186264ecc9d1536178454b4c9d8bca17dc5604c9b8656326600980ca992f2b3c2ed8abc931f21744c789ab0dfa183c3dd4c9586ba05ec0734c938bf21a72634c3bb05d1238663488e0992317742e84c8f8cce1a52646c2b10895322e19487c299132d743df4c8783b60852642c1dd061125462d5895110a7214c641c9bb0f7d320642a87be926b26a449a4c7f8cce12e42e94c7d8d22039a63dc4990b6d31e61f28c3898ef097c0164c7587b62012639c35b0fa931c618787d498df073c1844c6d9752272a635c5e90fad31a64e788c098cf191c632c3db100d318e5c885be98c326fc4ae495993b62562484c2a103f90fbe01a83ef10ee266c4844c5f83861b4c3634c5d83861b4c39786c68a7b14ec29e4c5b86a22fea5e6c35117993166153844892e30ea4173487b92e2214601a885110f5315e1c8837898ab15b43434c5386861f5a628c4670979313e39e802c918f216c46348c3937e230a626cba91305312e4aa8b7c989312643624c478e821d0c092802c988b1d043d94c438e7a1eca620c1cf03f130863a08c20987f0ff45ea4c3d965e238a61dc3f1060d30e63238806967b2cf44ec4c3790062ea44b94c35984e2242619c28b007930c632a8761101930be1a187d4985b309c487485990b2270c3e14c2b8d0e14f629e880298530d543ea4c27939e2382612cbc11005308e32f85ce930b273c4c24c218e8600b260fc9c3112f25e444b4c1d8db61f4260dc4950b5d26f647589db1219215642a89bc9137271c44d4c19937a26fc4884c178c7a2ffa60ac855137a1f02609c6e1175d304640385451009303e33a803c981b00d407a8873113b272444e4c0b97fe237a604c50108d9301e3e18c059756201a601c5bf0a86200a600c75d10052ffe42e89d9100d2ff61dd833d08992fee158845097f3276442e89a10f052fde24d802c97eb16342d548c586860c1a42bc85711892fce3dd88df13b626aa5f8c48f0b5d2fbe3a3802c97db0d7c3e94233832e08ca5f5c9bb17d3273c4e64be78bc22f9641987d097c7176c3eb4be18bb61f5245fc8bf13b12f7e1aa87d297bb17943e84bdb9682237a5ecc643100d2f5e31e85ce97ab0cf41834bd38bae2f4633485ce972f2e5c0fc4bcf8ce617525e6c2b108a52f2e5c382d6979321744ec880491d3216c4744bc78ede00f25e2c9bb0f852f0e1de802c97832eac3e14bbf867e0c225dec5ab177721644ab4989904e1f524aac5ab131226a44aa4bb98b560b6c5dbc957176b25e44734bb392622ec64e78950925f2ea44974baf86b21f5a5d6cb5711c92eae4dc8ba993b627625d3cb5d0f892e964de89bf13492e8e2f687d0917726dc45d4ba1904e2e7e1a487d2973b0ddc47ec85d11f92e6e4dc87c4972f231442b8b9697331b4424c84f0972f27043e2493790b224da5cac5f10fa12e4e4068b9192ba26fc4ef4b8f86aa20c43e9492b90ea26dc4954b8d89321b2a5c5c5d90ba12e2641085df0cd21a725c3c7c516b72d6c4704b8586860c225c1c82f0fa12e0645088cf9336233a5bfc2bd07220b5a5bec47f0d712dee40c85fb0fa92de603b85b096ef126c2d68b7585da2dce1dc8b71876e00b25b7c58f0f752db62ed85ce81730aec4ec89df10ba215446f890d11de0b6421080b905f12dae36486c70a661cfc0164b698ab22d825b3c6a10e161bfa5b2c6a10e261bf25b1c9db131d2d86147803c96bf1a8438248bf93b622fa5aec98516b7273c4dd4b598d6a2d5e42b898896ab024417c4b5390a6238416c4b51908a001a5a7c6cb0d8a1b5c0e34b4d90e62d2e0128b49908e219a5a3c84300ba21064208006968b01740328b43800e009442089c710c92d064ed88ea96772cec4384b3f92b22cf642e89b90f7d2cee4e3894296730f944024b378e3a2cd61cd87f49667001c01a8845139221ca598c87300692cbe42a89d0965b1eec3e089ab13b626e2595c34b01cd2ca605385d0964f01f42d94b25863a1f0a591c1c30d912c7658e8b1a963f0ca45244b1d963a2c7c0e18b2194920ccc5054b1f963a0c8418e81c3141d2c7618782e716372c64524832914512c6618b831d1459) (q (ReplayFast.packedGroup 6 0x1ad270dca6318ca291a70cc6a10d6927264e48b050e262bca70bc3e5100d38562b6801309a138360aa80b29b9f125427449cf939e282c18d89e6939f0cc418c89ea93931c3438e8af0938f288c53b8a4113622bd24dfca55133628a24d9c9f7012229424b1c9b312c526de249800e936b02b418349b38fea0e4451b861f14692606004898093630e4438e89af933626b661e87f4935300a4080499b83522dfa4c0c07712ff0bac174825f039125f615e832503520b5a4bdc3d10632107a4bcc5f112df1b543eb496782ce0cc4212496394da187c535495f9032373a485c27d1c1900964858024800f242c003403592de00d2426c96f1099251e4b78946927725bc49d48ad92de22b2435c99b10d5213e4cd884e9097266c425492593362492451c9b7114521264db884891f326dc47c48b3936e22ca445c9b7111522164db888490c726dc43146ab93921aaa4a6c9c912cd24e64e489389197272446548b1939222c2441c9c9110523564e388d490ff271c43f48c9938e232245bc9c7116d24764df891c9297273c4d64465939e1192026c9cf009924664e7896291ff273c47f425192320942482c9191209226648c889890f325e443c486f92f221ba4a0c97912bd151e4d4854690ef26a443b47bb936a1eea49fc9b30f7524764d787ba923726c43dd46ab92fa1aaa46ac97b0d55234e4c086aa914725fc355459f929a167a43fc94b0b3d151e4a0854690fb24fc2a344659236119243cc91d08c9094646a825090ef234c12841439146050a026c87d009921be43f804c806b21e401a486b90ee00d2012c86f004921a64348024909f21ac0124007909e001a426c84d000d212e4258006909321240034b598d422d6205cc3150171384e36b8bec9b0b0d1c6c24ca1905a3282694c6d51a51371612a8dc49c230d544b84db786a236da6b9c52b1ae5383e36b87d69c1b094c15b4e0b82ce0c9c2104e098032039a703c57509d138160ca81e89c071a6c34a817b0c0538064ec88049bff05e42294dfd82ea114a6fdc55b0a9a1ec26fcc7ab0a9e1eca6fbc31516a926564d48994939b27343e14df5803203a26f9c1c1043137c65d48d049bc70b5c471c9bf11c526464e7899090e7047c22648678c621d8401a88731392219c6f1871b0e3200926f7c4970d9927364e689ba9bdb16545554deb8afe1a6a6f4c0590189379e3b5876900791cce3988733005921c643880349bcb13442698457090d378e3fa83a3074218bc012427984f609e417b4de187da377e32688069bbb017c1d182d89bb7046c16c486d804a25bc4364dd98ca216542df4dd78e121b2a6eac70d0fe9374e30f8aac9ba31eac29887b093b715b44ed841c9b9f17843ea4b498bd21f52422c845000d0a8e1518025169223626e6c025090621a4491c9b71245372e136826b05ed37263dc8d0c92432724490495d937e25742e04dc78dc21f4a6e2c1970395370e00c80e09b8302444f94dbf98da1fd24e6c9cf139a1fd26dec147016936ee2fe87d696772cec01a4db98c7a200a6dbc1c312e136d631e85cc9b6712dc2e6488f911e03226d7c4a71b5d36c60a2811f02fd36be2af84e89b5b1b743e94dab8dae1f4a6d4c3830fe9369e3708d289b4b1b843eb4da38b2a2ab26d0c8350b021ec2627c7830fea2fa44d1474b892e1b1239fc73f189d1d263a4802b0e9524a64e389289b3f1adc35d86a30905367616183e506f1366e59c88051b330f5c5244d978052009c3a6440f82a6055c5b6440d881e00dc2064d9587da364e32d88069b23276c59c4d8f8c8a1a1c6c6c5390b7d362e0ab84109b131c343c04d8785d60b9c09480829b0b0fec05183069b071f943f68a7a9b0329cc1c58a8a9aff1b7468049ad935a1eea6bec1b70d8d35ee23f8a9e97672ecc2674c0f85521dbc3d846778cee303a6bcc5e5183935de203803c9aeb0af415d8a4696df176c2d84b5988fe2d645b74d178d422bea668ccd11a2e3432438c9c710e12d665ac89b09ae711a42894d7195b617c454c4d6f8f76345c2df4d6d806a025c43b899b111935ae15e82d69ad3205c3e84d6785421e224a9c9bf12a516f62de84d0930f26fc4c34893937e224a6b2c81b0fa9358e4188c289ac31b3c3eb4d5f93a224ce4df89329abb27446adc8ef05f123d648c88f49ab3070c1074d5786ba11226aacbab1005354e4d389129aa31d544024d4f93c21e1c4d3c9a9134d35363688c48976b190c695495792ae2ed416c4d4b87ae20126a4c70b19f1318e63188029a8f024418d8d0d07b6346417c4d458da21eca43ac8750069350e3aa87ae9a830f9416188071a7f348417c497792f225da69ec7090d8d34ee0ce8ce893b71e044ecc9d913b6268269cc07d01d134de1a780e69a6b0aec16b4d2f80ae34ba699c07705d934c60538c9086cf0d9c03e836a9a5f11bc2d94d2d8bd231ca695cb3d100524ae49580349a5317943eb4d2780c60b6a692c3db18ca348e17b8d2193be23be4df88ee9a3f06a416b8bad16f93476053834701cd346e1c283789a33257c4bc88f29357334417b89ad139e23b242ec85d13561eea68bc95b139e26b268ac1a905bd344e15081fa9a230cdc3e24d0f92b226e2686c0910b8121662e0885912bd341e68382d89a170a843c14d0987060b5a683c95911bd34163ab88029a0732245be4d0186b21f4a67fcc890d6d) (ReplayFast.packedGroup 6 0x3b0e05385ce92432484581864315a93ad6353859b129524864908b029d570e1416c491f8d0e3ad40af8871123d3a962ee85ae92432b8c7558375160228ec7648ec312423a92766c6c90d8a09840e34ecb994a160a752c8030eaa2a24752873b0f523294733492192423b261eb8ec3100d3b1e5118e9d16193b16150841e9d87277c760c8551d7f2bfc7448a1c924339a44908ad49cdf39bc2d749218b422bfc54487bf176a26e43ab8ba915fa201c70b86d1079e295c4908ebd868e3aee05383069d730e340d282d692431ab457f8ad5143a27f43758a9f065a1efc5da80130e7627044dc87550ec61d8442b89351752201c70b83e9166200d449088bd1d6a157c3d782931d6f07f40fd818503b13ad630e8de49d570dd47558b009d670a844b34eab9d562c0c56a8eb18c862b8a755ca3b16060af42ed87d10d9e3a944ef88e31d553abe53e834914953ab63678e990ada2bf2755c5db0faa0c3c754c7d116de16bc02b86bd05b23a9e1c187fc9d4b39a46828afc86eb0dd47304ea39722200a37ccae30de7186c559437586ea1be43798b009d43216c4f246f3960628ec3798ae29d3f39b45274e9d85420c9420f4e9b86c227f274cc6d5153d3a5e1b087d88de7391456286f315a93a2e16c83791c1610840858041025e39c607a8069110a227a735c3e505f11bce3798a1c9cc7277440146f38b2a0af42d086f307ae0c941c28c3913be27744f288e318c2247447f885b1ad60b642df85c106f2382c0cf803f08c603b473546f39cd2398c54486f315fa1cec36786c51cdf126c733cbc30ff91bce2ca85a11a0a1d5c4ef89dd13c2238c6308919134e16fc2e084a71cce1bcc54f85f1093239ba379c6a90d4e16543794e678d521a9c2ca86d5153e1bce2b687811cce1bcc07886129cdf1f6427683610035398e2ca82bd0b4235bc4a5885d12b6277446f85c1100e39c40ce8e691a0a2bf439d86cf0d8d1be62d083750d5a391437c8add15d6290c5898acd144a2c5c2ca82bd065a1f0c4dd89b9184e24644a58ba91cc51be651d86f91605399e42088810c42187473781a510c91be65628a1d1c8a3a2c37c89df10aa3a3a37cce671232309c3568aff15aa201c1f383e910061ed42d08e630fba2b9435386a90df21d84309887501e22122731c32d100e0f9c1f488030f6a1f0c4dc89590b7e170423185431ce221d40cf8e6311453a2e15e8e8b1446285c74ac5951d23252c6414e8b857a399c4a58e878b2a2b52733c9bb1d1d0dd61ba8aee9cc7212437c8e6686eb39842d08e451cc60dd456e8aeb14862c4c5668a25162e165474481a91d150dd6722837515962b3c50a8a33065a3a240d482bd137626e44c28c2717521f7416b880710062b1c1c7838d07d20f9c35087611cf31adc598871516950dd67228e87148a28dc5208a350b2a39e43df8bb5137626e448c894b12b22ea416482cb0b7e17044038543027a0f9c1ba88750c26117c4244e879c8a0af47438e9115be285c56d81a9065a3a244dd89b90fba26146138ba915ae1adc16b880710061d8438a8717071e3a4e1f483e716993a4615e859510ba26e474887bf14453a4615e859510ba26e4747caff1d130cb43e04e879d0e39143508e651d123a363ee8ad69d131a8474487dd143d3a2e4dd89b9184e25645d485bf0b8239c44034e898d423a2c19687c117563a22745c7dd160d3a260d486a10f6a16843ee8807160e0cb43e089bb1372309c4ac85bf1ce21702743c2bd14322b445748595065a1f043ee89bb15ca1a844a54e639c8a2b147318ad49d0b0b0c72b4e6d8faa0d241a789ee9cc72b8c7368b011cc628ea43bc1a7070e0a6c10d88769cc70f3c2ca82bd1cc6252c4ee8e83900e2c0a740c7090d6d39fe2fa8e7d869e1f52736ce6d147539e635087dd147939de0788b429cdb287473c82bd0b2a1684736885d127e252c46f894113ba17044038e769ca317d47284e7b8fba27fa73cc1a9057a16542d08e6d10ba24fc4a58d6f11be25044ee85c11ce239de4be8a93010e06a415e85950c4218747398a61062634340498d6b05b601a41c68e75910a21a2739c349060d39c609e83e71006150c4358871110e39be15e86210c3a21941c682dd1ad600fc19580689cdb398c5804e6b80d221044404e698fba2bea733c0470c2524ae1f388030a8624ac2584e658fba2c2a731c7dd1a2d39865598e5f95aa397630d8ae29cb70af44a54e5186c21f52079ce5101e521de38b88769cb30d3c3e94d6d87ce35b2445c88b10e9395e4a589dc9cab05a442788aa9ca70f5c605897c9ca322745984e4f8b2a1702726ce4d06660ca45044e4d941e0cb45164e4b93be2154724c7c11c8f391c190832d1451391e5048317141525f61c2897c9c8b39147238ad10ca22b02723c6430c8e2afa722caed159e18fc56f4e4385860bda720cae90c3e2b6a71fc54d0aae13ba2b5c3d10716107a2b2c56b0aca2d325f5cbeb19a938f603f83b905d138ee04885c49c7338e4505833713d538e6191832113cd38de52c871314a938d619b801303f938ce576861f15bd38c60a5817e9c5f1cfc016849b0d9538b6144828d033538ae2ab855308d938a62a685889c4f2b9430f8ad69c37366470d4e2587ae0f945244d99900e385c6cc4e1f9c3e388e585871315f1388670b8a5b1a0a296270fcb0b1c322be270ecd170e26))) (q (ReplayFast.packedGroup 6 0x2b127bdca4d14fe2ac45558a95069234a2481c6090c62240a7bac5db0bea27d2481c90313aa25dc4e58ba911c63ae41eb83e707d23dd472ac64b0a7a18bc72a86869eeb238c75c8c2b966218bc5a549038722238c6b5819f057a0b6475c83d707ce0fa431887f50c5e3de44328b4b109e2324453888702d201a40228871123a192c0fa837d120624144bb89e5185507d637a8224817f1824480897513a2277c7c988e511be239c5ab8857112e3dd431783910fea18c4304809b100625641c887f50c5e18c41f383e507d218244338de90a7a150c3ae86871566295c1eb83e707ca0fa41c881f5034a09247bd8ac50b8a02fc0fe4f7b8bb61f541a48a8883eb0af4432886d10d2226c45b88dd132e0a9439581a91ef62b142e285bf011602fc2cb80f503ea21240c6837c9ef7176c2d7846f03ee3dec35c4de987ce0fa44358b3111423e6204dc3e707ca0fa415e864b0c8e1a144358b31114222345a5824306fa03d404d8de89eeb18247c988df13a218bc1c887f50c62277c48083d707ce0fa47ba8f971ee6200c7ccc62f07221fd431883e707d20af45a5886704861ca41be80f50096000400186ab10b93e5e1eb83e707d2192c3238b3116961c6c3f48f2f15153e5652689f31eca2aaa7c9c9d11f0d133626689d11f23215475f4f8f89321b327c6c76104493afe3e18afe899b18c43178ebf11c624cc630885509993e2e2d88ab8899b0af475c884f110e0e4416c80571696266c1f383e90f862ae457a8b310c9616c42da846f09322a942b08f8b00b2004c7c184a909993e2e55c80691406011401f85dd0b822b2a7c4c8e7112e031a75fc6091f0e23a44e28ebe9f0f277c480862f0c620f9c1f482bd072235ac75c8f79033e2d2c436837d16622344325822510ce200a7c2c4990b5d3e0e6b58eb91f03067c5a14f7f8b32011c2e04f7d892616ba7bdc19103b13de615e8eb905b2213c02088a101e9167e00080050b3d3dce4ef8975114e3dcc5984f77970e3bd27bac9df12ea228444d886b114a192c7b9c53d02d21a1a7b8cd8500793dbe43688d10449008615e89d11396238c48e88fd06f20ddc0c986fb044a00840d280f51edb017416e4f6b857a0e447b48c1113be277447188ff1e223ae41bc86331ec6226c4324f69857a0e44435887111423da43fa86330c6a21945ceceb904862e7446f4f69857a27444e588e311fa3d8c1bc4f678df60892032c06505b93d962f48ec29ec70af478882d900ba03d27b0c3751ebf18b45714c038cb2300a7aec5430b7d3d6e2c68d6d0b813d6673689ea9d3f2d2474f4f57865a0af41c889bb13722fa461388ff0fea3bd46b58f1105b2149c0cf805d0b4a2194434884910ba226c46486a701ea3d56112837c9ea71a8451e4f51894e132a7a7c9391661211e7a6885d0d720b244234f4d8d4a1a8c4224f4b8c8e3c527a4c5230b553d1e2c885931089026e023809a9adb0fa46b64f4591da277417c880717af021c5eb4f43893a1b2a78bc3851e2d3d062c68ace9e7f2a4c1e88a6099e721746794f3d8bd239f279dcb3d100d218e23f85aa802f218c00b4f3985f2297279bc27516993cd622e894a9e672154480488b85f209e444580989e633c6411244c5898a1a1a797cac7169227fa796c47f0d752e0607a8b8104493cae4038f2987ae2a22793ca8b1a0a2a32792c6a1158d3c8e1b0834913d53c8636a87d096930d845a44f1f8f061e0414b85649e3b1a840d486b69e37227c45088cf044a212478cc5910d4e247278bc0631c1630b416c4f158b1a1702789c38502c21082788c2bd071e3c3e03282d89e1b052c2274f0b913a232c112837d008203d2784c01309a53c1e35087150dfd39e635087631cf13c160d48b871ad53c0e0d486ba86eb0dd4780c7df16013a2e4f2885b13ba23fc4ef88e3057a0f5c1c28e8a981b09d46064e71808239c277fcef706f13bf632b86551d6a1aa44228b3107ce3bee3b1880486eb0dd45714ef98eae2ce277bc90513c90dd61ba8eea9deb0cb475cc2bd1d713bce30d8ad49de30b6c2d3c7b50b4e1ae2777c56709a533660cf81a519b1225649a88949ddb2eb416d4eeb8de62b52774c5910b262102773c6cf14013a6e3ea8e9b15113b963ee8ab49dc7163c5594ee1814e038a1bac37515c53b7e31e808716d90dd61ba8a3a9dbb3ad44a58edb8b3a212276cc3d70666301a1bac3751da93b5e3ee8af08e5b1cb401289989dab39a458049219c9a1f021bac375143912ce3e08bab1c2d0dd6581892106ea12cc5804ed38ada1d5c3c04ecf8bb61f42259c4b315de06a43508ecf11ca2d5c35c846f15fe3b462ed85ae9d9f3b3c15e82db00ae2dbc57f4ecf861e2f8457f487f984e3a9c6b544b3857a16842dc832d0966190c56986a103521f044dd8985184e252c35b86b905ae0b6c02287150e2e116c1c7887f10c912ce25985d9065a0af43e089bb15de1a840d48d2e89670cb415e85a10b721f044dd89b9130a309c5d488071c2e200c1f483e707ae1d842598ad315321a840d4886b10ba1ae416d804508ea167a259c3cf065a1f044dd8c27138625dc4e08935130a0af475a8ecf09662a72767c32d057a1a840d4891f8d6e0b5c3848ea6896716842dc8a55150e2144493892d0966247c75e89fa923f004c48f84cf0ace121a697c985184e1ae469782da924324845714ec98bba) (q (ReplayFast.packedGroup 6 0x3fd627f86129d1b3a345804fef8026133a7f3c7611fdd3a3650e8ff5017e0cb47468fe7017e3fd4802416982d2402643588aa9ff714843434e8d900e0f5c7468ffaa00f004c7e65005900e0f5c7fdcffb15f93a361968cb91376309c6648f771006201c682875d0fbe3a32801c087018d400604588450b2e252c23185be9fff07841824e8d9f9e2d2c30e8e8c9ffb048402880809ff720ac5444fe78f8226ec4e18c2712ee3bd4401875d100e0f5c1f383e910d6376c4558fe69ff30af41c28e0b06f23fde47f890e9feb2c043218ff38fbe2b527f8c0fd001d376e15e8dda9fdf06a473c4fed949227bc7f5cec915013fa652d8ec91591303615e82d906f20ddc02e813b18193f967e78fe50a422d2a6edc38f1bb53f9e0b485650d0d3f964008fcf0f023f8e2938b4a9fc32cc47efc8cb04493f76235855109793f6e112837e9fb3067c16d4cc9857a0e3c6644f17857a3c5a7ebc89312e93f567618a029fa70cb43e18b5b1e213dde1968f769fa30e4c3fa824306ed3f3e1f483e716613f3629e854309a139ae1618e6a9f970f5c7e340bf817e28ea7e4c37706f60b2c07a4fc787163f160b384209f87150c6b64fc18c4a2aba7dfc61f142d02fe05f8ae29f7b26ec4dc88ff17520de4305880686eb23fc7d440bf817e3ee41ba4fbb900e27745f48ec09f73187c56a4fb78c3e3ed656d8cbd170e30547c34fb38c5a2aca7d8c62d1ba53ebe09b804701e902fe05f8b028ac3158425684d09f5b04f409980c89f5704e47bc4fa9808201141be894b04e607d205fc0bf15c53e9e15e83910fea149c5ce8f610222046c1bc8f9b85b2238c48048e1857a0e443fa852711c23d8408b811b1bba30d40654f618c6e213c4b448e1834a3ae412488e103f93cde08d8e1d970e0b62230c5270c6e25ac7bb8024817f3d841ba80bf08c22872481c2bd137626e461388ff175235ac1bb8805049a3cda230c2bd072238747cd830f06260cb4192832b1206201c4ef89dd11c6318447f837906ee2fa430482bd072218c43fa862f048611843ea8f959f2a3dd2230c60914ba2a3c5018869109e22144508fa708c22b2a7d3cec91d7619cc7d2c6711f430fe401e49038c8e240c7ba87d4920729744818a029f3718c47cb4ec18c623b02773c6311dcd3e5e30482bd07223e5c4e889cb11c623f45d482d906f2201c020864d01ea227c4428f7300d13e5e3048ec1857a0e443fa862f173a3b9c40389df13ba278c44988e311fe25dc6b582d906f20ddc5a58865109e067c0208f79128a2324443802f006204dc0978069044a1c3434380c9002615c270ec609057a0e4470e8ec106260c941958a4d14fe27cc5a48aab0c8e30e44ef89dd11c631845f488ff0c621fd41bc862f1f423e56432884f10d2226c44384619efe01a407a82dd026e067c2e285c108c22122760cec1149a18c430482bd07223e5440389df13ba238c47788ff05f20de409b862f1ef13e5630482bd0c8e3b9c7b98aab17d227cc2f48f449d83182415e83911d8218c47b9880713be2774745889311c623fc53f899b06f20d24558862f1ef21f4c09b812f01921b540098a949ee7192c32682bd07223b9c4e889cb11c623f45d482d906f20ddc402805918193b9e325864d057a0e443fa862f173a2d2c4368b31132e3b9c40289df13ba238c47f8f7906f13b9e15e83910ec609d43af83770e562404471899a973b0af45ce4ec1857a0e4476086471872277c4718c611d720b643188fa30c5e39d673a80689d8327cc17886091f2a2aac31e8b49100e3a2c53f4e1d8c12363e55c832d186f1f0415e8391137626e461388ff175218c41bc88070c5e19347bc40bf817e2872441c6ef1c39219e44488a7166205a46c7409b87ae0f9c1f482bd0722220c3e189bb1372270c5f48c2711fe2ea444b86310fea35ac16c862f049a016404d8b4b109e2194436880316622284464899710ce1d7407a872b06fa068c112488387221f0c4dd89b913862fa46138ba912ee18c43fa8d6b0c5e093472a40bf9ec20dd405f8ec115660f94195830f14ae0f5c1f383e9057a0e4473687d30bea17c47ba89f10c8e30dc4e889cb13aa238c6308ba912ee18bc3188e551f36069444182dd1f4601a261bc64707ae0f9c1f482bd072218c43fa862f1dce2d2c7b988e318c23e5c61b8f9a9f2f21b44cb8b4b1662191c433875d1f2e1caa773c7290e4a3b9c4fd4fa3807e16642e04e55969639545984d8f8d0e363c29c8599012e17127d0c7290e4a2ac455b8f9f8d9e2e7a7c9c0570b613b061ba8f61017e0cb455c832b1d823e4a7cec1a505b93e6e4538b3102d23e662b086869f2f06a439482dd1696213c59888870a8601a401f85c49f270f9452e8a0312060f9c1f489d113be200c4338f8d8fd22c1a481c63d0c8e3b2456540bf817e1332279c3490fa902fe30480bf12060e4415e88e305b201646ee8d6b033e3ae41f383e91f26274c4e5899511fa2ea427988030c5e3de4432837d11923e3443844f387ce0fa415e83910c96200443a8b3110922d2c78584f30e321a9c37e4f9387220af447182d900b2377402b899b1d7235ac1eb83e707ca0fa43fa862f1ef221944368f8310e2265c3258f9306fa24144f2880310ce1d743954f9391c63774317886510e2192c464819f03ea089448e88670dee165c230880313c2151c2b08f7b16de) (ReplayFast.packedGroup 6 0x7d60c981f49eb70af43058b6f06f2015c7cd4f1791c60b62773c6330c6a3e1c7494ec183523db47a64ead857a0e443c283e50c6618d47498f9d00ba3d6a745c5fd12dd02fe43688d107220af405f4e718722237c4748ba913ae200c3fa875d0c6618d47564e5587ce0fa47e78e9320163c2a04dc09b15c512a61f383e907220af41958fb71bba2dfc16c8fcf1ec221a40cf80590ac62124254901293ab3044402819f027609d44b1cb310eae3f7a04dca1d1e2e026c7d9406593962ea44028021857a272c47e837704ea0de44e888e3006a21ac59888d1114200842c98f4701ea067c03248cf8d8e1b2c36a849c8f0b0cac65a40bf96fe3eac7e6409b9e2e0e443f8809b057a02fc2d08785107a233c31e86430c9a191c4b189d51caa18c476089d11396238c47e82d91ce20de272ac32506263fb24eac32b0c62190c7b9496387ae38945418a810bb63b246c785cc919f16841c882bd119e3ca430f880713be277474588e317d227bc2fa8ec10b620c3c02b82dd03521f5c3678a86919f16841958f290c3e3eea433c5970b7d1e1604d8f1707220af405f883110ce18f432187851c8a2b642ed88cf13ee3b242d88a5100ae0f9418982d9184e3d12467c6430c96193419586311ee620044b18fcf13a2274c47189a71f6e3ae43918f1e8f0b20c43c28f95119e10543238f750c9619341c882bd0c5e18c434185b100ae275440289df13c2238c4d382d905ba07c43c349d587221d7c5988ee70fea27444e589d511c62ea44bb8f9d1ca93b9e3928b4a919f191c7ba86430c7a0af456488cf06263b9c7f4cbe91e893e561f28f949f6b1fa45634f958c8e18f44fe8ac51d92295a7c3c29d0e4a1e0a467cfe914011e16326864310620e4415e832b0c623e1c3c28ee713a2272c47188fd05b22dfc75c837906ee01640cf80f51142233c5d488050ebe1d5c1124785900218c4325862f0d063f3c7498fb7053a1c9447289a70f09363e5b68b6f009e363a7c3c32b0c6202dc32386430c7a2b247b985db0b9a2db41f28a5b015a363a433cf1710ce3ee2495c80707d2385c4958d6d0b8d258e1b6863112c618bc756c7251d2537a630f8ad890cf026c05f8831082a3c5c3048de91f6a277c4ee89e113c6238c6308be911fe269c4bb8afd202e0e443fa871d0e4a1c3431786310c12168415e88671d820de41bb8f950b62015c16e81f10b62015c16e819f0fae3dbc75687869edf1d7c7b7486787221fd4392862f0c620af41f483e710ce3dd42d8856500ae0b6416e81f10f0e1d747c3486787ce0f941f48b4b10cd405e2d0830f1e460f947604fcd86fa067c1124ead9d5a2bba7c3c3910c623e1a7dac83115fa3c6e6828eef8fd22bea6f4c609013602fc41885a11e2e0e4415e832b0c6237a44ef89dd11c62fa447f8b7f05b23ae476087f5033e015c02c862f07d20f9c5b78f7910ca0df446481f5044a252c3868ac90b2e3e0a6f4c09b1e2e02fc4188609100637a43ae8fb5100d37a64018e17100e0af4195839114b60d2478d8aa3002637a4471893316fe0b647e6819f00b23f3c4228fb708e23bba7dacfb511c63f3c3178fb69f6b0f9c1f48631072227447c3c7f510e218bc39288649bd324044e88f8711ca237c49a8fcd1bd13c6e2f8896f15fa26c45774f17943a026c05f8fb516020af441388231e2e3c6c54483d7070a0c94150841f1222243c48688e311fe2ea416c8d6b1d720de44038805182204340cf813b0c861d7c7b1c7571e162cc278dcab70c362b6278bc6091e2e405c4ef89dd13ca23fc42d8f1b20322a2269bc0a70bd234da78dc8e3057a2adc54683d7070a0c94789841f05b235ac1bc83771d720a54020819f1e363d8a80bc609057a405c795864d15120f5c1c283250542201420f875f0eae244448788e311fe3ae416c8d6b06f20ddc020810d033e2e0280bc609057a2adc5468a0107ae0e14192880718722014608863d15923d942f48a5b1e8a309c47f8f1118193fe62b687869e2f0cac7948a891e2e2aca7dacf011f6a2c027dbc32b19923ae45a54fb58b42026c05f882710463edc7fc89df13ba2794471885b202e3ed480cc3d71d3b0e1474e501791fe0af456c8a8d07ae0e141928421083e0b646b5837906ee3ae40b282950082067c03488811192210475a82249ff33edc05f809b1046209c15e8ff9202e0f5c1c283250542201c20f863d0c86391448889f716da23bc764808705f2294280bc0bf1f6a026a7fccad919ee2a327f5c3d7100d3ede05f809b104e3edc4f2885b20222a227dfc15f16993ede1958823104e3edc15e8807100a3044321864d15062b641c290111ff21d7c488886b11c6228466482d900b203d27cec2bd071a3e727dbc3d71f6b209c5444f978be23e12746c9ef1fd6366a6c7c5db16de16bc7fe808108ce186401487e90a2715442894c378e5e1b1204dc09b15fd240e4228fce81372b8c04d84cd865a287204dcbc11d1a13347df86090136201c608864d0f8218c41c889bb17d21fd43178902899b3a343168c37099a187c6c744cd9f6218b42664c379d1a3edc3218f971f6a30da7cbc6310b4213347cb4fb78b42201c2668fb6a02b232411250139696219459888410eba13dc2a3501187ae403e1c28e0a9d170c947454e8d9d1a403659e8afe9d1b3a34571500b8ad21c3c3c050058a3a184a746ce8d15fd)))) (q (q (ReplayFast.packedGroup 6 0x296479781a906260b6c02b80630b622ad27f2caef1a9306a46a44bb7976e16aa128c7dd208a1f7c4ef88ef11c627944f089dd0fba41ac4198fe504a217845624251934e10542798afb04a21d5c15e8a9f15aa295c8058eb507ca0c4c17c8e431d3602240e98cc916853f964ef89dd13c223bc3ee906b106610543408fe509e617ec2f68afb0eae27844d389df18c2238c4498a9f13fa2acc805832b20ed3f9615e8afb0eae295c1f2831305f2390c54f8ad5012602540ea81d31d6a3f94599507780c633247db8f151936229c047816ca0d73c8457781a90fba411468b89df130e1adc826c70b15f541166828afa9e4320cc2fb8f20a07f17b43ea4017802e287281ec9430add40e63358f298cce00f2772cccf13ab31346824017802e411c15e8f28890b27548214017802e40e457e8b011ee641142428afe9daf06a415e8eb91e220b6c5a5805d209a3d344b6cb571235132e75c9078890b18f400f832d0f8226ec4e089b9184e24d45d4906b20ea40f42428757100a2ce41f4896d1586295468e8ed7153a132c5584ed78bae32842d885cf015a02024b6c32d0f8226ec4c88f0506de2d9a242c32d0f82270481e89b9175241d449a89bb184e3b5c242903f100a2ce41f48ee509973bd419686811e2225b429e85410b7a132c009847f13f62b0c68e8a549dcb0cb43e089bb184e3b5c772503f865a1f044dd8c271dae26e45d490751dea1a042a290670cae41e419687c11376309c77a898515623c14598838f16961c7c23e8f02890b0af46138985153a121454a4ed7865a0af476b81a905b6015c3ee85b10bae2b1a81ec32d0f8226e45d490751376309c77a89c1126a269c83b8757100a2ce41f4907f207a402c84087df207d40f63ef903ca103195419687c113722ea483a89bb184e3bd43409079155629345988d1d1f6e27ca81fcef5065a1a0481f8a51155a347478889f712da004c2de503d95322a5432a903ca0ff1d5c31e82bd0fbe39bc54b8abf20161954749838f19920b644fa907d80ae41ee2f785b0a0ef18f483b86810fba419c55a86550cae41e6788896ca0ef1f747378ac6a0eb0f9c839c75f100939be2eb8e6f19422fbe3a28beea0e311fc667506f93e641b60bd8347089941ae3ef832d0f8226e45d486510c7a419c3ab88050cb226ec6138ef51386225c4e08935134e10543408a9920163a4c2928fd313ee2ab4834c17b0bde1a62833c7dd0fbe2b5a831c32b0626280c68e8a5ca0bb24dc4735057824a1a7a7f2c563095a13e42a34d1d82f6178c68e4017a0ae2bf400b8afe9dfb268c3c049258d42217200bcb011ee6005c49244858352413416d85a7090a252a492cf730c7a0af419687c1137627044d389b91752309c77a89251e223fcc2c78fe50bbe252c4e185cf010e416c77e8e68a0b7163c15e805d01e221ba7f2c6550fba2b1c3ab8fe5100940fe3ef8abe924b0cb43e089bb184e261415e892503520b6c02b8b470fba352455a4b478bd616c2492caef20762aca00bc32d057a1f044dd8c27130a130c340865120b616344a5801703524134242c6a30d4a2d1a00bc32d0f8226ec15e858d1296309c78886511762121419687c11376309c77a89b9175227044d3903f002e18ee3ab8804802f194432c865b065a1f044dd8c271dea26e45d489c110ae269c47f8bb1207e20143af8016890b163403185ab08ba148c242863b124a25a282dc32d0f8226ec61382bd20ba418c82d50658a3e3a4a831c5eb0fbe2b4c830c1a920bf3e4c16d505da076416e3ef8aaca0b307f40fc826b0549415e57e8b01208b411457f5055804a2522827c61301e203b43118b4284a30e340d2829d04361c441284b47857a3ae478882db168e2192826c4810e3e3c0a822c32d0f8226e45d48d051cd140e615e8f732072411c794d04d209e3ca454783d720893ca63e089c510b630367948c0ca0a73b0c524496d90d62cc44b6865d0c462d2a828c13b12c5413e82382bd161a2a341eb83850f8226ec4dc8c2711fe2ea475c8cc505b20de41bb8c11100a067c09d8041021a09d401a886b1662211446888a1044a3ad407a504da08e4124544904b87ae410c7508806a0932c3476c8a8c8b7b14f42a084d08a4b33240098eb90cb6196429288050ebe21ac59888ab1f6e05b42b485bd019114964008e930ad21e042928f08a08f0cb41928a8e981b410c544401790ea005c60650459d8e0e144eac911121e243447188ff17523ae46b5837913aa0dda821c3851d89410653f897d15613f6e4be8ad29e9306341124c0d9662232c44e8ef5065a0af42c68f11181a21745a58f49057a0b5402e81f901ea06447ed503f8cb2309c81ecf111fc940ee2f58f849d8f2a3c1c28ec6a07320b4580503786623f2a6a7c75f052e353a81ad02d205d3efe2b6862f0d0e18c47df50338e4a40c614e8788a05f18c43178864a05b0e4c815c7250fe940a6438887511ae22ec8128eb6a04f09343fa5025854a09241c987f4a0470f9c1f488511d26267c1c9876520431c6c3fa4d4f9a9e201280fc0970b81407619881670845406e2f38ec2a02f11a4295849e9ee73dcc51d4fc587ae3f12804c4ab0b7d3fb635388489fbf2d6c7444fcd8956219a7ddc4991f353eae02b85b49f3717642d74f95807e02627c3c5dd0b613dce04d8b028e0b264448c86130f6a1c127b6d00902d5) (q (ReplayFast.packedGroup 6 0x2a9450180591f6e2124391856908e21fd46af8f089fbf0e4419687c11eee3d8c4dd89b917d22ea43fa8807100641d46ed872307d21d745a64f8b87222c341968f051d123ddc4dd89b917d2309c5d487f5100e200c6ed85271d2621b43b089970e551dee823904920963d8c54787c113722ea4403877b10052e36501817b1cd924ae1f383e91d121bee3128f568b8f005c1c882bd1ee61a0437d85c71256201c4ef89dd1186238c5f488ff0fea40b41bb83790e121c8c38e870d1a9e0cb4195831315962bd45018a5d20c605ec053801f1cda308c02b8adb05ba18940ce8b8d1571353e08882bd07222dfc16c819f1696219442789451192221c112802f00660a5c6a782711ef215bc0fd862500263aa2495c3cf07ca24ac187832d06562b2c52e8ebb14053ab625b800e92570f9c1c882bd1ec60b6475c80571256277c4ee885517d223fc3e087f51bb61c8c38680bf0c4a3e2a495cf6310062bfc3bdc75d1d720e443e089bb17d21fd46ed87231d25171e7b980170df60e4415e877b065a0cac1898a0302f624ac40389df13ba2fa447f87f5205a0ddc1bc87230e1a04445a58865160e2224770809798c2165407780f1123a025c0c985c708c62102495c77b065a24ac46f88e91752275c4018d05205a1d745838f851dc124ae1f383e90ef60cb41958a0306260c3c1c882bd1d5a2ae42c6892b13be27744f08c6117d223fc4d387f5205a3ea431a86330e1a1d74427886d114222344688fe50c4a3f7c16e4fe58b1a017480f4fdf857a067c0f882250f0e0df429c8faf0b8d24ae2c682bd10061d747ce805700ba03a46b6801f09863ea44e88c61123a171c231892a9f5340b47c84f9d9f3a3e4631a86331d253ab63bd832d0656280c1878391057a16847568adb1f2227744f08be911fe269c3fa902d0c5218ac384871d1f0a21944278af50eba23244438fdf05ba01a40008fa89fbf06740f886cb0f0e12642b18aa49f231654401875d1f22015c07180870b82256c5f48fc3a05a3e127c8cf9d1f0b18a43158e929d5b0cb42d8805705ba06740d48af51f0a3ab44ee8be90fea1c2437586c69d5b34147c6477b87220af47b182d91d72132c355880713be2774630885511fe1f041bc8ab90c6a18cc2d2862510ca170444d8fae8d573ab42ca86ab13be21543bd46ab96fe067c75c89b10d561dee3e0862515711aae401875d1f9e232c68283e707d20af41c882d9137627045f4894b0fea1aac2318ddb0c521dec1ba90129d5b0f9c75c83911d5a277c4ee885517d223fc3e087f5157218d4319870d017d3ab6401875d1a0a0f9c1f48b7f033e3ae47e78f9112b626ec3e08ead15713e8e48289d69f230af41c882d911fe376c7854f638722237c4748ba913ae271440388031a0a1fd481687c10eba2c1c3918e930c563b863f48ada9daf3e444ef4ea981e203b40344c0d807202ca37dcb0d065a303456486fb156e2e1c1968391057a0b643c28057140205ec73684b314b539b61a38ee0996b0e44638c2bd1fbe3e22606c32d07220af437d8ab70b1a3a244dd89b9184e25645d482d90f0a3c547d185bf100e385c7e188028df73f7c19684cb87220af47c444858b2a0cb43e089bb13722fa44ac8ba90b7e200c08d8629095a408a00bc017143909461938cb4802f005c15e8f7304a2132c37d8b0f15220f5c1c2832509091bee15e8afd0df617ec2f685e10fbe3d8c5408aab13ea0e141928d5b185a1e1237dcafd104a1f7c63886fb184e243c6064d5b87ae410a37dcf63104a0af456a86550cae1bec75490410b1e356c1eb838512fa410c16c878515862444486805d13f623bc5d48f3d100a222c52a4d5b857a2a1c0d48ed705b622245988fcf00c6017404c90751cda277c6ad8a489d530af475483851f133e4c16c4ea9a0c22a1a37dc6570caa3ae415e8ea91566163c54483d7070a410c6b58911121e24340cf891d11fe2ea41bb9075100a1bec7f04ea9857a2b144128ea89ec70af432d86590ca22a0c1eb8385064a410c488890f121a238c47f8ba91ad60b6475c837920ea20140cf810d1ec5132e2658b009e5f20cc0bd86989cdf135c233849e9cd339bc598498f80c60cac7888fb702da15a423d8c9b112b225478444cb89962bf243dcab51542163403188628997132c2f08ac50ca23fca265c833057a13cc265898f06260af441984f309963e2473489df130e238c7f2887a9cd30af441984f30996263c59c87571cd121ee3ee8f2e8cbb21ec32e498f94aa41ac3ee8a590eae1a843858d49131e260a7c4c2bd0cb61964328906b07ca3e244ef88ef05f2390c2dd809303aa074c48e906720ff1a9c5994f898ca22ce43ab90669cdf3d3442e44cb906631c4419863d09e60af426589df11de39bc7c483e505f2021c2e78ac49f1320cc791c4f314ad39be477865b0cb21944833906b07ca0be472185bb012607540e988751fda2472265c7dd1e4218f441984f30d0241d483f86550cae194457d87571672292c5278e6f0b9e1f5452680871e46004c0318f89099541fe8338757167241ae3ef8a5084a30944835507980261634031832b057a254c44988e3123a16ac06382db19923ae423d845d01163e02835d06b15f941de34c869f0a9a1612835ca8920970c948254251802e3dcc57e825116012ee623f8bb899572bc44ff8cab15693cbe41984f315e2) (ReplayFast.packedGroup 6 0x225c4528c9b0c6a05b2019c391057a00cc2fd85ed0bc217dc0868375100e277c4ee88e318c22fa447f87f5205a0ddc1bc87230e1a044442788a10efe0cac4f989f50c4a3d8a3bfc2bd0722044443688d110d22dfc16c819f008208940178f79109218943068aab20122a521bac375065627cc4fa8d6d13e10dd615e839106ea27444e588e317522acc3c2895d13e90dd61c887f50e1a1c8c81689b112c60dd4312898e8a8f032427bc89912c10dd64f98a9510d23a4c00989230eba158c401892f1bc904361c882bd14022adc5648aa306561e142c690790026239446f89d113be215c4ac88071c2e200c2df83e907ce0f5c2a1902880670e4415e88a3021a201c4ef89dd13c22fa447f89a70fea40b41bb83790e461c341ba8032895303d400188d484e3238c0cf819305ba169448e403391c60af41c882d916fe067c08888c30d02213c4368b4b110e23444a28225005e00cc3af829704e23de43128ea90f0e07ec009856e821b228c0868375a0960cac74d8833151104361f383e907220af41ba89d11396238c47e8ba916fe0b6475c88031a0a067c3ae8b31119608941be810d169618a4785437587221fd43868723205a412c1f289b107ce0af434089631d26213c434886d0eba221c45d88d11006277c4ee89e11186238c63088ff16fe0b6405f819f00ae0dd4312884900d2166c27b84a9123a118c2a381d90efe07ec05d85c31ef62dbc540821d149d263e1c887f5205a1c344b1872307ce3e44738875d017e3bdc401496387ce0fa415e8ddb0222239446f885711fa2ea41be88030eba1df47f0819f031a07da451c391057a1a043bd880713be27745f488ff0fea3f441bb8379114611c6192831308e1228e088852710da265c43488e307220af44cd8b7f05b21cac0cf80410dea212476e8f191ec11dee1f283d708e3296c546821d906613ca04bc01707223dcc04b877b1a9e258c4c789c708e20cac50185e30bde2b2c55c865b0cb20196032858d07220af43fa902d0c6a18cc38e870d109e21a45a588a1166241d44ef89dd123a23fc1bb8379043a03d400188a2938f353c4c78391057a19447638acb13a2178c2eb88e314061e1455c44719a9e263c1c882bd138e27444e588e311fa2ea46c48b7f05b20de483a8c111572067c09d84711661271e6a7898f07220af43408fa70c6a18cc6c488df0f0a3bfc501865b0bc62b2a4c7c801131e271c1958a030bc617bc5658ab90cb230d67d489d3134e3b9a4c7c3d707ce0fa434086550ca23f3c4388acb114a177c2f185d7154a280c55c898f171b30f47d449c790020e4415e89c713a2274c4e588e3134e23f45bf82d91d72067c5c68ab90f0a3c4450185f90bc62a9456586591ca92e362eb8d5f0cb22b2a4e3c3d707d20e4415e86810fea40b439189c71f5218d432c884f159622ac2ef85e302da2a9450180630f0a30d464d49c78d022ae42f585ef154a280c00988e092c71dec6a7863d138e258c195831314062974736865117193ce625c803c9cdb1dec6a78adb1cda272c5d488050eae3e32736cadb07221fd43868f8c92c7271c3bd8391057a39b432a86571d8e27444e588e311fa2ea45bf8eb906ee41d4402819f12c53b1e32b865507220af4816860b0c5218ac1bc8b4b120a2cc44f290749cdb1dec6a78391057a39b44e889cb11c6362416c8f93157139b63bd8d4f07220af434087f51f4e1c8c31a8d89121a237c76382d90f0a015c501817b1dfe04ec32d813f06f22b2c4808e6d11de3ce277fc391057a3dac7bc8eff20e936261c882bd11fa2ea41bc9075182204ec7b449c78ef6353c31e83e514ba271c1958a031d862b2c328877b1a9e0cac5018f5513a6269c1eb8a8f02f6200431e8adb0d2e157c6c44f578e3a1e026c4c7e91b122c1a7aac3911ea92e367618aca938f1dec6a7839106da271c5c688e913ae3d563fa902d0e1a3e3456d86551f092e366a783d7151e0f9452e88010c7a0e4415e868116fe0b640cf80571eaa274c4e589a71eae19543288fcf15963dbc55c878517193dbe7648a030b663edc24c8723154a15a43c04f5791fa0af416c80571d720f5c54783e514ba0f9c1f485b115721e14788805d140605ec7368acb0cb216347e7885d1e161a9c4224f559d720f9452e863d07220af43fa8ddb0e46213c74989690caa196431b8acb0f0a3f526a7c391057a0cb43e089bb13722fa461388ff17521fd481682d720ea376c391870d033e353c1bb8f6f1009353e6ed82bd0722219405f88c90c163d523bdc391057a1a04586832d1e0a3a247bb89bb13722fa461388ff17521fd46ed852710da265c39585c70d570ddc37888048b8f26ec5f483910fea149c613832d1bb60fa41f38e930caa3d5c2304097802e0e4415e8f730d021dec2e38f8b1fbe1aac40389df13ba230c4718c6117d223fc3fa902d06ee0de4391870d02222d2c43288891136353c19583131406178c2f78acb1572025c7b1cfaf1e291aae7ef86ab0656280c2fc85e30bde2a945658ab91adb16344ae89df13ba31845f485bf095a3ea24aece710b1a0f94401875d1f3a3ea402e89d11ada2572355cfdf07220af47b18b7f05b2067c35585eb0bae17bc5528acb1406004c6af875d0ac612b4401892f09a1357e1f383e91f9e11c623888748d570e4415e8ab90d561e1456585e3140511c61c885eb0bde))) (q (q (ReplayFast.packedGroup 6 0xaf44dc8ba912b224644c28f7707d2200c28e81a90d760b6c23780571fce16d455a451d95622b4c2eb851d15850b560f88f7305aa2bfc1eb83e5079e0af41b6832d0c720e0c08688d514be2a445028835136305ec1a3845104b60f34094869f01d2160400f48d5857a0cb41c1810d1e0a0f5c46a8829150e27ec5e1817b133f15fc34f48d5865a0f5c54487c110521cec4dc8ba9178615fc34a869f0c7a10fc6a188028c730cb41eb83e5079e0af431c8f05021a235441488cb131f2a1c52a906d13f518e631c8b00908f3a4c7e785231e8e16aa2d3c8350b4e1cfa31cc77907ca0f9c1eb838d0952263a2d3c1790c7112a619682bd03521f044dd89c113722614613885705b601742d38847129622e446c86a50951263e41483d708e218f44658a871942259661087fc92bb13d45a648cb905222ae39d87fc88e30cb43e0882906e20e341c789bb137224645d488030ffa1f7c3ee873b15a62bc42c78761200a3a4a16ac3d707ca0f3c0f88f7305aa2c4c55c8a5d151e20a42d8847117860efc2bf869f087605ec1838765809e0202238c8290ffa1d9461042d583e23dcc23882d51565216640087df0fba2ab455a86551e0e3a4a16ac32d18e20cb41eb83e707ca0fa41e7838f071a0b540d487c113760af4613905e85ab0e0c31e832d0ef21a044658af711aa02dc00d8859154e004c3e089c11372270c42b89351752225c2de886b006a22ac46e816d054a032c16a8e34919720a42d88699188e1ff2238c32d07ae0f941e781f11ee611c478288cb1576293453f8ab110521cec3ee8cdb178615fc34f8695087610fc18287af051a156c3bb494d80f616c2497c0571c39235652f8a91140a20d483648cb865a31c244cc2af0f5d21662c08b988a8716542e085bf2002150c7e74471865a30542384765824a18e622787a10d3d149655d89f3149a29fc414906c88e3277c401899312ca0dbc1b8838d071e0f9c1f4877908e214947498851133e40143da876509ea149c381452593be200c3b08ed48a3b16542df86130a861474749447190060e3c34084711f9e253431c44a983b20a940fb44718ec2419c58041f1802e2872086c06319722d6c16c40bf830e08fc11240978eba12b463140658962170a019c18b035d00862c68858802f005c7b98681012e00cc08680bf004217ec2f685e10bee0af41c881f1065627cc4fa84710cb6194403242719792272a0f8c1f107220af44ae86250c6618d446f878513ea196c77f41f183e2263c46540218a4a0c941958313125e0e4415e802103521c743fa89d11396261c47188fd17521adc1bc9075182204ec7608b3080431494192832b062624bc1c882bd04e2272c47e8ba906f22014608813b0c160082138c525064a0c4c195892f0c7a0e4415e87f5205a3b1c31986350e1a213c5a588651142226432d86590b1a2cc483a89df13ba247447f837706f209c42544899913223548298a80925f22644978ab2931f0e4415e8be911fe1fd48168ec706f21c8c4b1c1111ec124be4518a888a4b14944ae890d11be356c497495d8c4a3622497c5250c6a18cc1c88625057a1e1477f813b0cb604fc1bc890111de0be446a8a889197243c6ad477b833a34f2292c391057a1a04292877b13a2272c47188fd17522dfc75c837706f241d4402819f20a11dee7638fa68a4b19546088c6d1f4d02fe086803307220af43408801017e17ec2f685e10bee149419589f308e230d2292c2bd07220f5c0f88471171a3ae47c844718cb2150429d8c9d13ea004c3c2905d09a107c64f98aab152a194400988e113a2274c4e5889311c624cc4d38ba90a4902fe019810d03e211c44e58ba913a6269c05f832b07ae0f9444c88cb0e1a18f43128f2f0ef5232e40087810a7a3b9a05fc3e708e227444e588fd057a0e4447182d900ba3ae478886250c6602fc78c8f8288e30f5c1f283910fea189438684710ef70f5c54587e9150511c641988cb09e61fa452c41f1821a00cc23883d707ca0cac400863d07220af444c877f12ba27444e989cb11c6269c5d4892f0ca2232c2d8805705ba07c462787870e1a157c3bd896190661a524aec3e507ae18f41c886810fea40b4391870d06ea18ac4658f2f0ef70f5c3f48a8a88e300cc1eb83e5021a0e4415e89b10efe1dec238492f9d1a235644c88331d3d232e541821d14a111c61f283d70efe0f9c31e8391057a1a043fa902d0e461c341ba81090c56376c08d81170222237c47388fd112e0df423886591f9e232c1128183032621742dd85b10b5e031444c8071114626dc54348a39066394244cc9ef10663d623bfca7f043a2932238c47116de2db402780811d923cbc71244719f6a2afa1bacf610caa3a4a086c033021a0dd42fd85ed14022adc195877e86eb0dd4238877f87220af43bf89d11396238c47e8ba916fe0b6475c837706f22014608819f00ba04ec13a8875006a21244688f308eff0e4415e87f50c6618d45ce886d1696265c3bf872b1336237c47e8ba906ee0de44028c11027609d4598477f857a1aac4718f1905b201747c146ab9202277c3554375956e0dd4192832b06262a345008a5b106639fa1bacab707220af434083750ef727444718f8886eb2adc1c88fa70ca23d6c564410d80660e4415e868107d20f9c1eb877b0bf617b42f085f714022adc5648aa30f0a018c32c88e710e2) (ReplayFast.packedGroup 6 0x150e0a680b08a4b050459842fb85f209dc17d44cb8b2e12ac2e144a980b20b0416c448590623e7a230ce3d16e10dd635f86c10a690b5624a8f9a833f0b540f887791ee6067c254846115fe24ac292837488c30db43f883c7106a2bfc1f383e90ef23a2426586fb06eb3a244dd8c27065a2fa46ed82bd07220b643fa8f770d02150c1ba85e30bde2aac54a84610b8e12121bac5431d1226ec5f483910fea149c613832d1bb60af416c8f770d0227cc4f885d706ea118424289f48a8717e42f589f289970e4474489bb17d21fd438489b917523ddc34085bd0b021b443d487550b8e200a254c1f11ee60db416a87f1033e0f1c41a839107ca0f3c25488590a86132c52e4859895207c47b9836d05aa1fc40cf83c7106a0e441f283cf14aa132e26589b11175132e26584a983e23dcc1b682d50fe2067c1e3883507ca0f3c42c84a914ba26c450144a985aa24ac196885903e23dcc1b682d50fe2067c1e3883507ca0f3c254801f196a0f1c52689f3068e05ec22880e904b604a41e644a983e23dcc1b687f1078e20d41c882bd0b0212a44e888e305b2015c63d89f302f61a7a42ccaff06da0b543f8819f078e21642de48cb8cce314242cc0b700360cac65e839103e23dcc3fa870910b1067e16a839103e20af47b9819f11aa0f5c1f283cf1256232a46ac32b021a2bfa465ca8f106a2352254cf7303e220d42c083910fea1c2434f817b003621620cfc2d503e23dcc0cf84a89177280c4fd8543865a3c12292c39107ae0f9c15e86810656240c2f585d711b2266c75c82d915ea2a745618e89002626ec2e38be9090a23820cfc3d7033e2a3c53f85ef0bd616f44f7419f87220f941e78779057a1a0441a819f1176232c46a85ef0bd6175c7448f7713e227d44dd85c717d2309c3fa82d91bb61214230419f87220af4340832b131e2ae47448f770b8e26ec4dc852517d2309c4ac8ba90bbe1fd46648b7f10062aac230819f0a85263e2f58aff0b7b0cac1c883e707d23a247bb89bb138226e45f48c27126a2ea43fa8cc90a4e2a7c009898f100616f41c88e8913762fa43fa85271eee3a4a4c7d007169912a61eb8a8903e23dcc41a82d507220f5c1f283cf0952132c4c788cb1e0a2352265c4cb05a923661958391057a239446f88e910ae23f44eb89c50fea149c3e08aa515ea004c0d48cd50e5207e40fe902511ae23644648b4b02223d241be490395723c1455844cb8656132c47489c51d7d132e195899b15dd12a60f88f73106a0b541f283cf095222ec46588d50f8226ec61384ca91ab29748368a0291970c3c196844d02f6280a45dd06f149912a625488e9138a3a3a455c579191d21ee2e8855718a1216641a85810da213bc34f87b30f521564423c1730eff0aac01e44a99ee607c419582d507220af43408b7f1d720b640ce8057095216c429245a78ab23142292c32b15722a5400987c3137627044dc85c717d224d45d4880311c2401c7c244a9879e1b442d386c685ab07c47b982d509522c02268c5ed09e512a61eb83e5057a12a41c184d10a4a17ec2f085f70efe27bc5408a7d00c61e142c688e7177616ac237847f150e1cec36786c48eff0f3c2fb85e10bf60e0c34087df17861f743bf884711be239c5dd889710b227ec4fb89ff0b1e249242cc5a10656018c42c88ab10ba1a8443d8ac691571ed42c68d1f1939216652a8a9d0692004c8018306908f16843c28cab13f627dc4f886a103522df42c7896c8eff20bc36787d30872310a268c4a909a20f5c544882f178615fc34f843b0fa912a61eb83e5057a12a429285fb0bc217dc3bf89ef150229f419580630b1a211c54381a91771211e41788aa8eff0f3c2fb882f0ffa20bc3ee87df11961c246108179089a0d247578a5514a22d6452c452587ae2a2441783e51e4512a625484d18bda2aca254c82f0efe16c43fe8c210fa20494238c79b0d3d0b561eb83e503e21de415e8f7305aa11c41c184d114be2a44589832d1d1226ec4dc8c2712b20b5c16c819f00ae12a455d810d00ba28142fc85e302f60d1c00f8aa7159a03842c680871e2a170c32c84ab120512a674489b91752270449a88571376309c7bb832d0bde281466484a889a32bfc26883d715120cb415e83831d1226ec6138fd305ae26e41c187dd1786146415e82d900ba33647c1885d0d4e2bea268c383065a0af474489bb184e0b5c0cf89b91752256478284d11562175c2f787df158627ec56988d50a86200a268c3d707060cb415e8e891376309c16b819d0e7613443658ab30bde126c5e189ee8a3b195440144d195120efc1de87dd0fbe0af41c18c2705b201646648bc31c5e14645568ab51d6a3e0a238c471160112a61eb83e707ca0fa42f585d7154e2b3400984a9095a21d401a88bb11ba0a9475b44a989a2133c29e906488e32bfc28e877907ca0f9c1eb8f7709523f4c19682bd1d1226ec5d88829079e1ff43ef87dd0e762b4c578898f0b1e018c086894b08e21aa432a88468a3b232c74489bb130a20a41eb83e5079e1ff43ef87dd0e121474292898f0bde3c7473d451d865a0af474489bb184e26e45d489590a3a3c1416b8ab115a623540cf85d71006150c561451d865a3a244dd8c27199226444c28f77057a0dc41b7851d11aa06a435d8859136f0b6c2378faa91ab2ac456985d70c731944561451d865a3a244dd8c271992)) (q (ReplayFast.packedGroup 6 0xf6c05c8c64a2530e443fa512783860d44173512587b64222891c8311d2d448640d8e50a23f0c4c0d48f03175a35aa88ec1970391446e0e482eca23301f42da511787063a3288ac1dd060933ae1e88ceaa2270d5c2f9807d1be9444600481951b0d443e1fe8ca2a21b1a843858cfe8d7f0e4c35f510b930a1ad26fbc2bb1bed44267288c290101441e0058080a20b163442e41d991720762881c249049e10927ccc64b1f31440632690ff87be201a87ec7130d42335435b90fb870643e60ce82e6a1ef06540e450f586661f02879c72110c943c64ef8c611e2938063ab8e011a1543be3218c64a1db31847b750eb822e1082874c5ef1a71439e1cd82bb05b1439631586291695438e00481009b531c246d450e1900e04f609e85c0a1bf0d3c3eb48678532219a86ec6690d2d083636286cb041a1baa6a8c3cf1aa1436e3af83eb87d6201286cc06305bd435e047865b0b813d762a28f5c980725645d48c02a1ab06f4176490980260cc448450d387161fd2868c39d083d14ee29d85450f01433e3ab8d4aa19b0f6c5aa50cb85421092864c2eb009e361a863c249083d43161868205060d430e3df8b5d0d71430638986b6a17f309c1d1811b05bd42f65ab89d3166d25b62b6847f0f0225b435a50bb929642e64768b54a16f165472b8fa683a30a5c0e881fa9fb30afc7ec50b597523002859c0e901ce013c05a50b180fa16c25e4c4ef179213c2119c3f1067a009c8578121024a0e0422487eb04fa08cc17350af867a0ba2856c2b10f5532be0d48caf12f942ae36e834d0fa542a638586fca05340a418450a78016020a7fbcff706ed41ce17582e7025241ca852c2e721470ec41d9802ca1430bac17386c70d9204a4299907384c600b2136c26d20e53b6e2cd8edaa13f18643f68145023e0402079c61302720444079509d8b1e2cb284dc7fd0b6a1b0c17650998b0217ac34a4ce58e4e339284bc831055e112a84ac82b05621eca342c6851831424e4028c111f3a09bc59850918b0220d434f508f804a2664395508d8d5e2362845c7c116ba333a844c2bb06220bda843c153016542160948080a1072b14840c2f9012227f2433c29f1699115e22b8866a0f314cc24f506f8ca2200a836c6a11d2141ae2958510856f096c15b506782460402832c6431e75418e59e8c38846309541185061877610c409282e8a0bb049422750538fb61f8420950518c8612ca6acc3511ab1149629d8524a0930ba417683590391170e2c68d468a83170c2a085c0a08f069c0d08b42a087068c15f82daa0830244062502b8db64012814cf85060d25560318954a04b1b743ec44d190661342811c6dd1705407e3288ed8a027004c7848f77099d40263288d04976f1e3434d495588fe25545db5007904a40162fb87d0a007165431f85bea003021c1864ff985960dda7f3c29b034e07da623c581188d3f9632b88069fc305cc2284fdf84fe11427dbc5951f6d2ede0d48bb70f6e2df27eac14708a1132626487889fa70a4c20f4c6f810e31ba7dbc6510b813ed629e85729f57021c1e783069f530f7c5a64fa78ca2201a7cfc5950c7e17027cec133026a201a7c8c347014e30ea7c6c0a70bc6308a7c5c1e3006e02ca7c2c28b03c53e06150839b189d3dee20f87f51ef32fa4487459382e61a5a13bc2770b25063e0c7818505ad164e135841e858f0b1c2c9894a9eef14e42b94cc181223c52478c01311e223cc49a889712823c240648f150abe056c6604f6f93be319a7b5c2a11ff10e5e1cb82d7048b091420f4f69847e2d0a7b1c5dd0b653d6e45981ae9eb30e6c20f4f55834a3e02787c3991e1d30663e18c1908413d2632c84ad0b7d331e18883d1198d3d1e4038c110cb904361cd810c9e6318fc68644c780c616344ab82d911be239c4ac8897098d3cbe36e83649e4720c436d87d89e3b1d844384f198a7a15ba1f6c3ed05f204fc4034f138e4e148c7814f0b874240aa783c3ed1e0b023417c45698ad22d32687cd0f0b850e9e1d3884f120d32364158c8c9dff11fc4ab442785d6109c176445988b213f2773c6a116593b7604a85c09dab213c48383a49d8f21744dc4ec187aa3c4a6efc3e91bbd3afe197810c822b108c08a841e9d3f1d743258802812f196404b4e9b87222732747c1df07f20c2a746c8530fe939ee1f58279100939c61ed82f69cdb165459645a98b520b6a67ec32d03521a8467e4e5582f611426c4c1a919f935b62f08d5f906630a248ac9371229357635186a510812ede0d48bb69ab7269c3c14bb788fe2df416d87b5176d353e1b187d49a8713dc0634d3d8d361f2434b49ad935a0b624bdc2a112f5341e2c680631a0e343268fc0e901ca051c0c04cf9890211e45a14cd9897a175265ac6471c3532ae2eb85b0993b06ac67c4c8f8e721cdc0164c7186b6318e03e82e88ea300a40138750988f1b6c2784c3d87820f0c0164c359296256a4abc58d00c6255c2d54bc988ce13025dcc59512392e964a588ec973b1d543d54b5396a623b25ccc781174a1f025c6c1c30d8d2dc61cd8325035223824e3c3db0576357459a49b18d421d5c35a898f9a1625b64c289a292571a844b68d4892070e7c0b1842491c3261c47186b711b31edc16b48d5829605f245dc96d0d6921660e187390e6e0b9c175812900591bee1d086bf8e521fd22e3c6a5057e252a2dec3430609) (ReplayFast.packedGroup 6 0x2b0a93ccae30c8e2b1293bcb111592191c573527596062a245718ac5143a2bec4fe8cf11d42473a939cb0f162e2b345848af715d61c2c35a8c4d19e149c668b8aeea4df499c403926d93be49ae4c386b515dd49a66178a3aa29349a45878b1716262b345848aeb22921efa934d24d24ca1efc4dc8ba924ce30e4571526795da18b455e5265957218b45745263956e18b457352619596191c574525f96222c1457986a1100e313435a525d93062d5c5d489c10f7e2c1c31d8b14a4b7191c57052598c5a2b8292bc7bf15fd495617382ed06ae020a929c6a1218549465878b1716123b9457b524f999e2b1a926cac10c5a2aaa925c4df0a5e1272924c2471ec1491e8c88696a48b1c2c35088baa4872c04920c62515a948fe014802b079948f60d4832503f1405641a9014a4770f841f18b30a4730e4453d499f906a267a91bc52f0d3d48d6153923387f21142497c92f0b6948c6294846c9fc700b45b98fe2997b0ca465e8b36a45f00dc01c877499271604649522d8da62e32915c2cb10b948a62ee90b085df06fc177522780fa3d8a73bc0ed1ced3e063868f80931f3524385898ea44b3de474e4e15944a28145878e1515d5488e1c891291f473e8c1bc5221814e178c2e7521f8722375290ec5d9231d486e204803ca433077c18552178d1616ba8fbc5b123ee020290ac2a7041d1a4e01e84bb0d25484e0b38aeca4231a7c3338584a41f0a043d7520d8ab6055c5b04245848a0a6c0fe520b815a1752904c2ad04693e861fd8fa0a40f06745cb5205916621a2901c2a1189d356e3868d5aa4031db486651ff8a021574297846ca3fb0ee40bf4f77899e3ddc2694db3807a02b40f08db3001d47ee19f915aa3f300b424d85aea3ef00a409285850d2d47d66c38083004e07228f9c33700261f1c60f80c6972f0cdc0098b96a3e3096415a51ef837a0baa8f6c2eb05d225fc1ba8b72a3d7007c0735073838a41cc36546938cee17522ffc01f01ca038434985fea3d309fc15a4f1d8ec63c72687c58d1a1e1efa7f1c07905d131fe2fc9137014e3aec6c28c7f186522de3d2879904c90e5e03d802c83db0e6c13b841f05ae0e5c0f681d7116e06ba7acc39b122227444ef8f5908422cd41249093022e3f8a8f3c41f185a0b5a8f2c34f069a006a8f1c5db0b99478637085f123bf0d343eb51dd867e41ca8edd1db13de0c744f551db866a0c8c52451d993fe0cd454548d58d3e235434a51d783ba003a6b4c5f10db635a28eac38523a71f9c53851d19a922eb44cd417184ae08d20acc1710812028c0ac51cf854240728e6c1b505cd472e1c583d721a6108420f86290c56431c5a59092a1cb0e4415e8fbc9f8726ec4dc8be9175243947e1875d0a3943964dc8ba920ea26ec5f4902d100e304432b90e51661472600d84e89c870f4472151c790a637528e2c22f0079470e0ee86eaa38319bc01e51bf8ec62d323d1c7a30d3146f61d683ab00590d9e173836705d946ee4028c111965431e12790c6848b092c12251b986320b140e98e70a36f23fc6ce51b5861e0bac72351b395ba3e9c58b51b185d606d400751af824e318a8d6c7db0fbe2b7a860c6a1218146ae1a58eba971b070c5c686c90a6641ca8d4cb1107b62a32721c31d1c861f028d3c82f1af146967e58f7921a5468e03c835305d12ede2e685d50bce02c23c5c78b176d46860e182eaa33f173c8cec04f01612f462f08bd0a33716c42da85eb093d46660048b850686013c4bf519784c200b2812c35f106240928cac00b0165458e0a69162a32703348c8c12502f9463e25c85cca31b3b9451e518b8dbe45428c4c15722d922de45b88ae9aef10246bb501582f61a72721c9c510b626e45a089bb11fe2fa41c582c321a640b4721837906ee149c088870d10ca09dc0c69014a30f1b7c3d9518585862cb28c1c7a90afe399a055c0ab001d0bf61f282c305f946062c28694a2ff05cc34c517d9ee628aa8bdc28f060945e60aa8157060d45de34781790e661eba8bac1df19452ece0098bb298db352c63690d2a2e717842e6517192962774406516f8aae30ca8b6c661007945ae8698c6d1fd545a62c085f70d2933761888cdca2cf29bc0d48a0c937f26fc505516580c644c28b1c05302013f1e5168a2913d228ac18d83d11f8d45867af8ab29f633ec4557862515a1457e2a485290b0d457605285cea2b7077c1824b5396a62d528accbf312f9455e260915589da13bc29784a2a2a7006410c51518032085a866c28d007942a605785ce96e32dc450e419f859a067a00bc1eb002d26c638589b0996b105465a41f18ffe07c204dc2cd0135341e18d90cc993b0aec68347738e2e32723b8c77100761dca827c58f209d067e0f5819e802f1ffc00b41f1859a07c204dc7ff0135043619a810c938f0c444e34d89865a3622683c3151a0d3a3e35090a884630d1474741f5848607d20cbc1970461150e0298542a29f13b42a584f0a29b071c365514b869e3a2a8a4c9b9175233c28a3c33d07fa0c128a2c3e51c85450e0569028a28300240de8d86a27f224c46180c918de07e269ac3111a6944f659e8fea9da727844d38ed2a27718c4749513980260cc40fe45c58c8e17145c88c38a26f029c1a08308a26b002404051339b0e43240049028971f1b3c5c7452596961492898c391135944be031831505b144b61c5897aa257))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc21887c10d3e26e498c8ba9253236d440352f785161b9493887df0fca0a041e7840d25ee4c6c31e9307a5da42f49838e1ea6372bfc41c85cd0d2a4a5c98bcb3d25314bde19f92d7a5ee083a5aec28f050200dc98983cf15fe2d7496b92f5262e18f479d93198fbe1f9494753178fca0f2430c89a9262b1b7c96652d788de1f943ef8aff07924b5c36f89a90c3218f49768f3b1c3f387c58b52d795fe39343e089bb130a309c57792a914f2290c548897d144926a625084a5001626a25aec7e516ba4b5c206531389c214bc25252d7a1f20a3c2378aff25ae0d44173819d21eb43d43df52d7a4e211bc37484e1085e4b5c17350f985020a3c5b9842d0a5e1eba5aec28b051e1f7c1408037079206cc1e7846f07f24c4c014802b25c6446c30c8b5d067e43e4948511b8202458c0288bbf22354c4e3ef87e5079211bc25184a50016138c27086df0f5e20ec5ae9311a13e1a5a5aec7e50fbe2bfc5ae92fb8c7a3cea971c02900560f2a958c4d708ce12820d9c7ed036542f64e490bd100e277c4ee898717d21ad43fa8a87073628e285ecaf9148a2c4454990bd1c3d143e0dc8264836706cc904803d050e30cc28786c1033548260ab814f25f61862287c7e90fca0a1c145803725c606cc004846f1ae6143c27192092562066a987c3f905fe20f43ea530d95f22c2c5888a61062e422a904d2090c31143e0d98d730fca00dc006800908de127c01481010c32143c958c19d0c7a0f3c958530ba526277a984cea1206d44fe89f89dea5e749c497952fd93924bf457b530795ee2c247728b0ea60b272435d87f514de0e4451c52e38fda4b8a981c22d03354c0631e92ffa4e22c0c577880713be261c35a89c925fb2c243858b0ea52b476c3e050f5a4e24a525aecb1716ba289c87a8a92a5c706cc97186c10a1e4bee3f48d72a5e3005c52052e383664b8c271800d08de128c1e492d90052143c0158009020218643f487e525e14be693883cf07f22c0c40389df13ba261c5f486b914de2bc457b8a8715e60e2c6ea52f18c7a00f40ce87df24e24bc420692f70dc21b6c0e68c2910662bf457786b913062ea4822928ea5ef067494852f5906a1eba978c3cf07f24bc2979d2ed0d714bc693887df0c7a067494886db25da1ae45378af115ee2be45438af325df1c348b552ed8fbe260c5ab8ba913a6201c6c18b171c46434c54952eb93062d5c5d489c1100e1f0458a52e3801a128424e86c10a56143e28792d982ae053c30c450f807a30cc143819a83671fb428787e525b2138c27284d7093212543f480390076104c0d98410a4134b7c2d841b3807600e42d892e7241219c433081b3259948262d892e70b9a06cc97192eb0dc906ce00481dd068a0c2490481b3072e02ca975c6df259a20d484c52e7a59201fc0dc802ca5bf048408052d980721fb401d87e50826104428792d90d82126c96492df0cc21fa497392e98dae4b32973d2e10da64b3296fc7e9007200ec209841100124b7c97092e58dae4b8e26892cca5c31bac8e192dd068a0c2400e80cf01b216c296fc03b0072104436992cd0af220d434d909f086a15543d74d8f9b1e478a96ec6eb23860d14904c19b2412083a96cc0390fda00ec3f284130822143c006800908de127c014802b0a5614bc08086190fd21f7c31e86610ab608d496c9285079e11bc21786dd10621ebc3ea84290b5a4b6e17492ad9ee628ac53d916725594b6693886e903ba2bfc0cd92d7833a430c57752b595ee4ad458752bb857a315a95acccf1611447e1c8911e8a1f1fb401d8039001a0f3c95a86c12576140c2a8850f0a92154c467849d09c61b443f284110b9a1f7c96ad149086f1a5421b8696a5a728745388a891d3a28ea968c2e705da0d048c852cf81ca039c0928084a5972b8c5388a891476403c4fe52c3956e163456452bba56a1b043f6803b0072003423787e50826104495d86cf119e0d24961863d0ce219843f487df0dae1b3c96582e7259b3dcc53852cb96020f3c1c1923f23de015c57e8b03100e277c4ee895317d22acc2d58dd50b1a2b1a95dc7ed0fca0f3c95d92c30ce219843f487df22914b265b992c7867a0b9a962ca690b1a299a95ec00d093a470c95e52c38072003400487e90c321dc40808029093a135c270855ca58300340048619020200a424e92bf89c6135c2e652bd833600ac11a52bb8fda4ad400686d1093a00e4004802902021f7c30c92b98cc24a2295ac7ed007600e40068009079e11bc25183c9094200a427181010fca104c20892b50db649be3f287e90fbe13cc30c9271106618f43389273139249ba95bc6b524b3496455852b58fda00e41e48009001a128c0148101079e11bc3f287e90fbe1864959c63d25494ac658192ada55a4a4e938898725254abe95592ad93be201a955c98715de4aa693892a78d72220c51e81a9143d4a966029296a5472c1c57a8883162510be219842f0f5d4a861a98c62a53f1c4c6c4529d937621544c28b0115de220c5458f5914794a6e5d49299a4f2201a94bcb15162e1efc5aecb5d1c3d4a564dd898525271ae45775291a4e22bbc8618afea51f499c58b528d90aa495a602cc0524ad4a2e3df8af4a51345845805287856620ec3d75285a5022c02941c35923994a0693889c915fa2c0c9369044a4ff0d64173527d962e2b343238aeaa4f749e4581525ba4b6) (q (ReplayFast.packedGroup 6 0x1fc107800f037e123c01646e5a4ba4c32067d209086e104c01d867d0dca2dbc5c58413007619f42ed8b6f0c7a0a0414592fd079e11bc3738c5106be17443ea919d019e10b4638820f14760674581880713be27744c38be90d7629bc8948af68dcb18f4904843708260a0414583cf08de1b8c27286e526564b5a21bc4370c7a4a1623792849393459c51544379392134498d9209194e35cc2a48436a553175c98549c987f248241e7846f24e24aa458089c9160649b494c52a9a616138c2ed86e2994f4ca430c442f8d161f944b0920908de10bc41a932708260a3c1408cfd0f5e1a24347932f0dba16c402b8d5f0faa0c3c5808aef255226344748a3b1aea329c16c839122cd4cbe90487e5264e104c1478cfd085e0a0434588350f5e1a3c31e8281079e11bc57f91ed061e114c87c8f3b265b298418b8a44a6570c3c8f65329a4ca16c2993c42f0d1648241fc916d12c21a2c21784d107f220d43f29209079e11bc84c86e905622bfc3df89bb137226145d48e1f100a1d543d792db8af200f2948c33d12fd10be34587e512c248240d9846f2522104c01d828f05160a0467e8b1f0cfa10bc3d7883125b6138c2ee801d25ae1ba296dd209082600ec33e85b125b62e2e26b848b17164c96027800ea5b70a04145803b08de314437485d1233a033c96b52918d161f944b0920903660f3c23792910c7a4c942d68fa50cfa156c2a6842f254a1b7441887af08524b6a992c63d254a4c8e41884f2a64319c401e5291a4124a4436d86dd1062405c7c284f30c3216b49755291a4120f3c2379291252e4c5c57f529187f211bc764930b09c616b4374801d05620d141e78aff0f7e26ec47f9291033a083c01e83030baa0bac25d800f00aa29c45808a3b01d64aea985c5cf0b9a00f485ec0ad0976003a345c7e512c248240d983cf08de1044206828b19fa18f4345930b0cbe42f42f69271260e16c45c290b100ee02ca85ec46f24a249c437190bd09c6122c98fc5b1262b01dc007530b807620f433e930b0dc61b9c2ed834d0fa94c2e26b848b17164c26056800e8d17258490487e5082233f431e8281051e00ec20683cf08de4bb4344868b0dba20bc61792af14f22bdc5488b171486394c51252afa55e360a345d2090fca104467e83cf0c7a4c22344c6890d161eba984c46f15fe3cec6c152ed8c7a11bc58f867d255a1ebc41d8b6f0db61b7402b8c510ba2029c58081f3a6124bb44418d8103e54c265378a8715f2286c57089fb25e74c247f541f39b064bb440392f31106277c4f28a1f15162b944ff889310b6059c0f952098072482267ec7e512c20f3c01d803705160a046b9861924ca16c42718cfd262a4c2c2f686e2a61735cc30c92650b62138c237931b16de17d43e487cf1b62114c09181010016127c91f82eb033a2c0c9859298a637138c371528b86a20ba41758383033a272498e89d1130e215435d928aa62b138c932840d0dc64bae5b785f50f9e4ace184911b80a602ca67ec961006e49942d884e305020a2c147803b0fca16842378609223633f434085ed25ea14bc24f800b020204249388aff0f7e26ec4c28aef25221ad41268b01253b1c9c7b04cfd89c60f3c2378b1f0f5e10bc3e4842d05d233f457f87bf137626e44c28ba91c3e201c948819d041e00742ee927899fb3dcc5398a6f14f229dc5068a2b0e2633f288dc961006e49942d8828105160a3c01d87e503660f3c237840d255a17b42eb85ef2236360c959800b01664a72959c00f00a64a761848aff061e4a743df511b806e49942d885ef0bae17b4271911b001602cc5df86e8a23700dc932800f233603f401592e322354ab658f87af0f9220ea951ca7314de29dc8458a74963f1384297858292c31fb44b04b19963229741888a8e96332c6458f526f94fe0c7452651eda5d6387c40389df10aa1f0495149618fbe258498992b1079206cc937814f0c2e26a4271803d0aba185c3f2814f24ca1dc43f2841108261b7c01e855d0f221a5498a833d23d949be3f2896107920f3c237861902ae104c20892b3255a138c36d926f00794ab64b087e5079218640ab8411082606cc959863d26260f3c23784a5007a00ac330855b255a4be2939caf716121a8493952ad86920f3c41886dd0f5e072421482e725594ace3f283cf08de4aca98ac7e526294c3e41587aea61b2be45858ccf16214b7e58a930d14894ade219930ea4cb014496f4cc3a4e22d743df89bb130a4ada5aed2651625258601b83cf0fca1f7c5ae931b12c2330a987c4310d3d2586237930112c14be69388b03100e277c4c392b7999a272495b4961a6264ac41e4846f0c3226a427185cd25fe2c0c4b0927899871f94206828b24e21f7c98983c9079e11bc6c18cc309c61b84987863d25da201c4ee8be9199a42f498e92f9070634ea666caf716123334587531d93921fd2987c619261e1a5434b87cb213e014c184530f907a30bc9664cc388de1f7c3f29271006e0f241e789a90c3218f49768aef0d6a27245848abb161e330c5534e23806e00ec98785c90cf9360e3ef87e51b062cbe58b8a931c46387c59790d2a6372d743ef828f0fca0a0498981b30db61b743d784a5106220bc3e5802b25c6072417393199ee64bde5338a791b6b18b45364b5da5620a2c1409313079e11bc5ae86e30dca138c27292f715fe4a440ce820f061e) (ReplayFast.packedGroup 6 0x201c4ee8be90f7e463653b8b0716262c3490f8a40a1f32c5499687c09c97033c36080fd021a126c0d984930fca10dc2138c050826003c699803b1ae60f3c96b4c058d82126c23083cf1d05109e067810d0936124c3f280fd0d8206cc1e786d3180a003c213863d1c9634ce5b98d32884f10dc209803b1ae60f3c65386190b5a03ac2138c56980b1f9406786d3021a126c07e84370d820f3c1fc90f90c7a11846028a7b007a19847b94461867a118417350f98fca033c07e84370d820f3c9048e8395fe1efc4dd885517d22c0c51d8afb160237c653882bd07221aac894410d8fca03f406786c11d06043436786d71be243e48c4c6e5160543e631e83cf08de0d541738383084e015c7d2865f15662c0458190bd900e277c4ee895317d216ac3fa92c30b1a46327d2cb03100e27745f48ae3160218b455a8dd5156d37c621b8413007635cc1e7861901d6499421386e514f62c5c5229149057a488a30bc9bb13722fa45d4880714f6185c58b410d8fca3a0c07e80cf079e3e9431e810d1be218f43698e4b96062bfc7258806821b06cc06780fd0fca3a0c7d28437082600ec360810d21f2138c2708497217a2dcc33e92b705cd43e6140828b0d821bac1a88d5905ce00745b98491001e01bc21350bd8d82138c26b848d001e17440278426821b1f9421b8e83082603f406786c1079e43e408682e69f4b10dc209803b1ae61b041e7861901d6499421392ad1ae6186407586d318af2bfc72489bb11fe28ec6ba8a7118ae2c02741c0fd07f21f9421b80cf0d8206cc74186d70daa078c2958fa5217a462497450bd86922e14173913305d610b40698e7c9f4b1b5c0f186cf0ee20d2436a86c10c3249941758fa525d220cc27985fb25653e9630c803d217a178481491630b9600a42c5855c9d0703f43f28437019e1b041e7846f251618f47d292d325aa37c657f87bf1d0626e45848b171be22c3a741c7bf1d0626e45d48a3b100e48e296dca77162a4bc451152d588de033c36080fd0fca4a2c21b8fa525a61b4c21b83f922da4b32969c63d079e3e8419e82e70cc2156c2a682eb070610a421680570f5e2d747418abb159a16344a84e839d061efa945c0fd07f21f9421b80cf0d820f3c904928b25a64b5496bc61901d64ab296ac3cf1ae6152429584e325a94b4e36886d3259a20d496d8e02a517033c360843701fa48241e7928b257e4ab407586190a5714ac234849ca55b2c0495687bf25a542f62e790bd0b994b4e53b8b07161a290415e870d24454ab64dd88ff14764aec538528b819e1b0421b80fd036648241fc87e50da600f49668579106a1a6c21a817908624bd4814855524bb458c30c5209a5920cf429582eb1c47499430c4915937626e45f48ba9100a1a2653d861796162c4490f8a44878f35d451d40fd8fbe03f217fca7714820af41bc40fd81fa10dc3f28411007606cc140828705160a3c20680cf0d82245424984990936003c1e385b10c2e015417f85c9013e19f400e8689041e17b437543c780ee01d41e382650059245607e863d086e1f94208828b081a033c36083cf08de245436786d71c46482492e525f94f22c5c0f88a42a4bb2c0c40389e515fa216c969525194d207c45195209970a0d0c04382eb05ce015c1c18b0123db47b455a8a6714fe2af49778ab6a3db2c0c40389df13ba254c6308be90b563c543fa92c3231b1c345634e83937626e45f48ba90fea201c8a44e238516103432f8e23170a1bb248ac0fd0c7a1f941e78c0516050436187863d15fe1f044dc8ba91d0503f621b87e5082200ec6b981b305020a1c145828f081a033c36083cf0c1218643ef80eb24ca04342d885a10926126424d92eb001e014c07e8309005a0c3c11d826507060f1c5df8341122a18143408aff160238561c187c7139a271442d85271ec2045c2108a88922b11bc65585d5255a129c48a87c7138224d48c68e15154d46364e6918d14e61c3453a4915951e2a945748a23161a280c00991cf122a133a8c6c7c7139a26ec4dc89c511fe2ea442d837b229220143788a8b100a107c7f586850efa2b9a8a4cb0b0e1a2c4268dd2c514d234344f64cfd87162a2221bc0391ae64b62086c7e5081a033c36081b3079e104401d828b1ae618640759265021a002c02980fd061210dc67e88cf170a4ba43e787cb0a5e1a5267ec30f0d822e2c176834125c605f424e84e309c21b4434b914897172c0c57f87c11376215447f8a89147625847ac8a7892c30af468d44378baa135c25e410d882200ec6b9861924ca0a0414586c1001e427c0808467091a124409182ed021a10dc36792e90b0a34f221bc41100760f3c5818aff12c210dc58049619072161434d9316886f0f3c3698436821b10341e785cd0baa0bfc053801d041e043436785e10ddb1a2c372ca3b03e229c2345cf7314f504360868a7915762a445898a0514860af41c28ebe821b043457f84378f7e393442a8a3b1eb22a22086cabd14f62a4c5228a07162a0af4086442f8076102a067c7ed0fbe258490481b3079e1f94345842f086e104c145828119fa033c37285ed10661f541af92b709c21b9a372c63d25fa11bc92f86e509c6122c0078b79231a4b7a372c46f0c7a4bf4928925f0dda4cac372918d171616b4945518da4a2201c4ee8be913be261c8f69305263a0b4c8c68a38971742c42d8801d00ee))) (q (ReplayFast.packedGroup 6 0x4a1c41d87af04b60d9c96640ff806e079c07580ff001e066c0b8836718ae38569978c9f9e7e29ea2ffc0391ae6126c36986d11b6a1b04067846f060e0c3c2ff84611b0a4b3499c855f15fe1f144e08935153e287478489fc8bff00dc36980391ae636d4067830d03c60c1c18781990eee04b436085ff163e4a1c11d8b0315fe1f1c4dc8ba926be4d9c78e8b01205e2b8a2ffc5a10c121a043328c9f1c5e08ec70a87a70bfe099270ac23b0d0216843049371116e17fe5818aff16024ed470a4235807235cc6da84bd179e00dc24e802b0a5e08d42ff81e70336003c07f86190c7a19949478aff0f7e26e45d493828bff36d42ff933917aa4c6299cc83526e117fe01b802b005200e43bb8db525c64a1c33293710c3203ac07f814525be1a5c0428b030c0617fc1879317a76a2e2a103c7e9007235cc6da87e5019e081c978d0c525d32c0c95ecaff24ef4c8452b87bf13722ea48dbcb3914e136d60aa92bc840f1fa4067935b0fca4bc41034b1d87b6298a2c9d2611629081e01c8d73006e1b042378db524ee1b6425e849d005614bc11a8b1d040e4ce4581932116ba4c5c3df8a5713720f945d492e8840f00e425e866502e6164c30c80eb01fe0534007819b0baa081410182070c062c0c070844900ae0e0c57f87bf14ae4ea44dd91b725894ea63df8a5712a226ec8db8a66963b20e49719371163a4ce633985d5257b053430c5277a57a1baa7a0cf4115792c769478b5d0f7e2c744dc9339175249dc9af875726cd4dc633293bd0c314af66da80391ae600dc36084e309c2125c0f38b0126e2164c41b93a904a618f45ae87bf13722ea49c1926684a7186464f80ff028a00b4007844f04a6066a6dac0370d8236d436c92bd001e02a48624db5a78a1bac36084e309c2125c2c992c91b694f169b886eaa787341453a53719072138c26b9371274e19cc2e653a7a74e2d729e0c68f089d4efe96492cca6cf4d9c6a592e9a5d229b29dec1450d354eee1c88b3914514ee61eb93b794da191c53453b595124ece1eb8a70a76330547ac53af867e0b9a9d6c25b07994eae6ed8f60a6731f1c4dc8ba927562bac5489339162d4eae70d8a7b16222a4c7218a60a753126436c849716e636d69568f731b6a497a2c9c6650b254e9e94787bf274e26e45d493a925320ccc1eb8a0ca7531f1c4dc8ba925324e9c1eb92f6a74f29fc54893a58c5a2a129d1ce1d14754e861bb813901e94e7e5628d0d13f94e7675f89fca1972a248658a1c844b0df41bc827304494e6e91c8a3b10e70e6c5314123824621ca9ccc20308914e5e0808029023e12749cac4e309c21a5a9c9c2c31add4176094905ca723018c4a841ada40a06b29c7c11b12a14e36161894a9a37346c523500da6424032772ca5514b23b9452d538b86a20baa9c4c317065e27aa9c3ca6f167229529c2cb03270729c470b8a56a703076c0cd4f3395f24cfc799537f8e3a44a29a9d35314e54df60df82e6a6f7197c2e65379844e066a8ebd0c51946013c8eb5377989a38da9bac58d117545b6862833f060a08040ee800f009e4b5221ec66522d910ee17582ed25c610f421d869ea6b71fa49ad537394c60f6c52353718cca4d329b7c07f00ee2dcc016850f001d4db61c8837ca6d74c942e853698c8e30929b3ca931502107454253659a962c0a9b1d26505d901d603a800ea6c32c0c57f8a1d14e249e476c8a88a6bf2b1c572933118714d7600781e100794d6e3ef9346a6b30f94526500da01a200a9abc6710ce64d564da803d1ffe003a9a9c3e514b14d4699f888316014d3e57f87bf269326ec4dc898517522c044038e379c6e0f949a44dbd81d226046de80e4a69b138c2708694a6934d245374e379c6e29529a5c2c307ca367459c83ed1fa230441ca827916994d264418a729c6f296471b8e18a68f11bc57f87bf137626145809345a6662bea9a1c4a3079200ac30c909f0aba0514004803d03ca08dc14849c994de29cc4e486a10d714d0630c8697028a329a99fca6f07ae2a1a99eca1d14e2067c51d533ba4f2386a99cccb515991fce93886b51c6e220c3f98d9d14e54cde30c916321894cd653c83d715214cce4418aeea66329cc1eb8a8aa65f3894538532d8352290a995c2ab0f5d3cce5378af5150e28e44b08f330f7d4ca653c8aeb1522290c8078a04a64f3f1c51b532195fa1d5c57d531b86aa0ba2985d32123c54c1636786db093d0a1e143828104c93c967928ac2a5e3126437552ef8e3246fa975ca590e1a296a928d251159d4ba620e8a68a5cb1efc96d4915922a1efa96fc2ed05ce0d0404152d7857a3afa644c03919114b5619f82eaa5a729a404889eca56f2dcc1734433886210cc34e52b38336003a956ca67157a07c4518528b86820baa0a7c153029e015291cc391071628b202ac055001d483e147920ea4471f5487cc34d0dcd392e61492cc991300ec2094c0586b21b9a30bcc891c3110de41384f2884f209c5a440cf8fd2033a0f6d0a305d906ce0ab803c821b295419189fa819f1fb406740fd831e07b2067c7df01fa10dc06786c103661f9408684930932126c21386cf0c2e104c01d800f1ae6161425e8d33180a392c33e85ed10664adc3ea4e4b96de176c02785d0980b329c2f692e88c2f11849724427819e043424d84930fca03f436081b3079e109c602800f1a66392c31e861721f2) (q (ReplayFast.packedGroup 6 0x1f2c1a788d4888314bc01580290daa14ac36b86cf0d8211bc76c835505ce0bac1c18e5508821f2485e808300a2186431e8fcb1ada43c45814fcb9f96180285ec06f01ba114415a827d04fe4aca7e5c05726e2499430c863d160229c45818ab31f9642f2220c3831abe2c0c22091b5237f49742e744419abe2c0c1c1801f0882020c0288619236b18f4878d3191f493f2e1f28a569cab0d547418e5522653b6601492e3040e0bb4173806f00a20c3c3e583430f9e235430c8b030c7a2c0470d89e510b62b8c53889fd1f962a22220c35518e611048598db501cd3b5e2fd8d5e9cab0d5417588c51b0a021c06992091abe18f45818b0115fa2acc92690f1208939263678e478dae4622710caef143a2a244be8a3a97172a241e88a568acf493456643699ebe2c02103c2ed05ce0d6c041416394f22c5c5668a2515222bac3238ed881ff2a2453892791fd503663ef87e526b61fa407f80d90da21b4c0b1820715fe11bc1b492e516064b349148e3914e22c0457d8a57153e287457189fd0f7e0f9416189bb138226e45f488ff126a2ea45a086311fa23c2459c83ed1822159c8df436996060da457f8b0317164dcc72489bb10aa2fa45388b0115f6295c51d83e51be12e2e5818e39093b1efc4dc8b4114e22b1452b89fd08770244735420782c64d6c06c86d30da203fc3f286c1040e2bfc5c5852b093a00a428c843b0a5e00ac710863d0c32458c2ea84bd0ab200ec9438a7124923dca710ca57143a4e0c1908ed6971714ac24e8519251e10ee32f861901d649945818aff236a1f144dd89b917d223fc5d48b4114e22c049a58a56840f4a249ad80d90da61f940b186d115fe1274297852b01fe033c21d923f255a2c0c57f8a711c8e081c712861901d62e2a21dc7e526b6036436886d302c62c0c24e852f01fe033c21d88351c0618f4330803d05564bd43aa8c25061e395471c443b893a14ac36092e31c41058e3f2935b01b21b4c36880ff0fd21b04067816308764b949668aff0fca1fa49ad80d90da21b4c0b180cf0d8203fc21d92e5160648a43df849b0d824b2436989c510b62b8c5388b01143a2a2481b89fca58329cc5848ae51516287c81b89fe8877127421d865f0ce212f496680291d060d0419e860725c6174405692de9d073aec899443b893a00a429592c10c32458c2ea830d097a00ec0f141638fca4d6c06c86d30fd21b0421d849b02c64efc9b041638da61824360849b02c63a0c58153a98f4e1142741d33d1d054e9e18280d10619058e34085a125922c0c57f93730f7e26ec4e28be910b6058c57d539794ca0f5c53e416394e2287454493b513fa0ccc580838b21a61084863871902c63d829b9c5ef216110ee21d9288a6bb2c24572862d156910ee9ad80d90da21274297852b0fca1b4c07f86c1019e10ec91f935d255b20d4701863d0cc22c0c57f8835007a0aac97a844b0eaa4ab29aecb030a562bfc72687c113722ea49ae863d25d14d7630c80eb262d10ee21d92650c321984581935d067a00f415592f5219a38b4992830aa6bb18f499ccaff0f7e4cde4dc8ba925d34ed4403443ba516180c21d40d98fd21f9406c92e8a65f155c25e4171a64205c298cca5707ca29c2972c65f0bae329c6b985510b994b8659e8724a5bb29c48948a3aa5a3375452d52498a56186493291630b9e0bac1a986069e7f1c343c14e9b9b364dcc4024e2185ce0c3c3e089b91752386c31e93630c311c9671093c314e51a2e02b82ec840f18f43df8bab1c3505c64dc8ba914e2047e59c8a5681b31fa43f2935b0d82033c06c811f0dd605c41038345136a003c7ff92e0840f1bac86280ad001e470c182916d061e4b441034461a3221a62103ca7b162a2c5c8a48e9b148905c6295849d00523cfc375411f8d821b6424b92bf26ae18f432f830f023e4b2496d868b2642309208fc63d02e24c846128afe81b31f943f4935b0d82033c08f82072492126c972834508c24cbc8eb85b10e4a20dc30280d7013e036491a92dd001d1c963048aff0f7e26ec5f48b01147629c4894839126321c9438d8b04a65f033c8628206a633168434085ef0f7e26ec5f48c27160228ec3fa852714e24eac1978a010e1a27fa972cb0325a32bfc99087bf13722ea49da8804a55b0c3c61252498a5612740148f3f96064c8457f8d2b163f18f499b468994ea07c451f45ff8e1a37543ab87830f0204742909248888b29cc0f88a3c846b18f430c4207823e1baa029c053001d047e3f280ff0fd24d6c36080cf09c6138424c86d9092e1dc410392c9255a497c97289bb13722fa45d4862d0d124c84401863d023e3dcc536411f89c2135c27180cf046a4d3430c86970aba4e5c08f84450882111c01e8053005a0c2c1428264846b13842718d730076154c9a6869702f205ec2228441088e00b4132823900120664059830a840f20e49d386950d3e18f433081712642200c4ef885525ca4b4409388d5251603341a0806f26ba0c2a0b8ca7b162a2c5c5498a2722920e2c19989cc81ff1fa43f2935b0d82033c01c80371ae636d410386d10da612f45e78235093617fc0f380ff02e220ee581836995fe094e3df89b9175249e49c141718cca20d40b9933904a61a643d38b730bde0da422840ff806e4d6c10386d30fca1fa401c8d731b6a1b4425e8bcf019e1b0411a85ff0eee03fc30c8665163e) (ReplayFast.packedGroup 6 0x16c445b85d50bba02c462b8f3315fe382c3df4f33867e0ba2705c9c510b626ec4c28f331c16220c9a893289c172c245458ae513fe28f46c093311c15315e1588345089122de94b8aff0c0a2c043df89bb137226145d48aef11064d7c1588d56907711a43f2800d0fda1864233800b0d821b4c966837b006e36d40f18bcf061a20ea1bdd06726c508e606c800b08d234ac84f87a309c634ac06c800b08d208e43f487ed019e22dc6da861901d61f7c3f2846f06f64a5a3d1c7a30d2d22de30c80eb0fbe1fb484f846f20ce49944d49311195641ec251844106f71ba457f8b01218a1efc4dd898511fe1fcc5774239819e0364005800d08d234ac3f487ed0d82124436987e50fbe1864075909f262e00dc07c8db50472078c016830d16062c0457f8c57116e0e0c3df89bb13722fa447f8ba90fea29c4712837b1b3636743788a58916f099445b900c98af2c0c9888b73267a315a98bc0eb20ce4994581931105da2bfc7269316a62320d4227900d8f4e1a6a695c7df1a5618f43f287e9201a2c0a982d271252e4d3c5ae819d259134ae06c87ed0fca34ac982530786422932982c7e9268d34ae067849309221b4c944863d1a564c1295ccba925d22c0a695d2b90cca00f431e82ab260e1a3c5818d2b15fd4c1e332863d260e2dcc57f8b030f7e26e45d4933d100d2cbe5978a7aa60f20d4330877f089d4c1699c8b0292db1a843ab896ca60728c40d48a129aab35543df5301a36a201a960c807258234148d44b2196420c741908a0ea5cb15342ad87aea5832a2c6328a58a50f49c494393211006277c4ee898717d24c7466652b394b22b1c64e89fea55b0acc3d7529395de1c4c57d4d2ba5ea1d54695528795f22c2c6778b169aab4c846aa5281a642200a939c76f103e4caa936cb032642475a92eca5907b62a2a5fccd050eae2fe292cc229033549369968a24a35346a452d5247906a380a904c9b91752475e8da8804a37f0e6c6ea51b595120f6c52b40d98fda03627b7c3a9254139263e785fb1b0d037e17680df05cd34be5f4931c99df33bc4414b5d9a5e430c5ae4d2fa4b22bda638d0b31b0d12866ea8afc88874c0c01e40d98fbe0362220cdb50165036622180d9094211043f280cf1a5e1b7463892cc9b632c047b992ab14da298c5238f6f14d131c636d93050dba11bc638883106aa1f542d682e905d60e0c0ce87e916024a4c4e88aef19aa2bea638c02b0052405c23792e318e216b43e782e898e331c42d880771b6246fc3398671097a1744058834326ad36c63f48c711b6230bc6c18b029b631fa463887cb09460b9c87b85bd1b0726fc99d4d2f8886036425084410fca033c2378d2f202e127c0148d83247e36c472485db0fd24202724c6e706be16c43f491d7210239248df86730ce200f425e82a70ba245b60668448a1032c0c5809279250136c641e8db10bb6128c93c8ed89b631b9c2d887d506c63ff411a8ed89b07405c24f80290dce11bc1ac8d83210216b43e485f52716082c2288e311b621862840c6e70b6242c43f4916d21022c0c93892fd24f249b43924d83a5c620f417485ad0fa934be22187e501b21b849668d2f094212545b980d906aa138c2d8807f005a0b9c12a825926dd34be06c86e10fca110c96687e50886036437084e3107a30bc58184a1088211bc85887e9264226fc9b38e1b0c7a4afa4dfcb0113be27944c3885b26664b02251c7e91b05110e06c84a10bda16c422087e508de128c36e9305105e00a429786950d3e18f43f487d5061e036c46a835509a2110c58192f50eaa2c0495589df101a38dc4c688e914e20f944df44a381b212842f685b108821f9423784a3202e127c373852f268218f46978ed910660d7c3ea4ed98fd22c0c93891b49a5f17b403b8d5f001e4b8c94146159a5e2772251c7e501b21b848c484a101b217b46af80d9094217b42d88441216213843f2846f16061fa497e9271264218549a0863d24da200a250c4a301b2110425086e10db63b628dad3b5260d128e25192889c3f0d541e4846f118a16f46da90f724123a0c173863d07061fa49398afd263a27444e589871752411470f44a381b2110425086e10db6138c95893130fca033c25184e31abd128e23784a3236a2c0c01582b90fd21dc458092470c7a4c04924d3770e49491e9a18696a36b00ac1a185bd1abe43dc97182e688831f7c22046ed8dae1bb2878cb0314e24c846cd89df11de39ac52b4e499ffa392430c50bd8c321a542a48d729db31f948c44c0d80724992220c0d90fca1b3c36b8441231118566b986150072152492345538bda4b32220c441093603643608553119f0d5495b45538882036436a86cf0d821f9406788cf0aa61fa476c86d50b6242c403f8c0d210346fc724c6730ce2467425e85d0981b1b3c36a849b1f9642c47248c0c9f97161401c854d194d39262d880770d9e1b5c988863d160229c45818d99264227844d38afd15f61c3450e8d0b1511154e06780d90fca1b0436786d50882233c7ee87e91ae600e42a9854923c6392476cc5ad0f9e0baa724c5b1216201fc0be8697181b20f43ea830f16064c849b389df11de2b145388a571c4a0b0c84048cf918a0d0c17585ad00fa01dc3f48c2f107a233c6da92e50165233e3f486151fba35cc2e68c0c8883036436087e5019e233c3f484411c9139569da8b028a57)))) (q (q (ReplayFast.packedGroup 6 0x4fc09a4c7187220af41bb4927865a0cdc4f44099816e026209ac1350191235e1c58a89072a0e4c1e783e91d2618bc571883511ad107656287790d5a352c4028803083a2a241e783e707d249e432c883510a2249c4a488d70fea149c38d8b4d1f6a18d46f28ab300264dcc4fe48d787060e4c1ca82e7089a2d340e281790a3200b2457c7bf059a26ec4dc885517d223fc5d48b4114e2287454f8afb14ae0b0c19083e507da2ce417b8fd11e3a074c45781b111ae1aac3fa48d795f626e45d48a5716720b0c50e832116820fb478e88d70ec626ec47f8be907ca3f444e0885707160e5415288651c6a18cc4fe862f15664dcc5714c578d7a033a626c7bf137621545f48a1d15f628ec538819f1be12f3e3e08bab165d2d765818b2fa6422012572c76d0f5d27263b68810937f0fd41f9803c935348243e0496d97d23752250c4a115f5253e1a98fe2919f178c80a47cf874240823d2c5af0b6a01f430246ed90e2235c15244a39c9a248442a84a289c711b400744e198062d32251ca8914763d64580437b8a0e003a129cf9d25dd08e61aa897e840f352c53841f3a51a27420b1c53d0f0d0406557856d152903e658191b5210503664dd89b9130a2ea4940930c819f033c06c800b08d2058c3f487df03e603e408092890fca1fb430c909f1a7a13842978585262600e436086d706f64622080c0f908d21f943f6800b213e119c23784930916478c24790810bda3f2c34b40f988d21f9400687ed0c32002c84f846708de1b3c36d86dd020226a42529313006e03e46da802b03c62f3c0e4830d160608e412992e3040e36c2129c6cf0dba2c0c41884a306aa0bac1038057070649c45808aef156633bc5638ae50c8e094a251d23f089a1f3c7254239905e4dc2080c6dd0d9e11a43f2800d0fda1864005909f08ce11bc8f1848f09c608e42518101006e36d40f1830d1b0636c42ffc5f52161040636e86cf0fca1864080926520ce009c82492cc84731b7436788311ca208e47fe85b10f9e048c226845104b600b2271c5ed0f4507ce3f287ed03e618f406c87e902c6119c006800b019e11bc4df803b006e17fc3d2867d0dda233c27186e10ba22c0c4a780a7259a30bc41e83491c3e009c041897e929f4bfc9248b00919f11bc373896d251e233c92492f8919f4bf44a78b0e8ddb1b0436b84910dda233c4e483431d0527265818b0114e2389467e8fa48f4b18f43d29284907749c493547a58bfe26fc005846f0d821234248803b0b0a1b5c00f865f0c7a2c0c01b928113ca216c58087a515121b9441d8343118a0bac173808700ae0e0c53883d723d920ee7248a711c4a0e2c41d87cb0d2231c241dc69f18e6056c4e784208f4b233c72345ff937e00dc01d863d08ce002c2378493091617fc33e85db16de174437389c9107a1e9441d49c98faa353c1a680b0907700dc1af9175054e45b405845ff937e00ec245848f0b0a124c2d080370c7a11bc304868110761f2c41984a325022c0476c89df13ba27844c38be9134e4c746c090fd0bfe2bca41dc5ed10761a7a4dfc43d251210f4233846f09264204339930a92db0d348ad494f96122a9c55d8af712da2baa3c8c7911c3228f248ac783116f1c3457d47a587064a1a3c8ce191e06287a295caa1143e2b1c51e8ab513fe16344aa41f38fbe07ca11ccb7306aa425c0e482e683e703643f487ed0472058c36d86dd0d9e18f4006800b08de14ac0f984a5005200ac97181c90fca2c0c10392e91ee6277c4c389c883e7033c06c800b001a058c3f482390fda14ac36e86cf0c7a11bc0f985f50bb638343f28b2f1b06231448a41f382c6033c06c800d08d21fa411c87ed0a561b74367863d08de1f942d88b2f00ae22dc48a8c2f216216f446287910f4a078c6da803b25da4cd459781f325d24cc46269350922b2cbc58092ab13be4ba245bcb2f24e22bbc70d8b0113be26fc4c390b1254d14ae36e86cf10624a2429587f38fca2c0a295c7ff0a561f3c2d6897f259914ae3ff8e4a84731f7c06c87e9019e058c3f687e50cbe20bc33286dd0db61b3c31e800d001611bc3f9868f0d1a20ec25280290faa08e425192b902fa14ac4c1835b160238dc95742399abe13cc11c483b801616c43ea81252212036c0be47f38cbe20bc36e86db0d9e18f423787f32626129434f802b0f9e17ec0e48e0d1b0e0c1c11ccb01078e08e23f9c82f0d021b3c23786090b4217b42d8869f0f4e20ec25192e913be277447f86cf15de261c93886dd0d6a1ae412688b7185e2c043f9872712c522de57792ab249920ee82e9108847349c411c42538b1a16ac4a78ba912b221744038f1505e6295a11ccaef254e2acc56291051305058e06c80cf08de34ac3f487df02c6094c11c848d0916330a129c00b08d2427c9ca82398dc611a43f487ed00161b043ef87e50c32427c37582391b6a4bc211cd06706f62c0c990823915fe2c049da891484731bac95e83452732328a0b1c0d91a561f7c3f287e90fda033c237823910761b44244848b257e1b7c94b9271259a2d740b19305033a164c9648252907711a43f487ed0016119c41d88b682c7058c53b8b13160e2bd49308a8f0e2645aa0b1c7bf02c626ec4dc898517524d7c9a892a51106496a45bc46f0fbe1f9494b8619213e1ba445b8db5179e431457f87bf24f24d2245bc46f252e03ac83392651352) (q (ReplayFast.packedGroup 6 0x2a7c5808a8908fe0e2c677423983e61b7436786db217a08e45388a1d15de2bec5598ac5153e2c0438985e11ada11fc2798a3b223e295a90fc4bd02a6482600580b0847307cc36790bd24e21b7436d85b9047248245388aef15f62acc54f8b01240e15e423f87130b1a0d2445d8843057a015c51d82e9085634f285ec5ed114616c46af85af1ffa42f211cd27114e22bbc57d8ab3153e2c04903847f0e2616341a488bb10860af402b8307060a28ec1808238a42b4d6453352099f42481e9388a7115f62c045778ab3158a2a7c52b871308fe0b0c9ba52038afe2dca8f6cb6313413e8e161838b21a60f447d151dd838a1b2a8e4cac716aa27fa8bbc1c325a92e06546910d150d10be01c842e84d3107c2108269025e2e02441c5231105138e2ac855509c533f667e89cc90b30d4442c516d870a387289dcaf314de2a1c7218a54a23b4b0c9c68a5aa2130ab422451058ede0ffc408499b865a266a87ece2114e1102e01c803b0eda102c40850eba74a29fa868c1790d35431e1ae845083e71f940f94f1b8142003a731c06f001d0666142819903d1322e72d8e628a4b097c12d820e8a43322c4ef42e395120ca451d41f38fbe07cc581426da6fa00b20f9c1f315de0b8c57f826d15fa1efc4dc8ba91e3509b63df8b0115fa1c744dd89c113722fa44d38ba90fea431408e87830f022014123826d0a421492862c7e92641076e0ed9214a13f0c5c6654cbd997a2a2284bc125024e0ba2840c04500d141ce41587fd08a605d461050678be642c2810c02d037e4b2280acee924562102171c2e316052eb635c8bad1a693c360ab8f0ca01b0af442e4fb585561dac8bb4fa98d1a05ec8e44fa58e860ef61de87fc9de326146138ef112953e361a881bf041d0b8e3ef82e285a30b444a84f19868a26d688a89b5001d3b6616885aa9d071afc89d4e4b85620d4441a8b730895142e2bf850a85c72bfc0f98aef16021fa417187bf13762fa43f68e4b15f61c4c96e4e4b93762fa44c28afb0e2643f41a88a7121a62a22724ccbb153d21864308945002a3dda723c6fb10c938de41a8bcc9c4b05cc01e4d5b86ba05ec22942e385c62bfa651cf5909030f742404c9391c63d62287c22b0a1d3136038800e96cb3dcc5374b1f834207f22b8c687128615c2398d0c70d6d0b8e3f482e28a171cc4067850a927b021c0624907867a12e425b8fa126a9235e325864d166218c45a548838a4e1ad2285c7310a1614d21cfc9c510b60e7c875429b85364342393c5eb0b5d095612a911c890318d47d442e385c62bea1d2c4810e4e1ad2171c2e303e61ba450e8aef11ae320c78082cd130a2fa4860888319aa069c291811d167a213c48388651006201c3b08f1d1d260f7c1d248d795de49c430487bf13763c04389863d130a2fa44c890c11106335412581a10a460474436802510ca234449e845916ca1c0c3b18f1d0446196c326838b158a2b8c54485df0b0220d434a44598a7e11623d3c98517d243f2341c8350b9305ec64942e38fbe0b8a251c5810bbe1a52171cb0103e62bec9388a1d14764a7c577420d835243020f9cb0303e62bfa103cd4b0542356c4f041f38fbe1fb43f48c5703e6081c10682e306a2070c20e86cb05d60b9c3a781290a5a49dc59e87ed0fd22cbc94083cf163d0b8e10387ed14e21efc3ef87e913762fa45808afb1476487c57e420d840e1fa43f687df0dd6130c3df932113722ea45979281028229c41f38afd0d062c02103c6d10da61de40f987df0fda1fa462b86ad040e083419e841d16020b8c71e802d1c5e16bc2da8e0b037a01f48149163264a141c30c85c908810b8e3f487ed18ae07cc36986d1040e1ab43ef8779041a0cf43df82e314e2270c44b89b9175226ec5f48a1d15f62acc3b187610c5a2b8c41a87a70946201c46b87f50c6a18cc38d8e9289472b8c54f863d0946380a3d3c835067a15fc3d3857916e63e8422544a395c618242dc8f8d0cba27f419b84a2915f3e8418344a3802604d220ec02b20e50dee2bf802c85c71ab43f487ed0fbe1de4106833d13722ea440188050c7a0f3c5ea837b05c62c021bdce3d0e7e458c36581c5037a00b4705837b0c310b8e4dc8ba9100a1fa43f689c1079e0c140e78a71126a26ec5f48a1d153e2bec20e8ebb1d06481c4fe42078fbe1fb43f48c4d160107ce0f9820684a7477497193ae846b0ccc19a89e6840f2a243f687e90f7e4c844dc8ba9040d07ce0f987df0fda1fa462b86ad0ef21b4c368820d046a1b2c39f813f04a508d60e281bd0fda094c09f85b5005a0b8c3df90291372458c9928ba90a0e08d4974425389462a243ef87ed0fd21efc53893b5137626e44e28be91752216c5598c111602287457d838b21a618d4199871b04a61082251c4a315122cf46a544a38fda29c2106c8af160107ce3ef87ed0fd2128c3698ca314e2083438493210f7e07cc4dc8ba91a9628b48948a90841b1b643698c570d9608341008305079e387e59e8b2e89471f7c3f687e90946313499a4e0b80ee16d2645c8551476322c5444df1823e1f026d8ca751672296a6c1c6350c662192695c38b240521660e188590d952cee04f800e8d0722dc4e089a713722ea43c0853b0a421a0c59d8f18823f4c844dc8ba9023d330e15e8a3a994729c43df9321137626e45f48ba916024eec59c92d114b104fe03f85b4826b) (ReplayFast.packedGroup 6 0x452655e8a4514f6281c8a4916496a739640e18219042a0a9c0f448f1818623c45a99289255720cc5ef50a183864eba670c59919c139660de90a096a723c40618b53173e20cc9444b5391e24a245808ac514e2030c74b87e516060f1c5598a3b14ae27f41c883e500c60c545a948f191e22c025cec5fb255523c65388a8911e24a2472c87e524721f94061882f257a29c407cca8925724afc58189cf173a23bc52b82c301f14afe0e1835921412e761eb838b122227444ef841f21a62014149870917394af62fd835b0fb139665388a890fca396491cc7e9240d437e2fd90dea40f2c0c57d8afd26421c346364e59a512030c41787e5247239645388ab3151228ec581920713f948e606187e5105e0f1c5388ab3151228ec5818a5724720f4493089fd0bf61f42955c3630fb1481e1eb92aaa3cb4a9c18d89e8a25b0d8c3e950c5a0223a8461c4fa386b63a2a796c9bd19bd23c6580928901863cb45f38a7115de3cb494488f101862bf4544871d188e206458190c518d93cb606192891e5a20cc5cf928911e23cb47d187e9240d3a5e41985fb1d2d3e8e41980c30bee1f943ec8f6996060d541af86e49e5b2bbc5388ab311e24a24061912d15fa2a245628a9f0e3a0e2c2c6847f21a618d431989d11396261c4a988e3175223f479686b50b561edc35186a51ed2295c7d188191606025c9da907522d60ddc32d823f16993e8e8f292b90bf628ec5fa89fc9ed3434c4e588fd07160f447d1837700823da295cc3430fa544b64789289018617dc95c8afd1512437c38e90d313ae216c2fb8a57225a42f450e52b9a51217dc47880c315fa2a2456289fd0e3a0e2c3fa89d11396238c4778ba919be295c8f28819160643146a552ab87160af493051e58fb230bc1a68e2099bf0b0c18d8cdea2d320643e848f1a512030c41792ab061e2acc478834922d20d541af836117ce0f1c6258a6f14aa2b0c51c89fb153a02441c884c698972b1451d8a1d13fa4ae454f48f1a51220bc06188f1188f17843e84b27828e05f2478d28925562acc41780c311e20d0c1a6834f164e29bc9628a2b141a27b4957900514c92c9e95588f123ca0d3c1a6834325122acc91c8aef158a28ec50e89fd0b1a0af49578b27153e11bc2fb8c4691e329c494492ab15660c3c4178aef1512295c562838b07a20b0c2c688f1257e2d544fe835b06c64af46258b030fc6481a95fc8ed12961fa468b48f1958a0c3c2fb85fb153e27f423f895714760d644788a1ca57b20bc2c08694a5731634957c32b12a94aae94480c3105e1f4a953c311062a27ba4b1cfd112c60de2952c8ef19b9498619380631e2f3c5c7ac524d8586252c4768d06810701440908082a23717a485ec3630fad3f2e7b98a6681871f7c0614e0194721c2c51e4727904a42f211cc70b1c01030e3f2872703e6030c62b922b15c63a6411c8b0116062bf43f48afb26421c344ed8efd9da22b12393c23916022c0c0618afd14e207cc577871d0e4e2b8c77e8a3b03e244a437089d3153e269c2b690c50f011c9e2f6922b0e4e405c06785331f964d0277ecb0104722bf4577871d160607cc88d86e106b21fa454f8afb264215b43d38efca23708e40f980c30dce1fa42f887491daf033c2d740c38fca2c045598a71047207cc58180c314761fa457d8ed715fa0e446ea89d1130e41c40f886e1153d3b5e5778ce58dae07c2061c23916022c0c5598a7115fa07cc3f48afb26421c3494492a50dae3a6450e8d2b151235b476b8ac513fa163404b80c314ae0b0c1f28ce51671030e74c86d7143a3b5c4fe8013156635b4562858d06aa1c348a0902924c24934043911b009e1864174838316e6375462785190a52274414e82971a7a224c630815b21ae030c0308b4ca54b07cc538823915fa2c0c58087e915f64c843868ab315de4a943708359153e1e9c23f89a313ba33bc8058781023a0e4c2b18e9310094a960f98a7104722bf45818b010fd22bec99092890e1a1b9c50e8d2b1cfa2a2294fc32515114a5e189832b13d51c9e39380cf0fd21d22947c2bd22b14a363448b10a4d72ea493552879066112a942c3551ac949ae9c38af8a4c30d0c81480b3249b00dc1fd924983c616f2915c5ed0b5d447e23f8aa8a17b17dc6174e7d8bee357a6dec19d00ae0baa11cc7e9047133964ef831f19c723bc8414c4b947628745388a89276a38841928c92964f0cac4ab48f194e20b0c56289fd063e02444789082935f01f41ad85f51b7926562fd8e7c927320bc36d86dd003e0d840bd85fb01ce1a74859815327511e660d4885d13062df22b0c47f05d20b9c02b819d189513f60ca800e847307cc36e86cf0db649c43f282390f9220c43cc882f019e29c450e8aef15c62c0c57d8a9f16022a24389838b195e434c6778a3b13ae11fc42d8ab3206e2c9c4fe42398fca07cc36792710dba1b6c3048239217a29c450e8aef15c62c0c57d8a9f16021c4c4d79279158a3dcc27e8a5727060b0c4ef891d130e165c2cc90c119ca18c482344fd8e2645ac5448355135e2b1473f89fd0f4e004c498895b13ba338c2b0862f18720f3c7e78e83060e24e44e9808709fa26542e087030b32088442249af8bb61f54187911f14760e444d7511f861e0d546398a89234a27f285ed289047307cc11c85ed0d2a16bc3cd80ce847308e40f986cf0db629c45778afb1566))) (q (q (ReplayFast.packedGroup 6 0x2bea5cac6d5172939ce1fe8e72a6e320943e851f5a3ea25fa660ccc114fd4d0684b8180a50f20c45cf51518eae2d9a762cacf148a29846fb8a0689ab135434b4b9d95263b145134b7b957a2aa45228a27140e4abc57c443d8fca10f2331c35b16f5142e370836322a1111641786dd173910f61b480850cbe1fb422240f996e22742042c3690f7a10f43f6808501f228ec41983550cc6142a8ebcaef26424d045974e978a0e14d272bc2bb1cad33065408a49198227ba627c2b7043110f61b487bd087a1fb404280f914762e3c285452b8a562bc248ac9df23ad1dae6df88068943096c3d9443d86d21ef43f68085088a03e4330866514761dac28583690f7a021407c8a3b06aa1114332863d0fbe3a5c00e914125ba2acc3f48b03264210f458084a1122a0a4c94383cf26e2203248acb0326422bf482289e1134e2452250cb0326421dc40f28383076e08dc627829305220f3c40689dd17d21282627cb0326422bf445b8c4e9d2f3a5c1b0817b0bf642cc36b801ea4730d840bd9238a6f7049422953778bf6353c37387d0a6eb312c5774d3591be34d29b8c9df18c22b142c68f64a6df007410c512f857644ba9b6cf9d08414d9e36482610d8931d6544932118e94d8e1b18e0ea6c3018c16e531785560fe498b535b862a349a6d6c35f106236b29acc0a7069e4c6475d42a985524d5e0ef8216a6ab1b7488d53518f661ea414182b2a69f02bc01e458789de13b42978586963b0be47358b1ca6971b8488d52dd8dae0d6496e53498dce1f5a9a3c34d1b494d0e1a68daaa68327844d38a89267a2bea8adc40322b54cf657e8a1d26771c2c685533986220c645044e019c0228fa665c31119954cce52a8a590e16296a642c0a71909129629984a4a65b1794995c6e10fa14c666198308a62f1144225812702fd348e6918804a54b20c4952531184f232ca985c9df18c23d92745c3611d154c1640b8d7e9ef33de44b352ff8d6e2bba405d32110154be639e874aa5e3009c0e28b6aa5df428c85282e9038a01e401652ed8d96033c36352eb8ada219c3c3416182c21a1a14cc2990f0542f62fe86e1217936ee36d8dba8cc717dc36a87d88a17111433286610ed61f7c1aa88330cc618f4285803d15662b145818aef1602295c57e858d0e3a4e0c4ef89dd18c22fa468687f513fa0e0c0bd845305021132285c4450cca19843b5866306aa20cc31e8ab3158a00f4581858d0a163f7e9388e848ed70d54419821d1f420c143468fdf0079142e155876b0d22114c5b9850b1ba14af639992f4a47317ec85940f994e211143318a3b25d61f7c5448b0124721f7c2228663160220bc36792bd01f14bae5448f0115de11143318b030c7a45ac3898eeea5bb070c72c92d18432085413f81e89d0b29c452b8e852705371e1ac8dc6a43327ec52a8f239a1a346466f4c9d83c631160e190c892c70d2c90c4085988a0da47918a710cc61984332863d12c61f7c5598ac5007a2c0c5808391010a2bf40f88c9d1baa3bba64ec9d1139631845d48f152706021c1184085807a2b1455988330c7a0b3404282ab13fa327452b8349090a0fe4938869108a14b160f8905d86be1b843ec49638fbe1edc33186610cca1a0431e860912c600f45818a891602099c9da916b100e18cc31a89dd17d223fc7e88c7110da23440fa4f23988a0da433186610cca18f45598ac514e22c0c2c68e5b13ba3cac780883315662b142c68a71057a217446f893f17760b341c8905d010a3c8c4fe8a9f00c62fd43c282d908fe28741878dab15dd41765388b03057a21744e58e5b13ba2bf48948c8b0c6a3c2c40385270eba3a4a41dc83b13bd3c8e04286db0bee1604812801b179102164198e9702f60d842fd8f230dba007c85980e901ce027c01e808505560fe482e52c3950e09444fd4963857a29fc55e8abb070a0f5c8b58feb0a4e27745f488ff12c50da655987df06d14b0657d8cf115f94afe4ee8fea9e470d842fe8f22a54b1b6c5cf4c6d98da25f2946c311064e27aa4bec385057a09444be89e6a25b208c36e912ca4c314c42c34c45888a2bfa2bec57d188948d61cd9260840f1d5c1034db3815e36ca8a1c0092285468e340809a87670ee48d14233876608ca73cc7611cf142d63ff92c09f6b196485a419f8ffe067a7d4c68f1f5124e649c8e96802f0b3400b46918d223ed263fc34118fd460e41a9182a2630af48984cdd8576337265ac36d19693e361568f8ca3cb0af49b6466f8bae4dea0acc66f02b145d61a292349fb30cb47ec5165882a47927d2c82b1f49441640f91048a370fe48ba44598a36116258cc2cd163141ae19e8c6888d311a4835515386ba454a8a4c12f01e944f6323913ca1e301041124ef787ae352c77b89609bdf49c44a547fb8ff637bc61e4f65a73e295a6e0caab14fe27cc66f8a4c8a5b14b43a645838f6637e42c144458fbe1112636d00d11bd23c66e08aaa888b030c47892890bc21f945f387d10fae173c417830f010e11141a187e921e1111647880c3251217843eb830f0fa220bc3f284451eca0d343f4925f0dca291453d82bd2291111647892890bc2173c04380c30fa220bc3eb8be70fca1fa41e3830f22ca0d8c581925f251a1114636870d14c628ac4e38a46a2cb2c041e3914918da298c5158a75148e29cc38689c698db4c845448d9b147631b44ef92a525d5) (ReplayFast.packedGroup 6 0xd7404e80e500de01f42948b53001e0eec64a809f005a06fc92a409f891213b427486df22be11b204ec0d3013a419c05080a7014a14a404f8b53001e12dc5db80d306061b840f9809d20ce14a404f80a116a6003c25b87db07760294053801903b600f433d82a7105a356a0edc03b0a9a07a42748f8d091200b204fc09f03b6027405280a101a614a4053835d00320bbc1e482a70516083c7c681b5005a003c2448509096e11b21e4c7eb08250bbe1ff803d097215220edc09f01a60c0c370809d0db2419c05280a103e61b7c1ae80190e920bbc0078b89036a11bc98992b10792076c01e854924e22bfc3b8855d0cce1efc4dd89851f6233322a4c6750b990bbe0698529013a029c83383030dc207cc36c8019001a12dc17784e909122dcc01681bf1f1a0a1c0f4452986ba01e428ac1751be90bbe989846d0a52152428a409f813a029405080d306ba006404f8b89096e13a491880d306ba32046fa817505dd32061ae8079019a50225c4c00f036a076c01e84b909d215d495b409f813a029405380a106ba006404f80cd02ea2e2401e82ef0912003c0da81da971300ec8d8800d091207a42c8cf8d0059027e04e906706061b64989846f0dc202940f986df01a60d7400c8df500ae01e4a048489264a060c0da81db007a027c5598aff171220dc571844d0f7e0ea44a892f7190226e43da858f0b22274456e8ad9202a40d25c4c6671825027e8338b892511027618186e103e6034c1ae8019013a028c04f906720d6015c03c80cd1c0e444c8ab915508de2acc57f8ead12a1455e2bb857b007a0fe4a0451558032034c18190670dc2021c8aa84e89c0f0eec5a992df264a06fc105802d089212247d084b51c0d444e83383030dc207cc0439406a0d7027483383030dc207cc069808706ba37d4835817b280d027683383030dc207cc069808706ba006404e90b302f603346349406813b0c0c37080d3010e0d7400c809d02de37d403c911322ab129c687cab315fe343c562511382a650248899325091248c4274511382a650240aa86e10db21b7c0438b5318264554274915f222545565a980870792444e6da94069d5b163c2c68abe982715ec34b4b53836a111e1dd92548607034c1ae8019088e00e405280a302de2d4c8898303001a455a181c44701a60d740b78df5264a006403c830309da11ac01c80a51792028c96881bf005a36d42bd9113010e304ca018c878fb64302223c0d3010e0d7400c8c871bea4ffc0bd817518263ab401e84b91c7e12d42ac854b27f613c4004809f25a207a40df8217005a111c21a84951022500a756c0d327fe0d7400c82a722a6085c0da81df27ee02847564c8781a60d7400c807d00de01e40668c87264a0c0c27684b5096e00f405a82a726ad321e00681b51cb2321c01e93fb09724552181d32509122dcc01682ad060550265b99109005950162ba84ea81a70d7406982e9280a1f942f385f30bf217f404383bb280f495c4dc89591f622b345758f9f15b950162f385f30bf217f40439403958a2acc5718aff0f7e26e44ac8f4b16050c0ea00821708920c0c0f45401807600dc1538217186611229ffc35d003237d427784ed02ea14bc177cb7305de00b29fbc1e9007600dc9fb53fda5c22bbc57f911da21a44729fdc00f016a4fe60da81dd04294fde260800b016943067d88b009e830a541e9901c859f261486081a30ee62fa43508cd511060b3c1d1894b10d23b6c7b0484395f23d0455e911f108546be1aa8e3c9faf4e7c00f864580fe0d6c2fa91af01d112be26f86c500760a0c25787a889bf1b146fc87b3095f137c76540c5818a3f5c34341d783ae22e445e8845006a165c32284af0b7d3cc64778f58826716547984131826604c417c52e196164b84583511f957a447c57c4ba594922a1c4f782c317493db618d8a02825f0714363410b825e042c7b653f58e321c6c43453f3863a295a9f8ca0f066e27ba863c16f218d2e965408a8b174a2d529f7cd53239d2e963508ba4a7db23fc4b04f6b95122a7c7b58a1ca7d7216c9f4ca7117164b2a9f3c0f5030e0df26c1d02d1b05381670291528a8321a443288490a82024c17d53e581ea0df29f1c06f22ed4476938911d19050a7e14f87110f053fde1c282bd07a6087c7fb8e9ca7c3067497651ed8e161d6c10f8d0b23da2d9a14ec711053a1e0a2a0c8711082024c2a053df88fe25429eec3831c393b765b581c1005919263248edc870f0e1c5a54d6f8d4235ba9edd0d314cd0f362258451237a2dcc13181270799447688e8a74a7b31f8458053d793ce3c8c50553d58d4233429c9cacb272629729e9c2af0f554f4622780db08954f3e1a5801905512d4619391308efb1df453689ed16a2298a9e6cb1916362902704c35d1c114f2e0de86caa77b4ef4538427da4e2067467f8aee832f09f40cb537f95fa28ec538937f15dd4f26670894aa77f2bf453893bf14ad4f1e43890349a6734cc0074df3855a37ca9e2c33513f94f0e0dd86c6a77f2a247218b00a77b28ec1c88b00a77711349d6845092c7101c4b14d2f9a5e26ea6abc16f1aad4eae5838af50e262c4a9d4c16508413cb61e88f2d239d4e9619289e681f32bbc07c8b34a73f17d49b1418183024e6609285b080e301c42d953958be2304a9c5c5f51a9d4e1e47190fc9a572a246958a1ca65717c49954f819f02)) (q (ReplayFast.packedGroup 6 0x3c5c5714c5593fa2bf45718c55153d161e71f8586874f2a743858aa0849f0b6c16b8119049e0e9a27fcbd51ee5117e0d18edb129503ce2ca865101e616fc22f84fe9f330ca47ac4f8d8b021b7c2774da185621b7c6d0414381de05741ea8653011e4fb40a1486f857a1654078808b00b212a443788e69ea3225c4a080c90b82056c7a5c63d0d313a8e7db86511d453c5e04890ed1e95319e3238c6687b317c41ec40df87b60c4415d80de9dbf165c353894a9d5b1f543eb86dd1079337666e8acc96f305545bc80b29b8b14bc34d490b9b8a242c1074eab984201fc6554e3390aa4a52703c35b1a6e3aec0a493409c0b29845678a0715263c8c53d4dc9995642143fe4dc3869a383a6dec8330bee41726d1c6470c7e29843f28a509b37315c9154d8f8bda16c21c4c21f06ed0e1e1c4838699bb33745024d599b7a032a6abca8514a627e466f8a6c99bb2a4466e8a5e9a17110496c88c49a0f38cc58b4ccd95822b3430f8abe98cf33346334cdd962e49f46328ccd93be23bc6308c9f9b92341a447cadf14a227dc5418c1d0636223a64ac3db0ed5320641187fd0e8630843a0807f0b6a4124006849e911f35c456f8abf13ee2a0c50b89b300262ffc0b3888e98d325247bb4c47950a294c7918a6c97b72f6c7568aaa985315fc9a84c1d94a20f6c5414bdb9d5a368a5dfca910c4a29fa5dbc82f188d2e7636e8bae971319a434a4b5390f6314401c919c96470d3c7648ebb014e34c42ab840f263126860ef910e90e744c443989ac922b0f1c4d0863d16da021c5b78d8f00ae245438f8a530c86294248ac67d17b624524d0c5db1f2626824eccf99169926861e389a112221c7c4718a2914923aac52349a19c36277c4718915266a4ca248ac3c7264e0b641cd839114c51c7e4868ba9122223bc70d8edf1639111e2e885cd02aa1c7a040c0812236176c5d787d7069a27644098825104e111c5b6863d0fc22c0c470d38327d6279240ac81514a519f61e388e0888f021c040911b0bb62ebc3eb834d10120c3c4ec8825104e204c33e87dd0fc20f1c22393211d36277c4f288ef10b623865c48b1d102b28a44f58a492022291a223cb1115262bb45228a6114f6327c66e89bd088d20262ed88e08103276433e85db0dae1b8404092291012029c43d85ae9013209441388131da211bc43d80870fba2c0c40a880916a5205699088ef122920269908b23171220242b689a5134224cc5d490b50c7a3d448f1480990122a1c51c881514a92e2651b8a85102a294a5a9d1a9151a28fc6658a5a901320246734b23945e29f4525881587b6332a404ce010e164ccc92e8ccb151503162b6870b0f01020676886e110f6205404085db13b2204c41386e10f9621ec05680af018a17344128b6f00fe202461e826c901314cc24780cf0fc2003c33d91150076362a062c46718a2003c01d91150fc21042040c6e110f61b5c40a80ad018a478c737802901022dba062c5db0dc221ec4ec8825104e204c33e863d0b62021c02b87e10fba03149908a8913fa4ed45718a3b14e2202453bcea1201d03165888a9315da2aa45038a450ada0c9c0b380c490f7176c43d49d98bb64cac3ea938b069a23862d7881510f721ec5b648158bb61c7c3a5c03902aa31448f1471fa33a16c233ec6dd10463b3a33ccb6d265e1742038c5f500e1192638f90f28a930e6c1c28b170fc229ea294c5ed26e1142e0e2802c89fb3c8c53041a18fba2c2c3f08a7b0b3616743dc87b511fe261435c86b50e2a1c5c3858b1110461f4436e8a27035206848238a451cee30a46178a93193e0e241bc44898e763532223ca93070a403c5ce90bd140d0fce0d4871d11c10f664188c1c822b1924049884910ea0f640ea82951fce04544344303857642720f4c5c7057e1cac0edc6a91295037e1cd8f1681a712542db409f9a1627646cd409d805a2fbc3a5406f888e027c2f385f30bf217f404e801903b6142c0f486d906ba31a40f983bb06ba037403782a70462112414583f307fe083c72280d280df01bc06e83bb06ba0c0c06f82e703e614a4722819d041611241fa87dd27f9037e06e83bb06ba037c105905308910c0e96f8201177d07a60ed850b0776111c04f85e70be617e42fe809d06ba00640f482ad054e00b427e806f01ba2d4c007848906062c8c06f819d03fe14a42a483fb061515263ef87dd0fc239149fe4529902a100422644fd86ba31a20f4c1db06ba31a42239153037e00b40da835d0032085c0ed83bb013e01bc06e84fd280207a4181450b87760d7415890728607122401e84b5280907a60ff830303d1111e04e835d00f205d46e143c98db22e32181c3fb1aad0bbe1ae80191c0a085a0edc09f0be617e4944409f813e027400c8c9506ba039403e8368813f027c04e801906ba039403e8c952181028633c87e50cf9027e00c835d013a0394037807d0a522d4c00783bb1c1205bc04f84b5007a0a9c3ef80a123160a2c64640a1813a00641ae80e500de01f42948b53001e38240b784b5007a08c415384b7192a02841ff8c3307e639146ac850b041e034e3ee819d27f9028604e8e0900320d74072806f00fa14a45a9800f02de12d401e8231054e12dc25383bb192a1f849e88815104e3914050819d03861f7493892e115de2acc88e8ead272629da050c01906ba0274072806f00fa14a4223409f8032) (ReplayFast.packedGroup 6 0x1f443e9830f0fba1f843ef87db038e17948158bdb19820d0c1aa8e151c7e2e92660c82320561f843ef87db19824ff48d68aed0c362af2660d02b0fa217945f690ab1981507e52c8a73143e502c4ff53fd8ffe3dcc9adca6714da186c5355351807200dc3bb524b9c0a1a8404d8a72a0d7283415e8a089dff279c5098a151dfe28227a9c9ef145a4abc53f4ba5974a298a702cf53147133065ed8e4519823812669c401089d3296938906a97770aec52b44df857a299c95789ec895f29ec15e8a44815302a40074439a1de2b52186d35b1589082631c8ad2838f1b3c41187d1038e0c34367873b0d8e208c3e98209095e10e43fe41c7861a1b3c39d86c704b21b1441185ed0ffa4ff43e982090872071c9a8800d24950c3639d86cf10461ecc3d5875519a600dc3b7828f051a1f7c36286c7194a11bc0ce87e127fa1f4c3e8830f09be2edc2f685fb17b6492c3fe800b07062f0c059830d1c2a0f1c98b82d711be239c5d48b4111fa2eec7628ab30b56203403189ef13ee27b44b0c60b12c14c5e52289e9145a28d45158a3314524be63288f2299a71cec41186cf1bf21eac3ee8cd2895f137c25786c6a4e7263c51d493b945e41c451842238a7e088c468893b006a195c22c5181805246027ffc17b106a114a5fec037262d2de636892f88f2f0c1c5fe814726051a3e1fe83050d1e19b4408876d219a05cc22887970d351a3e1fe8c3f055644149198fff089619a4347868d024e49cc5bc873f25b24322a0ec2ab07fe1142a0dd1e90609506600481e2a3d705ec84891ea88531ff421492e4a4670aac919541787663084a08541582f617e434f4bff97fe27ca7c5cf8b2051421e2de90871709504e3288fea9d43362c20886970072161267bc3d719ee3a8480e54118776503e41687fca81b210c373540b81220c7c6868d191cd550260488ea2a80f17848b445878b0e1732a02c6670979500e3628491005950064ef9298a7af28345078a170c7e4f5a680c6d71a014ffe44980caa6f70eec610879d26f60ba2257c4af04b20aca9fed1130e762e3c41186cf0fa24bc49fe84df095e0aca9fec82926a21ff42bf8c3ca38301cc00747478e8e04ba336c66d23814fee04182e89da73b4c67853f7904e384a9f6c44d08a60a0415a409d8daa0272234c7d70faa1b6c41e406b8192032c01f806a832f1ea43d5857908d2065c38353eb904a26529e3ca0114b62b240488e74a75b26cc54189c714a111de4228477169526ae16189aa9caf395c63250d9873643629c9c34518754d5e2fa835b00fa03925c9c3611311218e01c803b0821210e36b835910861f7457792710bda10f42fd87e110c61f6c5598a5724e216e45ed8561077649c42dc8bdb16062a24538924d13f9218e2dc8bdb15324d5c52548438bda17ec1ac87db108643241008b92908716e436b85ed0fb610f45ed86dd06b2231418483cf04020bac02b87dd24e2210c990935b101a277c4a98aef1566218c54f484396222be4585870b10852e4e2dc843d17b61b742de8b85079e021c3ee8b9316064d6e3288ad497272c0c2e0932117254d5e4f887e114ca334432887db15514d066d3801ca66b17b48fc85b11efa01d2995c43d15661f84921532985764d6a993c64d278d350e6a18f149ba7374c5575319887a4302924c343205200dc0a99248a62747a42285303a12e05fa868c83521a1428e015822921460e02970c66b0b9e051c34b4bf78d8e1b140e28bf6a5bf01fc2d852d984c2072295bca0713ee3a8c4fa4db19b622c42959c643155d4ac6503832314c148d61918a0097bf209c5ef51bd8eae2c32452c8a502d909b61a88e3d16e609b284ec9bb137226145d4872526193c3e5668acf14d22b247e18abe87eb46f41fa844e9aeb05ec2fc8e0891eb2af43128ade91a72ae43128ada8c071a6c34c85810c05170e81c85d48327194456e416b905a2f0c22640078a460de41bb81110326001c42488690436234a09bc9251aea170c9538bdb0ffe38546ba891d0f76252c48089df11d223d44ad880d1e1e2c7468d8279070a0de46b5909d026e06ac4fb816b13fe3c74311886482d735d44748385213a1a04377816a8b8727f42e187dd1e4924965ed87ff1c2a35d452a8a4d149227ac5239235064e018c1c28a5f05b21f7446f8925256533063ff8e451c36277c6308e3f198149f65388a8914ae337c4fe525593ea285454b8aab255e2b0a091c44d08a2048c9d6523194d20b0c527521986823aea8d8c5af0b621254782c07f0059372e16187810f06158c6e5923b1e0a2cc28d4c81d0cd220428afcba91682385c2dd8e6a97af2f5c7354f8d8bf200647c6515798a216ba8aac5811711415e82b88d4a25f02445aa8d191f6d447684b817c8d3b173c34e81470079444e39d8c5e9ceb3e9c5c88fb68233068c000904305ae046473a510f95261f9454150f3900609ec4034bfb86ba2fea788c6d918910b861708c80920b29848378a4e915b287c1a68a5882d724144b080ef06ee35ac788885b017e2344456816b084143b62f09370a13b09448978a48a0933e9c562497d859a0e1416b904912fa4c0a7edca831fb6285a842d0b7146541ae3dd88e921f941269618ab097e72fcc16c501595862a1c90c8a6ea01f0d544c44fe78a6616ba5ffc47f13e125ce5ff89729e2f0d0c1744e3f960627f45628ab314ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e450c89370abe3c2229cc67d098a13f43f081a1000e1b740e38823022a39742f08a570fba1f541878b0313fa385423f8a89143a29c457d8013058626ac4a5891b03aa23b449886270c4621dc7838f09099e14e45a6467d898a026427e81c7160619f454481150fc2068471f8a568cfb16840d080070dba071c1a191330fba49c42b083c121ee466484344c58132397441183658bf631ca04cc5a10342001c36d86dd038e208c04c83651e7a23f451c8a1b150e27ec19287e112aa0af4262867c91fb208c04c83651e7a068400386dd0f3328ec50e92af13f90d963ef8ad516061f8400380990db61b740e38823158a19449ba899516ca28ec5448365143919f615e832712f902663ef84df15aa026458186158ca22b1204cc1c7000e1b743ef8ad509be208c51d8aef14ae2a2450e8b03236a0aec23f87e10352195c3218a71270e43f41c2890111be2eb41bc8b410d4603c404c41a18fbe06842df4601a5662ab22dfcee315a906863ef81a10cfa208c27985db0b7d0686411867d1cfe001c36d86010bb630bc2d7887b015a02bc0d08471995637248c88470834319f430085db1046071c00386dd0db630bc2d787e10faa1e642e6863d061e1f6c0d087b90f6a3dcc9748a2b14de459c30a41a19046071c00386db0cfa18042ed8e7f0b5e1f5443d808708de0c3c3ed87df0dba06823ccd1571cde00ec2ac854b00561d0495641a195522be456f8a93144e281c0d08aed02ce004c44880c88cfb1f7c3cc867d0b7e223e2fa88231a5a1f5426f863d16da03442d8488d8c3a2762170c0070db6071c1708caa90970eec64047999046394433ec0070db62024300c7df0b7f3a1c56245498fb60aec26f81c7104615243ee87e11bde23b47288a7116060aec4fe831518962b122a4c007057613f436d86dd038e1f74938891b16ae2a7c50e8cbf156514ae90a8abc89fb071c57744df838e2bbc00386dd0fb628ec5448a1d16061f841b2ce5314e102661ed85b92372332c57185e10faa212c1b2888d0131131646f885d022b1f749384007838e208c3ed87df0fc21f743e987d1061e001c2ed85ed0bea391408a8bed215635fc0af83c71c2a131409b84fd14b2137c52844fd9c8a04dc70a815f1c360f1c4ef89e511de216c33e91c91366137e35090b6826f38545348ac113ea28cc5408a4f14ee319208ac7df0fb6208c3e880070bb617b472285f50be21f4c18787e1038e1ef409b834306aa057c26f8ac50b2a045462389f8822b165427e811527ad13f653d8a0709fa2a4a08ace1514ae045453189ed21de2e4409941158b2a0b0ca0589f113de43bc4ef89e5118623bc630885b05f246e47a48fcd0c3a045226fce45111e2b420afcac3202a165456941378fbe1f6c41187d1000e176c2f68e450bea1f4c3f081c7026e0d24262852b02be286c5378ac314aa27ec26f8ad28a57282451a8a33145228ac4f484df8b2a502a0afc1c70fc21f7441187d1000e176c2fa87df0fb617b472287d3026e0d24262815f0f6a3c94350941e82bf071c41187d1000e176c2fa87df0fb617b472287d3026e0d2426287e1061e1f743de8a57078e057c8b38a6914da29ac4f684df12b604ca0afc15f1589137e4c28c27136e1ae20afc3c71c8a27f41f28cd1189602442ca88ed11e623bc56b8ad11ae2285c4c28c27112e277c00981a90ee63324064880d02be39e2262c7dd0fc21f6c8d68af9159e2c2c53d8a0714c216549ea413790461f4400385f50bda17c42ed81c70fba1f843ef87db026e46b45228af9159e2c2c53d84af1526289c2ca86a122b104de72284c5026e2d92262cf7314d2165453541379ee6492c5158a6322ce29a453689ed14ca059c97489df13c6261c63089770d7213142df400790461f443e987dd0fc21f7c3ed81c7000e17ec1ad83610bd20d3c8968b6517b63f2c26f8f731456291c09b8a6289bf1f6c8d6861b15d9001e41187d10fbe001c2f08e60826f29b45358a730c861a8472b40079982208c3e9830f0fc21f7c3ed81c717b649340038a45159e12bc5038abd223e2dec4ab8bed0a922a4a003d24d0fbe2f6c66088230fa218043e9830f0fba1f843ed81c7000e2fb485583c71c2a4c5c5d2813709be2aac5348f2500c60e145f944df97b6137c3288d471249137e56b8a511dfe29aa09bc7e10fbe27cc4fd89f513ee194409b4007a49a1f7c5ed8cc110461f4c18787dd0fc2071c295800713d227cc4fd89e713e2137c3508798800f071c66087df17b6493475788230fa60c3c3ee852b0fc22554003841506920f1c47e8eff18da295277fcc4b012223b4479894b12821a847db8ad29d5f49545194c6d9452282c9578a4c98970f945aa48fd953a2a5c54c8eaf0d4219446684007838e1f8441187d3061e33043ef8bdb249a25543ee852b000e2a745178a9514fa1a846364007838e1f8441187d3061e33043ef8bdb249a25546258a3915622b0c99f8a8715a60af41c2897d12ae21bc46f847311fa001c42e4c4b838e1f8441187d3061e33043ef8bdb249a25546258a0f141241ac1c28efe9897208c3e9830f249a071c3ee8cc10a561a843f087df17b625547a98c4b251e28c2625ccc1249a312a4aaca2b14ce29bc506895514c949363ef8bdb10461f4c18787dd0fc21f6c0e3834314ae0d5470a927116062e9471fc9fd14e249345624cc19046) (q (ReplayFast.packedGroup 6 0x3852606d1b517e72c045448b0314ae28ec4e3c9c70736021c3b5863d16da0c325f6c62515792eee40d84f296cb28d48988a6a941f1f8c5b249cf939e27bc507831f14912ebe5368a53150a27e47918ac0975b06f40cd4ba58ca2293c1ed8a808f9b1a5c3e6869a970b27645884b658fd6323c53b91af14ee1fa464787350e5e2c0c5b2883d1a022e547eb8b7b95fa29c456a8a1d13fa2a2457182a119ed2d962f692de94ef1cd43f48a3fa4862aca4c7c453131e11324edd16b151127669e38ad8936f49f456249b3997227f24d7ce5923820ba24d6c58d180526ae0bd85f90d2d138e3219280809f26ac5b983b7060a30fc21f827f23d219b488a81ff102237143f1922f219a138c02782ea93570c14225827f05ce07fc8f845a38f6a168c35a445785b616ac22b8f54931f0a048f8498b814e0d3c00f91431c0e4b3a49dc833169102d6322802c80e301f41ad801f0c8a01c449d89af0936318c63b82ea80e34d5c1ad85f51a72051c03892270169260603e928a83cb06540f2497d81de2d324aecf31211124e618c82bb1271255e2ca86a1127d24e60d4893892ab0aec0d4885d1a6924fe15d81a919e524ee2f490b092733d641cd8de2926f0ee4224483b810224e23ecc7d7087a315c2d7458980ee1b9a234c5f108d1110621e85ed204601de21e87df0e9201dc37080cf0fca1f7c9158ae31dfa04fe97e8b0326422a7c4ed8afc80ef1f7c21e92fd00ee0c3c1ac835f069a28ec52b82bb027e363c02b8b010fda21ca09fc7df0fca01dc1a68a5706b228ec1b189fd06be10f497e893919ba2b14048813f151101de3ef843d0fca24ec5718939158a01dc7808b03258227745f487ed26fd04fe4e387f280ef1f943ef843d127624e449b928300ee1f6495c85f50be204fa03bc93725061f943ef843d127624e43a4883d175e4e542ff813f05d209b42d68077001e141c74b84411a1638a461d8e22827f00743a492d1037e20ec70585b5027e003c01685071d2e38a42c487ed181a186241dcae308de2b1497e87f310764b0249dc43d0bda1f5a49bc7df16021f7c3a4843d126e48ac0678d8f00ae17b41c192fd175e1f5c51d830f069a2eec4d6493787061f943ef8749087a2b8c78089370bb63b5c49cc5db1d9e1f5c1af883c926f4bf456287f513962ea49608b02924b27e418a8a5283b307644f58a29064e292248dca531b46293a47ec63b26bd0f16094825f05ca0f12447c00715f922364c78aee90ef42f49bb484b8516079a1f9c325166e0e6c1f989d0904720cc57147bb82e619ac34c479d88221e662a786948a9310440a4869889bf243c80c447188e227bc9d289e888e311c41958327141d11c651683311411104634c918102f90b863e88f2f0fa90a5651f893b147107f690886988343068404081f9887a3baa0ecd165254e28b20e3c6d722364b741ac934083431b5c8768ae2815b4cb44098b02813313e44ae40078ef2208c0e380070dba1b6c3ef81a105c202b420a84f303b21f8404c87dd0fb639442ed85ed24e239145778a9f143a27f45628a7114762c0c57d81a900260cac15e85391cb640346b789411182260c25690d703fa07e43b9826b0dd9026604c8ab283b30b840568349104623f400340ad85c202643ef80070db61b7441181d90b721f6c79e80ad0fc20d0c61791430bb6178464b8d87152a284c53f8a6713e62abc300819d07ae004c1988167227e201a056c82305c2076479e87db0132001c36d86dd038e1f8455989fd151229c47108a3b1606176c61385af121e21ec80880ad015e11c457141d98fc229c404c8ab30fbe2b5420884df10460b8473f82f10342001c36e81c7158a2bbc50e89fd1512388451d801303520cac47288e9070a0af442b87bb10de48f489c86a51e9a0a540ec4539857a24fa26fc82305c239fc00386dd038e0d0c61789810bda1f6c8438f8b032a33a4175838300ae28744fe8a8915c62c0c00983311f8a059c9ff8910898b285c3288a2685c30b8404c88231566394404c800715661f8436d81c705c21b7400f8539135e137c2628b028a73223c17044df8132001c55982e10fbe1b6c36e801f038e26bc18684de85c302640d087df0a721f8452b8ab313fa29c42a482c30fb62a2458182e1158a0c346a342e1800e208c29c809915661f7457d87db160615245448a570fc229c416187df15aa1b7450e89fd063e1b6c54f81c715de176c3ea82e115c643bc0b389df13c2278c38f88ef10ee25dc7a08f070c4222322a4c0070db6071c4254539813206843ef80070db628ec52b8ab31012152418684278fb62c0a04cc1a1000e1b6c36e81c712361e643ce85390132001c36d86dd003e109c1b092390bf624e40aa91ea9237001c04c882306aa23f61dd937b0ff914e629c879d8fbe397a3cccaef0f322a7a29cc0990692001c411853918421fe43ce8dfe8a73208c04c84f3069217849f587db0fbe001c36e87fd178615fc29c92331a7a19f41fd84290cfd19f618383052832383229cc43f085605cc97a8307060a02cc146941889fb0aac98740998fb60262262c1a1000e1b740e383c70fc63292208c0070db62a7a04cc0070db62a7c3ef8ad50b42026427e847f0fc2068400386dd038e208c262867d0a720d0c6179133228617840ce91f5032a2e142de80af08221f7493885610d721fe430d898b241e) (ReplayFast.packedGroup 6 0x4ef416b4ed390321f9c5778e5d0fc61f6c76987d49daf28ec57e8afb1602474450e4ed3869a28ec279927114e22c045448a1d252632ba757c7e71987330c5384e9787fe100401e866d1cba15e42198d64977b48948df4539977a14e273cc7e324e139ce94b89e9063e28a272ec5ed188236ee3f28ca498831f6c5804bfd90321f548b486e726ee460434c835f02f9231e2fb86e122d108762f0821c81f307c451640b39b5a2bbc50e80f914ae13449438dad2646176c05988c715f502ce418834917fa0ff473983050cfa078c40880b30f2a3f52463ca57250e4c8c2ed8831069203e42688bfd1b5a0f64581834913fa2b8c54f8ac524f2004c46387a712b6277440383cf0b7a231433e81e3032a021c7088f9f01862b52463c34914764b340d4820d06560fc44c68305118e3102322c9850d6a11bc76840f994ae17d41a793230fae36ec36e801f0c8a28ec544929301f1194e2ca8653011e170272bc2bf035d394e333921c9c7f19ac8544e298ab21dda1efc3df26d9388e1a08c629c1b00a42bf88d49c17033c9154dff906239fc68586dd00e1378e2ed8d6281cb31340724dc9906a0ac42c091869b7f15e45724db586a20ac41fe851b196e334c182817324012b9640f8ae49b671eac6fc87769b57176c8ef89149a4310ec162cd2118f1076e16281da9b4717e48484d938cb6438268fcfa12431191603e85f51cfe19144178d1e9b1f4a4c5804d87906a2dcc226844b02f20abc0164cd38cda20420a6ccd3029a1012669c053029a002a65bc821196d03ce0b98cd2800726e44ac89bb123216540798f7f00063fd26b8c47f0f6a430c65d81ab03463ba429388649adf178c5944d47862e0aec1f64d3b87b63e6269cc65721fd34d60bd883517f516a635885a897cb17b45f2489582a602ca433cd3b0d75157e237801325be16c446a80570abe225406347898e1a3b4a0b0c64d02c119262b6886725d61e243af88710c91300632c8c00931717a44c54b838d9e2e0a696c15b1a6d31269308c489a1717d48914cf790f616ca5dbc57918a12e4e1a68eac922b176c0039355173a36b436e81d9176e24522fec5fd172533ce2fa87d688c3161401c854d08c1337632192e897e7068c5f985c6999705ec1a38450981f1b7c6074cbf8a8a09bc4384ca7a26e48840ef9038993b0ac440f83fd187e2d8462d814723f92d861fe834508951ece15885810dbe36843d98c2121a205e42ad8f0d16c2113a643d271165932061ef8d9298cb1d7c62bc3dd1009313e160805d05b52fce3da87b91de12da66478bf68e07175c611865f1b6a329a17fd2df17ed04ee09d814105fd1c0638087030eb61d6483f4b6590425052595c1730d350e261618849108a21d491d838894d716c403d8f7d17de47e49e18c4c941f03dc02a495f8b0a152c33385cc8e3f0bc438f495d8622257209bc7ff026d16262dc8f6488131ef40cf41078b1207ca081c32721b102163f2808481f71f9456a400f81f6003a07bc0f7001d01b6036800e80a30144007400b8016040a004c009020d101600481028163002405840b3801202ca0fbca1d13fa2a7c57e8909151101ce3f280730cd2321a039c1cf080e1f940398405226606742048307015e433440887db141e07dc40e90c083ef101c3ed81f70fb62c043f288d312be3ec20fbc7e503ee20848604a0f80e6102418387db0fca36cc2ef90c08813102461944058386077c864921b060d01ce2039141007601cc25c920b080a361a039c03b080e450464e8072880b070c0f141f78f7e270442b87c903ee2c3c5128a9112122a9a0fbc2570d2608d40fb8b9708091f264f989f70c4a2812349ca170c4a284a202c2a11545095e5df8a8280e7101c00e803b007245041838693187e173c2ea84051fba152c5b49029038645dc173919100e636ac98287c9189d01ce0e182e707064504007917700e61f9430387db0796094c34d82570e0e207450787bf13762fa457e8b011baa2bea507cadb157218945894407a432029c89b83fd0812101c2028693186619dc2e785d30bd2283c0f193e3001d283e0de91ef1cb2470c3ed82e700f21cfc9718f428ba712e42f385d28db328ec57f8ab313fa2a248ea92d714e107f60db820f04221b6400e4125995604940fe487380322caa3e6c653012a3c5239ac7cd0dae1cbc7cb87352236176c2d78dc310f61f8c41d8cab16a6467433591e28e6b1f349cf87cd1f2e1b5c50787e9191e1cdc39a872f0e12319462b85ed0b62370c8b480570fd6076458083c7160621cc5b28a6b0b2a28ca591cfb9160129de3f48fb894d729ac5198a4f15020f6c4e34a6b94d619449d68a3494d74c2c98047cd94ee3e5c39a8b010e5e323c3f487e317e629dc64087eb19ba32fc50787390e1229ac99a8cf70f9929ae9288cf30ca228d40f88a6a8f9b00242f68cab19962c8c8f191f7024a152c3e64cf78fd6337465f8a0f0e1218f4679d39b1b7e4ba2640c7e3141e320266ec7e317e629dc50784d11901332e2ed85af0d7a1f5a65fc7e316052fce65f8f970fd21cd45f98cbf1e424302660c833200932fe5f987350fd2323c39b872f18ca2c0462b8ca595aa325e3128ab299031fac9664c7790664b32636c62514d531963f48735188d315e41985ed189705e483b4c47960230ee7dc8ae297e71cd43f487e3141e1c2451f8bf30fd6))) (q (ReplayFast.packedGroup 6 0xe8481388d88a4b3e8401e910903be14923c9c3fd068e05ec665844d04b6506a3acc3bb131e0b9a28ecd3910e23c7428e47538c7e191c88742d7857a1efc4dd8c2717d216848948dd51e161c2438e8723150e0b5c08d862b05ba4f8454142d7950e0af43df89b912b2270449a89bb11fe309c432886911922214459875308ba0b5c2cb80bb1d211d4e54382bd0f7e26ec61382d905ba0cb40ce81af25da062c74a8a8288bb01a400090f085af0af419784a905ae21040ce818b25da39b454140bb8956117426580bb099d13b624c86d50be213c4276854b18911b6e3ae865518491a7618790b119563df458d8c851899198e8f98c6f172d161624986ca8a6300ac3a2914c850738cc4ef42818502036c7688cab0506119c24f8029226a4c9443d428381b60a046558ed1202e11bc2988825106617840a191730ba215ac333866b0052009c01e919d0ea6127c00681cb05061f5c1a68a3b0b0a2a243318af7161e289492f89b10fd62c22331ca8915de0e6c67783f3160a1fac34443f387e628722c2cb1715262be458883f3144d0a0e02b801d0f961b9c8ad81df041e28ec4fe8a7112160a4c141870725fa161458b8b511525161615e8a89070a0f5c19382d9185a107a298c0db0bc214c48b985d10cd616148ce8b6e8b0b17849118ece8ad7441c89a936a8a6317843ea8ecf16de43e406d8b530a6115265879151161114c62f085ae850317841408ecf180a1f52140c5e125be036c00e853122e61744333866b242e00f4655919d0686314c37381df23f60a0410781bf036a00b424793088a63178406d853118a615222b4cc750c8a27722a4ced116a632aa298c5e10b5e036c73784670a5e50142f092df1abe2db45938d3c81b7178406d90b10bc2036c639882502ed036e06a80db104a4dda06dcb0101aa050c49d8a3b0bc2036c52b8e3f2442199c9ac40db95fa2c0c544831101b610c227bca8908630aec1ed8fe91669036e38e8aee81ab2bf42f0936301aa437c8768be7028646243f68a3f0fd62c0c2988c0c81ab17849b1801f15fa035441288330f96036c053814302ee2c0c0a18d9b14762a2452b8b0123120f6c4e387eb0a6105de21e8a3e81b731f42e740d58bc21f5406a8c230b9e17443338c51097a0034218869f02ee036c7b184f70d962d3c12f87fd147d14c645b8b0089ef2fbc51f44318b0a14c40158b4e81ab17843ea80d51e9628ec0a18b490bc2265404387d5061e295c15d8b032602277c47791b505f110be8c481439cba10bc40c91690dae1f540a1836106ca2e0c57e899508221f9c2188a71147628745c58bbd188110c640c81431cba1f541b08a8888231f8c57d41a58c5621a20a1c8191cba06942088ac50fca397421788190faa45a436a86d70286357c3ed8bbb0fc61f9c218863d160229c41878e8715f62b5454f89fd143a295c51d93bd002602446688f5110de18ac31486a711ce3e0a218c8191cba069434c44118cd21a620d2c7e702861f8c72e842f17761f6c6af91690dae1b5440c87d50fca056c2188173034a204420885cd0b9e1564657441196022b141e38a71061e2b5454f8afb13fa287452b8a3b277a004c04880c910de22446138edf1bb618a47c141a5903239743ea814302b62eec3ed830f0fca18f43348b01194a16c402b8ac51d0e27f452b904109ee34320a1c7e3085e39748b486d510322e0c0a186690fce06942a4922f0f390696334842f1cba45a436a8819170638fc8b984110a961a520a1c8191cba10bc3ea830f22d21b5c5c18ac515f62bf45448a1d0542050c3ed8b010fce295c5448a7124fa26f42b54143885e39748b486d7103228745448b8315fa0a844fe86d5153e1f9456a87d5061e0d0c3f38a3b14e2050c34e88c1121e268c0fb81a50fb62c0438686631ace3fdc48187590ad11a7640c8e5d085e1f541a18a3b17062bf45f491bf1881198e6958afc89b300b434a852f0b5d10be2178e5d1032203c8b484d90f261a5226cc8191cba10bc40787e309b248bc3cc8bfc89b3397426c8d5f0db5136626c8aef1cba20643f187e70fb61f5481588c714e20c3c76b8663185e21dc58044d98d3a1364a03469d9032397421794070d3a19a48b9855917fa1f8c917469d8cd21dbc3b687930d3910be72e88190fce10bc6af8663185e2f444768669102245cc2a4840b243e173a657d209097923b647688191cba10bc6178a5691db10bc72e86631abe1f9c53882c30fca2b545628a8913fa165466f88ed0fc637ba5e8c8190fce39742178d5f185e45a43ea83592056198c26c8aef061e21dc62049d78b2a42ea26cc8191cba19a48b984d90d2921de5388b8b15122b1443b8afd12ab1c748694877871627444eb88ef10b62bf420f82a1141633b44f3442f9da620643f38a7115de39748b486db14763a5c5448877158a19a45e888110fb6054c2178b010fc62ff494992710dba32bc50e48779d2e2a2436d8ed314ae1f9456a8e5d22d220643f38a710b2a255436e88770a9227f431e8f2292ab1f9456a85951da6295c3f38a7114763a5c544838515de287473c89549d2f1f9436d8ed314ae28ec72e916910321f54577835f0dce28740038e9716021f8c8d4929324e22b14743893e8a93204421785488db71f6c3f188c71cba45a436d88190faa0c3c7578aef24e24bf450e8a3b0fce06a435b898d11d2) (q (ReplayFast.packedGroup 6 0x1a043f2808512fa2fa4894852711fe309c1948cc51bb609344eccf610c1621a24becadb0b2a2b2a4b5c44b247e0f3249cc81d0cd2175c84c8b890b9a24965db85ae90ef1b4c85647f391fe31c495d821f01da25f23bdc3fd220a20443b68f708b0723fc75a86f50b05182e3068edb030e47922c1ce7706f9117e6138391057a0ca4662908d08bd021604280f917d244a43f19292890b09349028032810b02145814313810a1fca07cc0850fe62b5404280f910ee1fc456f8d070bda2fb207cc08516061f940a183130d9e03e46f48ae681f32fa41c880851606050c3f280f88627309c5f487d7061e44a43bd8b7e81f337543f18e26810b0c4c0428833023212142f687d506be07c2042c48502320c4c2f68085184e2fa454691290e3a1c2454380f9061e383c0f840f9859a2dfc0ce86c70dae03e2242c08515120c4c08c882f0bda309c1c882bd09a2409472884851f11132e2f68b82890b0b347398a0b062a279a189c119010a309c1c8860b0b062a14418848515c2132c6b5831314321b748558d0b12490c4e195831313f239fc52944cb833a06a44ec8a18890b182c0428583150a20c408c88ff184e0e443678485172a342c7678a53153627e45608d9d07ca024418a8c711bee2dfc66484a9030e23cc0ce8897128227647db84cb14322124009889f229203222c1c60b17d244a438489390d9e160c0ce86c68b07182c49c8be9072244a43848119010a309c15e8d6b05ba015c18789790b6a126c54486cf1062160c158809a92732fa41c891290a4e1c24318861f0c161de408c808511fe309c15e92930dde24e45438ad31062423c1268fd105ba0f9402b8a550b6a033c5cf493997d244a494986ef0a4e18c430f860b0232021437d8815150621b4427883111a2221c49c819d0352276450b49398b4223fc6138391057a35ac16e845d062a0cac52890ab142d20565f491290fd24a4a364c3151a8118de01780f48c172b8c57e839117d2187c6ea82699dde2b5208cc43d1949021630580850d5a18dc5598be9166a021435692930fd2021420a81190d5a309c1668e208233182c1b686dd04d204644178ba284d31b746d541198c161b741eb84150ffe1fc4166836d1c8a33347f589e510b6046446c92ca823302145f488ff07ae4aec0888b350a4e31c415e8fd1184e0e4408c830f16fe42344328187279104667f589e510b6277c63088ef17d22cd447f83d718e2182c04286ad0c6e0e4466a92bb0222149c15e8fd1082a309c166836d19e64a346ab8815193e3dfc08c861f04d118de20a8c2707220af42d0862d04a2189421e8c270fe23f6c56884450f9102163f8893917d22cd43058779057a23fc1eb8fd10a4e4aec0888c27010a21b44cb872b16fe31c437a88b5030e06bc0f5802512d611c65f488ff07ae4aec0888b350a4e0af404d894b0d02183431b40858c161054166830f064a1b240428a1308e2286c2fa8d60810b2fa459a860b0d920c9c188830f0ef223fc1eb92bb0222149c63882bd1fa20e443f886dd141e11146358cf3010a4302507c9eb10da27cc4fd8dc3132e21947ba872b04421aac37a8ce112391b261938311082a309c1c887f1057a168431686c9141e27ac96189f9105e4d0a507c44526311b261928415059a11c450d8a190bf62e0a305cbe911fe0f5c95d8111166a149c63882bd1fa2309c1c886c9008221b44348865116a2344442889b15fa2cdc3058d6b064e01a431285a501ea00bc0fa894a8c17061c0d7811107ae0b341b681eb0d1246fc74e80bf121a00bc3af8ba901ea182c65646c985b20b74192818715fa21b459b86c893b3409436e835f056217d42f8936e938f015c9f082dc899f24d426740338d5e00ca4dec4990bd616ca22dc45b1e6926c689b8f851d7523f65308321144d1d3e36293670e9d22fe3fe909b00fe2fba3a3c6a505922172364c8b5035d17f66a588bf12110ae640182b91009161e73e843d21820d5441385fd02fe0eec3ac82e7260600dc8f8440d956e189456c42b9974a307211bcad70c4a2ad204ec1770fc202720f2c6d517b9027604e8a711ee61b54803409d8fbe0272055cb7b1605027636a87e10fba2c0c5388fa30e8e02741e180ab19d21b24363846f05da0b9c02b83551c2a1fdc80287d10bca2f6c5c288fd13be254c47785ab1b8102ae36a80ab091a1b1458186d50fc23e8c3fb8bdf200a2dea055c7e10daa1d1c3ee81bd046e02741e18fa323824c6c78b82b9200e103470a8b0314e202ac4ec8bdb1c8a23f45d789df11de370430d8a17157e2944a0589f68157006c36a85e50b0e12e40f28771052200f40558a0e831f063c424499d80b22122068c0d110f526560b383310191255e417902a927700ec01b867e927316840bb427187b609c48df490b9066384a476cb9511da3a2c41e490386b2383a476cb9512f220f41af801b09d9239e047808b166505fe41383550776112c229814920c205fa46cc34f19e50d861b08cf2918f1f9461d4767806a26743b345478a8e3eda437d321084e21ba1d3caa315322a845088a9d152e0e9c5258957145d04ce0998d1916a923060d482a1070a479a3cbc7970eb20fec98148b78bda357a43bc143103121be580932116061f940a18c3a9033187c571480f93722ea48db8b028f972a2452b91b512711e762ed85e122c11e663ab8e8e8743) (ReplayFast.packedGroup 6 0x65a091c19f0675011602c8c27057a0e4416e8be9023644a405e8d6b006602ec04288ff0b4a0114091871b04863f441be81390c1a03d444f888500d20cbc7708b06824701142d286ad0236149c3848057061e213c84788870dde01a405b832f062a0c9c1958ab914ba2a3c51182b10da616d42d884930936126400e82a9043236cc0e081b7106a00b472086051fe24c2402a4059984e0af41c882dd023635ac04280590b4a01140918069065e2bfa0fac60d1dc1048e5f483912252149c05d88ff057a2204443889b109e1bec1218fd115f20df41f4860d01e9016661382bd07220b745f4811b2252149c6b580851296048c197805915ea07a66ae8e4682470af45f4912925261bbc613839105ba048c57741598c4a01a2091cbe90722046c894852711fe0af437d85c7109e21b4450888711a21174112862503d102f657e80338176021447f8c2717d20e4415e91291baa3c2c38485270e3a05642d081f50c1218ac0198d6b05ba015c5a5884f10da221c468845d065e02f41958b1515ea39045118f1102462a945658595012e3f3c73a403383ea23fc5f4839101761de46ea8f0b2252149c315886d11a2099c30688b5057a252c0198017160507d60ac85a117d202ec89485271e16309c16681f5046e07ac1968f731bb6095e3408f60846f07d411b8be922521c741c88f0b1baa23fc20641f586da0b343f88be9010a1de456d87e9231905665f4808505ae02ec3bc8ab91b06232444d8635162a05641c8912911fe309c15e801704ae0b742d2805d03d2252c0fa837885af05645f480bb0ef244a438e8f0b0722375447f823705ae2af400b840d84ae04448f28267030e3d6c466425797d244a438e83910a4e3c2c6ea88ff057a213c4368485114222d4468894b035e099c025825685af08dc5f491290e3a0e442938f0b1baa23fc61382bd0c6a360c436889b119222d413381e905b20cb40d7800104af061c9d041e997d218d489488ff057a169402e894b01ea04e40f4423797d20e4405d91290a4e3c2c6ea88ff184e0af46b582dd065e046c427886d1142221c468845d0b4a01744a581e9160607d61f383e903ea4f920f4cc71257618dc0fa415997d20e4404280bb0ef244a42938f0b1baa23fc61382bd0c12189431588d3157a213c4368869110e234400b80c11ad60b74197845c81832fa431591290a4e23fc15e860b02b102ee04288ff184e2fa41c887f1057a0b341b687e5118e07a405d91290a4e25f411b8b7f05b2376c126884f10da228444388d10182095c2068dd504ce010416b80f50c4a3aa405b86d885af00bc1ea80bf817e31c2153c625156d03066138be90fca231c0f480bb12fa08dc6ed91290a4e2dfc1268025133221a434085a11ec2030454683a108be1caa060cbe9072207a405d8c270fca231c4be82371bb644a42938b7f049a21b446888ff1baa0304133c391057a0de48f28273017d03065f481e9017644a461387e5118e25f411b8b7f049a376c15e85270b421a047b0860d1296062c73b8391184e2fa43f288c703d202ec4be823722522dfc1268ddb11fe0af4293884f110e21b446882d90b42375422e84a904ce22d401987c3138a216c4e0893510ae1c745a588b900ae116c7f782a71c860a8474e842507a6030475b42a7950e26f453e426797d207a405d9129184e1f94463897d046e2dfc12683911bb6149c43688b50066118c7c14237872244a438487f1059a0ca4726832f151a095c4f7871d0bde2a1c34e8f1115020b5c53e4159890a252a091ccab11a502ee4be87e3118e099c3368c2707220af45f481e902460a9c16c805716fe20843f288ff160a2b5c98e91291e16149c6ed823702b221a44de84a90c1632ac550894b158e1f0c0c589c11372212449a89590175099e6138391057a2fa446381e902460a9c16c805716fe1f9447f82670fc62c1456b931d22523c2c31285271bb608dc427886d10d226f444388d10c162a8405f845d12960df40c584850f8e39dc00989c108c6116c26744118e3a2ac2153c821061e0cb41978a1d082219b41ff82a708a205ec3f189fe88230cbc41087e50fc6056611b906913fd048e463882103d22fa41c887f1059a0db46ea8411061e0cb418b832f1442296c50083fd02f6048c8ba81590cda00f4669854f8a9e1a6a208c7e503d20e445f48dd515b2309c5bf83a197d244a43158a0e83d3231c3f28c2717d20e4415e877922521c2429383a108221bbc38d929312fa1dbc5bf82d91bb64fd40128999142207a415e8583155a169402e8fed129507a638d852703d2160c2d28aac9423231c5f491290e120e8420886ef252625f4508876f903a0c3c1968a1d05621b4c6df87ab0ede00f42008fe094232fa489485a10e36149c3408c2716fe376c7b08a0fa7ea160e29388ff07220af42c1860b12952766a0e866c874302141d08afe92fb021457f43a1951225f45f483912252149c3bc88ff184e0af41948cc512960b646ed83a1211a062c434908f0d4e1bd41be80411091160e354871b0b0525f61c888c7103a1f9447f87f1057a25f412b8a830b2a183454083790cd2175c5e983cf17121a648d48579028e2f1a4becbe9072244a429388c70d021f9404288ff184e0af44be88d30652331416c8ddb049a16944ec497d918e20742d0897d0cd2175c5e98699028e464c655497d918e)))) (q (q (ReplayFast.packedGroup 6 0x48ca075c5f51d9234dc0a581808183018c64d400b99d23c5c2de88c5032a078c9249325050a0e043f68121001502fe24585ae817b204c04e40bb97d61efa054c3531ffd026e1a8897080d30ab40164059983600b2025c8250fa5010636381b703824cd2019c98313961adc3fa819d070649fa00bc0bb002e2c0a017c5eb2121005e00b81eb008218d40194017805e005c61382cd2346393404d806901d501060178be90722021400b91290e12010447f8c27057a0db40f580330c6204446ed862b06f24794187832f16320ca454183cf030e27bc53f8a850bde3aec540805902464cfa019cbe922520e442938041049a23fc15e884f090a2284025402f97d2021400b91290a4e0104126803311fe0af454783d718e24aec0c3811110da213c432899712d202a44a5860d1dd200bc0f584708153093435786f50e55005e01980a9002e010447f8be92252093429380bd017e31c40c380c103d606a484786f500822fa48948527049a219405d82bd059a0e844a58f731dd2095a060cbe92252149c020824d10d20af424280c1005e252a05fc04117d244a41c88527049a005c05480bd109e23ec4438085016e105461382bd07ca067c242833b05b2252c2d29080817b02140198b0d11fe309c1c887f1057a0b341b681090c6204446ed8ae906f20c3c41a817b079e4eea054c017082a01040ce8033010a23fc6138be907220af48948709049a149c05e80bf0c6218ac0888ddb00d20de48f2830f143a0f3c0c382b10152065c56881f31d7608648a98ac100222a6c02c87bf15c206bc4e086cd116a24d423789471eed02fe5f491290722149c020824d11fe0af442788a10276026c0f584850097252c0d2802f0002061c1bb837d07d203d2017c04117d244a412683910a4e21b446888691166213c45088ff057a06bc66a8225009603d40178139017d04ee0208be92252149c1268865017a005c47f82bd0d0220d40bd8069090a252c50e8bfb079e31c495d81870c1a3ba47b04123938e16c202cc24d11fe2fa466a86af044a252c46885990b2e213200bc0410066021447f8c2717d20e4415e8059161a280400b9129034a0cbc75f8ddd09520934293884f10d23d8409d88a1116632e466a81af1372061c5d4837d1bbe03d202cc0590246026c0f581f5034a2fa41c887f12182168404d81eb2252149c020824d11fe309c15e89f715a20cbc6ee84a91972213c434813b137222844598cd502b107d60428be922521c24020819d03e61b1c40a4159975206bc6ef93e682772fa489483910a4e0104126803311fe309c15e832f1bba213c4368f61211e22844688cb9034608944dc80f51752377a091cbe9010a1fc402c91290722149c020824d0e12067405d88ff057a280c7208ae90c1207cc3168631157221b4468812314461214158894b027629741a28219003a3e3c57a93ab034633540fa8224827701045f491290722149c126884f1142021447f82cd06da367402580f51f5e04ec3644123859a07ac7b94059810a2bfc0ac81230d02309c3f8836d00d20164075cddb01d5016641a82cd061e4e2402c8a1c81d70af40208be9072244a42938485129609343408c2705b216940d28f6080d301045f49129049a0e44293803311fe309c15e899b08120cb495d82d91bb6423c07585a500d1056634080410066309c5f48391057a25f48948527049a05644cd8409065a376c3e0908f10aa1aaa0acc08502b206940f989f6834b01045f49129049a149c06081a482b301045f49129049a0e442938c27057a0cbc75f8ddd1ec203044344123906a15e4091868102b2021429b8039008200cc5f491290e12149c12681f315b618ac74987f3160e423c6f381a90f5e0ac451141598a6e0104019808517d244a4293824d03e608dc2d0815913ee0e84315908f10d206a4060415980822fa4894824d0722149c61382bd065e37743e081591ec108de0208be9225209341c88527184e1fc415e87c9065e3afc6ee87c1155a05667498fbc824715e401c88350d0201040ce808517d20db44be91290e1237e43d482b1055e1da42ad85550ab24a4c86881230d9a00b424884971c06056430c90e300a617520acc04117d244a412683910a4e309c3f882bd0f921a4c1978ebf197210246ee90e51ec1048e2bc8835024637e436682af093643440164123a1a21cfa034c60d1ec101661588fa108a225ac0b98dc9007a007415440458af237e43d88dfb0f15010661382bd07220b746b5803311fe2fa4894852702360164356804500d2213c84788a1110e25f4197894b0dea0ddc1be81390082056407a40eb97d244a404288ff057a252c0cf86f518e101a661382bd07220b745f4811b225235ac05d808511fe090c7e8837d02720104034862526c203d444f88f901d62c541f283d7024503ae61382bd07222fa447f91291fa201a49b0862d0b420f3c38d80bd1ad602ec3f8832d198a287405480eb13fe1fa43e440eb879e0db47af8237276a2a4a054c32d143a0c5c1334069984e0af41c882dd11fe2fa4894824306fa01040758fd102720f3c38d805902361c2405e80571ad61fc44be832d198a0c5c1978a1d00d2220444d80f50c12187c054826794a6292469a9388815302a44f98a7f218208de1588197906a332a054c6d306da1b1c36281b70926015459d80a913f227fc4f78de7106a) (q (ReplayFast.packedGroup 6 0x366c5f2480f976616aa20ec5db25be0d0c8fc8677092610723f9c19503c51f4e00989948f97191c31f87c981f62c0a2bad27b15c61f9456a863f1589145620090c689e32a3418e8a5a89170cbc4fe421780f6085a12ccaf91616422c588421786ba1452072c0190696039401e81df042e0162051c0a310e5039600c834b09e200b48a7848b042e077459d80e4842f085412c821689e312542ba84f08f670d2c6fa4797873a440c4e647939ef21fd23c5c71d05423dea3b7c75d16611da61b18cf28bd3452c2f48dc3003e03ac4c5427f83861b5c1ac8215043209fc15b8ce925a11d4e0d080071f2e02723a5c03b006e028239ecf29233d14c642c849b04d9044e014849b0a6244d42da40c9818e0324438811311491cae46a817d21ba20e2392ccbf10c91c665e1940e8deb3aac66d46d9843e086c04c46cd99c62442364d1910292051c18346af96022b8c4fe8a1d25e62a22355c63d0c3239120bfc007068604e4413817f04161e5a262c8271ca110ee04887ff13120c3c1af843b11e6225c4a080c71a1a004c262422d8aae467a03ac03d08063ff43558075025208b41c046ab897a15aa34ec343038a4292349c15722dd1a3e2f6882f185d19de98490288ceb4c5492491948c6f1d2c43d44e596de3b4402b893d10f502d61ad8cf3092a139405a4613836a4b521e4c3c91459183617285b4879328a41e48a3288bf117c52a435780fa0d5c8d0456f893615ba305d2dd0beb1b4c2e4c33f1719142e28592c88b8f175c5c445a58dd61b322c9c07f23ba00b21e2c3c50d95098610f822111cd0726130800d0391160e2f985b6899f21bc267457180760d147d08c588adf1cf43664567836a026a2a2c11d1ec1139e9808b02827f17c4571813f1589133e8de8b068933029c4b18676890b1c6c38c886488e32ba456585930c7e1f9456d44638c263b6c310886888bf2a1c6338ae087330e649d4445b9466165451a42b5856a2bba212c86f081110364ce886888132b1456a940913f90f2663389e885eb0c7c50e42f3950a1d4c54042b98e7e2fda15aca3b143a1f2c58042ad8612225418242878b2a4be2120cf052335064e0c985ae83f717ac8d841939c1a127a032c6df09cd000e00180650812419c51f40e3903e5072032d06700ca000c86040499cc63c6c07140038fda1f9400185b914ae0f2405b87c1137626e45d48b41160629c41618b391c2e0f9402383ed0a8a0006000888a808f23fc1618b391c2e0f947358e7b07da151444580350092011c468894b1b3a0dfc1208f6680cb0eec032882b1f4a253c0b4c7410ff9043e0ab915c80cb1f6c52b83c90fc21f743e0880f26422c0a001c0030fb6000c06987e5218201bc1a9817b0bf22084212806516e615ec5b24065a7da263c206844d050e19b434c4003a0ce043c0018a57079202dc20a84c31606064c3e189bb1372270c5d48b4112ee1fa42b3935d1b2a07ec73d8edf00ca2abc55d8cf10c8e4da4318862f0ec23c740b4857080cb2ea45a08e7b1b2a256467d89ad0b1a1aa44288875125a019442441fb8ace25645d481fb155e3d7c57541fb8f72191c61c82f30b810196049806483271f7c087c00314ae0f240698b031c8a430425987e126b5034e2f9807d2542034c5b9400394ae0f24037817b021e10240fd802b0a3215ec1568835135618f449d82b526e60d4c3e089b903262ea41b683a9000611241e7880711e9000e3e089b917522b745668b17161e46cc6ca90f30db640247a78002855b10240fd857b282907ee2fc8b732542043c0bd868114ae0f2403784c321220d4c3e0819325de07ec1568aab157e189456642ad8f8226e45d489c1134e2f6c6ca8ab3135a0ab450b8add15b22b4c319863521b61c74438894310ca15bc81842ad9752365432882b90c4a2bda0c9c9b9175226ec5f48f0f03f6064c2958fa71559064e5a08ba9135a0ab46ca82c31c2e39ec328819310e2360c56c41fb95be2fb458b410f8bf205ec0fd8c130fbe1a0c9b9868114ae0f2403784c30f8226e45d48b410fda043c5818d9524620fb2087c7c113722ea44e089a71376043c53c8a7b14d228345338a7521b626b43198851166225242b7863508b5043e5a08ba911fe18241a982c3160639ac73d83e5228a2ce40438c111e8e038c435803522be01e445088d110ba00b40c8823b1ece0ddc1bf810f1f5d07ee1a98665074217e40bd90b3002218f49b98a57079201bc58187c113722ea470b880703f60ea43f4872483f70f3c3e089c110ae1fb42248a69141a299c149802105ea07ea22ecd9307dd116e8198b4a881317e42044425904205ec4ec85c887930f241908a56881b114c12e93ec881305ec0378353105a42443ac43c980de28721d0c17b1b4503de03a80f702550e4641081110f250cee1a383fd1d750c5633a89c885df199c91042dd8696321216bc35103821b4c0e183b916d50ae64ac8f1501262ea44d6880721e60bcc73442ad98da29e2142c6df2159064e0c98acc84cf10f415c425794764e5454f42438e762f0c66d4237851a0bba112c5ef14d507d62da849b187a0bb20d2c2b1034907060e182e6836f37243d98741178506961ae918a833f005c5e241978aae3e820c0c33f079105663a2941082971b4c621413b90420ff44d08cd282730eec96341239d86232c6b74111867a1a3c3bd866d02f6) (ReplayFast.packedGroup 6 0x439c52b41d1887a27cc5268601225502163f880df17262c0c544839b03a215d40428a711f2e1fac9498c9514ad07463f880df0dc21f4441e8b931d5a0c3c5818a89122a1fac7dd92930862295a042cb030fe20b341b68f73010a2e4c4ee8e1a81bf2a24020c1190bda050c581804114ae3e4c06f404180822bbc08c85ed03a24d1c1f9895715f9074602081d102862c0c08c85ed059a1fa456a829514e24ed404289dd1f4e2b14140882f21561f5487e830f19250a563f581d084e32e446ec42678882050c5818b2f25020f6c133830c83a301049498b3513a22bbc5b88041023217b41668271105e111485581d084e3110456a8afb02862c0c9498b3513962ea49908afd20de09c4562826794ae478414040418736050c58181190bda132c13381eb273e370c707804126420a5457e827114ad010636b873500810a56456925d13fe02e459742678232132c0a18b0315fa287407c8a710fd6099a07cc0f909bd099e9908f80807f00fc17c4251805630a210ece4915dd086e01e85790cce233a104c47f1c31074641782e08343168421e924082bf1f947dc415d94ae0c6450e410b8fca4902063c6af14e102661b48ad4804b00946344097872a3a4a025cb01000e20942fb8365013210549ec804b018e025c2f685af0b62027e82b852f08c1025e54f8a3b02862c0c53883d706ca209400387dd10de1f7c56a8097185e0d0c2f0809f1a0245048149133010e067473a92b70bfa285204fc8250fba30bc2f092b90286001c4378b0307ae4d944ef809f15622ad455582391086284a04fc825185e17843ee8987013e2b0c8388ac6813f209495c8c2f000e503204bc143104a1f74003886f160610541b280970faa178413389df11de10544db409782861f743ef8ad5000e21bc5818a7107ae10541b2830f06b2025c52c8a4d13d6282c15082390026189c6a5809f13c22794388870f134e216c4368b4b0f0e108c45a85fd10ae158c0ae81b103a22cc204bc14316060c3c53880070fba21bc59c89df13c2269c4ee891911fe0f5c1618d2306b21f7c56a841506ca025c48e8191021627fc4f989e71d6a027c14e900b0591042e3ee8afb02862c0c1878a71000e1f744378b3913be23bc67580890fbe2b544ee82c31d6a025c48e86a9108a27844d3891911fe372c14f900b05922aca04bc7df0b7d012e9ec8099160217dc003815f15fa050c58187df14e20e1415e83d7082a0d944128681000e08240d08bdb0bf61f74025886f061e352c77b81f113be27744f2934311c623bc47f885b1b8209441bb842113e227fc4fa821f012e042a0d0c143160629c400381a103e108260a18b03000e3394294415f81324f645388385057a050c58183d7160217dc1b28825000e031c10d87df050217b456a87dd0b5e1f542d8846f061e015c0af82d911ca237c5ab8ba91f4e493a0afcb0314e21054104815f20960d3450d421b95de29c40a18b03000e1f7443787df15aa49c415e8d4b1dee277c4ee891d1322163c30887991569031e4478b0081332c043f08b010bee2a2404c88250bc21f541af830f14e2086c14a821d078e0d943ef8ad50fba001c1b885bf1566295c437814316060f9451d837d094e17840a18b0313fa018c54f8a1d0026203c239847b018e021c04485cf0c7a20344ef862711c63d5499440c785f223ac063437d8bc2050c58191730ba218f40438d3f10190dc61b2880881332c043ef8ad501320dbe2ca8ac481332c04538809902861f7c56a80070fba21bc5818ac50ca2295c1f2880d13be050c58187df15aa19441b28c610b11026658085f714e22a2410d829502861f7c3ee8365104a001c1a48b9f09a22bbc4858ac515aa21bc5818ab314763a6450e89fd057a0cac3288099101a278c1be808b20b502660318651079e0f9c1f48307010e3edc6a184c712b6004c1c6838f06de0dc450f80990e090df603189df0c4e254c4718c6117ea287423d8456852b2bbc1aa8825000e242c3ac817917de504210dc21b116e1f7c6b68bdb2556357c1dd83550d5a1f74003940d0d5a2a5c79285611555086e35681430fbe2b543ee8b0314e20d94412800704360a042f684d10b5e1f541e385b108de0c3c1af8057074e0a544f4845b146610ec5144295800e21bc3ef82950b2a19441be86a114b210ec4ff437d8d5a22ec8b883e526650a565638ac9142a06a47768d48843729c455987df15aa1f741b280070b1e086c4f489ff14022ffc15e924484372a7c3ef8ad50b1e1ab400387dd10de11fc938821b00c614e210dc58f0d5a28f47028e01052a2d6448b89830596018410d42c98e12050c5818a711cee0b2437b821f209e195c32a862716990b2653888251d4e0df210dcb6310ba1bf437f82c909f613d410d8b428bf733945814365904a17ec0a180071a9e0d9458187e10dc917de58085f726e21b8450e8b01000e2bf43ee888115f617dc21b872726e21b540a18b0311161d5c51c92731459222e0a18b030eae17dc21b93710daa22345444881904a17dc3ea830f26e21b8436a87df000e220480787dd1115183e5b1885d0c1e1e62445ca5715de287457e8a3b15f60aec0d48d49125626342df88e920bd22060a185f726e21b8436a8b03000e1f843ee8e1523ad21ce69c90f3166121666ae86b8858b0b1473548518be23692426c5570612055e0ab8c32902b))) (q (q (ReplayFast.packedGroup 6 0x1fac090886f02a104863f6812102321fac94984cb187504860d08ab3082a002c52b83db01aa27745f48b35024228ec0a8c7ed0016295c01b85ff081104860d087eb0f7a133c5598aef09960a5457140d58342002c01b87eb165e2acc9808aef099615d201bc03715de03543f581210fce2c0c0058151000e00dc15a8b010376176c94992710c8a2774980863d16da478c5b78ed1216201fc5a9919f0a86125405f840f214600b20a8c1bb024220c40a841bb82420556003817682a304846bc800b16922022090d3d90fce1fac01b929326560484938800b14ae2c0c2b48aee82431f8458081a1156600dc3f5874916020354938800b14ae04840a18be5116e382c5818a3b15aa0aec57e8a1d15f62bbc6a4860f0419048619681d081ab00dc995808101aa04843f5814d80ee311a090c03726561fac0408b012526176c0058dad09be2e743f381d9024103560408b010bb6408c14084c31b7a037c12b405383424f62028c119009500de3f081770bb63df400580531f2e00dc0e3807100a202c401c8155097a478a028c5db0cf100de0298f970bb6002c01b85af10f618dc058403780a605340dd925904521fb47cb87e700a2176c005939f03ce212c01d8037070212f413185cd0d8e19ec36780d4829b05342ed91f8829b014c0058f970bb616bc43d8637129a02c2090c00b1606176c52b84f71475014e2ed8053264a16c2029c5db16da17442ab8f97097901462ed812100a2014c4078cf6824304843f6814d080a05445b6460f8c1e260a446ca7f0c362a12445c595186a1702433c76b1605210e06f8a3a80171fb43f3800a8d3b3154544400b80164f621d8d04d15dd04860908b6e8017002c61d42678c3e1fd451b839b1509002e99584d101be002c51d932b0bda0d0c133933523de01fc8fc426780561a72005caef265613442f686ad0fd64a4c06f92710016408c5448a3b1086099a005d32b15aa134406f800b0d1e28ea005d32b09a21fac06f86ad0bda2c0c51d886718a62b143738e3f03f6394c1d8803d0806002a433c86f0d5a4a4c83789df13ba261c5f485af0fea11bc1c188670f21210e5d48032841b2754106427184e23e9a3adccdd16050a663ad8298847b0c248889028808721c402186311ff62192021c62f11ad00fe021803e808f0f5c849841b113a2d2c11e8fc8800330441618001008d1a161eb8bc10d0a3faa412c38b0d0a301a407c5d918f51ac63da86b112a1019e4348cf9110a019a3cfc2c110911c6e38d824b13991e3e38d83931399112619e921917aa112405793028f1b0cf4182478790ea0b2c42447698bae47e205fc0bf263d03f61cd895d057603f23b3c78d0f1e20d43a08c21178605e4227920d0d351d6641a8deb0e31052e158814a8e6b0aec73d47278b021b443d4416b906a1ff48688c2080d320b45e1816b089605e403443ff906a15e42bf803d16e644141ff82ab27810c2e15883510895091e1238e34826304c40b6415982b200b20a3c33d1f4211249818147006e1fcc1854117822e3d8236ec26d03e620d44cf86950dba10ac88a870597e24c7a37bc2e50b611b7613682b108963e847f392e48d5f05ec2f7899f16e64a82308c01f1a3917ce83a88711b05085e02b86cb08de2542072c5f3042e0394051c16f01450b4e35b82d30fe918061588ffe8bfb31fc00145fb937225644e089a71eba14ec6c68b988bef025417c81410041019e2d5938f00cd16463e189b9180618cc5a6455d87f2113a092c0290bae049229cc1f50b5a1b2a294c9591eba1d9a282c6a11cd9139e3518b4489bf1b743b444db89364462263c4bb23fd08d611a93f0829315e42bf88351c962dcc5e6814902f230cc2c844618e66379c3d4889909b600b4282855c88b72b8c22bc5ff03f111163ee8b0080830104025443b9566068462044318fca2c8a211c14308032b8c1fbc7e515aa0fce3ed83b38c3e2c021bec37d14e10e9e40e82ab0f1e334a088cdb502210e5e0a18aff0fca0fdc1ff840107fa0e5c538803d14ae05ec0bc84350af20b0c4fe8ae506461cfc3999271074e16fc59643a782862bfc3f28ad512720dc21cbc3ff080200f42bc866d103a1a6a1c7c38317950df60cf8a3a86e339b456243698fd62bea1b2cbef00f616ca196c81916010a761ae8dfc83e70cf42bf85791f42361a0c5d3211f4a001c57f882b03e628740c58bc3005a1ff4384873b15de49c46c483b31475062e990882b0e821ff41dd83af147629c48d18ae302f6062c4cf41f3a642001c57f882b0eaa0ac41ae907307762f0c1d78a3b0e82374453887af03e61b4c15e857f0a5e2b549388ae3053a2acc74885af0b2a1774562418b8bc64c84170800715fe20ac3aa83650a321d042bf87fd230650449878383075e07cc51d82b114e22f6c50e82bd065a1f144dd8c271cb635ac16c8ef503162acc57d86a716890d96990800715fe20ac5e187190e121cec5779271282e28ec1a68d8914390d361588d5a85c305ec2f7899f1f4a0e5c2d842c993722d045d489bb228a074c023429f88921e7c226429da64220ac3de85a10d021d543ff87fd07760ebc51d8a711ee60af485686d303e61efc93885bf1d8d0a5630f81d18fda2b52042cb0301be1fc4544839b03423ab45c9830f03a2021414a88090ae90a560d080df15120e6c58181d109ce277c47185b100ae) (ReplayFast.packedGroup 6 0x6ec020800b00e22bf49da927481571f7c003804100161f6c05540bd81a21b540e0810106864ae44bc843d038e001c05e41c181a21b541ac93951b8e07040e1843d0ff6071a080ca5701a21b5406a800b14e22a244fe8a1d03ce2bf47968423158a1d4c08041e7800e2c040d08f97156503460dd80d5001629c49388a8915de27f40688a5717160c6c0f38a1d03e2001c5809293234a02d20f8cafb10de2bf49f7933a83cf002c53882c306b24e546d3843d0b7e42ec56240d193fa0354068939503f103461a18aef151206ec06a8041001629c450e80d116020684949838b0f262acc15084691ad22bf2068ca1d03762bec54480d5000e21bc57e933d1aa6034207cc43d15aa0354020800b14e22c0c321861b111a27cc55b83d702ce25cc07c41c7808243020ddc7dd160229dc06a419b8fd22b520a8c43d1de5053622b80d4828b2b5437980d4827f187423141218dfe1b6437e41019602010441e879d0fa103e6343861b0201037e4bf86752051037602080810bb63ab206dc01713b903560208ae281a30a840058a71239e259c1eb838b18822c0a038c053003e01040058a7115122b8c50e8afd153e15b4150807101aa036c51d8e0701a227f44ba89a50662473c0b389671e82359c1ea83d72206149c62a811d0f9219045a640db808228745718a89001629c41c283251d66432c69689fc81ab01040298afd15c6002c5388911121e244c4d38f6b10de034451d801708890346461889300e22a7c50e804115c62a24029801f1c0e0d0c4fe81f70662059c0098d5880e303f450e8a8914ae0c640058a711716014c57e82a100822b8c0389019203a28ec22d89fc80e3002c53882c3121a1c7c5d4843d0871014e0038b0103422acc0038b010082014c2ff8a8915c628744fe8071016b187c3e4407182ce0cc40058a71206e244444984e480a728ec020800b14e2014c5f088171ee5014e01b800b14e2001c580801711222a24020834f1da221ec0438ae3143a27f43e98a9e808301440058a7102862c0c2f68041105e1f443ea830f01a21a3c1ad8a571c2a014c03888ef13be366431e80c3061901c60058a7114ae0b0c8414041808201c406885ed272a240c1408ac480e301042f680d1120601c43f4844080e3002c538804b02862c0c2f6804101a2240c5448ad507ae3e9c4ee8be915fa2554577404182862c0c0058a7103e228ec0208a8901ba287457e85ff02862c0c0058a7100960e2c1eb85ed054201c46298d9b15aa3e9c4f2885b083e0cc44fe40718bfe16e40058a7100960e2c0a18b0307ae295c4e782c30d9a25ea020c0dd016a17b402080d515aa366c06d8c53142a037c56440419512002c0a18b030d1201c40208a0880e3002c538804b1512050c58180dd016a03e451981431606012c0058a71040e01c451e40d58c12037405a812101aa2b12090cafd0bda002c53881431606295c16185ff139e012c544838b07ae02d406f8a1500e23d144b68a1e81bf002c53881431606295c16185ff139e012c544838b12f61c7c56240db801619bc7ee870281ab036c2f6804b0fe2050c00592df23f200ac4af80d50fdd03765448afd01be002c538804b0286037458140df816a17b41879348816b17b406880df1512287418c833114ae27f44c08e2300fa097c05a85b681bf012c0a18b031f2e2a240058a7115fa03761c583d7143a1e2c57740d19086012a038c0710bc20a0406d80d125be47e4015895f101203562f092df23f2071471f8343223a1074115819b0d2e078481c40d1801610ba038c04b0bc220bc06f805324d2295a029c82f17c2469c17880378bb616c476880d11011002e0058ae30fc20a54580403386be2622005c0330096037c0d0883300162acc1af903e80171fb40258033001600dc3f58a5715aa2b1450e859500a649c4949893f15dd014e0a18b03006e012c01980df00a22f9402987eb0016295c367842480a700cc02581a101be228c559403380662a240298a3b0096068445b8ab280a701c406a8a3b106236b40038b01006e1fac3f38e1107520d546b18b8f1606067498d92712526095457786b713064a6c1e7844d0702051402940d580662a22038c03315121f843f58a3b1c2201c40e1814c80e32c0406e835500e203543eb40dd834210f46e940d5801600dc58085750fd61f9c57e886f16064a044ef8ac500e20d544f089a718c2295c7b7801b01aa25e4949832d0e9227f43c08ad5019e36bc71d40d58fd621bc01b800b14ae1b9c3ec840880e32c040d087e7006e1fac038813f156501c63f380d50fda1fac01b8b0116060684437800b14ae374c038840881ab17c404e405381ba4c0a019c053156600cc57180d50f92187c9ec411990262c8a06ac03315c600dc2ba80d50fd62bec08c8afd0e1621bc562800b14ae0f6c9408c67047227844fe8a1d134e42f46738a9e806703543f58afb02322bf43858d17082a002c52b81430096037c5818c7514760f6c5d482390066287208cc037158a10540058a57000e2c0408c85ed01be20bc81187d5147640ac50e830f18e62a7c4fe80910abe48aa08cc7eb15f603540038b010e2600dc562800b14ae15d4571811916060f6c3b58c67073627f42ff8a3a8233001c21840d581aa03f62118b0281ab4f640058a5707b6105406a89df13ca238c42d811914760c4407e41198232)) (q (ReplayFast.packedGroup 6 0x3dca038c00b14e20f9400886d519823a2c1af93f71a522c040d08aab11e239d404c405380221b540294033806200cc03b8081001629c40bb87f100e102060088077254a161a03bc0110dc2014e5d08176806700c401981771102045421e8e4517b62c0c0058e848067004402985e5001629c40bb8033201e22047b940538bca004421b8176806300c454f8053158a01dc05580850022419c00d85f1201e0f6445b88ed15c62c0c57e8aef143a02041e785bd118a02bc48391e3015a49c43f4867b007615343f98dcf259102b60058a7107d200442f8900f16021c7432280ad13462d5c4e9862f205a18c4741875d1e3d020600883d915fa17c403b900f160222dc4768aef0e3a0d545f18ae31606002c040864513ba187c56a80c30fd218f440540ad8d6a11bc7cd40819602020457140ab802201dc1ec85f1201e22dc476906713fa2c0457180851606002c5388a5705860f9457e8aef143a1c7418f8f450c8a020630f819b24e101de042801107b217c451d8b03010201da042c01106be2142040c011001631da03bc01100164b14538407180963dca029c5f10022206c6b2830f172a4174942800b17760f1c89087e515aa0f643f1886f001629c457e8aef13fa28ec50e8afb035235244c1898d16c623a47478b671d720b6c66484fb09ea088420640418bb600441aa87d8807f192c99340318022002c5388031007e2a6c0a1804b09a220cc45188b70bda2c0c52b87d513e20f1c51783e5061e005c85c403f807e050c571403f80220f642f8803f00163da201fc01110461f52018c5b900221a040188a9f0be210dc59180110be20d244b7800b14e221445dd84f31ee61f5c2ff80c301be1d2c33e82ad032a10b4674403180622a7c008836122421a0400586e10bfe4b32018ca570022002c5388031153e17c401f87df13120c3c02083e5084d010656a8a57001629c4161813313f900fe52b8b0102be002c5388b0313fa024417a82c48063002c53882c30f9600446d6835f10a227c45518091007e2b543f287df16062c041f288070b8a277c4ee88ef18c22fa447f82fd0b8216642cb90350c62226c4948ce1031a12c41bf803101e900fe0058a711f3e31844ef83f318f22c0a008ca8900e22b1406e8a5701fa002c538803f11de0f446fb801113f900fe005805301ba010448893e90023004458180d50fca2b5430f8b01102602ac9c5843a8023037452b800b14e20f440388041280201c4020857500e202140408ac901ba295c07e831100a6002c1e388ef1ce229c4735808700ee0e144718d6b034606ac1e882d9007e015c49980d50156010470b813713ca02e41b1885b1d820e6466382771f2a15940ad90bd1112038454b84770022134a040c0fd00ee037452b8311001629c41c288e31ad6068c4778053078e39c406a80ab03d6020203bc07701ba295c06a80fd0622002c538838507a202ac0f5807100a60f1c0208ac324b631e41628d2513be27744f280950126318447f885b06ee09dc0c681d680ef037452b800b14e202b470b807713bd02b603880d080ef037452b80fd0622014c00583c711de39c40e788e3015a29c41c283d1015601c40208e17026e279403b885b1fa502b606e8a5701aa03f4188800b14e20e141e880ab03d6014c1e387cb18f2277469288ff06ee0634040cc7913ca216c188838504ee277c63082c5012602540eb40778dae002c5388363042206746b5407180ee2a240298a3b015a01c406a80dd14ae0c440058a7107a2176c02983c701022c0400b8f45016902b6029800b01ba0f1c52b808514e202b454483d12672036c0f28afd14762bbc4608a1c81b703ac3f28ad501b60352056c0eb0fca2b543ff80d5015a0eca075c0530082002c5388f7301d6021402086e1107503ae005804100a629c47b9934b0016010402980dd1606035421e8ad50c86238206ec0dd01aa16840a840dd9566108c07c80850082002c58193b5020223642f4834f01d60374373410180a628ec0428041001629c49658911121e238c00b8b010102006c03884ed21f903ae07c804111b203ac26e8d3081f303e455980f9087a2b5430d80d481fb014c51d40f9810a014c57e8a3b0156478407c80fd001629c406a8a89158a27f49da90c481f3021406a8041001629c49c5939f151215d45628a9f15de15b407c8b03107a0f5c79587df13c2278c56a89a712ee09c430e862102c212b432440f98fca046206dc813076502ae21180aa818f39dc09f40ab80a6010405e40858016001c580805301aa05540558b03018e137c07c8a57078e076406d85db0e3e02147e340db80a60354020800b14e215d41e480db1b3103e60208b0300a62c045c985db0aea28ec0058a711512005c95f40c7808202ac02980bd80164b32055c007018e2c0203bc43d0289014e0a681bb01aa014c0558121020201dc56a80bd01020eca05ec053017a0d640558121020203e40dd80770fb6071a07cc0dd01f104860558053000e2e743ce8b008157014c05e801d0376002c53880ab1606034409080071602182c94989da824302ac0058b0301a24ba44f18977017a010434e410180a60d6405e801d0dae396413f40d1808215d2055c3f701a9023e2ca888b123a023c4c9812080a702ac5808053018f057c06a4053817a02ac0688053160601040058575018d03462118b03017a) (ReplayFast.packedGroup 6 0x20d45e183bf075e30842bf8c89241e06cc3ac4237834a1b7c1588236884b2bf43868b00881b49e494043f7a62a4b7c5d6822723f10bfe17f90a1019d0c1632884f9095a158c7a48c6110f90ace910903b0bae32ac71f8f7d0b9a464425e85790d2d01d617a8667207219ac334903b0bae32ac2d78f7d18a20ecc9b581e10652110c0de807484a3199c21142018af200ec41487fd0fb61f8461e83c110c6080412882b3017a4b9420687ae840315e401d833f060a0c1c1fb8db325ca080421243f7867e15e410181ff07ee109696a869b0d2a035c364442390521ff42eb8cab0b5e04a41e88c5100b2160426b84a087a332ac09485d7105217446b783d10ec90cc617586c90d3645e4198441d897a31442c285b3038a441a207c4ef0ab22f22206d34d0aaa14d2204cb790e3110169a8833087ef15e42ad87a8829720d40a543f585560a343d7428985560a243d743f38af20bf434d43d98b0235121bcc6d3106a0ac40b98c4307e90dde1e78d34843f2dcc2bf88ce81df11ac28940ed9202277c1bc837701de03b4378821f10ca203432a887087a3383461e43c996f24bc47f143b39a624cbc76443b18682396411c4311862219da1ccc4930d890e06388870f10c90dfe2c2931486d7126c3068e2e86232de424890a706263df40bb846d0b9640a2162c311058a00f21b3c32b01a10d8e1d88afc86c31f6c6c7435b86b62b221afc81d19a50d6e563870d15990d6631f80c78d4216543df89bb13723a4448c89590e8e0b2c3108fcd1962031a1aac3450562146c7128450869f0cbc538801714090d2e0538b29109a3b0a145d137051648621a4d0392441013e19e804e8503177c14043438f6e16a2198c6090cfd0ca630487ee864b182433d40098c12002218fc6090a2d0c6e3048510820b182408243199fe22b5218ac50d15a90c4e2838ad4862319cc56a430d8cca2b5217ec66115a90bd632f8ad4858b19c456a42b58a062b52140c81d22a909fe18b8734812f0e4c04b427786a21b72138c3450a49099e0148c4a84c7257c2c5425f905610a212bd3bf00d9030e89d80c280b317ac02c42558da63b72126c337193108e61a089b0845726cc03642298222327207ac7bf01e9088681c92a8841b207c3bd4111903a0442079c82101e5081e19e88ae83f30cfc9fc41b7905a06da0f8c6df279d079e27880fc825f1ce409741e585c601b20e3d1d9020d055e8d58157038d076630c8ad480631b7c9e7881d0061075e52180f506522a420e3c0a706960c220e0c24d0e59010678d804083770c8c4fe4007800e4f320d5c00708e1068600385a4832b001c395418d800e180a0bfc0071a1d05de00387a482c3001c9234155800e4a8a0a8c00706cd053600392da828b001c92b4143800e470a09fc00706d504de00388388267001c5114121800e2ba208cc007151d0456003883e820f001c5834101800e297207ec007161903e6003883681eb001c58940eb800e2a9206fc0070c0903760038aca81b7001c30340d5800e2902068c0071405033e00386ea818b001c37140c3800e2bd205ec0070dd102e60da9380816b08c41fc84fe816744048798870815b16d4833849e81571264764409da1a6187c5364099800e476c52e8f6d151d02162bc869521a2118201bc03715d50206949826680ef21543e0806c80e315ec275406d800e2bfa028c46f221501060368054806f3e7c5664033a3520c545e340318b0217e4008c66d0d29002e5e092e8800f001c0208ad4800f00c40088033006e22dc571800715fa15b40058a7100e22bbc03b8b010fba13143ed805110de2bec5818a570e16364203bc011006600dc45b881880e300440198037116e2b8c03883b280830104562800715fa00440198037116e2b8c01887e50fbe2c0c58087891ddd01060038011006600dc1aa803109862f8c03b80410fd2041a03bc011006600dc45b8ae30bb6403c5914071806e00cc008882700a70eec45f4051802200cc01b88b702fe2f7a003c00700a21f9401b803109862c0c00880331bfe20c46bf8de3116e002c53889fd143a2b8c562831f1a41001e0288007160200440198b8f006e1fa40594051802200dc0198ad5116e001c196404b8fbe398201bcab303422c043ef8ad50c36014457140338022002c53880330fca10f401b8dad0096132c7b9404b806e0044418804b00a61f42025c04b00a70044019843d006e36b43f2800b0aa5012e019843d002200dc4188e510fbe00c426185b10b5e033c83c87e90ea2441a01bc0330fd200cc01b8ae3087a00c42618011102a041c5f2403780661f7c58087e51606002c5388037250228ec18989dc806f00cc3f28b030d0210f4005863d0aea030c41d86e4806700cc559803716061f6c02940378022014c0188037000e012c3ee8a3b10de2b54321800b14e24a044f089a700e24fdc57792711916165456480c5158d01c601b87ff0d0202f2029cb0115aa187c01b404b806e2b5400885db009610dc1d9404b806e2b54008804b098a0eca025c0310986202201bc04b15c600cc5598011106600c42618be109a200da025c04b10460042025cae31476050c581804b00662b54008800b14e2005c4ad8ac50b2a19445598e5109a21622019c1a10096397a018ca9f006600c421d4033806200440058a71160600cc36a8cc100a6295c038809d171e))))) (q (q (q (ReplayFast.packedGroup 6 0x29ec5548acf15da0f4c31f90031f3e3f3425688e6834326e44e28ba910b610f410292130841056e00483c3078201640048c3d04020ed41c1806d020a06843ee88291fe61d042bf8e0d0bae1f0c4dd89b9138a26445d4895910b6056c1798a8714fa2a4c4f78a6315020f9c2ca8c0308850bce5d4877905e62be453d8acf16160f541e985950d4214a43a38e91063f0b2c1b98b5f09f613e459942f387ae29a432892e882b70bcc20f84210526056c3d7869b0ab610120d0c31f0341110e7db8dd90e8e12ac473443d93ea27b4a098a06878b2c441eb8a74863f00241da8e5485ff4ecc58141a180da04143e389b917520682179ca931f4e2a020dcc9f51f4e281a0d0c7dd16b9027e5798a75160a280452d8ac905861a844eb40098fba1f6c04f9067001104565e08204813f002404f8b47022a01b40828ff30fc216d4176846f033a0544585925315f1027e0d0806d020a1f847f9809f0f81068603f800903420b5401685d9017e06e43f082f31c7e394c01e81e126f10bce37a810500da002481d8f9b08de096470a8283165d045645f8489022906860d087e100da04147f987c313722ea414ccb03049b4ba410293b905e507d658181cf88860f1454041c188be2b0a0d0c009098601b408286810bd602fc3f08ff32076111409081c10f8e26ec4e089b9130a269c5d4895908ae2a4c5858af9261a281c5678b11144e29ec38586530b2a17ec8f68d6710e2147c81e417d8eb62b8a04fc09f160500263ee87db16063fcc03681050fc200240a8c7c7013f26e45d48eb125d1002600487e102a2388c0368105024232ac2eb807f1c7e16bc0be846f013e1fdc06386970c7a0bfc12c815517823fac79340c78a5e098a004cff30fc20544711806d020a068406f81770b6211bc02b800915da281c5548a9316162b3c53d8167018e2be48508a270f8a307c12640c78c7e185c38b8715018d002671180df0b6201fc02b817708de073c7be849b262a0c7c00487c70d564cda0e7cbc126be081499f93970f86494c4dd89c3033a261444b93af1c321c5c38a81cf15022a1417980c714c5073e1eb8a6d141a27b40b3824c834305447118ff30fc201b408281210f8e27044dc89c310ae2ea44ac889708ae281c5548a93159e2c4453d86530532428445f8a270fee004c4848d13033a073c0fa8585034214e421e83f700ae126c0ad91f31d42400214cc59516222c2c3e389c1134e26e457c82590e1641b43a385fb08ea0a643c3445788ae2a2c54090091519115e22b8ac71592433c53444578ca23e9c7f59331201229d210ad06f158905460a8821526e611163f0806d020a1f0c4dc8b41136d110e32890b4878b2b1c5278ac907b618ea102cbd91f4e2b020a8ca8900da041491482151956175c37a85af08de054412c87e1088e119c24f852f25c2467c31e8ee5213a2c920a8c5d70b5e32ac03f86f51efa47e45f78bf7093607140a882e704c6081497083f70e79086676d8874842b01b408287e11c2a3fcc3e38b0313722ea45ec8ae2841701f410a4201987a0ed43a2849b078a16d20e0c1b5275d053e382802c824320a466d88bf0e8630843a0807f04820bb479981c8820b1f6c0368201046a082c0e08121061e1f8410c8ff3020a10ec1e7814e88770c1c8fd80af007a44541b5c705262a16b42e58c08829f053c19a8a8520ca2a4a0a7c9f920ca281a082c0290c2616d42479309136a01540a7810484330c3c090806d040207041b583cf060e021c10c8ff286d70dac19a82f31e762a4a1b5c9f9140e418c4fa421984320cd44f689f5140e0f5c73a421985e6086454043318666286450a913d14190ade5498333144d086659f8e4e842b12542c142018416136c090898100fa01b40ce85b508de1f7487a41c1a6e608040368235038206740e189fd066a2e043ee81c68383082c014802b061e0484036823500b2086410081c10e8a14e48fc41c1803a03140e0821503be0ada10cc20100da04841878e2305ce1f740ce81c7046a070c5c08335140244344fd420b80da04841878c3d1c460ba4173807f005a06fc11a4201861e20a41008c3d05d21ff403f8c2084034dcc3ed87dd1fe620a4090830f005200ac2bf87411c1a01643fe85d706d6082c1008330841720a43ed820104161ddc146917a84171ea43d7820b0179070600e80c5043106ae0ee82ac828b0c4c98a412180da04849f987db1525048604c922926e60c3c0e081ab061e02640e093732452046409080dd14e232d45d5814483571ffc70a8f3b03560bcc18e891a83830ed4631415d82ba2c8408c413d828204f202fc7f100da1c2441687e10e321ff45398519070610ec4ff805f170e35ac66481c080bf1c2438c806d087627fc3f08a73057a20b43fe83830a323fcc3df8e1d125e1b6c4dc805700be126c5d4895919562bc483a8ac70e42194c5a644418fb62c2a116c0390459065e7648ebb032e34c221dc82d02f610ea21ec68b019508460bc84352579083e10782110dbe0072218d1cd262906ce0d98d3482df05bc218443b8bde48dc2d742858ebe1dba11bc237050910e62f785af09361c6221bc6b50d761a9412581ac853b0ac4610882b05390b4e4c28be905a50a7e39f8175075a0a7a218c0a50bce382214ec3bf053910be52b806d062e28ea216c72316950eae1d583ad23f110a697d869a8367) (q (ReplayFast.packedGroup 6 0x14cc23684bf1912112c1498cff15e205f4886863917f1082e04f82050416084a04fca5b246a027a112cb1114b629d45648a0107ca44ba0c7c001087217bc0c7822480a7014c00042218f8e096484589b90eae49aa109cb0b14b206e4563420b82fa1f1c3ab89b917523be4482420594f629cc5238a6925a61d5c751409f9622296c53a83e5013d06465a286b105b500063ed8000829b2ea45a0819080033fcc0a6861b0001080673182ea82bb1a8438b81a70d6d0006571806d0fba00045814105858233e476c86b8812b1c2461086b5021233e2004c1a90b1e1a843e28ee713760afc16089850ee61ae43138cf880032a247f987e100021efc4dd89b911fe2ea49748a7107ae258451d4001829a025400080090fc21cec41491131fe61efc4e089b9138a215c5d4885b25d234e4082863d0caa488411a8a7107ae352c0ae8a1d0c462bec4fe876300262cc43138245169507d63e2887f137500260048a8883e326ec4dc899112962ea43a3880d07ce0fa418f41cf958a27f40f8834880131f847f9800100122acc0fa87bf13722ea4974863d24422bec4fe833515de4ed40e78a7083eb2cf408241e185fa1dda030c06120a9073e2c787c513722ea469c86230f8a26e43a38ba9182220144e2885b1376261435087631e3a3a4443a8b31059621241c38479083e4e3c70c824910c9000603687dd0001072e5d48b411a72064673d91ba80032c0c52b8001151105763aa8727153d000604a81e102ba072c7f987e10b7200243e08e15137626e40e78ba916821edc69c8e9b18222c7417b8e7b14e200040c8887515f602247f641e194ae078418e8a8883c349c43f080091fe61f040e7c9bb1566163c9c68a7083971f7404a81cb02ba073c581415d885e444c0ae41cf8fc238543e189b9175241247f941cb9fe61f84544817d14ae2b14538831d0373194425941a195664e7451d4193a356100c1a4415b85ea17320a8c9851762252c76c8b7c829b002455940ff861a00f204ac7dd01fd008632d80950041048e0e180ce822b17dc98840ff8fc203fc0838b0b2662387a080cf4d1d2103fe581806d0fc203fc54487bf13722ea417f863a81ff2a341e28b111c3e03f2005c47309f612ac43c400980da1f6c3f08ff31606002400582e302a101ee15f879e80171f6c07f800b1052045465585d71c7e01ec091814d23221cec128869880f732ac0808e53084601ec610414d822a03fc091814d00d9048e2eb81230b5d053600481150bae16bc237800b01fe38fc65587e110521f740c99191003a003423391070d3e1a6411083d1004e18f466d81cb0e121e6c3d0814d124226ec4dc898517521e449748af8829b077c10941158fc200247f9806d05c62c0c0ad87c2820320a42f58114801703fc08081a1014e175c2d78b2908ce38fc177803d195631340f08309061e4e9c2018ec302ae00240a6800b160506860808cab01fe175c71f9191001216bc02b87e1037207d431e81a1039d07d626a85cc8017173c31e800a8373002407f81011956175c71f91910fc216bc02b80c70d2e18f40dc81cf82322c0c06a80d114e20c9c15e838507ae302c16c41b980120686581852125d10406080806c831f1af41b2415b93722ea4082c10525d220048244105a0de201454083d714d104063ee87e11fe61efc4dc8ba908ae2c0a07fc7db00da040407f81051f0e01ec6108cdb0fc200241c18057078e10bc9d1410582021f8470a8009078e03fc2178105148a2a4c53d83850f8626ec613907d05b1041600487e1078e10bc082873b19b60e0c83d80572745041600487e1078e3fcc3ee85ef020a16c43f08009078e10bc02b807b18424f7466d41059c0a4212080c06d0fba03fc0808f8700ae002421787e1078e04143f08e15001210bc5e741018fba002421787c113722ea458181cf1fe503fe07f85eb020220a408ac58111aa4e6434f40ff82021f743f0815b022a046407f8ff282b720a40048cab0bae056c39d87fd02522354492856a82b7175c2d788290326119c22341159c2a00241e3842f0f8626ec4dc8c2717522d04762880718223fcc7d381b90cae28cc5408a4f158e29a413f909f224a3ad41c288750112063a080c06d0fba1f8470a8009078e3fcc0808cab00ae10bc1418b2f020b2914549916d14f50406004842f0f8626e45d481f481ff040458180d114e20a1c06e40098fb62a243ee810500da002461e820101fe082c914815b022a1f0c4dc8ba91302067428c83b51fe606843ad8aed07ae29b20d0c9bb137227144c28ba910b6081457c8a7b15522b3c5858aed06b21a8439841158fba00241da8e1501fe01b4914815b040204147f9811502fb2be45308a7b159e2c2c161859520d9056e9b980ff8fb603fc0ad8009187a05f41da806d020a1f0c4dc8ba905aa0a6207fc15b001230f40be82d5076a0e0c036810515121f0c4dc80ff17521f241eb93b725d103fe4dc89c51752216c21080ff049905f600481a1020a056c03687c313722ea41da817c83432a2400483b5187a0684082806d02b61f0c2dc8519070605949da87c882cb26ec4dc89c511fe2ea442d841f08420594126d213140d0596403880518223e74137865d02ce059402389ec8343056c0048c3d076a0e0c036810501be1c147f987c313722ea40d0824d152506864dc89591752060c0d0843d049a) (ReplayFast.packedGroup 6 0x38b427e40618f8a26ec4c2815d184e1a840d480090d721adc5338715057a332475a8dcc80a7033404f87c5137627044c28bb1126a05740298a31145e163c66b847f00263ddc03085aa80a71f144dd898502ba270442b8c270d42000420a81a90012014c35c8a95199211f407840538f8a26ec4c2815d1382215c61386a1000210543f8800903521ae454a86b7172e38d423e847504d60a94127807b11b5012e3ee810f009600040908053105605d2090cff3024201b2046c3e5137627044dc898510ae2ea45a0815d18620232090c04b021e062c06680690fb61f84090830f036e2c0a046c59b0b3a0b0c10982f705f207540e9808d0431084e1f183e124761bb458f8844836f2b8c0db8643096629c20dbca0b14b2295452387c10d4226ec0d99065130a05743108e930e2a148c35a41b38c961d84612418b82ea00040878ff3067a048437c416980020cf409c83bb105603343c6844b055e43da090c001077620ac71e8964821f1f8406687db22fa2b8c3ed87e1019a2c0c8d18a7081e321b400988dd20b103360ba80cd021e00040ba80cd0e761b4c84a82b10425033621387e1024205d40788001036e1ffc0b4801d036603340c58ac48367000441583bb179a0c2c830814902e63084907905283173fcc32885950fba05d407887ff024205a41e39271186a16220b4c001105606ca078c7e11fe604840ba80f1085e01b406681691582293c8288a6882d304847f987dd0b2a19447ef412180da00040ba80cd068a04840b487dd24e208ac34081b71fe604045598aef158a29c454f8651049a28ec11b82bd03160882126c0010776158211bcab302021a049388a3b057a08841bb917084570484025416980020d141d783f119190486000806d02ea03343ee87e11fe649c40b482e1024228ec5628a7113fa0af41978e6c824300041dd812082d300040ba87dd24e23fcc3f080cd02d228ec5628a7124f216548068c8b1372062c11541b382f606cc1a64169800220ac1dd816904d903360008175056203c4066873b0da64254087821384b20004415873b1bf23b2a087c00110561b4c39d824d10ed03c6000882b07760c2c5e6906112c903360ba87db01e2094406682131605033600082b110560a742ee835d046e03341a585dd019a043c7f987e10fb6322419285cd18a23a92066c0011056112c2288bc31d4a3e1c29780cd0f5e169c648421380da00040ba8ff301e2097428d8001068a0ac44158ae30c862ed479d8755079e112c228830717860efc718821284bb01b47f987e101e21f6c21787c513722ea45718643270908de0b7823684b3000415886df105615f473342519fe61be4078c00102ea20ac0db825904a2175c6558fa50b5e09740788ca109b10976223822d18a10966000817b053a178c4cf871884a33fcc0ba87dd1566000403681b70d0208843f08cc28443163c938894b10ba24c44dd89830f8a088412889fb197228e2128c77903d628ec31187730c4e0cbc5a589f117fe2182110c221147909360008767212a15fc38c424982e60fec2284245937e113a0acc5d702b105d603680698fb601a2074c35302ea01e4074423fa14e19da112c493063101a65818ff300d2190c3ee8d5484470a2c3f9913682df029c111816f04623ce2111c5e71651088619789fe842b246c9c1406980d22b8a0ddc1bb14ad082e5378a67197629920becac50b2a3d920acc001105a40ec2d78267093605f2078c0010a3640e204fc927143901a6581809f0fba1dc43f0820b01e21b9400087dd26423fcc1a2851b15fa1efc4dc8ba9208a2cbc31e83cf060e01a40ac8213936a02bc263803c82b326e45d48959158a19447db8fab101903c6078815884171f743f0927681e300041dd912680b70b0c2c780f10112016c0264187908232c41c0870082b3000441683bb02720cf40e2898f02f205620aac3170ca20f9415d89bb137223fc0ed8edf17522d044ac86270c4620343e681550a821d841c68388813f1f745818aef013e2bf43df89bb13722ea455981870b1e3fca0c3c991130a2bec3ab910d199e1e6431d8d0516ce41b40c38273047e0dcc1114205930a00041dd82e7033a3a04a0841fb8e121acc68487fc8203163c6f640938f8626e45d4907516820fb41f284b3167239ac7a38285012616ec080415581263eda04fc001105a027c81d81550bae04948fc8bef077905567f987dd1606036699087bf13722ea410a409f813e00043ee882d02aa32ac2eb85af08de07ec10282d51ca62f0c38c874d1f42365c12e8ebd08961d9418785cf0f8a18f406c42058bae16bc09280c70d2a1a7c333817b18a215aa0fdc5d719560004a08813900fe3f9c8cb41559fe61f743f0815524e228ec53882bd06de3a420aac09f00021f74a0881390e1209f204fc001105a027c2eb85af02aa40ec24d812502fb2fbc38c4155813e175c2d7846f0fc21f740be842f02aa2bf20bec09f0bae16bc23780010fc21f7491494110e123f9c1368e3902fa05560aa87c7160608844dc9321195229620becaf3160a1a845d386b4813f3fcc000882d0fc21f7404f8053031e10bc1e38225040a10bc3e18b0313724c845d48b391209027e7f987dd0fc249c404f842f078e0dc204fc0010fba49c47f9882d0fc20eeca0892a10e12027c105830f1c724df417382e904da10c40fd852d033a))) (q (ReplayFast.packedGroup 6 0x2aca00ac3a31e6d002600480fb0c4a012a004caef0ef21a0451d800900962a7c23f87bf002a26ec3da86a50d462fa49ef86330df62d1200ac7bf1a0626ec4e081a9034626140a889350f7235c4774802310be250c7bb811d1d7e0052017c04b158a2a7c2c6847f0f7e18d49ef89bb0c6601745f481e902a1002651d800900be012c58180610f82215401785b9016e28740e78a571a760e84544405f94760024030805f0095018617184cd0d063e340d286931a69017e02f8b0280a71f144dd8bf300a5017e3e089bb137221545f486fb005e17e42c08a1d158a1b7c00c8633135a103c6518da1151100260048a3a80b7177c2c084a30d3e1a4481c40098096122c3df89bb17d21bec31a8633001227f2029c7bf13762fa437d89850c6a0e944328ee91d220b0467c82d12185012e0008b00805f06a474489bb130a2fa46138bf30df618d47898c4f10ca33e442c400980122192005c3ad048900263e189bb184e2ec403190431dd216ac1a18b2d0c6a0afc1608cf8800305d4000800b0096002439d94108017000402580091fe61f843ee87db0d02033420a800b2076063c01782430e3201a407e81590e122fbc09980d5020e2c0c53880eb01a2037408484cf00261654182865106560af404786a70d52014c40689df13ba238c63089911d723edc329808b04c2061a029c3e907ce239c43888a50a8d00be02580090016063c0668112801705d403687e114e2012c000800b02f60024017842f0e761c644cf85e314763fcc3ee8a570fb62bec0808ab3158a2c0c0aa87c2805f0334004804b00021cec204801f1fe620b4005817b068e34746c29233007a1d6412f863d060e021c51d84cd0f8a26e44ac8e4f1589002e004804b00021cec2048ff3105a1f84066809f001628ac5338a0d13da29942c780630f8626ec31386231762309c3fe85ab070611cc16f84a91ea9002e0668a1d0012012c000873b019a027c41687fd07061f144dd8c2714762acc4fe82bd0f090026036804b00123fcc00087dd019a01a43f087db282e00bc0058af115622be453789fb00b6014c52a405b94360cdc2c782c307ca1f144dd89b903b6016c75a8ba91682212461891451e0e075443a4053800250447d29417019a04e419e805325b243dc156402f80020eec0668cdb1f4a30843a0807f04820724176400b8002012c00487dd00d21f84a0b8ff3019a00bc0298e390016287c5098a0d14161a842c791848017012c004806900021f743f08ff3001629cc53386a10b1e1f144dd8985040a057419e8a4703b60b1c04a94108017012c0048069005e0004a0b87db0ef23fcc3ee841528221c2402987c5001626ec4dc87b50b1e26145a086b7156a2af44f98a4d011a07bc8a2400b801201a461081090e121f743e289bb13722614005405380020eec0b481f307f240e40b5402f8012012c0348001282e014c017833713f9014e0668a1c805f012c004800100d2505c3e289b912b226ec41687dd0fc250446108179031a18f40178a731a361a8419e8204805f01a402580090002504461081090e121f144dd898513723fcc08087dd00171d1c64380010f6e0b0c16586b70d6a06740d38cf902722932004c06d15de03340048001009601a4170809f0fb61f8451d800b1956175c02980570b5e0f1c2378a1d00021f740d482db11ca2d5c78186b90d42017c732400b947603340048001009601a4170809f1fe61f743f0800b142a287c835850480170334000804b00d20b8404f882d035200bc3da87b900162f12017c0cd0002012c03482e1013e1f6c3f0802f1cca12bc7734053800220b42eb805318421fe40bc8ca10d3e40e43d0855c805f06a4000804b105a1f843ee802f14e61a843e289bb130a309c35c86b708de1c242da87fd00ae0e0c68a402f83523fcc000804b05c21de43ee8415057a01846108179005e1f1477389bb138226e44ff8aa1184e215c4ac8e35172e3bd41358ac70ca63d24376406183520004416838f0ff9014e00085d70b5e32ac7d282e1105a1ff438c83bf05aa1364465856a801305d43ee806d00123fca005c985184e247a004c0cd14761334005800914261f842c7906b190d002e00587db15f1002600580cd1476133402980090881014e3ed8abc8013002451d400b819a002c178842f00a6286c50f8a0914261a84181405395de1f8400582f1085e0f1c0298ab5147a29cc0d4858f0f8a26ec6138bf31cb6188c77a84e705b5014e178842f14760024559400b819a287457787e100960004029882d019a002c55a8a3d14e613340d483a1154211fc3e181f513761c244c287908017014c066800b099a28ea005c04b0d42000441687c513762614613800b0352002435c86b714ce0af40fd400b8f8a26ec4c289c30d4200040668a29146228ac2c78cd71dce0e84165801f145e34745be8a330016189c8234053819a2874066809f0fc2014c5788ab5147a29cc4ff81a9057a1f145ad8d2680a7033404f805313e627a400489fa80a71f84066809f00a628e45588a6f0b1e0af46434053819a027c3bc804b0d02014c02584c30d42000406687c5137626e44c2815d00c228c4515858f19ae3b9c3a382cb012a189c7d2886910ca33e465881cd1092115423284a7021e28a40788a32821f26e44ac86a10ca2194c78e81f081e31604000882d0bbe128c2e890392612) (q (ReplayFast.packedGroup 6 0x1f9c02940619d3e30aa02fc00b15f9011651d8ae30f7e26ec090804a801f26e45d492791005002e00581e5008a003c51d800b085e04ec03d8a1d099a0d9a022c00b03ca0114005800f1476017c266806c80bf002c217830f103e0ff43f382b116c211440d1812704a901160078a3b0fc603ec005842f001249c402282e303ae4a7c08c808100be04cc19389d101a202ac5dc80dc808b01b4007800b085e0ff440f87e30fce28ec187832f099a0ac45b0838303460734020818713fe02ec4fd40418562207c19d820d0a2a4b94050400f80da28ec007800b065e133417189fd106a0ac4005842f1a6a05ec7d080450af21b4c00485ef0d3d003e0368a3b00160cbc4fe804100161334171842f036e003c025805384321efa020c00b099a0cbc02082e3085e0024029806113f9014e58187bf1376012c0298aef252649c416940538dde1efc4dc89bb0ef2005c5388ac5153e014c0e840618dbe0392020c06d1476002c187804105c620d42178069013e0ac412480b50da6052c030801d055237cc81c803d005a15e486840618b02177c6e4808b00c21b0c03240b580160104171842f061e01a404f800901aa03c2020c06d016a01040c5861f146d01060058041091502d605a8a3a818307740fe40b580820744078800a811712dc25c8fa11e310106060800b05c610bc18780a71f22022c05a818b146e45f430f8040816b002c21782e31f22029c04580b501820c3c26686f90081042630f804a80830b7415886d3014e0b142ea8ebb1f42156425d854b0f5a1cfc18c804081e307c464140c19476002405a848b001502d600582e3085e0c3c0cb408b85c610bc11880b5099a28aa03dc20d068e05ec071866c801701b4025800b021228ea03ac0330bae38fa031c73f01e10156482906f167229a2005c06d0486002c02a8251009628ec581877915120e6c5628a9f0f8627344dc862b011e022c24240559606018c51d805500ea175c71f800b009601ec5444075960628ec128800b0486015403a804b15121f0442a86251eb22acc00091b480f746d49d840638486325c025400b960628ec12182510016012c09c87790f8626ec4dc8be90c561fac5628a9f15f6022c3e782208017094420a81390486015434080750d5a002c096837902da092c64b818702d605540bf8cb900c6163c4dd89c32722309c44b862708e63f6403d80c0849719ac0b988350bc61a620b6c66b02e620d42eb86988017002c025407b82da092c03d88a88017094409c8243192e015403a85d7075620d44558f7d0b6200f44df84bd05564f44005856a84a3012c02a80750486093e81d8c9684971f0c4e188971376309c03193911a4e0b6423d824b169621b445388b502da03040d740018bae16bc24d8f7d19560acc333800118a20c6c3978de70e0e47149b5424d8a4e3d82122c9ad194504e609c806c808f011c20f424380da012c120c7c303a2086451d4237906a0fcc7d0845084571cbc07e42218c5221920a8ca670c5a054209cca3b14e2067c025405580da28ec09c804a801f0fc41a286d3053e35f41cc8b3b189a0154362800f0936095210cc9bb002e29c209dc81d07fa0d543b6813a840b1c243b540d581aa0fc410284bb1e31084e78e83eb10e108169c9851b269d01d6083806c8003000403a41fb800210920fac001065107c6000834e83df00041ad41d78002075a01bc001006d07a6000832c832b00040ca41df80021d3a0eac0011b1d073e0008bbe839b00041e641c98002095a0dbc001251106a6000825281eb000407a41a780024bda0d2c00125c5068e000923e826f000409b40f9800203e20c8c00114bd063e0008a90831700045214187800228120bfc001157505d60008b0e82df0004575416b80022a9a0b4c0011599057600083ca82b3000457b4155800228920a8c00114f1041e0838aee827b000457b861f15c1041e0258107147604e657187c11376048600b829514e1044e4ac8ba91b261382087cd770af2171a084c7c11376005c8e941078012012c51d85a10d021f044dd82cf002e0da453841058e521fd412586b681ab175c28d80d48203175c0ad40fd906a379c3d487ab0af21dfa078d3d3005903ae0008af70ef22c2495a85490f32341431d82730a7e11640a08f4e81ab40e42e640cd96822ea41f28bd7100d028e32889bb13722fa45d4862b1e161fd4600842d10e502565428a5307b63d62047c95917521654328906f1806364c8798cb2811725645d48595011604f47d3408d9a723c7462b851c801705e4005408b9752014c78e906e80bb047435b888304963d82029c959175216547d3906f1b263d2413d8cb280130024036401996620a1429e8f5680132acc0048f5f009500265598aef0012006451d804b197a2bf2017c54f0ee900665778019147600bc029842f099a0cbc01189fc803328ec00c805315dd006651d842f099a0cbc4fe85f902f605bc0518d7500321ecc562808700ae16340bf8951094e11bc27485770af600f4138802d025215c2004cab3009600247af40538f8626ec5f48c2700961bec02e808b00a501763e189bb0f6e1ee402e408b8d4a1a8c319819080d320d40bd9233069101861588da1106a0d14124820f03be433481c918e80130024036405f857a474a02ec98517622fa45f9894b0df618d40824023814e08c41a440098012) (ReplayFast.packedGroup 6 0x24e00382d700be0cf471e873f0a16126c2da93cb0621017e91480068033012c581801915dd0096293908e8033017c00c8a7115124ed4562838b0f8200944dd89b900f61a145f48ba90d7e434c7d3929c80f70f5c1cf405f80962bbc581807b003203ac02f807b003229c452b8ac51566008416183e50f8618b467d809313721a840a640eb94e2295c0dc8ac480bf001c03d801900be4dcc24e402f805e293a05fc0070bd602fa02fc07b00bd03963e180dd93722ea493c938480f72bbc00c8a71160601ec0038ac5067a1f044dd89b91f861e9c047407b800e0cf43e089bb0f4e09a2034c2f50945006600c804a805f0f941618ba9168201a470b4019960601ec3408019005e16e455987c313721894055ca7114ae0f941618ba916824e14034ce7b182201a2050c007106a0ac40a48b2b019901a61f6865c8033012c5778b03003200bc5388a89276a2acc012c38b0f8226ec4dc89c5073e18cc5f48ba910b61afc7f58d4b07be1c9420f401995de00bc03d8a7116062acc20a82f10f8226ec4e089b913862fa44d38ba9112e1afc0508a1d004a2bf47e190750c6618d404f80bb169627f454f8019002604d40554025800e1f044e08935067a1a043bc806913fa189405d8a9f002611fc319863500490286050871d15fa0ac406840a1801207ac3e089bb17d2261431287f50c6618d40508d7b086d034600381f3106a0cf412480cd8e124a4c6f387ae8177001c2ef8e3f120e056a045c19b252501ee0db802f805e012a02dc8350bae016c4558fa080b7001c0f9833d0bae4b7c3c68d8700563f9c26c83f5207100be581805b01161f044dd89b916822ea401785b900f629c47e180b5143a295c9c282c905862ce48a28e6b0caa39ec65981d301122cc475a884480b72c0c01780610f8226ec4e2885b13722ea45f4805b14e2472c544405b800e00bc03085d71c7e022c3e089bb25be0cf45388fc315de2bf43d3883515f61ccc07e805b017901862eb85b100c216ba045c08b009502ce0ba819b01d5028e00381bf036a053a04ac00705621abc1a885d71c960c2c62d857f1fce1bdc0b988ab25ea4334107408b96061f044dc808b005e29c42eb80cd14ad022e01785d714e2022c3e08b03138a216c4dc8ba913762fa47e191cb000e2a2413b8afc811700bc3e0807b937626142eb85af08de066c9a2406185ea38fc0ad926503b2066c6b982b501dd00be017804b00bf29c458187c1137626e45a08ba915de2fa435f8ae314ae4e1431786311bbe0b0c3258e7b169900be025881900be00bc3e089bb00a629c45f490d30a4e0e2c2dc816507ae2c0a02fc7c113762a2440c804480a7001c1118980808b001c19e8014805f1f044dd8819002f001c19f801583362bbc00387a715f5002e2ec851b01160b142e64009859a001e036804b00a601b45818009005e001c0258a3b012a295c60a8d3a80132c0c025802f03ca002c51d80090f8228ec02f802f137626e442a8be91e162a245598ac50c660912004c00b005e017c00487c1137627044dc89c510aa2fa44d38ba910b63c2c5448ab3143a3d641cd83df0c6601ec1508481050a058a004c7c103d6017c00580090d5a011401789bb17d2309c00b8f0b15122acc538839b0c6618d40c981a110d227f415f88b3035e040a005c04b147616840228681005e0b8c030800b012a0e6c02f87c1137627145f4885b1e162cd42938ac52196028c08b400b80c200bc17181070d5a002c0f587c1137626e44e2885517d22ea442d809507362cd41ef85271eb20f7457e8f0b158a3ed45988b4d1162005472b90be812b00bc5444061805e0b8c0838045001604dc2eb806101763eec09291f90056098c46a4061808a175c01782e3020e002c09b903b024a47e4015826301a22352022c06d0096002c581802f05c6011451d8afd0f8226ec4dc885517d22ea47859301012a18c4326806121b631945244045809628ec01782e301661f0c4dc8ba91606067c06e8805184a2b8c0a0802f05c61f0c4dc8ba913762fa402f804518ca2a2206ec9c510b626ec5f4802f05c6002c9908a890fd60e6c59a877d14e902ce05980dd005e0b8c0db80bb820e03947648d310aae0ecc628800d017503967dd810681bb0374059cb03009628ec02f802f05c61f0c4dc8ba913762fa478580e518022a245719279016640ba072c02f05c61f0c4dd8be91e1626e45d48ac1150218c4632910100c103760db80d19d9234c42ab81568177002c0678ecc805f00bc03640b587d23f92055d0f3184a3cec3ae8fad0be60fba040c61f1f810116785863100c100be0258045001602042178a3b099a0cbc4fe817b01562c0c41087e307fa45d4336802f19a502ae0228081085e28ec266832f13fa008c56282f100be10543df89bb1372005c5d489591f6a29c40e886510b2a3e9c879845c8143177c045815a813f0bd4910408194760df404087e7160502061208081158a1944612824101022b142ca805f0ebe1f044dd89b917d218a4785862b022502061be805f010209043f38a5716060aec3e086290db600544dd89b917d22ea45a08f0b21b6351c5a6408186fa0db402f8045082a002c17887e7160607443128ab301aa1fac3e08a1d26422bec4e089b9184a07ec4d38ba90db6195c3c18b2f052e0fba03dcf0b0c6618d45a540658cb60fa440340539476)))) (q (q (ReplayFast.packedGroup 6 0x1c00c804701f6027e9b98c9680f7001c1a0898100fa06f481485b509262cea032d22d000d018600383412452101a023c401003100fe003802505ae105400c80fb14e2287401f89fd008e1a040888a570586018454f8d11002626e44e18b4112b2225c3128ab301de2b14841817d0122194c1f0864f0191018612780fa808f231c00c403f800e207c1a988c702f60e5c07184511b0e19b41af83a71b8a1e5436240338c4a27ca012c02500321f8c9498cfd14e100a60038a6f0f4e29ca012c007004a00643f1927101f629c455988190b1e04448c28a56804b001c00c87e315f62bbc538927101f600a440c811114ae0b0c0128505158900962eb802480530064538881f01f6008452b87c5058626ec4a5861f0b2a2b8c56283970129009600392df02221abc40f866917a613641db82af01e60ffc019919f016210cc4bf4021800e30fc1fe8111103e08a462d804104da035c7f3401980962c0c00c803f0041006658180210052006470a8a711512295c161838b004a2bec3e189cd0f1e215431480ec804b1de437781cb173500660108029003229c40918c97000e2a242fa903b143a407c56280018bae38fc0004021804200a45388a890336481a010cb0300c200a40238a7115122acc52b802515f6019456289a9164a18cc01087610ec601ec3c78b4c80cb011c09386810b7202ac5cd4025800e29c40238a570586018455980291c2a049c340877900321ab43778c5d143a00945d48b4101563a6c6088114804b2a2453889cb121a18d4869829b0049011e0938061005229c454493b515660e2c04f8ac50f8618cc60c89bb1372271403d88ff1752216c0328046813f0e2c04f819b13fa2bec67a89cd1372271403d8ba910b6121440283df1e39049e030812724cd01865818007005204ac9b98019207601843e189b91682168409685f5136d04b601487c3138a216c4dd8be90d0229c454493b5143a434c03d829b049904ae58181278052048e5388a89276a20945714029809600a458140f1800e0cf404f82f50176070c8bb851b2192020c2e18fdd03b1024e09b802f8126049a014c02f005200fe53880f10f8100be5388029005e00fa031c065135a17cc57e403f833637c2017c007005e00a400c803f02f20ee485087c113722ea40cd8007004e0cf459783cf126e47a43c6403f800e0064538803f005200bc031850b0a321f044dd89c113722fa44d3819b01ed03f601c82fd01f903de5d48afd15664a04597902d0c6a3a4c4d680e583de14ea031c0070d02168481d812b0a161f0428c849b13762fa402a87090fea0e4c2a24055800e2fdc09186ca805f206401f87c313722ea4014819b081900a601f802f1032015464b401b800e07cc19e82d70da204b400d806300520ee44d78d87091a3e8425a84ea80c7001c16b812d00361b440f988350e7e142c39383d9092e0aac2758c371c51015600380190f8226e45d4807100aa1d540318179077201fc86a85b50926052c07b822b03e9018e00388350e7e039424d8b7300c600b40a582af0a1e07d2072c0070e7e4f2c36581c5005a16d42bf93150a6a14240fa4071800e20d419e81f31c7a1cfc285849b279616d429a93150a021b2c7d082e5089a211c225402f803200fc53887c113722ea403880e50d0200bc0a08ab30c6a26b40cd858d0c66019457d81350f1e1d8c2c84141800e20d40cd812b0e7e05049e581bd093638bc5bb8b73055e099411381450af200f4186917e828b20d444c81e10d29050609581410e7e05140a5c0070936124c3608d32828b001c36585b50b264c542bf831306e904ae0038179077201fc09585b521aa08920a0c2b9000d04d64028b391d261e3c52c40e5807e0394038c0070f8226e45d4803f003204d441a81f3026e04e439f807102c218f417e830d10063e8401e875505560fd414482908273001c41a833d005205e46c383f31f4101c600382d7025a006c0cd86d103e620d439f850b07b21c9c24b82ab00e214d42a88776826f001c0f9833d1c7a1cfc285849b279614d40a285b4826b00fc00c8133824e4582096c007067a1b441e44127800e0cf471e873f0a16126c6a681768047001c63f80230c21044e003833d022e142c015878d1d7a2f5405790c92606070c989403f822600fc64b4113807e1f044dc8ba90b7200640898681024e02ac08fc00705ea0cf404f80bb2282047c01483b9215e428404191c1019e07640cd81df062a35ca08fc007013e0cf48a082f50a16066c59783cf060e047c98441278f8226e42dc81130d0200fc00c80ab0243001c16b82f5067a027c0f9823d228219dc868850b023f458c18981d88233066c08f4117800e0cf401383b9212e42849f64113807e4582083c2e7000d040e00380290516347c11c8d85058a0ad407ed0e303b100fe3e08a71003200fc40c80ef01e33f0c57e40ef800e175c96f91f90056142c1db81c5106a1cfc157858504ca06645ba83f720722dac4558e250f4503ae003833d1c7a03ac7dd80cf16d207d2075c0eb03e900fe00c805f0f82270c4bb89b9175226ec5f48a711f7601844fe8a9f15c603bc57e902d20ea3a7c01f8fbe81df1f044dc8ba914e2006402f8fbb00c22b8c6ef89bb17d218c45a088ff01264e1452b864b05860f9473d8fd1185501862eb82f500c23df42d885cd045a12f2075c531000d) (q (ReplayFast.packedGroup 6 0x1c0418033002a1abc69a83cf16063cec31286511555020e003805b05ae0ac400a883500320c3c04192b1011602842c086df00d21efa050c007002a0b5c041808b0032016c1588835061e00743df8149137626145f487f5070638dc18581731912104c619828f041e08440ce927125fd022e00382b1106a1c246e4801d0292028418680cc8107001c02d82d7056200cc00a883500320c3c00186af1a6a18041e7838316e615fc0b0863d061a0334433405b8066005402d8b03192e001c16b82b101a207cc41a826d0a3229c43df89bb13722fa45d487f50c5602d41c1839310ca38dc18583cf100a3e9c3aa8f1d04222b1a02dc01500662c0c0038019061e0b5c15880d103e620d4045805b0f7e26ec5f487f507060584051830a80b7001c6d0875500b620d4052830b1f420bf404140a5856208dc02d8835070610ac3fa89cb1752200c31e808306a901a64dd89b917d22ea43fa838300d1028e17e8fa08117001c16b82b101a21a042d0826d0f7e14644dd8be90fea15141c98a7080b70ac40bd82368067001c00a883500320c3c019805b1c72000c2f1817b003e039c052821b05560384229405b8066005400c805b0046025464b808a812b289c19b8a068117001c02d8121011602ec05e82f5027207cc41a8019061e1efc4dd89b917d22ea43fa83830d3601a415582af086a02bc016878d056a03f40f140698f6235442254033802a006418780dd00d203cc04a80b10065025600380f3056220d42eb92df014602541078c89186605cc4cf826c81e7001c2f1817b0c0203864cf8b7280d3001c06e82d7002a006418782f501c203cc034801d0142001c00a801d02920b5c158883500320c3c3df89bb17d21fd41c1869b061605cc644841318660a3c1078211033a49c45598aef1a062a7a034c83500d103ce17a88350bae040425188ab22ad0386003821f0c01020e0038139056208dc07082b503b2020c8b190af08562f52070d021000d037600a805b192e001c02d82d70562034405d87bf137626140cd9271043a2aca00ac0e1002a2c0c06e87be81c32b8c30f801502660382076c9fd066e2872063c00903d60bc420a8019016e0ce447b87bf13762fa406381510c6218bc5a586bf15dd031e0038e230706014e04587f4802b00640298015018e038e50c832114a5031e00a8053003238e402f8fb2802b014c00c81bb002a189402f8b030a5603b2058c32314ad005600382d700320c3c3df80151375014e00c80b1018e001c0718053243218941e78abd01db419455740e38c3e035a063c0b10032031c06b80e101263eca070c7bf008a26ea06bca19066e27e2063c0070162088c08192c88163206400382d70f7e005c4dd40af800e4d3c10340aba7f60762048c625012102a6949898517d21fd46c080a9071629f4543820914fd02a653786a1041501e6003883506a602a40bd82ab055e0fcc226803d02a60c34070816100f20dea048cabd0122299a04ecb030c3e29b47e18ae681233f0c55b4073839e18949ed404d906a05cc186818c808f027430f8a848033012c00c80b08077001c410833d07fa451c61f8117009e01cc864850b196e09240e187f3092e465401d828d09823ea44084025800e05ec1a9882107fa013c65b40198032009402681c88033001c0048025009a038c3e089c110ae26ec5f480d70d5a011c00c80fb26e602ac31480af14e240b4048862b10d22a244fe8a9f03ee287445981b1002606146894091800e070c8bb809103520dfa057c00726e6001c2eb8bd3015e16bc96f80c70329038e06b903b008d035e012804d0f8226ec5f48afd14e22bbc4aa8a888123001c19f81aa80ef001c41081170a1600ac02c404d809a011c012801901f601dc06b80890f8226ec4dc8be91682256457e862914e240b407189fd14ae2b140be82c30ca6024432782fb0c562d32071c0070112208433485d717a604943dd84d9233a07141db82ec81af001c00c8047009a1f8c0128077000603ec3e089bb13722fa45a0895915fa18a4538902d13fa3eec56285950ca6295c57d82c31baa076c76f83950a8101de0038821067a0ff408b804f0a16112c015849b0706016403b89d10fea1c2402a404d80120064012804701ae10542d0868101f61f044dd89c11372270c4c28be9134e2d0444b804d15fa18a4538902d01122bbc4fe8a57153e1c7416187f50c562d2c43488a71b962214098827900d6004c21b82a3099102269b98006809b001c01287c1137626145f48019008e035c2d080fb0986000c055862914e240b457789fd14ae1c7416187f50c560e0c05f886510d2060c4918edb1b3e2cb40ce86a31aba0bb473b808900ae013206bc00710420cf41fe87e3009e112c1c18d2f0f8102ae0128afc80eb001c1a9807d05d607144a7849b0b6900fe8a38c3f000e01f41809290804b00940254011903a16042fc8c0f0021009601f8025015601d43e289b91682035c06489b681af02ac03a80d70f8a26e44ac89c1126a00643f180470d020094356877901f602c42d08a7115f628744fe8ac5153e1e3c00986290c562d2c43489451246404c6f284870ae6193c7e640c98da6032206bc047004a40ec05840c98b92001a03ac007015600fc0128019008e207433482810162175c2e6807525be102c39f841d23f102c66dd801880eb207408780748157) (ReplayFast.packedGroup 6 0x7659f8036801f000c005800704520ff446388210fc6013c1b1911716c1002e003800300320c3c1fe9115187e2cec0058007187e029c012808701f61efc4dc8959118e00da005c0071342361401e806f0276008416b8041041a129471540038032000c005805a801b00a453f400b8032000c00d8019000601a4003800b001a29c4559801d194e003a00ec1b70017001c1ab9373009620640164003800600740118019001600e4013800d00aa005404a87bf137627044dc8be9134e2ea481686350c663f0c0cd8b2f25023a4c60080e48073284c19b89f2804f00644f683371419008e3df80390032002c0018e39003a011400a8095001a26e45d48091023d007e9838a128007001c005800d0046000c00f801900f623f401c801d061e0214067802700fa001c0bd812f1cb2178c0748049191e500a013c00b001a008c00c807b11fa29c407187bf0c3e0462011c04b0072009c02c801d0046018a013c0070a16009c4a74059800e00e400e800b001a00641878b0301f2045c285805924c61efc4dc8ba9034e10347e1819a80b3001c75d9137014e347c11c822307620f3c0a182e7092e174c1c186cb0c7a081201cc00b003200e4076405594020cdc5104039800e011400e800b001a00645388ab300722b1401185fd00f6295c54f832100b101160db801d80160064076804b000e00340058019061e007400f8055008a017c3df89b9175226ec5f480f91606033c94c8a7107ca085471181171b522fda02ac00702f643a2022c04b00be00343df809d13722ea44dd8b0315c629c4562804518f2295a00ec0d3000d002e00c801d009606ec00e805500162c0c03ec00d0f7e26ec4dc8ba917d229c457e8ac51566295c6c190751b2a3004438400b8032002c00e805500fa0c3c0418b03010b003499087bf156626ec4e089b917d2269c5d49383165e36c431993530e1a3754538853b012d020e00385e3038605ec04187370d9614bc2488697040240e411780b88107001c5b9912680fb001c02a801d03d6003400c81bb156601bc54f804b00b318d400487bf1376261457e8aef0c6611fc38e84371d19015600e800b003202240dd401d8096001c02c8055003a42845b980638a3200343df89bb138226e40488be9134e066c58180f714e1016602a801d0016003407887bf0122012a02ac007003a42845b983b90706002c006903b093601543848e8d009500760068a71003a2acc02c800f801e2b1202cc51b015e012c5598b030a6e1efc4dd89b917522fa4312819b165e4c743198096803b012c5818007001a09b40058019061e38f40158059018a29c4031801d03f21c143df89bb130a26e45d48be90bae2b142d0868100fa4c84938836315de4c74837805c80fb26e4377819b1f86023a031c00700464dcc56280399566003e3df89bb13722fa4581804b1752018a005c01900fa06ec0068b0300161efc007804b264202740cd401789363f9c02a400b800e005c8508b7322ee070c03e800b001a03e45818019061e146c057803924ca020c06d87bf022643244dc83cf182e173a041c0af001a03ac15a82c503b1005e0068ae30f7e26ec08489b9175226444c28b03002e02ca005c00d16062b8c3df89b9175204240058ac50c8e066c940400b95c6042400581b680fb003403e87bf1606012c04e819b02e101f6003807d06ae06da03ecae30096187c063407b82aa0c840c8407983220c8c0c3401582aa0cdc0c3400d802a003400c8069a7e62a22033c18f063a0642006c015001a006402dca1d06662a22014c3331425003602580150032006c0068029002a006418780b700ca00243df89bb176226e45d488ff17d229c45818aef15662b1454493b50716352c35f86330b1a26b431a8c81169a1d1c03382751ff100360038019002a0034653801a80a727ec19a8a868053001c00c8015001a4dcc00d400d802a0064014800d009b063c1998154801b006400a8029056e01340068019066243aa006c019046a01ec0038019046a388c0d2807d061e25fc00680ac809b001c00c823504720a2c90c800d10c6362c053901b19b100a602581e900524582019c0a9190500a60038015003217d4014802d15120cd450389ed13f244f44fa402d800e388c1c187bf13762fa402940298032017c00dd3c51511005602580070032005402d801b005a00a471c402d8036325c003802d00b600cc00c80950f7e26e44dd801b002a1de41878071009a1e9c0478ac4805b001c00a801b00531abc64b401b800e016c0198015106a0064187801b1c7223f4001817b003e00a47ff845116e60f3c2bf84288053001c35782ab010601e490181608037001c02d8033002a006418781f30272022c04a801b0f7e26ec4dc898517d22ea4014802d00d21cfc97a87551b720582034c00703e620d405e80d100d100a600c830f011601c402680710b421a040cd81d524e201743fa401b8032016c1878015011600cc00d80a1005a00a4026ca1b066e27ea016c007011604e441a82ab055e020c016818d009a10fc01e82b5015500a600480a10f7e26ec4c289b917d22ec441a8019061e034412487f5023a0e0c559844b0b4618cc1fc8fa1010602149388029143a04144a58747066e0b2c03340a1800e17ac05f85af0b621254973408b800e07cc41a817b24661a6c041c2fd01fd016e00c805b0376))) (q (q (ReplayFast.packedGroup 6 0x26e45d48011002a40ec54489fd143a2bec5628a9f0012320400980190ec2196461240198f82270c44b89c110ae00d44358871117a221c75b8019073e0124242841b1399006620c80cb0236012200ac7c1138a216c4dc8ba91512005457d8ae303660024317910102ce18c43cb8b4c800301bc00780050022000c0008ab3002e04fc00e802300322c0a011c5d7009a1da200ec02b004600da00cc003000a005c00887c11386271442d897713722ea49808a8915c6440432589fd236a287457d8167053600240214017803e1b4c035856f0e7e00a401e40019566003c002800303a2206481d8000801f000c007862503a1003e00187c1001e074400b8b0313722564008861502f9005e0018005156607440388818801f00140378ab301de003c0028fbb15c62a7c00a8b030f820014001803313722ea44e08857143a2bec52b862f036637843188213090a21944e6871b048d003e0778003006600540128093009e00b402a800f1f76067402b8663153d005600889fc80130f7477d40058096000c3f3800b00de4a4c0028011001208d400a87c5139a26e4314862b073a2ea44328b03011a2bea004c00b082a01bc938929300060db43df8e8d137626145f486290c56002200ac005002208d454387c5137626145f492712526000c1b68e8d020a220c08e803e801f187c50c4005800a003a004c03f020a2bba002c0150032005c03981eb00de49c403c92710b42004494a89bb137226145f487f5023a2bbc44181050d6e01040c4885d000a1a041b7805c800b004494a89bb130a2fa404c927115c618bc00289fb03822be2002c7f5023a1684008810500121adc02888690082037c49180050986120a00cc01d00e601bc9388076802f00540398011003201bc938804500361f044dc8ba915de005c936404580de49c403980110006016c0228053033a01840dd806503a1018602983f100c207fc031401980e6004403a806f24e201ec57780170132014430f85d715c5005e00c801680a31f044dd80510b5d01ee93880750b7201cc2d081eb002201ec94a89bb15de2fa43fa811d130a1adc08288830082213c2cf8189129501ee938807300f3006403bc01715dd01d6039801100060ac402d804500a60674037927100c2002c0328cff021901963e089bb00ca26142eb86b70279018601283f101aa0182039d29300df1fac0014009801210da003c36b000d01ae62f800680d342840034067847a001a032c705000d018e3c6800680c31124003405f828e001a02dc567000d0166285800680ab42bc00340538136001a027d2c7000d013696f800680930024035404797ee001a022c26d000d010600481ac807f002476a403d83da001a01dd141000d00e61198006806f429400340339b6e001a018cbd5000d00b619e8006805301fc003402785d2001a012c3a9000d008e0e28006804306f4003401f8386001a00ec351000d006619f8006802b1f9c001401180960044005809f000d004640c800a801f2acc006c62500170744001c00700320c3c00180fb0016003411a8099001e00440e19177214206a4094838302ba096c06087e3038e005406491c7054d00561bf80068023001c005800f003200340298003061e1efc4dd87a70fc6071a007c00d001600640c78335030d003600180190016004400780fb009a18940064011800e0044005800301f600640e18357002a019c0bf91770352163c10b4015800e00441ab801d002a042c001401d800e00740088357000603ec85083831d1a0a9c38686250fc62ad200ec01100320c3c0324015801649bc00c40118032002c0088015001a000c085804c802b001c00c801100061f8c0ea800b1642013488b8e228023006400e800b0022019c00187e30042001c00e80190016019c94993730032002c0338003003e03ea008c01900160074033800301f600440f380c30e3a0054044885300e500560038019001600540334011803a000c3f180110016000c07d801900ce4a4c00fc853008d0076003801d26e6007c00187e3009600860058032803f012c003800b00060074018937301f61efc15389bb17d201cc3128410803b000c07d86f9000e000c3f189811c4606741c1927106c23a3467f8158802b000c83380208017001c00180fb00320c3c005801d002a38e41fe91470046007c4108111009e045c228844b076e00940678e5903c60a34408868d23f2189401c402580ee00ea011c0070006002c00c801d1c720ff400a830f003e20843f18111009e075488b844a803f0064005801d000600540af80d6803b001c005800301f6006400e801f00f630fc1c88061010e05bc0b48f9f1282270c07a401f8016000c07d801900460094312801e804b001c00580030722231a011c075003b001c005800301f60064011807b187e0e4404380a70039008e00380190016009400180230722042c00f402380460096044800b0006009400c80fb0c3e038a012c03f000d002e025800b1b76000a011c0030043020407d400b800e002c00c802106ae06ea010c00b0006006418787e324e2003c03c810d2526005e0038e8d21f633fa007c04b00060224463400b800e000c00c830f187e002c00b8c45001d005e0038003001608a400c830f07fa44548a38c3f1c7a09b400791770302172400b9315040610ec06f919510420922007c00f0095) (ReplayFast.packedGroup 3 0x2c2718ae3082a26ec5f4836d0bae008c026823b1f76033c02387090fea18ac314803e80132c0c000800900de2b143e089b91752000c990906f03a10026000800d160600142d0800f00de00243e0400f8022000c0128033005a00e402a803b047d00365818001000a01bc3e089b917522cbc00683cf000d00363e0800100de00264dc8ba9165e4c8454489c1134e26ec5f48afb15fa375420b8f3e800f00440018025006600b401c80550062018c0838ab3003a01643b491e90042001c02f4001801a2acc000800f00122b1458187c113722ea40019301002719440e8400996060bc40018005002e0004037800f0f82)) (q (ReplayFast.packedGroup 2 0xc0068001001600242d080050022000c01980951c720fc4003806f01b1003611a8099003e01a401b83830936375c7464009800200140088003002e38e411a807101ae187c01740018f8226e45d48003000201bc58192810012004c56240098016325c00280030002002403787c113722ea459791b50066) (ReplayFast.packedGroup 1 0x6d00061f9c025800700020014008801b061e004401d8003004a00cc0138e390072429c9928066800f000418780050022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  intro h44 h46 h51 h52 h58 h59 h61 h64 h115 h122 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3231,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z981,Z4028,Z981,Z981⟩,Z1570,Z2271⟩,⟨⟨(R Z468 u66 66),Z3412,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1144 71),Z4092,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1710,Z2435⟩,⟨⟨(R Z627 u69 69),Z3593,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1356,(R (R Z4156 u51 51) u115 115),Z1356,Z1356⟩,Z1879,(R Z2724 u61 61)⟩,⟨⟨(R Z789 u72 72),Z3774,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1475 u89 89),Z2054,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3300,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z4044,Z1022,Z1022⟩,(R Z1610 u64 64),(R u46 Z2333 46)⟩,⟨⟨Z504,Z3446,Z504,Z504⟩,⟨Z1181,Z4108,Z1181,Z1181⟩,(R Z1743 u66 66),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z664 70),Z3633,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1384,(R u46 (R u6 Z1920 6) 46),Z2766⟩,⟨⟨Z849,Z3826,Z849,Z849⟩,Z1499,Z2117,Z2901⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3317,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z4060,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1629,Z2384⟩,⟨⟨Z538,Z3509,Z538,Z538⟩,⟨(R u57 Z1226 57),Z4124,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R Z1798 u67 67) u115 115),Z2583⟩,⟨⟨(R u7 Z706 7),Z3684,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1404,(R u7 Z1976 7),Z2793⟩,⟨⟨Z884,Z3862,Z884,Z884⟩,Z1525,(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z434,Z3352,Z434,Z434⟩,⟨(R u70 Z1102 70),Z4076,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1655 1),Z2410⟩,⟨⟨Z574,Z3564,Z574,Z574⟩,⟨Z1307,Z4140,Z1307,Z1307⟩,Z1837,Z2693⟩,⟨⟨Z749,Z3724,Z749,Z749⟩,Z1420,Z2016,Z2820⟩,⟨⟨Z935,Z3884,Z935,Z935⟩,Z1545,Z2255,(R u125 (R u121 Z3138 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3235 u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,Z4032,Z988,Z988⟩,Z1579,Z2276⟩,⟨⟨Z477,Z3424,Z477,Z477⟩,⟨(R u71 Z1152 71),(R (R Z4096 u51 51) u115 115),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1720,Z2466⟩,⟨⟨Z633,Z3610,Z633,Z633⟩,⟨(R (R Z1372 u89 89) u123 123),Z4160,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1884,Z2753⟩,⟨⟨(R u1 Z800 1),Z3780,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1484,(R Z2062 u72 72),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3304,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z4048,Z1035,Z1035⟩,Z1615,(R u46 Z2337 46)⟩,⟨⟨Z512,Z3471,Z512,Z512⟩,⟨Z1196,Z4112,Z1196,Z1196⟩,Z1747,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z676 70),Z3642,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1388,(R u70 Z1935 70),Z2771⟩,⟨⟨Z860,Z3830,Z860,Z860⟩,Z1508,(R u46 Z2135 46),Z2906⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3321,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z4064,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1634,Z2389⟩,⟨⟨(R Z552 u44 44),Z3517,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1234 57),Z4128,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1812,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3696,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1408,(R u71 Z1988 71),Z2800⟩,⟨⟨(R Z894 u66 66),Z3868,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1530,Z2203,Z3095⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3375,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1113 7),Z4080,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1673 65),Z2414⟩,⟨⟨Z579,Z3570,Z579,Z579⟩,⟨(R (R Z1318 u89 89) u122 122),Z4144,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1847,(R Z2697 u115 115)⟩,⟨⟨(R Z760 u8 8),Z3746,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1425,Z2023,Z2835⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4016,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1550,Z2259,(R u125 (R u121 Z3148 121) 125)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3262 u123 123),Z141,Z141⟩,⟨Z999,Z4036,Z999,Z999⟩,Z1584,Z2294⟩,⟨⟨Z484,Z3433,Z484,Z484⟩,⟨Z1158,Z4100,Z1158,Z1158⟩,Z1725,Z2471⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3616,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,⟨Z1376,Z4164,Z1376,Z1376⟩,(R Z1900 u69 69),Z2757⟩,⟨⟨(R u1 Z808 1),Z3803,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1488,(R u57 Z2072 57),Z2890⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3308,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),Z4052,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1619,(R u46 Z2345 46)⟩,⟨⟨(R Z521 u67 67),Z3489,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1207,Z4116,Z1207,Z1207⟩,(R (R Z1769 u3 3) u51 51),Z2551⟩,⟨⟨(R u7 Z691 7),Z3653,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1392,(R u70 Z1947 70),Z2782⟩,⟨⟨(R Z870 u2 2),Z3839,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1512,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2910⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3328,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1079,Z4068,Z1079,Z1079⟩,Z1638,Z2394⟩,⟨⟨Z556,Z3524,Z556,Z556⟩,⟨Z1277,Z4132,Z1277,Z1277⟩,(R (R Z1824 u44 44) u52 52),Z2685⟩,⟨⟨(R u71 Z727 71),Z3708,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1412,(R u71 Z1997 71),Z2804⟩,⟨⟨Z899,Z3876,Z899,Z899⟩,Z1535,(R (R Z2220 u105 105) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z451,Z3382,Z451,Z451⟩,⟨(R u7 Z1122 7),(R (R Z4084 u51 51) u115 115),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1694,Z2419⟩,⟨⟨Z599,Z3577,Z599,Z599⟩,⟨Z1322,Z4148,Z1322,Z1322⟩,Z1851,Z2704⟩,⟨⟨Z772,Z3757,Z772,Z772⟩,Z1431,(R Z2034 u8 8),(R Z2853 u115 115)⟩,⟨⟨Z962,Z4020,Z962,Z962⟩,Z1561,Z2263,Z3158⟩⟩⟩,⟨⟨⟨⟨Z187,Z3296,Z187,Z187⟩,⟨Z1003,Z4040,Z1003,Z1003⟩,Z1595,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨(R Z496 u3 3),Z3439,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1172,Z4104,Z1172,Z1172⟩,Z1733,(R Z2484 u110 110)⟩,⟨⟨(R u6 Z650 6),Z3620,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1380,Z1905,Z2761⟩,⟨⟨(R u65 Z830 65),Z3817,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1493,(R u57 Z2080 57),Z2896⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3312,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z4056,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1624,(R u46 Z2352 46)⟩,⟨⟨Z528,Z3500,Z528,Z528⟩,⟨(R Z1215 u72 72),Z4120,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1777,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z700 7),Z3663,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1396,(R u7 Z1965 7),Z2786⟩,⟨⟨Z876,Z3858,Z876,Z876⟩,Z1519,Z2170,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z424,Z3337,Z424,Z424⟩,⟨(R u70 Z1095 70),Z4072,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1647 1),Z2399⟩,⟨⟨Z562,Z3546,Z562,Z562⟩,⟨(R Z1292 u58 58),Z4136,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1831,Z2689⟩,⟨⟨Z735,Z3716,Z735,Z735⟩,Z1416,(R u71 Z2003 71),Z2809⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z3880,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1539,Z2251,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z459,Z3388,Z459,Z459⟩,⟨(R u7 Z1129 7),Z4088,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1701,Z2430⟩,⟨⟨Z610,Z3583,Z610,Z610⟩,⟨(R Z1345 u59 59),Z4152,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1866,Z2712⟩,⟨⟨Z781,Z3763,Z781,Z781⟩,(R Z1451 u61 61),Z2045,Z2859⟩,⟨⟨(R Z975 u52 52),Z4024,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1565,Z2267,(R u125 Z3193 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z984,Z4029,Z984,Z984⟩,Z1571,Z2273⟩,⟨⟨(R Z469 u66 66),Z3413,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1146 71),Z4093,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1715 u2 2),(R u46 Z2437 46)⟩,⟨⟨(R Z628 u69 69),Z3595,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1365,(R (R Z4157 u51 51) u115 115),Z1365,Z1365⟩,Z1880,(R Z2725 u61 61)⟩,⟨⟨Z792,Z3775,Z792,Z792⟩,Z1481,(R Z2059 u72 72),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3301,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z4045,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1612 u64 64),(R u46 Z2334 46)⟩,⟨⟨Z506,Z3462,Z506,Z506⟩,⟨(R Z1184 u8 8),Z4109,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R Z1744 u66 66),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z667 70),Z3635,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1385,(R u46 (R u6 Z1923 6) 46),Z2767⟩,⟨⟨Z854,Z3827,Z854,Z854⟩,Z1500,(R u46 Z2122 46),Z2902⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3318,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z4061,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1630,Z2385⟩,⟨⟨(R Z549 u44 44),Z3510,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1229 57),Z4125,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1799,Z2586⟩,⟨⟨Z709,Z3689,Z709,Z709⟩,Z1405,(R u7 Z1977 7),Z2794⟩,⟨⟨Z886,Z3863,Z886,Z886⟩,Z1526,(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z437,Z3353,Z437,Z437⟩,⟨(R u70 Z1103 70),Z4077,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1656 1),Z2411⟩,⟨⟨Z576,Z3566,Z576,Z576⟩,⟨Z1309,(R (R Z4141 u51 51) u115 115),Z1309,Z1309⟩,Z1839,(R Z2694 u115 115)⟩,⟨⟨Z751,Z3735,Z751,Z751⟩,Z1421,Z2017,Z2821⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z3885,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1546,Z2256,(R u125 (R u121 Z3142 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3236 u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z4033,Z990,Z990⟩,Z1581,(R u46 Z2280 46)⟩,⟨⟨Z478,Z3425,Z478,Z478⟩,⟨(R u71 Z1153 71),Z4097,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1721,Z2467⟩,⟨⟨(R u6 Z635 6),Z3613,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1373 u123 123),Z4161,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1886,Z2754⟩,⟨⟨(R u1 Z802 1),Z3782,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1485,(R Z2063 u72 72),Z2887⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3305,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,Z4049,Z1037,Z1037⟩,Z1616,(R u46 Z2339 46)⟩,⟨⟨Z513,Z3472,Z513,Z513⟩,⟨Z1198,Z4113,Z1198,Z1198⟩,Z1748,(R Z2511 u51 51)⟩,⟨⟨(R Z682 u110 110),Z3645,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1389,(R u70 Z1938 70),Z2776⟩,⟨⟨Z863,Z3833,Z863,Z863⟩,Z1509,(R (R Z2141 u44 44) u58 58),Z2907⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3323,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z4065,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1635,Z2390⟩,⟨⟨(R Z553 u44 44),Z3519,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1235 57),Z4129,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3697,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1409,(R u71 Z1991 71),Z2801⟩,⟨⟨(R Z896 u66 66),Z3873,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1531,Z2205,Z3096⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3376,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u7 Z1116 7),Z4081,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1679 65),Z2415⟩,⟨⟨Z580,Z3572,Z580,Z580⟩,⟨(R (R Z1319 u89 89) u122 122),Z4145,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1848,(R Z2698 u115 115)⟩,⟨⟨(R Z761 u8 8),Z3749,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1426,Z2025,Z2836⟩,⟨⟨Z951,Z4017,Z951,Z951⟩,Z1552,Z2260,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3291,Z161,Z161⟩,⟨Z1000,Z4037,Z1000,Z1000⟩,Z1586,(R Z2302 u61 61)⟩,⟨⟨Z490,Z3434,Z490,Z490⟩,⟨Z1163,Z4101,Z1163,Z1163⟩,Z1727,Z2480⟩,⟨⟨(R u6 Z644 6),Z3617,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1377,Z4165,Z1377,Z1377⟩,(R Z1901 u69 69),Z2758⟩,⟨⟨(R u1 Z811 1),Z3805,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,(R u57 Z2074 57),Z2891⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3309,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z4053,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1620,(R u46 Z2346 46)⟩,⟨⟨(R Z522 u67 67),Z3491,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R Z1210 u72 72),(R (R Z4117 u51 51) u115 115),(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R (R Z1772 u3 3) u51 51),Z2560⟩,⟨⟨(R u7 Z694 7),Z3654,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1393,(R u70 Z1950 70),Z2783⟩,⟨⟨Z872,Z3840,Z872,Z872⟩,Z1513,(R (R Z2167 u105 105) u122 122),Z2911⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3331,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4069,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1639,Z2395⟩,⟨⟨Z557,Z3531,Z557,Z557⟩,⟨Z1280,Z4133,Z1280,Z1280⟩,(R (R Z1825 u44 44) u52 52),Z2686⟩,⟨⟨(R u71 Z729 71),Z3710,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1413,(R u71 Z1999 71),Z2805⟩,⟨⟨Z900,Z3877,Z900,Z900⟩,Z1536,(R Z2221 u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z453,Z3384,Z453,Z453⟩,⟨(R u7 Z1124 7),Z4085,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1695,Z2421⟩,⟨⟨(R Z601 u5 5),Z3578,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1334,Z4149,Z1334,Z1334⟩,Z1858,Z2706⟩,⟨⟨Z775,Z3758,Z775,Z775⟩,Z1439,(R Z2035 u8 8),(R Z2854 u115 115)⟩,⟨⟨Z963,Z4021,Z963,Z963⟩,Z1562,Z2264,(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3297,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1013,Z4041,Z1013,Z1013⟩,Z1601,(R u46 Z2330 46)⟩,⟨⟨(R Z500 u3 3),Z3441,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨Z1174,Z4105,Z1174,Z1174⟩,Z1736,(R Z2485 u110 110)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3623,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1381,(R u6 Z1912 6),Z2762⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3823,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1494,(R u57 Z2081 57),Z2897⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3313,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,(R (R Z4057 u51 51) u115 115),Z1057,Z1057⟩,Z1625,(R u46 Z2353 46)⟩,⟨⟨Z529,Z3501,Z529,Z529⟩,⟨(R u57 Z1220 57),Z4121,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1783,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z701 7),Z3668,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1400,(R u7 Z1967 7),Z2790⟩,⟨⟨Z878,Z3859,Z878,Z878⟩,Z1520,Z2183,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z425,Z3339,Z425,Z425⟩,⟨(R u70 Z1097 70),Z4073,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1649 1),Z2401⟩,⟨⟨Z565,Z3547,Z565,Z565⟩,⟨(R Z1293 u58 58),Z4137,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1833,Z2690⟩,⟨⟨Z739,Z3718,Z739,Z739⟩,Z1417,(R u71 Z2004 71),Z2810⟩,⟨⟨Z925,Z3881,Z925,Z925⟩,Z1541,Z2252,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨Z460,Z3390,Z460,Z460⟩,⟨(R u7 Z1130 7),Z4089,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1704,Z2432⟩,⟨⟨Z612,Z3585,Z612,Z612⟩,⟨(R Z1346 u59 59),(R (R Z4153 u51 51) u115 115),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1869,Z2713⟩,⟨⟨Z784,Z3765,Z784,Z784⟩,(R Z1452 u61 61),Z2048,Z2862⟩,⟨⟨(R Z976 u52 52),Z4025,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1566,Z2268,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z986,Z4030,Z986,Z986⟩,Z1573,Z2274⟩,⟨⟨(R Z472 u66 66),Z3415,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1148 71),Z4094,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1716 u2 2),(R u46 Z2439 46)⟩,⟨⟨(R Z630 u69 69),Z3596,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4158,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1881,(R Z2726 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3776,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1482,(R Z2060 u72 72),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3302,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1027 u5 5),Z4046,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1613 u64 64),(R u46 Z2335 46)⟩,⟨⟨Z507,Z3469,Z507,Z507⟩,⟨(R Z1187 u8 8),Z4110,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R Z1745 u66 66),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z670 70),Z3637,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1386,(R u6 Z1924 6),Z2768⟩,⟨⟨Z856,Z3828,Z856,Z856⟩,Z1502,(R u46 Z2124 46),Z2903⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3319,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z4062,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1632,Z2387⟩,⟨⟨(R Z550 u44 44),Z3512,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1231 57),(R (R Z4126 u51 51) u115 115),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1800,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3690,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1406,(R u7 Z1978 7),Z2796⟩,⟨⟨Z889,Z3864,Z889,Z889⟩,Z1528,(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z440,Z3372,Z440,Z440⟩,⟨Z1105,Z4078,Z1105,Z1105⟩,Z1661,Z2412⟩,⟨⟨Z577,Z3568,Z577,Z577⟩,⟨Z1312,Z4142,Z1312,Z1312⟩,Z1841,(R Z2695 u115 115)⟩,⟨⟨Z755,Z3737,Z755,Z755⟩,Z1422,Z2019,(R Z2829 u51 51)⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z3886,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1547,Z2257,(R u125 (R u121 Z3143 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3237 u59 59) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z992,Z4034,Z992,Z992⟩,Z1582,(R u46 Z2283 46)⟩,⟨⟨Z480,Z3427,Z480,Z480⟩,⟨(R u71 Z1155 71),Z4098,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1722,Z2468⟩,⟨⟨(R u6 Z638 6),Z3614,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4162,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1889,Z2755⟩,⟨⟨(R u1 Z804 1),Z3783,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,(R u57 Z2067 57),Z2888⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3306,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1041,Z4050,Z1041,Z1041⟩,Z1617,(R u46 Z2341 46)⟩,⟨⟨Z516,Z3473,Z516,Z516⟩,⟨Z1200,Z4114,Z1200,Z1200⟩,Z1751,Z2541⟩,⟨⟨Z686,Z3651,Z686,Z686⟩,Z1390,(R u70 Z1941 70),Z2777⟩,⟨⟨(R Z866 u2 2),Z3835,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1510,Z2158,Z2908⟩⟩,⟨⟨⟨Z391,Z3325,Z391,Z391⟩,⟨(R u6 Z1076 6),Z4066,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1636,Z2392⟩,⟨⟨Z554,Z3521,Z554,Z554⟩,⟨Z1269,Z4130,Z1269,Z1269⟩,(R Z1821 u44 44),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3703,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1410,(R u71 Z1993 71),Z2802⟩,⟨⟨(R Z897 u66 66),Z3874,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1532,(R (R Z2217 u105 105) u123 123),Z3097⟩⟩,⟨⟨⟨Z448,Z3378,Z448,Z448⟩,⟨(R u7 Z1118 7),Z4082,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1687 u105 105) u113 113),Z2416⟩,⟨⟨Z590,Z3574,Z590,Z590⟩,⟨(R (R Z1320 u89 89) u122 122),Z4146,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1849,Z2699⟩,⟨⟨(R Z763 u8 8),Z3754,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1428,Z2028,Z2840⟩,⟨⟨Z952,Z4018,Z952,Z952⟩,Z1553,Z2261,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3294,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1001,Z4038,Z1001,Z1001⟩,Z1587,(R u125 Z2316 125)⟩,⟨⟨Z493,Z3436,Z493,Z493⟩,⟨Z1168,Z4102,Z1168,Z1168⟩,Z1730,(R Z2482 u110 110)⟩,⟨⟨(R u6 Z647 6),Z3618,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1378,Z4166,Z1378,Z1378⟩,(R Z1902 u69 69),Z2759⟩,⟨⟨(R u65 Z821 65),Z3806,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R u57 Z2076 57),Z2892⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3310,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1054 u69 69),Z4054,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1621,(R u46 Z2348 46)⟩,⟨⟨(R Z526 u67 67),Z3495,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R Z1212 u72 72),Z4118,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1773,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u7 Z695 7),Z3656,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1394,(R Z1952 u110 110),Z2784⟩,⟨⟨Z873,Z3841,Z873,Z873⟩,Z1514,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3333,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),Z4070,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1640,Z2396⟩,⟨⟨Z559,Z3534,Z559,Z559⟩,⟨Z1286,(R (R Z4134 u51 51) u115 115),Z1286,Z1286⟩,Z1826,Z2687⟩,⟨⟨(R u71 Z730 71),Z3712,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1414,(R u71 Z2000 71),Z2806⟩,⟨⟨Z903,Z3878,Z903,Z903⟩,Z1537,(R (R Z2222 u105 105) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z454,Z3385,Z454,Z454⟩,⟨(R u7 Z1126 7),Z4086,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1696,Z2425⟩,⟨⟨(R Z602 u5 5),Z3579,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1339,Z4150,Z1339,Z1339⟩,Z1860,Z2707⟩,⟨⟨Z777,Z3760,Z777,Z777⟩,Z1440,Z2038,(R Z2855 u115 115)⟩,⟨⟨Z972,Z4022,Z972,Z972⟩,Z1563,Z2265,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3298,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1015,(R (R Z4042 u51 51) u115 115),Z1015,Z1015⟩,Z1608,(R u46 Z2331 46)⟩,⟨⟨Z501,Z3443,Z501,Z501⟩,⟨Z1176,Z4106,Z1176,Z1176⟩,(R Z1741 u66 66),Z2486⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3629,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1382,(R u46 (R u6 Z1914 6) 46),Z2764⟩,⟨⟨Z845,Z3824,Z845,Z845⟩,Z1496,(R u57 Z2083 57),Z2898⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3314,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1060 6),Z4058,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1626,Z2382⟩,⟨⟨Z530,Z3505,Z530,Z530⟩,⟨(R u57 Z1223 57),Z4122,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R Z1795 u67 67) u115 115),Z2579⟩,⟨⟨(R u7 Z703 7),Z3670,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1402,(R u7 Z1968 7),Z2791⟩,⟨⟨Z880,Z3860,Z880,Z880⟩,Z1522,Z2188,Z3052⟩⟩,⟨⟨⟨Z431,Z3341,Z431,Z431⟩,⟨(R u70 Z1099 70),Z4074,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1650 1),Z2404⟩,⟨⟨Z566,Z3550,Z566,Z566⟩,⟨(R Z1294 u58 58),Z4138,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1835,Z2691⟩,⟨⟨Z745,Z3719,Z745,Z745⟩,Z1418,Z2005,Z2814⟩,⟨⟨Z926,Z3882,Z926,Z926⟩,Z1543,Z2253,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨Z463,Z3403,Z463,Z463⟩,⟨(R u71 Z1139 71),Z4090,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1705,Z2433⟩,⟨⟨Z613,Z3589,Z613,Z613⟩,⟨(R Z1348 u59 59),(R (R Z4154 u51 51) u115 115),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z1874 u5 5),(R Z2721 u61 61)⟩,⟨⟨(R Z786 u72 72),Z3767,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1453 u61 61),Z2049,Z2863⟩,⟨⟨(R Z977 u52 52),(R (R Z4026 u51 51) u115 115),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1567,Z2269,(R (R Z3210 u110 110) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z987,Z4031,Z987,Z987⟩,Z1578,Z2275⟩,⟨⟨Z474,Z3417,Z474,Z474⟩,⟨(R u71 Z1150 71),Z4095,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1718 u2 2),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z631 u69 69),Z3602,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4159,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1883,(R Z2749 u113 113)⟩,⟨⟨(R u1 Z798 1),Z3778,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1483,(R Z2061 u72 72),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3303,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1031,Z4047,Z1031,Z1031⟩,Z1614,(R u46 Z2336 46)⟩,⟨⟨Z510,Z3470,Z510,Z510⟩,⟨Z1194,Z4111,Z1194,Z1194⟩,Z1746,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z673 70),Z3641,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1387,(R u46 (R u6 Z1925 6) 46),Z2770⟩,⟨⟨Z858,Z3829,Z858,Z858⟩,Z1505,Z2126,Z2904⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3320,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4063,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1633,Z2388⟩,⟨⟨(R Z551 u44 44),Z3515,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1232 57),Z4127,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1803,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3694,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1407,Z1979,Z2797⟩,⟨⟨(R Z892 u66 66),Z3866,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1529,(R Z2196 u59 59),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3373,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1110,Z4079,Z1110,Z1110⟩,(R u65 Z1670 65),Z2413⟩,⟨⟨Z578,Z3569,Z578,Z578⟩,⟨(R (R Z1317 u89 89) u122 122),Z4143,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1846,(R Z2696 u115 115)⟩,⟨⟨Z758,Z3743,Z758,Z758⟩,Z1423,Z2022,(R Z2831 u51 51)⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4015,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1549,Z2258,(R u125 (R u121 Z3144 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u125 Z3251 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z998,Z4035,Z998,Z998⟩,Z1583,Z2287⟩,⟨⟨Z481,Z3432,Z481,Z481⟩,⟨(R u71 Z1156 71),Z4099,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1724,Z2470⟩,⟨⟨(R u6 Z641 6),Z3615,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1375,Z4163,Z1375,Z1375⟩,Z1892,Z2756⟩,⟨⟨(R u1 Z806 1),Z3801,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,(R u57 Z2070 57),Z2889⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3307,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,Z4051,Z1043,Z1043⟩,Z1618,(R u46 Z2343 46)⟩,⟨⟨Z519,Z3488,Z519,Z519⟩,⟨Z1204,Z4115,Z1204,Z1204⟩,Z1757,Z2548⟩,⟨⟨(R u7 Z688 7),Z3652,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1391,(R u70 Z1944 70),Z2780⟩,⟨⟨(R Z868 u2 2),Z3837,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1511,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2909⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3327,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z4067,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1637,Z2393⟩,⟨⟨Z555,Z3522,Z555,Z555⟩,⟨Z1274,Z4131,Z1274,Z1274⟩,(R (R Z1823 u44 44) u52 52),Z2684⟩,⟨⟨(R u71 Z726 71),Z3707,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1411,(R u71 Z1994 71),Z2803⟩,⟨⟨Z898,Z3875,Z898,Z898⟩,Z1534,(R (R Z2219 u105 105) u123 123),Z3098⟩⟩,⟨⟨⟨Z450,Z3380,Z450,Z450⟩,⟨(R u7 Z1120 7),Z4083,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1693,Z2418⟩,⟨⟨Z596,Z3575,Z596,Z596⟩,⟨(R Z1321 u122 122),(R (R Z4147 u51 51) u115 115),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1850,Z2700⟩,⟨⟨Z771,Z3756,Z771,Z771⟩,Z1430,(R Z2033 u8 8),Z2841⟩,⟨⟨Z954,Z4019,Z954,Z954⟩,Z1555,Z2262,(R u125 Z3155 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3295,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1002,Z4039,Z1002,Z1002⟩,Z1589,(R u125 Z2318 125)⟩,⟨⟨(R Z495 u3 3),Z3437,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨Z1170,Z4103,Z1170,Z1170⟩,Z1731,(R Z2483 u110 110)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3619,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,⟨Z1379,Z4167,Z1379,Z1379⟩,(R Z1903 u69 69),Z2760⟩,⟨⟨(R u65 Z824 65),Z3816,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,(R u57 Z2078 57),Z2895⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3311,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1055 u69 69),Z4055,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1623,(R u46 Z2351 46)⟩,⟨⟨Z527,Z3498,Z527,Z527⟩,⟨(R Z1213 u72 72),Z4119,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1774,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 Z697 7),Z3658,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1395,Z1958,Z2785⟩,⟨⟨Z875,Z3854,Z875,Z875⟩,Z1518,(R (R Z2169 u110 110) u122 122),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z421,Z3335,Z421,Z421⟩,⟨(R u70 Z1091 70),(R (R Z4071 u51 51) u115 115),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1644 1),Z2398⟩,⟨⟨Z560,Z3545,Z560,Z560⟩,⟨(R Z1291 u58 58),Z4135,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1828,Z2688⟩,⟨⟨(R u71 Z732 71),Z3713,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1415,(R u71 Z2002 71),Z2808⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z3879,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1538,Z2250,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z457,Z3386,Z457,Z457⟩,⟨(R u7 Z1127 7),Z4087,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1699,Z2427⟩,⟨⟨Z607,Z3582,Z607,Z607⟩,⟨(R Z1344 u59 59),Z4151,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1863,Z2710⟩,⟨⟨Z778,Z3762,Z778,Z778⟩,(R Z1450 u61 61),Z2042,(R Z2858 u115 115)⟩,⟨⟨(R Z973 u52 52),Z4023,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1564,Z2266,(R u125 Z3186 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3299,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1019,Z4043,Z1019,Z1019⟩,(R Z1609 u64 64),(R u46 Z2332 46)⟩,⟨⟨Z503,Z3445,Z503,Z503⟩,⟨Z1178,(R (R Z4107 u51 51) u115 115),Z1178,Z1178⟩,(R Z1742 u66 66),(R Z2487 u110 110)⟩,⟨⟨(R u70 Z661 70),Z3632,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1383,(R u6 Z1918 6),Z2765⟩,⟨⟨Z847,Z3825,Z847,Z847⟩,Z1497,Z2086,Z2900⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3315,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4059,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1627,Z2383⟩,⟨⟨Z532,Z3508,Z532,Z532⟩,⟨(R u57 Z1225 57),Z4123,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1797 u67 67) u115 115),Z2580⟩,⟨⟨(R u7 Z704 7),Z3683,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1403,(R u7 Z1973 7),Z2792⟩,⟨⟨Z882,Z3861,Z882,Z882⟩,Z1523,(R (R Z2191 u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z433,Z3351,Z433,Z433⟩,⟨(R u70 Z1100 70),Z4075,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1653 1),Z2409⟩,⟨⟨Z569,Z3563,Z569,Z569⟩,⟨(R Z1295 u58 58),Z4139,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1836,Z2692⟩,⟨⟨Z746,Z3722,Z746,Z746⟩,Z1419,Z2011,Z2815⟩,⟨⟨Z929,Z3883,Z929,Z929⟩,Z1544,Z2254,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨Z466,Z3408,Z466,Z466⟩,⟨(R u71 Z1142 71),Z4091,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1707,Z2434⟩,⟨⟨Z619,Z3591,Z619,Z619⟩,⟨Z1354,(R (R Z4155 u51 51) u115 115),Z1354,Z1354⟩,(R Z1875 u5 5),(R Z2722 u61 61)⟩,⟨⟨(R Z787 u72 72),Z3769,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1454 u61 61),Z2051,Z2875⟩,⟨⟨Z978,Z4027,Z978,Z978⟩,Z1569,Z2270,Z3211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
