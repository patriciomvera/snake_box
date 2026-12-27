import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s1835598 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (lf 62126769446953) (lf 113813212455107) (lf 1892455)) (node (node (lf 153935386247193) (lf 3359083) (lf 153935386247193) (lf 153935386247193)) (lf 35737953542185) (lf 1080987069898670280) (lf 129207851638955)) (node (node (lf 106113677910173) (lf 126454038577176) (lf 106113677910173) (lf 106113677910173)) (lf 7084401006900703232156) (lf 52232909905947) (lf 62129856913489)) (node (node (lf 101716705222823) (lf 116561655005256) (lf 101716705222823) (lf 101716705222823)) (lf 15235326147) (lf 122610245099727) (lf 141304224686305))) (node (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (lf 1080969475564863656) (lf 15906480331) (lf 131407143297191)) (node (node (lf 102814874558611) (lf 3473779) (lf 102814874558611) (lf 102814874558611)) (lf 12953526453) (lf 1744981) (lf 130307900350669)) (node (node (lf 15235113123) (lf 131952670539816) (lf 15235113123) (lf 15235113123)) (lf 4228309023) (lf 999920078253801626) (lf 132507057856721)) (node (node (lf 129204361732267) (lf 138552693194836) (lf 129204361732267) (lf 129204361732267)) (lf 954875284611965122) (lf 1585320401323032608) (lf 3514795))) (node (node (node (lf 117110136348821) (lf 3490133) (lf 117110136348821) (lf 117110136348821)) (lf 103366442524820) (lf 7449731143) (lf 62129453998121)) (node (node (lf 14832378013) (lf 3408255) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051482) (lf 1761367) (lf 9298240007367613317292)) (node (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (lf 35738356228129) (lf 139103053766813) (lf 2105577)) (node (node (lf 15906218155) (lf 128657893703776) (lf 15906218155) (lf 15906218155)) (lf 118211393151171) (lf 7181475939) (lf 3473689))) (node (node (node (lf 100615985504407) (lf 3473761) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091751) (lf 62128917192783) (lf 16175145161)) (node (node (lf 12819112095) (lf 1867876) (lf 12819112095) (lf 12819112095)) (lf 106115557187765) (lf 1761493) (lf 132507192090855)) (node (node (lf 1035923583082487970) (lf 123157785346106) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 141300197744801) (lf 53332690034767) (lf 139104127525053)) (node (lf 7449600047) (lf 13490512069) (lf 195720318328930) (lf 3506473)))) (node (node (node (node (lf 110512261243017) (lf 3522871) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783085) (lf 129206375243971) (lf 61029808136231)) (node (node (lf 10268893321) (lf 3285391) (lf 10268893321) (lf 10268893321)) (lf 106115288719541) (lf 6107603027) (lf 1062978719843958954)) (node (node (lf 123708011454621) (lf 98967321215016) (lf 123708011454621) (lf 123708011454621)) (lf 9298010295745849426076) (lf 12765570287405265141786) (lf 13577312605488510992464)) (node (node (lf 6789194545579406164104) (lf 125357748158536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161633475) (lf 1008928926708908190) (lf 17248952513))) (node (node (node (lf 14161191059) (lf 3424585) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 14832738501) (lf 1071984270166769830)) (node (node (lf 120407194820755) (lf 3449251) (lf 120407194820755) (lf 120407194820755)) (lf 12953526441) (lf 22817710162) (lf 139104396091621)) (node (node (lf 99517413499043) (lf 105565196386356) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405471) (lf 53332555817045) (lf 9445818464107210014928)) (node (node (lf 102816082649251) (lf 126458199326806) (lf 102816082649251) (lf 102816082649251)) (lf 1026937276964864197) (lf 17248821471) (lf 3211535))) (node (node (node (lf 954862087519248530) (lf 3424599) (lf 954862087519248530) (lf 954862087519248530)) (lf 1499191) (lf 14966989007) (lf 128108608659625)) (node (node (lf 8117414157133615939732) (lf 3539327) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 1540282755446358086) (lf 62129856929871)) (node (node (lf 1324114369164197927) (lf 119858981978166) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 11806208975238779568176) (lf 139103322218701) (lf 17181769912)) (node (node (lf 12684992677) (lf 128658162139236) (lf 12684992677) (lf 12684992677)) (lf 963883583378350274) (lf 15369789635) (lf 3195163))) (node (node (node (lf 118209782145171) (lf 3375461) (lf 118209782145171) (lf 118209782145171)) (lf 104465954168998) (lf 1513271053890756686) (lf 1925227)) (node (node (lf 14966579355) (lf 2064508) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 1761433) (lf 132507192058031)) (node (node (lf 1384489) (lf 131953878499386) (lf 1384489) (lf 1384489)) (lf 141300197728433) (lf 6510338127) (lf 139104060407996)) (node (lf 12819243183) (lf 15638012103) (lf 128108474425509) (lf 3260715)))) (node (node (node (node (lf 1417373) (lf 3522875) (lf 1417373) (lf 1417373)) (lf 132504104607919) (lf 129207314800843) (lf 13208364209916567142438)) (node (node (lf 12416393365) (lf 3408241) (lf 12416393365) (lf 12416393365)) (lf 106115288719529) (lf 14295916739) (lf 68727060930667)) (node (node (lf 1008911880453079196) (lf 109962437656616) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 4362592315) (lf 121510733439131) (lf 132507192107241)) (node (node (lf 8560118009301034123400) (lf 138551887888456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111478853827) (lf 53332690051153) (lf 3187075))) (node (node (node (lf 945840594210685075) (lf 3195211) (lf 945840594210685075) (lf 945840594210685075)) (lf 169328549208114) (lf 1695823) (lf 57731273498697)) (node (node (lf 981871590655615122) (lf 3391869) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 14295916693) (lf 139104396091565)) (node (node (lf 125905692598437) (lf 119858847760436) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309471) (lf 123709890978005) (lf 9445818464106941382832)) (node (node (lf 837765199746654370) (lf 123159932829786) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687899719) (lf 15101305041) (lf 3326223))) (node (node (node (lf 47830836387863) (lf 3359067) (lf 47830836387863) (lf 47830836387863)) (lf 34638307680279) (lf 16040714443) (lf 15638257865)) (node (node (lf 4228128799) (lf 1490998) (lf 4228128799) (lf 4228128799)) (lf 103366643761306) (lf 12617996332616565440534) (lf 7449960551)) (node (node (lf 100617059377319) (lf 128655075131446) (lf 100617059377319) (lf 100617059377319)) (lf 11806208974138999439392) (lf 9298167940976811344076) (lf 208915598770236)) (node (node (lf 1433647) (lf 131956831289446) (lf 1433647) (lf 1433647)) (lf 1035945575865442498) (lf 15504007331) (lf 3277089))) (node (node (node (lf 963870386017198226) (lf 3506533) (lf 963870386017198226) (lf 963870386017198226)) (lf 104465886920854) (lf 132505178595529) (lf 13355938164705535475786)) (node (node (lf 8191210140627843104918) (lf 102264782405656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 1843401) (lf 1080995317913796782)) (node (node (lf 1333122667527872550) (lf 117660629778496) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 9445602264933595545776) (lf 6376087631) (lf 25636487230)) (node (lf 16040452267) (lf 15638012101) (lf 130307766132901) (lf 3260721)))) (node (node (node (node (lf 647215) (lf 3408193) (lf 647215) (lf 647215)) (lf 132504104607913) (lf 1053962173263995074) (lf 131407277777063)) (node (node (lf 155037179559963) (lf 3506545) (lf 155037179559963) (lf 155037179559963)) (lf 12416639145) (lf 14430134419) (lf 139104396091627)) (node (node (lf 11476967587) (lf 123156577386536) (lf 11476967587) (lf 11476967587)) (lf 4228341815) (lf 122610245001371) (lf 132507192074449)) (node (node (lf 163831125229611) (lf 125358553464916) (lf 163831125229611) (lf 163831125229611)) (lf 125908377182403) (lf 1585320401457348688) (lf 3350935))) (node (node (node (lf 117108525670547) (lf 3375445) (lf 117108525670547) (lf 117108525670547)) (lf 103916265447573) (lf 7449747535) (lf 57731273269289)) (node (node (lf 12684861595) (lf 3506557) (lf 12684861595) (lf 12684861595)) (lf 33539064422427) (lf 14832803989) (lf 9298240007368016167084)) (node (node (lf 1026915284316102818) (lf 128654940913716) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 864796144030826654) (lf 121510733455565) (lf 679987)) (node (node (lf 1053944579064422562) (lf 131956025983066) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 113812943986883) (lf 15101206689) (lf 3277079))) (node (node (node (lf 1252047977422454807) (lf 3342687) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 11437260579666835947542) (lf 8781650092566125297862) (lf 132506789388457)) (node (node (lf 6375596055) (lf 1736788) (lf 6375596055) (lf 6375596055)) (lf 68723839311931) (lf 14967038103) (lf 7449960495)) (node (node (lf 127005338427555) (lf 109963645616186) (lf 127005338427555) (lf 127005338427555)) (lf 106115691389105) (lf 9298154428528259072156) (lf 1711436585126035516)) (node (node (lf 7449485359) (lf 138554572243056) (lf 7449485359) (lf 7449485359)) (lf 180325276262470) (lf 1876069) (lf 3375401))) (node (node (node (lf 31338296188951) (lf 3424615) (lf 31338296188951) (lf 31338296188951)) (lf 31339772813337) (lf 132506252353737) (lf 131407546245291)) (node (node (lf 1297071879269629976) (lf 117657945423896) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 139101174472877) (lf 1794139) (lf 1974385)) (node (node (lf 97318121824421) (lf 126456722931776) (lf 97318121824421) (lf 97318121824421)) (lf 9445602263833815416992) (lf 105784551419033653416149022) (lf 210014103650366)) (node (lf 8781505959783715651750) (lf 8560226109437932765320) (lf 1062977070778040484) (lf 3473717))))) (node (node (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (lf 1369155862660497448) (lf 120410416455883) (lf 61029942616103)) (node (node (lf 10268893333) (lf 3391851) (lf 10268893333) (lf 10268893333)) (lf 35737953542169) (lf 1080987069898653896) (lf 1071986469458690250)) (node (node (lf 106113677910169) (lf 128653061865496) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401697964) (lf 50033349713947) (lf 62129856913457)) (node (node (lf 101716705222821) (lf 117661166649416) (lf 101716705222821) (lf 101716705222821)) (lf 13624729795) (lf 122610245099679) (lf 141304224686273))) (node (node (node (lf 13825851550) (lf 3227975) (lf 13825851550) (lf 13825851550)) (lf 3691421747) (lf 14027432133) (lf 1071984270166999238)) (node (node (lf 120407060603027) (lf 3506547) (lf 120407060603027) (lf 120407060603027)) (lf 101716973658265) (lf 186923151433810) (lf 130307900350637)) (node (node (lf 1017906985415508131) (lf 138549740404776) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 96111964126363120197550110) (lf 990912328639266970) (lf 132507057856689)) (node (node (lf 102815948431523) (lf 119861129461846) (lf 102815948431523) (lf 102815948431523)) (lf 1026932878649893058) (lf 15101321437) (lf 3547567))) (node (node (node (lf 810733705035423890) (lf 3539285) (lf 810733705035423890) (lf 810733705035423890)) (lf 101167217803412) (lf 7449862223) (lf 132506789404901)) (node (node (lf 12684861589) (lf 3441023) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 52232641470487) (lf 1957999)) (node (node (lf 30239724216359) (lf 109963377180726) (lf 30239724216359) (lf 30239724216359)) (lf 35738356162593) (lf 123709890928845) (lf 17248886969)) (node (node (lf 11879686309) (lf 131956428636256) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 7181492323) (lf 3490073))) (node (node (node (lf 118209782161559) (lf 3490145) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091735) (lf 62128917192777) (lf 16175145129)) (node (node (lf 14966595743) (lf 1884262) (lf 14966595743) (lf 14966595743)) (lf 106115557187757) (lf 14430150809) (lf 132507192090831)) (node (node (lf 1035927981128999074) (lf 125356808634426) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 106115557171377) (lf 6510338139) (lf 140754468831452)) (node (lf 91277957943850287122169894) (lf 110514274869385) (lf 195720318353509) (lf 3522857)))) (node (node (node (node (lf 11275534473) (lf 3359035) (lf 11275534473) (lf 11275534473)) (lf 132503030849709) (lf 129207314784459) (lf 13208364209916567371846)) (node (node (lf 12416393367) (lf 3309935) (lf 12416393367) (lf 12416393367)) (lf 101717107974313) (lf 6107619411) (lf 1071985919098699946)) (node (node (lf 123708011454617) (lf 100066832859176) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808193998979228) (lf 122610379350219) (lf 13577312605488510992432)) (node (node (lf 8560118009301034123428) (lf 126457259802696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235375299) (lf 1008928926440472734) (lf 17248821441))) (node (node (node (lf 10403111059) (lf 3457353) (lf 10403111059) (lf 10403111059)) (lf 1387141674337476658) (lf 15906480325) (lf 1071983720075411622)) (node (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (lf 12953526425) (lf 186923151433810) (lf 132507057823949)) (node (node (lf 125905692565667) (lf 109963242962996) (lf 125905692565667) (lf 125905692565667)) (lf 106115691372719) (lf 68725987057755) (lf 9445818464107210014896)) (node (node (lf 129204361715875) (lf 128657222615126) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 15101321377) (lf 3244303))) (node (node (node (lf 954862087519273109) (lf 3473751) (lf 954862087519273109) (lf 954862087519273109)) (lf 34638441930803) (lf 16040730831) (lf 16175145191)) (node (node (lf 1302559) (lf 1245208) (lf 1302559) (lf 1302559)) (lf 104466222637226) (lf 1540282755446358038) (lf 7584211047)) (node (node (lf 96218610196643) (lf 123157516910646) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779568160) (lf 139103322218653) (lf 2072701)) (node (node (lf 15906218149) (lf 131956697071716) (lf 15906218149) (lf 15906218149)) (lf 1035941177416278210) (lf 15369789603) (lf 3244315))) (node (node (node (lf 118209782210711) (lf 3391845) (lf 118209782210711) (lf 118209782210711)) (lf 104465954168982) (lf 114912858317001) (lf 61030211084363)) (node (node (lf 12819095703) (lf 92369177608216) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 1843413) (lf 131407411994831)) (node (node (lf 57727649128487) (lf 138550948364346) (lf 57727649128487) (lf 57727649128487)) (lf 141300197728417) (lf 6510338079) (lf 1153060608667254972)) (node (lf 16040468655) (lf 13490512009) (lf 130307497681093) (lf 3309867)))) (node (node (node (node (lf 1679517) (lf 3178813) (lf 1679517) (lf 1679517)) (lf 106114751766697) (lf 129207314768067) (lf 13208364209366475784230)) (node (node (lf 6789122479188201341064) (lf 3441009) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719513) (lf 14295916691) (lf 68726792478821)) (node (node (lf 1008911880453079192) (lf 116559507521576) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 4362592311) (lf 121510733373595) (lf 141303419363565)) (node (node (lf 8560118009301034107016) (lf 117661971955796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907571876035) (lf 53332690051105) (lf 3219847))) (node (node (node (lf 99516071190675) (lf 3293515) (lf 99516071190675) (lf 99516071190675)) (lf 169328817643570) (lf 5436465227) (lf 57731273498665)) (node (node (lf 981886983818403986) (lf 3416479) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638710399019) (lf 121510330785989) (lf 139104127590605)) (node (node (lf 125906229469349) (lf 123157382692916) (lf 125906229469349) (lf 125906229469349)) (lf 864796144299327662) (lf 123709890977997) (lf 9445818463007429755056)) (node (node (lf 1053937981860438178) (lf 125358956118106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687948871) (lf 17248821469) (lf 3162391))) (node (node (node (lf 47832447000599) (lf 3391835) (lf 47832447000599) (lf 47832447000599)) (lf 30239992635415) (lf 14966972615) (lf 15638257833)) (node (node (lf 6375612447) (lf 1523770) (lf 6375612447) (lf 6375612447)) (lf 104466155389082) (lf 14430134471) (lf 61030076833871)) (node (node (lf 127005338443943) (lf 131953610063926) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421881) (lf 8265136760400524181660) (lf 208915598639164)) (node (node (lf 3288719403) (lf 138553901154406) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 15772442819) (lf 3211559))) (node (node (node (lf 963870386419859607) (lf 3539301) (lf 963870386419859607) (lf 963870386419859607)) (lf 1515577) (lf 132506252353743) (lf 13355938164705535475754)) (node (node (lf 1318945) (lf 105563317338136) (lf 1318945) (lf 1318945)) (lf 106115557138605) (lf 1843353) (lf 1080995317913600174)) (node (node (lf 1333122668064743462) (lf 119859653066816) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 9445602264933595545760) (lf 6376087583) (lf 25636356158)) (node (lf 12819226791) (lf 13490495625) (lf 128108474179749) (lf 3375413)))) (node (node (node (node (lf 148439304618014) (lf 3440961) (lf 148439304618014) (lf 148439304618014)) (lf 864788446912544936) (lf 14027432139) (lf 128108608413863)) (node (node (lf 87421711769747) (lf 3359091) (lf 87421711769747) (lf 87421711769747)) (lf 12416639129) (lf 14698569923) (lf 132507057873101)) (node (node (lf 15235063971) (lf 125355600674856) (lf 15235063971) (lf 15235063971)) (lf 4228341807) (lf 120410684874907) (lf 132507192074417)) (node (node (lf 163834346455083) (lf 126458065109076) (lf 163834346455083) (lf 163834346455083)) (lf 117111747322053) (lf 1585320401457348640) (lf 3416479))) (node (node (node (lf 117110136283283) (lf 3391829) (lf 117110136283283) (lf 117110136283283)) (lf 101716973625493) (lf 5302214727) (lf 62129454227529)) (node (node (lf 14832345243) (lf 3539325) (lf 14832345243) (lf 14832345243)) (lf 34638576050203) (lf 14295802005) (lf 8855504637150434525356)) (node (node (lf 1026919682362613922) (lf 131953475846196) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 860289795624386718) (lf 139103053766869) (lf 203416228479026)) (node (node (lf 11879686315) (lf 138553095848026) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 9445746397716005126304) (lf 3375385))) (node (node (node (lf 1252047979033116695) (lf 3375457) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 11437233557518980268054) (lf 1712209) (lf 15638241481)) (node (node (lf 6375858207) (lf 1753174) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 14430036119) (lf 7449927759)) (node (node (lf 127005875298467) (lf 116560715481146) (lf 127005875298467) (lf 127005875298467)) (lf 106115691389089) (lf 9298167940976408625308) (lf 141304224653533)) (node (lf 3154468903) (lf 180326886875206) (lf 1603340847951945826) (lf 3408169))) (node (node (node (lf 1261038684137005078) (lf 3457383) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 35737953558569) (lf 1008921229322191048) (lf 130307900334251)) (node (node (lf 1297089471455674392) (lf 119856968712216) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 139101174472861) (lf 52233044189267) (lf 62129856946281)) (node (node (lf 101716168335525) (lf 128655746220096) (lf 101716168335525) (lf 101716168335525)) (lf 13356277955) (lf 123710025195735) (lf 17249050865)) (node (lf 1450033) (lf 1663051) (lf 1044961022799544484) (lf 3506485))))) (node (node (node (node (node (lf 1597603) (lf 3473719) (lf 1597603) (lf 1597603)) (lf 1369155863667154990) (lf 129206509478091) (lf 57731273252903)) (node (node (lf 101715631349911) (lf 3441003) (lf 101715631349911) (lf 101715631349911)) (lf 31339638497305) (lf 1728595) (lf 1071986469458690218)) (node (node (lf 123708011454623) (lf 131951596797976) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808194401697948) (lf 12765570287955625001034) (lf 62129722499121)) (node (node (lf 128104984289445) (lf 119860189937736) (lf 128104984289445) (lf 128104984289445)) (lf 14161600707) (lf 1008928926708973774) (lf 141304224555201))) (node (node (node (lf 10134659219) (lf 3375433) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 14832771277) (lf 1071984270166999206)) (node (node (lf 120409073885339) (lf 3539315) (lf 120409073885339) (lf 120409073885339)) (lf 12416622761) (lf 186923151433810) (lf 139104127639757)) (node (node (lf 99517145063587) (lf 100067638165556) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405495) (lf 999919527894007962) (lf 132507057660081)) (node (node (lf 129204227498147) (lf 123159664394326) (lf 129204227498147) (lf 129204227498147)) (lf 1026937276696404162) (lf 123710025212065) (lf 3383707))) (node (node (node (lf 954848893111279762) (lf 3359063) (lf 954848893111279762) (lf 954848893111279762)) (lf 103366241058964) (lf 14027448523) (lf 15638257893)) (node (node (lf 14832345237) (lf 3473791) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 47834326425623) (lf 62129856929895)) (node (node (lf 56628003282983) (lf 116560447045686) (lf 56628003282983) (lf 56628003282983)) (lf 35738222010417) (lf 139103322218709) (lf 2105529)) (node (node (lf 12685025453) (lf 138553498501216) (lf 12685025453) (lf 12685025453)) (lf 127008023044291) (lf 15504023779) (lf 3522841))) (node (node (node (lf 100615985488019) (lf 3514795) (lf 100615985488019) (lf 100615985488019)) (lf 101717107859607) (lf 1513262256791076936) (lf 15638012073)) (node (node (lf 10671579287) (lf 1917034) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 1843415) (lf 132507192090799)) (node (node (lf 1035927981531660455) (lf 126456320278586) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 106115557171361) (lf 6510338135) (lf 140754468831420)) (node (lf 11879702699) (lf 14027399367) (lf 130307766132963) (lf 3162411)))) (node (node (node (node (lf 13423018121) (lf 3391803) (lf 13423018121) (lf 13423018121)) (lf 106114751783081) (lf 120410416439491) (lf 13208364209916567371814)) (node (node (lf 10805780629) (lf 3342703) (lf 10805780629) (lf 10805780629)) (lf 101717107974297) (lf 14430150867) (lf 1941613)) (node (node (lf 864779649745649816) (lf 102265856147496) (lf 864779649745649816) (lf 864779649745649816)) (lf 1564735) (lf 122610379350171) (lf 13577312605488242360368)) (node (node (lf 8560081976655523119240) (lf 128656283091016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8338874188302428700867) (lf 1004422578034032798) (lf 141303419248833))) (node (node (node (lf 14161207443) (lf 3490121) (lf 14161207443) (lf 14161207443)) (lf 1387141674337476658) (lf 15906611405) (lf 1908841)) (node (node (lf 120409073868947) (lf 3219847) (lf 120409073868947) (lf 120409073868947)) (lf 12416524441) (lf 22817767509) (lf 132507057823917)) (node (node (lf 125906229436579) (lf 116560312827956) (lf 125906229436579) (lf 125906229436579)) (lf 106115691372703) (lf 68725718605909) (lf 8892402629997261095088)) (node (node (lf 129205167055019) (lf 131955757547606) (lf 129205167055019) (lf 129205167055019)) (lf 47834058006599) (lf 123710025113761) (lf 3260687))) (node (node (node (lf 1237015) (lf 3490135) (lf 1237015) (lf 1237015)) (lf 34638441930775) (lf 13893198023) (lf 132506789404873)) (node (node (lf 2214846491) (lf 1376296) (lf 2214846491) (lf 2214846491)) (lf 104466222637210) (lf 1540278906820018198) (lf 7584211023)) (node (node (lf 100616656707747) (lf 125356540198966) (lf 100616656707747) (lf 100616656707747)) (lf 11806208975238779502624) (lf 139103053717709) (lf 68726792364093)) (node (node (lf 15906349229) (lf 138553766936676) (lf 15906349229) (lf 15906349229)) (lf 1035945575462789314) (lf 15772475619) (lf 3277083))) (node (node (node (lf 819742003801809042) (lf 3424613) (lf 819742003801809042) (lf 819742003801809042)) (lf 101167352037526) (lf 123709085573325) (lf 61030211084331)) (node (node (lf 14966579351) (lf 98966247473176) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 1745097) (lf 131407411994799)) (node (node (lf 1333096279248805926) (lf 109964048269376) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 106115288670369) (lf 52232909938767) (lf 7449862207)) (node (lf 11745452199) (lf 14027399365) (lf 125909316706469) (lf 3457327)))) (node (node (node (node (lf 1679533) (lf 3277119) (lf 1679533) (lf 1679533)) (lf 132503030833321) (lf 981897982156300482) (lf 128108608643239)) (node (node (lf 1269787) (lf 3457393) (lf 1269787) (lf 1269787)) (lf 12953526455) (lf 14698602707) (lf 68727060930661)) (node (node (lf 1008911880453062808) (lf 117659019165736) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 4362592303) (lf 122610245066955) (lf 132507192107217)) (node (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (lf 117111747289283) (lf 53332689952801) (lf 3252619))) (node (node (node (lf 117108257235091) (lf 3342667) (lf 117108257235091) (lf 117108257235091)) (lf 169328817668149) (lf 5436465223) (lf 62129454243913)) (node (node (lf 10805813403) (lf 3441021) (lf 10805813403) (lf 10805813403)) (lf 34638710399003) (lf 121510330785941) (lf 139104127590573)) (node (node (lf 125906229502117) (lf 125356405981236) (lf 125906229502117) (lf 125906229502117)) (lf 864796144299327646) (lf 139103322218715) (lf 811091)) (node (node (lf 1053944579064430763) (lf 126458467762266) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1468229558850879559) (lf 15101304993) (lf 3211543))) (node (node (node (lf 47832447049751) (lf 3440987) (lf 47832447049751) (lf 47832447049751)) (lf 34638307581975) (lf 16040714439) (lf 128108608430249)) (node (node (lf 2080595991) (lf 1572928) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 14430134423) (lf 61030076833839)) (node (node (lf 127005875314855) (lf 138550679928886) (lf 127005875314855) (lf 127005875314855)) (lf 106115691421873) (lf 9298167940976811344028) (lf 1711436585126035516)) (node (node (lf 3288719399) (lf 131957099724906) (lf 3288719399) (lf 3288719399)) (lf 57729796874311) (lf 15772442787) (lf 3227943))) (node (node (node (lf 963870386419851410) (lf 3359079) (lf 963870386419851410) (lf 963870386419851410)) (lf 35737953558581) (lf 132505178579145) (lf 131407546245347)) (node (node (lf 53330676293663) (lf 109961363914776) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138589) (lf 1646745) (lf 1080995317645164718)) (node (node (lf 10920940896786848227366) (lf 123158187999296) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 9445602264933595480224) (lf 6376054863) (lf 210014103650366)) (node (lf 16040452263) (lf 15638077641) (lf 130307497435301) (lf 3391797)))) (node (node (node (node (lf 1433759) (lf 3473729) (lf 1433759) (lf 1433759)) (lf 1080961229026328744) (lf 13758980293) (lf 131407143526599)) (node (node (lf 102815008792731) (lf 3391859) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703145) (lf 14698569875) (lf 132507057873069)) (node (node (lf 11476983971) (lf 126455112319016) (lf 11476983971) (lf 11476983971)) (lf 4228341791) (lf 999920078253867210) (lf 141303419363505)) (node (node (lf 163834346553387) (lf 128657088397396) (lf 163834346553387) (lf 163834346553387)) (lf 125907840344261) (lf 12986944728738600452128) (lf 3449251))) (node (node (node (lf 99516339658901) (lf 3424597) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 7449731147) (lf 62129454227497)) (node (node (lf 10805813397) (lf 3359103) (lf 10805813397) (lf 10805813397)) (lf 32439015923739) (lf 121510330671253) (lf 9298240007368015970476)) (node (node (lf 1026919682631049378) (lf 138550545711156) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1581121) (lf 121510733455517) (lf 1859795)) (node (node (lf 11611234469) (lf 125359358771296) (lf 11611234469) (lf 11611234469)) (lf 127007486189767) (lf 1859683) (lf 3408153))) (node (node (node (lf 87421443301523) (lf 3408225) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579666835849238) (lf 53331750412361) (lf 15638241449)) (node (node (lf 10805829787) (lf 1785946) (lf 10805829787) (lf 10805829787)) (lf 68723839311925) (lf 122609976631447) (lf 7449927727)) (node (node (lf 127005875364007) (lf 117660227125306) (lf 127005875364007) (lf 127005875364007)) (lf 106115691323553) (lf 1826911) (lf 141304224653501)) (node (lf 4228243495) (lf 1477237857751474246) (lf 1603340847951945826) (lf 3424553))) (node (node (node (lf 153935386189846) (lf 3506535) (lf 153935386189846) (lf 153935386189846)) (lf 35737953558553) (lf 1080978823360118984) (lf 130307900137643)) (node (node (lf 1297089473536073758) (lf 123155503644696) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 139100905971885) (lf 52233044189259) (lf 62129856946257)) (node (node (lf 92919941079177) (lf 131954281152576) (lf 92919941079177) (lf 92919941079177)) (lf 13624713411) (lf 123710025195727) (lf 17249050849)) (node (lf 62125695688745) (lf 181425459019851) (lf 1062975421309026468) (lf 3522869))))) (node (node (node (node (node (lf 13020446866) (lf 3506487) (lf 13020446866) (lf 13020446866)) (lf 97318524526761) (lf 120410282221763) (lf 56631493189671)) (node (node (lf 10805780631) (lf 3457387) (lf 10805780631) (lf 10805780631)) (lf 35737953443865) (lf 5839167571) (lf 1071986469458493610)) (node (node (lf 106113677893785) (lf 138548666662936) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401632412) (lf 12765570287955625000986) (lf 62129454063665)) (node (node (lf 101716705222793) (lf 123158724870216) (lf 101716705222793) (lf 101716705222793)) (lf 15235342531) (lf 1008928926708973726) (lf 17248952545))) (node (node (node (lf 10403094675) (lf 3408201) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 15906513101) (lf 1044962122311188646)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 12416622745) (lf 186923151433810) (lf 139104127639725)) (node (node (lf 125905424130211) (lf 102266661453876) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405487) (lf 1810525) (lf 132506789224625)) (node (node (lf 129205167038635) (lf 125358687682646) (lf 129205167038635) (lf 129205167038635)) (lf 1026937276964839618) (lf 15101321425) (lf 3162383))) (node (node (node (lf 954862087250813074) (lf 3408215) (lf 954862087250813074) (lf 954862087250813074)) (lf 846777897163456660) (lf 14027448519) (lf 128108608659657)) (node (node (lf 14832607389) (lf 3506559) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 52232641372183) (lf 7584211051)) (node (node (lf 56628540153895) (lf 117659958689846) (lf 56628540153895) (lf 56628540153895)) (lf 35738221944865) (lf 123709890928797) (lf 1908921)) (node (node (lf 15906250925) (lf 126459138850916) (lf 15906250925) (lf 15906250925)) (lf 127008023109831) (lf 15772459235) (lf 3162395))) (node (node (node (lf 118208171532435) (lf 3539297) (lf 118208171532435) (lf 118208171532435)) (lf 105015642742935) (lf 1513271052884099144) (lf 8855486620552901755048)) (node (node (lf 12819095707) (lf 1966192) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 1761481) (lf 132507192058063)) (node (node (lf 1035927981531652258) (lf 128655343566906) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 141300197728441) (lf 53332690001951) (lf 140754468700348)) (node (lf 11879702695) (lf 114912455614601) (lf 128108474425541) (lf 3195179)))) (node (node (node (node (lf 13423149193) (lf 3440955) (lf 13423149193) (lf 13423149193)) (lf 132503030849705) (lf 129206509461699) (lf 13208337187768711561254)) (node (node (lf 10268876937) (lf 3375473) (lf 10268876937) (lf 10268876937)) (lf 12416639157) (lf 14698586323) (lf 62129722712165)) (node (node (lf 1008894837821505688) (lf 105564391079976) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35738356244535) (lf 121510733439179) (lf 13577312604388730732592)) (node (node (lf 8560118005452542083208) (lf 131954818023496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 112713432342723) (lf 1843297) (lf 1157563658807279808))) (node (node (node (lf 14161240211) (lf 3539273) (lf 14161240211) (lf 14161240211)) (lf 1387141674337476658) (lf 8707854109071898132676) (lf 62129454243941)) (node (node (lf 837756402579759250) (lf 3375485) (lf 837756402579759250) (lf 837756402579759250)) (lf 7084382990303170461848) (lf 14295916741) (lf 139104396091597)) (node (node (lf 99517413531813) (lf 117659824472116) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309487) (lf 68725987057749) (lf 9445818464107209818288)) (node (node (lf 129205167022243) (lf 138552827412566) (lf 129205167022243) (lf 129205167022243)) (lf 56630151028807) (lf 141302345490593) (lf 3293455))) (node (node (node (lf 30238650343447) (lf 3539287) (lf 30238650343447) (lf 30238650343447)) (lf 31339772698647) (lf 14966972619) (lf 132506789404841)) (node (node (lf 2214846487) (lf 1474612) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 1540282755446259734) (lf 7584210991)) (node (node (lf 127004935774371) (lf 126456051843126) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238511067168) (lf 139103053717661) (lf 208915598770268)) (node (node (lf 8707709976289488486564) (lf 128658296356966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1035945575865450695) (lf 15504007363) (lf 3178785))) (node (node (node (lf 963857191877664914) (lf 3457381) (lf 963857191877664914) (lf 963857191877664914)) (lf 855785096552431766) (lf 132505178595533) (lf 61030076801099)) (node (node (lf 14966841503) (lf 100065759117336) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 1745049) (lf 1080995317913796814)) (node (node (lf 10920940896786848227366) (lf 116561118134336) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 7121298999747529801888) (lf 6376087639) (lf 25636487262)) (node (lf 12819226795) (lf 128107132035269) (lf 130307766132933) (lf 3178801)))) (node (node (node (node (lf 13691617436) (lf 3375425) (lf 13691617436) (lf 13691617436)) (lf 132504104607917) (lf 1053955576194228418) (lf 131407277777095)) (node (node (lf 155035032076315) (lf 3482023) (lf 155035032076315) (lf 155035032076315)) (lf 101717107875993) (lf 14430134467) (lf 132507057873125)) (node (node (lf 11208532131) (lf 119858042454056) (lf 11208532131) (lf 11208532131)) (lf 4362592287) (lf 122610245066907) (lf 132507192107185)) (node (node (lf 58827831894059) (lf 123159530176596) (lf 58827831894059) (lf 58827831894059)) (lf 125907840311491) (lf 53332555735073) (lf 3285391))) (node (node (node (lf 99516339626131) (lf 3178833) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447589) (lf 6376005711) (lf 62129454243881)) (node (node (lf 10537361557) (lf 3473789) (lf 10537361557) (lf 10537361557)) (lf 33539064487979) (lf 14832804037) (lf 9298240007368016167116)) (node (node (lf 810742502202319010) (lf 126455917625396) (lf 810742502202319010) (lf 810742502202319010)) (lf 864796144299262110) (lf 123709890977949) (lf 811059)) (node (node (lf 1053944578930204834) (lf 128657491050586) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1468229559387799623) (lf 123709890896033) (lf 3227927))) (node (node (node (lf 1252030385236410391) (lf 3318163) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 11437260579666835947558) (lf 16040845519) (lf 16175145189)) (node (node (lf 4228112411) (lf 1638472) (lf 4228112411) (lf 4228112411)) (lf 35738222026805) (lf 14967038151) (lf 7449960527)) (node (node (lf 100617059360931) (lf 105565599039546) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744829) (lf 9298167940976811278492) (lf 1711436585126035516)) (node (node (lf 4228259887) (lf 138554169589866) (lf 4228259887) (lf 4228259887)) (lf 1477237857751474246) (lf 8634112179769926238370) (lf 3260711))) (node (node (node (lf 1253401) (lf 3408231) (lf 1253401) (lf 1253401)) (lf 31339772813353) (lf 132506252353741) (lf 131407546245323)) (node (node (lf 53330676293657) (lf 116558433779736) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472885) (lf 1008923978503880856) (lf 1076488969238724782)) (node (node (lf 1333122668064800809) (lf 125357211287616) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 9445602264933327044768) (lf 6376054815) (lf 210014103650366)) (node (lf 16040583343) (lf 14027399305) (lf 1062977070778040516) (lf 3424565)))) (node (node (node (node (lf 1695903) (lf 3522881) (lf 1695903) (lf 1695903)) (lf 1080969475564880044) (lf 14832738507) (lf 127008828350631)) (node (node (lf 120407194837147) (lf 3424627) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 8043744303020015894674) (lf 139104127639781)) (node (node (lf 15235080355) (lf 128654135607336) (lf 15235080355) (lf 15235080355)) (lf 4228309039) (lf 999920078253867162) (lf 132507191877809)) (node (node (lf 102816082665643) (lf 131955623329876) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 1585320401457250336) (lf 3482023))) (node (node (node (lf 117110136316053) (lf 3473749) (lf 117110136316053) (lf 117110136316053)) (lf 103366442524836) (lf 6375989319) (lf 57731139051561)) (node (node (lf 12684894365) (lf 3383707) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 990909030104334484) (lf 9298226494919463764140)) (node (node (lf 1026919682631073957) (lf 102266795671606) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738356260897) (lf 139103053766861) (lf 1851602)) (node (node (lf 12684992683) (lf 126458870415456) (lf 12684992683) (lf 12684992683)) (lf 127008023060679) (lf 6913040483) (lf 3424537))) (node (node (node (lf 100615582834835) (lf 3440993) (lf 100615582834835) (lf 100615582834835)) (lf 11437260579116744491030) (lf 62127843434569) (lf 128108474212521)) (node (node (lf 10805829783) (lf 1835104) (lf 10805829783) (lf 10805829783)) (lf 1423205656064114740) (lf 999917328870719638) (lf 110620845065368920025317422)) (node (node (lf 819750800968704162) (lf 119859250413626) (lf 819750800968704162) (lf 819750800968704162)) (lf 141300197744817) (lf 53332690034775) (lf 141304224522429)) (node (lf 7449468967) (lf 180326886932553) (lf 195720049893474) (lf 3457321))) (node (node (node (lf 1261038684137005078) (lf 3539303) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 31339772715033) (lf 1080987069898670284) (lf 131407411962027)) (node (node (lf 88521357631641) (lf 125354526933016) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971869) (lf 52233044189211) (lf 62129856946225)) (node (node (lf 128104447402149) (lf 138551351017536) (lf 128104447402149) (lf 128104447402149)) (lf 14161584323) (lf 123710025195679) (lf 17249050817)) (node (lf 62126769446959) (lf 181426532761675) (lf 1062977070777794724) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p1835598 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x89414a826f061a1d2415f877f05b623a20a1ca7d119e2a6454d88d511a60b5c53f87f50f3620641888348803308ac31681db028201e406a804d11b6050c468805b14fa1ed43db87b9119e1e4c3ca87970f921eac3eb8097044a2a2c3f987a51016006400d81dd057e0b6c16b88e911aa11a63bf8149852a1d2200cc019029218e422ec4e711ad050e0a0862d00f2094c12a81470286238c27388d70c7e190447088e70b8a189c31283ab0d861dc445e87a50fe620941ec845d00361e9c3c8883708d203dc46a878907671f4c3a4422b83b6050403c80d5009a08ac02988d1076605dc3ec87db0f4a1e6c45e87f514fe234c04b8a9b0f9209c42188793061a1ea400d81df0ee129fe53e8a6d9516233a1d9c14111a229b40ea8a7d119e0ecc00d87a90f261f2404b8225104629fc15f8a9d8f4a202a1d9c43115360ecc4694a9b952609c21d9c431153223541a3834314fa233c1128a7f117e0eca54cc29504de2a5e1968a958656008a549c33114df0cbc011422b83b6050403c80d5009a08ac468805b0f6a1edc3c987950f921eac04b8a7d119e2a2c3fa879b0fb629bc0bb4a8b844a08c2537c14114fa233c11281d50036208c53f87a5076629b6186834304de0a5446a482383f603cc16a834705b6235447482950efe0de21d9c1fb01e6202c45e82bf05aa0d1c46a829507660de23f2c3db05761f82115c8db03b601e406a825304aa051c0a187e509ce08ac46b44a590760ede254856c8457236c115801b0f4e1ea43d587910f261e543e787c91046025c04c83b707b6209441387a50f36202c45e883b057e0d1c252422b83f603cc5378825104e1e943cd880b117a1fd453682bf0456234c4678a7b11aa0ecc1708a7385420de2536c1fb01e60b541a388d507660de43e9c2a10c0708c4467456d89c223621d9c78911ce1b343b842bd87b60aee3d0882c85731a7c3b241db828201e406a804d03b629b415d82bd05720ecc2b6814711a21f4c3018a7d119e1fc611587f30fab1e9445e87708fa7234406a8a6d05720af403c804d14e515b61d980d503b629b415c82bd0576050403c804d11c62a2c46881490fa61f543eb87930f2a1e5c3e487ab0f72026400d805b0ada122c539862d14fa233c11587f30f4a211444d87f095231324547c779151b212445488c294e705dc3ed879b0fea29ca545c8e3028201e402988db0fca18b427388d70c7e190447088e70b8a189431386c307561dc445e87a50fe6209411583d9119e117400d87a70f2220dc23480f711aa2a261508a878f121d2222ec45d14f129c61df86268fcb236c0bb87e10f4220b427388d714de0f6c00d83b70da71eac22fc8a710450ece06a81db14da0ae415e814100f201340b586d30132117c46887e511b6122c5388a7f0f4a211444d83b300361ea43c987e70336170c39d4a8589da2a0e46b8a8187620f6a1d9c48b0ada0ecc2644a7f8fe629ce1158a7d119d29c624588d103b6050447181490faa1e543d5801b0ada29f4467822b0fe61fd43d2879b108a226c4138a710ca21fc626483ab0c4e16f439d47e591a2076c0a0804d0982016c3db87950f56006c53e88cf04561fd43cd882714e5117e06a81db14da0af415c86d3013205ac029814708bd158624484a888bf236c53682bb09ce235c22f801b0f4e1eac3c887950f9e208c1db83db104a209c3d2879b117a20ec53d84a581fa1dcc2c9850109c2129446c445f94de20943d288bd08be29ec0cd87e50f221f3c07e85610ee5117e53d845f0fe21e5c3e880fd08ba15841ef882514ef1e9445e87728d93122446c445f840a117c36446d382d6076c0a0804d0f8e1f243e687910f261e5c3d487b50fa61fa400d819b0da6233c53b88d114fb0a3c1364a778fde1f3c0b5805311b6139c46b8a7714f703dc53cc4e511bd29de07e820508c21b261ef88250f4a22f410286c913e129d617b87648da701e411587f30fea1e943cd8875104e1b4c02988db14e7139c538c8d714df0f6c21a83de8da7016c0a483b30b861b4c3054a6d812e0664535c7cd11121fa2534c22505b608b2533c8bf10e92996214801694c716fc2ee4a6185e6005a52fc4890e7528ce20f8a3294bb088c509c8bd0f4a284a52dc5fb0bf210ac356801694b317ec2fc842b0741295e22a8a4294ab06bc3454a538b821a3c3394a51829e194c3134a4f83ee2936373802294971b843454a498b821a4c3384a478b821a4c4f68671148b22bc440c8bf1101290e0fb80229483104c0d78006947f108451ec1c1002d28ee36289be947310842914a37917e1f6251ac29b00dd28ce21087629463067c1674a2f8b961cfa516c80510f7225c43d4a2b822a03c2514c2cd01de147a513c0ad0a3d2896227802294471e7c4374a2180a6096250fc14704ad287650b884494370ec44c34a198b9a1cfa50bc7a5107128562fe85f70cba04da509c7f3045d28462918a0f893a283624d8006941714fc00b4a0985e227d2503c2f105de005a502c6850d160734501c421002d2806205801693ff1b1430649fd8ba6104c34449fb8ba6175400349f9917e1ffa4fbc7a7115620da4fac6a70d4a005a4f9c2e1059927c618c877093df1a544f6c2dd0ea127ae1dc89e9881a0e324f3c7a9003527963ce88b493c70e041be868293c3125c24c800693bf055431349dd824a090a4edc0b7002d) (ReplayFast.packedGroup 6 0x2cc6580874911b218b4276817311ae23341ed83b115da238a597c295064a234c3c4835711ce29a458088cf11b229f411f8b2b119a05cc3208b2d89da235a595c1550266238c4708695165318bc5314af395e6233c1128b2784622c6653b87f2960f198c4734af3852a1dfc3a482f714fa08fc1bc811702fe070c10e86570271293e57988d48f9f235446880f30b1e03f43e787910f8e025c593878b149e23a45838b1114d2233a527ca4f119e089458c4a4f8f0a0cac196802305ee0a241bc823f04da070c08b8179027208740b086a908e6190c5278728964f235446882950f162bfc1b988cf05aa2c1c11a4b25899211043b74b2385ee0a241b94b19960e08c2585c4a500a6234400c8079009a2c2c1a1833f16312c860b688cc963f0bb41664b19861a2bfc46782350fea1e6c3ed816d119a2c4e14c826a96172c2c07b88df094a014c468801900f2035404a804d162623a458c8b11119e2c1c58ec2dd04692c6e0b988cc96332c6446f4b1585ba08d43f987f5162a1fda58cc78711ce025458b82d505b20d1c469809715260b443e48431032a1e4c3d4801b0d9e1dc40f188c5112e1fb258bc78711ce2c5c582481d8fbe0d243cf881c962f20e441d883d162b1e943cd879d117a206445a877106921bfc3a84b13809a1df45838b13119e08c411a822505aa1f5c4694b138efa2c4653e828f0e9213ac278862d11b2235c24384a910761e6c3ed882702e62c3e1ed88cd076205544714b0d873e005a585c4a5012a01e402988d101ee237c0268aff119e2c1c11a82d505ae2c2616688d2960f1fec3d08841160b13ac581c8d91603121c2544aff851e09aa57ec2d90ea52bee3fc817315f31e7c3ef4af78e761fcc45f889a95eb0ca4193849500462ba62c084110a492b9635a8016894b129418688db009a2b9446a8ae915e72344578c29504d52ba646a830d003201e406a809504a22ba44718319063e234c04b89f30f8e1f2446787910f2608c43e787ef0f521fcc3fa80fd00361e943cd8569117a1f6c5778aed119a05b40b982050c821172577c7890ede1b344734aed8ca62bae154874895d32354186809506320c7c46980970f8e1f243c887930f9e1ea407e801b0db615a44f988cf15cf08c43f987a5117a1dba572c0d506220c4c04b805b0f9222b43da4add8a9a1d8a3d9c8b311611e562e286450c451c0e51e87f2894b236c00c807901aa013425288d100b61ecc3da87b70f221e4c3ca87cf0fde1f243d580970e06026253dc29915bd1c0e56e88cd15ca238c53d88d501fa158c57388cf044a08c43f987f50f4a1e6c45e87db0ef205b40b9870303b20812573ca7d15aa057419680230862006c27088d90ac220e441d87a50f3622f43ed877903b205b2572c8cd00ee180427288df01ee158c46a8ae3119e089411887f30fea1e943cd88bd0fb61de40b686cb0dba0812571c29514fa2b540f981610002045c11f824305ea13840224ae1946e22f256ec29915ba238c56fc15504d92b7653d88d501fa158c56e88cf044a08c43f987a5117a1de4555c6db15552b7653e8ad502a20cb4011843100361b743bc88bd0f4a20e42b0856c95b71e1c3b886fb8d96239a252cacd119e1bec4668adb04ae1ce453d88d505421294316874909ce1e2446b864111cd12960b987db0f36129256dc7ff10061e943ce87d9118605b40b98a7b0c5a23543b882a10e061d243c488e695470a843a443b78e720eda37dcacd119e2a8c4718653054a1d2427284e109ce237c46c88d701ee23543c4877f11ce23a4231852f095a20e441d883d0f4a1e6c3ce88bd104e22d43b883df0df61d3a566c2230462095c55fc9f90fe52a8e27288df01ee23541548adb0e6e088c11388cf11a60b84566823f154604cc332866311c2235c55f88e695b7139446f82570ffe200c27087a50f3a236441c88c3095a164c3b94ad98f3621da56ac28904d52a9618888d48033013400c8aa500a62b5256bc6c30ee12b5646888cd02822b4e14c826c95a3104c2924aab8dba006a3fec7a30ff92a9655588db0032233404a804d0c5a050403b8acd11c6139c00688d7154a238431d88e709ca237c07b88d5159f0aa410c8190954b01dc273800d01e629ec46a82a9032208345524acd8c5a29ec46a82a90e921e2427388e70c6a235a565c2f9002d2b2645987f504612b1e145826c9557236c00c88cd02822aac332865d0cc6194c562c8d711c2239c47185bf157e29e2561c4a915831e844204abf88c62af61ef882715771e6c55cc86b0bbd2ade2ef8ab589522ace4378897107d2ac61188aaf90822ab643287fa955701dc53d88d50552139c00688d703220864473874909ca13843bf88df11b223a4231852f07be12b4554c827154f22cc41d4aa58b8a1d24313835f078e135c078802295471d2427284e70f12237c46b88e708c62a8636583df153f1dc451e8824953708c454cc5df14ff288c3fc4a3d917e22f23e9c133047d08ae1c9800683b714ac3a9416b91c2050e2df85de8033050403c80d5009a076c115862d02d6006402988d1028610c40a08a7d119e02543e988d3012e1f2413682710f260a5418687a911aa006c07b81df11be1dc445e87a50fe608d416a82dd11d21df43ebc76705a21d942a5842d14791f4e53e88cf14fe08943f987a510161f4c46a82d706220afa3e9ca7d119e)) (q (ReplayFast.packedGroup 6 0x1d9c3b182d505ee0bec17c868d119e005c11a86b309521fe4470873516b31e7c43785e096670c3407b8313010223443de8aff0f36233c2cac7f5107608c439c84a887672c1c3a483b305421652583c8270fb618b4599817307be23342318b068b2b088c46743d989ca237c27088d909ce235c5b188d516b22d94256883910761e943cd88bd104e1dcc2ae85950ac60f6446e83ab092a137a5b2c5270a5e23a43b382d505ee0b9c46788d3046a08943fb82c10f3a203a5acc0810f7a1e6c41d84ad0a4e14bc474876705aa0bdc5ac4b6381ee02043de87bf0f361e7441d881b095a0d2c293852f05aa1d9c4744b61861a0c4c13588d096bf14bc2564b5b8db61dba577c8db009a2bbc46a878b0efe1e2446f88e911ce138427388d911ae14bc23184ad10761e6c413885d07b216641d5855d0ac61f3c26f4b09844608c2577c8db009a139427084e711be236446b80f701021ef43df87c10f361e743cf883b10be20ac256852f0a5223a446e877b092a239c231859f07b215741d584de955705cc5aa8142953f02b41694a858d56005a541c2f70ecd204e2e388e48fc71e8c3f147dd91521f723f6ca3d10d11fa60f983368fcf08d43f287528f9f125446e424f8d561cca0b8c6af1689006600c824f00a623440268171061a2bfc46787cf15e223523f2c9e50fed1f3e186809505061ed416a82b516111e5e1398283050e233c4668a7d02aa1d24471862d0cca235c3cb83b1057b0af443e47cd8a5e07fe5778b00833b279441e4171809a035400c824f00a623445ad827300ee06740ff88d50f221e9443a88bd02e2233c14288cd0f931d24576862d0cca198c32e88e311ae239c47083b10f531b2c2df860a82e303540268a7d15fe050419587490c5a1e5c46687a911c619440b888d68f8f072c09c417181aa1dcc3e784c70fca05c23d4c8cd0282118441687a10fc21f3c0b847978c5a05040aa86650cba238c46b88e107621e4e2df860e8f2309cc03b88250e0a233c14288cd0e0f0d143a4470590d220943ec8a7d15fe050419587490c5a0d14466817108c2238c32886450c96235c47088e707be1c142f144618c0205840008117047e090c17a8a8500890d163168aed0cca2a0c47141ff84e60a0c14388cf119a29f40aa874911c618b4332866311ae239c1d886cb153e0f6a0cec19d03c723543c5877f0f12237c47488e70aca1dcc45e87a510b6167c2cd84630a5e235c27688d8833b2d6c1418287119e233453e8aff02aa238c0ce877315b6159446f419d82aa238c0a088cf04e622f446088c30f4a1e6c3ce881710b6203443c819d068a0d340f188e90efa1dec46f88e70aca07fc365859f08c21c1c00d860d0f521cdc2e18793057e1f9c0cd41e3917a1e9441c815511c6050458288c30f3a21e442488bd0f4a216c46f85650b3614bc29588d9013213b43e488d70f260ec43d481e2868b0b5416c823f11d204cc3bd88e111ce0b7e2df86cb0c5e18320cec8c30f3a21e442488bd0f4a216c40b88d3012e2a4c3e387c90f9a10c43c887930f2e204c41b87a90fd2006c36e819d069a07fc473878711be15942cf84670762078e264873515550676462879f0fda22f43d28869119e09cc16a834505be08fc0f18133033a23842e186930bc12d6e04087c10f3e1f7c3dd87a5117a2d6a5aec32504d52d6e3b987cf0ee215d42b786c301321f243c987a90036077c36e86cf0db205b447188e711ca233432585cd161f05543124ac594fa0a3c0a087490c5a2b140b98b0f11ad2c4653e814116212d663da88ce96af15943b947cf8ee61dc42ba856f03b21f3a5aac86b0fb52d4e22a873096a30efc3114b4f8ede2d3651e885a8f6b020411a83b70f79093e06a824f0492016c3da87930f92026446d801909ca138446f88d90a5212b441d879b10ba158c2cd4b4b83e6008a5a4c4ad08c62d0641e85a116371e7442f4aef90821d4c3d088b8949f12b450bca1711790c7e29488d884ab0edc40c424f91b6006406a88d1149e2354127824d04aa094418f8aee887310e43b74aef91aa02043de87c10f361e7c3fa87df10560ecc3168ac502e6235c46683df0cc6239c272846311bd2b16316866516350ede45987f4863f1e2c46f831f0632025c3e487930f52006c2b48aef117a1e943dd8080849f006406a83b7049e02043dd87a5117a2b12599c62d16660f7c59fc46311cd2b165a08a78876f2cfc00c83b704e609fc466874915da18b4332865d0cc62b1255ec4630b7e2af25a3c82710d722cc4354b458d62005a5a1c9f90fb12d063b987710ad2158c0ef87ce967f006459f47c390ca1f0a59fc78b0efe1e2446f88e911ce138446c852f095a20e441d883d0f4a1e6c3ce88bd10ba22d43b885a10dfa1d3a1dbc0810f761ef43d2879b0ffe20ec1db4aab9556184a527ca4f11b52cf6533885a96771b443094b398ffe2cde45f8816966b0b541a54b338c96198c47181471199293e468827d0032293c0404b0b8ee6110c3b84af38a4e147a527c7bd0f3620ec3dd87a50ffe293c18983b7876e095a527c0d504aa1efc3ce881b0f761e9445e84e511be0d3c3b9877103aa110c2b187cf803602643d484a5915a1f2200cc0d5009a01e400c84a500a62c2c46a88d101e61f3c46f8a4f061a0cac19288d30aca0a5457988e90ee622f43d287d90fe6209441c8869165e) (ReplayFast.packedGroup 6 0x1a4c470483b8392005a411c3130ee120562de81410c491e7e153874886831734311407980f20d043cf47cd954e12b23cfc01911961e7c3e6480b828209b23cfc62d09de13d427984e911b2235c46f88db0f3e2c023e6c2730e9116563bf88d4868301e42ca801911960d0446a878b0efe1e2446f88e911ce202c41188da8f3721bc3a743418032232c40588db09de13d42798a6d11b2235c46f883b0f3621743e688e90ef6239c23188150aca0d042cf47cd85ba1f32437ca3d115d165655c88ce82d718b432d865102d501e62ca8019119601e4467880b11b62b343a4862d09ea13cc53688d711be1e7e41d883f0f361e7c413886f162e0f7a566c29b11a2088c11887fb0f422104536c4ef1605202e00c84e911951f9e34a88e68b2b01e4467804d10162b342ca88df0f161df43c388d511d2239c5b08b148b2b0064465859511aa1dfc3c48a6c8b2b01e44678019119613bc27a88d911ae2c042ca87e710821e6c47487a110ba1dec3fd88e7046a118c40a8565067e167a590c7a5117a2c6a566c079119e0064465829b05560ab43a188d111aa233411182310fe61e9444d88bd160a0c4c2618acd0ee21cec0a081470d8616f431288e29637159458247e785ba14bc3f34b178fae2cfa588c8bf10d12c1e29488dc960b0c4c3b94ae38aca2d5c424ca8d09911fd6454884880f3202c3fa88d51572006446582a70e92013427784f509e6236446b88df00f22d8a56dca1d09912b1645f884495731fd446a880b0032232c3c5877f0f12237c536c8e911ce208e2b2882290b32c04416ca170edd208e27784f511b2235c580852f08c620f458d859880f320ec41f879b0f3e2c1c03c88d08feb202c00c88cb009a1fd440ac4ef09e6236446f88139602285c5ab480b8032232c27488da8feb0c341898aff11a11f7e10081768fb3299c43447d78c5a192c32b816b82d6238a191c01b06461eb444488148f9311b421743b385fe0bf41d947b18762182a3ccc5c70e7d1e5e01d80ad006110e621b843887671abc00b434785c208fa1a2c85903c7006c3cc87b080f31f7c4158ac480330ecc02988d1009a0064139807903c61e5c46a8347119e0a144668749068a2bb4316865d104e238c47087918f3616fc55c4347809a0ecc02988d1003209cc03c81e30f2e23543c887a5117a1f2446f84f111ae13ac46c8aff0e9218b41868b0110761e6c41383468f932bbc57f470785b60b020f1c27303c6233c14188d50f161dfc3c48b5d11be23a447388d30aca089416d87cd046623643fa84ed0f36235c42e84c788c6167a0f1caff14fa0c340f18141061a0a1c466815511c6131c46f84eb11b22b6c382ca171601131e18684c711d21dec4738b5707b222f446b87a509da20e458144c7861a15945ab88bd11861e943ce88251072216c43c8b010b36236429584ed11ba235c24783b10e7e0f6c2de86311676204c47044618fda1dba0b6c875117e209200cc04d0766014c468801902da1f5c46a829516ba234c3ec808108c2233c14a8b5d11a608943a4862d04621fcc3fa87fb0f4a1e6c3d0880b0fb6209c4208b310e0e0504466826f02ee0c3441182c088c30ecc02988d1009a00640b687d711aa0a543a4862d00ee2b5453e8705061a0cac0a087a510ea1f2446681730fc21e84416846111c6194426388d68fb31ef43e0879b0f3e1fd43ef882b158a29b23ebc7d901ee237c27588d91622233c580883f10821e7c3d0886f0ff608d411882d505ba0b5c39b88e911a61f5c3b2876701761a3421680170bc21ad447047d981021eec3de87c10f4a1e6c3cf885110761f7c4158ac5119e1ed459782d511d21d9c29384ad11b213ac29d88df11ba122c2af8506898f1f643f087a50f4222f441683478ee6131c1ed416d91a22b8c46f878b0efa1e1c46a88e911ce2c1459088cf15fe29f4147830d028213ac46c8b1716020b541a3883b107e08fc3cd879f0fb621bc0b68b2b11992c8616e8235162a1fd418683430f361f6c1358271053205045904b0581021ef43cd883b16092cbe16e87b495c723443a28b4901ee23543bf8b5d11d2234c57188cf15aa29f4186814116ae22f43d287d90fe620e44348b2e969302043dd87a5117a09ac577c30d16ad2b8e11282db14d21fcc3d2880b05822af6186826a94f702b429243b391b601341d9807915de29ec46a84e711ae139446f82730e9218b457188cf050a233457686630cba2af44714ae384e61d243168a7b11aa139c46b84e111b2139446f8077169212b441d879b104e0f7c23188e70cc6192c4668ae304fe23425a4c5270a5e2a0c4744a7b89ce235c27288df04e609f414388d1119a29ec3a488e30c5a198c32e8abd91ce2af44704b47968e0f7a577c4e509c2139c46f88d911ae2d2446a827d05062bbc46888cf16cb0c3457f4b498efe1e245a44aef89ca237c27088d909ce235c3a0827304fa0a0c14388d1119e233453e8a7b15de238a5a4c8e911ce14bc5a44b41968212b2599c83b11662172577c3d911ce1dec474852f095a20e441d883d0f4a1e6c3ce88bd10ba22d43b885a10ea61d3c361845b05aa1a343968aa182f208fa1ecc4630c6a2a821d9c8db0032013457784e509c2139c46f88d911ae0f6418683b3166623521d9cb63107621043cd87a10ff60ecc468829516ba2bfc53688d296c712b4293852f11d2))) (q (q (ReplayFast.packedGroup 6 0x33f667e860a9a0b13c400681929a0719743a44c3188520ea243acc3110e934061bb8371017e043a67fc48b132933f639a84cc99f71c2c67cc75119ef1ecc4484cf5873a17da679c2d3059602e45024a858d3e1a1235cc6ad15091ade35b80150d7133c60178b1099df05541344ced8c7a2fd2675c22706320b02674c9f10ee2339e188894099cb056c1384ce38026004435d4c57891e14ec3b38ba3166f14740e680b91466005a19ac05318ae2f02199c335003a0cca422c27d01ee2fdc1a58b371089338619085770ee5337e61989f097c717445f14c818e6e32043b84cdd8c2221e643c88a911861dc266dc3c9088e11543964cd98662295a66bc54f0a9a005a66ac5490a96005a1b3c36706ae09a2669c013002a0c02668c0ef066d333e23186c50c6a1a443844ccd848608fc061804499970cb4030826a9993259c16c897a998f109c23d4bad8b7e2eb2662c27b1987089c18782569983198c5f3489d913a1cea65fc62d0bc532f632b88e09553128c55483da997712242514cb98cae17fa65bc0b9002d32d642084a299670894111893e94bf297c2ed8a23114132c6212872e995b32b45314caf8a3e14841c4841697ff16fc2e089ce978f02e42914b55978e2ffc5fb48ab96aa05ca3d3c8ab0f4d32b653f822c99570df420b4ca989da2612653c60b0fb2176a652c0c302e1328e39d8bff0991015e00d80570f5a22243dc4ca189462acc2ef4c9f8446288264ec6930e9d326e31785da993322e45608bb690db22a443685da992f1a5464acbb10e9d20f6454883c992718ec648c74f191f27942ee4c8d915221b2645ca0f0e7d1efe45487be990332044624c898d021492643c5bf0c66177a414c8a91051321645a880304b1320e01d8240901320844044c8190f6182a5efc00300562f7a63fc68105a531f62e2873e98f7000c1e2806d09bd31162df8c4498d71a544598c6a98f300ac1664c778992182c63ac87b109531ce31787a918161dca638cc0b0edd31be361868298db19143124c6b91621d3a634c2dd0ea5319e44b889498cb0ec4631c46307ad2ab62e281330c9217ea420c841155a08ba630c3110ee1317e3478c5098bb1b2c1d88c5b90921dba62cc05304fa2fdc1898c57980a096262ac001000a127a629c225045d31462e085dc8f571eac00d4c4f8c8617da626c6c30e5d312e5a6859a90c721944314c498d221d3a623c003015a2f7a3cec79d0fee08ba522ca450ce5185e1cc85f70c2e0e32622c6950bb5310e07b8bf7187a166a620c2db0ea530fe0268030987b2b1442d4a378e7605cc51b889a98771b2c3b74c3994ce22ba61bc753186b22ec3fe822c98671c2445ec8bd186322fc4474c2f8dea1a0a616c86f0ea530ae437876e9853166c3a98c278f662172612c6c51847170c3054c21844608b23d0c7a110c5307e01d82449623300439f47ff96221ffa60ec67f05a5306e361876e98331a342ed46d38da6006a60bc0f70b3530560a3860c9827118c2cc4ad9828e1cec3068ad9113930461898b05181f095c606c8c3100722a44014c0b91863026454887895332a641164c07975e231a3d0cbd10f422262602c84d10ca201a045c091011600c2601c04b0061300600080030bad2ffe42388b311392ff624383b117f72b6c5db4bf9840205d25fbc05309951e9641c80530f4a21142654bf197e208ba5fac2010e152fce08d873e97e32b143f94bef8d8e1dba5f6c49d015d2fae2e0868f08c31b1c23085dc97d31fb42ee4be7854a1d225f2c15b0c552f8e0ad862697c314d43b344c781ee131a5efc4170a49207e464834b0f471e8c40f4bdd8da2182a5edc5650edd1d5e243852f094e06743ab4bd981ee0a1c0404bd7844e09624f2c9e510d92f56147823e97a7118c3844bd188c61c3a5e7c6d10c192f3634987509797192c3bd8748979301fc3ff88bf0f752f1e113873a978b0b5411f4bc387560fe427b4bc180a613325dfc05304b505b60b683d6977b088c12c4bbb85ae0d2a5dcc55d0b752ede24384a6976b2ad42ed4bb3876213225d8c8b9175f2b042534bad8bb62acc2514ae9892a2ba25d5c01b0dbe1ebc42b888a975329fc2ee4ba786221dd2182c37d083a0e9a181c30500220c0a5d2c11704ca090a5d1c48f0a3d2b763c18ba115961abc56e4ba18ece1d942a78170973f1d4c45787a5117a27c2127c477049d2e760aa819095970bec5654b9b884e108c2fb4b9982b2189a5cbc6e902b218925cac29104d12e4e5c985490d661d8a5c9cae50ec61d942a58aca972328cc20a4b03878e2c0a5c7c42d002e152c35f4b8d88520e825c5c497078a2e1c31184df0dd21b9c5c4c06b00452e1e00283c5170b188c5c1c6270dd2057a5c0c9bd09ca269a5bfcb7d130e13944c14b7d89ce13c44d24b7b88520e9a5b4cb6916f6244431e898896f7190431d891a96f31ba43984b77934e18bc4d44b6996d2272a5b8cb6d0d661ad45b84b758b8a17ea5b9cb6d0d621abc5b8ca0b002e2dbe17d876696db1d8c3b282f914152dae142808096d3263c31f892096cf2d8c4c5863f12392d8e31886331221282e2a08a0a96c31144222873096930bdc1204b45877a188a526c6e914992cfe0a08172966303042168b44965f083c3984b2b8e662c5e0f58728962b072c00b482b912e20aa581c6e70c452b361d5862a95730c645ab4a6d91ca) (ReplayFast.packedGroup 6 0x6e4708e1d1c26006c46d4e3b9baa1dbc5f789470da226b414a8e211351006e00d88dc9c7337543b78bef12921b444dc8295136a388632587489117089c712401b891638e400d88ce906b0134135401b919a006c2458b570da7230c3fa8e1e80370894245801b07ff22844268e1e803723a4112848b1c420edc429801b0a0e0ad4119401b8a4e2e4c2e085bf0916006c264884b10560ffc3b382d518a60a1427788f287ff03e414a874909da38dc31689cf131a192c63189d4803717045c985bf0916006c70f40f98632377c71b895080370c6c18e884d158a231c42d876f08821b4c00d81e30f5a222c41a87d10dbe0ffc23185090b3e0ad407c828518a538862458e208da70c6c3b784410da60ed271cc9c5123224cc58c822512ea38dc4e085c110ca328c4608bef138638e46ea894a9c730a543a484ed130e0ec432589be9c6f1edc2a7854d1c6b27d456587649c67214441c84a6915308044544e31844a2192717c8c30ac320f42b04e2d894a025a715c0cf012d38a614d87489c3b387446c47b78ec61d9c17d89f48f571edc3d54e1d9c3a2372713cdd51c4b21944604e1d9c26387446d4e238d1a1d8a70ec4891c3a38864238e1f80f2132a70ecaa70ac1386e4cb89950abe264a70cc8fd11f614a470bc5990b3610e470ac7ad0fa203e258cc31116322e4a252c4a513cd2e4e16b8b929c2738444d8856f134938462b185651345383e1138256834306843434e0d861e0b641a44e0b921e18f44be4e09835e33ca703c3ed07e21cb2702c04105ea0902701c053099d38064a88693129937fe071810e9bfb0e7c2fe4dfb83e207d40914df982b218aa6fbc1af1ae21a126facd710d0537ce010844f0d1622fc0d84df18c9a188a6f7c453089e0e326f6c9051202333c47a4deb81da01ca6f4c8f11baa23ba6f3c449090137964d288fd17ee252a6f1c45307a12f3e2e18bce9bc3270429589b69baf339c6eb4ddf86220c644a04ce78ee637546734ddd9baa254c5f789509bb703a40574dd997fe1a4c2ed4dd792ae2c1449f4dc19b82275434989ca9bab0c643b94dd388ae1bd46e8c01d0b15161e2ea873e8b0b161c00f85849b9f12446e6c5d30e7d372e076806e9b93173c3114a3b947627026e3c73f023608fa6e2cdc3121609f44754dc3850e09ec4774dc18d221a544e44dbf937a14ac4d94dbd94d224926ddc8fb00a625226dcc4930e7d36de034826a9b6b08740e38db383761a12656c001195936c6620874f0d2a24d23f2c2db0d2a29a43f287509b5f004c05744c5898a096a6d6c683117e1b02456c1191159367e317891c995b00ec63dc2430482072409c4b93844a0a041164b8b861e09ec1a44b8788260e3245fc68303821a2a459c0f7050e0d42456c1bd026d22a6113830f04f6051c12b88a796720d22387c59d112a1c3a452c6331959228e2e78b8a913f1e145c9489d8b9e2e1a444c49718f51ea631787a890af07946cf401b90ae006a419c85710651eb644487ac8f6f229c3db4831915a20c244dc8a9113d2196459889c90a722cc429480d91662032428c8bf1135208645f88509023208440847c590421f12426c86510991cee452873a9143228c39d489f913e1cea44dc89b0e751ebe450873a80371ebc00d47ad8f5a006a52ac5d514a936ae2e08a5e94bb09e452e4a998c7e2a62649c6951925185e2e78616994f16fc6534bad8c622eb25efc49d17bd311631a8c44988f12746234b738f062dca6bcc5c71af12cee2e18b3a9b5319745754da78526332a6d2c63314c52e5e2e88b96973317445cc4a4b8b9a292a528c5d114a134ee0de8d3a9a7f1dfc69f4da385420d1a68ac29d1a2932ae20e8caa9b43049409781b29b3f06ec10f4d9d81ee0a0c1a54d9b818e156c6ccc0150615365e208851c9b2b00340c88193022e059a598cb3106f1364e45e87709b23115c22487309b1f1cac22587329b1b10442e686eb0d05362e5fb88f6912f2d342cf4887912e221a6c4c1410756189a6c3c1310325361651e8bee9b0719f429147f791521fda6c0c48b1091220e45988829aff02d41b94d7d8aca355a6bdc39d0bfd35e63508683083a17da6bbc0bb059935d607482cc9ae711dc2dd4b318eca2cc43b34d718d361a7400b4d6f834e0b2a6b6c3c708b11e9e3d3801a9ad707040d94c238762308a0efc1e103be095a6b4c3210ad61dca6b3c119059535962b7848b0991358e39a85da814f029c0034d618d221d426afc52b132935762dc87329ab71cac21387309867118c6198bda912b225444b88609ab3038c1bb4d578446014c13c825b180a133a6aac82b07b9354e3d988469aa3030400b4d4f8e1221b44494cf999f21c226a6cbef1a9721bc6244c0385ca300a6a4c8b51a8f22a43fb82329a8b04241ba4d438b7e26626a0c73917ed34fe17387649a7b1a3c4ce4049804e02dc0244d3b823204f269cc11d059534de2e385cb1a6b06cc1654d338d860eac3114d31917a1c2a697c52b0e9d34b602988f69a5730d43a84d298282062a693ca8d17ed3496437875091630b5445988b10ea1348e0de82ca9a43108435e4d1f8da21dba4fbc46713ee006a68ec1af0595346e22b80229a330e4c2fb4d178d22267268ac133068d344e0fd81410321344608b813c9a1f04740b34d0d892a1cfa685c7bb00fd342606e80b5021d341e08280ab01e1)) (q (ReplayFast.packedGroup 6 0x1a1276dcd9d0692080476a4ed78e561cbc325866108f611142928687090a2ffc4284ecf919a1b0c76b8ebd11861dcc1888ed9002615043b380b91db63b3c4bb4edb8ece0b5462987f3158a1fe451188cd1d7a230c3b983110d1a089445289791db625c424384c910a20eac2de8cbf0c453b6e3468495166e148c2c08edb1c16178a76dc6990c96105c26b8dc89db305c44fa8ae69d7b32343fb8c5305aa0b5c75e87669daf1d9416a8c530fe628f4552877294d71b1c4d5419b8d9625e204cc09914d6066a76ac90509d226b2769c6570e553b3e34f86a912f62fbc4be4ecd9d8a2dc45b989f51d7f272c36389c895cf25ec363897c80b72b9c2ae856b0ad21594739877113e20c3418d8ecf00b63afc14a8b6d1d923b3202dc22515161fcc3fd87c316da3b144fa805b166e121424a88510f7317044d5405b8ec2282c0e3837106ea3b44079807b0f5a1ee402d4ed185560a544774ecf954a1dc2766cb71166e12544d34ecb96e23b0a764c76106e2071c5054ec782822f3a762c54116dd2b9e1128ae69d8723fc27489a69d83176431e8b7316d213d44824ebf96e2253275ec68d0a82282c4fa81710d6a25ec4be89770b8218f42ee4ebb8cae1d2275ccc67107d3ade3ce8d9c9d6b17540d286849d67121c2654eb180a623aa756c48711353aa62e386a30bf93a962e286430bf1315e00d88e9044a315c4898ea50aba15944c98495166e14fc5058eb11d5226645b886b512de0b5c756879d8f3a206a758c2851d553aa6752855d0aca264c24a8b371416150429f8ea91036224c4618ead0d1a07344fa8171038e26744cf86c70ee227c4676830d128a25bc757c29506e13ab63b282d5159625bc1888d9d1d5713a447b4b378ece1d8c59b851e9d5332343fb8c5317260b544b787650ece2dcc3468541133e27d431e8ea798a22672752c2251d4a26645b8896f06220b5c1408a130ee53a9658c896f16e6267c31e8beb133a38d63db853f0a8238d2751c9f50ec9315e1588bc78a761d9c3b181cd091e315c5e3869f0d66005c05c80c30a4612fc750c44f19553a4674d82c0978f14ec3b38763039a123c62b8bc70186005c5198523004e376a5e3c1cd091e14ec25f84ed08560e8c00b837d178d006e00d88ce9cfb051c6084aaf8dc2188a00dce7d155e265c4d884891232006c7488a8b1d3f2b0c3fd4e9d8d8e27c274dc81111913a4614284e911f938e64df86cb13852abe73e801b119a23a47488e97155d386636589f0955f08943b983111c3226544b98e39136e13a43db88fb0a4e0a141188aaf095938663b9831106360c7411288d9091214a42748e991c9e386274cc28515632ac42534e978ac62372748ce9111b93a5660989049d2725dc32289789d23230c41e8e73050a13a447b8e8f89123962739ce7311853a363b287670a9e27d2102c7ef04093a2e3478e8988c61b1c3844e8781ee01fa742c2d7045d3a0e2fd85f7039604da740cb9b08f539fe100834880c7018c1354e7d89c2006a73dc20111652e4634f8b911cf3335c3b14e77828e2f3a73ace71118539ce1128e718fee08c272bc96d052a250a721c9d508c626325c8c6b50b8e1d940e481bf0bfa1a14344839908a22e4207cc6450cae390c23189d08037006c07c8e5711d139ae43185989caf395c46d4e3b8ee638ec18889709ccb1b2c5a78c129caf384c72b8e691c2639ac73288de9cd726544db84871cd639be4618e6d907a12a2735c7731c720c444b94e698b8e1a7c3b187650bee10a4733c0c70aa539962458e131cca211c4268aa7118e1dcc6ea83111cce052472c89449ccf39644b74e658916387a731c15f1cc3001408b8a589caf196c32286571cae26544c289b9136a397e2438c5c9cbb2a343b74e578cb6191432b848b1cae270c4df8e5b98ba261a72bc48b0cae395c70f8847109a2a9c463876f0d96267c72cc529094d395e24586450cae266c72189d10a5239566098e4f90be20f425340f98036384c07c89bb138a24f44d7848b1c9e39544aa8dd511861fd45fb84ef120d39560a4897f09de0c4416b89071ca72d5c6ce8e518f462322727c6570c8a196c4ec89d31c9b31744c840f981f2233a6f2c3b118ed03e6709822501f224644d889a50916379458c89749c97195c2fc4de59c6e270471f89bf0c8a0524277894b1baa2a346f24e4984020a041a44e438c8a196c4c540f99c2603e446d4ca984ee287a07cc22501f2245c654897306220a0416b8a1316ad32a671b89b71c72230c40187f51812390c39a8ca9136a19143a484ef04e60a544a48dbb1c8f0c6412c4ca9922e1b44723860b0c7232a2723c3b11951390e71f84cb136a19143a484ef052a36ea07cc0f9119938fe2e186d110ca2b76460876e81f303e4188828105ae2d5c46183ff8fee314a07cc3ff0b7a03e42e18e3f0c8a1d2427784ed1c861aa456e85f707320e7c25b876b159607241578137022e2f8c3128e4588aa0f22721c6690916390c264884d118e2fbc6ee829512f9390e24583ab0f2a1b0c369876e9c832fdc4a94e3f87fe170c47140f981f2390435486570bee12dc3b140f989161b4c3b9876f01f21b0c3658e3f0c8a1e543a483ab052a13b4264896d109619042318d5487ff122c11283fe9c83275471b897c9c7f25e471b89ce95bb1aa432b85f90b8a2b744bc4e3d8d5217da70ec5c50bed) (q (ReplayFast.packedGroup 6 0x8fc1218fb98186005a7d9c41f002d2abe2e68aae83af1a5431786cb194e18bc34a8fb103ad1196147826883af1b2c7dc876f087e3ecc3b881d701b618bc2df86950e121e9c41b85db144622dc3a7859108c93ee631786951f6f07744614fb387621b2c31786951f661c2423188df1f6b139446d4fb38c5e1a547d8c89303bb323453141d78d9618bc34a81dd03ae0b7c43a870a9f5f0b6c2968cb49f5b0a7c1a34fab81ca01b27d4c5cf1f4f17440034fa582aa0a640c74f098f123c224ffc5c313fd3e8e2f885f3085d15c62b88b5a9f431b843124c4f873e313a753c68d0d323a9a7cfc56f134d3e7610b83749f3712242834f99842e1cba7cbcf951199316e2b789148d9b1b341d68c5a9f2b08947b084f311963e4e1428ef69f231f544574f8f916a3e3664685e28cdb203c461866c9f17089477bc07904623bdc4654f898f8a213a336c2bf0cda1dc27c3c8af10421412408c81111753e1656088a09f070a0c1174f81890e244a7bfc1cd060115e631e8c5e868b0d142bc4f7d93e223427bdcc090fea3daa7bbc78b1eed2dbe3b78bef0d96273a44fc89f0a962dba7bbc7b70a963dda7bcc2b30ee11b3e51187ae86370c6c367877095cb1acc5724f778f6e3a8c7bac2f919a93dce36387709ee3170c4324f6f8d1e176a793c5c51e4d0ffe1ff881a9edb1a343b44f6b87623da6305873509913d9e1438f1e9ecb230c7b1c83d176d3d8600d88ce9ebf20a41ef4f5d850e03dc1a74f5b828e383a7acc37d1eaf10741d14f559e5612fa78cc3111e313c361d883d6954b3d4c1eb401b8036237a07dc7ad01f51e763d98800803723343ce801b154935262fc85fd0cb60e823dac2db0f692c9e142822e954b0b6c1128d491882138e29788d880371e7416d82250036164c2b28aa51e1a138c61a8b2689c70a042714f0d850a3c32787c48d091e384a6a3c2db1a912a9618884e112e1164e16d8225154a1ed43b9401b8f3a006c2c98f0e8f6b351c4614593850a0894738828505b6164c3da4ef39c2a166a545cc41184e166200dc01b0f3a2a2c7888ef29ea72b144124ef3867a1e244738ef30ede1b343b9831b063a0b6c42f88b50ea21bf470a859e95170a1454587fb0f860062791c2831e453d461d58c728f3b233400d879d11d13d3e24384c89e9b118c365870896a319445a8479d844a1dfc3bd88e711aa0c4416b828104021e741a44f4b876e314a724c31105ae39227a4c3110ee51f463e8851c9e8f1a5c2fb4f458bfa3d0e45686889e83127439f4f3988c63ce279fc3111e7b0b5c6ce4f3b90a6142279cc64107bd2b360a08acc9e6f03a401847d181d2148a3d6c7ad0fa13cd620980069e67013403e4f3187f61a0a797c15704d13cb64d5834113513cae05b802700853ca6406881889c723cc27189709e4f191c5a84f258d3e1da2791c2251d993c860ca86848037006c46749e7863a0c6c4f34e47844e391a78fc3111e353c7620d847a9e370b6478cc0f70695357e2978d5e9e2f14ac2b18c411e2b21bc3b94f138fee29a2738ce7118813c4677988c29e1f15947834f0d844a2c9c738ce7111692c9e1128b271882164c2b282db0f6a3c1a00dc01b11993c1645c88630b35006e00d8f0511b20a147814f0b93ca1d42784c65702913c1e27084ef11f13c1654587fb0f863c1400cc01900f93c1646c8f0389de232a780c8f71dff13a44c94ef78ff61f0c03e401b80363bdc46f4efd90f61eba77dc5bf15313be632d84f6964b15d45924ef78a5e310477ac8b51de71fdc778c2251ddf0b6c1194eed916a3bae41e8b5e997f15a465f401b8036233a774c5c112713b9e0b887649dcb24ec36589369dc724e4363893a9dc3149c16a87669dbf1d9c3b286b514153b762b28eb28037006c46f4edb8b8a171c76bc9bf0da22702769c9c30d8e270200dc01b11d1165e3fd87c315821fe44158a230f562dac2cb83de9d9f171c2fc4c578b8a1e541e28a58952b04740d8405b8b022a5200dcc5700b6006a766c2d71d6d3b2e2e08ec990a23b0e43485dc9d83125474c8eaf89be16040114e99878e008a739c2c11c77025428f47ab8c7e128c39a85de80b309640ef87ab00b132fe21c859880b70894466805b05020a1446a8ec51d3232fc2b28b731d5e2db265fc225119a3a641428b6d1d9a39cc4348871147a2b045808ec516e627d465f86c71c7613a44824ebd90ba304a74ccec5050a09cc5b68e990aba15947658e7310d228f43b8830d13ea32fc2e08851090a3b2459b4e998ede230c41e8c8d050a2db47398b011d9539ce3468ec10bc532fe73989aa80b7233402d8ebd197e15742b2876d16da089474c876705aa314c3f98a9d058202542908a3315953a662938ecd0bb21a347628b731d5e3a6411887350ff2288c2ee863d16d2139c4d64eaf93ea3b5436389ab13ea39ce2748902997f2db47668b6d0d1a39cc757876705aa314c3fc8b7314461edc6ee8cbf02913abe5b68e7316e61d843b9830d1d8a282c4fa81c71d5e377275ec8cd00b60894767855d0aca1db47618ebd101e206c769876705aa314c16087fb012a2b0428f8485092a25c41a58593094d3b4e2a08ed905ae05c476d4ec385621b0c11287650ec60b54669854118a60c043f983b7038a06fc54e88190582025476e8ed31dae25dc6ce8ec29dbb1b0c76d897d0d8e1b2c4bd89790b9a) (ReplayFast.packedGroup 6 0x45c60268afea2df0ce408e82d2a2db126c39f516b84fa0b74111902b22c115de3ee817680a301442bb84caa2d30a446774b25958a28f45924a27893a289a8b3c6410fbf0a1c3ef516585b21d428b1c045048910de21b84430e1145861898a20a2bf104c28e515d83621a2a4efc64913bd0d461008350a2b70dfc39f51598c6a170c6f25157848600946665155870e0f2a37fc68d0dfe1da416a8348a2a702b416851518122012a8a7c2dd045d453634a8c90a2971a4464a514990f623145ed5147890e37928a2c2d50469450e27a84ed00954506582913f81ee312a89ec381074d44ee31d8f6ea27318d45e95137815a148a89acccf0a5e44ce44891318f6631226a7c4631a9d44be2978c90a25b0e041d1512b870242d2894c2271df9449e4328801144144962458e2520f1448e69c815ea24300b439f511f8282189a88ec68d0e59446e35083970d0611541c65119864a446405b89f2a2330a24120511785b224fa86fc64921bd2ea631f8ba917254456331911385321d22888c2ed0595443e3478670898b1ce42624f5793c63d5a886c93f1cee259a885c8c90f460d22834c26d20d209aa884c0c5171a441e0018044a20b06bc34450fd848608fc06190fca20708fc880c2e905d6005a87fc5cb048608fc2fc85fb018610ac87ec1cd002d3da65338ac51ed143ee15282a7001543e627b800b07f143de0fb833b003e1bca87ac5cb0bf943ce21680c7002d43c6876854b19aa05c4877c2ef0ec943b63b3876305e205c2875c9f505fe1d9a7e1cc8d0fee3f0c2ef50e98c9e439e0a98624a1cb1e2487183730202005a871c789042e0dc2870c5c90b96001a86fc64f0d81436e31290db0c45437632686e1155e189486dc3bb02b6001a86cc03b008202c27f8c48f1fe22e8a86bcb33176d435624990d38922001a868c02d1b9540b6111902ca19f088c13a8256a19b09a413690cb81d601ba864c029008d431e0618042a18b24ac49d892f0c6a0ec463b90c38d8a24e2860cf5b04ae09640a38053120142fe4848937124a24ec49488a9124d3d6e4d48f5b12b942f61f88b8ca177090c0148ccca17306343a38188a16f031c05d82cea16b10ac1d150b38ade1dba858c77f1c6d42be20e8414a15b071410f50ab817202ba854c1bd0361429e17b80c10ecd429605e8374a147030408750a1817602c284fc241048a0a9409c509d890e316284dc5650b312ee608685ba80f7132c5dc807aa1330a441928ceea12f014c03d50958b9a1bb480a509381ca01ba848c56f17dd423e38a85ba956b18fc55a8e9ea11b149c634508b8c662a02844c2d7044a2292827d04f02c1421e0f38376a09f07d482750838916420a74fce9f0e6e177a405c04d101542160a0818ea10715bc26550818d861a1283fc52f208241f639c84a6a0f7013455e50798ade1dca83bc48b0abe132a83ac52f176d41ce3bf87489f4b194c7d250718a3a034e22b868281a303440698772a0df07a410f506d803a01ba835cc75099941a60f981608fc32dac3e187e0916316f430682cb116221da833c1f502c1419610082dd19f5418e3d98818a0c33014266505f900220144038aa710561f0c4268bb707be01fc759852708b62ee60798bb8a0bb14b43a9505b891214b425350598402415e231870ca0ab14bc6204b358f462cd2829c1ad05a5414640c87b318d1413e0f68684a09b06b4345504b83ee0ce2509c2dd044609d450950498a5a15bc78a8c68a08f0b741a4504583660b422bac575075a13225ddc275061e2eea821c5c31141410616e852f045e1fdc45a8c68a07f07c416947a589122edc2b787a49fab051c7ea503d828e40ee1d88d569d3f18fc74f50398d8e294a81bc15f0c5540d6190825901b21dca027c321009e0962819c48f097d40c62b187730a0e40be1868095059940b62df8ca2a0572afc11750299012096a7d7c4891f5d409e1d88bc0a04b18f436750238d8a40862e18ad8a03f07ac10e501d8d861dda366c5750d99406e10681f8a033157c609501782a20cac1375015835a1a12809c31304ad404655384a2989b03bc07482ce82eb16fc0a38e0f100220144358af9105621ec2ed817507be183434681fb08b631322cbc5970461403e0c7819303ce087a74fc5df04621cd474f500d8d9633ea805c7410b752e2e1008b8aa01321345e05007876230925f8c48717e22fda7e2c63d04023f1440d8348a00b121c5d98c3d1825400e5a68c12a00303dc5db8fff9666166a7fec6250c563fee32883c89ff321444574ff7890e28765fb8a1d094d3fd6079859a9fe7170c63b4ff1889e148a7f7c5651bad3fb635186a1002d3fae153803f807e09027f4c01300221afa7f3c4cd1fcb31d43074fe3828e014c1d886391782212c4278af90f8a20240ba807f068609727f0c2fd05fe005a532c7650ec60bf417f8a649fbf1d943b185f9018e20ea7eec8090e753f6e5e3853b0ece1d8c17782f10856005a7eccaa709512106243884109512aae3198aaa9faf1b0c3954fd590ee18327e9c0bb05a13f4616681bf05a53f3e16c88a89f9b0b3416881ef1ad53f2e09985f89f930b741408fc4990b0c4c1118c8513d93f1e31e85c10d8e176c62fcced10d62242367c5c10d9e317a7e2cc8d0fee17747e1c73704593f065d388bd19d93efe1478a7d04d20094198806e9f7b04cc7ddc6a30d42))))) (q (q (q (ReplayFast.packedGroup 6 0x4c1e2b78de4a60b02c400b80e705de4c0e0d182caa6031b8c3728022a5ff0b4416590a181ce428297ec2cb059a069c97dc0a5002d193632686e7077a18a297cd07913754bde29e8539002d4bd6245855f17654bce0e4813ca5e3004c02252ef9fc21d94976c1cb04894bae3498c90a5d31cf4215842d097d4b9e0998fcb0bf64b9621590fca5c70c4c4be52e19296051c4df52df83924b760638306a5b707340e58246a5b3418c8b252d7807a0a7c12052d58a5e3272969c65107f213d400552d185e20bbc16280171416102c290508f8e26423a8fec26d0c4e47f431252cf8266090a966ccf70e114b2e05d9224a59300940364d7581de35d2963c313063225fc6d1896aa58b09dc961c6330b7e2a6a552c1f502bd151e55284cc8a87150c2a38016a583000453e828f004a31ea95fc777181646428cec6cb233a0b7a95ec5390a454aee1898776a573159462c52b78d121a0c0f881b0a56b01c407852b38d061a1c2ea92b183de06c2957c53f0a823f8475150eba1d61d8a956c0c504814aae3bf8e34a55321ec46286cb17b54a9e2b28c5ca54b051c31c860ea5470ec48fb92a198ea133a79bc73d01da3cda94fc44d0706105294ec40b002e14dc04f851ea537194c3124a718caa29c294cc06904e14a5e0938dfaa52b000c037522581ca4892949c69112714a36077928ca523190c312528f8a5a1d3a946c0e70a3d4a2e05282d0a5131b4449c52878b8619c2942c1fb03214a0e10b8378a50303ac018527f8d1a116c394527d82b2008a8cac7310e56116c34691950b31061e0c3800aa4f70c64113825ea4f3121c64b527780ba001a93acc2b0e9d49ce7b08926a4e31d3c4378b04a4df075c49d526d8e5606ec10d526b8b5a04246b8872ea4d313d487c52678d1a2eb2932cd6310b9498e8a6892aa4c3139c895525f98c221bc8b2525d916a32342f0525b829e063a92cc067015200c292bc15d0c49495643288c10ef1494e6158c9ca4a31e2c499524f8da2329a926c57d0045492e8b2924990de3d22923c6d1230d491614a8268a4873fec312524180a63f9a91fc41108260f2291ec3b1247718c46535239890e2eb291bc927044e249291ac41f082d48ce2af8598a463121c917cff90e9d48b613a8281121548ae292851d017602ba914c0110ab5489e4b4869512c5489601580aea44724a449288ed124e488613e830f1e35318e31d8c62a43f18c4317898e988b24ec49b8c451255486e2df921aa43b24dc4df897920fe2402861c93b218624da90dc60b0c6618bc49052199abe265c29689b087cf0f8c1f3842ea42f111420d847ea42b0c14292851d017610a42ad4c259dfa3092909c0f724233ffc253520f82a209a2743c2831d0d4836061830aa4170a64904c2d3023a05820b6c16d0c15481e243862f0762118c5528bb2a40b09d4111805301ee2f24510407b8446121c0298279144220044038aa70f862134253852700f540ae8158a20a4071a343418dc0a403262c8a689d0a3ff31a445a87f723c147f60758a56a3f7410447551f9801206428b0c1f50045456682088f8a25f01840114c918c623242811c63720453e560b48f949fdf18c48974597850a165a7e3c68f1f8d3ebe19e8fee803708a400d4dd98ba63eba64fc27d22c12fc61118bf098af191462b46f18cd23762377c279193d155637780210de115462a880130aa932462df8c909a9f18ec6a74fc585023f128a6c63b22993a7e31f8e9e8b2f18fc2cb4fe384f63f8a7cbc2291f2d446e36291589f5f100488d4f27844a3eba642c27519092fc613c8bf098af3c9c62b510f8b82443a844c281211141061419040989f1aac6274df388ae37ca5eec5c317b9185e2488616a3ef18d4803513b8b8244ea86ec5cd21b947d63688770a1d31ba48744df98ba237e2882c5d52209405e1489016952b07b454a512b889a45fa2f5c5eb225542a608c90a89f5700ac7d54b45968a008a849c02b212547ce4d08edd135d47c63e28842a3df0b9c3b351ed861a1dc28f5c3191c1d47a6000812d1999479e3df87dd00fe202c0b951e58a5e3d928f1c2dd23c309d461051df82be189a8eec56507620f5c7b48824a3b71dfc3b151d9969a426a8ebc5630a5616628eacaa7176d474e1438176a3a3045c31351cf8aca2fba8e6c4cf23972a345ab4afb95f608c28e4cccd22ae000483451c7800602ba8e2cc0717b5470e32b8a889d13190474451c198aa1cfa8dfc2db1a5546f613c822ea3770b645c551b994ba2c128dbc2a3048546d616d8750a3670c4c86751b1898a2fda8d7d02910fd44be2df912ea35b046409c51ab85da1da28d4c1af0d09358e553886b1ac5469e0a6826897af0c3c5eb51a58002045c6664d639ac6128a8d1c22304b54536297914ca34300141e44b4384b62d0c0b9519f8006010a8cecc0b0eed466e6168770a33314bc3a751978e8a09aa2bbc63f050e03dc10084630b3e15dc42f5195984e1d3a8c9c565090e14bc2648d530e9d46462df860ca31f04fc091507f850641fa8c6c5290b35462e3498c50a313045c09c5187862616fc319814710f218328c2c8c30fea3aca6c9c6c71b2633b28c1c52b0f364602688c1931a2206428c0c563160945fe1c183caa2fb126439f517b8d321d8a8bcc7f511862c6a8bbc565144230147015175891615bc5d94cfd876233f28b9c6450e91) (ReplayFast.packedGroup 6 0x461aa1bc7730ee24fd436593f6a86b07dc0f78684a857493c1f8942aa8671e34397543194ee21a2a17c7a3264150ae00283a50742172c2f9841d285650b607780e70a4150ae0118b4b03de048a927c3f1249d50a67b0896312ca075c4b453cd816e02ba927d3cd2852493aa13c62d0cae1974a135429891e28baa13cf6112b225744b2896712c225a41d892a917b9509649b892f126624ec95493dca49f007c92793cd000a00041d18013015e3fc2383c2250e0d508e8fb8875199d4f7649b892f127247dc49553cd800a4f742e585f3279a100c6a454218b861832a0fc9bf12ca25e449b8f3d120150764b4897d1276270c7918904a837267c24389aca83326742e1899aa5c34b8448c54179602267a9e6d3dd0be6172c9278021003e0014000833b066e4f346a482950026005405785210aba16042be84570d0606d4091814123b6196c32e86570c5a4f84a0b823f1ec225644ae896512ce503488d5417a7d20c3416a93e10ee6230c460883d0f6650542548d61090e26aaa0ac99d18e2266aa09ca6128230a2411f540d92ba121c4ad53cd8be6172c01080051b1a191c0ad83a1024600540da53c3a79a2662927d3c3091e28bc9e1924f000a19841d1841d091e14742c0855d220a5032a07c8c30ee550363258661061a18b4a05c773118650266468c09280a501e9e985dea80b27244d389c71312500e1d88bdca7ff272436889c6a787493c00286610cae0e92927d3c3091e28bc9e1848f27c63fc4162876927fe15742c0844f0afa44141f8862d249e4fa298fc2a5263d4fa64c893e913b1493e9e98dc1249e2dbc4618c8d1812176c4e489a7138e47dc4c45401854a08fa927cdc113a227544e589ad27be493a9ffd3c3091e001428e840307e20e8a9fec9cd13a6248c4aa893d258b088c96253fb828e4afa9fcc9af0aca27129e7d3cf134d4fde4df856513514fd64d6856513854f8e2e8873ea78700149ee85cb0cb60e849e1841d0b0215f4882873f090a4f8c9f9c7410ec54fc65e78611131a4fbe1d889aaa7db25e44df89a9123a273c48091cf27d7394499053e38aba196c322862d27ca4f8c4c893e9935e275c4e289d327cf4aa48fb53e59fe626b29f1c30d27961b4c3b94ff393a227549ef86d11fe54f864e88c7113a937b66f68902a7bf27441d8898ea7bb00149edc3f107494f664e48c71138d4f5e4ec89af13ae27344e2868f0bb64f563f691cea7a72ffc4e485c3138d4f46882855508b14f0e9e885f30b9600141d093c3083a441429085550592186409153d18b9634329e7c56513794f3629789bca79726944c989ad13564f26297914aa78f088c12b53c59286254c4a8894f199e252a9e1c5f30b9600141d0841d0846148422c82c9079a186c09153c193da1d3c4b793bf8a5e25d29dec2f1002d4eee1f6842307414ee62168682a76f1a1434d8d712517440494553b581d6039416953b383e60ce29d8c0e5005601d29d7c9d30a5a26d29d6c3b1090e0f5c15d88a0a757004c00a8308a7530a040b9515f8936457a9d3c133053a091a36ac1450daa1832612c5c318494e961958376a7470bf43588764a363211c40091b0a743123c7f88cab0a454e7e29d848f1dbe1d8c34f8ae50172030c7f88523195612fa9cecbb7094612244d1533f802e298499f525b824a496a9cdc49900ce137a9ccc5c50c924e5e0938a58a72b17143248624a72707cc0af5391860a0fe2989c5c526254e3e348906498bf15e43478c5ea71b008c0ae9298a7170b6c8da938990220b029c3c1211ad54e167918900a707255c793897ea7030f14003537fa2c2189a4efc5c513bd4df6196832b1d310a461488adea6f70c941664f339e6609c29bcc0691f514dde0f4872ea6eb0fec2824a4388ae03bc521537380d2126426f53718dda1bac011536f8dd2008a9b6c7310e52071c10d536b88264ada9b4c28b19dd4d9e1008cfaa6cb0a2c56f536382ba3a6426f440188021164211838c9edb149c7b6536195fa0b042938e3aa6bf0b6478d88190f66076a9aec0c500894d6e0c8818f0386087a9acc28b241d4d5e2e78006a6ab33340229353802204e29a8c1c304394d3e22383c8a69b04b41214fa38486090463d8fa314c14d2e09a90fd0bf94a762bf929ca6931b94107872c8b3b2d3c2ce5347890e328a9a2c1e704394d0e216877f26860dd4060801703820b2a9a1c42d038e35dc00b4d5185520dc41b982131aa14d063438683024206c2149c29316b94cfe01e824094c30bd4530533ba676147a99ec48f17464cee28e80a514014ce639e868b117e2a5299bc49d000d4cd63cf933389ea199a6b7c2ef1add4cc6866932f829a001a1d9cba107664cb63b287630a9a3f82995c5291c9e48ca994c1bf03694c9e3289072a64b049c2fd4c718da231c45e75323891a236a990c2011eb94c7e092823ea63b1d9c1d98762a6372e4c2df8af69c8b18947228626856f230c460888311360adc33941ab8356008a98bc12905fa09126fec62b0c4a191c1e444b5896a0bf417f8dfc896b091498b84b515ca1da298cc2d101ce02c298bc04104894c5617282e3002d4c4e3238b4489671cf42fe839f09664c465038768a61f1d9c3b182f115c92a1639e8a849bfb1cf400b8ae51bf94c3639e8a550d0a28240e684210d8143c63c090f0a61717045e6869314894c261d8856f1309)) (q (ReplayFast.packedGroup 6 0x25644b2895d11e2051c2b2903aaa03142c34184570de953fe5ed895c902353744088c4096e31dfc5b854fd9302265c609899ea9f714dc00b54a3a9ea528c3a754f99342121c4d754f792b63e5c49654f1a9e22672a7acc411276312449c54f3848a08fc1468044a9e347d44cd4d97818a031c122405b80b612dc6cb524f803e493aa77c28b048553b667b8ccea9d7257402988f0a7bb4f7449d54e993ae26444d789d323ee27626cbcd970be6179c02d84291a91539e0918006a9cb0a3412154e393420b644b754299ec250a44b554e18aca49d2a6fcdb9000d204640882bea9bb0b6c16c8928a9b700c400354d992c62bf44bb4d9780b612dc6cb537783ee4ddaa6ac129000d3e663c48f98a8a732b4003524f80420cea454c96b12aa25fc4e989d91152248a7abc01f01ce32ac2924d9780b610a4521c3f10751016e927805b1b2e3d5c2f3943514860e64a2994d929a5534679282ef05e20b0c00b841d0d11290e7ab865b29a2365c02d94bb148551ae88082449eaf51aca298d9729a23d5ca61805b249e0e44a6a54d9a986001aa6acf5914853d5e6cb805b03ee53547ab54d792a625f4509893aa9a7289c00354d1a49e016c6cb94cf944e457c003546ba8d6365a521ca431eaf1a0c343873d0592148a6cbd4cf28a6016c7ab85e7286a493c1cc94d1286a365c00354cf80b63d5c2f39435249e533c07794d19be6008aa67c05b1eae179c927915f0cb652626cbc49d1b2e008aa66c0e7000e127428f5499a976533c1d04f57a99a493c02d94d328a65264a6880030046115c1f88f56a9a3493c02d94d328a6123ca6883918722001aa68cf590a4602bc0098011225a4ada7abcf5729a20e8aa6ac3f11eb1533602d81f7299a0fc47ab54d3860a50b4a668023141e14746f98457227a534600a92b2a99f005495b54cd83ee068495954cb873251bc9d054c9a2da001aa63cc0b23e95316513940b0a39530e011844f226f127489b544f89c2513aa56d41b090e52b2a60c9d712aa274c73b8922a97f1d4c297899d1ac2267aa2ed4bf28ba24baa5fccb31f2e259ca06893f12ca24348118968a8bb24ec4938925127224b4484945d126d4e2e112938a9f57137c2748faaa21b2594886890ca97b120c22c54bb883a0df41d054b992ca1b2c4b454b7a44a14827adc9471eb62452a5ac9c3137e27044a5946d1231016e9278a0f00b652ce2f3873ea96325ac7cb893ca95f25747cb892ea95b1a444d554ab9e46241aa54c0370061529e8ab826ca94b302c5ee40198032232aa51c9670d2225a2a50d40d12ae257449f895912ca24347f188f0a54726744c989451302266c47b92a3133d527e4b8896d12f247dc4be549d844a0b5c1605487a90e522e7b0896aa90f511c7cb895b12ce25644b28969226a2582a23c93b126e24ac4998939226a24b27d1c12f2801016e7d1805b249e4e840569446a9071b443bc547d891e1cfaa23c48f288d502e1be800680b74fcc7d19453290e522c02d833b28fa13aca29805b29060cea02dc4eb29321574a29830d0c5a016c1f8949d0ca6502aa4ed43f2939525ea4b8006a93b1dcc46188c52937323463385e31312272448d89bd1d12272aa4cc48f07e25222a4bc02520d14a269448936a92b275c4aa893d135e274c48386d10dde30343bc4ca78762329aa49c28918f552460128006a9173e8c186862d291615741f884e10c96502aa47cf7b118552361428a68a917123c33094899eb21472a43cfa328a60cdca3e84eb2905521601d8006a9070084a40c4e10b1551fe0348006a89b51347a4547d9f46123c0108cab0a3951ee1bd83c8a8f300ac037547793ae51d636889d2a8e726244a689c9138e269c95188fe85470a8c120413b8276073a81bc653206d51c6507852328df02b4003546d828e27fa7d1cfa328d70c149278a0f0a4602b4a23c00727af0e0439f4fa3860a50b492794471f46476c19b4fa3860a50b41f7862d06760cdca358daf279a008c507851d0b0215f414a86610ca219949eb8fa3285151ae1828a10a8d3283c28e54679ec2256a9ebc9cd13ae17049eb546587624d1aa30c0b92449511e9279446a79b009c9e65447860a283c291801d288d517611384872045511e1f88dae9edf3dbc4e654459b821d427b7c9d71ede27626d7c3a50752000c6d743ef87de108c1d4542b80260054183524fa49e50aca298023288e5184a22945ca8c3172c2f99442a8bb511c927942b28a6008c9d082c50ed2123c655851d0aba0294197832703d207bc0fb830d27c651749e9862d28c2198ca3289cd13ae27643b9868f17d151966e087731186230464687b30bb61d44a31c97705ba24d2a30c773287a230c6469406a8bb4f8c002945d28be4c7c333839b002e04a40e7545f8cc21cbc21183a2a8bb1d0c6e3545b8fda462aa23d24f2856514c01181ef1696511c2e585f3024551664c889d713a626bc4ec890725462552a2bc6c50d2233ea81ec9d11242263c4a98905207a26b2951c0532545515626b83c8a8a703bc0738ba2a88f51141f89446a8a308044bb544f89d6162aa26ce511ecd512e07b9449a3ce230aa23c01d2856001400083a3002602bc9d0543f9b8250fc4e654458baa50d2a21c1f3288306a4091543f93ae1a3c4ec543d9236271c4e4894d23ea50ee6058e76a87326744a2896f1332267c4cd89130d8e) (q (ReplayFast.packedGroup 6 0x2594962893ea75754dca1e41b19e1a016ca0a96050362194432586530746004c00a961327561d0427787472c2e0dc41b9821d003a043ab0bd6171ec256dc4b1890d12d6489c4938957127e0b741898fc4ac2f005402d82690c2a186454a86852c2b3d84ada95b712c624347e38956ac27194c24784bb0e8e4f8c63d56119d122722ad5d5ab00dd58367e389c083635814a0a848f1e1a583433095191eb2004c00a842909c2147429187d11bb6162c0008cf100421b8c0d8560f918630248864dd180423742afac2272be95836b029415091e3c341f88f590746004c00a842909c2147429187d11ba6376c2c580012ace33c20d8c1b10d0d582e4e989cd13b2248c4bf89552c131b2c8c3560783ae258ab02c4eb2829580e7cb8934a9330574134542785b62102a0acf0d27b5476e4a6831928793c36a138f0d0e824e7a786d4270cb6197432286570be6179c02d862d1a922e34a5d8013002a476ca4c87630ed21df416a83011a1a1cfc24294151e1a25844b28969221a4aa44ae4f0daa4233a446188c90f460f5c4e8891d12f22e2c4a743d790523024a5a83d717ba2f3c78693df13593c3660488291e1a57ac0a383b11229505657f8465244a0504290855d2a425054737876eac0330e462455ff9f2e24ec49b890911da24940a386cb04fe0c6460789f0abfb0c4c66e55fb9ec240eaafcc277045d57de4848c15124957d613f9176a84f57d4a134c2faade41c461755f5891e52caaf9c587000d509e32d86450cae17cc2f3805b1a922e34a4c8423002a004c32d94bb171a17cc2f395f3284e196ca5d865d0cae17cc2f382a104864f3424e80450e8202341bb821d03ca079c0918a0eabe7004ca1595f3284f1cfc32b86450aaa196c32e8495093a509c1e6951b28ba1d043a395a72a8157ceaee8245093a4f32af8c91d12f22e4c49b55ef851e090c39f811b18f557b62c39484a07b40f449d55eb931a51b448855e992f20c3c4a755e7890e3282af2d5731335578eabf89aeabc3276429789c2aae755cc4e955df853609aaaeec245047e0a9c0225249a4922bf2aedcafd10de3182aecc6cb18c133160a38cc4abaf1d4ca6e892718d2255aaead4dd2b26249aae9c7530e9e3324348896915fa25f2ae8c4950af61472ae7cf4903361dbaae6cc61125154f6a608c0b2a79572e60589f0aa6326fc4b0953112e957264b389d7138225ec48f8f671205571e4ac831112d957164eb89ab138241d44ce55c38ee654bc36895aeab831a4466f55bfa36a24daadec6910e1555266ee954912cd56ee24e959aab7330cc4b055b792d23e5c49d55b592ce3e5c49c55b38056001a949d29312750aee15d8898ab6325ac4b0852f12b556be4b2831112f156ae07695aaab5b2f6c4b055ab81ca1482ad3c57f2b4e1482ad4d56b0edd55265f78968a9ff552463094ff12c1569e06e85baa0e3104483853ef83564fba069c41101a556962b2895c8337066c4be5571851608faa4cd4bb0742526434186892ade004c0009571003e1bd2a73c4110afa14729f7c68522c2539a1ebc9cf131a390c9f783d6ab4726fc3d88986ab4326a45fb8900ab3f26ac5fb8902ab3b408c475559b8046561c003559991ee244c73d896eab2f265c58089a4ab2b2574abf8c40ab270b744ab4f0d9286252c4a384631e1935fe05c8d7eab2321ec952558f87624a92ac6c2c1061e2352ac5c95d128e25c41878f5aab13250c5d9894e9e1b250c786894eab0f055c13855859336264c5d98980aaf755ec4ad5583938227fc4df55819bf6283a852c0c3214955fe4d2852f132555f6ab78022aaf70b6c4965575aaea2512abcc70b28a3514448d5577804637e40035575861e25baab9c52f137d55c605781ab08ae1482ab7c68303e21a22ab6c96313e22532ab5d5690d96254c6ea8968aad325946ea894eaacf1a1cab2c0210361558e4d78b011341558600e86f4aabf25a4620893aa8f302a40034297804605441348271052e51e2aaec12f047d556e4a681d712a555660eb897caaaf08341b85555a36a24caaa9c4871d9155462288caaa49b15fc926554f92ae0c4c49f554d9d360afaaa5c5d503561a120d2c5d5034a1a2275ac09f01523ad400b554992e22f6c4ba55478072001a9e6c51d279a148a75aceb5000d55164d789d31766264291bccb3246d550e4d589c12a5e2d5aaa0c269000e055c011553f863225129e6c0e9279954ee4b5831912a954e6a9c83192a7554f64b589d313ae255436889f0aa7754ec4b15539aa722532a9dd18b12cd54e64a88e0118a154de4b1831112ed54d67ac83a308521472a99c96b062225faa98c6d118c154be4b3831112f554b629d8b7aaa5734241ba5529861e25daa93d4d90ea632746645525a44624ca02dc05b27af126c9eb5523aa421dc46059522aa43548436586c7139d548e3b888c518ce1c344e8898f135a308c4ea552193a21b444ea551f982625b2a8ec2a10481546e2be845894f729ec00355198cae19841d1551783de07a40e75417a82e26b2822c32f2089346e1c0837d09361a24a1a89e3059214940778d1aaa2b069c344551388b2008aa88c9ab0aca2702a87c3391eaf03bc7ab47b98f72269aa86c5d529b5542e011930108221a1aa84c9af127a25543778906aa0f50d40d395058d0a1a2420886f4aa0725443488952a077258449f890d124e) (ReplayFast.packedGroup 6 0x10a4b4f8a42ad5315944c956a79fc253ca048cfe101215a966cb855a9f3b14dc2da85b31f3a005aa10c915135226ac4a3814728415a8e2888fd0ad43265c2318980ad3f17cc2f3967900b610a48b68d48ad3b4fd481e569ba2025772b4cc913028e2512b4bc93918d225eab4ac4732a355a4e0978242ad232474b1690c0ad1f16fc3d8568daa2a144c7e8568b8d2625dab44c56513555a1e32b866107515a161478240a7c324844e88953028e4f82b08c91b131258444de5683a62a0b3ab40c913133a266462f896ea1af435c60952a198460ec4950567f931a27044e79005133959f64ac896112b640144b2567b8efe2db2b3cc4b700b559de1ba874306dd59d64ac89111316250c662896cace727144b0924912e93f267e488b4ace3068c169566f92c244d44ad566d853656aab35c78b0e8e35fab34c96b1322274c4d789c512aa26841d88565044e4d1ab2cd6591279599e3c395a6accb33b44915663808a31eab2ad43f2caa2762b27d3d32c9d59862c085830045597e3789404acbb115c379565b8afe008ab2cc9911342248c4e689c50b2e241aa4fd49f12f5595e4a5852f128959564eb8991139a58e44e25653933e26b44a98bf11209594617082a12c8d593e6468c092c9b176ca02564ba87e230c4608c8d0f66178c4e689cb139224d4b138976ac9307141655647859607941b854b3931a247c4d58939133a121c55a5475a87a5024461876f20e252cca3a563f991a1f5a9ebc9d7132226844e9963f135d016e9eb805aac8b1dbc3689070ac8721ec76356418b82323c5e6563f8da2451ab1eca3d2b852efe4a28bbf11ed54a6a948962ab87570c3b7563b8d1e58e62e086c71a9d58de49c897b13823a1c4815631a2020b2aabec77320e22fbc971551992ee2c144a654b3a5121b444e982dd12f151d6b0e9474a8bf121c5d952fb8a5e49d2838c97b160a25427b7c49b0fa241c4abe43f1935a267cb1589531fee24121ebc2231d91016e1eb805b29660fc4a9a405ba7e6016a28cc9a71396501495489bc8363273c4c689ab13822754a9092a90f61016e0d883d725f6146416a963127c61574316805b29664f4ca908f6f0edd513e4e7961d138d3dbe46188c1191a1ecca228f6e9d2725444d58bf11205016e28c805b03623a4c1eb92fb05aa58c47508523014a1f442ae862d0cae1984331864b2a320e9400a830b0f12513c22b858128be0d8c39f811f04d24ff4a0488b511861d443b793ff26071a4c47252fb8a320f5c0d8805b2c6e531498192faac6f58c4165963582421cfab18cea128e14fbe9708c708a330f5c0d885192c62289c28e851f267602ac0e48411000e17549f7563180b606c4b18947100b606c41eb8c7f0e7d14660d8805b1a3a534c02d81b11a3a51c428c82ccac63441428c944098ff146463f5625858e1a22b0dd5210edd4bee28e851f083a4beaafec951062625eaa0bc0ab05a52d0e13b8053168534c65f786c71a614fb622984570c5549f62e8927d22c54f6e0d1812287af0f5c24793daa7a3088c4a985791215452ea908c2a87af123c24e81b10cb652eca9693f307ad30e64e8962d27d90f5e39e848f0be63524211801500261254b19865b079a52ec32e865703623a4c02d862d07ae4cda522c22320450f5e2aa8495091e121461c93e927965484afe924122960f5c05582cd0a420b4c16a855d032a29149f25241931a275495389c087af490416a8485091e12549f495fd2a421cf48a583d70aba145c9f282d3032a29121ebd3d12c4a458c1eb8141116a31c46b093f4a4831cf41668d390a2e4f448b14c39892a123c242873d2c0a546c01191632c3606a40a08d3905a60b5418585170f1616ec0858c39125624dc49c892f11da24941d885c3248130e661c899d1356247c4a882772c6130e661c82232c6a228444d8ac1116a505c6b09562ac6b088ca0c85c3123a26a413b8840948b1a445228d60a29750642e189d12296274ab19c6450ca20e92b18c223108158be1119024a5c74b8c4a9562d92f20c4c4a753cba79626bab15d5e1133d58a64418672ac4f0b746b056218e7a5882b12c52127a202acb0d547393aa25ec1a8891ea88306bc1694e938362016c7499441085212f497b8d23a202348ca3554419d26123c0d894b307e212ec3a38f5904861cfc89b811b000d50f64a68977062650f285ed47313953eb69f180069e1b1744092814f22c53a4e85e83f1074a19140d8805b1e1a0fc41d285e71a1a44dc1d080130be63eb42ec91ab2c4a13dc32b865d0e8e5774a2082430e7e0b540418aff1d2558961f883a50be606c402d8f0d226e588e3a384f3199902461228091047d5886011814b22c5587e46f852f1339587637889e51799586e011815722c5586628b82d2ac2f26a448a89711356491c4a356139336244c4b7899d248e2512b02c0ab0afe1482749c485092a4fa49e593e92a423a4c9708bdb10de52faafec9d11336273c8a5d5732295510689b952c9d2718b4a909441187257f43b892e3258e0c4c6b08e93116a30244ff55fd9186230460487b329d22f3c6b089d09873253c4a9895513fe30e46b0544192f626344e789ab12a20ec4afe5163a882008a7d6c2e11f5a458aa96d105000d502e341956f0de93c3620e8305220217cc16582cd28d602b44ed81a3281506c678681b12a5a4fcaa0ac963121a)))) (q (q (ReplayFast.packedGroup 6 0x32de0e48cb683a70c3c510409986920d2c0e980cd013160162538944b00724d42df8936b003282c3af812f2ae15b8622a84512dc15ffea7d929d0a392f7e0158bdf0a4a107c28f57fda452147abfdc1311d515f762e397dd0d093ef614e8fbcaff304b400357f7882222fabfac4111b59489ea6c874f0ea6489c34a82d912f9091e14e8125048d5fce4e889c72bca1a543a757f1a8365f5c4a953b988164ee2bf7c013085a2fb2bf6c9a1176e26babf5c3b12fd3331451692a4ad931274b6457e78b8e5af2bf2c99b2ae65d22bf1c0b9060d5f8620f8524afbf256cb4c8e0f12895f7685485fcafb735c4b5e57d985b21ecc4069165057e1a3479057d7844e2192beac993134a4b544d757d3af962622b5bc50d2d6d5f460018416af9f48a4b5757cdac3e275abdfc97f138a25544d797bf120d5f2e4e3899928be269abe4c981130624ac2439778af8f25944ae8959281a2ecabe2c99b13265a3c4c057c3844e0b02be0d5272b624f0cb0f869322ca25bc96a8974af7f03dc84b57bd9c12001abddd4dd0ea13dbe2e984131edd5ee65349524af6f1cfc644c73d015a32248a956cf80225b3aba3c9912dca5d1abdac59b2f5d2e1e24d8b86af6726bcaf1897115fa2572bd8c9a5135e257478d8970af5f25d457e8960af5b069cbd089fd000d5eae29d848f0ece1d8c1768fe108561084bd4d3cd2065207e40f91f4af4f27d42a097a594121d9abd1c48715b95e860d39152af3f282c3ad821306e1343e0f68d0e95bb38c456e579d839207140c4579b8816281abccc31105ae08948405797892a4cc26c1c0a51b064a2aad2c29d05ee55745055531ab4a54c2bcac403080e0f42151c769054600f44fa52afa55e43aabc9d1ed04d15e460eb89c2af1f36dc8d38006a663126c24e9330af1b06bc09155d993b225fcaec896aaf1702f405f8240af1323c447995d912095e1e47888f315fa241abc2c99f03ae2682bc1c9ad03ae26ba78ec72f1e3a1a1abc0c69b2e815dfe09c811b02325cf2bbec78117c15b1e29280c52d8d5d0e390974302e12b2611182771cee2b2443b577b83de0b32bbcc22510a135ce171931529f635cabbbc4032eee10ba935c2110dca49aa5f6c51d17da1482bbbc71108b15dd643f977390120972bb8c53b174245ec3b18171194a02e4bb7d3a120655db62438944aed71ac417c876a834335c437281a0aed34c541938374aecf000402257659316347c4c6576385de5d860d382d0aebf2574112892eaebb25841128932aeb7260c2b28986ae9f5d3c0035759924e3d244945757864a4bf698a92fcaeab0544011519188ee4642418c83107f95cd634e9734aea70ba4aae575192720b6c4b3574f8baa5af4ba78022a6d700142e9936aae9f1b94aa5574d890a147aba5c5d3082622faba4c96515fa25e2ba3c95915fa25b2ba2c0a529f65bb4ba1c0bf0b755d062059104ae7f031400b5281ad924a04011573da516102c344573b8ba6104cb5e90152cf15ce60528524a5174a2c00b57378e7a143ca8a572388ee5c8ab9ac2e9042a069c09781ceae670a1c78c57319fa25b9ab97c495015a5b2457482d32e5b160c0d680229c131754704572ba20a34742059314a67b4bdc99e5729a2024bf29ded2fd1ade4ef2b93cfe10ed15c960f28686a3231a6c02d9722970f174c5c34145828a1b748c857238d36102cb90c533085d5c7e205842ea35b06f48d6571d8aca2462b8dc86b23155c6606e9717816a0432b65c8830f663274b658a48ae2b013403f56c5809a09b215bc8c1056e5b12b89c9d1179e2752b88ca9704d55c3e4b286d112cd5c3601d9032ae175c2c09a8a0b1e495c2e0e4869f0b8e04b47f0840b256d5c265058768ae0f27544e08e430e115736ae68926ae0b25a44f88952ae07007c2bf8caeae030fec33856ff910e2312b7ed5c318c254c4b7dc56512e14d9e16c93669f7b04cc2e38fbd0bf95be602f8006a92f17f412185c90b96525a7ddc5f11f755bde01e8246886f10dc21f889318122f72a82d04f2dee055ca8243e987d2137a7aad6e725ee3d52b67c48f00825b3a840c80f11860afc3b8819521015bde08e904e93cf125439f85c90b9617a4a4b8242906320c44f356f5892a5ae439f45ef8bde016ab79c2db173d5bc6100900caddf4c549bd56ed8a4219f416856eb8ee61dbc97186cb2c59333e6338cceadd34bdc7f856e7a5ee2e8ab72d6df13215b8e1d88bb30c1e121cb4c56e1871a001ab6fc9810a5e261ab6ec2231256563c484568d8b8e0724a83968d1e495b6e1778a0aadb3051c73b8223145a404aa88ca3d14ee4fdc8fa9510adaf46ac09a8a0aadab126c209838d0d061154a0556d3a20a06bc09184110d0a07d437a56d18f361dc2b67d2f7097d5abe05696af144d5b3624d851f0a3a02942038016ad97149c1fd851cad9302b45138fd1059a149497b94fb018e5b1e20f855a93d727ac00356c58f663582b61c2e31a724f6a1fac3f50b750a7e14f933ead8342dc2ad50158dca4052a7dc53329f55afe89584dead7b10443718682ad7714e4a3556b9a6e64382b5bcfd125ed08163d38204ad6b1b4463b56b3881a008a914c01524515ac648c89c11cee252ab57c525083e4404b56c2cd05a25aae0f781b2ad3f072418542bb85760f7aa4dc8b5293622dab3cc49b004602ac2924a438506210202dd67900b6) (ReplayFast.packedGroup 6 0x18b424384f3304a209c484890f044a290a261c6f10cae32f42df866109ca198c3169413098624fc4ae890d12b650344ac81470762183c7ec88768987195c33186f1197a198427294131de216fc31684c31302260cb3a8943090e5f5c40044c38b7e130c48a8971128e331455d8800b0db21344505863876216fcc31817511a1618e47997e911dd504e147984f09e6422e24e849b30c64722778c8d30b7e198427291910cc6195c316941321165f2449587f31de13e162438f849687244c4a29699125a2d0c47b508b8b7e198c279908b122a23e4497822505b661ae1428a98a11716fc33188d9090e209c48482251f0b3e145804827a1166174413582591da0894c3454138b7e1e1ca0984f3304a23d448889811306250c0298487044e051c7ee927ab04b130c48a894702ea23e2261c5bf076260947c08487128a54fc952887f10f6202446284c31ba960962df8ab7122660944a2586990a2619e43485dea8270a84c27941309e6127424d9863a19a614e08b8006ad7b25dc9e79248997b198c33098532dc63d843308cbd30a65b8c32b86f10cc65af4af39865309e1214c31586592da5b7cbad9248b0c7237cc30d8610622236c571c3b115c561864b789710a5e60cab5ec661197a614cb7186f12d7a579ab71c95d12b625644b095b13065579e33088d730c2198c2df985f0c5a617442396e32bc6579ac30d85d10ed617e48c89a5132e252c1d8848730495b8e2b296e2abcf16fc46d95e711b1617643587d6b0b72ae4c2ccc0b25493e067c08914ad7b0a8433186570cc2613c27b873d093a126c6d383cd30b2104437196bd0e421162c2cca972a81614e32b86f10cc61984c29874730aa614624a8587309e614489585250a3a02ec914830730af04e411f584f851e613ac29c6570de2198c330985330ab3d844695853892a0a842c3984f30a244ac292851d017648a46b8813926d6001c0138242b0a312542c3921509be3eac5c392cb0a3e5244205855b018e0902c27c5872bde1cfc83485d329211bc63a086f0b09b03dc0405845915e28f4bc9d5430da253faa52c989294a0ec44d354a593925294bc946f191c61bc44744fb58f625c6c43b46f191ca198446b86d10c5a198432b86631f6a1bc4c2293d309c26134ad64ca7994e2692c26c6d11ec25c6cc2588772d1e5082ad6c95d0f6221ec46295acb0975c6c43b88c1179e47d40a0830d08c961164e484e1279e50146058d1e8de33ed432b862d0de2271c4df89cf1336274c34992d513cb279462846f18cae3ed49e9862d0de261144eb89cd2a6647d4c24c8c3191a177ac23c4e92391611632b97c12c7e22d2bc9c9c92a6e47d2378cfb50cae4f4c33186610c5a1bc44b589d713422644a3b979327f2610e8a389aeaf2726444e689232f2625540ba984189d2241abc9c9cd052a177c4348a3d14ce5e4a378c6570de22382bc9d793179d1bc631686570cc63ed4c2086f111c905d618c827f02e91bc634986f1144622dc8cc88deb083256c4ce8999122660bc7b082a12e3621dc4608e77179e2514bc9c1412f2560fe46c9539131a2624b6f98312eb6494aa9cd3d32a72269c9ff93cf228d54e6a9c89ab13825f34c19c56517f954e634986d12c9e329c45a95e30e9d3ed62758fb50cae18b4a9c8965138e273c4e9897905b25872a9cc6571f6a198431684e511d260cc4c6896d12b254e44c45833aaa64f4cc1989a727fe5014a9b8487076221dcc1ecc8110c960cec1988e4b07322d43a858338d2660cc4b8895d3076497ac19c6f110d2299ca015553934225bc4ad899d133260bc8715539b062438e349925e9f6b3ed432b84eb27a618b4c1c84c10cc6195c330862d21c6554c186866130821b0cc1950e3a7a660e49e99539052a438c4b589d713422644a3b8c23090e0ec443b98351c62013457f893ca1c70a549e9983d131a26044ac8989090e60fc112826b04d224ac279915723120bcc871583d852a4f4c1d8983d0f6221dc43e886b109a610c24388350999610e4ce918b133160f61d893d3305e121c41a98359fce05041345539a7a660d4c1e91292a761ec443b886b2a7154fea9f895ab083195c316983711ad554e9e99553135226bc4d589a730761a4c2ed886914ce2a5ca105553861a130454b98352aa560fe3498ec8b06b4f4cc1e9835225324444c6898112b2250c24391291ced130e4ad89452d32089c12f84c30f5d60f6c1798312e1e1b4424383b1123e60944a8583b8da226aac1cc9c7139e266c4e98693090e2ed2c1bd3d3306b21e43d8583389d611cc32b93d30c5a60bc24393ff1942149c2dd835d28661a345da58318da22632c17c6d1133960ae4018c09305560b64b58991124625fcbf58954aaa74f4c4b289cf2aa6274ac15c7b12ce960a64b78981128a5fac48958278d6614fc3b15553938e266c4d4894f0d26089caa95825844e3bf495252cb8a3a4b2c2925823844a3092287c80314410696505850f0d4e0692c10c73d0a1e4ee46d652318a5e48c29c4c22705b245941879388b03f1ad409585fcb03b25a44868bf512ad606e1188928b033258449389571d0e23c2c0bc451082d60564e8981392fa254c6628920b023273c4bd8951198a247ac07c9ab1442240ac06c9c101ee240aa77c13329dd602e4d389ad221e26a436289acb013338c3b45807803e000c20680af0a49)) (q (ReplayFast.packedGroup 6 0x62ce95592af3162613c39e849d0936541400386a513ea1d7487e8241022e00f486658b18ef64e8c505931cb15f197414785e50e7d62b60928ccc86370c6c47158ab93a6266cbf988b5115e1fd451e89bf135250dc76e9171861a45c2c53d421145a3d6ac3bc277050a23bac12cf8112222454c54891e9a2f345cc3b48a7914e433a18dc31b314e6092c54c5c33145629e46788d3314b19747cb58a39dfa1ec2c50cf612b6e52bc4b095b12cfb1594b3e589f879a1162c4ed78303ae263c9ef923a999f333cb15965503ae4f0ac4dc99f2c56557cc4accbd1169623624a851f0a3a44ac7d5587d83ae2382c2fd15f092a147439f912b0baa4dcc003585b935a267c4e59239131d60f6adb94b12c0e075cb014ccfa87e59543a7987d116e272c4c489bd199e2722c15c1f302cd5a4e36589d8acdf1b2c4e55561803e5582ad6c78b06e1559e4b589c5120e25fc49e95331e453ed62ea84952596137c8aa84552acd311662289348bd310b436044c3981260aca10431b8e8e130c18d85ef091e28bc2f4970d000e172439f45e98636130c97b84b9026a090a261c5e90cca0c6c261862d2b5a13ac27093d30a3206c49f4952111ae3ed4bc155ad854a199424784c32b5a3d64a9a805b0a3a0e5436084bd25b556b633284e1054a123cb6795cb2b5a57caae5cb87300e0f3a2f4c31b098613b433345e58bd21794a4b55b982c21192ad6d70d00765a4c97b4e15933a38544c054238762121c894c147104d3f3e48c894b1f9e25d27ead85b12b538564cb9423132510de24e849b2ff10c6ec12865d0c5a56e418d84372a790c6e18d95b9304a197432d84c30c5a10dc06cc4e511ae54844f380d92cde1a44a908e15226a252cae594b49c2b2514b508cde81b3279c4b3891f2f9a27044a895db1c860c6411389f1028e230c46288c710063024633886304be383c308870d1826168406c827f075e07f470a49e793aa24844a9943b2e0910dec12865d06360a3c4f3431bab72609432d84c30c5a0c6c4ec89a1135e26444eb94e927d2121c1d8887d109a1334026989312aa2f0418ec4f3120d0c6eadc98250cba196c261862d09f20c7421b831b130626342e191288637548418d84f331290c6ea908fd50b1e60f4ad689ab2842302c18d55ad87623de448f899d12a2051c24384f3063256b2c1ec6912a06247c4ce89ab0632051c24383b109e656b641389029fab25a44ea85c31fa910de7f99521311e170c348988d2b5a617c7bc913513250c7646b983d2a426264c4d88da86371dbc3b8831b086e0c741a2589b851e0ec4c4d8967281a170c6129835061a3202c4dc8e51ef3170c8fb887710f61ecc44188c51ac23de433958998d222392c1ed521051e26b44ea941b131e4f7c61185c3306a21dc186983c99fb54847f9988f0d22624c0268cfd3119625e4379198b12729f457f8141061a531c4ff4cfd8d225484c498c49259a22d423187f5181233f44d258938d225484af18c3311bd623e0d889ab0e6a49027f9c9ad28364fd47f955b9b04a197432d84c30c5a6204c4595b913b226844d789911246255436584870762051ca9d8611104e4aa448384f31389622e2e38495311556e626198252b72196c32e98810bde621c7f684f3311e1b2c35194fb0d1a171c316989312b2250c92f8cdf12da116c084900ab1271b2c279865d0c5a624cc4ac95d281a243449f88f10762051c5e08c750c21624e36584f30c5a497cc498cdf08b6402c08488d4b12725046459891854247a2c47c969135a506c49093df12a624140a38319104d56e6c1284c32b7162260398030ab73196cc4098830d9617bc31698870d1a6234c4495b912b9622634686cb24be6222c46d75b2dbe49d2c44d8810b8e6224c45c587191562262428fbb054225c46ef8ae312e9621e2e385fd025a322ac42cc090fea265c4c985651ed5620e4b489ad2836263c4a989c306322b8ac40c5c70bde0a3c39f8fbb093a126cbfc85fcb08f0a3cc23587fa92231eac3ec1d72f0a263c7f789c2b0f7139c333587983860714122583595fe0134c1a52cda59a1d3ac3bc91326ce25baa82d50514fa11940759435066d6096c1288e8b0eb01340a08a7d12a961ce4d6899f0eae270a7eac92112a65fc47ea5871991a05aac37c92112a65fc44be88011989616e4cf8913128a3f3c4b7582589865dd2b03d60712d15f26be48989139626644de93c3279e40144d357c9af065e140eb95e1131e4fd45fe4d4b939627244de93c3134e352c8e7508bb09e0a3c99a908aaeeb2384bb9c1d711cd130e26188e29de32edc0ce9748997b20f425644c3898623a2378c9a5122a25c44a388f91ece2ce466244c38cc21bc426184e109d6123c3318657197a26244b1891b137a269c1d88f61309e13bc4a688ff063257d265ec6610de2130c27084eb091e198c32b8cbd1222261c4ac89831ec2613c277894311ea0c640a3805304fe2ae4606825c997b234c37884c309d6123c33186571ec2613c27788db076232f448588eb1232159455c8a8d1c0532f61d885bf197a234418c8147254a014c13f9774997b0ec447e985b11dd130e32b84c311c1209e5e0805304fe5dcc42744c38de232f42728ef10986234c2df86630cc2209c488896d2f9224ac7ecc7f31725209e33188d929ba16fc413891512e224bc14082251531209ea6e85bf0cc6) (q (ReplayFast.packedGroup 6 0x24744df897901f20804a915333aa42623c2e184c3118655f467495308f9b1a7cc4343f59dbe609c7f043e98cba17bc14798af093a126c003812d23d24d34a4b803d15c905ae18d83e902d61df429a8be10ec65d0c0e6851919a60c0435d80b9017e14842dd841107ea11f228ccbe10a6a3b145658a33084e569c5f6416b8a320fa418d816b09824ccc3328663311a149c50587470e8213a400697990f9a62fac64c937137e4e144bc58c385ae2972c5fd2e328395e66505853f2cf62b2c10981cb2f3e0624b53c379249e03845a5533382d6139c0b5851907d218b4c46852709d262fcc65416b8a320fa418d862d02d6199433188e31dab48dc4098ca712c626244cc89bd134e253418c98d0994f329cc64481393a2267c4e585bf318505ae28c83e90636204c3308ed52f32632c9ea92ab02d53b56b5389d090270fa418d866710262dcc4b2891d126e4fdc58c89788a330c6cc6e82992666637414c86651daa0fa418d8519098212542748741166e149c5058e350f9b1f34c75c97712c624d44de88ff31d30c4479147cd8f9a2594bcec937137e24044bc95af1e45293e23180f716811f3636598e90f9a25844ba8a4f18c11f3600687cd12b224acae388f51e4625b23e6c6cb0b7e353c34687652f3a050416f87cd10ed63a64ad892d132e25bc7808c6131cf394479f4e359416150429f82992cf62b2c109979f06f20cb40874519b1ba199476a86f9063618b471a89c71312266428c89bd134e4aac243953715c538d6c6e86651daa1be41f4831b31ce25944cd89bf13524fdc4c584871c6a39bcae74e358df259ec3bf8e350d1a4f4ca908d4eb1cf18b48eec5bf0d96638c46f98e731ca118c8ee88dab1cf24bc903892a994f1be4b3d877f1c6a1a34a12952131c616fcc728d4f194d63964ac89832eb65e8ac71c993132e4aa4be258dd9daa1be41f48667319f13c4c2a58cb9ec22592bccd60312c54f567b095b512ba24344b093d50af13b561f4831b2f3219943318299133e272c49d8ed526671df429a84e531953b564e885bf12d2089418d862d1386630c26084951daa1d0459b8527095a20fc4218a230f46176c79f9332b18726b49fa93df268d5e661f4831b318625944e889c7123a24dc112866116e6262c4bc95f105ae0a043fb8a990b7a2ffc34c9798b1870fa4b5398c30cc256dac61c4e9092a0fa418d862d0cce13943bd8b370a4e62fe531977d8b7e3d84939895b121a25644b088f10b2e1ce465056a787d20c6c409866112d2272c49d8921283616fc112885110d21fcc6d28b9326671a34b3d897c90270c6c333877b10265df429a97430ec5204e18d86670ef60fa43168a630b7e204c7b0852712ba50344ac896122f60ec42b2970f18ed298e4b1801b1269204e7b0895d12b62564c19896087d30c6c31698df07d2298c9998665319e56944b2899b137e253c4d4831910255696c5898d32b4a6372999d33311c5298e1f4831b316218b44b489d113964ccc2df8665319e630c4c743e98636637cc5898bf14c625e44b2899b06220fa4b5389a931c31c14a1b43e994c6271c18d98b113a22594c5f8979051e637c48e83e931664fdc4e795210d1e3f02c6fc77d0a6a2f843b18fe10842109cad397eeb1bb632428c55a58efe569454158d3b1a64abc955877d319226249e789991cbe269ac64c6cb31b625744ac98c912c1636e36598d999d2635e46198d5991a050ac69d8b112d2272c4c785bf3185633e15286650636623429f8a0b1fc25572c61d8b112a6089c4cf97f1283626b442398a328be54849fa877d255d298e99982a50cca0c6cc58862d317e5a9cc618a6303621df429a98cb89e64cc459b41b1aa424f4c28c81b13196633c3478c611f1a230a531d8c326665a9c18d98bf0cca4abc3be980122be0e9453189892a6e26644de89a731a3121c5714a6386364abc3be86650c5a298cc67c95d12b625644b092078aca481a531c5bf255e60043be98bf31621b2cc658c6111863234604860d028229f423280eb066e008424098cd0d1a298ac66d71f2e4d632e365896d12e225d4c64d2a92d1d630e99996a7063662c4c6189caad4f0c6c24a8d0d0e824abc59b8c010a7e1504505812f2d4d630e2df831b3162267c316941b156d5826a168beca6670c6cc58862d0cce582499989e730f613c4273816ab0f759ec3bf82a130f54fae0e5823e93cf54844f35333ac120c6cc58866709e20fa499998c287d30a3c18d98b10cce1254686984707d24b2c08d838b30fd4ccec589521317e18b49f598b12665631e4ce89ab1dba27029f5d3eb318b25744b1890d12c2259c4ab856504021a3c69853eb91aa4fac48d891f18c21a3c7db53ebb18a54dc4de88ff27d63182c62c311318a27046c9c68f1b2563161888c61118a232463387a317ea4c843478902b1870c6cc5f96093162199c3168969133e25f4a908c6111861fd46049713028229f4960846501d6139c02689ad00de3b7499a98c18efa270ac5fc28f2cf61dfcc3dca83085a43f40e58a0aac130c6cc58987b255e4aac3a1877d11ce62cc0b5c16b12c6243449f960912ad05ae0b598bd937a24644a5960912e905ae333862d316a05ac48d8f8112161b2c63085bf111562ee9e7894d3173089c0a398b784f630420b5c8d1198a2004435816ab16b25dc4b88941121e066c6ef856527f5) (ReplayFast.packedGroup 6 0x522cc6ecf23055a241ac32c5bf12d6125414782a512aa248c3198cc5028e201443d851f0c1e0eac7d55851a4fe138c221804f30a20a3cc2dc4e73119610629788d515fa22d445d88030f463c7c4778cc511d5572ec90895aa4ff138c221804f2fc6237c93f896b134227344d793f912fe16fc2438f491186230444d8e31044e24f41478954a4ff610493f852f30aa0a6415695cab08309cc14782a5054e572cad8852f3241138e27188dea43b089c4328801193d138e90e84e30886616c4b5897f2a6624f47919840b0b7138c221985191b25ebe29797aea43b110c90e97e3abca642a90ec4e3088648744b589a1139a26bc9fc897f127a16fcba4c4871e925afe71888c0a43b138c221921ca4ff256c4cc899312de24b411282d9062216fc5ab88c31182226c40684851ce5487646c852f243a13d4c7585bf22b2234a271c8e30886013c93f84e2ad4b25b4975897a996f080c1208243285632da93fc4e909ce1254b52988c89c723a4271927e9d23147c04a8e90a4ff110c027927f2b964eb4b52c51f0406090c12095ef025e5f8a9d6c49d09364334c298ccca4ff13d490ed6e32d4a1ce4c304e918a5e595c4b79575044e2c6c16c8e9088876374221827305520a5415598cb243a27144b0893312964b845348319157e383a90ed237243a519c27396590a5e63d290ed46711d214bcc784a87890e16fc3d78a230c625a3c9d685db0d8649fa221c16b150d080e01380b7008905f614784e70885013e0278789040605f446f42038a4e274cba488b5107a642c4cd820309d24872101c97924524b74293874509ce13a43ce8901088609f44a7417d82fa48a4027878925ba149c3a284e709d2080c4ad896b12c625649758fef12ce1a34b5f94d9124d5afe9b584950b0e090439f94912d7e3ed2101c17d09d2013c3c4852704065364467420391d2013c3c482030a4e23543f7ceed15f9110e12080c5008a000c9b980691b6e0f2c53e81f3003e0cda101c17d09d2139c02787450f12149c37c89a112de554c47b82d915fa492418895db30a203dc45d84430ad61b740b487a30f4e0d343f7820282fb013c3c4817cab97234cc8a990082fb05ac3a295cb11a613dc293990130b605f4c7585bf22b15af61129040a2b360cc11291592d7960ce497893d321a24a20bed22925ba090411f80c5008a156c0008003004a10a4212813914fa2bfc0be81f307f20cdc00f83d0ab9713d4b7184f50a4e6404c2d96a50e720894ae5892f306624aaae5c4f524524b742938241047e020c0628033094e29f42ad8839107a045c2148ac5116a001c18d97c10936572ac30d86130c96406c87895aa9b353644ad896b12ae23c4aeb97b9833a41faa6cd4d92f5e52ae4bf953329555ebe77695d6ad7b26bc9fc897f2002241a8acd5d7116a226c243915912e15a96c8796bd135e4fe4b39cbfd1321013e293816b32021d24139990909d2013c3cec96513a626fc4bc95af12025d248318f1a809f149c3a4990909ce13a4c8f8495098213e4027895b12d6258c4b0895712b223c49758fef12ce1a343ce82a5246e4104493479d92ae24fc4b19229121a0abc8c385870d8604e439484252d49013ec8f82730f3a27144ba894b2ce623f4bd795db044e110c45a86dd1006013c1a2479db23e09cc3ce82a51bbe5ee4483897f1e4624f2bdcd5d7116a22ec3fb87a32f7153664d088f712de24b4aeb90631e7d1e763ce89cd12aa248c4c8890716c605d23ced925123653644bb879d129964965b1992515fa635445a592596c625b44a0890f324705d44795921934255d448988f712de5f7c59c8f66b23f0a3c14c977d94c65df4c655909b23e6424469479d8f3a3312c8fce29051e0a64c8ecf61323725744ad896112ae23c42b29000b213642cc2d89c5137a64244cb585bb21e616c27a9915b22a25544d79919a7f2241c4bf9917844e4272c8acddf11a223549248afd0aca22ec47c87a3322709f478d59118b7e38cac2dd90b321e641411396bd139a16fcb3456bdad7a16fcc2d8e32b21f26844c9896f321b15949245247937a24644ba89c1248e252ac85c96513a64fdc9248978b21326944a597af0b7e121c1138ff8b20f492446a5905928660cc4a3590392b626644c985bf30516406293816b029263f413982a105520aacc6598f109ce63d2c7fc9bd126624644e0894b0c662b22c7dd8f931f6156ac7cc42d31f163f60b58748b1f7031c0608378b1f3109439958f785b62a62c7acf6131e7258cbbecb632ef963c691b94671ec250345588926b1df1d2415584f6b1db012404958dd82d62a22aa2c63912350c6e9fc954482d70c6c0b58741178d623e4ae89a512e23c8c47c585b890e236a91cc937125a24d4497923912555e66c2d89d0ae87269c4b8891518be26aaa98c9350d1e24e2754ccf11d51525e04984f69d53000c24e98170a4905ae18d816b1d521df429a8be1304e1d8c34f8ae5217f02e405f8caf0a4211142dd4ea9863605ac5b8865d0cae17bc31680f9092a1d1c3a084e91dbe0fd459b82d514161d840e48ea921ea17f42e480071ed2632c85f8f61121a24fc4ab89671b865b627b4c06920d103e65b886570cba196c31680f92b6e632c3e6c6cb1ec22574486895912c2255c1d8856508c608047b4888f0e1903e632d8b710cae19742f7862d07d21f347f993332c5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13cc3fb8f71328b3e0c4814a438de2234c46a88db119e2364a6e923714866512739cc612bb62304293880d1ce5651627988caa18724ec86199451271653e4e789d12a426512ca6c99b133e2674c1799458d22497ab8bc5bb2e2e14829c7c8ed120a240c9c788eaa5bb1bc4027816b0f0e13c496e8e29222a652446d88e3328a255c4b7896d125225ec48784870c7208942e1994b8da2628aca2d94512b2259c48682bd876218e415e8bdcb28b651446c59498b8e1a5c2fb85f9328f52ec7a15945890e5374465993f125624e44849289076218e418885c332873204c51593f844a3e0c3f988510b86239296ec16b09e2236c96e88e2b0535064c145927b0ea09f447652dda46e1e1c3a4827309e60abcca092dd12ae25bc49494dd10814b7691b92dd124e5e4e49f916b11e14b76a6e88d911a2121c46581d310020edc7b88f8312713bc639e849d09363a469cb8006979303dc029827d1792074a408c5c725cd1bc647486f11336579477889a88de31bc4bc9881112b62584ad8895d12b225a42b29004902305ac40897930f1e509c7488be725b93a460b586f110225e4c3c79427327e3a42bc9c8110de2013c0b58f21324e25844ae85652f262a34be3592782d6013c37888111e42236446f852f324e25c4c1d95dab24f121c29799269e43171c34b85f70bf252ec09a812d256d33262978cc915e63c8457e8947116a61144018697198a3f2c48a4cc98a5e171c2e485cb308a33243a98007054e0b5483ac03304813c862978af320ea2bf2408c6f102d63c847b088110f1e444c3788f211d225ebebd788de90231bc47908811009d3c864b095b112ba575c2b288b50fea5f1a408c8d911be14bcaeb88af147a20442e39792902314bcaeb88af147a650c4b8892f044a0c44aed979310221b0c34b8f20b28714bc83a95d6b283171c34b85f70bf252ec0988127256d3a464cb8993130255d457184851d2164fe46a87ef8a5e1fba83ac8b5107a41d2c9ec83d160164ee401889b0b866042c9cc12d14b164dea5d9935aade42a4344590f855a1d22378c8d309ea643c378828f275a4ab665b92ad0a3d649e6039792a10320f483e4af38a5e25c44a08487180e2ae2378c16b009e643c57990810f1e1d2415299271bbe1bc4c99cf65286d4206c989933134a25d44a5848705b20c3c90e81d3044e16f42e1880313821a5c84059339992171c34b85f70bf20e4c0969925a66e1e62664c52f32626114bd9875315fa121c66489410b8615945aa4af389ea264c4cb895b12de0c445ab88c710c6159478d88f7051e4eb407b8cb715e6166ac87d90f12b62584ad8895d12ae159480084f511e1643e27a91589d23265c4c9990f0a4e3a428acd92f11be14bc8ac8735324964c647e88f311f26436297990cb25f265c4c9896f125a64b647b831132573cfc7288b56b2534f2c83a9596b24f58ac2978fceb24b2ec4aeb59218b9217dac8fc1d311f93c6eaba894512de23dc13e8f1ab1ef48144934f1b932e264c4b7894511ee3c6cc31cb3903a53bf624385bf1df9013e47488e3009e5dd2a13c28f0e91074e113827d03a522a60eb941a809f013c454827311b2618c14a84f105420aa415584e5246e63dc4b189a7284e24d2c7bd237322a63dca068927121a23c4c848958b1ef16fcc8f8983125e63dc48a591f8b7e2d9c243885110d2050ac8ac9a9126e2474480990b1315618e02784e5009e22a446c9863051e0a6414d991512c65034493890d11e26424c8f59159152618c147829b04e63e2c4675863809e2364c31940d127e13cc4ae896511e26454c8fc4f112b164561d88bc13227211cc78caa71601618e471986311c10cd627884f3131223fc1d88334b0c7013c45488d902d6236c3c384f109e663c41398ddf150e48dc11382a51286242c5b19862950f121c2df8865100221dc5108a871285642e2439909850a2ad2c80d86b12293e161128f84b1fb08640c88193022e4bcc09e837903963572c7ac2190322064c08b816703ea07cc39885b906ed63c6477822731bb16fc47a88f9090e3bf677e8a869153013c0b588a8b13725c4c3ec4871c6561d613a827911e522a63c387488fcb266449687e5133d0d464ec897f138a25ac16b8351120e0ab414d88a886a30b5c112827301ee3c8c187822f12aa0edc14c881906a2248a96ecfcf13854ab62929229083e4b74956855ab0cb18c42ef583d92de55d4c898944afc7410447856bd92ca266c4df8979126e5af448057a38b7e2382524c6351311138e4cc8a491339013e02784e328525e8cc2897e2af4750a4bc297a312d625fca999865307a637449e5865851e0a94b0557a3a8525e14b0397a3307a0a6415698bf03ae63aabd1c273051e0a9415398413241138e027978509c61e3cc7e57919d5a230abc2c9c5137a5e444df542985420aa4a1444e389c6238a8a6d14d0e6a325a271c4e311d13ed64d793f92f45138e271804f30fa626a271c04f1f6a138c4b589a1139a26bc9fc89d92d2616fc243876f11861fd4604889b23e60b7c11398749f6b013c2738ccf1f6a617cc464fb5892a139c02792290bd21cfc7da841f0ab629849565773aee614bcb3789a724ff3d945ed44e3809e5dd2221d7851331013e22184e324fe614402788deb0a309ccaf284e90f39013e93f84e30886013cc28896b139a25fca999865127a) (ReplayFast.packedGroup 6 0x658c06cc0d932cb659431c8635124165964c786371221658e87f81330326063c1068166ab8326044cf899d128a118c31a95c0b2c325546628922b2b326fc96e99539296331448c560f92ce259496e893f121a0c4c31c960f23e94ab637884e91dea12549564b39801a4b74ca9981116725722ca9cddf0b861b448fa95db118625b44a0890f181218e460a4ef59dea23a2a76d6b3000d3bd6378816b0e923a443c484e7310a53b446f8e199dea38644b258858de2622c0274ef58a5e511c77a94a2a9db05ac0278e910de21d243c484e7092a256c4cd8997125a260416d8799133e2674a7694be9d231bc427488d92f5e559a70cc96912ce44d44ac46f182d61bc470c8e912b231e2c551534b884217da413c95b1336264c47b89452a7e2604489969900a60ec493d8827100a1cd4ac84e9191d2236c0b5804f0de2386474888d9054243fcc4298a109ea35e493f89bf1386261c31a8cfd267f171c3cc8f41141935e636195210b8e1e646bc849b267e0e849a558a1854223649d687992a4249fc46f58859d222364c42995512c1621674888d9310a65544df58859d22236481386cb32a6230c41e8b5f11bd59f61ab81332ae1362e6c58992a1ff04b487f52a7890e4a9c4b2896112d224fc47885650d96349c3b752a7890e4a9c4df894f27ee56845468ab8a54f409c365995311864a9c11396571ec54a9e46187f51006121c44d8c0732aa595c47e831900a61334303825ea04f65544e14f798d9618d4c424e9182d61bc45448e1991d2236c378816b009e38640a4878b1e12656427a8e91126e24b4499893b1256121c9534e918de205ac0278e1902921e2c784995909ea628474889612b6259f44b44e919d2257944df89d127ee262c2318a8a9d23409c0b58f790b8e3d0447386cb32be149c8af8e90b2bf121c6038bdb11bd3de624395212482239c34885c31ef26392813c95b1336265c4cf9027130215942428c5cb2b31bc40b5804f1c3205243c58f0932b224b44998ee524ff14bc93f59598de205ac0278e1902921e2c784995912ca256c4b095b1281a25a42b284a70d9620b2cacc6f102d6013c70c81490f160a547848f612662409c3cc995f32b2239acafd5e52fd5656624382db044a5facb0f85c31ff23582bf5cc9918815a4647e97eb1205409e16d899b132e267c2b286cb0ede23043d98799297d3866378804f2d2223a4279923732b2409c4d4895d135a251c49788f905b609e411787f3147a3862813d95911a613cccae848732be24dc49288ed1dca27c427888c312561fd4813595f89e648dc46882db063240ac465595d933624b44a2899f2a7e23dc36586ef181a1dc2cacc16b09e61e2c91b995b32b225744a3892f11f20c6416d8279045e1fcc4fc8da91eb5656e2789422b2b313cc91b995912ca5034493893f12ce23c47b8827900a61ef403e595989e648dccac8937129e240416d83192055656627988d9090e48dccac8925127223b47b88053108e13341d884f11255656624382db32b225442e182338e761ff4119595985b6121c279878b063240ac48185c31ee221dc27888f5076236a495288eaa05709e481556f38da23dc44608770ad2323a4b4896f332af256c4b0995512b95bceb4899571352578c4d68947125e1b2cb795957ad22236446f9955890e14bc2b28c072ad62f6aca9cbdb329b27c44a558a7935226b448a8637314d5a46378804f02d66534b4888e2b29b48dc2e386970bee508c27a99411ec223c44ad95b1281a249c49f8279156165063c4821907da1ccac9fc997125a2514a9f88f7157230343775691a46e5a44c14c96112ba50344b397eb8aca38fab48c04f14861bc2739c1f70ded290e7b088118f1236a2378c04f02d61bc4408896b13a626844d7897f090e290cb48969318c2230c401831d1ce6255218ec1d306395a464bf89af13a61e1c278942709e626440068955120e4b747f18922948720444e9897f12d61bc449e822505ae290c27989071f061fcc51e95d894871bc4408893d135e26844e9804f02d613c45219423b2826522521c97f12d60b5c243993f06392046378816b14862044739c28f284e13cc9d68cb70b66147a408c8d311aa05ac02786f11486508cb4885c71022377c739894f13a2247411391bb1032205cbec8a3d15ad39ce73984f31b8939ce6ef85c705b260a4739849d09365fac92f868d2ff217e2c14cddf0e6e089cc37890b0d9608048858c609ce7377c73997eb8d861b2cbec8801302539ce16c8e7290230a944085691b29a653ca50941b295a1b2c92f54a1b29e5484630925f11861a34a818227113664ec2de8fcaa84705ac3c384f1284e3c84279800d25ba5284261d427001a4b746ef84c3218725e44b78971128223cc4b69423121d130ea13800d25ba37147eb88032b16430c24384c3129e089cb4852dd82660a9487f8193031e083c0b344c39b8a4b747eb88033276074cc0896750e6e242c368863909853f5e18882d9103622d4461834922ca1dc40fd868d1fad4b7648188ef11ea23ac2e197eaa187266c66098289487234c3788a4309e6236c96e90c312f225f44b789290336121c1128f9705324cc4278896d0c6a628c2de873ea187013c3788a4325ba430c46785c709e63e5cca8c29926621cfa861d4dd329a430cca894ad2a42497aca8c225329e548463088c31182)) (q (ReplayFast.packedGroup 6 0x26f44e093aba2764eaac28c0f70b42118c9d584e713114eae16f81410e8a139c0069675025e063a3f0c75f14161504293877d0efe62143f089651f46623a3f0d5210fc261449d55885851e4eb439f824118020112c28c8db2f2333a446187f5100651744ba991f1295517603c8edca757265c4c9896f11ee26742b2913f239d1f864e1897d120a4fd489f8c608f9b358c027875b141614fc3be877f030e05acc2887e109d213d4a2e95b71ec22594cb287cc8fc361446b1804f0eb6282c293877d0efe061c0b59791275604c47b0896512c2255c493896911e2243407b82010c6e1f848e95791aa42646cc5a992f044a3d8409885f90b7a5e44c4d58518a4e013c6b1877d030e4f4cc2884e909ea509440992473176121cc42896512c618bc8ee58bb93522ddc8ee89a6b10b0894719481392d208944095851809e358c3be877f31d64f4c2938187310a139ca9098bb12c261444b458bbaa425a9c9e998c5317624cca988d4f125563164ba897b308e25b2c5dc22505ae318446187f71f06232ac42d91b325e5484c4298b5925e24cc47689292b9a159489f5885a7a661be11288d52f230c4463096f5af223bd2b53c97d06225072a2ec1310bf217fc2e484f507414eae2fc85ff0b92139c5c64d63830e013c0b590bf1ac60524a138e290e920a649d58763166e1d9c24e8495039a334c18080b92b6e32bc00f8021066e01bc1388f61028225944b0895d121a259c2b2863718e14eae293853f0a82282cb0a8edf15ca07247ef85ff0b922e34273991ca17f14d4c6f8be10ec6073428c8cd3217e0c026b1c187009e05ac6b18b37092a1d249d58b7107ea5a9c156945cad4f48dc1398fd72a4233a49ddc8c30f7e00629d5c04f02d62cdc3a487630ece073424d8495030e338c35d8a330856109c5f6801f07a24eac66982a7054a43e29d5c2ab055243e26b1c04f02d6149c29f85411416358c5b88edf07ea2b940e48fdf0bfe16f42e48b8d09ce13d49dd4d63809e061c0b58d630f3e4eac27496a728b94eaec879614994f487c6535247933660bc4cc921f31c5358e027853f0a4e061c0b596f517ce61ec7f087650d1a4f4ca1c924709ce2da49d589e72a42358c3b88ce92b8e353c4b04d639ac623024f3c9e713a1491e9e98c39248e623cc5d988530de371431798b4b17725dcc5d891ab11f258c4b4862f31896216a1c8ddf2a42629c2438c0719d15bd62938187009e05acb7a96a728ba139cbbe587d939624ec482898f0b2e2482b53ca0b2cf6071c0e5853f15960aa4bcf96a703155bd69e98187317e63ac9dd84e72a425bd44b0985192ce2564c23c68f1a9d5bd60c39521092a62fc6ef8ce91186230446487bf1812220c3d1941f0f520eac7d584df0a4a01341fd910f2c6d4eee91b8fd7325e377cc3e8ef4830f013c0b5877b31622dcc0c3917b0a4e14d4b5e84e725724454714991ca5731dec8bd85352d7a13d43bd917b0d321d9450598b10a6a5af40e2872b0dca1ccc0e48b730e920abc1fb818d02ce06942c34187809e2dccc58877b030e14d45f0876319a605c405f80b90b7611cc6574187809e1dec0b58ecd030e125427396bd166d3b363bd8edf0d523b343b185c9141607240e28cb927761cca0c3c04f0ef605ac95c8e29030e14fc2a08a0b02e21d940e2872b1b1e1bdc754801d03ee07d40378270a573013c3bd816b25725bd427a96bcadeb2dcc3bd8763166e1d9c0b886af093602e43a48521195e0ab4c0b8021088a4db2b5ec53f0a82282c0b88765038a572ab07d8ff137d4ae60278b7331621dec0b592b9092a139c3a48b37055e14fc2a08a0b042a05c4ae5c7331b1e11ea95cc04f316248dc5b9877b02d63f5c6ef92b91dbe1aa43b18a0b038a072427b873307da32e295cd8b10ef6061c7b087f196e61fc4c9741878ef61d8c59b876702e21abc24d80b90e920e9c2908caf09ee2d842268445030e0fe23f8cb730a82282c0b882150eca1cac6c782d503921b0c37b81f5031609cc3f8892f126623b44948925090e15944224fd792c22574a06895711e24ae449f4ef5b11e24ba766d8270d523f7a696c92512963b3447746f19a5a264a027c6f109ca3bd402782950de20aa4150827309ce3c7ec65923724e63d844ac893f121a051c31c8afa809f3bd43a2804e9d2330347234b3995fa418c78f40d9ab96265a027cef51d220a9414786f109ce013cc4280d913a66594a9e40d99d221bc4273804f310a3bd4152828f01b26142027c6f1009e05ac2738ef51d220a941478f211672274c4c8953d0c72248a59cc16b009e3a4477a828f21f61bc42738f211fae0a941538273167261427ebc9572c1e256259ccb3912ea65644018fd69673572c2978b3886a30d4449e52adad7a5ebc4ad899712de23dc4ce94dd062203dc40f4ef58de21254027816b09ce1d24274800d1dea43fc9568789310a5bd44e989d91322275c31a99632ae2624cc238f6909b6001c09a90e132d634862fb8d210719658ecb1953cadeb1bc4027816b0e924ab43c4988509ce548477a84e9001a5bd44b295e5137e27444e7898b18921a4423188af259a28f432089f1123a55c44a756f5b10a1bc4027816b0e924ab477a90ff09d2139c00699672ae241a426d96f4b2d752ec1cb8a61002e090405b80c50a4155c6099957132d30da40c959678e921e2427484e7001a) (q (ReplayFast.packedGroup 6 0x3bc44e848139026238cc5d8ca713324f3c72f8988994f487c8ee4a499026329c5248ed49027204c49d541f8b8e1a7c2fb99370bf11f3627a804f00121f34955818711ce49049c2896512c22574a06895711e224fc36585651a4e4aea9c2cddf210a50dc4cd89a927ee253c46184870fea5682920c16b009e002405792af051e4eb4c5998010a3e1474101840b1fc20902842c6cb19d2230c401982911b61b2cbc84fd78fea51723e6c04f0012061c0b587cd1ac713d495581b11fae358c0cd8ee50d960c449c289be9faf256c4b0895d281a255c47889270aca0a0c58092131086149c3fe91451e49358e34f85c70bee0e747ef85f907264aac6b18f4130a61d148664d63b25e33a46ef88c3327a3bd23e6c4f5009e0024955818731d61f3447181b131d6615414c88d30d9616fcc97986f126624a449795cd0aca0c44461919d0fea0504b628edc8f9b48dc7eb8ddf325e50dc77a88c31192121c44d87a30b7e507a0d8d6a712d102be2e3869f2e1617e2004c0af09d202bc004804f1ac61df43bf818702d6421414d84f52a421f3492093d3036252964e393e7937e27444e79847131506c677881b127cd490687f991b026641a402f800721c245b20d8cef12a424f4c0d889ab134a269cc23898283633bc4923974d2a4231844618c09090e49048fb89890c5e06c2778c9c312d2506c4d6897d131e38ee1888ae28f9b061c6b1804f0efe1df4057816b09ea548400494250f9a25944cd8979135208947b08c611d36121c460809526663bc428f47cd815e013c0b584f51ac61df40c394250efe548400487cd294a5d3471d93e792c225744b393e712b138ee7b08e9b1de238eaba6c97512e24aa4a4f4e9b8622318474d949ca94b50943e6952127a6491cc72863523ba52923e6c969044a1f32842d08511c54cce9e98864a10b02bc27a908502d6013c0c38d630efe1df4057974d054e0024c8d813332ca4ccac8dd8830a3a52ec2ff86b321f9620e39e849b14b1421602781871ac61dfc3be80af2e9a421427a9882ae9b013c6b1877d246e5bd40c38d63009e1dfca908ce911861fdcba68979126e253cc71c2d723c15d366b18187009e1dfca908ce9118220346ef92370012638c4d58971125e170ca4e8865012a5d32c71cd63009e1dfc3be80af030e548467488c3246e1f34c7184873236170c44d591b89ea4902c71cf792f2b13d44c047cda83627549fa8e3e815f002405787cd092a147c28e926100565bf68708d0ca4c3498426f47cd815e00240278d630efa061c0b587cd2f2a5bf44ad896112ba25a44b38705239d5e5614793ad0a3e147439f8203242e090c12081330bda3f84bca90f8adfb013c6b1877d0efe5bf44b883111de95bf60c38d63009e1dfc3be992f0f9a5bf42de99511ec15bf6a90848731c254bc18896fd2d7e24a23e6c04f1ac61df40c398b5015e013c6b1877d0efe061c6ef9437118623243fa87a31a521f344b889a511f23bd4c47932105aa2454b48c13328011f360c3804f1ac61df43bf8ddf286e230c3fa8d29100660a446487a3015e05ac24387cd31c6089cc7f96911201638e3be877f1282252c47793210aca242cc719588b1ff074c0298edd12e9638e09982a5047e35ee3ae8d7b1fc16216101851e8f9b377ca1b88c3100660a424388c90f461fd4a909237283e39043e696910b86616e37789509c8324cc476892500a63b72694d41b135a24149fa8e40815f00240578d29092a147c28e820330b60a3caf782431a1a0494998c38b0bad34a605780091a520a3c9d6851f0a3a1cfc101838b0bae046c1214d29809e358c3be80af27a600243bf818702d65484c5a8ce92662230c460801510065c9cc1481cb038e5fc46948977129a23fc0e989a69a5333a44618c09310a26a4b0b82df054a34a2c42c7f5090e6212c5ac96112ba50344b488f1127e259c2b28d27239d4cc60c3804f1ac61dfca90877d1bbe33a446188c910061fd43d1933105aa4eacc14988f090e62d4c42d88527ee6356ad0894eb16b25dc4de894d11fe4f3c422588f92e226944a388f904fa3c62c42c62f31a960a64c9896f11ee074c4a253ab9386506c4d6897d120a4fd44228952a663358c0c3804f015e00243b4817d0a42080c8bfc745048102be004804f1ac61dfc0c39331092a147c28e8cf12756004491280af09be007c273917ea663013c6b1877d0efe4f4c00481872c2a54843e682992662147c28e8cf12756004491280af01ce09aab7ad82912c94eae0be876901720c023e6d2371fae64bc6ef96f519d105f621086ba8013013c6b1877d0efe061c0b5852714161d7c3e6817d054e42042748009026a08fa004c2a700122594aae988ea1030a9c3af8a0b300208fc1208129010641a2004c2a7210254849e98ce91186302400493ab1352253c243822711354eae840908589ea42143178a48a10b5694999400993362664923943905be04bc0049084a10354844b489d1133e506c4be89d527ea318471f9081118505f63e68d63009e1d7c505817d026a1f863a2823e82fb1f346b1804f0ebe282c293877d0efe061c0b593d30fc205f4a9093ab12c625844b489670d1e353c2738958a757548467488c3191a239c9d589c7139e44ec273898aa75733a44618c0910063234c4298b512ee4eac4bd58b599d2231c43188c31812200cc2888cab10b) (ReplayFast.packedGroup 6 0x26bc32e869f0ace326e8548684943708a457887351436157438295ce95e3170c2df873504522bc4766877b27a6298c88a866325712bc61148a1b1ec2198c57884f51836508cc2289d720aa270260dc9cd30c226f2578c22922b252aa50dc95b12de264c4cb992f062213d4571898090272dc495593d28fe31cc4663872a8467238c00487f111b608cc2ae8c9b102625a450d8a4925561dfcbcf8cb32de929264b489610d96121cad891c4943725a411488f114362dc4955877f12c6397cc5a911327a9286e4b084872b62306a409cc9b090e3744119855d044a29244098a1b2556226c461855d2c35204e11284870452204c3bf8865108e3acc0268af106765b74c2a4a49993608cc2ae822901de03b45788a1b16e213d46d38a489437157427a8a1a95e308942438813255621944238af11a52490456e4813890e3de4409946d13853de6b498fb4993708cc2ae895b133e265c365876f118623047bc87b31302326c589d81f0b1613d45894c9b933e1b2c3b788c3191a2dc4b3d89990d1a326ac0fc44313420b6c8da94bf0d1a171c0694b1381de03b411494f716266572b71cf050e9d53462918cf1215508ce5b9855d04662574a06895b12c256c460d88f109ea5b8a60dc4a71fee20e449f8a3d158a0a545ab907b1d6508ce1148c1b0465286e1128a1b28ca264260dc2ab0f123d8410c86631b22162c07794d0846708a45b987890aba607c11989a5135e578caca8a8b1ec222bc22d82190cc628f460d873084670894243986f138a0b6c119586f890e089440988511072558a409c487102561464378dd4b03f1e244c9993f2fcf44547b047f18fe2234abcfc4f51c5203e472f579d97262afc66256d99396487cb6c47f180121fc446c855d11b6121cbc8d6bf2b9d5e3e3629846adb3272c4c7945f17fa5b644234ee197e23b847fb576b9446050aba6c28311dd5d261568d02ae8b1b144ce56dd89ee444e33291128fe31fc446956d990d6176cb28c5271c451fc600488d92ca215741148f610fe25a9cb62c97f2e9226ba3f8c225045252ac7b0877b222a377c33192b90fe21d9c6eb82d51186232444d87a3090e623aa55d4ab13895af616b82251f062e4c4754ecd8cae3b32b53c77b0cc6643ab47c42708fd5946469855d044a2364b2384871136204c4618f4912e9591e3a595e3249225c250dc225090e204c50d8ca296db198c39545198a322db2a68c10306ed51b63658adc856f1a4415b4e358a6a38d29d6c69f29a102ce00080b2a057088c8154f69892a4eb22f3c0011ed117962f385e48ec31d8469f52d785ea4b5a9d1c6312d1d4e7e31b946ca733174c9cc52418df2490288cc2eb22312e469cf8b908f031e049d18cd52639227e3c2889ea9372da4a4d4b438c622d0aac6c7392b1934862e48d20ab9b1e34c7e4d839b06005a940c0ad25014cae243932a9d6f0a0c75b5571851255c271ac77f1c6956ee63e98ae914f09d445355818e6e5b72982c0112e8902ce98280b295f70a1457d550d8a6a5af22f2c5c50bc935ce3c68d72a99b329cbcf534385025b62986c3272c8d3e762998f9ca5df06bc98647618ec24d0a935c01525dd3e561148f948b5f16bc93554c3865a2e52a56c3272ca127ae50789ea828b18cc0a24d23802a348aa30c4a12959515607794cca7331cf4a8652bd893656ea94bc00527311b562e186d4a46714a491951bf844a46fa7d7c2b11f5d3b060ae8ec09cd32e4473441a180220682920c6012a41481ea618a2697cb17445f251dd8b964a5a853c48f25790d861b090a69bef17546fb5109867a649a3c1c7832ed543ce2e5981ea1a31cf4ac04b4985122d22857c45328a93b5625e9108989f171462744dd89ba4342767c37d215d329e0e690f2902708942978ff91881159e34f8ece81eb159c07a859a8f9b159468f41878d2e5f9a027cff92bad00260b5804f030e002495588130f9a3b5495780af09ce13a43a291dd311a149c505875f240e5184653895b12ae23c45278958994f013c00492ab02d6061c4098ed5015e1f3495784e70e8a4774c468a0b0ebe481ca30852709d2329c9205461937e5574c5e4ca7b11a149c2748ca712f2262c5278900994f05ac3658ce91186231c4018c0910c6329c4bb985111fd51763178142a483266c4cb896f11ee5a8436580f70b422d346305207830e239a8eed2af092a613cc00985e9dab05ac02781870012204c3e684952556139ca0f84e931d606c476a896512b625844ab88f112b21b2c2df846301ee353c5a0868d0a4e147428f876928c2498276ac04f030e002440987cd09d24aacbce8ed5030e013c00492ab10261f3427384e903621b2c7b08299210247744ba89332eba23f416b8c610e063e0a8eed1dd07b20c34bc751dd8ba63432840d5c7130e25b44958f2311e93b560c3804f00124aac0b588130f9a139c27481b1283e63ac6ef98c9194f1b2c31798d890274aac3be853531be2f843b18cd313ea02e405f85210b7613c4208847c8f9b013c00492ab030e1f344cd89a92b5e63823e6c187009e002495587cd194e05aca0f8813255e397c76a82a723ba4204c59915f05460e943ae8fe105fe63342058bed003e12028eed2ab194e397c778863531a53bc64c4921f31b53b560c3804f00124aac3e68ca702d6507c40992412709397e4ad896112ba25649038962994f)))) (q (q (ReplayFast.packedGroup 6 0x3d24bec88c08fdf1fbc4744b6d925a397cc01893901f2358ca0f4af38b7e16f4004855d1ba233445b698b111b2306c32b8af3051e119487f92e702c13326b2389ae95e733244ba8af312fd33262df8c1b0cae170c2de8fd71f9633244a598b91231332632b8cc911d13f5e34686972496275a60dc9cd12ee26f4297924896db24b472f8ecd300520d647188d30012157411988d9183637446688b6d106a24bc4b889ad051e119457f83111e921b2c0a088c3233a30244d3860d0c5a18d431b942721fe260c48a878f141e3f5a41ac0091ba2334441a8f6108ca2bfc0b08001174a020c6e54835983600246e88cd1106a2bfc02684870aba132c3fa88c32b9d3f5e0768dd10046113ca3684f53002424c29148359ba2334414c855d12665d6446187f5106a3b72778c8c316ef1fd476e4b6d8466236460d80090aba2db4778892f12e226b44a396eb1186200c66289152b2a2ddc9c284f52b493bc6004855d1de23f5c4ba894b12324b8411398b69faf08cc00488d918361574b758fd711855736487939f128152ae01980069de308cc00488d9183652ac5b68ef12b2b0a940048dd101f204cc87f8167031642b411f4ef18466002446c8c1b29562db42ae9533210a569431a8ef0a10b13d48425533add65fc446054ab890e377c2ae8933125248dc4928ae318b224ac27a88ec96db2db4004546d854a19943a453bf91fe253495ccbf7180a074a950c799309d4716553907d10c944766138c12a03703dc7824c1b8012157460d98b10ef624bcbac84871ec2230c88a92371135306e6e88cd10aba397c5b68aff009a03b4011844908ae306c4d789c52a66472c8f94c1b95fe0134232828f2c8e121c80d84cb108e1eccba383b1306a18b43188c1b09ee43fc04181610266539280dc487009a198427a84cb22ae211c08b87b302c22c9c0bc911c96db15748e284f51bbe2db44d789c531a226425b6d64716da089c80d51c5a38a26bc4bf8955322e241a8e2d9312c8e121c5aa901b9282595c9244e5f926624f42979832998f60b44d74b27a2ca4efc3a748318c5e33b443a8c148e074d64c274233801208cc418870311a51ed629a877d0d3e1d8a381c5bd0afa15fc2ae870310261ed44cd89a90046274c16d84f1164e27447cb8cc70ea235843468695139e502c4e394bb0cba17da663c8b5115e1fd451e8eb32ad2013480b4b27804626a44cd878b0aba13cc108890117e2253c14a8f0906564f4c2d783768f6b204c39b85bf0b86236427887b5198e2c9a6a9c78b1b51331e3c58da91f2d2c9e2df87352036269a3dac22909e61ed478486572846331a3dac00d045227344d3898911fe0b6ca2f8847076e2c9c72f891a8e071cdc2ae87b50a6a1df45f0876305aa354c38189792b9e230c3fb8f8322b313cc48047038e6a170c27884f30e06456434f89d518ba26328acc5bf0e6a406e4e58c5d1311354e766917b27a51ed6471855d11b21cdc11485bf0b8613c46a995cf11861fd43da89af28be26423dac7b52b9d354e7bc8657284654bc4d58d5313193de6a9b89a71312354e3b988a9951a517a418c8e31062234a440c6cb1f0920c600482330afa15fc2ae84f9044a22a429a877d0ec61a346a98b7125562dcc2aa8f7909e2406c4c189ad134e60ec4d5913b247621a41d78a3d11021de4418980aa037121cb6c88a10f5e2194920884d10f6221c460945f131a008c4c4902514a61de416f8911032a0c340a0901a9ef3264c011899f133260bc4ce862f09e213cc4c092a325420a5419588349aa71df429a876705aa354c8ac84f109e63de4381c22512e226b447c86cb1f061c0c5d3515992de264c4cf83110d961de446188c9100630243d18e4912263bf44c08f858c6a1ec277ec4f5222660a26a9c77d0a6a1d8c34682251d9a1a6446c84f11aa625c44c189a730760c4431887792c9e230a6a9c4871142219442688c128be25b4c188ba696db121c4508865109a2304a2f8b6c9153002411988e90afe15f42ae8d5311b23bf47c288a91f2e19743328f79134d3e163c584f31f2e0aa42d584f1001a008c1068377169606427bcc225090e328ca3693de915308944548851115e1f9c8da4efd85b608a46a988d9044a13cc77e8f85090e2284426945f1ef2195c33089889ef313c47bc4f85844a23e44d38f09128e375438191bc9ef3121c45088651946213446083b12fa6656cbb24efd85b6089477e86630cc23e1447c891530d6260a77ec5d905b608941148efd11f213c44c1800d1ab2640277ec78b044a3bf427888d69cbf198c6acc2a92b99354e46c88db090e089411496c511422144432884d115e2304a2f97bb00461a345b6979116571e1c330847916552db67a4896c962725dc7c188fe9437083c5b64233801208cc4718a1b1026234c2df8a1b1aa6157458989ad135e1b2c615959496271cd450d85bf1aa62c4c2de855d1ab213d47268e5f1cb7396c4e14e4d8e6a39344ec4e5f8a5e1beccaf4d5984523d841548d59138a4a9cbcb873e9ab323a429797ea962715744c98997133e1b2c3b788c311821fd43d98b132b09354e1148d530cc235626a9cb730aba08a46a986571ab32bc47b04d53939a4f0cbe982db1aa61d4a663c9d705b63a4a578c789055208646c8858b01de356250dc8d31ba2170c2df85bd0aba08a45788dd31ec2286cb2389a71356) (ReplayFast.packedGroup 6 0x8a261c4c311b516be10886e50b5e0de453091911ab5130e00484f10aba130a268ca6106f1130e26185bf13122534a2f8a8d1ba9130e2438af1129a250c18ec631156d03e646980090afa157446780f909a20c744bc89d30622492492587730a4e1a3446487a309862744ca785c71ede502c2058d4902662474a8291bb129d130e268831d12f200242ae89d324961a342bf857d00461e1c32b8cc7165613cc33484c289a31df41fa431d801215f42ae88810b86331cae788c311821fd43d9831d051e13c42688da728be31cc4d544d189e21cd44c9899f18ba260218ec8810b86331c004855d2b9e230c4018cfd11b61574ae788c30fea200c2e187350afa517c6b1860709a225fc18e895489a3377c2ae95cf1182230c3fa880309a22352303c65b0cba59d2268c80d0f661cdc39a85bd0aba2bf48b282d90a4e1a341608f6f281617e404a8515081604d40968017000e00dc018804d09a2181c93d88d09ac726344bd89d70cb65282663c7870cae13cc2788f210986275a440c0090afa157466395cf118623043fa8c090f6613c44408da728be25c44d789ad05b245946b0868d1ac626aa6d3c98f132225b416c91651ac21a344c68d63b10e171ca5d940a9103264c4cf8881130133f62799828998f1e1c32b84f3284e13c479084c3001a4b746634c738f3207762798f6881f3238c46780090aba31cc07c98b10a6a1df43b190eb0d1a4f4ca908d631bbe33f43bc89a7135a230c31781dc9ac71df429a87671fc228cc87580090afe0a3c2798f6929a133f62438ddf0ef2230c3fa945f1bbe1de4461889b044e13c44a140f9801215f42bf855d01f225c44d789a70046492c7a497830d1a1a4c46187871356200c3728a1b28262454662894681f35e8c6398487001215f42bf855d19fa358c47495cf11821ecc46187f501f235e6aac897681f30a3c01182d9288a03e40f98a7d009a3aca6b1d53315e225540eb894c99fb31cc004857d0afe15743c38cfd284e4454316866128263de4b1e986699fb377c243877315e2230c4a0802312aa1fd4925945f0d1a2cac4a14c73801215744b7899313320c4467e98b10a6a1df43b1899f255e1a343658b6f18e63f0446183b11226200c77e898099fb00242bf857d004625bc2ae89a12aa6110c92587870dca1a3450d8b2b2826640a578c2271c4d204e09990ff0fdf064c0c781e702cd03e69ac826b1e5e61fc5078dcc81c7171c7a340d3846600242ae80f901c6204c3f780d3137e266c4d489d315e2326e5538b5e95e3211c4608edd2ad245c43b940d381f208cc3f782a101c6204c39a85bd001215742df85c301a626bc4e289cd13ae2bc4b498e4d0ede196c46190ff0fea37cc8f9858b009a03bc57f895517ee397a578c2a115e1034e11980f901c61fbc67e8c9b32ae00246e988131ba2170c2de855d2eea358c4d695e313561b2c93a868d01a6502cbee89e30d0a102c8548d489ac72364004855d32aa252c6ea88c30fea517c4c384f5254d33f611980f901c61fbc2df85bd00121e246b18cfd1e1205249e9866109ee4b5c6d397db0b15358e8e1896299fb08cc07c80e30fde16fc39a80090aba470c4d3894d137a0c645ab8ae3118626243fa84f517ee23fa578c697030e195c2fb858b1e420e740778a6121c929268ea88468fdf038c40987350012249c497892d12661fbc49e852f180e3b945ed40e38012157407189bf133626a44b28937090e61ec4e9888b149262ac4e88d793102273cb0d9521056d29264cd89a9090e1e247848149138e18b455b488b92ca253c445956881c72bc4c3d80e319fa2574524895a99fb61ec07180090aba3f5c64d89c513b25a4c3b788c30fea30248f9804d15fe29f41868141233a18344e686371ac659f44914c9b8012374cc3d8dd10542157446c8cfd134a26b4af197830d96269c3b788c10f6646643a98c490d1a0b544d5823f0b8e326a67ec8d930f600242ae8487204e421472d8d790c5a33f26bcd085054262846bc927ea10b13d4c50502791b261ecbb997849faf61ec47488db0012038c2ae88d9090e409c365876f1186655444d82271295038e07188d298370fb42fb40e38f1261ec004855d11b2038c2c58fd71e12052488a862d0cc213dc96b8c1b307e2644a3b98429faf0024071858b08ae112446c878930f615748e18fd7134a26bc4a389a71baa579c46087290f661a348cc4fd7b0f6002446c855d090e3f5c46c84871512198446f852f320a089c664c8a115822d7a071c8d90f1261ec15080090aba03bc07680e315fe0dcc16a8cc9135e578c4a398510ea53326004855d090e33247ebc9552cd22d5472fc4f5120d332624388df0a5e2ec43a94c1bb09e1cf4bed4b6d90ee4a92579cc990e9d2bc6004855d124e24bc4968933090e1fbc49d86cb18ba1dbc49588c311822bc45b892ab0efe24d49ea8865222648da578c83d125a2d7c49e4835a48a48da3f7cf610cc62bc207cc8e311a620d42e185bf0e6e1cd4004855d04662bcc6e88cd116da1fbc60d80f9015e50644d589c12b86230c3fa8edd009a2bfcaca993a98373744668855d1332269c4e5953712ee26f47a48ae3118626243fa8edd009a2bfc84247ef8012374c2df855d0f1e23646648c1b1ac61fbc4ba995512fd358ea13862d0cb633f6c408cfd27d11fbe2e187370b7a377c3f789c1138a)) (q (ReplayFast.packedGroup 6 0x4e40e491529ba7110cbc2946d11d25f2490089c68eaf0bb43ab8d83af42001a3abca0b23561a946c145e98bca034c77e8ef9035e543c3c785e92da6048c3ab908b02ca07cc0fa8cf28eaf110c346940105aa1d5a221c44313351d5ebc2875711d117a60698efd0bca3be4a87878f2f0a06bc092812921165dfc945868d0bd2108452a86c31ba61484055904b1a3a0b54b058751115e28f45ed550f835e00041769111263e0b4405289f52bba541cbbf54e58816440251cc6c10bd228e2a50c0ad093a4cecb6485250586102cb9f8240a66f00cc04480309bdf37bc2c54ef98e7e369c99b4edb8d5633d268dc0131a35378e2fc85fb08565a6c68dc0110d7917b62e3812d2f1917960698efd07d2346c2f286570bda3b6c6f18ef90e7a17242e590e1015a52847e886ad026a48a417494552a2e481aa55c4870a5e310aa50d6af015a37acb56823900613be687c8ef9000a04b452d80131b2e0bac052928b059a06a419c801f082e50b277cd0f91df2397a87cc011026a296a72fd101002e0294b564de39db63bf468d85e50cae034c87f91b7002a3be439e85c909ee397c1ce8475026643e46f196af000d46de8809103048204d4898c2032d593be63558ef8a1cb121c4aa8951129e14bc60387cc9db73bf468d85e50bda195c06982a72a0243fc3558edb1336265c4b7899d128a2c6c4618c091c2a17fc09984f52d3226041d88b3a9db7121c2f280d31dfa54043558657054e43fc68d85ed07d23be42de84f521ca44c44df89751382252c76d8919130e0c4c1d8863919025bca898c4870aca46dc89889792bca2c6c9f4d1c5118144c62b293e912f6243c898896ca7d3121c1898b1b15c62304b7291c4a36f25444a7890b128644c63688639228d439632b813325ba023e04791b69df317dc70ac41d2add17b632b80d3051e43fc645873d0b92385427b8e5f026604d42f6800b20d2424c87096ad2d5e44046f1847507f1397e88186ab073a32e270ac657051e43fc64585c91c2a04cc87290689c2b195c14790ff295653922f2cd1b01a63bf41f4878f0bca385477c8c391cbe265c4b7899f133a244c4d085650d2218dc7f9c2011a61397e72f88de9df30a9477c4e5f8aca55f446187f52a42385472f4ef99df21d2272fc565090e543c72f8bf72a7223ca70ac4f527d23fcc4cd8e15133d3fcea9084871fe626fc4ba89c31382252c4c385c306260ec431a99429fe7121ca908bdb226214bc46089d113aa170c8e245e5851e509c681862d0bca196c2f795bb1e824fa47f984f709365484a5091311c2a266aa50c28f137e2704003989301064d32898cbdb0aca14bc46091312cfd346e0698efd07d2171ca50955b0cae061c0718697202a17e409681352ae65ca488080171a360ce46ba8007093a00dc9405573881655be1cb842928e1556e77e80d32a0a4cfaa80c2a72a6537662e386a1081655bca058c2f2a02376429280ad2a59554e32e82a525cd54e6243856523aa310c4608c9b120d54ce8809103048204d401e80169cbf121cab9852f12fe5a4c9fc917111861fd418dcbf71cbe0c6aa87c955128a252c29784870aca301cb7555058b8e04b40d796d30d461a8494554a18b8e0a3c3cc8f411b4e3da4a50865721fe001aa50c78f31021e7a1f4c3f505da4f541f494a10eb614fc2a08a0b2dae5774881849d015a454c3a18b1f033e543c2ff54a185da46ac57286b30d6a02949458b1f1f9a06a419c80ef003e32ba1f4d3d505da0a3c1f490ff047e5b5c57280a51f994f562e3869f2dae4e162fe805b0bf13bf677e88daa10f144c16750578c6a415a77ec8e311be235446c80d31dfa421c9c286c30db61b74a50928927aa3b92a50c5650a5e31a480088b5115e22e43fa8a3d10c63b7458280f500ad4e160698efd210e4e14361969328ee4f562e386970d061a147a08a40a70b1b0c76695210b8e1a7c9c286830d0a52ec0d381af14294e1634f85c70cb6159c2fb839d2d1a281cb845087a10e237a96bcfd103654a9e1578748a4ff0b7473d5245a2a6001a040c8430f8a0202905c7c5003147cea8690eca10f421c4618bdaa3ab159495d5171a7f24aea872c05f21c1038e32b80e2a10f64f446c508592260a044a296990446404a813d827140d3db67a080069dfb3bf447043439186224c42f83430b3d1eae646883d1f861eac2f182d51ed90d0e3bb83430e193bf677e88db11b2239c471862f16025dac41f4fd78ec65b6c3b24fc1882659e27bcd441000d3d1e91485e89dfb034c77e8ee78ef643b429f8541140e3b9a77ec8cf1dfa23a25bbcb7710bd3c86135920b04e13bf667e88d89cb709ac138829902c1389e6d3800699fb33f446f4df38ee61dbc18686c31c11369e2e9916c948f149cb0f851d0da20fec5234d638c6254e267ec8d50a5e3bb46344cc79326266c4b78999128a60bc4c083130c6260da639c993132e25bc4d08945163622064378c68898700242bf857d0c0e61ec150878b0aba130c0118881133626a44e389d3129e274424386952ad2230c46087f50f662fdc3a8890105aa042c1bc81e906e52206c3d888116575e0c4d348819116110c24388809117556c4aa4881af462bc2261c0090afe15f430382a10f161574261899b1352008c24385af27a6222a261c0090afe15f430384c311b1181e150878b152e16ae13485ab210e) (q (ReplayFast.packedGroup 6 0x88c66455e79c82326c42355a5861a1312acacbdb118620f444d8223300955ce3c4866315d555be0698055064a4bf434d9741052a09ac3c481491b4e1984003805f09ed543e2219785138e27444e995e52a171a54a55cbb7033a4662872d66f17b51c0e0c394ab0e065e1422190e511d11c0e46f88d900aa034ca55877f23de149c3b0830d0e0552ae0c380552556528647485e5aeea238a0c3c055030e470c2f25473ad3231c2872c52f176e20e451e88118aca586a262c52f0aca3d943b9431b882228420c3c0550bca3c245b880d3030e204418d899b132e24b44ce8913128a5a6411187cd04ee15944618e3f100630242628b3a86373c24243831b137e24cc4e0891925c2252c1118f7104ee200443b91a32d62014c31c88fd09ea261a18dc8e31e120c6c872947309ea14bc2438c9b180e211c2b287cd2b3d51ce29784871936301c423856517665d92408c81100a9439678490e48637121c4e9893d27f2275c4aa82230b862284426831a830f195c2e3818701c61a5c80a85f928e665244568edb07264c548a98023000e0ca4b9554738f12195c10c99411d021cca42cc9031fee25422f2c8d90bca216446f4efda30a347a42cd5210aca21622f2c8d90bca237a6eccefd1bb117962f2805501a651cc18694a12e5650e4a2054a180aa1794a39830d01a6376497e54738a5e64caa1cc0a51fd937665078dd89dfb1a84ba045e580aa2dc4474405580aa236a0ffc977129a27349e794ab11fd015646c8efd03fe62c402a85e511be50e4474852f15e550e6a1c930311d150e624393d3137a27349ff852f27d22f6a99ac97b301a51ca934d87313b117a62f489caa437289c759d6cd000d374e1638a0f0a464cc439f45e9938e26f44e68989226a27220ffc0550bca3bf40ff97850886374c2f44def99ee33b22f4d43f2a4215943b788c1118a1ecc633919912fe2734b3289d883ff07fc0698efd05da17a40008541141604a4aee45e98bca07fc77e80d305da4c7c75988370aca0154a1c87a7000a00049e991ab0d1a338caee812902324a2c0be91110856109c186942d067217a401088c307a232343fa8def0bba18b49344eb383fe3bf406982ed263e01542aa85e5051e371c11f84850252046408b8a0b251644441688a7d235610841868a930a2e013421384590756133442587f510f6230ca9086dd279e486c9fb41ff80aa179477e80d303fe50fcbc2878f0886374c99a960b0a5e1d3c4578a3d1d654cd6147906918f64cd48ab9093235a4cde11e82d09ba71e3c9e98dd29d671594b7545e98aca1b720ffc5e500aa3acc0698efd03fe300417685e9014a57748d69111061a4edc09c81cb2356149c99b53b792de26644cf899d1b26244a99bcbb7107228f4923d5210ee1422e4de89c313823be66c989189d6701542f281ff0bae034c77e82ed27a60a94a008241025e282cb5691ab2d9a080c346855d1ba213d46d091112a420c343bb9511118621a43fa97d31bde491c4cf4def890e13242ee93df0c5e110631d898a83ff3d040698efd05da01542f281ff088250e42f480a52bba46b409c911103960c348d58527106e1c0e2b28702906f26fcc5e89c28f4f271c4e5891b0c6e50f2381cbb7107228f436ed5210eed17a6b5682d1002a00448d6969a88830a3c39f9069093661fa0ffc0d305da50040978a0b1cbe5ab48d5842b084202ac507851d1bde001a02ac0d31dfa17a402a805d8baa06bc8b893b70dc6008c05582d12f02440202acefd01a63be471384671ba217a40698efd0bca62c477c873d00aa613c71386f900ba4c04233855d015a0ce401192071fa20b342248527194e086c16a872d2a1e19840ff86dc80bb119c2ae80ad0e7a032c02e8d7501de0b5463f91370a4e543c22084872a722edc1d88839158a6352233c0ad0e7a3224a72852480ab3be439e8efd0bd2034cb9a8e27015a01546e881ad0a4a102c945405581a63bf42f285e931623be43818e27015a0a94331873d0df2119c19c92072d920b34293855d05aa543c24387a70fde4cdc00683d3176e110441c8ac51d66014402a88ee8f4f1cf42de823d006201342438eb3238a211a36ed67313a5119e0698efd0bca17a4c588ef90e06389c05682a50cc65cd439e86f901960174a5084f728021fbc88183d308ea0fcc16a869b08165c7c29285270aba11044b789450de223dc189827d14ee1eec03e4441890e422ca9c8bb7088220e45538ac510ba635436e87a7106e119c84d88de8e07174c39e80d3000e542c1978702aa17556c98082a50ba6008c90384112a1650041218ca729221a1c1618afeaa17556c01180ad0e7a104429284492602198c15285d32a16454c120867b29221cb40bc8a7caa17556c01180ad0822149422492072602198c653950b0e5a0b0c0bc8464aab70cc40328afeaa73121c5fd551793a625fc4e68923230e2552a87c99712de25144d08c2d1635422e5db8839107a28f445a875321155286056849d003e0174a87823d22a635d4a50550f815a12740188deb25010176019805d006145c637281ad276d422e4bf917112a917a62f280d31dfa17a42de873d0ba617543ab97850f1e001c22180ad1ba6422c99a960b240214bca87951719120b346e88d750671545e05691010472102c0188deb0a49543e39e910308162edc29288390aba28f4b755201a35a) (ReplayFast.packedGroup 6 0x5b4004855d00aa1254c458b3d309e13a4c7581b11ec225844ab8959121a15dc4784b3d80aa05b400489fb8b06160414c84d92eaa09b21f4d5af120224dc791896482db015424a89fb02da1e3c27484e705762cf466783e9145e1cfc8708ff50aba5bac46188c5118e30246338863271e53049e2960b296a4e3ca6093c527c237b491a80f713362674b50967ea71f65944e8891d0c82262a91ad3e1298214bcb324ff580aa1254be7988c87d3548415787490c5a3fd41f4899b12de26744898945268624b27fac97512964b844998dc50626088c0c343e987d225e44be897f12da44d44bd43e9aa423ec4a2383e92f724e3a7d8c9d7127a274c491934312a9333e4fd816d00aa139c15d8b3d09d21e3c6818273199e1574676d3bb2dd5333e0b6878f00aa27ec27382bb1a060a9459e988d2452366cb7e80012d925aac8a94b41a1c21cfa59ec05509d205b43c789fb092a34342e485cb000e02b40348031106e41a414796af1577031402548378532340a2f4c525246a147a1f4d44705ba52fa15dc44327a617a4667952127cd05b64fd805507d24f4c2739521294a05b4b698abb0f4e20dc5b496c5230e0aec490978f12212aee02a84e72a4252942748b3d0aba59a44618c8d2f2105b64fd83e900aa125458884e72a42529427493d30aaa5dcc5b4976b02da5b142ae84d921725cd463881411fea09c20b6cb6900aa125439f9521294a2c449e9816d2f062aec02684df24c20eac1c3851d0c16001c293887b023e23141388b41061a47d255dd5211576270cb06891895770aec6768905124203dc143807f15761ef2676c68f1f6233b215dc9d5131a247c72182bb20b133b6347978f19da24420b6cb6912ee26f44e5891b11fe262407b828708c641640b6889307561efcb8a84dea94b4f4ca525791a172487c0a1577593826034721859ea17325dc4de89cb139223fc4c480f708c659fa59ec05509ce13a424a8b11311a149c29f854114162cf45038045075642e259ed6d327a65484b38978327ce487c3058b3d2ee95e0ec62897caeeb5dd4bc0c3132de95dd64e0980d1c861682b38d521138e25dc4e5894d13120c4c31a8878a17313a4273800d1f56137c036801d01d60b3cb388d231a76215c0b390b8aee7125439f8299241e4cbcb309772a65f136c1c3932f15a55dce14c920f092a1cfc27484e7001a137c03580232ee6100c1c58a07000e0534090935b05a21d042898b36aee7147422c853f09055bceb7989ceaed75a044cf576592f231c44bd573f98be2472b9ac9c113aa26344818577123d5cb65b489bd139627244c4891b17de22f482c570993365bd44ce520f865e483ab7ad4c717b92d064e0980d1c862d0243cc9c7139221e45ee56f393a224743478cecadbb25e4494890f159225eab6dc27504f62422b6cc9511282254c62f890aada74f4cb698950adaf1da42178a06ada725344a7894b12a65e3c4a156c592fa63144bb5531aa6224ea5dec2751779579e4a689510d1e254a1f4d5e70b9617241f489fb00aa13a427380072d5e14fc2a08a0b171a281c5728edf22a61d040de85fead5f02b424a8a27226e160426c84170062004c025568d826217fab3fc59f169a347ab3ec0ad092a13a4034832f00620b34b39c0c3009559a636e962d0dba347cafe4e75924a25444a78e751a3d599660995eb1315582e4bc890f12f6051c6384ff392a225044a98ff3121530be2fb8769072e281a51cc54114162b9409885f893f7015424a89fb0b0e1e6439f8da70eae001cb9780ad08ce2ba42c18a930046412c0d6915322020ba42058a390d0d27ee02a849515e630bc22189fb0e7d30be5798055185e1d2cbc2852f2bce174c2ea80072e5e02b45748a932c1632246cd8a26ac1702b4574960aac8f072409f563d839604fab05c55d0b06008c0d6915305aa30b4b7555e79a1a0152acac1eb032155be16591fb839a0c2a617c055185e23a27fac581152530be68689fb9b4227ec0568c2f15d20b44b968c889b435e9c7eb4c2f8ebe281c2059136981f343414c8da70baa001c6db80ad00d20cc45748b4b04d92bcec45805490b347ec48747038b8e30bca1c8522863b421ca8a41df86f20ca4851405580aa236a0c3cc0f0ee1034e8d682ca80ab077c02a82a101a60b843818b730f12061c4cd89bf13a657949fb8bb7098a2a9c186885d1fea0dca0c3c8d9030e21644de85bf030e26f4243805503be1c0cab9831d16ce2ada42cc48703be015415080d305c209043818789295a368c0c38b7315e6358c16882cb04060c3427a84c510b1358e6d091ac95e70b846d1805d2ae604e434e97ac90b327341268990863b1984544424d8b7e0c720efc18700aa1c0c5b981df049a266c4e389cf13a657943498af2849b077c02a870316e6061c12688d911be4f4c474852f090e15945fe88d709ea579caca86d110b1093646c80550e06077c6648b73030e09344de89c51ac6261a664c7890cc20522126c0d300aa0c9414a826b009a09a40a0870303be061c9e9824d00aa1c0c5d5c78902910936243862d0cc23f9c1d8898d0aca3bf20efc0550e061be45b986692ade33244cd89bf126e57944a7848704464044400884710ba230476e8cbf17b635a45ab824d03be2eaa664c8d911be1c0cab7818700aa2dcc47488e10aca14bc5fe85bf090e235c27a95e711a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec6d0407f80aa139c03f416d8a5e249459e88ee80ff0364331831502da015424a807f181e0a94274873f267e2c44666812f024a397c2eb801307160e1c022824105aa207cb06855d2c6e22bc51e8b08ac6f1d4c3a897cd0d264f0ab06c4951f56149240fc9d3138a241c4bf895513ae03dc13e881ea67f003424a873f0b0e369c99f553d960a230c46088c7191a1ecc4319349137a61944c353498a5e46642cc868d08b64d24011545d9b4e12542c3873f08ce001a99fc0072e5e02b42338ae90b062d2c011820f0321303e60780d8a65f25344a589431c023fba40fc313103d4b56b4b92d5226a25da607c8d900aa198c274831511be23a42978c0ea4bb161cbdb8006981f303c46a51f3827a1fba607c8cb119e2cf6bdc8c688863253447f8b3d12690c563bd91f280ff05b406c8fd500aa13a40068299241e198c37c8495098244546868c0f0b7a300499787c109be01ac011843100fe455c09781251cbe001c009840308de5b3402284590a4e0904361871d05aa06440a08315138e274c4e7869324ba327218ac4f9267e1d4c3d988c10ede1dc4a2e80db12ea0c541a2545d8ede15ac3b8933f20821d4c45a88b91812218c306861328ba5a944bb545d862a03dc2d083d513ed4cfe4e6899113ae18c42ef87d98fb22f3a03fc0551a1a0364607816d18024cbc24a87c109be01347ea84e900fe266c4df8979120224dc4e9907f23e23a1a03fc0551a1a0364607816d18024cbc24a87c109be01347ea84e9148e01fc46188c10f7e1eccb1b86d1267e2664b6589a0a67f4cfca2e852f226951764838e871279291e4ba89bd138a261c49989c1148e4baa3e0c299241e598203fc0551a1a036414c8c0f02da30049978fd509d2125426f804d0f8225bc4cc899d305e23dc4d0892d2d9603dc14187bd00fd1f063e0933f92fe4b764bb852f2d491f063e0852f2082235c89a88b5107a1efc83f963725d624d289ac74f18d25a5c3498934a08323d448192eb11fd1f06a3b8907127a27344c889d70ee23a1c318830d0f82590c1344fd58ef644520b6c05509ce05b2584d6452c5a1dca44bd84d120d0d3e47b89a1125a0b7452e416d91c6015406c866309d23b340b6800d25ba237c82083e91186230446388c90fee1ecc44188630f460d3c2ae87b3112e237a1a7c27331163b3424a988d0a4e1d141a78941161224a21a7c3f51faa0c4c2d0834f08b607ec39987310d1a1ae4361874f014a275c29285c32e010fa602a988b07d2237a820c8df01b23b3402a816d3116198c274800d25ba0fa446188c1118e23243d988630f4644d4c46855d112f410444b896f0a5e25fa44bc83d112e1efc8848018a26b366c293800d11aa0fd47ea910906260d3c0fd81910326045c0b381ed03e60b2a820c59b11aa3f5607b88ed18d2241a1f4c0d91d9a0fa441e88d5112e0c4ca78877123ea4a24a3b8903167b088c820489792aa2514477907f12490fa645a83e90aba03647668055092a62342938897061a5b245a048978ee247d4b4b947687eb2554634892487d3347c47243518e3a06420b6c4950532343490785c90b96001c05680691b6e00c41988a93240e1604b6340d986a22cf406c96d302da00242ae88971186232464688030f465c54b0686cb2ad65174b7e40d986a22cf402a816d0012157444b88c310065c54273816d06a25b4c004855d167a225c46487a32c1a3f5413988c3100659d49c78055118a319c1f48c09092a1d141fa80d9267e54f4a5a910d226a604299fc587267d3f3ec0e870908c63f3c4e2560d937e25e4ad7891d264224027ead6d300aa05b459e83510012157444b88c31006231463383e923d259d49c788c710c63024365960d2eaa4cfca9e94b5221a604489a8fd4aeab1d041fa560da71e1d243c780af2eea52d4ae684630b3e416407b88ea87d356dc6f693e707d2139ccb286cb2c195c56c0a8968adfb25dc4a68cc5123555ae4ab890d12c6461c49f435180aa139c1a84ddd92c225d447e89331a270b5c7c14897aad6225a667cf1911d9225e673954f0eed0d4644b805502da00242ae8b3d09d200341a897850f1e5bac46188c1191a1eccba38ddd199e0a943a48d132cdf5fcc4e94d138c5a050a667cddd317e5d5431d971486a31e3cbc48d0304e60d44b7588c3118223243fb87b30f46575ca928a692b61225e46f816d0012157459e96d31a26377444b896913a2339c2df921f3091225eb378ccf12f255a444b898a999f487c0a18869147a339c6678956acdf240490f97729bbb271cb3789cb2f0623fa689c00d0cba5bf4bc48ddd2a92344c46388632ee95e3e4b788f704fa2512bc4c65d054a204a689d549118a319ca90800d317e5e24baa908104e618d482b8d1318e137764b08975129623f449998c31bb92eee4b788f7128a24b44ad80f717755e269dd9548a10342044ac5775aeea25eabc1c977131255b444bc0f708c6225abb9d78931ae23fabaac3e912f15c56b8a895712da377c1ec5715999e420418883d8adfb1974a0f56d389d20152b57c9bd1386261c89d89c0ad5725bc5de892c999f1b2c4ac84631ebe0d0a59ec05509ce2cf4667805502da00242c185810aba13a426c96ab297f52fc53e56ab9bda4f9c0d89521271e586c4628c672c1b3d844ac9059121952fe5a58afea7cf3d844b04ded9ec2255a667c05509ce) (ReplayFast.packedGroup 6 0x274caf292749e6b4bec4e689d91322353e2df8d4e8f83015403482a909ce077c0a8988d0f823cd415d87890432198cc7d4f3580aa0aa4273988d03be12546d4865d145e13a40068e35064e0d7c0b381909c6b015424a8a2f24525b2457a806d24c2137c2928007014a291c1bd855b177710b42fb4af5803e007405580072cf206cc20f96828f83015403481df02a20aa4273988d245212542c396d315e60034285866323e5142e02a8495242a0544034988d1e8e142c00387abae5e02b457a450b948e5b521e0c55b014a3cd429241df85521dfcb3d82e723de13a450594cd0426077a0a8c069064a05440d0829500aa018c1348db7092a1cfc870811f000e05846d381e703da0b4c68483770f12139c15d41a18efe1d848f7415180aa01a414a8b5d00d60c946db8063092a1f0490791a70046001c20683c10a4a14740528e350ab61094214842d08b22e1c2aa87890432198c39940d9841e05440c8406980d200242ae80d900aa0684c5887ab1776142a799cc0d1bad142e274850a9d9b2584ca989748a17142c6eb88c310063b34a9f978f2fbd3b366eb88c3100637b4463886311821ecc766895712ea2504479890f04fe6102766cded1d9a397e2978e5f2f0d3b36ca989609cbf03dcbda4ded92d665844bf4bbb8f5603640d098b100aa01a400485830b02157433184e9054a139c00688131bae2eec46188c1191a1eccbe089fb2e8d2eee6eb88c90f462eec4cb88f7134260f44ad4bbb801a204c6eb88c10f665d1c4618c8d13f65f945dd8975129626f42df953c9777375c463886311821ecc9a449fb93a627342df98648f57068402a80690012160c2c0879d89b252fa285c979123a2404af282870f39068602a8069001216042ae80d90a161eac766877b0342139c4fd853f0a82282ca86847b02e2198c3b281c50e5e1b0c7b0956b12c927ee24a87670ec6334c0b880b90a46105c1c58d0c8f5713a4ab388df1bae230446487b30f46575c2978bba8343015403480090b0616040d080d88a1701a402a850b1e66142c72f80690012157406c80551faa139c27498eb16ce37b4ae18f611186256c49388f112b2243414387aa8a17015403480090b06160406c81a113f601a4a45805509d24f9c93994670a5e53620d0c77b22f6282c28581a10045397e02a80690012160c06c8ecd1cbe3cce27495672f5e4ab44b788f7050624b272fc6570b8e508c07186971e820e4cba7406980d2139c02a4c0f90de58da44bd5dd014a0c5240fd6131331182e29792d4862b5dec168407f8ba6104cb3086e5209901a606c8ee70c165b4c02a807f00d20c5424a873f0b7a29ec44b8c0f0aba2c2446188c71812218c40f896f12f24b744ba481f903e0fa2607c055092a2c4418a873f1dce62349148a470bae046c0908ccd25161d143a3842d084a2aae399872903d6086a523c38b070e58321f4c3e91311225e2de8a7b0b92172c555855d1612230c4638c0910c6225c4bc894112da243c31c960a912f225c40fcb35148e266c4ce8913103e251259ac9bf123218e4b584a478a5e291c2cd80f7301a240440f88ee9557172c7fa90e0912f001c44b855d1fe929ee4e9897f12462644a3b89d712aa18e460a8313298d182eb69805500fe01a418a849501b23b9cc4585871b4e51742ae85810b06182c53d899712de23dc4a2978f0046001c07b8313160a06b44648b3522a529ee555897912ea25b453d89769557225c55589bf2c5a2404af2913f0ee52aae6e28c0f25c2246455589bc981f37142978a47181e2c140a388c3107a200c83e9012981f253453dc00700463fbc98081ad0d1a454ca728686948f242c8a088ea912f261cb728943228223d2305d517000e008c36181ad22a6440434d840b0d0d0fa64c598311222461c4a14315892a1cfc274828f0bce472408d80070b9257bc8d68203266d01a606c8ee700fe0c54b69806911be10c41f4899b1f6225ba1f4c07f0c1625e44a0896d121e25ec92e863928760fa2305c16d0626182c49b890912564a2449c81470c721dc46058bce8c1714bc59e890111ea23ac607890280d35b4c18a80d91dce015468688d900aa1254305897912ea25fc4b6897b0a5e4bac03489768c1701fc02a8495112e182c49b8933125624e429792eb126a01a62e485cb000e397c056806924c21492305c0550c1626fc47e8919130e27041438639148e15742c085831a3e31c401188c302820cbc3df8f32948f26fc24a8a472d7217242e5912b14f5182e2de852f1f8631a448088f511d6240c45a90410da218e460485c90b96182c72f83ab2d71225e02a89c5127a248ca3b8b63050217242e58897000e1eec05680692cfa28f48f68f209f6326744898945130224b4607c6392685207e31c8e768863274c4bf8923132218e47d8431580fe0364b6988d900aa622c18a8c0f11be2d8c24a925d1b8a207c2ae988d1b3610c292ec94112da23cc487897712522166111859688633714218816d10b224dc495925d1fde1a34b9d485984463f0c16e885912023bec47a4c0f80aa369c24a85871cbe303a7e1c52f1679397e2c18581004659f40034c0f80aa369c24a985f1b3649725b1c9a1120e596449e89cd1246264439c9908903f2354297881f160a230c4608c8d0f6631a449b893530062d8c2ef481f8a5e253449283f516ce0b747e188b4862b)) (q (ReplayFast.packedGroup 6 0x6084299853729f6161c0d3800722a64a04880804a96172bcc0558a27285a147ca2a8a4125de0b424fdc2d5088627ec4b8897d148f49e44bb49fb8ea622d464691ff1889222e445894e81970154307879d0156007c3d580cb16160c3407089fb218654843b888c3118230243d994e9148e50b4b8188790836402a4fdc0ab003e197443c853329f604c4c4189fa961702acb64807101e216d4b0297032976101c210800705a6046487a40cb80aa183c3ce87ab003e007437a80ab0196163c6ec8af307422dcc5f0830d324a07668618dc50b8e13e40d785872a0a1a1416884850d1a0b546008751116a22bc45d87f7147a1e8cb75877116160d2477281d923c20d14c9e8944980326bc4e98991120e248c7f1895497c32bcc05596c91ef12dce57985c70cba2964bfd812729f6534a579c01d003e3f02523c5270a6614dca7d8c690ea6311c02293dd05aa04d412249fb8a4a3d5c20b85c90bf521e605596050a3e5c0ca5d873d26951eae27980548f3b02ac00e83311e420b4c7e896c9059a0184a7d96cd2b56001c520811d2e0611943acc0130615183e3be853517c23f5c8f782f1140e109c51985bb2c0a0f66279810c857725544a089531216595c6f7875880ff36c4aaf405580aa139c1ec805500fe00242ae806905761e245b9957309d21e743d58879151218b44fd860f148e5794be6852f27dd291e5238af3139e55a44378c9c95e7291c997904111ae4bac4b38175123d291e8ed8962916331ec39f8c0126a91eae03482bb00aa1e24274807f0012160c2c0829511611e7603482bb0f1255cc03f8f090cae470c3a482731e3d0aee1ec805500fe00242c18069092a1e7415d877f2cf661ec76284e91bfe1eac2938a0b194e071c1bc82a92ef91eae3b382f902fa53423cec07f07b20154004855d00d22dc43ce87ab2a92230c46284e90fee319c0069789148e54844cd8997134257044ad4a47a46e3fbca2393c51c32258447e82db23791e760348b7107b2015403f80090b061604523879d290d291e26c901700450f6602a84e700d24aac02a807f0012160c2c0849515e60f643c4957309d221e415085870046369c63d86e50422001c01b8d711bfe3c740f7837693f7274c4b5892312aa27344c88175120d21e6c658f612b6263ca1ecc06925562bcc43c805500fe00242c185810aba125422180232f0a50a41ec96d313f64e3c52395a9181f3bac4614a4793a6248c4aa89cd2d2654ec9fd49fb841a161cbc2855d1b4e001c4fd852f148e1d4c3a782d50d1a090411f8037025e37fc00b836f081607dc95949fb932256a44618c8d13f50f665798069255621e403f80090aba0f64601c937127a49bc49a43d9af0a110c1ec852f148e59bc620960687b3274c4ec89912a760f62523c8af147a56a24fec279030d21e6034805500fe00242c18581052a21e2458c023065708441958d0090f3008c1958db71e5e389a3e0c01300221b02285cc091829077e8a5874e80ff0154273807e82a360bc4cd407f80d205440ef87c100fe142c2ae87ab0f12015443c94ad2cc121e60a8805500d2077c3e0807f0a1615743d5878909d2160c24a88790b024ff44fe81632cc20c9c10888b103f21fc452390a32ed210b46584b618e8e0dc2523cdd30e8e4c32458c3270d8607c445882d52a560b3a4fec0230e7e0c9c10881a9023e07e416586c305aa22c6607876e90f30154034815103be1f0403f850b0aba1eac3c484e90b06160424a8a2f0cae470c3a484d910b2001cb3085c9064e08447418e810e620e5c0f897691a125a0a42cc0ad004600c418a80c322a11eae9c7961b118623144638c0918ce218ca5a94c1278a48d4307c99b28e62672285c0690a161e243e0805502a2623403f81df092a13a43d58b1110f2001439f811b0242368c307830d06520c9c036802324c2137c22385250756295c052855b085a1ca431697092c1e22c44e3891d129e24dc4c58859120122c6b7a88e48c1f4ff43c482cb05a60b5498a8ca71f5610941d583cb08aa1ca4316860f13362674c17969913321a4c458460fa89e4f4cb1b932f116a30243078bdd028e247a43cc495000e291c39f47ab80aa1e24274988d092a195c3a48e3506b20ca419398f90046156c5b097388a171f0402a8151311a48a403f8069092a0aec5178d0d0b92001c05696c90a4a0c9c20f81b3262a454a1e0c42d0d7901fe02a84e70f8205440348055092a142c1e0807f2be6160c2c08c032e5d0f0602a84950f56161c1e0869b2e76001a285c7c115e601a402a84950886142c2ae85810b06161c4fe450b95e61f0402a84950b0e142a1e0c055092a0f04c4647c180aa139c0a8805500d213a40d08329092a2dc49558b1100da0c9c3e083ab1d5d1f060348b7303be4e3c0d0830d2cf61a345b892ab2a4221e4a52923b2dea26320efc06900aa077c3e082e11a2a4c7c273957305763cd42854d218652300e19380228f83015403481df0552054424a84e70f8216042c195731e6a0aec32e8a2f09d2136426b800d0fde04c46908007015a008c60183149fdf24f44aa82231fdd3486b308327092a5984690820d072e064498a801703da02941674fef927a25544838fb184f208c279ac05500d255cc2c185810aba139c0ef88d9092a161c57989fdaf0a008c19381ad2e5e001c2e9841313fa1a2c34686c31e6a) (q (ReplayFast.packedGroup 6 0x2c2ea90943f313a238253dd79716ba424c28f4a039616280c2fb408586b60154065878b0c1e36a404285270a6629ec186832509e6322415091e9236d32261ec84452a423e446444a7b80aa29ec0424c89a8361d3c6249461133911b6bb68946810b0154065878b1b520d6c0428329064a0c9c279846d090a283cc48844488db289c51794ed0a390216513805501961e2c6d4835b0aaa183c0428b4100aa289c27980711a0e12145078d0904061114150934c888b23444719521271e10c49ee892b11da24bc43e83b1201110c61119825086226b44ea98a9131d10c6111902311c90f664aa893d0446274c4ec89d728ee170c2184085944e0a545a0808504d22d7424d8007023a4ed21adc0cb00aa183c222835b11d2149c29994fb262a5e842368329064e008c644873d0baa0f62644c30d2a0e5fd43468c458d865b42236d4fb2f423474b5183d886b701543078445088623a4065878b144e457c003846d111631141868329064e008c208952d0a42295434682c50d86112c2dd810b06b6080c51a8241165601ec4958935247a24da595cb2b13513116513915f000e0154474972b1a3a1a3416a82e109e628d4c1c8c8d0fee3114600c223237928d6480890503ae23fa236c325052a05248d38666888b0154065844508da10446ec8d2125f927ee1d8912888db457c513952d28721482222cdd90b8e14dca7d8fed034e541ca8a85132d0510366e0949e83bb04d4b4d41d983b23864923962d25c657f42228c4883b326bc4e989d9132225fc4eb81d912a90346a7d933a8197032c02a860f01a223a40ee888b081a50fc68094450e9e0b5429384671ba6491c461846d141e4c7c9c7964e88db289c28f851d014a577439f811b2661103644588e9081a1cf424d849d000e06bc236904b06721a2c977851b062911b624e849b2882382468e851b0d860b54a96868d0ea222bc51e877108cf58b497183131bfd1036474858707b2289c39f85271912119c4fd43d9800e174c209915f0a660ea46d68b872dc20f3a0eec0550c1e034447480cb07b21554a1f840d09361274003846d061a07746e9446d893a28d428d851108d928d616981a9023a3c8451a826888db126c1e6849d0e7a548429080a51802546c22d846d002e068c16582d5039251149ed88b5116e05040a68c0918ce4e3c3849712881b0f6402a860f01a25484a1f88e901961cfc206830d065e374c3b8828f11821ecca22874f05aa149c6e3851d2d66175a206c73f07b2034458880550c1e23a46f780070242047c1698271081a09a26f7d521287e01541c585250a3a149cbcc874f116a22dc6048c67293e37bc9c78bf5280a627448e4def853209ac279909287b3015430780d111d2369c1ec873d093a001c0d78def061a2a4c208952d0d161a3436181dd0ee2230c4608c8d0f6631144f68d799af225e26ffc1d712ed37be24e800700aa510468e80a50a3654b48fd81dd851e07721eccda70b0e001c05696c90a4a104454940d1819601541ec94fb1bde37fc19c80d10e7a283c095944281a301541ec853301a2032c6f78dff067200846238b409bff01541ec94fb0a6637fc39e849b0a22283c0d1812b05a2329c6a44dff9bde0c3402a83d90a66149c30780d1145e37fc9238e199186230460487b3293e53a463493dc9bff0a3ca8091b69bdf01541ec8a7ba9f6183cb6496a31681111645a8d011812251c8fb8942886326bc4d08991090e18d4c5143d980aa183c06880cb07b21cf453d830d141e111419c9443025a049ca9084311ba61dc4c4c94d6888b01543078a27061a283c24d83cd0e7a15545498445014a146c162951b08da005c09594f31a921a346e9d5210ee2230c4608c090f66527ca748dc193da4f72222ca270c1e1484a5d84450806370400881a302560b446a4969b23f5370600b86bd0bee17f48058119017e0b4253dc3d909360f3451380d10aaa032c02a860f010a001c68480a50a3629ec16581a30352005c011846d2a3529ee24d873d05aa29ec185969f23f600546a44a7b8e7a554c09698830bde43d43468a7b1bde37044e8894f1ba6273a6f7c97d128225ec6e9cd011ac1370653d938f1b8234043a84dc192a65bc44854a7b93a6275c2e18a7a9a1314847e882d3297606a408c802321ea100c35e408589360f345138055010a029428d8a0d1802546c23680170742068c09582cb039a43d2600d5412b36103614d9092810b289c02a852105a6283c0d48119023a008c790988304d21114037808520150f6651794c50a3e029428e8a270196015400385c9081a101cb66847d16160f6480541d9876218d4bc040d180aa183c2e380d10a6e53ec7f697372a2a541c51784132d92001a068ca2722be342406880a50a363fb4a9640d180aa34242428dd922be0e8451385c70196183c2c78521082236c46e0830d2766412c19c81ad286a283c18a81230d1a0b5409384f3218630040ec87511b8a22bc45d8a3d0f4603441a54dc18b8e5104b948fd105a619f450a4db195263de2684ca2716812c2e2fd81cb0bed032e02a860f0f3a02ac065888b11d22c2c6e093d32a423404a22874f05aa149c51396050a3e5c0c20384850026001c16682d102320c34aee87711186323444d82231889340645a88af181228f4a4f8b73aa42208a585c0cb003e007437a80550c1e2bcc5f087ab1616) (ReplayFast.packedGroup 6 0x2c5c12743d9859a0b4c88081e5049d0d6e0f48730869f001474142bd80aa07742bf857d010a195c3c384f3001a008c107824f07b2029415e82d506290af6042805521e208240ee857f0afa1e1c32b84f3001a5e2401182bd041e093c1ec80a50a6e15741ad904b2766286c0c8818d0d1a09cc093834f141e148c1fd843086b7021402a81dd0f0e195c279800d0afe15f4011820f049e0f64052835a8863236439b8431044623b449b892f1272014c77e4431928e253c4a1895128be1b443388883108d0d6e3c38023041e169c81f8730869f0d6c218896f128a0d3c58244319cea10c4695892e886310c44798bf1125110c684e88ca86b725fc4aa831329290af634b85c72029077610480850cae01548788787057a0d6c010847306725b2421884f307fa14cc29b94fb03ba4a9a218c4730cae1e1c27983fd0a6e53ec35c82151b1d0ff62dd9719021a02fc166435b80aa021415e835b04120ff42798431004610ec299853729f6311c0ee443b8f0e289c21d8897025a04d47594445944e06a40cf8eb2887744041758477177110c6279840d8cae1e1c95343fd80aa0d6c32b878709e60034011820f049e0f6429b80a5195d0f6610786570d72005c50d813122c206321adc78701c61a5ca5d973b171a0e8423b84f32e2d0af632b805521e21e1c00f801d057a21e437b85370b621ae439442bd81c62bcc5f094bb171a50b2104c0850cae0154878878709e620dca138749329208242be857f0b46008c197833b16820af463c88588677137495e42bd8e7e2d042e480ad0eb244da104c055010a1e1c41b84f30cae43c43ce8209004211cc9b684512e2e14cc29b94fb0d721ccc0e18cb914b60a5e1c083a08413015404290f10f3a13cc53781b7ad922d0403792bc819726bc4e9899113ae0af4491408580aa0214119800901f215f42bf88cf0c0e032c261987b12c625944b481d712d5032e02a823301f2233c150878b001215fc2be855d16e213cc00691e92f124e3c41380cb2a424934a2c81b7041207ecad6830d0ef2230c3fa8c092842121c1ad958917ee635473b88ea841308244d689ab0d2234c2104d521090e4f945b788c3118a1fd463395bd06b506de41395210aaa4e3c0b182d505e606dc10481fb03f20c343bc88c311821fd460487b32842121c1ad8d6127c9082610489a9135a515c4d54209aa42121c9f28b6f19f6230c34881d18fea0d6a065c5c70196074410481e9286a0de40848fec8413171c1b98371021207ac0f28fed0d09074619d86f51b6a0dc2065c5c714c20bcc20586a1256d021602a80850afa15fc065878b03a2169429994fb00460824bb441d180aa02142be857f019606643c5855d23de0744221888b11d22cac24384f3146a644c5fb41d180aa032c3c591ef010a15f42bf81990aba074492694ad064e13cc95195210f160f6414b83fd271e40f45b788c30fea30249ee9421090e562421898d487fb0aa4aab429785aa354c27992a3088a40f4a308d2516dd074602a80cb0f16376498a81d11b460a8468a94ad026a4d44120801703b302f41bc41d180aa032c2e3808509e6074428a873e83a3376498a85c70afa44dc381940b008e145c7f68109019106663c58325052a16aa065c0550196168c04240cb80aa02142be857f0aba0ac427c81d901960a5c9e99521081a008ca1f8b2b03a259a446188c1191a1fd4441835b0ce219cc0cc87eb10664f4c1fe843b0bc259c2206c0850aba0a5c06581d900aa1df43b382d505da13cc85e840d118659a2206d2a3191a30249ee8e932ca644ec4c1894317e223d214bc0850aba0764065805514f6110c4748b2b090e222cb7588c30fea2fdc2798a348197076402a80850afe15f42ae80cb052e008c549943f165623a4b0d840d11864d6464687f518124e3cb2f835a852f032c04281d900aa1df43b3876309e6281c21091371b960bb42ae952100aa15fc2be8db10a460b141358271052e09cc0a0938f2ed64f64a598c713229032e02a80850afa369c54980cb18fe1754a384a7b8efa36821adc99d139e517c4c641d980aa29ec042857f0aba1eac0068b0b06b64a8ca90961b11861fd460481d92f124e3c9f09421090e5624c6a8c5d2bd50766b0d88c10f66516495181d9081a4a4c3a696531ac23a4a206d61b1186230460487b308192c2e3d58055010a15fc2be8dc11b622d045859137284e52ecadd4b0b80aa02142be857f14f61eac5858c891b821574b0d88c3181253a4a4f88c10f664f744f6868d1a021d1c6844d019a021d226e0c0550b5202126d8c4dd15264af2684c055010a32242be8a2f0e7e17246848417226e2d02684c015026e38542ff4d018bde340439e849b093a4334c2985fc9a0328bc39f90690b92424c0118523065e0c543acc4171fa21d62644c5a9106d2c2e2e380ca94f71df4813876686b71e6424d849d0a2e14540038a5520965102065c055010a15f439f8f411b4e145c6d8408580aa183c065878b06b60214221943f11d2548453d85270a664c543a788b5115e302451e9247061a3544165938f235a50142798da3313a645253dc0550c1e021422188e906b6032c3c58a7b271e199c0a48aa31616222a53dc05501960214279860f088623a41ad878b05521d243168a7b11162c2c6d182e1025e0904092913096172cac24393d3287e2c2c4e383d7126d)))) (q (q (ReplayFast.packedGroup 6 0x7b40ab85d707160b2c28e82d50a4e1d4ca0488b4833f00743c383fd29f6067c105872f194e0b2a1d4c0d300420f3c0a5808500aa43c40ee878708764ff42d5847707521e7418681e903e61cac34688d1116235c434e87eb0a6e127499d48b191c22d9ca0496dd112f230c45a89ed25121dc23f5c01d00422e1c34e8007027e17548b1479d80aa16ac23b843b21e21e1c2d8844509ba029400b820b0e5607e48fd8d3902c51c667048b87000d16ae00e87870e6207a410594fb07f910ee00e90f10f0e13cc19796c900de09c40f681e705960b4c395810d814a47ea069c14b03ba021402a90f10f0e493421d810d0a2616ac38c879d06725b241fe85330a6e4404069969a8f3b1c4402d8719003e0af41e786f701c201748c88b872016440400397a129f516ae02a808503ba052c0868513249a10ec2d5847708e61c84011910101561fac168853729f646b40d38c472bb916ae87887870b561e7419c96c9081a0ff439785330a6e53ec419c1cb2d351e763c3801f0f3a038480585330a6e53ec2798747188e5a6c09496628f3b02ac20682cd1fa20b4c39782eb29f628fcb0245ab80ba46443ac91010e5e5cec6c1821a8a2701542799413051e3da48e4873f023622c2086c055010a43c4926843b0b56043438c87110a260ce400f80e10dee402c579853729f613cc02597370b0e4a04003451380aa021487881dd0296493421d810d0e221c6c38c86c30b560c343c384f30f3a181c01184510dc65c5c293853329f63aa4037874704da41a408b811d039e0b548cd410d8b56015404290f103ba052c926843b021a4ff419c80ab01c220cc805851329f607140dd82d09067052c0ee808500aa493421d810d0b560ce423b87210b621fae0558a272c0a5c0c28f8a410e7a1a12289c62d00aa1e1c805872f0a4e13cc34687590e06331ca1e8c913229043602a90f10f0e13cc3ce802308e6144c397821b038a00440dd810c8a2711cc878879d0f0e13cc3ac8fe90fd647ec086c10d05a2402c28985112d2a1cfc1c383cc8b57015404290f103ba052c926843b0c5a1e1cb6485ab0d861c6415e83fd0a4e53ecb51883300461b8c663943d280e21a44388a6715822edca10483389e61cfc0378271023e05822d5c055010a43c40ee814b0b56103441948799c0257f4189968a8b57052c05585ab043607140dd82ce906701544198473004520ce02a924d0f0e1cbc3ac8fe923f61fac16543fd89e60ff23f5cd6b147e001401187ab879a5a523acd3051ae116ae0a5808500aa43c492685ab2d921e1c0558be10f5601c407885b90b6a599c39784212e051c0e1f4896c8b57015487896c90f0e13cc3ce840d004601bc239827107fa1cbc0b08ca71a7110ee0a581dd010a015487887870876509c2d58339003e02ac38186f715e601741d29455000e5c8ca7d91012f411c0e9b6847722020b4493681c129f65bb435f45ab80aa02143c3843b09e6052c0ee90f12d9210342d582bd004611cc6c786e307fa3fa4a7d80451a4516ae6ad872b22025ca435f8fe90396577221dc14b010a01543c387ab254e021402a90f103ba052c3d586070f0e1e743a4827308760c34011847326da1b0c37184512e2e149c8cd946329661a4c2d582dd2471181e4d789a1139a264449e89233216241a2d5c97912e225b491e89768b4b26bc4e989cd247a264221dc79d0f0e5b2403782711e42058401180a51a7211cc8fd830b038a1cca206c21b0376592215ec01f17c21bda0a5c08500aa1e1c33184f3001a052c2be857f0046083c15e82a50322169c0fa8730857b021402a8787222a198c279814b0afa15fc011820f001a0af482583358b4e1cc215ec20f0cc643c43c385a7081a1cc2104c1cb0279052e02a80850f0e198c279800d222a43c4104801d041e0cd4152819103264ecc0a5812f2d920af2218d4fb2d990cd60428209041e007402a87870cc613cc006911503ba43c4218830d20964ecc50d87311ab606340c8845b039609cca7d86bf2676121419a4431810a0824107801d004201543c3866309e60034878843b014a5c6421891fb0b4a4584847818d039653ea2d2c7310b62168e22282ca8a8f014c4794431841e01543c3866309e60034218443b88761374a7d8ca71461137622282d28877083c33187870863286c206c01d004207c48b082d305960634052969e8413015404287871982082215ed4fb1d65082602a80850f0e198c279911521e2082419c802308e60ff429b94fb042a363c0e0956e8413021433180550f0e007c055820901c20af437b83d90b761ca439881c729f50f6623b85b12e050af602a808504120c343c3866309e644540ee82bd0d3a35c4bff9305090a116c3a48273066b0cd446842bd80aa02141048af300aa02143c3866309e644540ee874904e60af410a8183030253ecbff8a272c0a515439e8a4102450af602a830d01561e1c39587330d86116c2d8851f090a1e1c15e833591b2236c19a822311da24ac49b893500a60ec43188546866b238c3c38335150e637215ec947128a253c4a1894d11de2a1c1d8863119010826055801f0f0e198c279911521e25b245f080710dee03c42da85b92cce5c0c210872883bb015404287870cae08240ee857d0afe0af43d58023081a0f6482581e903de093c39586ad25150f661ec80a504061ae4691801708ee) (ReplayFast.packedGroup 6 0x171444bca0b2d461cfa442c5c5144e1fac0528ae50bf217dc617947b1067614c31347eb8a4232bc20e934a8fb31a7c2b399470bed1eae00486450b8a4a5c51c8a27000e5b3435a8c2e8f3b4424ba647598cca0ab48fc4721876240b238cc91f30ee0ff237bc6ad00451afec18898a83bb0774a3146ad8532483a004c05509ca00222dbc20305a116be51a89068b4b3e2484b400980aa13c4004435ba0960d6c19c45a396e60772261c5c30ce510ee31b8bf4879f27344ec897f1246364c4eb43a9880e10ba15ec9d312fe255449e89232d265b6c1118297828e061a127c01d0042283c0939620846718dc83241ddaab225e20e8c2231c49067eb39831482af25c44a088f30217121c5fb40f9a3ba3822069cd1b23f5032e11589ea810b53ec20b82bc808f1b2c0c3400980aa02143c380470466002407c88cf0aba15f42bf82a12386130c4ae896512b6256401189630c6216fc2d7970f228d011e02a80850f0e032c0238da305c20a84120810b064a470c279800d04060b448d6866301a5042e17089f306e6042c10140478196021402a8787008e0c341948325064e055c08684f30046493414b8473033e1b8c3ac81d100b5067e19a81dd251216dc4d5895100f6240a0abc0550f0e195c01184730afa016c0a58d8f0d5a1ae4a7d8109211d016e239857d0e62085c1ae94fb0b75011e042805521e2032c0238021003a13cc02d810d033e0a5c0ab86c30dca0cd40eed3d303ba168cc8a940710d2299c3d8942082af0214065804700b601540868021003a13cc878819f052e181c1e782110f0e055c316843b049e1a342d2837104e60ff42db83a90dee05040ca81f88b6f4ffc36899148b4b1a3416a85a4875307749e983a90b4664543ec94068b47269c24385a28b4b1694c1c45a3934e271c49a86bf12990ea64e789ab247a272215ec1a9058e2842127c211286611dc98a97690b5a16dc2d1419f852a06645ae96c900dd055e10887871ab61cc42dc976880b7084402a87870cae093cbb481090d723572023c08500aa43c40658787008e1b0c0ab810d033e4ff4279924d057a008c23984510dc60ea431687110e36016cb90931506e209cc1fe82cb032a1bdc14bc945125a088c14b46f7a7a616940ee88850ce64f4c7008693134e271c49a84870d7f088cc5143a9810a015487880470196055c3c3810d033e493415e80230dc64f4c23986c30296363c34683a906e209cc1fe85a5110a19cc0ca82ca8b4b4f4c604851316ce5022289c9a71312271c4a6958f12350ff6a5989c883bb077449543a98f0e35cc1b2874882af01543c38f090cae13cc00680d332921bdc239857d0296093c6c793151a8a1ae20a5c787042e53ec2dd836d0e91011e042805521e2032c3c38047021a052c0cf84f3249a5b240388d07004607443918157262a2d8214bc993133626045a1899883bb262c4a1898d159224420abc0150a66055a0e8c4730f0e3e6402d94fb2d9a16ec1e681092eee005a0cfc29509e62d7413490932411052e02a804721e21e1c2798149249a5b240a580711a0e008c23987310e52085ca7d86bf02af5b3420187aa829749345f0802308e61d64394410d8cc63564279800c808f01543c38f090cae13cc00680d33292011c23b93150296043445682ca829711dc98a86ad0d721c94a7d8109014a4294064410d8cae32e414b85f8808f1cc439482170d561ae4a7d93150212029406485bb06e65c0c02392c9219215f442c40d38f0e0aa4c7a40cb810a0154878878703ba052c069801d021a144c06586e503e207dc0f593d305960b5488084770a660ff42ae81570c5a07420abc7870e661a340ab85a481970154042878703ba052c086851301a643c406581e903de067c31683a927a650f466385df10e22b0458096168b5744041628ca7084214822d2d4770b490ea68b8805d2322174c8809244833f356c39591012516454c0088832819700841e7805504160b548808477033e1574065862d08764f4c0e8d3d7287a585c584961d03a2230a065c0550416440423b80ca84170b3416580a5015a46b4aee40cb80aa1e1c398872903ca0ea416582d50196055e381815716ce55144e34157a87a5874472410d81a6052c042805521e2077408686c30dca07c40fb81f504164ff43818157066b2d9c4704157a87a502446187712c2e58b443c923c821b034c04281570aba043418681e9066a1dccb1f88c2866b01543c3833487df34943b9410d82ae01542d381570aba034c01083cf0296021402a90f103ba1e1c1f7862d087651d400e802121e21e1c279833b1622372c13881ed03ce0b2c169810d0e5d10ee0d691912d0e0b4c056871887df1cc439481e507523fa4ab743a99ae20294169420b89e609c40b1d09305a5055e069814b010a015487881dd0f0e0ea43168157061a0cbc9fe816307de1c84468820b287a4c0c458420b80420f3c00e80552a962e1c00385b1144d058e197830d26ee1a343ac9409112e082a0abc3a90c5a034c01083cf0296021402a90f103ba5b240cf872708ee0fbc38c815727fa50f4a049407116a21a4105961702c6149c89a416394ce4f4c010844503f2058c0028d39082e0b5428e848510a21d445e68e012b02273a105c979121e24a44bd8ac91281055e042805521e20774b6480d3003a00840a584f30c0e01bc95e82710e7e)) (q (ReplayFast.packedGroup 6 0x3b244328e0b10025b6c80948a7914e24e26c1c94d1b6a360a6c6d5312bce088c6c188a70b821a3c43289ad138625f446091d4914f25ec4ea95fd123e08044534d8392ee4f3cb6d8c108c3708ac06580090c36149c18e88972d9250fcb2a874f1a9622dc4578887147a360c1e1800727c6121428882cd05a6366c0ca811d08ca55f49fa8c97207226726c1c0cb112e002418e9655287e149c3a788b718ce5b24010801f1b06126cb5992150719360e003873f14a214445b482cd05a60b540ca811d0c561b0c9859706863b363418e8f468c3708ac0658009144e34946d08007074a186c35b8de31bde4d3c226842f2202360a6f7d6550d6e50fc0048a511b622da410582d5220258dc201842f116e22bc22d8c67147a55f49fa87091da61b1cb444de3819600241158d252caa1adca1f8da1074a289c0038de3269e11342178521014a005c0d182cb05aa5a7cb1b93db029e526a6f1d655287e00245288db11bc63b8ca4d93c09bc750fc5b48dc1147e0c4c6e9d64b0ee13686010801f09365acc28e461b801208ac6928a270196001c1d28da1269e1134b6b85210c360bb46c1d31f0415186e1d5873f090a360c329861b1ba53766499893b12563b8cc234dc1928e252c2b28ff29b6b24d4111894c9b071f640a0814f1a72056c16a875d0e9209cc671868d1b063b8c76c8db5135a4fd42648a8d2af936d66e08db52bfa3f1448f4dc1a79e25341118c109b43289c00380cb001229446d082ed041536861158a270012001c6d08a510196370430c84510a42374e6e987410ecd374e17782c7231d37061158a270012001c6d0862b1a72281c2018459084e4fca6dac6c71aba1a3c6c14db182b62f94672826908a259b26d0c009144e08ac0038a51001e032c1d28d25003e1f64458862317c6050469c85210d86112c03a82ed05e25b5c02481110d1a525c1398d83947e3574b6c8313030e1dc411188c5126624ec484892b1272319c7444d5da79e5cb2692ca270dd6457cbde422b801208acb648fa904565b2406580091a4a3d1c6ae86511a8a35641dd80071ae71cfc5dd8511207e1bca6aec0cb045634947a38d5d1ae645b41e44d73acaa50fc293874f00123564329949a98e731cc4964d5d801235165f090950045349611596c90f1e00246928d450ca21d246ac83bb000e1cfc5dd86f321a2137422280a5059608dcb4f4d598c4e188c0fa86f29a8b35141e48383093614726a2c4810456032c69286b72d9245b441d4d318ca6054c313483b8012001c1d2873f16861bcc26e844521a2029428d82cb085e20ea692d6c900122f848af8007198f331c7044d09a6fe55da683c3c91a0355dc663c6ed004508ae004822b19231734640853f1913311c7d44c818012289c7d4422b912e08aa617d87d13852ee64cf86c713392c5e1898186845708ac0658009144e2c5c5dc86510e7e126c0038bbb0de6111486882cb05de444409f4bbb8c4a056408e941700451d6632890db02b61d625dcc009162e289c11580cb09021cfc24d83c9074a001c5a186f309ba1114868851b2dae4444b1e4b438c5655dc08e941694f7056c5f2875999ca09a4379829b20d908ae0048a7b112e08aa18ec53f140e282c2a089f5034e0c72115c009150e08ac32980cb144e2c5c39f84850936001c528814f0756189436186f3003a11140f58f0d05961d6416a8b4316c121265dc8849156224ba5a1cb4316ce23445dcc223109224ba5cdc9a7109225325b0c96f12e225d4494894111e615945f84b4396862d845c3c993132e21244a24b6196c22d9a5b9d3f52ca624ea5b3c9a51266252c47e831320552d865b08849125e23e41898eb6909315944244b61928e25442b285c1268d2d0e4d393cf129a316447f4b4187d6064258bd3bd0d4a102c3b496250a412c2e3538768950f0a64677422b801208ac53dc5cd1f52311c29f8a2694831b1cc23422b8012225c1154a3f92ee25ec2e096c4909321248ea4a1198c626323d5c999134e4f3c7a7422b8ca6289c07c849b0a3a147c1c180ab036f189c8b0862281f30f245288006819700242e28d0d001219142e287ab0f1e5b243a480f9003e00843ec88b1036e0ef427a80cb168a29440ad81170dd6378c15741b7801219143a484f7110a0a9cba48e291b36448a07cc0090c8a1eac3c787492d92171450884f501f206dc157873f093628c4b94822b073a2eea518c6450b8a5fe46f1422bae520e743508b9b2e3d06deb6486450b8a06dc86d801d17c21bca07cc7ab0f1e0024b648a110c8a1714a3680f92452366c51883c10bf217dc093822a94635b2468e8007049f0eec1c98b8681f35b2400486450b8a03e43f580ab0046093c0a98a2f0a3a189c50dc383000d03e6b648be122be008c07c80069423002432285c522da20ce2e283c9106629623d5c0090c8a17143d5801f00421f644588a11077a4c4c2258a1b112e4b4c513839d0196281c69c4a1b8b8a28e40a794689423171444b8884916311442268622910b289c28e849b30a6620a3ecc62508aa189a3d5c0090c8a17143d588b10fb24f5444247d98c8a171444b87eb014a2b942fb87d90ed122166d0869f0ace22143af88ad210e1a22458c5c5147222143f580ab014a008c572824f0bee28bca6248858d3e3c942fb87d9873a281a3d5c0090c8a17143d588b1110a4f543ec48b18012) (q (ReplayFast.packedGroup 6 0x3204361845907564edc75f8d071a8b170455b4d0785c63d4cc634c81947e35743b888c3191a1fd42ee85c1318d311e506852096cf11442268be4941b14fc5058a071093068c168430580120c1439e85cd141a32040568671afc2311a182c67100120c1432286510196322c0028001061a2124508943f2caa1cfc24a83c91a9655dc31580ab023a0b4416a963707de22d49fa975b191a20f489d95c49093002418286510c8a194c64580050002032c0d7873f092a341c05582d125de186409181c9027e16acb9e43058196322c54980050ce20c340048b73065202ac3c7873f092a1d2413983051422356431283c907c2053c08b811d09ea2dd4168943f079e0b543a893ab115e22ec51e87a31ee64cd2182c00916e602ac194801d15260c340d782d1215a0c14a168ca70d110c1616a878f00121d241398495090a001490b840b2202324497783050d8635141d583c909ea2d845c388a716ce14bc424816c9a8b189c528814125a61dc446188c110061ecc1fa82570e6e36d41118933127624b4931893c87eb25044aa965707e932463a48005000220cc27a82af14a2053c09383eb03192dce0db8b4b14ae1892338c0091922032c0048f41191600149f18d0d061628443388651079255dc31580ab023a0b44503853f0a422bd63a08a328ce3032c0048c8b27c60c2c508862516960ca40558670942307dc37946718012032c6458d0d000a4f8c1858d5907922a4c1868141029e047416882d505da281c29f87eb0a420fec6c184f516e60aec363868f088b1704206c6712dfe1dc2185d2d1034a06bc3b482d1014a27d2065c00901963b9cb64830b092a3ea49f18a108617032c77396c90012192c7d4830b003e008437387d9168a188c1e18447000e38240a7815b023a34e416980a5081a1e2439883630e91103616a83ab0c96103466d86b90e7e12141b29637116a22bc41e8a3d09520f064c9899712de2c6c4a24365a7f227144d7897f12aa45e4264430b9dce5b24004864b06161e241e08b97004602ac16681490e920aac1b292b487831e2477396c90012192c1e08007093611149148af5036e008c1dd82110dd21fc2185cee72d9200243258a11000a2e5c5dd80230dc202ac7e882cd05a6046408e862707920c2c00980c7195d0c2e185846515a20a9c515c07114552b4627a8ccc94233b9c6b344458a3a147c0558a1b036d0f06b648d451ae2001c0528a0f15a10c762e085e085c727044ea8a111391032e06581a105c65b245068d0c85c7002406581a12d922834171844507820c746b98da10fb2194c3288885059a144439f4da1800a2dec0d08d39029e4c5421288851b1b0ef49694d73941a00245078007242a27a61e189e88783008491486450fb235cc1e085f90bee045c21481b32d8135ce3758e090f2a0f0c0034a0d9f520022222c2e30012032c0d092292d9211141e08a0d1b1a00146b986530ca20f244428b43059607c43794d739ae600226c6c0cb0342359eb6494c89a4b5954a4d874e99130aa40a9820d0315283632285f90bee35641bd8429000e4c546b3444585c6002406581a1088a3d1c6a244458342351435092fc87cf1dfc57642e38196002451383a719020b8c00f80211a4a368400383e7088a14742908485014a283432883bd168a1f646d88a510d86614c69c8da305aa50fc5f88c891a9658dc2e088b5113632349e885e3127618f44844c89939a27644aa89232c5e24f25f8c9c11356275cbe694e0941b0e9c35b83a509ba194c4428d390596068c00b8897885e112c223862a910b5954a1f82d5293658da3acc983130e263c8e7898c89bb1f6469c9315085e112c2238622888b008422888b1080611345f28653262a448c31543e79b42289c00486450fb222c4c298d39110a17ec1ce931485c7032c1d38a270012111424d8897000e1d6435b8a0d0ca235645dd86210de607ac86881f109ba0b2c28d82e1262a0b8c1f3813f05520642506c0cb074e225c3ac86b7088a126c5138481079220ea3acc009088a126c5138897000e032c1d384850c8a20cc51887eb1ab22eec27a8759014a0eac36186f321a207c409582cb002e0b541ce8b730bee1a3430d8a0d1326265c4d08bdb10de3582506c8a71ac222d4457883d0fee1fd451e8bef13d62834af184a6941b15947208c0111f927aeb2b9804914f4fe44d78955120e2fc449e461b8c36267244bc44501960e9c513800917c2331c50644458196289c004851f0156008c2228fac8c3727044d5919313ad111622296cd05c60b2a1d3c77f23dd032e00480cb092a0e9cb6481fe874f002406583a7092a14fc503861b078e137c63c8fa9112d186e29f8d0d0b9a32221d3c4950457289c0ffcfa90e7d032e00480cb0b9e174400380ad2d92289c7e88a0a819708ac010801f0196002430d8651077a2d1422581ff074e5b24453800514a22dec96948a7941e48544f543a7912e07fa15dc9c1135625ecafe89511272481448141ff84560024010801f0c3619445a2844b0dd61b0c3ec814111620ef40658a271b42147400384851b6234e452882d525a60e9c21588a723561e3c3cf943f279607fc15d8d8d1bc625bc4ba897f279225f26f1c1ff287e0c4c1e783ef2756364cb8e4d8d93ae5f34afe919a83ff26640ff89bc914f36346c196d9114e17046f18223127624a47e389089bc7) (ReplayFast.packedGroup 6 0x1f2400b420b8fb2045c45896c329f61372069cd2519160014004805d01a20aec010801f0c1e034c32986452c661adc50985ab0f924404105833916ce0a3c290823f048204a44ed47c988061f222d5c00900ba034464580d30c8a194c31682bb0c1e16ac518830d079f0f3c6e98ee3287e592c57389ed116a32345684a7bae8626b2518c15b0e8e09a22d5c00900ba034400f802119163494509860f0576034c32286b7000a58cc3288653067216ac0d1964702460b1c290844d08a218aa0d1c2cb059a068c052851b0f92005a2d5c5ab1a71284ea7d851103465a8c16883390392056c9ed40d39a4a322c00280010012017406882bb0042007c30787d91162053c0ad8117023a0ce41698d390a22284c51880d30bf1284e35b84f1074a16ac3e491008b572da416a943f06ba1d4445a8c8d14264b8c2d58751116a323467d85e328a1284e5b48a129077267ca0d8431939624144909909131d0f665df8992860b36d458942bb988e104437597f7141e53ec28e40d180ba002415d864b0f0e03446458001000a2e5c01180ab0bd212543a484f109e60f6407c83c90c4e2f8c08e82d105a60d4c07082af0b7614cc88040d18c961b84557883b01a210c424a83049077069c34e86848577017400482bb19160014692849510761e2c5768b870c8a19441e48b43004649f4a56964714f52d0e0028001003a0ca43798b429077349424a8c8b000a0aec0048b9b0ca20f2441d8a7b24fa007405586f305a204743154a7b822e04645f0862a9077349424a8c8b000a00245cd865107920aec02e860f0c8a50fc329862d00020b5441d927d003a1bcc5a18be5061a0d743a888b5191a588c509c5ab142520ee16a8d25092a322c0028009173619441e4805d0c1e0aec32286b7287e194c3168001022e072431594fb0d86284441d8a7b08b60d743a888b5116e22bc6468c67147a1c249718ad097c328441654b9b9a4a002402e84951916001415d8b87860a3562568c5ab0ee10d761ae89548c0f44ec49545ab8bc63afa1aec97f06260f3a15dc00919160004002835d0ca24f8c24a83c91a02002402e8c8b06ba4f8c24a86510c8a194c30782bb152606bc002800101560ca416882d525de1b0c30c8607024616ac174977e86bb002402e860f19160aec0d78d25092a2dcc198832901560b4416a835d0d862b445c385ab2e8244025c3c005000213c43034a1394262e1c49a4a1394262e1e3b888c129ae1ecc34a8750942725dc509894c8c0f0c3400480f909e6181c3b888c129ae1ecc3a88695134e24d44a6902b11fd2b460048495000a0004338c4f110650d7624a80050c460c1627883c885772f84663405d80120c14773805d0e7a17442e68fa9015a289c0658525245200842018c80819702b43388a2680bb0024182864b0196322c0008005172e017400f86e716061f645a28623029e056c08b811d269e003c19c80751b461e24398835d06b20d5416898ed09ed017602e8009060a192c6458b97000a3b9c065830d16e60ca4055873f092a0aec5cd83c915a231cc648910105d216ac23a821b170e18843964b8785aa18943618b869923000416881192bba004c6cb8cae98e73b6c3f5812d0ab60314a354ad180020a940928ad09737192c31186270d86045c08e82d105aa0bac52d8b878ee223043d9963711d10aee64580cb15260c1477380090c962dcc194873f092a1214055805d172e00141868b9b05a206540d18119023a189c31283ab07921b0c15d821b18e6237c3b888c10f660d943058b8712dd31ce002864b1db635243898c908577192c31286c30c4e0eac27a8c7306161dc415d836511821a4c2e0962898e7192c31286271db62dd46a483e30e2e06325cdcd9b195e29ae0098d9880bb322c1828ee70012192c065830d00ba1b8455781af1bee311c31283ab0d0a02945b98a9302821a3416883290e7e0b542428495173631cc64a8a6b135d2e6eaf18a6b0ea20fbcb2b88b5100615944ba90cf126529ae9fc8955127a25fc2648c05219d284e5098770861725dc5cd89bc860b0024182802106161cf42e785d10b9a001c0568a270a4a107c53592291903156c0d980c722a529ae182830b0e7a00242e885cf000e02b4292844d08a2485c2e28a2716f6107c29385cd0b7a008400f80cb061a281c8a98d6b1a7e0ce49b989eb0ca6194444b49eb861a18a40aa92d3112f4edc44b941b090e29acba1489796d24edc253883f14461f542ef8ebe8fab1f5441c430b860a032c1868009191600141858c81064a34942428495188e27ac32986450ca258cc35b88851ace368c094811702320b44945851b0a22225a4f5c009188e12542428021003e1f640a781171b4635746b389eb1689359e68396552c565f34b2b8d4b0b821b1c3b881d11bb1357624a84850012620c98989eb89ea1b0c9e58771118620f43fa956313d6565cc9485651b15311e2088c469a4b322c9f18008881b1704363840c9a0f50fc6924c818616322c1828021003e032c18680090672056c5b387d90ca61914328873f090a1254623943f276e59546a58c952bc25f342978ef912e9311e3758a548617322c39f830b074e1444506430b8196322c004873f0616121468683050042007c186833902b61f6431686530c8a19445b38c4705920b1428881230ece1da43a1868d039609b435d804d084e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b2c4b3488592ba503449f8bf711e1055e0ab896e90b316a43a4461b8d1a17dca1f45ad8dda1a2a286c5250a3a02ecc034457ae6a25ea1adc96f122626044cc83058aee23da0d4c3051269067e1528b4082235e2c08841998b82611a094d4510691032e4cb9599133d0216004805d035217442e68085015603bc29b40858012021432580cb175604a406580851dce002432581a90b9a17442e7805d033216047d48023065e4e320ccc58b1ba2001c229844908ae02b49038629034648a40aa821b208a329c396412981960024042864b0352173c02e857b0afa13c492683c90dd2057431440cb8012021432581a90ba21cf402e80cb02521e24ab98a890e920aac7d481990b02136442c41998b16374427b815f0c9904a606580850012192c0d485cd0ba201747d480ad141a00843748dd109ae18a45a5861a81970024042864b00ba1e1c065850d2499032e004805d010a192c2d387870afa0d6c0658023153e07945bc40cb80123ea40d44085801206a42e685d10b9e02140658325052a526400380ad0345032e0948085001206a42e285cd00ba032c3298651033216047d480ad00460c9c18a81a11109066600480cb0ca2194c0948085035217142e685d10b9e01746e88007240e149c683967b05ce35ac8a940cb801206a42e685d10b9e0174065858109ae16b2065c129010a00240d485cd0ba2173c02e858b1ba2001c2298457015a481c31481a302be0aa4576907306ae48a40654129810a00240d485c50ba21cf402e857b0afa1e2c0cc8aed09e601cc7d480ad2402008c0188da3033d021600481a900ba229c30a8fa9025202142c08a6f2531021600481a9114e02147d4805d1ba2481c0d480090b9a19442e28fa9015a174402e8dd103460c3429386530b7a225a509c8fd11ea290448141298012229c0d480851f5202b42e685d1141a0c5416a8009035217147d486530b9a01742ae812905da281c1778a1315ea44da518c8031779284e5058d9a941b0ce40d14085801206a445386150ca617142e685cf00ba15f45098fa9015a008c18a80ad00464b04506832f14d62a7c7e88084942701742be8009114e194c0d48fa9015a008c18a805d001206a42e285cd0aba0b545068129a87e04a2506c77d0a6a281c4f5ca33226d229e02e88a713d6114c26b858a93d700240d485c50b9a17442e785bd00ba16b401085810892115c00380ad240e068c2938b7b13d60ce2453c009035217342e885cf00ba15ec2be84f1079216b62d68b4b142218a22d6c5ad004618a4003861b83da2a7a2d6d65d03e20aee54f8006835301742ae800901a206a43258ee70f12137454482bb0afe160c05580ef0e7e283c0a487491aea0b4ca208bbb05560d8c16a9315032a047436184f70b5a3b6c313847507561ccc346861b0a2e4c2c9e145ad914e268229bc01d03450aee004805d0352192c26e82bb172e008a15dc0d1001206a4325878900ba13740db85ad0b160f145b982bb0a6e001a2d6c4dd2cb61436374821116f2356c2d69768835301740d480ab01de1434a208c8a907727644d7899121ae271228bcc2d0edd143602e81a901de02ac2c1801d01a200240d1801d003e1bcc0028b431ff62eea0d4c05d0012143439f849b093a12540d48007188e162a0d4c517092a126c004857d0352283a3e4d1ad05a11436068805d00121f240d083a7064a0c9c28680232cba2834229903709b91f2602e80090f92194c32286510e7e126c24e84950a2e001c0d493ed0afa047444282d08f93017400484dd00462dcc06996190e7d034602e855d001203443258ee709ba322c5cb80230afe160c05580ef01da35d416994411776339416a8119023a1b0c31383ab0e7e12143b788c10f660d94b1b87510d1a3a9238cc97f06262552307c94708da132229bc0d3153d137622984570c450346068805d00121cfc24d84950a2e322c0d4801d01de0b4ca20811d0de63ff20d4c02303520b4c5b981f70ca20d761e48df882530d740948750879f1d3c3a9869528c50aee2c58e99036d082e07781a3a5ae0b4a0a5c1eb03ce1892094c8af147a55f2069c1ed03e21892068c05d00124fb439f8021003e283c28b815b22dd032e0d9915280bb002402e860f01a21cf42e785d10b9a034c32587870252052c06580068297001c373805b2d9104a63c3864b0e9217342e885cf0e7a04a43c3864b0c1e007c01080070dce11ccb64936d067209841318ad281a7017400480d10b9a17142e885cf0e7a034c3c58aed0252183c00f84e5000e02b4b648a2724020c9429b8da309e6012cc4440d3801203442e6873d01a604a60658fa881a70174307800901a217342e285d10b9e1cf400f8021000e02b4b648a270a4a0c3419c8451089a034c31686530c2a4b041e740d38c5209842d9874881a3017400480d101a6192c3c386e708e622c43988729038e53ec2dd852109e6052cb8c40d38012017406882bb0c1e322c0028d25092a034c3c58aed0416191432896330d6e068c186832509e613743e487191b460464094928a8e3350fc288883b0d8e1c64771483b8c5a1dc44618c8d1006178c2d5c9350a67269c4a686ef11fd144641d893a89bb14cca7d8511262a21220d1c4dd0f924c540d144ddad4653ea105c78b000a00243ec8749022e04742789883074a1adc105835306b2073c16894fb014a) (ReplayFast.packedGroup 6 0x34ae8df95931a5548367e8920d059928c658283131462230a9a6c94b0ac625229a5c7f70c054d2691b957d1186232440187a3267e404c12b831912ad4cfe99f894aa68f33a4aa78770a67f249447789411e7e24fa99dccd30ed14cde499897512960c4c5de53318e12224c6468c50a65f118c3478708a65b26d42b189bea64b557400b531392c225646098968a61b014c83b530b8ece1a9c66a4825904a2b1497a5305822e3912981c999136614a44de52fda43226ec4e2852913414bee4d989bd25df12242949212a5db1df4975c7650ec60bbc66a52dd8a4e14a4c608762a5af329c99652d58ca61d22968c84725972a9c82d52c98b9a4af63298b42a56f055456f865301124d6a5d2c08308ca2e9463d52b58a524e72959cbf5117a33a2956d53f276d4a9e4a3895d271225c2948cebf2ad935f64ae893f12c2249c6be88f0a5170e0c940c8b1082d49f6076858aa4df06440c78213027948ee2e28b0f13be0cb452b4cf587760e4c1fc43b9802e2b9467a438f871e008c1dc923aa4db10b42a9520fa4c6483c25352638912121c4d1526182a608340c8525d877a48ee23583f8a46b26e44e19077135948ae4d989bd20ee269a910c8b5242f20f49ce520fa43214a44dd5209824a05340c746478b8a191c2fb5205825a43528ffc2a11c0947ee10d81e503d20b2a8fcc2f70efe1d928f9c77d0eca1d8c881c5491fc12c56120910300822c526fec5c50c8a1f646fe51e1aa9a339a8edcdd710de575a828c2dd040241441a451d5927e46d449251bd8b8e3fb42fe8135025a3ecc95b51b789c200228d7c1410c5146462c084d71ab143d64a0897711e6089c87a5187b0ea095a8b8d16526ce22d448f891b122236ce646913a9a2f345c4cf469d8d3a36cc395516f826a17e28b6c6491f9503ee06680faa2c723c46008926a2a704b49c2481590ca205412b5151a9ba249a7fcc5c11ff1453e2e08976a2970f94314514792c25f8c49347e58fca256a8a0c65317cd40b64b7897512f6255c4bb85c12059345e68b89a0a26b365caee513187060f22895c9a1133e26647bf89810c764b3287ac97112f643d45105129934a252c4e0897511fa26f411381d321eb17047ee50619326256c4a286f120c260a2873c84d099921d643a8c14a1a302ac2f44e278f662034be08e268c8717143218622a19b25e44c590591239430eb558944a17f55d48554ecd9d9a26fa631c97518c625f2804d00912d142f608e815ea157265c4b7892d1e7a23da852c951044e259a84ec9910332273284bc5d118f5421e0de81b2a0fb05549ca428d80c20a32836c967061e2542826cffd12cd401e803897aa08303dc47a503f8ba2053c3ec50399e1a23da816c97f1282089c9188970a02f405c4b0479390f61e4a813c2d926c1405e4e2894b138225d44de8693271140562e2929098c725b46318976a01325844b18c6312b1401e4b6913b12ed3ff64ac913b12c53fee90b93909feb17046514fef89360e0c9154dfd8b8a37f27f1c6450b8a06da7edc5cd0ca61bb27ebc9552cae2bf2184c37106ee4c5453081cd017e0c227e3c9572ef224a27e2c95b1f833c6c4d04f9991d64ae44854acd890e200c3fa889b04ae3d3c2de8acc9f2315e44bb4cc3998625827c4c9c1137a15e448c4f7fad42267a68dc7671a361d8a7bcc993133e2604803899a9eaf26fc4cb898728be26927aac9832276269a7a9c997176e26927a3c039097d3cd600180a900453c7678e85249a0f341c5e64f25850646fa78fd6fd12c522ce4e589bd11fe246ca2888b312ed14ce29989348cbf197c9924c81990225da78ec44d070617a2786c0f704fa425a6edcddb12c93bf6b938fe125d93be64eb85c113993bae1dd838c8a672534a9485329dcf24e449d8d6112793ad68af851d0a3e102c04f8d711d693b66247851f1e5640ca765c9a5274626f2759c1410f250a36146826a9b0f084c6c34eaf842a04bc0c94ea9801e024a713ce27127904ae2e5812b0bf13a4e57280170ed207242fc4ddb926e0b6c4e94d1b99c63dfa678ccf1215660246ed40a9815217a2655c5c5116232ac2fb8d1b140539d64ec892317ea25fa720c9d913ae443c4e64dd39ba618a2661c94b198625d271ad55512c1389e4b5949d12fd38662e789e900453856499893b17a224aa705c48f0a7612fa6ffc1530c5137e601d8fa89bdf51ac17481bd05a1378e1c18dc89bb30f243114dd38b9e0f22680c9d91a0225f26d8c5cf0e7d36866568fa89b3718541364d998b822ea26c5c5d3000d360e6e780069ae70a044754d67891e3d526aec2dd23fd349601191612b29341e45a87b30fea46c47014d01920a254c4e189ad12d233eec319220998f48dc45a88bb0fee1e8c8a79524995f3d643438f590bd61a2a648c2a52ea521d643a9058990326f447f894d12c62f244d34c7392f223cc4b8896d121e2eec4a04c47abe22592616c48f0a765eac3b38fdb218e12fa5f0cbbb07621cd45e04bbf8c6e31925ddc3b1028e09fc02991af25492e6e26e88b10a491bb637690e6970f0f240db4b4b94b23a0c09b801507412d0e0aa829923fa33ba57ac9af03a6241a568c9272f26255a54fc6c724f226aa537c77d217d29064588383036d2166329815505324a6c0038a0f0c4e295c1c1826f10b24b2a453d35518f511164bd897715ce111244bd40d12c6)) (q (ReplayFast.packedGroup 6 0x192c3c384f117ce139454480e900ba03442e891d081a3192c03a8787284e2f9c54484e509e203a402e80ff0d861d2411d8237235a2abc13984eb09e604e45c2801530f2072c2de873d302e1ccc3c085a70b62147467f84e30dce0344752864312c62564486896b0c7e3284296895e8dcf0b4416580e72095138e18682cb1bbd03fe31186290ba2057c8c481e703961caa074c3c9269e008407f405d8c961e1c2758be7284e13942798a89155e0174271808519fe356c36186e70dd203a40d1830d1d4a1f542544ea5928a264c378899521062a343b840e984065c641228ea5194e423c074858c9ab718a40af81e703e607b46ad96309fdf057c31444e38f02192c3c3942717ce01745c285bd155e1d2413984eb09e2139427980751512034427194e30c87377c4f282d912aa26bc243864293cb25c424390f489c7258c4ac895b121a25ac4b3940d0d26138a068c0750c961e1c55784f117ce03444b18959121a25ac4b393610d2618fc4f240d180ea192c272878717ce13c42758aaf284e2a2405e84f30e9209cc0688095170a1cf42de86431fde18a40af802103ce2de42d385e919ff33fc93189929fdf1b0c37386e91fde25bc4d0899d21c626627f7d263004615fc2f446439bbe089c39d889b1012230c12e81410c521b0c9a340d1817a377c9b681410c521b0c06888c1268d03463d9880d19d64d8205ec94d12a2242c4a18955207218fcb20405d8c962abc3c3874904e613ac5f3942709ca13cc03a8a890002174403886230c4e1b0c3739161028203443218fef0afe017419980bd048a0b54a15928120be02548ef8ddf9bbe553a8efd1df26da25044aa925f127d4db612e88010f662034be1936192c625ac5e68966a3bf40e412e880311864d1a82fc57f0a4216d407850399c02255212ece0f29d6097205ec203008a02f40784fef89d60004272849f27c53b6e4d989bb0d2626da754c52d2da13a96122946b05d2221a321c643048a0bf47f0888788ee2aaa321c23909fb0114062876a81a31b0c32587870e9209cc27584f117ce509c27284f300ea2a243c080d089c718fc5da40d18d1a17440008fe92bba0b540e6830701a2138c4c88907124625544d092c7135e273431f805320be0972271c751116a22dc457883d110e28f43b8876f013615bc271939d1325138e29684fd09c5026e4a4831312e501d632585c500ea0014096809b09e213ac52c409b8136190c325807521fe0a3c2e28005025a3a9430b86a90d2e1b0c355928114b61a3415382731b2e17ecaa98a8911be313c25d946b27764d1a627cc4f040638f4754855d0a423842754c76f118623043df87f50f66055c8cc89452072264a71ec955258e4fe4bdf8a770f75313e122946b05aa3f149a388c111921ecc3d191991d51185e270811389ce296204dc09b0b8a192c03a812d0bf6554c5cb800515120f8452c84e1269e0f2407fc6e726d9026e03a864b0e8a43fa03ac5c50c96026c0018e3d0f0e313c03a828f1686044c3ca901521b60f141bd83c302ba13dc00785f7004603fc35c41139c7a1e1c04d87130c2d01d604d8113078a026c089837b00e9044e2e2864b0c864ddc08940759c7a1e1c325809b1db6313c27b87450ef6000c2e28a89155a17dc089800f0d721aac389803d2a0240540af801d1ba201d404980f31fde4bf470988df0b36216c87cca3d1bad33fe9318cfe9db70e4c1dd8aad0225313e71e809b0b8a192c87c8c4f0732124400b85f700821d1425f8ca7048138f604d85c50c96509c5f3811318f30e1439f4b8391f2269460b89708eeb25fc296896e82234a9c4d7409b8b8a192caa9937f0222509c089877509da13c41f08e3d01351dd69a783c90742057c3ec409b8c96171400395530222509c08983ab0e9209cc3cf937f21f22a2427b8edb002e00dc1f083bd07ca038c5ba85f7046e1a341d0802326da026c36187752712013407580df18f20324293939129fe230c4018e47276e25823bac485093a5ab470992fd27790e860a58b78822717145c1864282234dfc2e2864b000e554c87c8a890ef61e1c39f8db9005200b408986b9002e17dc1ce842302224d8437386e90792477a088c28f09ee0904088955b060d044e3c3877b0c9617140038db90e7e127497e937f1c2600b424295531512004c08986430c4e237c36186e90e26057c2fb8aff07420c3427a8775118e218c2cd8c0726df25bc07b88f69d53241c491897f2e6625aa089c7870ef6192c2e280071b721cfc24e855126fe00bc0168029090a554c54493b326de1884088811301920bac9e24111854e13d40888ea8a78b4bf470985c509ee2d140ae93bd9f8a301c6eb53b387561e1c3bd85c5000e36e439f849d25fa4dfc709802d00521214aa9801f003a0f249d9815f051e2bfc1f08241061a191c16a868d0eab1dcc46188c10fea1ecc2648755135d4ede4ae895b232625aa9d9c5c50c96189438983e10bed4eae010821aa6df18943ec936ea723252c4a0895511de2ce449f537fa6fe001a9c4c09b29514dfe2e2917c8c2f1b842e2864b0bee554437486e71f9643e41bd8393072e008c313800f002e057c147978b26fe185c451806b01de2bfa9bfc06126fd03fe03080ff26ff00f404946178c2e0e4c27b537799821c4c7e553618c4a1cb40a5815ea6b30a9498f948504814d5649591bf12b1) (q (ReplayFast.packedGroup 6 0x3ea4b868f59226d08ae3258a8900ba03a41528bcb11be1e5c1a8822b010a4bf2115c2a50a4e13b4648800d24b6342c71e91e112fe14ac4b9848f045538f629389070a56486c47d4d0b8a4e26bc295921b1345336e9fc8cdb16090d463cb864b1512017407482a51796237c6ef8d0b09da0d44006925a9a17578c7e295b10a5e64621a8c64b19820a945e5805d151213b400683511c7a23e448388f121aa2c6c29582271182342c47d4e3d9c7a25748f0c565204f336c58d4e3d84fa089c5e489af2f624c8c29588191346342e3d9880d204d0d46479897112ae15940298ab91186200c3fa835124f51e5e3258a8900ba03a41528bcb1982237c2ae8deb1a1625fc47989710a5e014c4b784ed001a496c3cb8ddf1bae255c461822710061fd412f83519c0605041d583510c51342e6f5805d01d2237c2ae8b0500ba37442c2864b054a2f2c03a8a8911821ecc68588ff120e14bc47b84ed091e003492d879711e20b645e68a1912051e5e2c2848f0e7e173c3cb80069a1723243d188c30fea200c189855d0a4e09f407b8d4106965ec4af182d5091e4c7c6ba873f240e4d5a683c907138a25fc4aa89bb135e169607b85a52619336e46188030fea3502625c8f311e20b6471e4c1f93561a4c9534aa98b9e341a074c64b151201742938c4b155213bc27080e919b6342c46f852b183e47849088972a3c314ac60f84ef1b8a47844a492119f5251f28f0c4e109de236c8efd3bb163535066a08c9e99b7312c27084ed0c9601d466d91d18b9e42d6248873e99b7149c66d873d0ba204e400a83a3290a12fa66dce452312045c0e181cb19b62e12074cc4b09da138403a864b01d21d1485a823d039231ec84b9189000a391285acc4b00ea03a43a28cad1f52312c0748745048612c439f4e3d8ee60fbc46486930f46572253bc94911f625cc04d827d14ed342e483897f12aa09f471e48458a56026c1f7423992ea252c4e2831307dd03a616a8c4b09da017403a864b15121d2411c823701d2211485a85eb000a341e1bd8b84908b342c00a98792b9503a6325874904e6312c27684e109de2a2402e8527155201d425f90330e7a12142488f0f01d22abc3138141108a252c4de89c111fa269468389c4908b138427788450a56026c53b4845920e25fc4aa89af258e2112685caab0846572c896814b043529de4d188fb12e636ec53b80f71a15312e293856915531dec98e40bda252258202cc0590ad201d405e98b10c9613a402e8a891552312c46f4aa992ee2504487896f12e6255c2448227155238cc55791778b8225ea625cc4b11de23dc47d914fa302445e2448c06989703dc7d78c4b12893ebe46e8cbd89121f2607b8563242115a6325805909d201745448569197a4bf482f864b15121f2446a4aa987560efc4b6863f15511f2602e92fd00ea13a43e488ef11ee23fc47d8563230212248c188c10d1a1a4c4298faf12051f2602e92fd00ea03dc88b8945269a2524244859b10ba1ecc429874f0a0a1a343e49038a22f03dc88b8c4b9896265288bcc0f2302237282fc90712fe25544dd8dc381ee312e2b18c4b230132f62b4864b151201d402c84e9092a02146e18a19197a22d4a9388e8997b23a465e8fd792de23dcbc78b3912b5370e3258a89010a377c2b4805d00ea016427495b120be1efc6e1852f2cae3f5c4b7822710320b643d996370b9a1b84bec4dc38ad2192c544805909d2241c491897f1b866132871caaf1df22bc282fc81b11d23f5e297983d11ed3f0625189969f5f14143e4c5cd0dc23cc202cc05d00ea192c5448059010a384c05e92fd0f9226944ba894b132e3d9458247c980b2021403a80bd00ba4bf43258a8919fe384c46a87c91326251c6038b048f93192c544807500b2021402e8e13017a23544688b1b11821ecc46187f5107a017497e807519fe192c26483ab155e12a44d0856b933232744ce42c181ee166c42d8a3d05822c144a342c19886234205ec77b21da0bb43b281711b2e02ec3e4405980ba01d43258a8900b202f427a82c131622f2c70982730ad63e044d2897512964ae44b04f818ad6384c6ef8f8112ba256c49f895712be14a46214f819f0225044b890f5044e2abc1d591769f03384c7c08acda5722b344a24f81928e089c5788b050f72230c46086e110062052566c0f7257225247d78529189515ae7098ddf11de23c447e88f311ee23fc47c88fb044e2c6c89288c30b822b3437089028583192c544807500ba016405e84f51f8a15a416088f111e623e4c8689068ad3017446f42c19bbe0b042b28b57118623043fa87b3110a055c5fb8fd6858326bcabf897112ba371459c40599bbe11b47c08cff281a62c4a7c809900b201dc13f8fc1090e14bc59c897081332694243899680b353e467f84f9281a11b439c805912de264c1e0899905b209ec2b288c11192492c8f0880d0f461a4c04c82c080b353e4a068739090e14bc4b897b32bb6492413d88b50ad215ac4018058817b017403a864b1512417c1538bcb21c6237c6ef856516ae230c46087f50f6613241d58aaf017a5f0477c8af112d5438e4d7957f13262ec4bd9505f80ba13da752c56516ae2a347a74d5b8ade3d3a05ec0ff017931e6346875080bb01743258787284e2f9c00285cf18f22e123eac5c112a1190eafe8313229d03fe4a0911712a90346243921c80bb) (ReplayFast.packedGroup 6 0x192c55785cd09a61cfa326d80d12f50f5641e88b5154e21744d38b832faa00f401989ab1f5219321e0c0e909590e364e2897f135e13a448380f70b36217c42d883d147a128c7a4848912d602144dd42c180ea2f2c06c864b01d2017454484c1058213d41c689c512fe26844e694f913222edc41c883f154e28f45628821144621747a48f4f0b3225ac1d583d5010a2abc4dd8ef913ae1dbc282866b0bb50e363258a8900ea017406c82c111be13041c688b5115e20f451e8b57061a2d7c1e08aff19de2e921c6c64b151201d407480d9071a549c55783ab14364924a9c896e943713044ad940d17f50e3632580e900ea03643a982d50582090401e80331f5219341c6856a8c9b2abc3708df7143637d21c6cbb72a7220e41d58a3d26450b062608bcb01b2192c074805d151213dc1c68bcd058225d44a5924912c2193445a883d1ea5193602e8075137a192c074874f193a1a344e090950b9a1b8486e955b16890b063258a8911aa192c544805d01d22f2c06c838d0982193423682c111dd19363258a8900ea01740748bcb01b22f3426084f7195a166c07b88f7249223c46c18cdb26d2055435683310c9a008a6c1c5d102b647f41344cdb9c7a569457f4cad81b201d4074885b147a21743d9875316ae0b54186823f19de119457f81171c792f3648389c512fe40044d0438d89820e344838cdb12fd0e3646f88d504924a9c813883d16be23da06cc05d11be036427784ed001a192c1c6925b1d5e13845e580e900ba2a245e6855d1c264fe497b856512e2251c783827d1672486c4ae4bcd81b21384277864b179603a402e8a89179a32b4683cfad120d32b63258a8900ba03a427784e101b22f34276800d071a496c7578075195a166c68388c10f661d4c16a88d501ee23fc64e8241301a358e01d8d829a0f375c5ab8d0701364bdc1a84d0791aa46046834cad81d201d43258a8910ba216c3d98a3d2a322d5c64e87532bfa0b546e79358979b25c44a38b83169a2c1206cc38d09de13b400684e10c961d245e580e900ba01d454493691686055456f80d91f4a0c3439e85cd0b9e0644026909301d6358c38e833705a218a416a83ab215e3c7470990e3179a47345c189ab10ba1ecc85a4bcd934a26c44e08bcd20f10e3627084ef0c962f2c074805d00ea2a246568dd91c2629dc8ef8975138a26944d8848b249225841c688470fea1ecc42988c30ea6141c83c82d5205d0e362458cad2106132402683ab15fe2f8c198800718f6173c2488a4109760e328efc64b151201d402e80e909de13b42708cad1bb229dc70991e7134e25c448a8f0713062e0c14380f70c7e477a8f3c64b151223543258a8900ea01740748bcb09de13b42708cad1bb229dc70991e70b3603dc47f890711ea23ec475863f09164b1c45a88c30ea60cfc3b952c78b3632343fa84c907562abc8c5980ca3cf217c42d87bf0fea28f43b9830d15fe013484192c6a3bf479c42f4a7791be384c53b91df12e2251c5c18b4d2301477e709848b11aa371495387f509920eac99188c710c6166c07b91df11dd4c8e3b786c325f33ea431152a790be230c2cd8b1b1a0f03dc4774c4b9c26375c46188c1118e200c3fa87b310c62e0c9038a770b36122c26483ab155e312ca93897e9897377c7098dc501ee341c62588fea40f25d44a588fd03a625826ecc0751bb142d64d38c9d135d3eb64bf8cdb12a937662478cad1f5a173ca3e4cb79bc63e9c4588dd881d301d4074828f196e481c6568fa928fa03a41478075196e481c6568fa90c9613842778bcb00ba2a24709922b254e47f40ad90b5000d4a9e2328aff02b6001c02692a70f7628f4562876f099e1b0c1d58dc8a54f4b1c97c852b120e248c953897ea5f325d448c92a711f94b1e47d8973122e4a9e143807ca45726944d7852b1345481e074828f196e13bc276800d0c9613845e5852700ba01d454493691686055456f80d91d5e496c18680eb0b9a3ea4026802b066e06cc526920705a218a470982d50756438c6f08bcd0ee5342e68589a4979b230c46087f50f662f3491550e3935e4be454684ce996f03a41478bcb0c96149c02e807515124bf465b84e909ea48448718b4315be08ac0158fa8a4231cf424d8a0f02b63912871d2fd010a0a3caf7808304da2bfc871815d01ce0cda871d2fd010a0a3c293826d15fe0574668851e996f0174074828f17964bf4042864b0a4e01d45448cb71ed208ac871836509b2160c760826ca1c7192c02e852701d20a3c5e592fd010a2a2465b8f690a3d38f663d8025114d0d961478dd119a2119457f815b30fe000c6e5422b95be147c29184d9089e49f2074c05d00ea192c54480e9054a2f2c11584e909c24bf43cb8495010a56c41b290e330a238f2871d2fd010a1254293855d1ff332dc28f436581d20a945e588e8845703a41528bcb0c96017403a8a89045613d427792fd010a56c43cb90391ff253e41b293f90756438a81cc73d09361274003814f1c893fe632580e9045613bc03a805d27860a945e592fd010a56c43cb8227151240e404c8a192f9a3fe4be0503981d20a945e5864b045613bc02e92fd010a2a2403a852f078223043d98e3d94325f023cbd65712a908ae07482a51796149c02e80750c962a2446f822b1282251c4aa85652cae14ac2768949091e0d4449f924b143240e21a8c48f0e7e)))) (q (q (ReplayFast.packedGroup 6 0x18e17682a7048200cc11f803f010a00f41cb8119000e06f400b877d0efe0a342748e131caa00740d989f50812174c34186c300c61dba72ac0b1062a0ce4166439785da4a9a151c46326550a3617682a7048200f411f803f010a00cc72a81bd002e0464003877d09d2384c0318397235a1ab40d985d313ea0a8c20486830d860a34166830d0eed0a36850828d01613956176911105a20cc4058439785da0a9c1208033007a00fc042823f2a665a44096813515ca001c8d585c9072e107c2fb864520d2018405882cd208a0c3480e868280c70a9c176803f010a1df411f8241006613a467f8e13007a230c41e87f500c654cc27a812d15ca001c8d585c9072e149c2fb8645095a5612031c77d11be1dec47382a705da00fc042877d09d233fc7098063258d362e4ca8bb71345018e4618c8d0efa0bb41538241007a00fc0428527260646ac4fa8063136e44ec27a898480c71df415382ed007e021498180630a5218ecbca406385da0a9c120803d0ef61df403185270a5246ac34689f517723bfc85988c518ce1c2427a8f7e80c7158c17682a7048200cc01e80850b2a362c58280631caa41e41869031163e214c058885d09ea0a3460989429cab158c77f84e909ea39544c152d9987626a2031c48919fe1dcc4a2830d00c5362e17682a7048200cc4618c8d258e121439a8489133217746e3873f1b161b6a963c8c710c6230c41e877b0efa166427a84a31efd4a9e98c9110a50b14a490dcc1324032ccc65d51e785da1d943b382b915ca1ad405d8d97025a5ab28efc2a111e60a3c4a0827302ae25c442780530f8a01f28eece45070a189a8c1c951227625328bcc959130623d495c8942a2932b942f896f6a1f31a5469745a181ee1682871c5631e9134f617e876496b72624347898c8db734f44cc4611828e4f1a21fcb5b0db610fc30846c58d8a10ea7a2c69f0b8e3d1286ec1c7043d34d657286b50d3e0bc469a50b589025c7a838c9f50ed1417e9768a092615409e0a38771030e142e46187370a153f5e112931a9cbb420c2b78e5c9f5b122c2b78c5c9e9f20f47474efb907a416a76dc05322f23b72567c663159d2f860a382770446014c5f08c05234539f62b78c109cbf0b5c77d47918c661e42706c2a501b137de4e292fd20bd1ea61d892a90f51341e68389ae8ab3031c2ac4df5997626ea6ecc96d0942163c47a9081010a26146e1c4891b0714a43e4445d8a52122422e84a3154e158c75e4cdb8542119456a815b1c7932b616a905c968f158c609405981b203a41478058905f18fc2318b4722750f7e231863d0aee0f7c41788290f46224c990876d20b1323e4ca89b113764bf48a64c598ca64d949bc8b4298974b647064bfb8b8a1e54552caa50c4d127e273849e979b4404a3589db05a20c5433d93869713277c1e281550c9217143ec907d2532001c67291dd17112f2e4ae825d1006230c5ab4bbf844e2efc48a8e7d13512efe1138c591f3239f4480437d994e031c2e985fd08520df400b81bf0d112e5e73588c694ef14a42708944904b253c36585630edd18264128bbe87bb080431a846301ee168442f88610fba20a46338bf907ba182482b46438d9618d42b585650e6a31722b5d1490f6115a6008855686a3373ca6f42c181b20a94147874b0ad213b402e88df0c962a2403a80e901b20a3c152874b0ad20b041a882a700ba15ac53b8b970ba2001439f848d1e1e391408e8643003e0f2431186c30dce21e616a85168c87047419c8d3905a60bac058456b892628645c2864311e623ec477856b1205190e3218941269a380407b96e28c872e143a5864312e63b6c938864d89c2384a321c5630c9a46043b9907112da243c43c8643193a18fc647464d9182231c3d98863193a19342cd4b8592ee23fc4d98dc3129929de3258a8900ea017407480d9054a0a3c3a58569054e0b041a88fa9170a4e0453b4a1ba61a23fa2b5c69323050d46247873f0b9e4f8c003835100764804b5d42c181b20a94147874b0ad209cc02e864b15120b0424788df0ad603a403a864b15122864a93456b9bbe22bc45d8a3d0f462d5c7838ddf0e961384bd842c18e960b021eac56324910e3687c88ae85830364152828f0ad20a9c074805d00ea192c54484e11895036602e864b15122f2c160838d11be036470983c10ac625cc50d895e81b32f2c4748075179603643258a8901d20e341ea8ba52a4e22d441e856a974b125450c4a1b9796036432580e915fa22d441e8a89071a15ae02e88df09d2139c00684ad12de26844ad8fd711ee2bf418882d9167203dc45d82870f46244c1a6815525090f5602e80d90582237cb54838d17960174160864b151203a406c88df0aca6254bd9438d858203645e580e900ba01d40428e1314360e344e283d5132d0e361c683c10e9e22d441e8563095a26521e0c56313750e362b18eda858301d45e580d90c9603a402e8a8905820e344cb896f1342264c27488f701ee166c42e87b3143615aa1c6c2c11796036432580e900ba2a241c683c112ea26941ea924912c10f5602e8075137a03640748085143626c44e08489193a06747e043c18c962a2402e80e917960364160838d07822a9c41e885d116a166c1ea97b309d2397c46a43d58c962a2403a805d01d22f2c06c82c1071a20f445a875305aa09041ea84e91436193464e88e09437) (ReplayFast.packedGroup 6 0x197472ac5c5168536062b78d809b174bdcbd441e18ede07843b94d898ca63e5a6bac4630a564b322a5d2eb15ca152c17887669a4f15bcb5a4c19a166251a1edc64115f220ac5fc8d8907b503fe4a080ff1bbe442c9a34b1f8b8e1a7c3b185f708523f7a2cac91f0532254224fc4f11eee1df422f82d520be32cc3ab87fb15821fcc4fc87f91446163c24f89590b2a25b224fc4a10efa12b424f8527095218ec8bd84e528351d5e7c18c01128116564a181d316fd127e256852709521d8c39a8c1888bf1d9c2a58ea2872f25cc5c9891685db1a1c502872f071611cc20a42539006226c2df8f1e837b5d144cf4063934e25dc9df8962807f0bb403181bd08be00fa07ac021067100fe3ab849f061a018c2ca80f50c0216dc0de80010ef61dfc3be803f05da0e5c1018029006e009416883151caa349c00b89f52356149c20f84250e7e19fc1298b1f0672007c6ba939b09ce455258fc2ed007e018c3be877f0ef606f42db80f50eae165424f830d072e00a401280010406395401b89f52356149c1688d27002e107c212873f0cfe094c2608a7d0282139c6c58e97163d362e4d889bd132e2dfc244824c963f1dcc46188c7107a218c58f89c3233a26f258fc599095a3dfa129c6011c26161467f8b1f04a6556ca5f84590756132442387f5154e214c46188df2062362a3abc5b7037a0004031877d05da1d5c77e8e550f3200a48bf4efd80c60bb40de802722fd395617682d12d5a004469340f58b6e06f4031877b0efe1df401f82ed01ea126439f8e550eae17143cc89791202266c4df89b52a4203dc29485630b36217442d8853147a3e6c81787769cab03d40de84990e7e16dc00080630efa00fc176859509c20e5c101803705a2349cb5689f50b9a46ac480899b137e26d465ec5271979349e00a81c10aa646aa1cbc5b7037a0004031877d05da427c00a80110aa63bf207ac5b7037a018c3bd877f0efa00fc17680f5135a25c44d48397093e269c1868b1f007636e412085cd054a348e4d58ced9b26245258fc9a3134a384c67f87e1932614a47278b82872f00fc47c80630efe25c42db89a30ef626b43be89a51c2606f417696910eae171448a89930e7e14a40178b83059a219c186942e81eb018c3be85b71c2606f43bf803f05da0e5c3ab80f512e625e42e2873f005e00a41668241061a0a3c83c87cb951a055a3abc1bd00c60bb422f40f585da00fc0de8397000203d411f8241026a080c01487992d5903d601f80630efa06f42db8e13072e1dec158828f1b8e03d41868c7d005e2c7a1cbc0630efa16dc0de877b007e0bb42ca849f061a0e5a2dbc1bd00060004042848f1f9a289c89b970d0eae3a8224fc1bd00020bb458f80271a46427a1cbce130562117c07a828f04823efc0a0839681eb33fc07a89b111fa252c693907881eb33fc07a88fb132a3b6c4a4445f807645fa21ac903136e25441dac48b18850e5e67f8397136223f44e189bd137e41e446187dd0fea132c5fb804d12964d9448c82010c7a0a1c0b7439799fe0ac407a88fb132a26d476d8949051e099c9b2823f048246b42db40f5a0f2230c46088c711921fd442988630f461324265804d012e23dc4cf86f113364c844a293651225025e294923301ea141c2cd8435012e03dc3e5890508be40641da41bd80c61dec3be803f05da06f48d5868d0fc2021424f8595072e08fc12080450406338c16882cd0cd219ec33c81af0cfa46b4186800719da0cc437b873f092e0e147df858508b205040bf815508b639544da899b1e5a3edc4df4e559c26395485089b91386267c7dbcfb720f14286365919d0eee26644de89b31f6f231c43192329cab26b48ce89a699db0c3404287410e7e125c1c28dc91b8e094c4d289ad1346251c4d3862f1f6e4602129cdc71c26237c1298bcd932a267c4a286f10d963972129c253129214a47b2907884a73b6c47f88fb120a46742df91250d96094c72e439780c6127c3f08085037a46ac3bd877f0efa00fc1768273054a0a3c3a18397048a577410180130022338c1688315179a19e40d7815f0e7e1894003849719d9371e48089a91336253c76d89be99db384c676439785da072c8d6813922220b443738397000a046c073801319c60ce434580210829127e03182ed22fe06f48d586b50d3e0bb43f0808500c600fc10196ad000a172c8f4812d0e86296424f8a2e8fc306f48d5806305da371c35987e09b8f39540de91ab1b8e018c3bd877f10ae00fc17687450e8213b411f8b15001a04648d686a5036607b40c84dc780c616540de91ab0ef61dfc3be803f05da4444168830d01ce1d141208b1521b21a94210848f0a3a13842ae8dd10b161d0427683392cba114c6e3873f000e3efc6e485bd0282548436e95111186216c60492a7214242e2953c90113a226fc263898aa143487c3064e55837a46ac03182ed002a1f863a28b14837b018c01f82ed0eb63f3497f8e5519ae06f43f04e55a26a04640de80071caa031414682410b921d0c80ed15b0bed39560038045002e090484f84290e866482031c2ed0ece39540318fcd8a76021272ac2ed0eca1d9c21691e700020a3475180171f9a009c935428d8022031484f406385da1d943b3842d23ce4bfc0e08cd7002e44d40628119213d00fe17682a7007e08fc1208085007a00cc1cb81bd002e018c3b2842d0ecd)) (q (ReplayFast.packedGroup 6 0x44fc8c04fbf8cc61d2413984e91faa237c900892912e62504479822309123a3c41c884310a21ff460082d50eca1a643548fbea403444c9dd8b04a227252447790438912484a04bc8df010a154404b84e911b2139c82b8d4f007e149c3abc7571bb13ffe47f92fb12ed1d5e7ff875712e64a144be4fff920a486c47d475781ee3ffc2564097812e236482b85270eae252c4d291130532293e4c392d517fa26fa3abc09711b2415c6a78527149e1d5c96a82ad09ed293e27a911311de250480089468eaf23640428757136a27444d482a313151d5e04288d920ae149c46b8bfd13464804770409791b2415c0428527012e1d5c2748cff09ea13a452788d7273a20e45538ac510ba3b845d989b520322742770cc131359293e4df89a517fa261a3abc09711b2415c6a780850aa200fc2938ee109ce237c9bf88cf0492088c3ab848912e6261452789b88eaf129c4218ac10ffa1d5c16a87650d1a4ecc4c789d120862eb415c89caa767129c553885d2426547a9bfc8fd120a23ec90d88f49dc3236482b8d4f010a154401f852719fe28744658ee1242625c204bc8d920ae353c293860125aa0ab49bf8096a74f31549f1539b99c61d92770cee1188624a250ec9a5143a23f204bc08519fe0ac49c48097134a1e9447e409791aa2c1446188c1118e1fd442988631706025c264537f810a236482b8d4f0a4e139c124937f01364b8c189896d243625d29bfd37f2723301c3b9538992e626c490988faa6ff12243b989b1130a400c4dc4c3d930226544cb899319fe406461e8bb2a6f322542cc504392a627444ea822320854d8623185a0a6b3063438b8624a0af021446e856311bd35461118313147a27e44288771219e16f436186cb02824a6c4df4d4f810a154429388d905520b9c69f877f0d1a10b46a88aed0aa60c3419280c106f207ec10c936126b226c44dc89490d96415c70984e7130a340c6a78754a0af26e43658773118a319c82b898509ce13d44d18ff711f54d6646f856311b202142a8877f1a7e10b41738d51061a4d629bbc2231c654db64318c12a6c326fc4da856326b31dcc9abcf4f118549d62b19274a65714f40045325a62a0b32991c009133626d43d28527074e4eba7d8c2231f61077616e81dca63f1fd441e8cff1eae483cac2531b922626646d2899aa633265c4ca8f7f23ad4c2e14790ff02664b94834806f25ff135439f52f193364bae947819d833a416a972c28f20d2007407595b8a58f43fc121927f20d2020c012949122ae43841cc85faa4ff17145ba92e50bf117ce274874709c247a432291c920d217cc26a95baa3975e2c087515d835e0b427c3c52b1f0e34ba895d35b003a3492885c5d102b237ec3124b0d8bf217dc09a8b0ca0131b1c481460f87de241a0dbc4dd036d00f647d8e5d11f100ee2e680210dd64572019c0330b9a442c01d829d007a183c39f8d15068e09040e5802925e21b02307c03d263e091c3298aa30f16442c01d92fd0ca617343468b430c1e26544d0895b132e25143a7856330a1183e97e88dd0912129c41c883d147a22d43a7896b138a25542b18dd4848f1734645403d80661734885803b053a1a3417a8fed007a1cfc24e98ad141d00f63298aa306ae4da417082d50f164bf401e84e7048e1d5446e883b0c1e37d62b189969077158c4c34755937a158c4d9460f91ba1224251883f107a288c45a85e30ea218ec4ec4247a5fa091c3078751116a22e441e8863262637544a48755091225123aac83b1f81183e4ec89911376268494289c4848f230c460883d0f661d446fa89a0807b4bf467f8e13007a241c4d789c512aa54ec8e58bf6807b1d4445a88af0fea28f4442860f0756188c361851680671734885803b0d1a13d401e8fed00660b541708653154613a4279835726d2091c67f8e1325fa44ac361862307561d54a9d8751116a22bc41487f5147a4024307cdd50c1d44ae97e8e13225649fc96389d9132226ec15189c4a58f384c28b527f8a2e26ba123c6530b9a049681c873e8067091c0198125263e001a092c125070a286241dc4a71efe1662092c5cd024a194c3114125848e00ec885803d1fda1a34361829d047e00cc27a85cd024a001c39f8da7090a125c2798e1325fa44ac64a883aa4670ca41654247853a442c01e8fed25b6091a8e8c62302fe18aa8d5c52d1345091e123909e807b004c00882f5007a4e9c3605177a702444631196e11ab143de87b911106e208340bc91558c4a1f64379511181c2493c5b950f786f20dcc0bc90f70c4900ee885803a8c9f1dfc551403b9c0a10ac216803b155a0a74888814f024a1744091864f0d6e19e494d464f8c9e08640c5403b8076124c25f5137853a194ccb48aa2a22347440034e05853a38145309324a217194c14e90729f43027c2914e9fa62a0ca41ba423184ee088c1188a7f1d3d365633184ef222a36527c0c5cd1f4132ce67f8e1300c632cc1148dd7118623243fb87f511361e8c6ee8157110a16fc99f8dc7221236247c050d992ca25e44a781d31201428647c89151306264cc8489a6a05f26bc91588f9125e2454634906324fd3f7e4de863d12313c164dc89ad127624144e189d90abe03dc2958f0518d13efe8bb89769f6f30148414f2d822e057a78fd079151a420a77eca950d152e2641088ae93bf41f45c4815513be295c075826c9d2f) (q (ReplayFast.packedGroup 6 0x36943ff8a1e8e0f0b4453983328a031b8434c8d710d2e19dc37286e300461a6c11c835301ce19e4847884501c203bc07387170e261b0c346830d06520de413992fb246e22ac43f88b5115e1fdc4018a3d153a1de445285bf1136121429282a91b7a287c48489170a021c1a452c273129a287c154891a90ff1a3443f91b5126921fe13982a90d861a34452863310fd229634691b5121121fe2df887f2bee0b6c452487f90ee21fc1db8809143e36f2455c27312c624fc154890d0c6636940a388aaa5f71c5c38980e114e54ade1138fdd1c1d423e07080e70e2e1c4c422832906f2259484782a112ca1a34adf508f84e622d43fb82a114d224da422c2d106650d4e34687110e260cb41988353211e0cc419686c30d1a0c344ab88450ee2249c46087b313d9423e19686c30d1a0c344228d958ee221bcbdd48458e261c44a134353939a274c4b5897f284e24f48449115124508e607080ef0e2e1c4c38886c30d1a329ca16908f04720cb41989427060508e616a830d11d2211411c931506a64adc27084ef09da3654afd4239861a08e495bd2fd2335211617582f5066508e618684e11c2608e4474884523354a8e39e868508a21a2294fc73d092e1254903c6850d16108420a51f789d223f4ab9891909ce261c49984e1222702144cb89b122071224c8450d783a22c12835c07712ea092418980530ee2397446189b11006123c0429206a0a70cbc8295043940e1dec2a690ec9bff16042c184d71a4a37fc0115005851e3da463e803f2bde0d94c424d3d803e008419b419f81b213d4332936526d205548ab80eb025e0cdc83781f7033e18a268ac9cb1cca2622412c99712c226fc4a58227322105fe32986630cba1d040bf8825151f43ac881845e904b1304275800919fe13cc4128a8e98334fac69e4a8f939626244e388ff139225341d891f700a641aa412c4eb001213cc316882509822a3c9514825a7a6130467f8ab682ff13ac2798741054a30648ab817f1049306632984c10cba13ac3a0800919fe198c31682a515fe09b4186817f28023f842a490eb2a422a3c3bc88c3107a1fd460497d309525f12412c4c10ca6002467f8663054a529c2328a7d025e0c340268cd521d62094547c56f11b920962659521151d025e04b84e7104a3454467482581020e9c0428825131e26144c88989091243e473688b4904b30644128ee1991e340e60988e6991f158442f4c198ac61d544dc8c8f1309025e0428c19012e158c49889b9007e0a943c784e71a0626146478754983324a401f82a512fe1e3c68192d51af1025e0428097007e0a943c784e709d2340c96a8c191a9f263c4c8898903ae262a60cc825149e39948218904904b26e464789b2812f24ec60c885b147a2c14492876f0ee63b941868a86810302142938551007e353c04b877b0ebe0204496893b126624c449484890ac6209460ccc13125613d455ecc1711d91696273800c8103237c46c80850aa2025c3bd8d4f0a4e30640408abd091216944be921312092af64b988fb01ee166c42f885b0f7e28f47438ee10ee6013414c8abc8b4b02142938551007e353c2d288d91832020465d9003954e217460984e71bb13b8658291128103158c4b988fb050602042564c1989d21692527c9d12436262a2d2c0850aa2025c3af877b1a9e149c7098cff0b4a30644b78997132a23dc07b8a4e9833384c9c488df183225c461ed21311f1306638290b320f20c3460c824906264dfa60ccc1912822a1c0cd4c19a426444c482829919de1b2c4804a4f8b36209642e885b10a628f48184669982613d449545a5810a154404b8e130ef6149c2d2866909ea20944cb899f1326260480191ce904b02142a880971c261dec6a7852711be20945278c1911cd293e4d18a4f1dc2260a60cd0d711ad20964a98949128e250c60c8c128f9b0b4416580e7067119a62d280850aa2025c709877b1a9e149c35684f5253e19a44cf8c3d133519a67098669104a26e44e1898f13a21f3454691748cd319a470989a51306586c770cb4d1dc1209646f8825136a262c80c8c19969a4242412d00511ad16960428cff0aa2025c709875f0ef6353c29385a50d5a13d4412929f183202142a880970ef6239a94fc2ad256d30667098c19253e26944c18ee1169a4b6294fcfd5136240144c24fd59eca3c3636590b2983326fc4da89a9131640647b2885d10a640c2412c99f133a30f4964899a8b4b02142a880971c261dec6a785270b4a25bc4cb8995133e25148c088c710c6304cbca45a5810a154404b875b0ef6149c46f85a512a625244a389511eca209460c86530b9a1b0c3418623083e4a7a2d2c08511ba02142938d4f012e15443bd88df1c26169442e88c109ea4604a8f897c949f46044b845a5b1e2236a04bcd4f010a154401f852720ae025c7ea8fbf19fe3c342d2894b134a287415684f5149d169678680850a4e154401f8d4f20ae025c7df8cff1faa4bec9bf85a5124a23bcc02879d0101169629380850aa200fc9bf91090b4a268c47c8e8f010303dc04045a5810a154401f9109277a23b42d28930a77b02142a8803f22124ede1118ef6a6ff25c44a08ff711e54bee04285512d4e025a786c0850a4e154401f8d4f20ae025c7df8cff1faa25bc4a296a71326265c47b8bf7109e1f147864fbf9faa13a47df896f132e26544a288f72403) (ReplayFast.packedGroup 6 0x5294264461d8d521a643588ca702e202ec3bd8749170a526c7148149051a09cc06280c119ae282c1f68b8f0d5e499427b8cff027e384c2c28a9104cb09941dd83e50e622de4526861d0c4206d4078812300cb01940034265a95237c43148dc90e7a3e9c1328030a9531c5452692d301e244f4132862695230c34130914b0d861c5454894a587564b4c89e8626a297452c39852658d62335c50583ed0d322e3c293868d24c9526e166833105a241141308a4d02421892932c4e71b32235cc758e85a90649947425483921e242448698e911d53a1631f8e851c29499639a85c12952267270ac931125a23b42b192651c293a1631f85dd10e221cc56087fd30363a144af8cbb12b5366627384c1138224cc48c8987170225d46cc8960970b0a343bd874904e61aa40b880c101761ac466b8a0b07da1a645c78ca70a4e1a345c282af06ea0c34a4184c109ce526c3618a4d065248dc76894b3138226c448c8987170252944cb54b3a96626544cc899d122626042b185c10c7e2fa43bc54b3a966122449889b3130a08c448b54b3a9521d54a56cc070ef152a65588939121224c4a52892aa94f170471954a58b8218fc52f4ed1924a2534485894b1da2250c2cb8944a9371fc401083c7160618a42e8815ea90713dca41873107ca37c431485d12725520e67f830d0d8629347098329246e1de492a88c3107a200cc0285ab28771704c074b858e9213a427a8b849523495454887b8970b2e1400285cf0e7e0e145524b8596a62e1439e85d10116001a5c2c73f18aa2a92146c77b0e921aa43588cd714160fb434c8b8f194e05c4544828f19821e7c2938059051a139ca1d833527a6207c6508b85137950ee40f848912e626c47d788faa3834f4c6ef88a10e762b044048fc12382158c9a6943b136947069e9889b1186375a146cd97051a046c8e05323a6462402261c6d10ef25bfc261514392724a243394f9f92a225ec4e09181136d3cde9e99237113622844618ac1109a13d4c02888531aa567c79ac3192905363e15282408e6726a42b789b48dd33e7c4d94253a46e1fdc1298c468d531ba43bd87630eca031c3a486a9002e3f8456581c50e6616c4ae584f509da0f9473380690e7e283c5288be3055d1ba63bd87630eca031c39e86a9002e3f8456581c50e661cac6c785b12b9613b48a183e51cce01a45578a4d0dd23ea479b8f348d531dec3a480c7002a63e42a4854d084a0d8c555808119820c021f6c77b0cae1aa41f687490ec61d9406381c506c6005c21484251972060c555549592b6264c4a2941916a9522e47689291262249c49789250ade4ae21f6c6a90cae1dec39987630eca16c4c7c80c72b96005c1f681c9197138564998c1712512c8e10086f91256190470a432b803a0caa06fc26b1646037c8e541bb86de4d140dd82caa68b4d141345283a5063352a43c6c3233551de0f08056a5070be494153a584224e92a3ac1731225432e23290cb14f9422e4b0831121152a9655286229ebb0c448718e511eb91e863d093609887157c621547384fe0a5a3c2c2f70f0a1daaa35c8ff137a253476d84e7134d49b63b3926d0ec94e6e17f939a9a931dfc17b87b71a923a8aa34c04d31252e5e5cb8f48a8c7438c2b18529172d51761898928a8b3159449753c380a609fc5fb8c051c8d3bc677891ce86fb4f0c1be516d80a63972807c5c5054a04cc8b68193038e403aa2bc7dd22cd14363a484e50f1d091e15080850b8a13a4006943913c204cc5569261048e296462b94bb2cba1434379544f8a52513a807c133201d513e4af8973130a26dc48b86c7288f19049e2543b943e245aa1cc0050b9664e2a17c5631cc94386294891689fb08f427e5041a08225b280ec05f21c24074003514985ee1dfc32791490ec92efe6e28bbea8531df48f9942905fe2b928f3c65d17cd46f61509326a27f25f489f8f4883b30bdc0b8872303b20902733c7631cce1d92532c6cb0f02267a15cd1e70d3e43ac15c8a65018e46f2a14c7650ece1ad466a5423806e001aa0bc6b522dd504e2e28e830e920abc27a8bfb16960f0ca3d540998aa28baa03c63b0e11416632090589d13473c45e8e88a7fb013472e53fb917a2fba9f9c4f109ca26049f7cfad13254f964cb8009132a266c27384e91efe23dc07b93d6a7b71dfc6d453d78ac659fa40ec641050e080416c8311103a1f7a9e8c565009a47329e5c9e10e7d33d667a83bb08fe112c3ca4e4b8b8e1a5c72553c986e60de40f4821c9a930314a8e437d8b8e1a7c15c8763018e005c0e4837d1a914f1e4b7895b062213d447b932112260a940cf84e730514f1682c88bd18c14f0e3528763146610a47a253bf917a1dba1dcc65b0771474e3ee91d29ebf3d7c42f4a038c8a280a5a9c3c9269e2d4a873d0e711414ef600285d11c894bee6139018a1b73b3c2288684a11f06bc2e385f725463b3c8824dbb9a3a29ce05c9440869f1f643138e4528f60d3a455c64531dd22960008be321b61154379487f8efa1d8a422c65505321d243ffc4f10f1d1c4e4828953135a014c78f40f5803e03d2383c93112522494497892d0ade14b493845019b7625cc642894886a709dc3ff42398d2e1a6c6b886990d1a1b9433c86e30dc21c4c38b86770046039c070823906a614043838845127a25544e989cd01c20c341bc82730ffe0aa449147ff8446))))) (q (q (q (ReplayFast.packedGroup 6 0x520c38b873b00d21254291851f089e105c2c185cf14811c5e38b88f31252440c4b747178ac60c444ad92ef11e111563bd874904e606a4354817100ce1d9c17d82d5263a43b434c868d07da5dc427084ed09d613bc22a95c72a5e54dc2e0873b0e2e24bc48a895d175225c238bd52f0b82122c3d7892912ae5de438b47af8622234a39dc9730622257a22ace1308aa1dca38bc7f318a51ac64de8b57134d18764989079125d13ee48c8b571229115613993ba84cb24cc4938ccf1251096648f8911280624520d4c77b0d52019c3b38ca50d5e0fb40d4848504b213b4132425988aa06a424286a902e21dec033876705f643b488a8ddf0d325a9c98e923701720b5435784d704b2187427d8973126226c475b88fa84b31dec03390ed263a1aa40b8876705f64454b53874904e6377c22a84c3246e3ccc03c82588c07200ca0744d780d2148c28f844f1b62105a22ac1a90ef6019c87686a90d3213942758cff14de15fc004857d0b4e2934597802283531aa40b8877b00ce1d9c17d90ed222a377c34c874904e65a9c98e923707da06a4272828d0fe627e442884550faa14ca146d2370c0506a635481710ef6019c3b382fb21da44546ef86990e9209ccb53931d246e0b541f6828d09ce13b45b084c308aa205c3f98ddd011606a478c8af10aca23e222ad23713f22144a1d8532851b1aa40b8877b00ce1d9c17d90ed222a377c19986990e9209ccb53931d246e02fc05c82d50d1a0fb414684f7098611542de93d3160643a401181a90fe627e412c8257009a050407884d70c4d06a639281a90b8265144bd4455a46e1cec3fe84550351130e91b89411a5a24fa22ad23716b21eba146c6a902e21dec033876705f643b488a8ddf06661a643a482732d4e4c7491b80bf0172329435783ed2ee213841328e130b0a1cf42488493000e01c407884c327a60a3422a8352898740fc5c3445591361cec45092b7118620244268141301e4ef479a98d486a7249c4ae896312ca25844af89590abe1c82146c94f1296251c4a183b10aca328a132c4bf225a1cfa045d163127d01b687a895680cf01b435486b119ae282c1f68699171e1dec033808b0102086488a828d2d4e0d4a045c3ed0d521a643588a0b00ce335c03681710176329c346877b01160994146852708aa4f4c67f87af144638cc98d4455a46e47ec16683590e910996261808b87da1aa434c86b1171e282c0338e1319ae33fc036871702e2031405d85270ef6388402c8455043607a40f381e5029618a485b85bd0e7a173c7d383ab0062022c02682652ebe132442787c51ec26062132d0e704c911561398e1319fe0a541ac82ab034248dc1328455102b0a544a68951294e251222ad23708aa2fdc423884f154e20245db953f10291c96774893488ab23c447f8903063217047fa92b7075646ba132c9930f7238ca033c6a900da1c9438b8171018202ec3588cd714160fb434c8b8f0a4e1abc346877b09ce1d24146881f052a55cc1088359034248dc7688265113a019c85786290c46047c0af4265a46e1154496953f04c9115619a8455126a24e46d5893088ab0cd49e98455136e26d4564891680cf228c20c8d6d004603c426d806725f1207e3bd828d0e921aa43588cd714160fb434c8b8f0a4e295c40f8fbe94af1dec274828d0e9201b435486b104360abc010801d03d2130c9c68fa90295207e2938081053248dc30e406d8d521ac466b8a0b07da1a645c785270ef61d24146806d2d4e020414c9573246e0d4c7df861d87da1d5446e85631382265c2e08455891238ca1a9ccff1966522a132c99b13320d4c489406d8d521a641f68265051a1dec3a486b119ae05c406080bb14162e3c65385270d5e1a34261845500da0aac2748cff2472207c3e182230c391f0e4a79905129518769e98e3280db1d2415783750c3a493c18684f700da1d549a691f70ac624c44da8353122d187673987f080db0dd418697691d3e008c6c8861d090a2c4403684df088e295c398461da7a62e146da82d1032a18743bc86bf2512088c4a78bad1289187646188c1107a220cc0282232285115634c83ed0ef61d243588cd702e203045058b8f0a4e1abc27384f519fe384c00582af1e6e5da474f802308e21cc422a83f9227a456c5bd44c38d521a641f6828d0ef61d2413986b119ae05c405d8a0b171e329c293868d029238a426184e71be2384c3e1861d121e245447589192002244a3e1c99b137e25e44809001135118766d2887100331f0c00c44c3866a130c24287391be218748a594831d0a262c495896d211225628a5c2cd05a21cfc09090448c3b27044d88dab132d130e30e82cd05a20c340ca8df1098624cc48c8987222623f2261d14b0ac6130a8a5c9b5130a2eb44ca44c3a296266c261899ca29737645d689791fff484c4804e1591e6243cc84896c9be31d547ff8998970b0cd49e9886511823b249ff87550ef118765318f6112ca25645d6895a84cb0a343bd87490d5205c405d86b119ae282c1f68699171e329c293868d170a0524714949b0c3a1ce4bae826509ce298c46b94830c7e3854548c2250e2b256cc8488f084cb187439c86a90d321ac45058ca702e202ec3bd8749170a526c7148149051a0fb409f80c50182335c5c785270d5e13dc709858504ca13dc186826122961b0c38a87791186231c3fa88631706) (ReplayFast.packedGroup 6 0x13a40ba44d784f60e5e1cb901282eb201c24484d700ce198445183530c96198c1f6877b09f600fc0ba44d780ce192c451835307da198c67f848509d21d8426b828f2392179c5f988a6903f512c871476191460d4c67f84e90d32019c1f687610cc61c8439c87350c5a0a1454d480786a623623d7cdf513291e4e4da848913351e0e4c2848913011d864d9848913311c8648b848912251a6647b848911f5152600a80110aa61e0a27ecb4903b213f4666435389c20d4a2a2c9a918e226aa1a9c8a311b6122c46e41a980ce192c11181bf0cc2198c31683ed0ef60d4c71b881727a64ccc400887709de443411181a9063209e419d8f5a86a7019c325822304a606fc31683ed06a63ddc9e9986886a706fc11180670c9615242a288a30cc2198c1f6877b06a61c8429387b726661a62390c3ed00ce192c33088a3044606fc2a483530a8a198c390435386320d4a390c2230e42244c654899a8e43404434cc223108e0bb413b8a1f11c5152645180670cc2192c33183ed21e20e9c69f87610d1a1a641868b848a8b019cc2e880085db244448a8bb31239094e0df83ed126a36d44a683ed00ce192c4e38663123609dc0a3825304ae0c3418c81a112c5094e1f680670c5a192c4e386631236051c13b8253137a228c4d9877b10022014553887b1cee272471b8e8f1331094e8788f7712c6272418c8e0f145a2f3a0dfc8a300ce192c331862d07da1dec1298935123625344bb89b3138e051c9a18313219e2724401917b0d32230c3b291810ef2031c4de86c319aa15240df81c505d9094e033864b11c6019c33185450e42094c48792c51281094e2a287210b7e019c331922d04a6242c3c9923725851e4e0338663114625242df862d0ef643b440b8527210a1224650425380ce198c916825304460c4c50f84e51146019c33189171ec2435c4868489102e244a390c0670cc6228c4848931124a24a4662892721e2205c49986a912591516400886b0b7e019c31685de872f201457c81472751094e45180670cc2192c33183ed04a6205c91b83971312260c4c2898b2cea122c2df8fdc872f094c40b88a300ce192c33183ed0ef60e5c48d8963134e25344bb89b3138e5bf41d888072fd221349e992f522f615144de439784a6205c033864b0cc60e5c4ae892f12e2251c48a979d13510e5e1298817246e019c32588a30cc60fb43bd8397126e25944da8979188e57a424582d70fe62a744108851057e16f49e9819522f61a64344852726e90e5e129881700ce228c331839712822494485893f1292122c7eb439780ce198c4518253102e0e5c1d885bf254a23321cbc877076e1c842458931072e257a390c87d109a2eca129c0670c96228c33086630c5a0fb467f8253132626644c0891313362514ac28147076218763c9884a84a71dec12990ed0a4e228c9ce883f14461f5c033425380ce192c330866307da2ad41f680670cc6192c4518cff0cc2298c40f84f319fe295c54c82531186377c30e94150f5e1c844da89790d5226fa55ac91b12c625344bb97d3138e30146624a99934e25744978971122a3f5c4d44a63931224ac4ac891112da3f5c4c54a579332256c489899b125a3f5c4b748a380ce192c3bd97710011207e03386610c96198c1f6881f09ee33fc87888a322f225b2451c063113a48dc22a88a311da23c447588f3120261d472f48a3a46e018c5fb8847076e311c2df8bbb18e63e64486489d924a242c4a288ef3212250a27dc4fb1291207e03386610c96198c27595fb102f1dec8218ba08f5f25044928b1912151cee39a87b90b8201a22cbc05902ea165c38ac8ef1282252c2948fae8b2f165c4ab89610d5314a48a7459789124f4c6ef92b7044e4b8429491c082eb0cd44d98985122e23ec4af894902ea26d227dc9b3130a245c498823113290956496896f132e244c4ad88f71726095479f44d7926212244964455a14224ba19dc31914410bee493895b12c6243455a8958835323c447c890311ea2404113994a80d325444b3891f2786240a033c77b00ce43b498e81a9319e11543bd874904e606a4354817100ce1d9c17d82d5263a43b434c868d07da01a419d84e51b3213a484098eb2906135c479892912de255c112859689af520c31f85e310e61ff43d182651b3a5af4478433b80d21dec3a480670ece4c740d486a90d320fb422a817101720bec87686af0d1a0cec279829b14c648dc38a84d709f62144495895912223f644b644d7890a135c67f47158e4a170400d896689f7219446084fb0c7e3b2219dc77b0e9209cc033876705aa4c740d486a90d320fb422a817105f643b434683fd0676238467f82af049209cc2e087151256256472b96bd044a2bda38accff0e2a1cec3d7433b88aa1dec27b81a900ce4c743a486a902e21d9c17d82af21da1a645378009067649342d381e916f11cee2e0863f153224c46d5892c8e2b1f5454888ce80d311543bd874904e606a4354817100ce1d9c05c82fb05aa4c7487686af0d321a341f6830d1bbe571ca9795371c52170403484e5067633fc39d87d50e2e0c4438a89268fab243411289088e771cec3d7c913122a2104484473b8e2e0c4454c89268e2f23cc494990912dd0cee3bd8e2908aa1aa40b880670ece02e487686af0d3229bc2bf8009249a169c2be833b0742148c2e7841680d354dcae384f71b32)) (q (ReplayFast.packedGroup 6 0x3540ba80670cc2192c33183ed0ef626041d98a62835315bc48b4171835205c406a88a300ce198433183ed09d213bc4cc8981132a244c4a289930b7e0ec4952887d109a4bd4279899683530354033864b133613bc0b8c17100ce192c471417182e206a41cbc77b076506fe18c92b6835305c401f80d502ea019c33183ed1332244c4a288f712b65a642df827f2a7e4ada0b8c0d502ea019c32586630c5a05c40d488171226266c4a288f7125a5a642df8285044628da0d4c0d502ea228c033864b037e24dc4a7899b09c21ccc0d441bfa46e05c406a817500ce198c31685bf037e244c47b892d2d320a1451b41bf82e216fc91b81751146019c33084e1037e250c4a48947076215bc65141bf80ce198427081710b7e48dc0ba8663037e244448a88eb0762014c87341bf80ce198427081710b7e48dc0ba8147037e260c49588f500a609dc7ee825a837f13840b885bf246e06fc4768253977624ba0dfc06702e216fc91b81750c5a09dc0a38a3682e3035403386610c96198c1f68935123626244e38999129a23fc2708be1134d03560ba88a300ce198432586630c5a0fb425080d502e20e5c0df90f11eee48dc999887704a613ec272835327a6128422a851304b215bc0348e771139094e27981bf872e019c325817101aa05d445186610ef6094c26b84e90556384c0df8d3f0ec648dc29387c30352644449b44d784a60e5c0b880d5094205d403386610c96198c1f68353113a135c91b8223074e34fc495852724cd135e1f680670cc6192c3308175072e0d4c12985bf094205c445184fb01aa1dec43284d710ee149c29487b7166a261a129c39702e2228c1f6875504a5135e0ba8e32872f019c06a877b05420bdc0ec876486ab214443487d686a7271c26b898a84df09ac1348dcb00020582126c5b5250505c606a829500ce1dec0df87650ec63dd43bd806701aa0a540df87630942228c0b884e90656399c5198425049a09ac26c806b09b6008c85184590e360dda126c3ed00ce19840ba877b02e213a433184a101aa0a5432585e709fa228c0df8d3f0ec6149c186832d049a1b0c98093d3295a1d5471987d52eba158c4c28a91126106fe357872315962cc20b8c8a3094203542a482950ef6019c330858509ee06fc0b88083010e01845a493a5004609bc12686af0e462b2c1bc426f8ef6035414a93a500ce192c0ba86610cc60fb40d0837306ee2b2c393872314661d8c9a084590a4e4f4c1e6800502c220d47194171837e035414a8171049a09aa0b8c0d500ce198425084f702e2041c033872301aa0a5425086610cc6003c3bd9497194a0de2126c0d50942228c3bd87650ec6399c1aa8cb0837f03543bd80670cc2128427b88a31c26192c14a817507da1b0c388871b23f234fc3b18527049a06fc37193d304de09ac18694ac84df01340438377061a49543bc91852ebd09360fb81f5274a021c13741bf9996008a06ac0670cc2235c25081bf06a6035445180670c9626d40ba824c81ab12840df80670c96198c1f680d5072e15d414791c90bce229c08d811725fe29f22bac39709ca128406a877b037e0d4c01f80670c96198c3168575121e25044bc992312ad15d60df803f1146128406a877b00ce192c1a981750cc2198c1f68dc50b2e43ac29388250d521c521cbc0d5037e128403386610ae9035625081bf06a600fc0ba88a300ce1984325862d0ef613a406a876109e6384c1cb87168ec325044bc897112ae089c2df856f28c90356033864b0ef606fc274807709420d4c01f817511461984316824909e6384c38b8529072e03544b84717937e26942df83b117fa349c29390eb13810e5e2508529197620e451e8ac521c65f1a1a9c03f02ea228c033864b0cc60fb44bb89c72a6e0e5c1a984f309d226f457189a686a70fb401f8963114626cc03386630cc218b41a985758f0213da1cbc9c712c626cc4bb894d2dfa200c46191810f0226f21a9c4c1123623fc143828f103e2e020dfc4a102ea228c03386610c96198c1f6877b037e13a41a98935123625dc6f888ff050243c417d8225072e1fcc3fd885115824f4c253852722f50d4e0df84e902ea228c033864b0cc6135c1a989171262642447d44d7926e2474c84890086a7019c0ba86630ef606fc27485bf06a6243c47584a9107221443ea90f121da32f448c435382ea12843bd81bf09d21c5c46799091fae321c478887121da2b042938cba837f05d445180670c96198c1f681bf1366268c48b89b51262642447d8c8709e621a47098ac5176506fe033864b037e09240ba88a30cc2198c1f6877b06a643c48768e130a4e23842518839107e2b1451182ed09ae2ff406a80773229135e64389a881ab128c41c88211f362b1451e857521060354a3b435380ce192c0ba86630c5a0fb454c856f06a624dc4bc891d163225921cbc2251a250d4e5d9884b10562a020dfc1751146019c32586630c5a0fb40df8353072e384c878856f15310e5e033864b11c6019c33183ed072e25dc4878941258a24a21cbc3ed00ce18b4331864b11460d4c0df839709ca1d521cbc0670c9605d4451866307da0e5c4858925269a43c47eb9414872f16fc03381750cc65b6c1cb89090ac60c4c0a38933256e43c4493439780ce198c31688cd04465b6c0a3839686a7245c4a489b512e624c4111814709ad05d6451835319fe) (q (ReplayFast.packedGroup 6 0x253c9a68d1f1be6254217dd5731ec108c626a957309ca12342428231052a2d749398f6112b623c44ac890d3212258a118c8cf092a55cc24684fb09ca01445b1848525fa08c417d9877121a242c48c87d586323c5a118c4952ae6123427d84e500a22d8c24284d325fa126424b89e10e7a08c43fd864b16062abc68486270652047469c82d305aa02543ea85632c6e2e2428347d591fa261c48c9113137908c624a9573091a13ec272805125fa278424287d70c020cd42b18231118620f43ee9805094623dcb4c827928e908c63fd8df304621dba17dcb630faa0b6c17d47fb86a6266a3ebd1f7137908c635f93ff0da260bc44e8231123d1f5691b8c3724e51f266bc897e8f87278439e92470ee206bc361929f01ea33ca3c0d5d913a51dee49c89291276364c49a476b8a5a41423b0c73d25791c8e39188f31ae623b2391c723050a0a0c487472392520a1c484471b91da3e5c4784717a2121e744924715894e25ba388c1d913811abe4b78929270625ca354c9d9120e27149d989a08443252c48c89c1148a270a0fcc1f90246070c1104607947e181c4ec89d7213a2712303ccc72ba5179e0a7929a8b3b24ec303893483b307644ce43ad8a920354a9083ad11a2118c3848893111e302451e8f9f23ea0c4cae644fd89fa26d44e8899b03aa158c50b8b6e89fb13f4a9083ad0ede230c463883d1812218cb32980489fb4d342b187af136e13f449843ad9372158c9f04067891a125424280d50b3a15241d68067137225f43e4899e80cf1cf492084630e1222644318c130b42019a2cec9c312ea265c51d89190876165e75c84a68b13240cace890087ff01442a483ad07fe25f44b789730a27158c9d943ad875a23da1ffc3ff0a2515266ec89808a2701444dc899f25ba1f221ffc0f72482118c1e5891727ae247a1e5c20120b2474c44943ad920a23ec294942e851b00640b884e1051a1d041be428d82e21d0415c4171803213842e3869f0bee159ca0f94bb007e3d0a00cc4e709c2236427081770012006424488dc803312a427288df09c205dc00488dd154e217427480510a5200644828b4711e900669ed80190b9213a4aa9828c81ab25e448089b513a2266c4df87931316075429483ac8033035400c865d0b8e159c8be985281ab139c1ff801902ee19742708167305603520b3c5cb272d035653c93db09d205dc1ff824d0032138400484e513c2059c010801d03da0f2c2c48fab05a603540b844fd8b864dda1ffc019029a27843cc84e714f21384028817700124f6c27483ff12f2262c48089b513a2266c4e7846301ee158c29486c70b390ffe14c8019029a001c6db830d13c21e6453c84e100a205dc00493db09d254843b888c3118e302446a886307fe26e4482899f0ac603dc8c643ff803205344f0879909ce0504270817700120ffc4db89850c6a27fa1ffc019029a27843cc84e714f205040bb93db09d2139427080510ac65dd44ff93e50c6a14a460b88f48227252c499822306aa377455f8cc280331384028817700124f6c32e84e909ca044c1f6824d003248dc4e189751bba24cc4cb89b112961fcc2448d5087db13a4028829909ce00340c8935b03d23cbc94c80068033044c270805102ee00249ed84e9049a05c4273801912a625044a488ef128629dc1d9ce8f075b2ccc9b0401989d24f6c0bb824d06aa044c00c4355a21261d449440d580a20024a908ddf11aa4d1ca0e88c3107a1fdc06a424d89d21694bc4417189d213849ed978f09ca05c2089c4e102ee4f6c27484e50226171c53c88d909c2002401f824d119e0d541cbce8f11b90d562708009107228f41aa88fb1202158c68f435590861f1441c8a3d007e1384004828d12e626d474391f5009a2b4c04d428d80a2122429485632426400c4be424d92f627044818dc3136d044e270865d22fa001c093811283b33a3c4db41d5936a39644df417789c217148be8177000e4a5c0a78a7082ef171424b873e82eb5974379801f1111006614680190ff505c64b7892d12b60b5c1ff90be81ab0354840846328c623ec4988fb1129103564af8e8f12b5020e2e285cd200d019e4ba85631a1a25ca028c6f90ef60fb4033862d0cc6192c33088a302ea0ecc19e80830b2e035471b84ef09c213ac9e98e1302e2271c4c5891d120226a44b28937139e0a1411285751c623fd442687db075a01440bb817303aa08120b8c8a30ef60ecc06a84e109d6384c03385971c6e0fb404181750cc2235c32593d30c5a07640b8851312b9076649792891bc905c6112835481ab035446c408382e20ecc14a877b1146019c33183ed16920e5c17b81d90ed62f541268549231229f4960808309f90ece0b880d51146019c331862d076613a42f3803f051e1384272891312de256c47b89970f5e0c4414380f728921dca2f3c597076603540ba80670c96198c1f684e114ad165e06a881711b10ece06a81751146019c330864b0cc618b41f6877b076643c48768817132e26644c089951336264c2af92f50b7e0ec463b88470d8621ac7538e67002a28cc212872f04360794343982e87670ecc4694513ae1e37921d9c3b301aa05d445180670cc2192c331862d07da144c4cc8995133625bc4c985bf14ae165c2798e3b132d165e4c984f714ca4c1a2bac2251141144e0338663072e136e2758f6089af0ec47f28bb28767) (ReplayFast.packedGroup 6 0x1d9c3be874327d61dfc1c8c05100720214b0a40ad815a378c7d3928086030f146e440ad88a21bccc0b801d1f52290201cc051091e14ec0568bc70efe1df427d839109c2382c277874109da4f341fd83010ed21a341f48ae50d6a010401c8d670aba3744b2e8cb72a42586c46088c71106218cbba9287254d0fa629d848f015a0e4470593cd06021da421084ef00a20fa479584fd08810fa60288391015a2f1c29d83010ed2123c70593cd08421aec0e5874521f90c061c884ef09da003429d848f015a382c9e68bc70e8a1d0427084fb0efa1dfc028875d060217fc289970d2e4e101c39f8007023e4f8c0c790cb16d230e484587a713ce0fa43d496168a2714ec24793cd1e56110466984fd9fe25f42180c0c3039208f4180439189f602b45e3877d0efe14ec02893a109c2025427787410e8a13b4849800d09fa0e7c1c8854b0eba3f8405c9425060207240e2812b032641a4289454b8a76123c3b485eb0e7d144e81d95211d3513f605684ed0a764e8424780511eb21f4428e8cf10a76123c05684ed1eb214745e3877d09c21f442c5877f1a7a15749d084ef21261d143a0809509f6014426e85bd0bd609ac3b482d509fa27044b389ab12062f244a844fdaafa2304406851309fa25a467589528a27018c4b1958d129913f64618c8d0d1e178227dc0ad178e1df43bf805112fa25ec4ba8ae709c213b44b8896d239e118c46188c51812319ca4f839112ee1a3ca034391891e31f2056c53b091e01442db84d5074e1df4056897d12f625d427084fb12e2473c4618c090722382c277874109da3cac0218441293e148c0098a2f0b8a4a2c88843918a760e9c056897b09aa1df44ba805112fa13844b891cf118632342b284fb091e4e8405284fd12ee1a3c5f58b290c7625e44b693e3072102b626a877d015a2704247805109c213b427d81ff0a2502b602888e709aa1df42db853b091e014427084ef015a382c76c8f2b1ba23fc42c5928d09f6010c863844100220b3c51781b289f714ec00084fa8883010c8639808815b1354276874109de13843be853b074e123c02893a1014a02b405584fd1eb214742ae8dd10b165974229854b2c36230c4638c8d10c611022a5d3e31b92001a220d2a721721a3c5f58b290881144e4ea89ab139e263472195210aca18d41a1cf7b068513f61cf8ae5262113ee24780ad144e3fc46e8858b251a068a26acfcd010a1d9c2778a0713d630b2269c2ad25a912969878cd70d6a43ba24cc77d0a950ffe494822307fd125e2c78f612b6e2564a17895e886713a403343ff921e408c4bd43cb8d962c5a11ac601125224247728313204d061e11182490c0248b418982bd030e0b74b4c8147233614b448b423186261dc49a588c2819b03d4373929e80cf139446f89e1092a123411888cf00ce1394066899f046a1b0c5dc86cb13360f2c29392fd0efe1eda1e5c9950f5e121439e94fd10ba214c28283fb14aa4ce44ad8d890c4908d63d78f7f130208d45a794fc846b267c29392fd0efe1edc3b38763133a2b2c34686b3133218ec99840cd8f9e12144f08231119e139411a83cb1196158c2948e8f1072210c5538a3d10421f1442e85050a0e16642cd8c1308660334490828500fa3d840f084a51c550f2e29485631d1e20e45538a3d10ba263c7b08bef262637cc4c642358ac614a4246849713c2121439e81d9094620e451e88210a0a0fec1d685630a52293c68a876f046a1b2c4c743ad93c2134c52842358ac614a45278bad0ede586c3468c6e83b319740b34067919e08c4272848d092a27842428a7900ce08d40ec896f11ee3dfc4ca87af01ee167c42d8a3d2302251414c91a7061a1dca0ecc1d911b9019e2428495091a13941188a790a920eb400c8066875b4bf41d683cb0ac60f044b98b3d11f50f2e35483cb11e64ecc4be43cba42631a488e8904875b4bf44b787af134253f46138c68846b15246f8823512de23dc3d789130aee267a11ac1d911f6642448b41d98a52158c3ab406794f208c4272848d092a125c242873d051a076452c862d0c8a1d0426a874701aa08d4135830d075a019c34683fe875b149c9879467289e507211ac28d046213942468495090a13f4b2883ac83b312341188a790a92125424c8497090a1cf4c2981d90c5a4e3c269862683b31c8c0ec896f11e625cc4be85290a2507660ec89b9120a360c4cf41d983b223dc5dc83cb122507660ec8839108628f441087fd046a0b5416b84fb11f623c4294903089f72a9c42e883f15f2118c2d087df21c1076625381d90a521b1c47d83cb122d08c6272848d2192278424a84850e7a014497e8231119e13ec4ba899713622714305c19d18d113ee02888cf25fa13ec4b788f70f5e268480d8c6889f7014497e84fb12fe241c1e0921289f7233c27d856312e63f0c47d44fb80a2233c97e9389094601442a892fd10722a9c41e882110ba22d428285070b36575c9e0875307f60254079868d05aa441406482d10c16046432b8a5a8463139424a848d00a24bf424c849713c2121439e957309a608c432b861730a6189c27d8931126624b449b8563180e49cc68f8df3127113ee24a848d09ca08c47848789092e1cf432b86170e9209cc269849930a6189cab9805125fa278424282fb09f626044cd87af12b65a64489863918e2267434b908e89f7301c55892370446)))) (q (q (ReplayFast.packedGroup 6 0xeac956957d088a1f2a261c9e512ad1116845946b08823a94676435d86ba25f221bd3c5123510363638d93147d0fa64b68989131a364c488402b8072002405b80bd01061df40bb811302fa1274015851f09b237aa1e2d183128505f624e800300020214147817d1c7a00ac115417d95fe29f4a2a87e8822705dc041877d017a02dc24e80510072002404281130a461f4428e802b01461cfc0be83c509ee3b045699614878b139c2898cd1232d05f62de855d00a200e4042817d09ce377ca0e98eb2afa230c46288c7191a319c43196af0a925dd431d8e8a82fb377c91b8ef52afa230c46487f511361e8c4428487217d044e05e80830efa00e4042817731d602dc24e800300a200241fd817d302e105c227844d0a3e00ac26f96150ca618a40a081551bbe0f14a0e811305aa1da434683e3888a1034220899c878b014401c8009010a377c5b08ef52c2a194c31481410226159438b934882fb108499d4177816e127401c8c7d0011020e05b80390012020c2e28f4081071d8c3b381cd016e127459b80bd00a200e400480851a3605f435d91410fa210ac213808309ce05da041c0510072002405b80bd010a346c8a0849d0ec61d9c0e6817d279a1cfc84b82730a460254af785bd166e157434682d5010657448ef835d16d255247f988c3118232344068ceb20990d764b489ad120a254ca0d921c81072da46ef85bd0106272ca1885da8107377c0da957d2862230446480832d5e20343d18ceb1e3223ba17cc99f1efe25145dc8cde817b02dc24e8051007200240428b712cf61dfc576868d19c61d9c5418b3705aa2b2c519842b084e148c3e88095244a1cfc05e95d103f3139c7b081b592ce25844b48963121a20bc4ac40bd95da05dc5768b69024e48dc05e8896824f0a546cd8148817b16f45768127029202f20bbcd8d09e2162a05ecb690179049e2de862d0ca2185405e829504d902f605e846d063233ac4078c8d100617742d540bd9136203c675889d129902de01c8009010a3ea405b8b710efe2bb43b38a832c8e343439f849b000e02f4328812709ed059e91b8f61112d049e39f849b1a1a1464926857d1bf60d7205ec051007200247d481f9010a02dc5b8967b0e7e126c003877f0ece2b2c2138d0d05f22bb454196470292442c0da8123028202f46ac80230756569c7b08d7c817b007c26e97ee816f00e40048fa9010a02f432280b715ca3a4c3b485f90e7e10dc66940b78072002405e86451f5207e4042812702ce00140bb84dd0fb229bc28e85210282056cc298495016e02e46ef82451ec21c8c0898bcb127d05de01c80091f52343401c81f9017a00240b3800502ee19147d48127010a56ac1e287eb013e008c5b9910b19ca04b46ef87231ec23bd426188f112c263dc4ab43c583f2014401c80091f5202f40b3800502ee19144198d59075602142ae858b1ba21f4445284851bbe4184737877282ef002432295d10ce1059e3228fa9000e283c29187d10a3a02e40db84dd1dbe0f140b3412780a200e4004864502ee049c50785230fa2147405c84dd1dbe059e3be858a824f19140028167024e40fc0a78a510cbe4a6c1f186f30296063205ec051007200247d481f9010a02f468d877d07d2338c3b480b90a42148c24a849b1ba2001cb2e85e72c290fa601c808500a202f468d877d00123ea40fc961500a200e40048653010a343439f8513141e40fc0a786f3253502f60288039001213f402280bd09f60fa227ec01319c65c9a05ec039001202f41f4c007093636c205ec039008a02f48bf8766817b00e4022800903f202149f19317002e174468695ab090a00141f4862d0ca202f48f998df0d1a15742be857f079252fcabb8ddf0d86018c3bc873b17d102f601c80510012001404293e3262e005c1f496330ca218b424285d11a1a002c08a90050a26377c99480bd0a9610bc3468dc1292e09cc11b8123028213f45e58565256e1cec031454b8902379c00f8bec87d3014401c8009010a174400283e9074a152c00f84dd17d9152e1f08d588a2700746e88bec87d300e4004808527c612142e88d0d000a0fa4213875d284e1d246ef8273046e442c9948123028213f42a58039010a377c0058051255a144c05e454b89e2637cad3857d170d144e2c78bc31d4913f64a387b909f90fa6028803900121744686800b10fe0fa421744fda56e2572220c9ab12063b6c4a843e989ee0f9492e8d5883f3014401c8009010a0fa43b4967b088202b4009840719a6011400385d109f6107450181f889f70a944ee41f980a200e40048441015a100c20380070ba235641d583e910fe1da4042967b19a634349f1851b0a2a121400982d507f640141998a2b0046034c0ac81f90d864d1c18588c3118223243fa88830f4634a4887897b1b8a4cd2220c3e900a221fcb3d80390012021432986452c2a11041f487630e86014401c80090c8a194c328876905aa21fcb3d80852e4e0bfc2038403008a001c84b824327c6343408b8f69079218ac3618a3f1b8a4d1c46188c90fea1e8c69488b30d1e4cd2220c3e90ec61d0c02880390012191432986510c5a1da416a887f2cf60fec04283912e4e0bfc2038403008a001c84b824327c6343408b8f69079218ac6ef86c3268e230c46288c90fea319c3d18d292e0e103445943e980a200e40048421015a194c32286bb039a) (ReplayFast.packedGroup 6 0xac505812b036a0bf40be81670a6a0144004808502ee1cfc7d480bd2bde0d94960820309ee187c7fd8524817b04ac015853f007201440048a0b036a0bf40be80850a6a059c0bb873f227a16f49f180831bbe0d7495680bd037e0eac969847f089607e60108fee837f0b8c22288c312ae23cc4b8894110061fd4c7f40bda55a0d3405e4177837e05dc01c802b141604ac0da82fd02fa00249f181f900420f1c0af960d08a218a20fcc039001234347d485cf02ee00ac505812b036a0bf40be85e9004e49ac3a29096837f05dc01c802b141604ac0da82fd02fa059c0418009010a0a3caf793e3114e36dc10180031a7a17a20bbc4e7007200ac505812b036a0bf40be8167010614d42938051001202142ae85830b02008c0bb828f02ba4b049f188a682ef55f446188c7191a218cb5797750b3605dc4be80f7120904ae0158a0b0072002432285c50d6a04ac64541b582ce00ac29a8039001202140da8653037e48dc5a1829902aa1d842e78fa919de2b7c1f68d3d24fa2f7a0dfc039010a234c0fc81b502ce00ac29a808300a200e404298eb036200240df839109ce0f140ccc6c72102066489d8a7f1bb90f164e089031e4624e21c8d8eb325e3bd424382e3118223241db88650f4637742e087251e7a240a0fcc0510072059c015853501060214c75852712f625bc57385c1147e139cc4d41bf861a2a1c6ef41b582ce00ac29a839082cf020c015853f0a6a282c2938051007200240428b712cf61dfc56581c715da040c14a82a1246e06d42de81bf03f248dc0b38f61281906fe4cf8c2f1c66139ca0d41b5805614d4041877f0a7e2b2c505967b038e040c14a827300a200e40048aed039607045b88527010a48dc39f84850936127440a8007024605040b389d512d2272c2e081be82cf3d84ada8963204a2432081c37906e203848514083805614fc29a8a0b00a200e4004808509ea06d40418b712cf61dfc274907315961a340e081cb038e134c316837906e20234043810325b6059c39f849b093a001c1f1812302b6493a0b3c12702cd020e0da802b141600e4004808305fa0f1483a8fa8878b00e40158a0b01060bf40be873e817b377c05e80b7090e23940bb83c5139502de4c189a7134a02dc4d5417d89361274a6a9134810700ac29a84f50a82282c293805100720024042808309d205f432285c50d6a17dc9088b8d06f6356426e980682fb0fa40be89c11c86550c8ec89aa87d325bc4c98f7f12b6265c2b28b9682fb05f44be896913964fd4a0d893b1e921704b5f417d8d8e28fc0be89bd1312258c9e78463172d05f636385c102fa6394495417d8b82066404c975d1c6502deb1d89ac810700ac29a84f500a200e40048085010613a4329817d016e23920bec5c5147102de0be8969016e272a0becddf1ee6230c646859d1ffa377c0be86c7147e3dcc46187f731c50a9e0be8950836b00ac29a84f50072021402882ab055a0a6c15380839bbe3d8405e402b805613cc0da8039005613d404184e90536014400480850e7a126c24e800702b609b4134806107c62d9c69e93ed0efe3b14b0443e387922844abb41b5810600ac01c8009010a4f8c39f829b0b9e3ea402f826b04da515430a81f320e60cda041c02b09d2020a0bbc1771bbe21a451e8f7282ef377c82690072d5e2da41f486c7227610da041c02b09ea014401c8009010a020c269877f1bbe05dc0da941b281a0b8c4618c8d081a121c1f189aa881b260436d89990c760be21f1c4871ea906d60288039010a00ac27a817711ca06d40288039005613d4004808309a605dc042877f11ca0d3447083c59bbe02dc2e08e2505c50d36852817d044e06d64b0896912c658ec4ac417d929a254c4a5963b128505de01580390012020c27a8653207231f2041c02b09ea00e4042805101062dc4b3d877f16d21a345418166810700ac27a8051007200240428ddf0106191405e8f612872044e5078c7c817b259c4b0896912ae24344ac86c71ee622f482c40839bbe020c4b3896912c6255c6c9890c81072da404189cb12ee26f475f84371311020e6ef80b705c60fa404188c31b66247a05bc9d512a64fd4a0d85c115e1020e5b482e307d2103446288c912f627044a88c670f4609ec10093c50dfe2f42015c0510072002404280b7093a02f4041877d02ee044c39f85bd02fa377c0da802b09ce0d741a68095004e0f1416a8d8e869b00e404280bd01061df40288009016e05dc089817d1bbe00ac273849d0e7e16f41ae82e311921e8c46187f51006148c28f83fb0aba22140ab8c81069a026489443c585c6230440683c507c633ac46843e392b623c44b0893f1db625721e2c95719d625021a6cddf278e0f8c347844085c73dccaa1402b80a200e40048113036a0a94329802b017a021405b80830efa05dc0be8ddf093a1cfc2de800d09ee23546ff851f09be025401383ab0c3e363c0c882d503f60b8c4b489c3120a254c07b8ceb1e520d32171cddf00a20f149488a1305c6206c1a4834d04fa03dc4a542e390523dcc17143c591862304646880d209a33ac1e241b58072014400480b7017a020c3be81770226000c0be849d0e7e16f400080850e821d1463d93cd0406147c2ae844f082e10843b482d509b206d4abe88d5118623246e28c8d0f465abc4598f191426241226cc00b1bbe16f42738ffb06ba)) (q (ReplayFast.packedGroup 6 0x26ac336895c82572504c3a84c2815b00ac012808509e202b2088c175120d02f631281810e6102b6c7595672f8222d44578a3d2a86170434980ad017a64bc4ad40bd817a26944b88fc3125d02f651e883d090e226c7e3975d20fe1594bac40ad91ee23c447e88ed11f208949184045804a0024042802b015a02f40888845287e04ac02281759df225aca7c89af12fe48744aa4045a46e059c0228ae7050634aa095c90502ea241a088c0bd015a00aca1f802500120214088816702ee05f40958175120904ae095897d1e4a25a20bec96f12b62ee41888d9482ef25dc75f925f12c505d680488f124be23ca095c1750c7604aa0bac96d05064d520b3c9291dc6497c493412b825625c4792895c8257121c5808bb5107216f42e089f9257a25ec836985a822350fc4e68ef913422764a7c89910c762ed205ec0ad004a1394015943f010a06c4c75956709ce5f0445a88b7191a319cb57854908c618ec3848bb91dc640247e18ae6815b02b40048653055204440b380bd025605d42d2819282eb0aa424e8001004a0024329813d0022012c273800d24c2496401141678f162bb205ec111055202b424e8001004a00243298085005602f40aa82910316424c09e9229045504ae08882a9015a127400080250012194c0158581078e139c27293731f5600340c997fd0279044615480ad093a000401280090ca60214015820d02221e2c1af8cef017a139c095800d2caa0a9c0118e9924de160426f8fab0282013428f8527294622d4646880324f605f2095c583015102f609580bd1df225ac483816712a902f605e975082232bb400440a9893a000c00f80a8815b021400480ad02ea00140bb8199037e3ea494d8141004a48dc015811113ae241c4ec89552a7624f436389fc822302140568005001205d40bb81990ca600aca1f802502220c1c022cddf1b2a0112088c025005650fc35b80090ca602b401c817502ee00140cc8fa9037e4a6c0428dc90776054c92681b9022200347718303032607ec1838ddf15ce27b43ce9063208d0c1e3c58aea86073b8c91b865325e6073c573878b21ed073e4f682dd0f3a30d2088c08500560aa40bd81810606377c0e794fb0a4202540888ad11b2a4e2c77141bf801202b40ba800502ee06640428025246e3ea4015943f0ca61b0c0df8d3102a6052c1dd800d032209cc1548ddf268e230c46087f710061eccc0d9509288a27b48a841bf8012194c01c849b1f52021492686f3003e27a42788c311b5e14820ccc0091f52194c0428859161e007c00e86f282eb00147d4865327020c04698862702aa05d20bbc02b015a00247d480250ca602140bb83bb09ed02f691b80bd025505dea1f86271b920554361923702562fc405e80f99df226844b58fb5127902f6a1f8d4b0b8255ec05e82db126648c449740bdab62503471940ad80123ea4015943f004a194c0428007207e053c52886250de607ac508801d015a02f41df806f19ca04ac07c82a9168103e691b902d1f8a559ca6e9146817b00ac0048653207e053c31286f303d61b0c0128085001a59540c88b4304e60aa491b8607036263ac0cc961e815b13940048653000e40fc27880f8808b2b444ae40258012194c70682a5004a3ea405e804509ba46446ac84f707d60eec92d8006808b009402281bf0a424d740bb849b0a4901160048e0d0ca602b401c8013008a05da0dfc02500123834329820302ee00e40048025040605dc24d8005017a3ea4706865300564854775917709ed05de27d8006817b0a94004865317ce38342d484f10b661394006903924b6001c28e8039880e02b2012c2a50012194c5f380850056127401285a90b661e2c7fc4025801200e400080bd213e00949b28e0d010a00ac0df817712ce25844b4896312d656c42e086c724a6324c2b2895909ce25720dfc0091c1a00ac4aa879712a625444a5894d054e1b1c27389470aca494a0bbc0090072000405e909f004a4d940158e0d287e02140bb84e7036a323441e87f51a5206fc1838ef9120e059e9fc8166860f23043d9943f1a961d3c18e961e837f0c644f88f7317725f345db89aa836b22d4461954913e24fe45dc91991da505de015943f2caa05dc45a88c30e9e27c4b1586c72c3d05de0159655287e3234b57817711821ecc3a79199081a58aa0bbcc8d2d5e20f44f88b5f177102f601580091c1a194c5f3878f017a1274a1f82a5010a0b5411e836906ae4da409584e7001a59540c88751028222d44578c8d10062a74153817702fb259c7fe896882ef33ac93d8095187d04aea1f817702564fd20bbd549118623043fa87b3110a511477c890712aa059ea7c8b55135d04ae9fc8751115e28f409585651da665344b0412b928e26ac4ae95e30d8e2e7a05ec0390012194c5f3802b1c1a1adca1f82a5010a50048ab824305aa4d9410180c3060e005c3c5913719120d5c1b5800d07d60fdc27383f3017a15749fc80f10ea2008c45a8403107a10bc22c85270d863d4cb688565128e0c644ae40bda87e49a435b80bd2a920fec46188c1085e1ecc293944513423d8c4d740bdaa9223043d98883288a390436389d680730a94004865317ce38340158015025e500453081c51a0a1e3a015c02b141604ac0da82fd1f4600ac505812b036a00e417e87470e823062041c28f27c6229c39f8615258100e6041800b0072) (q (ReplayFast.packedGroup 6 0x5646fe4205810a07fe247879883d745143b441e980461bac5a241dd8982163c9fa41cf84da047c83441bf83d24d420dcc56f115241e20dbc3b10916170c7b88b6c82df14ac93a41458c66051c3ed880110ee23040b79035028a10fc10241b39d1a0bbc5048e788363159441c8aa7147a2c9442e8ce103c23bca0ccc6451c525d2432285c509ea13bc3cf94131cc20d3a0b8c1710055062e9be832d0c4e06dc133936283070bd41b741818256199a0bac6d111c9059e4e089cf131a15ac4d54153a87e4f4ca908d4f0ad630cc4e8412b806200e404c84e109da00ac5959785287e54844088d4f1186593c07f89cb247a274207fc6430c76271a04cc4eb0061010e23381dd07dd00e6018802b0ca613bc27084ed09d600340218e0d17ce0a9492d943f0d6e1e3c930804f0132064c01c82d505c203fc4eb89cd13b227144c8895512d61b1c231863b19bd03fe07f812b0ea222bc51e87592a9218ec9fa412ba79e25344b1831907dd03fe0b380ff139626f475f815281ff3c2c2f140399906017c09792f7091e001c01c80ff20660dec28e965d23a103fe97b848f008212ec00b89e909020ea204cc36900be2a848aa405f99063ea2027cb9d06be4da2021c03109de13b400684e10ca6010c154804f02aa194c01884e109da13bc00680430552013c0a0957309c200aca1f84eb09da03fc04c812b02ea060431d88f51306250c3ac827900bd060647f8ebf134e4f3c4a682790ede017e029805e82eb275448289cb27ea26b44a982790b82355c8d8886b0bc104ae27584ed09c2059c09589d5120a272c9fa89ad12a609e48c58d5710d646c20b3c989131a516c3ac412b89c213ac47286c7025626f40a9cc33134d04ae363918b10d2288c4358a3d116e22445f7874f0e12164446f40ffa87e275c4e68ef913b24fe44c8863b08c1026649d8ee3126a24ac49781531265013e9de926e808700c427784ed001a13ac27086530056013c9de80d101321d14021812b008600340c6820f277a08540d992f71a0e02a424780ff0d1a05d453581670f9a48dc0c08f591ace15746eb91db118623243a687f70f4608bc13241818b9e14743e890af02ef29343144175a5ee123c0ba40ff801a063410a92f7091e03fc0bac01702ea18947228627149a0e0c3e841759f5244b47a340ff801a063410a92f7041e03fc9ac842125d23cac85340ff94d607ec0b385cf0f9a138c07f86c30c524d3c39440ff815203fc6ca94eb124e32144ab41678c4a391438f8395075104ae0c180f9841204f400a95ca8087341c9de800d287e03e40c68d3b25e604f400a8011008604ac3e692371a02059c0bb81cf12da25d44b88ae702a718ec61940439a0e189472286270d86000c1bd80432066149ca1f874f115e28f445a8c8d2da21d643b792e32bfa4f3c31d918a825737440108d070b9e44b427183c91db218a42938c4481f303e410f802103d6374c0a540f990ae50fc68380a9040e07143e692371a56059a04cc65325aa02643c740d18ca60a64068404f806213bc0aa84eb09c2234407c804f125103e605480ada76e2342054c35511de24941418940813306440c793bd042a04f202fcc0d2345013e476892f23c224ca022c94b0aca251a018c02509ea017c01282ad001202140568045006204ac19b8cee808b194c0108153253618a42e784e9079100c604c805f004a002432980850056008c27980451c1a48dc018855d09ba16042de8dd71186230444d87b32f8253e2018c0850012194c012805f0132008c27980451c1a48dc81f8a0f1bbe02b401592151c32001c05485bd09d203e404a85250a3e3c7420185270c52156c0a080c5009e00c4461804d1006226c12f846c81f3377c80b8e27118203e435840a99606188c5cd83ab012a05d204cc02509e6002401284e900be194c042802b008a3834054855d1bae23043d997c107ea3be44b594f915e1013e91b8ddf2a861ac46eb85c127f25f040278693116a11b404c902d1006433ca2c41759bbe405c713884711821eac07ccdd716ae307c9fc40a9a07202a40ff40ad80be0094004808500561b0c05684f31c1a293409584e9268e23043d997c101f104ae156806115bd02b602f8025055a002401592d509e61e3a022c085005613a4022405f804a13a401284f500560094ab9800909e6021402280ad1f52017c14840ad801200ac04292bd008b59546a5943f008a17044ea97cd133a2a7c5f84045869a0a9c022899f081a256a022c0b72462121c76989611386270415b89f0804b0114ab980ad09ce02140048025015a12540888ddf246e00ac006817503f604ac13984e52ace5f0445a88bb107a1fdc3d18ddd2a4a411c5af896e82fb28f49a34175801a05d40428025001202b424a8111246e194c015819104e61394ab397c1116a331c3fb981a82eb02140048025015a12540888ddf246e00ac0ba412b810a002401280ad092a04446ef92370ca600ac095818f02eb050427295672f8222d445d88030f464cfc8c395248257011410a8009004a04f40bc85d125361c7471041118ca60a6427393e3001a03467d28111173902b601280090ca6021401580ad001a034414c81551f4a2e749de8111838604f2068c8d9022224a449388ed0e4a24bc06889248223377c08888d9246e04ac3ce88cb02ea3804695417585ba3e0c8b58d2b0fee) (ReplayFast.packedGroup 6 0x8cc48540cd8d2e1a7c27688e701461a341f186970d3e00dc15e84ed0d1a028c0be80cd072617d42e3917d0e7e001c24081af05aa0e42066c69711ce1a5c34f80371fda1a3405184ed02fa171c32d8e830bf6046423f82bd060e1cfc24082d5019a3472240c751115e28f43e1447f861a29cc27143078d1a1a5c34f80a307c505f6adb81ab2baa377ca7b8751060e4ebc45786cb02f9119e4a7891d12f22e2c4b2446181c20322222c973091225ba220c9a90c6e245221fcb4b06fe3a0a21bcbd317ea25b2210cf0512f9103649891bf12bd101e4ec89d31376248c4e28609132101c68908070880726b44d2902f12e10fa64f68b2312110ea64c3898511ea250c4b6852b18850e56c6a958909962ecc02988f4812703249d8809286d73714479890f04fe2502091c12d0245055e4bc897111e6243c4a089fb12d9011e4d0899512b623dc4b7935f132d00de7f686a10b8e011c880950102ae0a3c5ea8fbb048200dc985415786d6171c02395530d42540488080a30d3e1a5c346839527960ea427583e90136055c1fac56f128e0c4c4b843ed8e8a16ea0abc3e925c60efc36596eb1186230446287f50f66319c0ab843b07890fa608983e3877e1b2c3b888c1118a1ecc63383c50c6e10ec73a8973251e25ba1e2c92312264a3c48b43bf93a6253c4bc899b275e1ccc93843a98b8e011c350910106d60e549e5950101463fb434f86970d1a1e641d4830d077e36e486943bf840a341a1d4cd071c26161434682cd0596028404e81ad0cfa19e400380231b9e0e1497e84590e9e116c45c8e6b11bd0e562e381af025a0e4668e94430f990dae2e380472aa61a84a8091010d3e028c3518fed0d2e1a348ff82a11b465e2c12081bf13b61e2c166830d23d21cfc4f092fd040a50dc4d08f65135d011e7f6804723fe011c051869f0d2e0dac1478fbb09d61e3c3a4436b8d1a377c275878f23ce13b4277938f06ca1384a1b8d0111862314365880318ce3f3cb3a436593a225944da891d120225e44df835f84023d721aec91d123224844888e65066f24642b18916853f23f42b188fa808f1a7c05186a31fda1a8434b868d0b8e554c0238fbb21fa1d2419b8a61053e1e2c120803726160d5497e874f115e28f445a8c09107a093cad484e70f5e4d349c784a720b61cd4390879313721b2c60a435592d6274c49189072a762554113969328e50cdeaa980470e9214343c784f1066e0d364ec89af13a626ec7d68990866f554c02387490f1e13c49c784f30a1a33fc87f8337261641a401b804d04820b543a888b50fea0d341aa8c5b05d90d5684189a9135a4034841820112e10d364dc891711f6257c4b9881d13090cde9c78ddf104e0c1c2968337275d011e13982a1051e377c0d58307063a011c29689b9122e18dc19b4047ad32011a19bc9b9122e257c4b986cb25650c769d7899a860f1d3cb6888b51176066c40187a32e2a1b2c4b2894f23762472181c6cb0e6509764b58955135e248c9e18906849f4bf47098cff040a08aead48c072a7d06fe1bc81bf06e50816a1b92fd0f3506ae4e98ded181a1e02089c7131371028e35182050356044c05180548227027c322822b054243fc089422f818a024a115c6a3040a027c05185c71e821914c45869f0d2e06ac7f686a10d1a1e3c8f381990e92509c683827309ee377c1278007025a28bc6cb8b7507c21e5436186772da2313cb2b95e320d623f2107d5b122ca2c9c4b740a38b8e123c1158db9045d027e2e3947d0d3e06ac102868d055a027c0514207a36a46644964125a91a244a051d4b11ec253dcad898952331027e0d581250b8e027c68684f6813f1a5c34f81ab0146171c35182050c8a0c0c3468125055a3f6c011830709ce027c1078141040d083e9fc953b0ee63034a844207841e14bcaf18565040d083e3a788b51006083ca2c8565008a257447c831904f20972107c74f116a081c7b1820e813f1a7c05185c70d46081432283030d1a3f6c011824f1fda027c6fe86270d8619dc1f0865f141e1f4429285270aba1dbc46188c1107a1ecc3a797ec860f0554a618844855b258449989c52eba351c8da41258356081409284f527ce049434f869703560814156430388221bac77e87d8855b239c27494b1295e15947b094f72b62256464d8ebc824b028c34f86a10d46437c2e384e909ea0492153c6ed03d10a463ec912a81471a5c05188e684cb13bc00440a380121a7c34b81ab040a1a8c7f6868d0b8e4bdc11584e1014625944e989371bb64fdc7cb83ef061a56bc18c82a9129e469c7b640a389da028c36589c527f226bc4c88e4d25523e12051c0a304bf25644b0864312b9028e36584ed0146230446287b318ce46d471a91391255028e247876f0aba2e8c051822f945e001a023c95b133e54fc4a2899b044e011a115c48f08260e646c5420792b624b4a9f8206841f24bc4a3895d0632081e16d83ee83571a8ca7d8fed0b8e06ac001849d0146147ca7384eb0af615fc004864509e22e1a0d5c6a329f6171c0d5800722be104c92684eb0012191406985ac8357081c1028fed0b8e027c27580090c8a1cfc28d81ab0dd64ce43ec42078d4653ec2e38207091e12540048645041a148433b84f1196d08362bf857d0a2a06ae01181ab0b59081e35194fb0a46147ca73929d0cee15ec0118207041313ac0044207800a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x256c0de8d16840b24441438bf883fb0a1c1ee40cd8eea25ca03dd2a3006f028c7f686a10d3e1a5c3468037009204640fe820500f6274c4dd89a1135e5a4c2b790b311861fd4a2f84f1132101ee27984f100f620dc3c580cd133e266c9f98994819b05f4975893112e627b4045d93d116901ee67f808b00f61e2c4738707077e03344b886cb11f2251c18982dd14ba1dc2045c99b179a264a03dc07b011605f697589a281170c3467f80cd055204241b982d5262a1d4445a87f70fea022c1ca83190ade252203dc11302fa01ec47c88f5120206e447d407ba5d626d44d18949130a01ec1118279144218d41d8845b1aaa2012102d2fd1c2623a43a788af147a08ac10288d884574b644d64205916a20f497e8bb683fb1a7c474869f0146046427286970d1a4bf43a788b5116e22e441e8c6710c6139c98c905b137226d44d889850d9644e208cc4e109d613b405186970232270c4d889bf030f261c7d689a482331a5c34f80a309da0d34709868d030e14ac69788b5115e22e43fa8a3d10c6166427680a30d2e1a34a1b876f023227444c79175135904663808118830f26e44da89850c86268a083c93b126e24ac7d6892e81b718d47b540cd819a15bc2808930819b5bac46187f50729012606684eb009102d63b795cf2971012602486970d3e033405180370d1a171c27784ed09c2036c115938f0842384c201873f1b9e124c0038df3118223143d98c6707d2066c4b68c3312e9012634b86a11fda012406680370d4613ac27680b501b713847b098cb04be56da066c0490d3e028c01b86a31fda1a8434b868d0b8e03344ec89d31376248cb4994b10c6e1cfc05a8e75111e28f48598771135e0c346dd89e0816b0a5419296ef262a02d49a2836e819b012434f80a3006e1a8434b868d019a24ec49889371dca2424496852d251e5b4431b88b7115e0c346338a3d08761c2c3b7892903f6158c14a925106110336051869f0d2e1a342e380cd01b6061c08389b9040a07f20c3c793136a0c740c3410781461a7c2e386cb020e0816242873e83fb14b40c3cbb1251d041e27384f11c264bf4603876e81b7012406684f5006e1a8434b868d133e266ca7b89130d9618dc832896f052a5bbc5ae84e72125033602480a3006e1a8c7f686a10d2e1a349c780cd133e266ca7b89951226260436590651aea25bc4cb82950f16042498a93c8819b1a5c9c780490d3e028c01b868d0b8e033408381870a5a4a3c45b88af18ce28f48ac88e70d96036c85981011229036e365824920ca1c2c0fe91590ae23e5cb68876f01b60c8a0c3c4f311f5041e34686970d3e3fb40518049271e033401b86a10b8e4bac4dc8917136a041c14286cb09821034832873f281225cc21f83252cd65bba083c9a3020310cc39f40cda5fa1d3c45a88b7107a319c82d89b9136a04044d8409391ea23f414f8e948093024c276868d0d2e028c01b869f0092024c06684f109ce0812049c0490d3e028c01b86970d1a024c06684eb02fa041c97889b482fb24c47728ea91259041e37d84eb0ee2230c46088030f660f1427998770c222342049c0490d3e00dc34b8093019b24f44e9895512465a4c18140938d3e1a5c9c78049014600dc3468093019a1dcc46188c1118a200c3d98c67020e24cc4df894b1232088c65441079a5e26e44da81019e9a2612066c0a30c99024e97e835d2da21d3c77288b5115e200c51e8773269a088c13b8a1f26590126066869f014600dc3518fed0d421a5c2e3830d02fa061c083804901264c5468e82bd1d062d2ca5d837b02020dd43a2836e8203120c97e868d01e602d40809683035a19e401184590aba093c3a789d913a6264473289c4849f22e4431859b11bd01260838049030e05f418680cd006e028c7f6869f0d2e1e2c272810906ea54fc127835486eb1a8c35086970b8e4c5468e83751d06087480f81e529761a2a083c049030e05f418680cd006e028c3518fed0d421a7c34b868d020e4c5415e9677016a0b32183c1d513350af610e81e5059508ae20389ae820f0c34083822b012604243a393c88457041c16a8559017e08ac3a3837684574e3c0fd821d0042007423e822b201613942c6422bb19656dc8068354820f1e2c049d2fd1ec2632c24b8960809303341558fed020e061c007817d061a1a7c05180370d461a8434b84f309d2154497e8e1319fe08ac98a809306de012410e81e52d05061e0c38798849f48dcaff871b295e24fc4af852d0f49061e0be830d019a00dc05186a10d3e1a5c34685c709ce13d432d8c551d060e4c003802f09e24c94127835482fb13b434b84eb01461a7c346938f02fa27644e989bb2d2626444e28563277e2f4a0bed38f11ce237c08cc11913162614365816e8233046429589b50c8613844d1411988c61d3c96688b90eda4db2066c69f0d1a1a5c0518037019a4e3c0be81870e3208cc971962d01361b2c08c816f09d625d20c3c2bd030e066c4bc8929121e2504181c22304ee0a5a0c3c8e7030e2494485894f0d9641920c3d6db030e08d449b418793da0b7445783ef147a1dc4270830282fb4e3c473817d057a0c1c0c38949124a242c4a2922d0ed5061e0c386cb11c5061e18396db2da20c740c38234860f066c4b987752da1033634b869f006e1a3447380cd02fb1c64119817d2c5908cea2e892482fb235408cc6cb0626) (ReplayFast.packedGroup 6 0x369c247873f0b0e533ca3790530a463fc4011945518fd091e3be905e840f0b6c600418391a61d4cae982d52a3a53d2035c0830012139c28c8a7900d622d441e88290305062e3228e1c8307239c46b8f39095a244a035c4e1010a234c27280550e9613a427387530e9e0b5434682072ba653d4a1f806b2d0a17cc2e28ed50bed03a646e8a790106138427284e711ae03a47bf899f12264c643208f5e81d312242518aa710ba158c68140838e96138427284e909ce149cb6f9219010a234c01280e92c56091cb0f86910d8e062c04189190c824d9c4ba82ad00d70a540c1801f00d65c420c1c29500aa472c0c18a972932008a0c1c295010a12540108581078e137c8ab9351030615ec22885210406489417a968483070a540428cdb0306191465594b6831700940c5852f11bd091e27284e1048d081e24a84e109ca286402a40e989c2139490c805501d2139c274802502f30214c2a4025a4320214469849500aa1d2c29386530222595c18c8025040e55cc12a80390b8a07645818e8102f21b0c4f888c311921fdc3d1833b0a5e42aa0bcc2550072171487486531606008cb3090150602315ca3c81790a421cb4355928084ab194c24a85cd1fb61b8458196611d6a008a103c74b2432009404288d300aa12540889657063258ac1239219010a234c3a5961f0d223dcc156886f040d091e90c8ba500a9009602a86531c1a45043c78247174a00920c5d219010a234c02a96df12263d8402c899f0c822e94b0f869105f1020e3a584e509c2486424a805509ce149c274811104aa1a4c041828f00aa15c424a8111284e1e3c66d937d03162a5c5f185cf212e160428f46938a5e138427484e52432015424a81111226139cb6f8571133e19047bf85270e9617143cc86452322587c6558bb90d22148467c820305aa5a1212ac52f122623dc90c808511a60154b6f892d04aa0b6c1428a192c3e1a4c4738f7f177219043488cf88d273c244b78f3f1e26206a12ac52f122623dc49682850e964bf404280550fca09543258baa82231464088467785321d849f192d50f1e013c63e80d08a3f009c28f46718ce20c5428f8a250a4519c60558a288cdf1b1c887466d85ee06fc11f465f96d2054a324cf2b241918a67868c0b05bd187ea3e80848c2f0ec4701461180a60eac88f927a852f089c14b42fd99ae0bf430844978b96125a308ccd7026a091466b81350a9e2b9425e85fd21e6125a304c08511a508d649b8909127618dc11a45a397d2168a303c6071282242c4a789512a0644cc36246078c0e58b418995fd2c025732303d521248e5b444618691100630244bd89cf123e09ec26145ff8d2a238211ac929126e2494b6d82348beb24544d68201189517a624591268bcf1a548b24253924a24ac47682531211176e39f8c7b217600a49a991068b7716fc2bacac30ae916de34886c486fb14b457e42b985720df22d9d7d712850dde4cd899d130218d47bc421d869e0874010801d02b22e1c7f1837b1d050876731834e820b04141b9837705e608722d6c9390b8643122d4c693273a2acc62845a591a63e5c46745a19f2e24a22c8c5cd0e7e425486a9105035e2d9c5498023276a33922c6cbf5117a42ca2a0c52b09163e1c337922e84df23442758bab09da55cc316864b09c24f4c195826f1232247448f89110ad62452195d3d3138e4ffc4c48541137909be47288d11756192c2708789052a13bc275832b2ae609ba2c1c32504d109be31682950b0624044df89a927ee1634b8d884711821dcc186846515fe09bc0b08117009a368c83b816b1369163614a89373196462c142832510e609a43f18b3e8b070a54c258f612316234c434832514ce3b1c134456b8da215aa2bed46f29b5114e229844d0a3915ee5f2947f04ce173c3154573810a123c2f44571851e03622adc31d0ab3303455c454b852a2d722a4caa7077d15062b589a68a7f1e34530837306e2042410b8016868f0b8488c8289064a2d7413480e5059e07b408e9087068d039629f80e5000114fead980e500050c5e2b983170ee514de16e905c8223316408845198532277a148c15505222c3a143d361050e2182289c28f04d229f4075929489fb0a3c0ad84fc8a034f8c39f85cf290913f61348a7d09f703ac03744dd89de467a26cc6911d110f6e322941e850f0a1c2e283da89a747c403e44c38c6e287c39b8c14896b347c46187f51812133c4058b3a893b4b9ca7790ff092f1724a4244939d1a4b5c87544819ba23344137447f8a523f5223ec52d193243e221fd935270910ee7e489ec8857481425a442182b60192206c649247645a2203c5cf0ba25242201c42b0d790fa63fb8f8287c71a44363856327f62f4a1eed0d50e7d0f162df84d6812f163c04b420f8e96083a0cfc4ed033d0efe250920e84574e3c1154395a1aa10fa1c8c4c107290dd62b291cc86df170c693435d8b7e20c21aac48f1b150d360028aa886775d746ee41d9800a076218ec227067500ce7068032861312549084303892a40e215ec0a70a6d0a7e50794c480b3383402c425f891e3da20d2c7b5005502c60d28a0e81434aac01540078142001a01ac035000d00be0178006805300a40034027804e001a016c02d000d000e00180b080030004058406f800201ba127c4e918b20eb414a89df022108ae48e890113a21f7c4bc41bd9336)) (q (ReplayFast.packedGroup 6 0x6ac67f865b21fe02bc04f84950b8a13c405f92fd1c262fec3b783ab07c2230c460861b0fea1ecc264874f135d06ae32d80e101160a8487f84e7015e027c27a8495001202142e284f111a602fc5fd83ab07c2186c5f881ab12aa27644d08907135e27140298ef0835704d40d59193122623dca9f95f5128906ae4a5891911fa089c18c81b504fe143a09ac9472afe0c64b6840bf8cb60a8493f8135017e191c21084270d79038611b80af013e139c0d584f125fa038217fc99f1a9a2672070c4951c2603843b742e39372158c4e140e19186230441e87b30e223124473409f8116038404f8237810a633a04fc08b013e03862e3865b054243fc07080490bf217dc09a839d0726298437e801681c3196c15090ff01c22fec1dd83e10dfe191a070c65b054249fc09a9591017e191c21083e52d1e1bac3ca40bf8cb60a8487f839d0726298400b94232d09027e045865b013e13d405f8149052a139c3c5985516ba08dc84986a12ddd02fe2e3865b09ce502474183e117f5022e273808a813f196c0248236811713d40708723015e027c24a80bf010a06ac045893b125a24bc498929312724244437928e835726ec4ec89af13ae424417188c2811706ac045899f13721aac4be408b811603344b9896f12f62edc50b909081170b74045899d132a1a441dc90908117022c16e962720ba26da0d5ccff132625c44d182dd0956417205fc49511a652c417f88e6813f06ac070865b017e002404f8a190c8e283c1f08be2817f038405780bf11a652c42d094f7295e3e5c498852d0ade492205fc0af0b8e06ac070865b0e7e315411b8e830d1a00dc7f68393000e00b482981e906620b4c166867905aa02fc3ca80f10756157467f855119fe0fd22a8c9a113261d4445a87f509910fd61fa8751095722d441e993d235612aa1fac9af15b62c021dcc8c311821ecc3a882e3934264f44d741ab81c213d4057865b119e0abc7cb88d3010a06ac11b80370ffe45ca11bc5c70bf20b8c2fb41ab815e13d40d540e189ea02bc32d84a306d6038424a8237010a139c4698ddf19d2230c46088c910061ecc3d1823b11aa0ee457a895487730b646b083490402247a11dc90512fa254c0e989ac81370fd404d4113a5c6044a11bc0e1015e13d432d84a3035713c424a92fd1bee139c67f8e132afa230c460883d0fea1ecc1dc8d2918922702070c65b015e128c27a85c7035613c43c784e70e921c7c2a8871b11a61cfca048bfb07760f8411d802f0bee17ec7f68237062a0b3406480e103d11c6e683871b1e351c7e2e380a322a6322a38dd2fd1c2633fc6038ce68477171c11d94231fda17e2251c7ff284d06ae2e380490cb617e42fb8135025a128c1ce8017072603d40d591010d63001c16641ab89ea0dac057800911a606ac6ef829709e2139c90c8e132491128e0048ecf28150a5e487894112f2066c14b42ff8b42537435842e3915a0e741c986ba815f139c32d80af05c61c4c24a84f105fe13d4251871791be2c1c46c47138b8e159c34f88ad0bee436c34444a39c2633fc25189b1132e2694385cf652165128e3b78a1707731dbc46388630b36128c9b742ff85fe13c417180af0cb61dfc69f81a105ce0e9c58f814909ce1ad4572830d0a4e030424a8cff1c261de49e488c3055620f44019805273a24b44c986ef11ed0d9650e899685ff02bcc6742e3815e06940bc40af8cb600fc17180af00550b8e01f84f50cb60f4c384849505c617142e485cb0c9e50a417f828f20d2139c026949119fe384c01e8241016a0b5446188c90fea1e8c265923516fe25c473d891485ff1254469836b1bbe4d1c1b288c3100630247669813302257342738cff1c26629c5df8acd11dd0b8e32d803f0e12234c27a941707720bfc3858bd5047e0a846ef84f109ce33fc08982e3118620f440184a930511c2e32d94170772004c27a800b025a1c2ca148cf50c9e1c4c14792e520d2139c94a4713a852196c01f870909ea139c1b587128e1700fc32d94170e1204b41dc82ff09ea508ca8e82412d0a09cc2788ddf09ce1c2a389cddf0e17044c9dd82e28e13171c2b3869f326a17dc767839d0726008485486ba8a9315244234707a34a38f2196c2a1065a1c2494a87068e130a84136906909da4692383c06f30fd1c0673888d28dff1a847f68a610dfb508ca8e46fb8f2221da35bc73f1b9e43540d786bb25461ada379c28f09fa176a000c0e700011bb61a881af140a4572362c78b1ec11aee342868908a2105235bca6b06e11ac61888c611f2e232448487a31cfd1aae16e852d088315bc28b437195260b2a110c221137d0d862209420821f1dfc15082f706e20de40708361021d108614a92d31b1a0eec54b949904d209ac21080228d5326bc4c98c97134d1a8e02f873e8d2726944a589b11266135c47e45f382aa17cc27b808915a517ce7d2815505322e7413481c320dd16062e28fca8af717ec08b8e828abf25ec4c689c126c2240a1dac55f0769147ec7390e28a33426c37e94aa8a03263c4c2898d1312260c5ad894312560f5e24583d689bf26c44e089bd129624cc245868f07af17041eb44d7891609e411191268207335c65381c702050be64c789d113720be44d640df81be19b419691ca892b125447244ad8a561d3c2b1911c892b1b1c473433b89162fda17cc48b09ad0ab628095ee84ab) (q (ReplayFast.packedGroup 6 0xc4c46a47e392ee47844de47df936247844b94707a3c22352190c48b224a2194190884710ba23049868706836306c45db47dd80f239723ebce132dd6230c3fa8cff107a387c4d289a31d1e264a3e7d0d913511f2e3ac89828f8724bc24589308f6b01443a589d10b7e142a3d8ce690cba0ae23d5cd4313350e361c689a88f3f0c3495f479d925e24ac39b88ec82d305a49c7903d0d96183239bc6390e6d142e4e580511399130e189805322d63c7c49841b98626522c81588fb037223d21e5c31304f71b2c2618915028e09ec1e5850b0ee1130e3ce86cb028e09ec66e93092576230c4018c0909851e7648b89110372244a0d4c9150352242447589110dde301430b479b925e24c48ba892a8e6f0ec40a3805304fe2f047f3884f0e6e40a23cbc915122e24744908fad12211e464d489b522da2402306c1470ede230c3fa8c090c1a1cd41c888da83572cac2b781ab13711e36bc287c9165647842d74781a3c223b23bac07914611db6b7d89748ed75c1c4e7863513191d664b691e111e91d5e60487f50c2e4e8c47f474d8d8621e239dc0d71c591c8632b86b916191c7e31c87b0841f083c3a745dfa316177a38dca6d0e9d177e4e68ef90bbd1c66882841f039113ee13684fb04d1195653e846509e613ea153c6550b9a0a9a128c7390aca2d5c12884ca8e0f078470b46ff89d20a3c27091c88dfb0b543e944738f0e171c01b80e30e5211cc7678682856b141c15a87728d83088449946bd851e1cf43798e3d20d11aae4c985291349101e0aa936905164d948fe840704811a86a2c89328c8f007400f83710f9918ae1898a470e31186e97e8cff20222362304d0f903690efe41e83be8bf7173431197f5226236b22f1d14d128503e608680f88aff1a5425643938afe25521b4c3690322064c0a792f2819b0f3c06689ef0725176e04d8085268d0dee2fd837b14b115fe64b894c8acf25d4ab989c28aa31a3c5da45498e7a4772291c2f7282114765ea8465022e058401081ed06e1146e18991f48a2b0a3c963450f8f123882262cd7f01c912ae2b384ab282e1a7c2fb99350e121074a5d8cd72e4d12ae9ea970a889b17349b8862a80771cfc4f083850792113445f803a8947171c8b744798efa1d22213c4a9107e288c2f144218cba12721fac55d29123b621f2c05907831e3c8a040f985521e2410c8663159e33040c9811701f10ee634a89988727266429689b2871b16fc4d3414b8e521cac312862308e611e40a591a102bd0d1e29588de86670ec425a432d84f23a446ea4125824a23da185c225076e3bba097c12f1ac6090a14fca0f053e3a8429142898512097c50c42e38fa2162c28e42b3af4a1d8a061ca0f018e030c7d0841329b50976a4c912f04d508de29880ab0afe2e8a0efcc6115c2459a0e4c0050baa1aea0acc1c91f710386507946f0a465e6c338407189ce13c403880bf013e056407084a282b301c4278809f02b2038632880e082b301c42788e1325fa02fc04f81df09ea056408941df88862cac7b296ea82b301c42788e1325fa02fc04f84f51bee04a40ac81d7892a50fc6a5925317e1056627a8df719fe384c97e85cd0e7e4e9c0ac8aa50d860eac3b7830b18d623020acc5cd0c4618941dd802f02be0c540d682eb140904a61c6922680e302fc278809f0012021432884f509ce128c680833302521b0c24a85cd1916189439f8071023a056499c868503d2102c28d85150d8203c4008811481371dbc04d8770836b1ba447f894d0216269a094c1b506d602144698ddf268e230446487b30f4623542f382d9025106d64bf89070e3225544d7877100a6230c72e88031376074c30441ab96561ba4399856f03ae26ea05fc4f1017d04d6c3888c2817f027c05f8651001204d4a504183af0a1d5417185630782075c4da413585ee1dfc6a4939b24d903864738b2b1c26543c0d58c3a817f027c32782a109ce13d405f8009088616bc67f80e1065a11943838afe81c3384c5959785111615245fb40bf89ea139c05f809f0c9e038446188c1107a200c3fa87b303061b0c37581df1a5204d49e793f91c26011434a80850e9e234caf18565123223f413f831c826b230c3fa8d290b9a0a840da80851916234c39f91a5090a189c12e83ab0f56132434a813483bf2a5c66d41b591861fd469481aba5fa33fc46087b3118620f42538f531342265487c89988307173415084f509ce193c3118625075646946458cff1c264bf426484a7132503862e682a109ea139c07086c30c4a46942ed40e18ede1734709808511a61bcc4f88044817f125404f864f054202fc27a8aa30016038404288d3035615749fc8183118227c402284fd19b6524c71e8a9706ae080c53e83bd047e46247fd92290a4106ae24a876f118223a40c1c8830f6650fc24a8d4b2c6e1d3cbe695e32c56294cb8d82b31fbe18f4262891281c3027ca1f8cff1c264bf40708c9505fd038649189cd13b2275c31e8bea817f0024709943f08865e1459592fd03be27644dd847f13a5027e32d80af0116027c27a80e10542139c87f81ab19fe02fc27892fd1c26586c46188c10fea1ecc0da92e5068e41a494a804d2922132c0c189ae836b384c97e8cff036a586c46188c10fea1ecc6948c492b3e25420dac92313b226844eb8907137626bc4e989550ade042c63a939e817f022c07082a109ce) (ReplayFast.packedGroup 6 0x33c49d892b127224d431d8daa819f1264275824706ee1df426a88dd25da1a34279858f019e0ebc4b688f523de149c3d28b7e875f13cc3be8051075e18b45b4863b08f20aa44be40cf8efa135446e849909e6163c0678b80875f297c6d593d312f6240c5769909123d0dde4cc837712dd033e4bb88ff23de149c3d2406989ca23a446a80a100d213ac67f406991d213c446988d500d2109c05088dd09e6033c44f893511fe269c4a68279063a014c7db40d19aa61914275821c819f23a427888d311aa01a421380a11eee13cc3be858f00a2052431688e11aa619142918983125e26ac4d6975f11f224544d48285184a3dc41d787bd10ee2dac03e86d5019e0342291c6450c5a23742b785ad11ae148c2ba890310e624022d6c5ad126d15d61128f928a47247c439891c884f028446e8f7709e61df402884eb2b221394150862d19fe15d44c489a71392109c439817f0a461eb44e3457585421df40288d530cda16d40848ae50f09109e279894d11fe269c37493c302fe246a034c0a111ba3ddc46980510bb215d4275959109ca18b467f86cf00d2089c4a295e7084d1b3e27580a109ca33fcac8862d054217647bb84f30efa014429186cf02fe199c3d6c66d09fa16d43e387848d9f176436740698c5a176403486cf8f722adc4c940698c5a014424a88d309e615bc0bf80690b821b3a2bac4eb0ae91b3e2ec8ec924aa0c64af345758142234c2ba892d044a0ddc2728cfe86ef3ddc4ce85c100a2267c3be902510ca244c43b8aed09ca0dda2bac0a111ba3ddc2798051091215d44768903120a1ffc11286ce8aeb235c05088dd091217647bb877d0f5a2bb49e98575119d1eb605088dd00a23ddc27984e50bb22da42448511119e0894c84891f0d1e36aa363c489176910e6363893518be24a21a0c085082201c42d243178d860d0424a4057976e20e451e8ac5062e078402b9082882300249648030831f35c40d3946f0d0e414c2088022827b0a6426084fb0322063c09e8a7d08ca0c349e840fd887227da068c7ad01f9013e1548653009e03422acc5591c8d1006207840129791bee2df86fb182924c607a92068cef13ac33b440d9e121034493c4ed013d248e27692fc922f1054343490d83da42f2485c11702c1241e170873f092e547247dc0b901c923c6004848f254122fe2e4946f2e6122a648c856512291f4600993b908162fb499c87d0914f237c451c56511b521263288b44886f10dc5e989108ce3261c76589be838714ec83880a50ce102ce2a68cd70a76281c05988488323063c0e1819091433fc42c5489989ea199c71448978eca338c936422d851e017427584f3239105161118277045a0edc0a2413b802a085c0d381c90275131614a8b5d064a13149bd4895807e17342c883dd0d4e056c40ac1af231d204e028877f05420bdc33690eb018249b22c0c78916ba02fc2d24403a7c60342109c76127c620520ecc85d0a3100ce15084e70f121dfc32e813309d20034ab881931026084c55685810066100a047c1d90266223c047800c9127171432b84ed100d223e099865d054a063c0c981e7201e42b45ea87ee9113006402884ed0115036e60487f501b51ec65c887b0910b31542c345f98b8a4c142fc487f9f7a0e7c702487d84fe287a43dc27f063a303474e487387620dba437c691102d0be64a188f51306261c67d896c83bb077417c486193a626fc480891d289a25e20c2c55d0a42384a06fc051051e148c3bf810f030a037a42cc05310061fd464f908312e5215e02888e682c7058c57f484d9cca239a422d47f20d120fea4292e52529208e3488bf5111e28f44114835835e0f72419c9290b1a24ba418c89517a5071e3bf84ef038d1c7e49089ad131e1c7c4e8482fa1aa12fa413c6cb0b1915a600a8568887f028c21f41c7821e2a0c0e38cd6855b0ab427e90d48d470b843514825804200745c347e38fc623fa40fc9a71a4625c23d0c2010f412076473881788c64de45e944c791f225c42638982902b0344276800c902326cc50d894c901f24cc3c0c7811251201e3fd873e8523171414846b595ca1ad43ae8d35000e41123c0c9250f0224ba402c8fd134a252c02993368c7b335c25b968c853f0a7c48746338c6618f46cf4633924218cc4e847ff91ea18ec47347fd89da2da23fdd0d5091a056c2a4447b9556572c9d5847a8fd7053c86a47e98d8641f232cc4ef09da00346d481cd2ae25e22292c9830c8226b21d4c3b50c820ea44c143b5920a26b44dc83b512a5127648089b5129e0ed629583b4882725b4494890f0c7201d44bc42e98b8e1a0a11bc237130d0af64c1863913510a7e4b6864112f90a2e4c389190c82270a11bc639137d082e0ba9788829f053c9de41cd82660a9455684bb048505d632c828b093903bea37829e8187030c01140ab82ea238a022c045000a03bc055801d041602ac0228005091e14941c583dc81df01142478af30826174c3e892f7034e54540e68c4c81870cc40d140458156030c5d1853b2dce3f4419482bd034e191c17482d5046e0cc4186852709c223a43a988af147a1dcc022876d11b6357458d893281870af424780ef01da5adc06187d0857b02ac00f848f21a203bc16996350579030e05582cd1fa2102ca2080c3002d1f962e485cb24891e7e136826b02821e7a338c48f0ce11f7e02987df1e3e)))) (q (q (ReplayFast.packedGroup 6 0x34cc6ad412989ce237c250852f114e06c4094808511c2239c46e869525d506c6250852f00b2236c8ed808511ba292403c90768217042c273834b0362139c46f84a1036a021446e8563021608a40ec8665055208640eb85cd054e13d43a4832904f61dbc6f986c30c460eec1f580a706d20b320ebc8df0a5e12843a581d68363139c46f84a1036a021446e848903b21d2c2978377067a08644458b2b0f4a06c210cc4e711be12840da808511ba158c332874b0a5e08643c491950d861dbc30d88c086ef139c085834b89ea05b20dac8d309ce237c0859055116a20f418588c10a5e229c6ea8bb7128d042e0ec84a111be13d40da8009010a234c27388a7021655cc02c8780821714bc15f84870216301c6f442bf935a251c4d38dd50d2a625a085c52f0216254ca85894c82173754546810a836b13d40ec88df0e96128446e8563036a55cc273827b0ee60c341a582bf07e224bc23e89348697158c4698dd512a6253423e8946857f27cc17082032a3909ee25088c311821fd43d986091a5106d646e84f50cca237c297874b049a2f9c0da878e849b158c4768925240224a20dac8df11ba13d40ec84a100b2139c0da88f312821c1c4b841b5891214bc2508dc711a2460446188c10fea47142df81b483b3237c250852f09ea0764ab9824f049a0afc46e856304f623bc49280f7054a1bf461442bf89ce002403a878084f713d429785632302230446387b310c6417460b82d52d2223b2126d573094223cc4a0892900b2002412687df12e1093e273816d8452237c29788a702d9076627a874b11be14bc0ec878f09ce51b4453878102db4dfc6348fc302da22bc59088f883b313d446f833d09ce229c0ec42478a5e16f42e393e92c3507660ec88e684631f4c556839d14c107662978231128e3d9464d81d917b508c6297823111f2121c0d842318a5e3fdc46d40a3814610fca5d818a841b1e2475d41dfad5e2acc7e041b9849e13da0d2c8df11c650bc46b40fb81f609f4187935f046103ee07d88d6832f23e44c189150c821e820c6c7610805053e499893b11da24ac49680fb8a520eca067c8f711fe1a6447e8529322101a647484f100d2033c07d823109d6234c188877d0b1e053c4958a8f0056263446e8783031a262c2e191f5118216cca138b7f0c5a51a478f418d8efa2a3c015878311ba2634469831109e6163c8a089111b26262432284e5284e2dfc2b79178829f053c467417f941e1734106414f91a60c44279877d00a22a3c24a802b11ba053c14784e502fe479c8f4917320d2013478f803d03be24520bfc77d151e00ac2728cff284e014424a831118c2230c7368999133a264c6c9817f1225053e3be8a8f00562374028849511a60cf4279818d0e9218b42728cff0bb6230c64688030fea065c113889b034a053c42c87b8834b234c188833d23ce45cc13d87ce832f251c8c1856f22e656220c6c8d104e61df45478051092a234c4f888c3100601e45eb414f920644ec47f40fb819e01a447484f100a2053c47381a511a60b5c112831109e6163c02884eb031a33fcc52941f08f212541398c611d36230c46088c90fee20343d18f83057e0d2c47a890311f2065c36680fa831b234c00c8f96829f01a406788e909e208c427588d305ae08941148311067a13cc3be858f029e23fc4c4899916260a0c3f983b7147a27e454e8819293a392448d818d0372237410492c909ca14ca0dcc4890a4632d427f9518831b014401592910a4623720a7c8d300a2053c24a802b11ba06349e9822518c23a6c46188c11136220c24485030cde26720c6c02b11ba0894188833d09e61df40c6912520f23e5c7ca85c111864b5448188590b2906360c684e51325063601588dd091213944c1863b13561ee42a8414f91a61394123814f031a4b247cb418d85ae089418884f304122374931818d0b7626a20c6d12520f216fc46183e91201053e46982d704520cf4279849f015223bc47c8487029e08240dc8900829f01447cb877d08be0894114833d09e600346c48fdb029e42b4979818d0282304473e855d11ba14d41818b36848f139416b833d09e623dc4c0899305063e5c12392c930523d2c40042478412266c7d688dc8463215c47440cf80d20cf447484f109e61df4028803f048e4bb426a849909d6125434688dd019e0ebc054831306ee088c1184377927216743f68770819f23a43be84d511ba1264123803f00d20cf4278858f00a2033c2ba85ad06ee24ec49c859d087221a44848a6705324b5427293dc8b5b1df426a88dd00a2091c24a84eb09320cf44cf968105324b544cd84e527dd15d60288495131e26344c48c5f12220a6496a898b16fe15bc72e804d0f3d0dde47484f10932033c279837711c1148e14c92d5138e3eb45c043778efa135446e848904924bb43468247093201441bb8903120a31444348a3d2122139447c4377b2122ed42e093d3123e165496a40cf80a218b45b4829908f101a647484f10efa0144034824725da135424c84eb0d1a2374067842712da25f44bd89770c760ddc4b7442789aa0b9c26240cf8efa135446e92ed0d1a091c24c84eb007e01441d780cf0e72088c4948939125a16748f788710a4e2eba1d7c95312a225344a189450c760dde2e086c6819f1df426a88dd09d61b243be84d511ba4bb4346824709d6126401f805106ee) (ReplayFast.packedGroup 6 0x1d2c03f808702ba027c32285c5069e098413387490f1e2d74c2a415d810e0c3446f852f009200cc453816d00fe1d2c2d283250f1e239c0ae8e29079e22bc45c8a3d10c62d5c5c14087810e012401984a111be14bc453816d00fe19142d2815d052a160c30a861902b62d7404288dd0e7e00b41c492031a5e22d40bcc83d072d057646f86450066229c25080490e9614bc0b6807f0b4a021446e935719fe239c1e786a90ede22e44318518810f128446f852f009200cc453816d00fe1d2c043878f1c5213dc04f834111ce0f3c1df88b4810f237c2978033114e021c2e685c50251021e024874b0942237c019816d0a5e229c03f829504d2056c0ae8149010e027c1a0858111ba01340bc80650776188c3618e5d135a05f434a89a682f32d140f486c314da39740be40878092128446f803302da14bc453807f052a09a40ad84f71ec2234c149825d2df2021c1e181bb0e9a188a03fc74b0532055496a878f172a4264469865302aa0c3454b923b0fb201fc2e688af092a28f43bb416d809212843a5816d02f245041f293690ca60d5c203417982da00cc46f852f02f2230c460883d0f661d3c2538485143251820bcc03309421d2c038816d00920a3c45388df09ee1dcc3b7830d0d86125457f846504ba17340ad8c8b2df223742c2840f0786116422d8c8f23ad05b60248033114e237c3a584a10a5e05b403881b502f2239a0dac4a10012229c3a5931f118505e6a1b876f061a1b2c57f898b135201345bb8c1282db1284019800919fe012414788a711be05b432e824725cd05b601988df0a5e1d2c5958f6511be1d2c59580490a5e50dc1868aff009a292476e406b8a5e1d2c6a78bfd149d00ce02488df0e961284297816d00d6002446e856302f2139c0198d4f109a293a019c8370066023a0bcc00901d101ae024816d18b205e407480490942139c62c88df0a5e2e9424a806b16d229b4473881711ad05e602484a111be14bc2b188dd174a01ac776871a82db237c250816d036a22d441e8179072d06d60b688df0a5e139c07484a1010a234ca5180a300fd05b602488df0942139c21984e90222002446e856302da262c4c786cb105a3a3a0b6c8df0942002446e8563091214bc4738c1310be20f473281d4821739944e340498942237c0b688dd010a234c004852f009201647b0957323b6575caea88a7116a22ec27487f70f4602a462992228093237c2508049021605b446e80a3092a02144698c0f1ef9028e00485c5010a028a0d8c74f0d1a14141fd876f0d8619ac17488e48217042c46e816d91a2237c297911711be158c244852f0ee6375418688d302da20e441e8821116a141c3a9809505aa0b320b6c8df0a5e32ea094c49518561c6a085c04911be12842978009010a234c094816d021601640d881b5092a5c144f885e2836b2e9400441b189420024085805902da04a404288d311be14bc4538dd5057e49e44a9410b8216128404288d3025206c40b6804911be14bc0da8207128645344a9420791be415445a87f70a5e375410388a711ce13a48a688f4836b021417d88d28363012446f852f125645347b09573127505b609484a1010a234c08588df0a5e23043d9874f0d2a05b417d807e82db002402c88e68253128404288d30012012446f852f131204a446088c70f660c2c431871b126a173402c89cb182634344534129929a128404288d311be37544538129126a415445a87f709d2081c47f4129810a002402c8ba52521042e46f852f02162374c4a81288217042c297856319762a9c41e885d116a166c3a98773067e2352085c52f11821ecc094810b11b904a6250875300120214aea8059244d042e29791168093237c29784a10252002446e85630216641c46f81290942002446e8563091214bc4698049115e28f4410876f0ee607842828507087a1cea024c4f5094204a400488dd11be417416a80490a5e1c6c08584e70ac605b471787810ee637cc18684e3059a069c101909e82171284094800911be042c0d8866111ba158c2978a890f123d844698e2f0ede1dcc361830d232a085c108824f20ba0b540da424f8ac222d20dac74f0d1a1ca423a8471002e008c04e82cc8093139c46f810b025206c433084a100122374297804915121e24521820d11a606d410cd217118506d62b1852f0ede1dcc361830d232a085c10883631a6e06d40ebc68d25d506d660d87288093139c46f810b025206c433084a1001223742b184f5049e1e047178dd70ede1dcc58486c3061a038c02485c7094633cc70381ad043506c6250809f0bc904a627381b10252194408588df0e96128429788a7036a075c03885cd0b4a021410c83bd077609443b78df30d86189490381ad02bd094625088df0362042c0da874b00e2169404288dd0a5e23043d988e721f23d944d342198b9a2a943118627023a1b0c375916110f248ca0dac8a70362194408588df094214bc02c8f6111a6021446e8cff036a2abc536871b02fa22d4457883d0fea28f4c0287110ede09442a041b587560ef41dd81b50d1a29b484a8f810dc2057c2e681d9823a481a0dad19302f906c609486510216237c250852f013e171402c84e7114e290c469808519fe301c3b786c30c4618941f0857a8253194408588df094214bc094809f0b8a016427388a711b6476c2438c9b010a301c42388dd0ede)) (q (ReplayFast.packedGroup 6 0x50c47f891b050a3c9c25488d3108620f43e288b500fa31a4026854b12ed050e467810d11ba14b424480bd00b600cc3c3911505ca2ec446e852d091209ec6208c6920ba234c16a84c51c29043605e805b00661e1c88a810704f6128400480850c96388446984e503a609cc1278a6d07fa5eec45a8c8d0fee29a449a89091256033631f8c50817b128405e829311ba14b424480bd05ca016c124810704f600cc2c7810d0862033464b833d09ca580c5c086e9057d04362968489126a325c49d40cd89421d2c2188bb1019902f613d82e5001a016c083803309421d2c208818d11ba300c244852d095220f445a8c4118d2417446987c905aa1e2c262405b806613cc01980bd0f16041c13d84a10e96016c0868aed001228d46a7888b1806139446e88e704f2088c595852d0e023eb4991410d80b600cc08384a1119e3e5c469808509ca091a02dc05b11ba067408380bd04f600cc086805b11ba14b4244878b0e364a3c34682510296233c25088e1113a088c42888690285052e2e6814a82870cd40a1835284a300cc02d88dd251e1a34083852d0e36122405e827b021a1e2c2de814b2f460d4a0a5c64b0dc213940a5405b84f6041c2508033017a04343c5874b0b1e13e400480850c963884469923709ca09cc12783fd054e22d445782510fee200c51e86c30dae1b646de8dd5206a016c1a285bd1d590a9e5369237236a475439288ed125e0c64243912684a322d445787f7147a27c46de405b8f16192c272824f1c42188c312814b1fd2016c002838302be00741d091c70b4e16c4290405b89ca1e2c85783c9269e2d4c02d836306da3e741f6424f8b9a1b847c08aaf0d3a2a5491f8a4a817b09ec2508033049e0a9c3c382e509ca094446e80090b9a192c71086e1155e0abc34e80bd29f6169c8af934e85cb13cc01942a78066041c12788cf09e6128447380a905ca002404285cd11a648dc6ef830b10022304174825713e20a9c7cb42e9929a1a5469542e5806623742728250854f1b0c0a0929a849f00cc279810709420b9412888dd010a00c42d241078066139408341b19df623720bdc52d0912215445a81b0820f041c0bd88dd0a5a122413d84a10066093c10e84f3054e15bc1c888470fea1ecc42981b1918606c2153c03309e6128413d810702f62374127821d125e251c48a89a911f2088c0a382bd15f5093e0198d5309e60942083c17b11ba09ec15386450cae0b940838033054e1914172865d0cae05ec46e827b314a234c12788e709e623e447a8fad1201093e12488dd0a5a122413d80770f2e0a14127829516ba013426984a685cb139401942a78066139401981d309e609240bd88dd04f60b9441b878711ce0ba41538e9705f725b44b88fad12f10ba601988370f0e239c13d892b125e3eb472a893685cb05ec39188cf049f23742968489049e0a9c4b8856f057f2edc0358838854f14b4305424f91ba12843a582b129ba0c2c35788c10622093c83c88f882f712840bd8293810a169210ec5c50c8a0872068c5c50c8a139406881d38f1605220bdc0331aa6128404288d3001209ec149878709e6139488a8e2102f61b0c0e98ce882f7171432293950f2a05ec1bd4293894202140198d532baa234c13d80a30012125414988c11d2e4d1a149c74b0f660c2c773427b89e200ca0e9c8c31182200c1858929125e23b40e9892484a313e41288929125e23b4261892484a3094447c88f311de0c4c82442518a5a094429b8d5d116a3d8c4a3425192e21e944a0424f844a0a0c42088da848f237429688e71df622d43a78695134e25343d288fe840f0a5419284c504d609a417280e52882414c0b041658b8e4f2c0d785ed0d0a07d40b241d587f644120ddc00105a106d600590fb259d05f613b890e82db31a446a40e39022269a06bc6530c8a125438d8cf70c5a19145368436810f23e427a898280ff1d842748110806700cc02488df094214bc0438bab2ae6192c00488dd0ac6035c7b0807e81af237c25080330092021c5d5864b001223742b184892ae61e2414a852f191e166c07993a501ae242c232830d2721035e46f84a1006601245d5864b001223742b186612ae61d2c5ea86ff05aa417498f88b4810f00cc02488df11aa021c46e80d702da158c2978c0f0ee61dbc361817d10ba166c19f80e282fb158c244852f0f66214c8e2874f0e3614142de868d1e6105b62b884890a5e301c29785632492234c3b9830d02da0b54071c0e320b905b6b48851c81c712245d8402f8ee61dbc18686c32512382434b80e30b8e1e6434289e3005e06b40168f2081af33f446740878066012446f852f09420024042805911a63d84aed87e9082101ae51e88210ee601ac3b7407f8942234c04288dd0912092419e8789098a0b5482e8517115e28f4410877300d70784282850701ae10f41914033810e237c0248033114e05b403f817d00d612840048cff0a5e586c3b780370b8e3b940da875320aa31a416a88d303360b2c3cc8d1d052a2d740d3802d06fe28520dac4a1001222d441e88e70d960752035c4a1001223743a58c03165601ac8f2876f036a3d3c45a41b58a5e1d4c82a8c6905aa234c0cd829516ba0b3427a909282fb00cc03f830d010e50da0aec8c710c6304c7b28982810f1284019807f001233fc46f852f180d01fe0b68033114e012446f852f0942) (q (ReplayFast.packedGroup 6 0x2ae00e88e881473cac0ac82d081331a24342956108a24582047c1b30a76038429d81c30eba3dba037c5cb115a04dc3f2856880db02ac3b7405d801223dc4a287af2371016e022848f0b0e4c0412a8dcf2656063c97b403389d600c646c801d806613cc00e85bd00ba016c13d80330b1e128403680bd0b9a174424a80a311ba021404c88d30062272c5c089c900de121c15b82a10f164a4471e81268063007405e80a311ba128404288d30b9a01b4018805d092a29b42de808f10da22d48b288d4814701b400e80bd0b9a041a018c03300ba007405e85cd092a01b4536827b09422da401884e511ba4a3c05188af139627243748d84817b01b402e827b0e96128401980091a9e2374244852d2596211c27281ab16565f2c264927927bd01b603684a1003a171400488dd018a22d482e82d5017a4b2c43b40c5894200742e28009036102f600e85c90b96171402d9691017a0a3c0e794912d0902f600e85c504f601749c780330b8e12540a1406d894200742e2800911ba01742e384951c5e42ca00ec03309ca236c250805b006601b4150878b003a45cc00488dd0ade3bec0bd401d91c200cc272805d0942007446e8cff0a5a2ec43f3928e814714b42508cff24424a3c34a89ad180e42ca00ec06d00ba016c01984a1003a1254047401d8f160024576808509e60a8400e823f037e0424a8e9767191500761798a6105ea53ec205873f02fe2fb400e942d0209023e02d80332b2218b45368f8d09420214469805b00661e2c0048aed2b2218b427284f3118627c4047895108da3512047d1ed19b501b601984e500d901be5368b6912ee45c44e5406d80de017413d806d135a269c4c180a30d2a18ec46e8f8f251d01b602d806d051e01bc01984a1017a0c34135804d018a023c46e40c5a5a2420a05ec0a311ba38bc83c40a380da01bc02d80330942023e004841109e61bca036c03309e6023c037874b094201b446e8cff0a5a1aa41c9856f0c5608643b9406d811e00cc037805d094202144698ddf014629b424a8099103e497c1b5848700d9028e46888d50942021446982271bbe0024047806f00ba09ec3a580a30d865f644008819118246ec3b9855d017a0dac4758a21122902f6329929b0fa217ea051c2270942176c92f88c30d2a200c47f8c9f134d023e02e88e680df00cc27288db018a09ec250805d00de237404280a311a612543828ce880df00cc062827b00b602f4279864509420174047943917f60dac03740bd80b609ec250805d011e00cc9c784f30179031601984f300b60a3c3a5827b0942017404780330b1e0314322850d0226237467f92cb0fb604344d6897116fe23e48b3891482270a3c8f48c8a821b016c147852d259615bc60388470ee641ec84140c580ba239c46a84a100122374965805b09420a3c13d805d011e4e3c8f487db10ee230411586cb0ee2318418688d308ca05040b081f503da03145e78cf31205031613d805d271e0814250805b051e47a49e5805b09420a3c00488dd20d24b9402e827b0f2e4a548b394910fb65a143d98cac817b235413d805d00b61284047800911ba02f447384a100122374296805b04f601740478607018a234c1be82d92bb622ec36587a308cd031601b8164817b1224250811305f602f44d483cb128d02f62b78391151a5baa037c4a100b609eca1c805d011e12242968c070bb61b0c24a8c6d02be07cc0f6802119e651ec4698ddf031641e434689710bea251a02ec05b094200cc3c3805d00122374244852d00de470c32b84e5284e301c2ed86c308e62c242b7983b0e6501be01984e5018a01bc019805b0f0e13cc660805d0942046c05e828f1c7a073a05ec03304f6016c02e87871982128400488dd25d61a3403784890a5a031405e85d30296043401086e5031a1cac20a9724823709ec01987870942017400488dd0a5a1224660811b0baa08b405e40c580de128402d803300ba002446e80c50baa041e53692ea818b01bc2de805b094200cc02e800911ba14b41508489238a23043c38aa319824bac346963f020e22d409c8bc520b901be250805b0066017400488dd0a5a12243c384f3198201bc55182a125d61a34536963f10aa22d4461905d05aa041c12080c530ad041e00a82170a7e041c1868ad72865031610182d50f0e4574bb388d30212031415a83790aba1c9c805406f80de00cc02d878709e6330402e84a109ca052c116828f121629f432a8e3c829700cc02d805d09ca128400488dd0a5a12243c384f3198209ec1b580bd25d61a34086818d0296234c6ef815715fa492445a856f1006562a0c6c015110d052e2448cc1094244043e681a704361cac25486c3107228f42ed406f84f6016c01987871982017419a84a100122374296801d00de1b0c98081f503ee1c6c23288b5115e302451e90b302871394a10406f8942016c019805d001223743c3806f0542084408381d70e5d041e2dc847709a101be01984e5003a0084019805b0f0e13cc66084a1020e043414794bf00de38f2086c03300b6017413d878719820cd4250800911ba58fc461810d0dd25462086c489156e16fc1c6962d20f1041e250805b0066017400488dd0a5a12243c38cc104f6509c05e92eb0d1a1cac0f28684817b0cd45368703287a2eb42d489ce80b700cc083805b05ca02f43c39115021a2374244852d119e) (ReplayFast.packedGroup 6 0xb2401480c911ce03cc09a89a512e21aac48a89830402118c38741359b0241e2007c1a5010a022467f874b00d200fc028801111ba04d450c85cd0ca2315400787410566070c14d81d306620cbc01185850dd601840df926d018208ba0e9c2b30b9a09a40e08619037d070e04481350e9601a432884f6838335dc93641bf940e2824519868280c317340168385071206fc030844d26e2099c341825d0d4a52f20dfc04d08aa424c94a8e5d01d61b0c1668a090d0504d6042808919fe1d2c03481270022237409a85d50ba607043a18e13039e06fc02696f9061a3c7c3f089a4838304d42e985d50e7a01440d280110cce1d2c034803f010a226415985271576070c0e0804d01121d2c034808519fe049c46e830d1c263c7c5be8971187a264a0e0c2b30e9601a40428011026a1cf42ea85d3007e06940288899157607040e1c2b329b602ec4fa8ea30aa60b141638a3304e21a1c05e8160826b004404280890e7e315409a874720d104d6042808918aa04d40e0c747037f004404280c504d206b40b0413581121d2c0348051034a0044333830d026a50da0d2c0890e9601a401f8011010a50243d887130f32171c34f87430c8a413c136802d07120dfc7a24089824e1d2c0348089007e0144008808502ca2224219873f145e17244228745261e149c0d241bb92de244c4cf8997130207f447b41a591ba0694473408989ce02220bcca93017a1bd2066c5d30cf6001c1684089807e0144008843302f228640448667019905e6008874b00d2049c028808511ba12540bc814f0ac6586c46188c7107a218c0ce85292ed5067646e8563072e53f20bcc051092a049c00880850339022601f84330e7e00443a5806909d2021450c85870ba602243a2947f0eca399c1788a330096536c16282c704e2419c34340cd807e10cc39f874b00d20144042868d02f203343ad8ca7112e49b433d8fd2819b03340d8c74505650336008812700a2021424a80cd033b02dcbb540cd80a21d2c034849500222da4093808511ba053c2b1961b118604dc64689cb12422754066898e82f31cfc0288011010a1d243ae8179039e022467180e505a20c549c34179824e01440088085143202dc24a976a8113161c2e988448023021414c86ad031e1d2c028803f024e01a4040817905661d04044801909ce13a4006819520e21da400890dd1a21065617790ad1a2102260c7874b00d202040ca808502f20acc3a08089036206743cc9409006e171c68c802c833b063c04484f50362424c026874b00d202040ca808502f20acc3a088d9024e00fc02886ad053223740dd830d234e35bc166821f1a22281c50483f307ee0674b6b8023081201920ddd4371e3e231c4d689a51352218c0bf41b1831e1d2c0348081032a02140bc82b30e82237446c848900a20a64569826b02820c34a1b88c3107a302418381b1094e2374294930305be270a0cec76905de281c8568d1108d610141f996d68113063c3a58069010206540428e1302f20acc3a088d9024e00fc02886ad053213dc044826b033a06c601b85c7275a17da044c08926b605341338d6f043e344401b901c833b237414c8ad304d60504186943711861fd4be98f570a52239c8ce8a4e832b0a6404288dd259201fc5438adf061a013478f80b71325063e01888e882f31d2c03488df11b223742b18051092a1dbc0bc88c282ff14a42b184f509ce11fc5c140b7803a23a40288495024e01a446e84890942059405b84f509ce384c0bf829915be013472e803d134a25c40c6c6ab242505fe00e88e900a21254034814f14f605ee294870a829f270c4ba89bd031a270205bc4a1003a23a40b28051092a049c01f806911ba122451f80b700fe13a4033814f0e7e10c42de817b02fe158c3aa883b22260cda0bfc01d11d2014446e8489086201a424a8a3f094205fc98185292e6a063662f891882ff0074474805100d212849d981de82f7284c47f40b7803a23a4028849500d223743ee80b682cb00fc02885c50c8a1cfc5a180af086650241ca415d803a23a4028849500d212244df897913a2158c2949213120213d4274815d0edd056600e8069137e12242949213120223a402884f5149d049e3bf842682374f4c093877f00561d2c0348e1300a2586c4608883118a319c001803f0186046c09c82d511921e8c24a8195023a0b0c134827305320a6c459933514a6215a09cc051092a00ac3a580690ed21a3409c81950ce62754276876a827306ec16540c3800a12441ee838109ba12fa001c02b0e9601a47098051024e586c460888310a61dfc2c28555092a149c3af854f0a9a02cc1ee85d7070e0e2c00183150186116427684828007237404a80030a0e191c2458195135a26ac52989a6824f00ac213812719ae153c05982ef07ba1d942eb81c105a2191c001412780561d2c0348e1300a2109cb0d812709de00fc3b1868d09da04e442b4157a7be13844d6414ba59222520a1c4f9092a42cc27784951c26586c1099742827312544618c09191a04dc10993d32c9904de4628c671186323421b8f88824f18b43a482990ff9046e2eb83dc822717548d4410da61e02ec936410985c20914120829d027102ce2a780b2820f44041cf85fd025a08f4417410586e223ec16940e1864a2b5488c80e513e5031616582d305e2039205ec1f103ea414c16588fb04e1))))) (q (q (q (ReplayFast.packedGroup 6 0x3409684bf1e56192482982d10662008c340867f024504b600584ef09c200546e78425083e12e409694db02860a643a387451555050e834826b222a198c68882c90e3a1a1a096d09300ca414c063d3012a25028e00580610e9601b435b85d50e7a373c044801111ba0324453812d026e050c277800d014612fc29385570176031ca6d82cd009a0c3478f8773010e2692051c00b1b9e551ca48801720d2069c10a86630146064a0a1c00b1b9e0a643a387452b9611ec0e28569034e0b4401384be826f13b4005412d8016373c01784ed074501b6030800b011223743468d71019622bc51e84e10016373c4538df30ee60f74003830d0cf60b4a030c02f00160a3c276806d00c21a6c8808b1480db002c6e7801101121cf42ea95ed309e13846c78585079a440403680650dee4c04202812388de1162036caff058a536a030c00b0e7e20d49518a93020a2bfa017c0110e96002c01781190b8e1adc1ee8061025a392a017c74b0112004446e800b005e13b43c78837271e01b405b89d1139e0f8c4c540b791ba4e3c03685630a5613bcb0d88c710c602dc2af89d4816f138446e938f00da158cb0d88c318122f744628c670f2e527c2db815680db270c4ba89c1137e2464348882709c22692017c089001613b446f88dd0ac614ac008800b00da05d4270802e80db002c27088dd0ac614ac005865709de0224008806d051e43fc86a9069009a20fc849824105d6440435c839f097e1094043876f0ee61b0c186872d02c607940d140879186231c3fa886320ee2e0a036c01111ba158c295802f805e2354440806c805f24dc0178a8d0f35004604488dd0016004427686450b8a1fec5a18799016e224c0434115916a22e4074c7f510c6420c5c140878e9623743c78495284e138447380870a563784915828b123225d4348858c816f002c27686450ff61e642e28b43052a143c5ae849509c2013472e89a5135a24544d589830a4a0f8a008c0890016004405b82950b06143c5ae84ed02b6013486a8a19092a03a2078cb691a5e22d445b88e7191a319c6ba97072c2215e448840e991ba138472e89a5130612b44d640b791ba022400880b7019622e443188af116a1fdc00584ef0426092415880c9114e237c070c7230a5603844b8848b00d503862958b1d1579032e697875112660b744ba40c989c2002a062c933137a246421d8974817b125409b8142816f02243a5800b0ae203843c784ef09c24504156403d91ba00f472e89a512e2269c48a89830aee26b2044c4eb0015021e05b80870c821494044898c810f02dc043897b011225c2043c0870d224a4c4d582dd088102de48f8915011315bc6a64087a0ca20ca030c00b023220d41ee809902450046005868d0b2229b2007c0e911d1002e0c78011010a23743a58051024e01a4044800b092a215c0308997001e26fc0c3809f029d0186044800b10ae014424a812700220184bb58993010a1d2c0348e1b00a200440b280af0ede266c4c080db11850186044800b10ae01443a58069092a049c04288dd0a52003c709876f02ba399402b80771eca021a02bc8c710c614a47b28b82801f002c04280b6801702140448cff0e9601a4093805111ba069402b88850016003c27a8e1311ce237c46c852900c2066c3658ffe80c31dbc5a6802d82f614a45c1400f8e9601a409380510022021446e802d061a003c70980f31e3e04d402693df20d21b2c14d80d4805b01440088b690e9601a4093803f010a237470980f3005a02f4134829b00c2144205ece39002202140a08161004206b40828cf304d616f414d81dd00c31b2c06a402d91ba03cc72e876f009a230c13582710fea0a6c0a097d30a2218a406a400b810a02244428057034a014400886c3017a0584005800f04e209a4062829b0cfe1cfc01695612529003e3a5806900a200445b4808519fe049c46e830d1c261ddc07988c3118a04d43fa8c6727be3d5cac2847f2199002e00880850112221402b80bd02c2003c0d284f500160324030873f06623364011844b07f20dfc0168b7b036241a205ec32f0179032633a85d30022003c27a800b01121d2c03486c3010a221402b81a5024e014446e816100c20c341988cd90046384c225877707f2230c4648b7b107a1e8c3b4959705aa4ad4065406184e2021405e8011001e13d400580570112014484980c528820b3433f8a070e7e00b4ab0838e80af003c0d28085011233fc3a58069024e237450c85cd18aa0324709858500ae13d403086c301e2013472e803d134a25c40c6899281e3049c3a58069001e28642e68085011231540648585034a015c27a8061002209ac13886210e8a0acc0e08a07084a10a49694061a4ae188c5a283bb014e00b416680f105e2045202bc74b00d2021462a8cff024e00fc028801111ba384c2c280f30386015c9818061053614440e9852912de244c182898083a724cc4cb8919130e642447e406180c209aa02bc8dd049253f40e989c312ea26f44998919130e6424366805683a723742cc88e708c625b452492132106024c02695de8387014442f885b0fea28f46b2876f037f0eac18b40f3935a26944c986ab2436260a064c0850112286462a85cd001e06943a58069024e014400888dd061a0cc41978b7303d2384c37587d911622da431182610d061a2c1d583850e921a344fa8a090eb6) (ReplayFast.packedGroup 6 0xac47484e11fe2149c29888a7017901be09b8089052a0a3c001802b11d2002c247873f008a13ac2e585c50b921384a378099061a0cbc0379511004650944578ff1211a235204cc5c90b9651bc0d18dd1117d01be001802b11d2002c275848f0e7e17140088089051e13842e485cb28de0114186832f04c6544401194db115e3fc425e95470a4e1ae43a98cb905aa01ba044c00b09da002c270800b0006123c39f84eb002202242e585c50b92073ca4880990e92032c25b80ee8197000c005848f0e7e172c2e4946f002200ac25f85390a7a4bdcb778def0f1e1ae465c969f00dd02662e485cb0b8a073ca48802b11d213ac45385bd091e18b432b85ef092a586c25f81671186149c6a68c090e3d0226001802b11d2229c005848f0e7e011404485d10b9e51bc04c830d065e008c7f880c98a4e02f678a871a813352640d140898022000c005848f0e7e01140e78089061a09a408f85d709de4a52044c003005623a40088335065629b4005848f0e7e16f403dd5111d850046001802b11d2002c02284ed05321bdc008830d064a00bc27784e10e92003427588a70f1e01ec56f9511115e216c044852725ee2e0c64882152d2e064c64e813101322622044c011061a002c2768299000600bc27084eb008a1bdc277800d00f62b7ca888869091e1cfc569811f005623a445385bd1fe251bc2e48a6d011217844d38099938e0ccc4e440898bc2262203dc26721260644b74402f8cba198c329818080231ab414c800300162a1c8d3826b03461384132909280070044474800b000601ec01f802f007b13bc109402f801613bc00888e900a200fc093807b0016000c0a58495019229ec46e8723277642ca001c07b005e0044474812700a201a446e800b09c213bc7098003036600f4293875f19ae069c6b782d1061a0254a1b88c1118e214c431850709162e0a01ec00b002223a4017807b09c2000c6e7813707ba435401e90710ed2551c2f584be807b002c270801111d201a4017807b026e000c6e783cd03661d043a284ef001a161470990d5024e0144503808920d201348498065292200f48298023097e1b0c202842308b10226093803f00a21ab40ca400380160f7401f80510bae000c06182f1301101ee00584ed002223a4028800b005e43543cc849507ba17242e284a50b7a049c01f806909c2384ca12807b2c360a6435684ef0cba230c46386b5001a18f43fb8c0910c64d6cbba949f02824a9c5e7861303d6055c141863511e901ee00888e9001600bc1ee85c521aa1e6409380691c2602f2035c915130641644d6402f802223a4093805100d2002c017806b0b9628bc787848d013213b404480bd035e01ec0bc8a84817b23a40288069092a0144b0d88c31812527c4628c67271e239c05990cd04b2416446b40b3938226fc4d285c32b4502662768645100d01ae017800b002223a40598127007e014403488dd00d6052c2e893e3092a12343b080cb11ce01445b480bd0132388a065c00b002223a403585d1029600bc0288651114a1f6419780d3020a561a04cd743100e1d0c9fe826c80d700bc005806b09c2022614c84ef09f501ae017800b002223a40598127007e014403488dd00da12540a7856300d501b60659647161604fa035c02f002223a4093803f00a20224460806b10d6591c065806d12ee243c4be857912f501b6017801111d20144044806b013201b446640cb8baa5e32035c8c518ce2304441800b016600fc3b4806b0d4e175440a409985e20b140728270811337ccb0d406d805e0044474803f00da17548ae96472f1901b600888e9024e00fc028961b11822314464888318ce1e8c03582d505e201b4169830d0ef60a0473f88e680db002c090811b091a1cfa035d3d3001602cc028876919c604e2017c01111d2049c028806911ba002c0a0815b023e04740a6873f090a3c3c246802f00c201ac6f98099118223143468a0910a6319c68e915d04ce098404a850907f61a2c36188e30f3e55e4285406b80c223a402884952c365d949ec88e70a8a23143148c672de5018647480510c66142c4e38637123500be0088069001623a408f873f091a161408e811702b602cc0028051261e01ac27684b30aaa0f343ae86b306e2120c20c8458802300bc14a800b00c20044106808916ba01342c1806b092a13b43a588dd09c2397445389a5135226b49158e65130501ae00581190b8e0f740d7809880c300bc008800b04920184ab9826f0f12081a030c02f002202243a588dd0016060cbc2852b09c20a545ae8325067a1d2c005824905622cac094848b1b9e01ac457875305aa3474ad9937a805f0044044874b11ba002c017806103061f24bc2852b09de28d407b80c91656166c42f885d10b61fd43d98a3d210631a4a1b804d16ca300a030c02f0112004400582b100c213bc270806c818f1ecc697406d94da237403688c3118230243d98d2f1dae028e276867080db229c53688dd0ede1dcc76b830d0a561d3c03688b511720134074406d914e29b41248aff04d60a6406588b5115e22e43fb8a3d10c61dbc0708ed680c300bc00880890e96002c6e7806100da1adc2ea80a314d6048c1cd8f59084613842c283cd018e0b2c16681ad2b66396a063c331065e031a091c74b0112018409b80a314d6002c03686b70baa1cf46e7802f002213842778585079a)) (q (ReplayFast.packedGroup 6 0x384c46e80010cfe0b2c00185cd26021e6436188d125e6005c0d990b10e8a1d0404d87910fde230c0b499652d3a20a448c891518ca2442008c0050002004201bd01304b6151c4b840179656004e0368e5c8023307439f40058002382400b84ef00260b34002800307ba173468786810b7a43543cc801111ba06b446884e109d613b4006803700a200fc0d990b1215a34ec0c2874503125bacb4e82351186231c11188031136218c402848b098d00de27080011c12001400883dd0b9a000c6e78013059a0b542de90d50f32234402194db2bda483419e803700da24bc59589a9134e1be4ab9805a80db014c781403789d6138447488a711ba000c01b88d0808713ac27088e9114e00047048005002223741ee85cd000613bc00982cd05aa16f486a8799034e2344026807301da01b44f98037806e14ac91589330446010a036c00311a201b424584cb00863c7c427824b241501b64b88d0b134a021c58240178002004c16682d51c120f742e685bd21aa1e646e78005002223740d681a70a4e335c2a188e9002e008c25c94db09c2013493b88a7006e04543a94037914e000c46e800111a20cf44f980370df255cc4678223008626a44d3805b828a2452021c48b30da132a01bd7851656300c1118320802f000470480131b9e000c00f84b921aa0262009c005000238241ee85cd0d02373c00881ad034e001c05380170046138401b8543084a13b40094037800238241ee85cd21aa373c0138005034e001c00b84e1035a029c0118681002212fc27584ed0846004e1e6858508b100460d681a7008a4cf497b8023089e369ca384005800238240028dcf057500160008e09000a373c01382d2800b0044002842d083e1a1a002c001002242dc00240118002382486a84bf09da1e6465740058002382486a873f0002005c70490d50b8e35bc01a84eb0aad000600180050592039c6e7800121aa51bc01380070f3200448258035002627d42a680f5122d004e001801101ea004a01ac4bf09da32ba009c011000600141648dcf00024354a378027000e039c825803511d20f742e68799058a234400986870d1a4ba400b81cb048a13ac6018183008500d66b8868701ea004e20a8ecf083e12fa008c00500020f742e685bd1b9e51bc46e90d50f32001c01382c9058a0c3400188d121623484a8e801109c2004c27695731ae232bc09d86871f6612fa009cc031656088c8924011a162237418686c30dc613840d58b2b18061de424581d0800300146e782c90b0e1754247800100261aec00890b11a4200d411c86eb006e1f0201ac587091a123c00288dd090a025452a83fb09d6384c2848853118237ca008c0050592161c2478dcf0baa039c001904b12610016186800311a2004402d80350b0e17540d7915d091a023c05181c9220a044ca1a92a3083a106c3618d2114d613ac0288e1311ce1bd43bc818b118623144018c67014a001403681410c424b4c05e8223236605f412b40bd925224ac82c8908800b161c246800514a213b41e440a58b0e123400184ef1009028e01a915d14121a3416a8587091a0c3427588e9114e0fba047c1af194e1c6201acdcf0069022624588da806b022486a805b00220c3439f80350d020b44270808f05aa435439f85cd0b7a000c468805109d613bca1b80a90d26230c3c087f7184100d601a90d50e7e022400180f5011e5d8c66b80a3004603ac9cc954713ea41c41618686814707bc18a8a090d0d023e044800321aa1cfc2de805b00220c3447484eb09de138446e88a70d263c54295816d0f0100d686a873f0b9a16f4044805b00220c3400186c30cfe412c16884e101d64e64ab082d5006a014447484eb11ba1a4c295919a8113435402d801111ba0c3400188d1216234844748dcf0f321cfc04785bd0b9a0b5498a84ef080a138427585850d2602242959486811f000c468801121620ca469090d500b61e6439f82d10b7a17340d3867b0d0219fc0478099a9b613842778072811f23741869547006a005c0448449097212ec217408989c2022460185af09ae2caa044c4ed08de627a02dcdcf00b60b84a8e915d005257b202dc01111ba00fc474830d00b61cf424290d5091a20d48ae82d505d61bb436187711186230460487b310a601bc38c9105020e0fec27588a70a0a14ac6df87510d2a270c16080a280df31e4474405b9b9e000c2c3873f0f3257b4a6d80eb00b6412c03781a70586427a037c2d10d0e4ba4880405b8d020b44880841f083a12fa008c48f0b0e0044690831b0a724bdc98a976080230114186800301ea0ce40088ba309d60114a404011891e161c04788e90a4e14c418a82d50ea622bc51e87730017138445340038016000c24780450022373c12a8a190b0e1e6429d85310a724bdc02d946f11d25d5c0d38d792f0a3f4482982d109de0c3401182d5220216bc5748c031ca62caa008c003001600ac044828f052a0a6c04c864900223f4497b976e8023000c01588e90016123c39f813700de022414a829b051e026427084eb114e29b400880a5212609c408f946f0b9e030c19a81610a4e03140f381f50e8a1d1c8ca8128813302241478003005623a4037813705360a54008800b091e1cfc022830d065e008c04c80a51e5613ac27088a70192030c81984530e8a1d1ca3783a30bd62f8c00a842315560cd4b2586dc8133) (q (ReplayFast.packedGroup 6 0x293424793e30c96009c00184ed0f12008c39887f1088e07e2011c0110a1e0114247864b004e000c108821706b20d8c891802325ee114c0bb405b8002005c02888e900b61d3c45a8c8d00de009c008809500a223a44e08919137a462c276863f130d025604b801700a223a402d874f1172218c4578a3d116a1fd464684f90df2009c0088601000623442b1816f1ad2078427080e300da475c65f81e3111a1b7c07e863f2315016e00b805111d201bc1a3401780020264015805b092a01bc02f80270022000c4688e130ede231463384ed002d022e3ba808a802f23745b48501012a2f4c00b4099802213b40138b6900b601bc47488a70002017c24a800311a204a4293809911ba025407880168133017c0088001091e01149f184ef013212fc76c809b9e56228204ccdb101dd025649d89d5012a26b204bc4ef002102561eb89ca811f237437489a7067623fa045c90f1f2225ea037c4eb0021017e00884eb007e23a4001801109de0004468806f23fe0b84150850f00be125430f88dd011605bc47e808f0c9a1dba047c8c30fea138402e408b8d1a29b43228b0c80df00fc4748003004e0044277800111a20b0424a84ed011601bc46e848f008a187c9f184e11bf2173c039857c811727044e1897512320a2c411406f89f2004401f88e9058213b401384ef09c214ac000849500062344453806f076a022c34884351355022e1da852b018e065c4238891091601b41d4843680df0a7c4b6897b10de25f2036c8eb261a245202ec8a706762692013c011004e00fc27584e11c1a194c27687eb17ce0a94351878e804f004401384eb07ce55cc270805d0b8a187c009c00111d2229c24a876f11821ecc46e8013135626b49158c488027000c00988d080bb004401384e1000600041f388e909d6229cab984950ede23043d988d100721c6c46e80132455009e00884e1004d016e2708010809716642cd84632081009e00884ef000613ac0548027101d00de45a8803000602a44688f15006e088c1194043935626b44d38983098e1a3c31d8830804f004427780030159005e26f89a48023236400e88e9007e014403480850002004400b877f05ce225c2e280af020222aa00bc0110006234446c801d11d200fc0288069010a23742448001002e24a44bd897512fa243c00f82230ac64094abe8977118e02bc431951e802f236400e88e900a2004400188d10002125401f808511ba0c4c3b888c3118a319c47380170ac61dd448480bd01161dea00bc8d9003a23a4028803f00d2239c64680110002000c7c480af043a10cc63e40118006000446c801d11d2014424a803f00d202141f380110032176c7098027002d004646c801d11d20f9c00188d1000200fc034808511ba1224008892912f6007c4bb8223294d004646c801d11d20f9c00188d10002014424a803f00d20c4c3b888c3191a200c00396af09ea139c4024007810a00744748051007e01a40008495000623441898771118e218c46e85290ac6305c00b877509d223b2002c03100d100060028069003a000446c40058002063c00080850022000c468800513c2001c69f803f00a2016c0218769010201bc461873f100623742de85cd046a088c44d8489088a42143c9404380b600040088003008600144f080071a7e00fc02882d505e201b46e6873f0b9a13a4b7588c110a6230c04288dd0006012c04a8f9b125a01744b7404b900620f400189e1010a012ca6d804d266e023c2228714811f000c46883131462025c861406d85aa016c0088003000a001c69f803f00a201b4037c9e114325baa036c00311a2230c46487f70f46239c0368929121e088cafc406d86265b6c1a482010eea242202dc00120ad010e00080850e2d009e46e86ab11a233fc00f86d31609007e4b7852912e9005e04288dd00062344463886311ce005c3ba89330cd2093200bc96f12ea4dfc60984f512d9004600b8011000623443ba80071a7e235200bc03f119d004600080851c25001e001800100a200fc00b82b30a4e001450489f5019a1cfc4f0869f0d4e020406080bb004e02140e08315090a0b4433c867d010a000c00f8d21000e004492183d0803f384c2c2830d11ce234400f80f527920aac1b287731186231c41e880310c616ac0ce85991092116c1838f5108b100a60548ef6804f24349c982ce802f1dfc5048003002e19e43734017800a28244fa80cd0e7e27843bf869f00a200040428003002e008407a80070d61005e3ad89f50d3e28240028001002e06b4011809d004e1cfc166802908c1009e3bf8051010a000c9e5800791ba384c3eb88d1000e0eac1dd80f3026a3594189884b1056318a00bc001010a481c34583890e7d00463eb8007a06e188a002c001010a161c62a803f09d2139c03340018006000400286c309c2001c242848f11ba435468e9441017202542758011216227d4787910501360fec79d88c0802313ac27088a7000e123c46e800121aa510468e809505aa121400286c30ede23043d9885300de0754284400789c2001436180010b0e00446e7873f000e51bc33f82cb002e13ac29382d51c26009c2a6851711d1009e5038556802f00142c380111b9e029c980873f0b9a009c3cc84e10006234427784bf09d613b41d18015002e00fc084878c802f161c6e784ef00221cfc276800d09c251bc00280a709d6) (ReplayFast.packedGroup 6 0x13b4006805b11aa0aa4ab98013091e0114095802f1b0e28bc97b94cb25ee40cc04d8d6680b713b427780330042001c008800100a200ac46e805b05521dfc1d381031a7d016e4b8876d12f625e44be896d0916446a011c033004500fe275892c806700cc034402380460144474801d0022000c003800111a200dcab9803f127224dc49689090b8613b4277879d0e72094a01fc7892ae601444748007002200046d182e10542470c544951d27a629b48d6862d0cc20cac2ee88692a220c341b982cf01ba016a01bc02111a9008e01088d500021254003801100062344011802b007e23744978933284a42cc27a88c311da1fd49864023800200dc6d1805f0266008a02fc8e9003a001c008800100be110cbc28b2b09da197a02fc8e9003a249c02f88d9091e241a02fc001000e004447488a72c36231c431801d092a000c468931909de1e5c3c8938f0c19016e04691ca806f23a400e80070022000402f892c80430cf40088003000e00840428037003a23a403480510fad00de46c802180b6001c01084eb00a223a400080370bb229b4033801117fe000c4688631062601ea02dc4ef000e13ac19e800311a213b4037402189d6001c46d803700ce176400080210256239c317805b11ba00445ff8003000e122c45384ed1d862b14277839080b700dc2ec8001287e1a34976805a8043000424a8067002200dc5ff85d9067a000c00388d10c6601b4a1f802b007e237453d95310916088c56c8021124101b6000849511ce019c01b800311a20d74466406789d6004400389a9000623444df91e109de2402030c84725e900de19e80110006001c000803711d201a4028802b0fae001c008803700d2000c468831311d20144a1b88c31006018403c8bbc80c300fc0008051000e004402f405b807e000402880070022016c02fc4ed2849016e000802b000e000c4688e130ee900de00188d106260cf403088c30fee00c401b91e300060cf400384eb00e500de01884ed067a000c468831300c2230c02d8031000229b42778c090022001c006978906d6017c24a938f09d65084453803680bf000c000805b14da004419e88d1006213bc0069789000e13ac020806f00ce0cf400188d1062601844618c090022016c018800114da13ac59a84ef000e237402f849d1351017e604801109d6000c0008b3509de1fd400388d100da4bd4c1d805e80df1f2c4c3406d98121fd431c806d1669016e00e88d900020cf400188d10626018402d88c31812001c008806f09da5012037c4eb067a000c468831300c2230400087b313da01bc02d88c518ce230c604874b0022001c04584ef00be13b43c7970701661f2c8f3806b184630e2045c003067a001c039c93309de1e0202fc33d0022000c003800111a213bc02081b52f1213b4a1080b323c21d6402f8c23120101be00e800700220004001849502a24ffc94484eb008213bc76b80c711ba019e24780450e7e28bc03985c90af9018600e80110006001c00094f1161213ac453405f89de240a02dc01d11b223043d9875105aa27b4461862d0e96000c468833d000e233c7f584eb09da229c02d874904821e3c02087e3134d010602084970e41016e00380110006234413982a5006e012615e8914806f1fd440183130722350439c88eb143e2402003c4e1000e005e028818e800f00dc0008495000e005c008800311a20124030805b00be25e437d890e80bf016c00b8001092a001c024801100c2000c46888e700be5cfc4e7405f8df6233202dc01711c10126000801714da00dc003801127a6000c46887a70c66168a01bc001092a001c00b801109c213942738085066a00dc474943f25fa00744cf8f7f259900de042800105ce1dfc44b402382562374000849511d229b4008816f2f09001e27088d9010a23740088001002e4f4c00188d1091200744748069007e001c49c89c1044614a47194007803a23a40348081074e021446e8011000e26fc4bc856302b1001e00b800311a20074474806901020e9c000808511ba122400893d3000e088c71f88650ac6230428d8974800f0074474806901020e9c01f8933000e24a200bc4e5002e13a42708085000215b400e88e9007e0b9c3bf81a11a7e0434273832700ce28bc6b582d0802f139401b84e709d2138404280110002000c00b805111d201243d7899d1336244c4c096990c7231c200bc08511ba0044000800311a212549c7805b007e233c06a8223002e267c4ea89210912408200bc8cf04464e3c00b84890d820ffc2948e330046170c48f405b91d24bf400e81bb133500de2708019031d009e02880ae804718dc0118489002f005c4cb40238c6e1b0400b85290b2e02f482c82232046263200bc99b2832244c4b78875130100460018011004e017c00b868d004613b4322818b073213842e285f9069e20940af4023802e1a3402f80270002000c4688a6d11d201a4028802b1a7e1254a9888dd029e158c3b788c3191a022c47340218d1e247a00bc0170c8a004427685c500be009c63e848d0a9212bc2bd40178006005c03780110002016c46e848f008a4f8c011802109c2162c01b946f0ae500de0088003002e016c46e804500de0004013864b091e4f8c011802109c2162c02888e9114e13bc526805f0b9e0d343128ed90282149c01b874e8043008439f85cf28de2832011c011008a)))) (q (q (ReplayFast.packedGroup 6 0x64019804512e2000c02d88d0808b0004469800f0066229c3c78019001a00441058045118630243fa88030cc6016402d88d1044e327c465405b8002234c47482d9001e00cc453878f00320034008820b005a011446087b30cc63abc02f920915fa492c0ed85270d1a23749b5948520665a14a1583a280b3003402f897911e625b44bb8617076218c44688eb302790116007800111a63d246eb877312f225c44b68977061a0ec43188aff08ca01340a0861d099d004601988a7001e0004469801900be001c47888dd002200ee474805f11ba003c00088d30066229c43088c90f46231c43188c30fea14ac5c1848b25ea0bb447a8f6712d9001e0008ddf06d6001a016c001001e00cc13982a5051e004c6ef88a7000f3ccc003401980be003c13288dd0ac613d4019800111a613a42778cff005a014447492fd003a0062016c03300be158c00088e7016a03cc46187f52b0a14a423f8a4e803349244b7400f805a13a4007802d003200ec3618051092a17345a8828d09c2194c036805b11ba017c2b1835b0a521224727804a80771b0c02884950b9a2d440008317060218941e38d0d03b200ea00cc02d001e01440008045003219142e284e90956139c01584e100be23742b180330002234c3b788c710c601642948093009644fa02cc059133d01160078051008a239a036c857001d016e5d2802a808b00b4274804480b325bc4c0944712250116016800f09ce016c02c802b11ba014402f80330002234c51f83110ac61ddc45e804480b3003c02d802b11ba00b402884e700b2017c019800111a60eb408888d1147e27c42b188c710c601d402580f70a5223da02dc02d0b9a016c1d6873e80b700b4273805900be00044698ba511ba158c1ad85290096216c51e8ba7250a25b202cc4e1005901165b4843716b6118c38694510d1e115a016c02d11b5003e016805f0066000446988e9003a0164007899312e2229c277805b05b223e44d684c710ba219c3d987a30bce39ec4d381cd1229003e02c804500da194c474801d00be003c2708083133e2e9406b406d808a00cc03c83c100d901e602280330f1e509a036c4e906d601b2023c8e9003a00cc00088d32aea011a036c8e9003a017c00088d309c2020c4b78b3911ed016627388e9003a00b42768992805b017c019800111a601b402c88dd005a23a497e801d058225bc4cf8afd1172218c80c898109ea0202016c05111ce1304036807900b233fc46e805f0aca0004469807b005a23dc4b792b911a20a3c0cf835f122500b603d805911ba1304036807919fe017c294865100a2159426080331492070c01681bf099101ee260806d006613dc03cc05111ce13d4036805911ba017c46c82a311ad01d62cf859b0a525a8202cc06d00be1594260805900ea13d403c808500564abc03d87410611021647380330002234c474878f003a06644b789990d2a492a03cc06d00b201d4473800111a600cc02f85650982339c46087b300f223a43c7801d041e06641dc407980be159400088d319ce231463388c30fea01b4260807509ea016401592af07b601ec2428a0f093613241d283ab14a22da43a08a0f14a200ac05885cd11ce13d4019805f0a922e6418b86231e5a10dc37580910d1a42d203ac07500be159400088d30102021403c8ce6810b097c03d408180da0164260803307ca01c427b407b943200aa03cc8c3100620f4260806d0002234c580982880eb017c00088d304e60a3c46880790ab101b602d807500da123c2608a190066017c00088d3025600aca1f849511d253fc27688c1118a2da43d98c67086e45944be407580da000427784c100be00cc46981cd00ea07fc32284ed092a00aca7f88e90f1e230c464942710061e8c468836b1a020be418e95c909b223aa036c06d11a2237400084ef00be234c55c88c30fea4c34465406d80da173427784c109fa0d42036c4ef00f2237402f90770fea230c0368e0d092a42ca036c4c100da0ab4039c4fd00df17141ee406d91ba017c83b884f1012000446988d106d62f5c46a4067891617045aa405f8066237a02dc051008b0b04474403798f620fc834402f8026239c46a803309d2238c00088d3005e2444475846301ee1b2c63088c710c6167c19b84e100a900be27480211195008e36594468043000446983112641004e02888e909c20074019800111a625bc4cb89130012357c57e88b50f7e13a45ec88f68023438c46a40078002234c46882272182391c758958a800709244b888f904fa0004469897105b226944538f191ca2339a000c00311a2000400880070066004c01088e9003a229c0118993135224542768147057a1512011c013119a004447180230006234413b802111d200741118011000e00040a3802f010a33fc46e899d283221940db8801130213d41ec402f805e000427684ef006e240c47a85c30c7215aa01bc4ed000623440a3802304ee00bc11180110002014c5f0825b1006230c35f8bda805f0084474801d002600cc00188d10046088c0038011000226944df89c1132e24642e184ed09de261c5dd88fc804300dc00980330006234401182230022001c00080510056068424a88dd1c260c344738779118620f44018c0906c2122c377858924aa13bc58094188027008446a80330026020446c83a70155004e019802304520084003800109de) (ReplayFast.packedGroup 6 0xc02f8033002213b40108027001e24a4497893b0d4224ac31a84631dca0d0a007c00711ce13bc0138011004213b4003800300be0004007802d11ba00ac29d848f03fe00bc1fa805a805f0004469805f11ea25b44c195c7325500b600088d3000e017c2b1805b11ea147c4b6402189da13bc0068020804f004427684ef001a238c010c299000e000c329829100790066019801380026152008c00111a600cc0018f60800f0004469800300663d8402888e9003a0004469800300be001c496896f06160c4440c88c11e7e2d5c7804007800e192c00180111caa00f2008c4ef00a20044474400780a2003c003401189c2000c02f80330002234c45387811e22339a007c033000623a427088a7119e00042c988d2800f0144474801d00be00cc00088d300124bf44b783d511b9000e02f80330002234c00780070006014427a88e90022007400492fd133626044b78afd11ba22d43fa92f51dfd000e00384f50006125400388e7001e017c019801100122374009852913362604a0c863509d2260467f89931c363792009c8d7001e004400488dd11ce017ca178018802313bc003c00f000e0044009801f89c2007a009c011001e00cc00088d300a213844748083001200744b787af249100460088007001a000c00780330002234c01195c311861fd4604801300a2198c47484f7041629b4925805912e1004e001800f0002004401195c3118e218c4618c090fea004c003805f00661254a4f802711ba00b4017898b1312260c90f8020805f010c8ba92a6805b00441528007001a197487f888e804f0a9402a8421025500869e98565091631dc1d888d680270044003801311d201440224013801e0044003800d2f12000c019800111a6229c5368013249625c2009c00111a6017c00788d10026000c0088007001a5e24536803305f2229c1d8802112f625dc3188ddf2de900863a5830f05b233ec307401392f2240467d89a8802300844748033001e001c0138013114e000c114805f0002234c00895c3005a218446487a32b9200bc19a8413009212d41d888f51ece2442017c00f0006001c01088e9004e004c01980110002229cae188c11186302446487a32b9200bc46988610da200ec02a93f12e3605041958a7d08ca144c0208515212634f4b42927d25be50ac20b8520805f18b432b971b2809009e01088e9003a001c001800f00024e3c0de84e1003200cc010878f001e0004474801d0006001c9c781bd00220a3c05b9427090205aa010c00f11c6017c001802b11ba158c003800f00a24e3c24a800111a62354ae788c3118a23243fa8c0918ce1e8c017825900d64bd4473802111e9001e0078007008e13b400480270069011e003865b001e0a94276946d0fa604cc0048d7b0069006600788e2800f003c471801911ba001c00e88e900a2237402f800f006600042738e13016a231c431817f11cd0066007803309da0152003c007051e13e4001800f0066000446984ed09ce26744b78999006a264c70d805102a2397425a899f0622467402686053125001e27c8003001e00cc00084ed09ce23dc67f8e1b2929000e007800111a60064001800911ba01944688227008e001c025806300da23dcaba87ab0bd2139c4c9406d801e000c00488dd00ca122402f85290002377c2b1939080c7003c0018009000e006403280470096234446e805f00660004469978f0a5212242738e1315e2018c1c68a490b7e5682003c06d00320034001800f001201940238033051a5e24709800680db003c001800911ba01b4244805f0a52019400088d311a2089c03a8979322225da03ac033001e006400180090002234c46e806511a2089c03c807500d901e646e80cf120101d6468800111a603ec02f406d80062362023c8e9008e0074bc740658002234c00780030012237400c805f0066019402888e925fa00744b788f705b203dc2b18c2880cb019400780030032007e00488dd00be00cc00088d300da158c294801f11ee267c18880f700ea2d343b9406d80be002446e856300660004469806d26ae02d2036c96f133e5a845cb40658002003c001800911ba006402f8033006a01442738cff0096019470980b51186231c41e8c0910c601b40268ac7028201e45c184a71336267c314899880f32374294930313360b7c4cf406d91861fd484186ab010d019600488850d7a613a025c0010cb61c2201ac03311d24bf42738033003a0004469896f15fa22e4431805f11ee03dc453859a800713b400140118066229c003400389c2000400180510032003c02f803300220a9402284211b9e01b405a88c710c600d49538978806b017c0078003002200640288493008a000401982a50842373c03680b510ae231c431800d0d96016cae38989233a487c3cf804b0282149c27d846521aa04bca4280651a7a4ac43a08d25006901b62ae8e111e1e54d4af68e0a80b71b2c05a88c3118e036c43184c6808b0004469800d001e017c01988d12f12377c3e594371186231c401886304761f3c36580230eae131a011c8a300bd004600088d30006014400c800f00be00cc00888d106d6377c00387cb052e22a49fa802327ed0046008842b0f310046147984f006e12c427d81170485000e01984e1114e000c0008019001e017c00891e719821f2459580b51a9e231c43188e70c864a9a001c4e111d2)) (q (ReplayFast.packedGroup 6 0x24b44cf830b10ba230400f88a7263253dc6c48bef060628644ce401f8002234c4748007003a24b4112800f07a60024001801f09d206e401288f711a209e4380401f800e23a400e800129ed006e00f80090006143c155801a803f002400783d300060344003805111d20074004864b09e623dc007801f122624b4142800111a60c2c3ed8999024a18fc0b987f90282288c7c085df1339007e00783d3000613cc0068d5301f1006e003805111d2007400480030f1224b400d91730002234c16d8225001e0f4c00688f701f213dc0418913050a30da00dc0030002234c154801a8033017447e400789c2001c00480030002234c00c84ef0ca600f4ab983e709d6234491b88e9063200844538f150ee616f42e694451182219401c82db0f85001e2708003003e1dfc47480090c8a13bc00783d301a2171400088d30042234400386c48043229c004800111a6375446188c110061fd4185892f11da1844701401f8006002432281491b52003c1e984e10b8a0d3c0a088d122e609cc068800111a60c648f588a70c050026001801f00120084ab9800109b6234a010c02700460082013c209003d008600f8021114e009c00180a10012003c0ff8b2b11ce190c4714027803e000c05088e90002234c71c89331e221dba010c01f00120824270801f0042000c05088e90002234c49988a706162304b0d40218006007c05088e9001e0f4c00088d30b1e0084011961b1e225092011d1b7003d008600f858f0016002200fc01f11b2138401088dd001e0004469802311a20c6401388e90faa24bc49b87c315c5009e00088d30046234418c84e111ba00842b1800f07a6000c02890b109de239c24a84630ede1e440b488c31f5a18d40d487f51356337c9ed868f011d008e001802308d218b400783d30042163c02884e12162509424a88dd0ac60004469961b118623146048c67004e4f6ca0293d315ba122c4d6932f1355009e010858f0025008e00184e10042163c00088d311d2008c3c497e68047008446e852b0ac6003c00088d30046009c2318643151624ba013c00f0002234c49d89ad06160182011c8dd004214ac007800111a624dc4d489d10616217480c4021803e008427284e1132d008600f802311ba008400789bf134a270424583b106de26fc00783d300060cf411b86350ace2462010c01f0042008e01f801f004613ac4cd402391ba007c011800111a601a4185884722ea003a011c4eb1325008600f88dd001e000c00088d3132e24cc4df89a52162122c47488a70616211c5d9401f91ba003c001800111a6007424488e900d201443bf801f138624cc4df975d0c6a00844d283b1304627043d887b7137a149cc884021801e007403488e900a2007c4e189bf0c6a0004bae893300061dfc25088dd0912234c27488fd0b7626f46d482b9123208844e08285052a170cbbc8f710f7621dc03e880b2b05007e46e8563001e14a400e88e900a23b82008c01d001e042c285400f91ae2cb4001800111a6003c278801111a2007c04f91c31ec1007e00088d30632000c27884f505524f6c27388e9003a229c4c988f70de23c7c19688dd125a08c402a40118006196c278800111a60a542068f0908d2139c0048923013e23a446e8e13003a264c4cd899f05fe3c342e388c125ce0c2c496400f965a0044007801f0002633a00fc003001e332405f400f803e000c332957308d2003a00fc003052a1944993801f01b201c4551840702aa0d9a00fc003052a4c9c474801d09e2265c27389930002234c4968f61061605544608aef172900465968011003e23a45968030803f000c00088d309e20f9c8de8f608023234427380030012237467f8011001e1dfc27a84f11c26007c010838d0f6a4f4c3db8527143a1e9423f8900804300247098cff0002234c57888d0803f002467f800111a6264c47b87ab16a90046273800919fe0004469805109e223a4709801d0f562bc2007c8e9003a110a003c003052a143c2778653001a19da001c8d5000e234400088d30006375400788c28007000c011400f800e2344010827500021fdc46982d70002314c46940038006233c0008003000e48dc2748028800f003c273800f09d2003c0088007003d0046007801109ce01fc27480070006017c019800111a6009c015802d125224ac484893507be23b2016c00111a6000c00784e900fe1c8c7c5402b927608946174027801e13a403f801109ce007447480070c8a05c446e88e700be14a43228003004e24a44958909050e23b2013c0030e4600047c588d28023003c001805f0002234c0158027002224b44b7899b05ae13a403f84e711ee5664489898128ae206a015c00f0006180402f800111a61384496896f0012237428f8eaa804f001c473401189c2003e0038033001e00440048cff004e239c01589931c365e5462e899a8057236c00780110012237402f80070002234c2b285291eca573a013c00f00660004469801100122374010800700be384c01680572b9d00460078033004e001c00886530be5009e010800f00be000446984f5004e2374016801d11d200ac9648010804f003c02f831f001e13d4010805f0002234c013802d92de64b44c9402789ea003c01984f919fe017c70980272426232a013c00f09f233fc00088d30ca2008411280030b4238cc2de8b428043000c467400f800e) (q (ReplayFast.packedGroup 6 0x4c46e8003000a003485888e900be14ac000800b11a6122c00a88470fea1ecc42988c3056a076a00ac007000a00442778021001e0f4c00a86c309fa000c150800d259213ac0398c7b290a004c2e6858521aa23740048d6521060eac02684012e21005600284eb11be00340088005000e13bc010800300e642c447480150bfe009200ac01311ba000c002800d216223a42958007002213bc010800f07a64b24004807316d2002c40e400d8022001c00b9141002e005400783d3001a002424a801311ba002c5b4801b11d250fc295881c8037001c002800309d6071c53a4017802a0034004849500262374001877f11d250fc0b74015800e001400880030542191487f806e801b001c0028001002213bc0108009000613ac46989c311fa26944e0800d003a01cc48c887b11a100360018007000a13ac4e08021134a004427788fd001e0f4c00689bd002e234427e8015009e2bb200bc01311ba002c000806711a500560038005002213bc01082ac8027001c0028001002213bc010800b0012000c275800f07a6234c05088e90026270c47e89a5003612544e0876f1182231463380150516246443d88d100e65c6c0114015803600440028007039a00e2009c00911ce00142478013002e007c39f4013802a003c2318007000a000400884ef0042000c00582a111a6234418c8dd5118a319c00d801f0046007432290ff154a0eac6aa8641122a004c4754023800602844748009000a13ac00783d3025629b4b08401f802200240028003000e0a842e2812b1b41006e002848f1432004200ac005091e004450c8015000602844748695001e18ec0108009092a30cc4d54017800e001400884ef0512000a00ac003014223a434a9639001d0046002801111ba123c00a4011801e000c00284eb002226fc00489d108c600044698017138e18ec00f88e9216213bc00d8495139e23443478cde803f004400b89c7004226a400489d1000a13ac4df800f0a564bec87c4017802200844d48003000e001427589bf001e00244e8846307a6007400b938f11d214ac7af9018802b004401089a9001227440018007000a13ac4df800f014223a400a801d123a13643cc89ce802b00440048003014223a4002800f07a600844d489d109d626fc00089c701fe1a540a98c330d86161c00a92f7003e3d64657956505c500560028003000e0a8400a974b1c0a514a00fc005000e5b3c0008a0106a9005e002800700061dfc17b82fd0ecd004600780110c721804004800509d613844538017003e38e4a47876e803f003c00b8009003d005e00284e111b5004600280111e0e004400488e7000a13ac00784ef0c8623f2008c8cd002201dc3008003000e001400e80230042005a012c00911cd008e30080070006001400e800909d6003c24588dd01425e1400fc64311cd005e0048017165500460028601002201dc00b84e1003d00862708004803f0024002800700062454595801d8cba196200bc0090006001c00284eb001e0f4c00088d32162193c087801b09c218b40fd88d1135a269418c84632a45002e00284eb001500460018007000a13ac150800f0002234c26083b100220c3418c88d108ca09ac0a0804d099a1fd446188a700120014275800f18ba270c00b86310789006e0018007000a13ac06f864e802f18040048003000e0014007864321ca586c43f89208023003c2608009000a13ac00889c3114e3172008cae3001d00260018007000a13ac007800111a61e242708cc100120c6400b8011003a006c48a8ae31231007600b8011000a003c00088d300120c6427784e109d623f457188f88037002400b81470022003c00380032386001400084e111a60c6415080d904fe1cdc1c692b6802f00240028003000e0a8406c84ef0f12330427084eb0002234c480891d137e26a413f855a80230014007800111a6002418c8003000e13bc3c48cc109c213ac008891511d624641d8801380a60dd2008c735000a003c00088d300120c6427784e109d6004447e88f9076261645ab40118e72001400088d300120c6427084eb114e180c43e4009801201444748003000e0a8406c87891982470c00288d111e209ba004c00509c223740448003000e0a8406c88e3000a138446d88dd0006001c544862d000a13ac27088a70542036400784ef0f1233048e191750fea230c00488d1006e13ec0a083c511c1002600284e109d6229c0008dd511a5001600b8009000a000c003800f07a6063c050864f09d2237467f862d0036384c00e865300222adc2df89bf0a52293a008c003000e063c327801d0ca60014050800909d2384c00d8013260600444de401d8006001c0c782f70efe028400980051026225a00dc0090006001c0c784e90142004c4738005001e265c4cc89930f52266c1f3881312261b6c744899c802700240c78003000e0a848a440098006001c15088d9003a23a432782f7001208fc2f891f88013001400783d30006236400e88e909ee028446e80510012272c22e89bc8013001c002800311b20074474864f01422374244800f07a613dc3168ab70b7e1704009845d000602840288005000e274400489d48027000c0508005000e26fc4e0800987ce204a003c001002601a4003801d00061e2c0048aed29ed004e001801b00120f9c009401b8036001c004800f07a6000446988e9003a) (ReplayFast.packedGroup 2 0xe2344002801311ba00042778021001613ac46983190ee6230c3fa8019000e23440048003000a0034858800b0002234c18c8773118e218c474801311ba003c2958d02800f000c002800d216223a4008801311ba001c27780210012003c039805f002a26b42bf89a6802b))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835598 : (runProg 6 (evenMask 217) (s1835598,get4 s1835598 0) p1835598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h2 h58 h59 h60 h61 h63 h64 h89 h108 h122 h123 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u124 := (R (R u2 Z3933 2) u60 60)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have good : Claims4 f s1835598 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1181,Z1879,Z2594⟩,⟨⟨(R (R (R Z553 u4 4) u10 10) u44 44),Z3801,(R (R (R Z553 u4 4) u10 10) u44 44),(R (R (R Z553 u4 4) u10 10) u44 44)⟩,Z1386,(R Z2062 u72 72),Z2745⟩,⟨⟨Z768,Z4026,Z768,Z768⟩,Z1528,Z2289,Z2865⟩,⟨⟨Z982,Z4102,Z982,Z982⟩,(R u65 Z1676 65),Z2419,Z3304⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3620,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1215 u72 72),(R u70 Z1941 70),Z2639⟩,⟨⟨Z612,Z3839,Z612,Z612⟩,(R u124 Z1414 124),Z2117,Z2785⟩,⟨⟨(R u65 Z837 65),Z4044,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u63 Z1553 63),(R Z2326 u125 125),Z2897⟩,⟨⟨Z1034,Z4121,Z1034,Z1034⟩,(R Z1741 u66 66),(R (R Z2461 u44 44) u64 64),Z3337⟩⟩,⟨⟨⟨Z466,Z3713,Z466,Z466⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1977 7),Z2666⟩,⟨⟨(R u70 Z674 70),Z3882,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u61 61),Z2170,Z2805⟩,⟨⟨Z898,Z4064,Z898,Z898⟩,Z1593,Z2365,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R u70 Z1093 70),Z4142,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1783,(R u57 Z2493 57),Z3436⟩⟩,⟨⟨⟨Z506,Z3761,Z506,Z506⟩,Z1353,Z2019,(R u124 Z2690 124)⟩,⟨⟨(R u71 Z720 71),(R u2 Z3925 2),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1508,(R u124 (R u108 Z2252 108) 124),Z2833⟩,⟨⟨(R Z947 u67 67),Z4082,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1623,Z2384,Z3204⟩,⟨(R u7 Z1130 7),(R u108 Z1827 108),(R (R (R Z2566 u18 18) u34 34) u58 58),Z3514⟩⟩⟩,⟨⟨⟨⟨Z187,Z3579,Z187,Z187⟩,Z1191,Z1884,Z2613⟩,⟨⟨(R u108 Z562 108),Z3823,(R u108 Z562 108),(R u108 Z562 108)⟩,Z1402,(R u57 Z2070 57),(R Z2751 u125 125)⟩,⟨⟨Z781,Z4032,Z781,Z781⟩,Z1532,(R Z2302 u61 61),(R Z2880 u64 64)⟩,⟨⟨Z998,Z4106,Z998,Z998⟩,(R u65 Z1684 65),(R Z2432 u127 127),(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3654,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1269,(R u70 Z1949 70),(R Z2645 u123 123)⟩,⟨⟨Z619,Z3861,Z619,Z619⟩,(R u124 Z1419 124),(R (R (R (R Z2141 u10 10) u34 34) u44 44) u58 58),Z2790⟩,⟨⟨Z876,Z4050,Z876,Z876⟩,Z1563,Z2330,Z2906⟩,⟨⟨Z1041,Z4126,Z1041,Z1041⟩,(R Z1745 u66 66),(R u108 Z2467 108),Z3384⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3719,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1322,(R u71 Z1993 71),Z2677⟩,⟨⟨Z682,Z3886,Z682,Z682⟩,Z1468,(R (R Z2191 u44 44) u59 59),Z2809⟩,⟨⟨(R (R Z924 u3 3) u17 17),Z4068,(R (R Z924 u3 3) u17 17),(R (R Z924 u3 3) u17 17)⟩,(R Z1609 u64 64),Z2369,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R u70 Z1100 70),Z4148,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1794 u67 67),(R u121 Z2522 121),Z3443⟩⟩,⟨⟨⟨Z516,Z3775,Z516,Z516⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2035 u8 8) u38 38),Z2700⟩,⟨⟨(R u71 Z727 71),(R u2 Z3935 2),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,(R u124 (R u108 Z2259 108) 124),Z2839⟩,⟨⟨Z951,Z4086,Z951,Z951⟩,Z1628,(R u63 Z2390 63),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z1144 71),(R u108 Z1833 108),Z2571,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3596,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1198,Z1892,(R Z2619 u59 59)⟩,⟨⟨(R u108 Z569 108),Z3827,(R u108 Z569 108),(R u108 Z569 108)⟩,Z1406,(R u121 Z2098 121),Z2755⟩,⟨⟨(R Z789 u72 72),Z4036,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u63 Z1538 63),Z2309,Z2886⟩,⟨⟨Z1002,Z4111,Z1002,Z1002⟩,Z1721,Z2437,Z3318⟩⟩,⟨⟨⟨(R Z417 u89 89),Z3663,(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R (R Z1293 u10 10) u18 18) u58 58),Z1958,Z2650⟩,⟨⟨(R Z628 u69 69),Z3874,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,(R u108 Z2147 108),Z2794⟩,⟨⟨Z884,Z4054,Z884,Z884⟩,Z1572,Z2356,Z2910⟩,⟨⟨(R Z1051 u69 69),Z4132,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1754,(R u108 Z2472 108),Z3390⟩⟩,⟨⟨⟨Z481,Z3733,Z481,Z481⟩,Z1334,(R u71 Z2000 71),(R u124 Z2681 124)⟩,⟨⟨(R u7 Z694 7),(R u2 Z3909 2),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1479 u89 89) u125 125),(R Z2196 u59 59),(R u63 Z2817 63)⟩,⟨⟨Z929,Z4072,Z929,Z929⟩,(R Z1613 u64 64),Z2376,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z1110,Z4154,Z1110,Z1110⟩,(R Z1798 u67 67),(R u121 Z2529 121),Z3472⟩⟩,⟨⟨⟨(R Z524 u67 67),Z3782,(R Z524 u67 67),(R Z524 u67 67)⟩,(R (R Z1374 u89 89) u123 123),Z2043,(R Z2721 u61 61)⟩,⟨⟨Z735,Z4018,Z735,Z735⟩,Z1517,(R u124 (R u108 Z2266 108) 124),(R Z2854 u127 127)⟩,⟨⟨(R (R Z974 u4 4) u18 18),Z4092,(R (R Z974 u4 4) u18 18),(R (R Z974 u4 4) u18 18)⟩,Z1635,(R u63 Z2396 63),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u71 Z1152 71),(R u108 Z1839 108),Z2580,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),Z3615,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1207,(R Z1903 u69 69),Z2627⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u14 14),Z3831,(R (R (R Z602 u5 5) u9 9) u14 14),(R (R (R Z602 u5 5) u9 9) u14 14)⟩,(R u124 Z1410 124),(R u121 Z2106 121),Z2781⟩,⟨⟨(R u65 Z824 65),Z4040,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1547 63),Z2317,Z2891⟩,⟨⟨(R (R (R Z1025 u5 5) u17 17) u22 22),Z4116,(R (R (R Z1025 u5 5) u17 17) u22 22),(R (R (R Z1025 u5 5) u17 17) u22 22)⟩,Z1727,(R (R Z2456 u44 44) u64 64),Z3328⟩⟩,⟨⟨⟨Z454,Z3707,Z454,Z454⟩,Z1307,(R u7 Z1968 7),Z2657⟩,⟨⟨(R u70 Z667 70),Z3878,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1436,(R u108 Z2156 108),Z2801⟩,⟨⟨(R Z894 u66 66),Z4058,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1585 u127 127),Z2360,(R u57 Z2928 57)⟩,⟨⟨(R Z1056 u69 69),Z4136,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1773,(R u108 Z2479 108),Z3427⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u9 9),Z3757,(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,(R Z1345 u59 59),Z2005,Z2686⟩,⟨⟨(R u7 Z704 7),(R u2 Z3917 2),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1485,(R u108 Z2203 108),(R u63 Z2821 63)⟩,⟨⟨Z937,Z4078,Z937,Z937⟩,Z1618,Z2380,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z1120 7),Z4163,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R (R Z1821 u4 4) u34 34) u44 44),Z2541,Z3508⟩⟩,⟨⟨⟨Z533,Z3787,Z533,Z533⟩,Z1378,Z2054,Z2730⟩,⟨⟨(R (R Z760 u8 8) u14 14),Z4022,(R (R Z760 u8 8) u14 14),(R (R Z760 u8 8) u14 14)⟩,Z1522,Z2276,Z2859⟩,⟨⟨Z978,Z4096,Z978,Z978⟩,Z1639,Z2404,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z1158,Z1848,(R Z2589 u122 122),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1186 u8 8) u22 22),Z1880,Z2601⟩,⟨⟨(R u108 Z557 108),Z3803,(R u108 Z557 108),(R u108 Z557 108)⟩,Z1387,(R Z2063 u72 72),(R Z2747 u125 125)⟩,⟨⟨Z771,Z4027,Z771,Z771⟩,Z1529,Z2294,Z2866⟩,⟨⟨Z988,Z4103,Z988,Z988⟩,(R u65 Z1679 65),Z2421,Z3305⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3645,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1220 57),(R u70 Z1944 70),(R Z2641 u123 123)⟩,⟨⟨Z613,Z3840,Z613,Z613⟩,Z1415,(R (R (R Z2138 u34 34) u44 44) u58 58),Z2786⟩,⟨⟨(R Z840 u89 89),Z4046,(R Z840 u89 89),(R Z840 u89 89)⟩,Z1555,(R Z2327 u125 125),Z2898⟩,⟨⟨Z1035,Z4123,Z1035,Z1035⟩,(R Z1742 u66 66),(R u108 Z2462 108),Z3339⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3715,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1978 7),Z2674⟩,⟨⟨(R u70 Z676 70),Z3883,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,Z2183,Z2806⟩,⟨⟨Z903,Z4065,Z903,Z903⟩,Z1595,Z2366,(R u124 Z3096 124)⟩,⟨⟨(R u70 Z1095 70),Z4143,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,(R u57 Z2499 57),Z3437⟩⟩,⟨⟨⟨Z510,Z3762,Z510,Z510⟩,Z1354,Z2028,(R u124 Z2691 124)⟩,⟨⟨(R u71 Z721 71),(R u2 Z3927 2),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1509,(R u108 Z2253 108),Z2835⟩,⟨⟨(R Z948 u67 67),Z4083,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1624,(R u63 Z2385 63),(R (R Z3205 u122 122) u125 125)⟩,⟨Z1132,Z1829,(R (R (R Z2567 u18 18) u34 34) u58 58),Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3589,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1193,Z1886,(R Z2615 u59 59)⟩,⟨⟨(R u108 Z563 108),Z3824,(R u108 Z563 108),(R u108 Z563 108)⟩,Z1403,(R u57 Z2076 57),(R Z2752 u125 125)⟩,⟨⟨Z784,Z4033,Z784,Z784⟩,Z1533,Z2304,(R Z2881 u64 64)⟩,⟨⟨Z999,Z4107,Z999,Z999⟩,(R u65 Z1685 65),(R Z2433 u127 127),(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3656,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1290 u10 10) u18 18),(R u70 Z1950 70),(R Z2646 u123 123)⟩,⟨⟨Z622,Z3866,Z622,Z622⟩,(R u124 Z1420 124),(R (R (R Z2142 u10 10) u34 34) u58 58),Z2791⟩,⟨⟨Z878,Z4051,Z878,Z878⟩,Z1565,Z2332,Z2907⟩,⟨⟨Z1043,Z4127,Z1043,Z1043⟩,Z1746,(R u108 Z2468 108),Z3385⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3721,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1323,(R u71 Z1994 71),(R u124 Z2678 124)⟩,⟨⟨Z686,(R u2 Z3903 2),Z686,Z686⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2193 u44 44) u59 59),(R u63 Z2811 63)⟩,⟨⟨Z925,Z4069,Z925,Z925⟩,(R Z1610 u64 64),Z2371,Z3158⟩,⟨⟨(R u70 Z1102 70),Z4149,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1795 u67 67),(R u121 Z2523 121),Z3445⟩⟩,⟨⟨⟨Z519,Z3776,Z519,Z519⟩,(R (R Z1371 u89 89) u123 123),Z2038,Z2703⟩,⟨⟨(R u71 Z729 71),Z4015,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,(R u124 (R u108 Z2261 108) 124),Z2844⟩,⟨⟨Z958,Z4088,Z958,Z958⟩,Z1629,(R u63 Z2392 63),(R Z3210 u122 122)⟩,⟨(R u71 Z1146 71),(R u108 Z1834 108),Z2573,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3598,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1200,Z1895,(R Z2620 u59 59)⟩,⟨⟨Z574,Z3828,Z574,Z574⟩,Z1407,(R u121 Z2100 121),Z2758⟩,⟨⟨(R Z790 u72 72),Z4037,(R Z790 u72 72),(R Z790 u72 72)⟩,(R u63 Z1541 63),Z2311,Z2887⟩,⟨⟨Z1003,Z4113,Z1003,Z1003⟩,Z1722,Z2439,Z3320⟩⟩,⟨⟨⟨Z450,Z3668,Z450,Z450⟩,(R (R (R Z1294 u10 10) u18 18) u58 58),(R u7 Z1962 7),Z2651⟩,⟨⟨(R Z631 u69 69),Z3875,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1430,Z2148,Z2796⟩,⟨⟨Z886,Z4055,Z886,Z886⟩,(R Z1582 u127 127),Z2357,Z2911⟩,⟨⟨(R Z1053 u69 69),Z4133,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1763,(R u108 Z2473 108),Z3422⟩⟩,⟨⟨⟨Z484,Z3735,Z484,Z484⟩,Z1336,(R u71 Z2002 71),(R u124 Z2682 124)⟩,⟨⟨(R u7 Z695 7),(R u2 Z3911 2),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1480 u89 89) u125 125),(R u108 Z2198 108),Z2818⟩,⟨⟨Z931,Z4073,Z931,Z931⟩,Z1614,Z2377,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z1113 7),Z4156,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,(R u121 Z2531 121),Z3500⟩⟩,⟨⟨⟨(R Z525 u67 67),Z3783,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1375,Z2045,(R Z2722 u61 61)⟩,⟨⟨Z739,Z4019,Z739,Z739⟩,Z1518,(R u124 (R u108 Z2268 108) 124),(R Z2856 u127 127)⟩,⟨⟨(R (R Z975 u4 4) u18 18),Z4093,(R (R Z975 u4 4) u18 18),(R (R Z975 u4 4) u18 18)⟩,Z1636,(R u63 Z2398 63),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u71 Z1153 71),(R u108 Z1840 108),Z2583,Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3616,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1210 u72 72),(R u70 Z1935 70),Z2630⟩,⟨⟨Z607,Z3833,Z607,Z607⟩,(R u124 Z1411 124),(R u121 Z2107 121),Z2782⟩,⟨⟨(R u65 Z828 65),Z4041,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u63 Z1549 63),Z2320,Z2892⟩,⟨⟨(R (R (R Z1027 u5 5) u17 17) u22 22),Z4117,(R (R (R Z1027 u5 5) u17 17) u22 22),(R (R (R Z1027 u5 5) u17 17) u22 22)⟩,Z1730,(R (R Z2458 u44 44) u64 64),Z3331⟩⟩,⟨⟨⟨Z457,Z3708,Z457,Z457⟩,Z1309,(R u7 Z1971 7),Z2659⟩,⟨⟨(R u70 Z668 70),Z3879,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1442,(R u108 Z2158 108),Z2802⟩,⟨⟨(R Z895 u66 66),Z4059,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1586 u127 127),Z2361,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z1086 70),Z4138,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,Z2485,Z3432⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u9 9),Z3758,(R (R Z500 u3 3) u9 9),(R (R Z500 u3 3) u9 9)⟩,(R Z1346 u59 59),Z2011,(R u124 Z2687 124)⟩,⟨⟨(R u7 Z706 7),(R u2 Z3919 2),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,(R u108 Z2205 108),(R u63 Z2823 63)⟩,⟨⟨Z939,Z4079,Z939,Z939⟩,Z1619,Z2381,Z3198⟩,⟨(R u7 Z1122 7),(R (R (R Z1823 u4 4) u34 34) u44 44),(R (R Z2562 u34 34) u58 58),Z3509⟩⟩,⟨⟨⟨(R (R Z550 u10 10) u44 44),Z3789,(R (R Z550 u10 10) u44 44),(R (R Z550 u10 10) u44 44)⟩,Z1380,(R Z2059 u72 72),Z2733⟩,⟨⟨(R (R Z761 u8 8) u14 14),Z4023,(R (R Z761 u8 8) u14 14),(R (R Z761 u8 8) u14 14)⟩,Z1523,Z2277,Z2860⟩,⟨⟨Z979,Z4097,Z979,Z979⟩,(R u65 Z1670 65),Z2409,(R u124 Z3301 124)⟩,⟨Z1163,Z1852,(R Z2591 u122 122),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3577,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1187 u8 8) u22 22),Z1881,Z2604⟩,⟨⟨Z559,Z3805,Z559,Z559⟩,Z1389,Z2064,(R Z2748 u125 125)⟩,⟨⟨Z775,Z4028,Z775,Z775⟩,Z1530,(R Z2297 u61 61),Z2875⟩,⟨⟨Z990,Z4104,Z990,Z990⟩,(R u65 Z1681 65),(R Z2429 u127 127),Z3306⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3652,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1223 57),(R u70 Z1946 70),(R Z2642 u123 123)⟩,⟨⟨Z616,Z3841,Z616,Z616⟩,(R u124 Z1416 124),(R (R (R Z2139 u10 10) u34 34) u44 44),Z2787⟩,⟨⟨Z873,Z4048,Z873,Z873⟩,Z1561,(R Z2328 u125 125),Z2901⟩,⟨⟨Z1037,Z4124,Z1037,Z1037⟩,(R Z1743 u66 66),Z2465,Z3341⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3716,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1988 71),(R u124 Z2675 124)⟩,⟨⟨(R u70 Z677 70),Z3884,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,Z2185,Z2807⟩,⟨⟨Z905,Z4066,Z905,Z905⟩,Z1598,Z2367,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨(R u70 Z1097 70),Z4145,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1786,(R u121 Z2516 121),Z3439⟩⟩,⟨⟨⟨Z512,Z3763,Z512,Z512⟩,Z1356,(R (R Z2033 u8 8) u38 38),(R u124 Z2693 124)⟩,⟨⟨(R u71 Z723 71),(R u2 Z3929 2),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,(R u124 (R u108 Z2255 108) 124),Z2836⟩,⟨⟨(R Z949 u67 67),Z4084,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1625,(R u63 Z2388 63),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z1139 71),(R u108 Z1830 108),Z2568,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3591,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1194,Z1889,(R Z2616 u59 59)⟩,⟨⟨(R u108 Z566 108),Z3825,(R u108 Z566 108),(R u108 Z566 108)⟩,Z1404,(R u121 Z2093 121),Z2753⟩,⟨⟨(R Z786 u72 72),Z4034,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1534,Z2306,(R Z2884 u64 64)⟩,⟨⟨Z1000,Z4108,Z1000,Z1000⟩,Z1687,(R Z2434 u127 127),Z3310⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3658,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1291 u18 18) u58 58),(R u70 Z1951 70),Z2647⟩,⟨⟨Z625,Z3868,Z625,Z625⟩,(R u124 Z1421 124),(R (R (R (R Z2143 u10 10) u34 34) u44 44) u58 58),Z2792⟩,⟨⟨Z880,Z4052,Z880,Z880⟩,Z1566,Z2335,Z2908⟩,⟨⟨Z1045,Z4128,Z1045,Z1045⟩,Z1751,Z2470,Z3386⟩⟩,⟨⟨⟨Z474,Z3722,Z474,Z474⟩,Z1328,(R u71 Z1997 71),Z2679⟩,⟨⟨(R u7 Z688 7),(R u2 Z3905 2),(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2194 u44 44) u59 59),(R u63 Z2814 63)⟩,⟨⟨Z926,Z4070,Z926,Z926⟩,(R Z1611 u64 64),Z2372,Z3178⟩,⟨⟨(R u70 Z1103 70),Z4151,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1796 u67 67),(R u121 Z2525 121),Z3446⟩⟩,⟨⟨⟨(R Z521 u67 67),Z3778,(R Z521 u67 67),(R Z521 u67 67)⟩,(R (R Z1372 u89 89) u123 123),Z2039,Z2704⟩,⟨⟨(R u71 Z730 71),Z4016,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,(R u124 (R u108 Z2263 108) 124),Z2845⟩,⟨⟨(R (R Z972 u4 4) u18 18),Z4090,(R (R Z972 u4 4) u18 18),(R (R Z972 u4 4) u18 18)⟩,Z1630,Z2393,(R u63 Z3231 63)⟩,⟨(R u71 Z1148 71),(R u108 Z1836 108),Z2577,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3610,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1202,(R Z1900 u69 69),Z2624⟩,⟨⟨Z580,Z3829,Z580,Z580⟩,(R u124 Z1408 124),(R u121 Z2102 121),Z2764⟩,⟨⟨(R Z791 u72 72),Z4038,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u63 Z1543 63),Z2313,Z2888⟩,⟨⟨Z1004,Z4114,Z1004,Z1004⟩,Z1724,Z2444,Z3322⟩⟩,⟨⟨⟨Z451,Z3670,Z451,Z451⟩,(R (R (R Z1295 u10 10) u18 18) u58 58),(R u7 Z1965 7),Z2653⟩,⟨⟨(R u70 Z661 70),Z3876,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1431,Z2150,Z2797⟩,⟨⟨Z889,Z4056,Z889,Z889⟩,(R Z1583 u127 127),Z2358,(R u57 Z2926 57)⟩,⟨⟨(R Z1054 u69 69),Z4134,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1769 u3 3) u33 33),(R u108 Z2474 108),Z3424⟩⟩,⟨⟨⟨Z493,Z3737,Z493,Z493⟩,Z1339,(R u71 Z2003 71),Z2683⟩,⟨⟨(R u7 Z697 7),(R u2 Z3913 2),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,(R u108 Z2200 108),Z2819⟩,⟨⟨Z933,Z4075,Z933,Z933⟩,Z1615,Z2378,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u7 Z1116 7),Z4158,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1805,(R u121 Z2532 121),Z3501⟩⟩,⟨⟨⟨(R Z526 u67 67),Z3784,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1376,Z2049,Z2727⟩,⟨⟨Z749,Z4020,Z749,Z749⟩,Z1519,(R u124 (R u108 Z2269 108) 124),(R Z2857 u127 127)⟩,⟨⟨(R Z976 u4 4),Z4094,(R Z976 u4 4),(R Z976 u4 4)⟩,Z1637,(R u63 Z2399 63),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨(R u71 Z1155 71),(R u108 Z1842 108),Z2586,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z3617,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1212 u72 72),(R u70 Z1938 70),Z2632⟩,⟨⟨Z609,Z3835,Z609,Z609⟩,Z1412,(R u121 Z2109 121),Z2783⟩,⟨⟨(R u65 Z830 65),Z4042,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1550 63),(R Z2323 u125 125),Z2894⟩,⟨⟨(R (R (R Z1029 u5 5) u17 17) u22 22),Z4118,(R (R (R Z1029 u5 5) u17 17) u22 22),(R (R (R Z1029 u5 5) u17 17) u22 22)⟩,Z1731,(R Z2459 u64 64),Z3333⟩⟩,⟨⟨⟨Z459,Z3710,Z459,Z459⟩,Z1312,(R u7 Z1974 7),Z2660⟩,⟨⟨(R u70 Z670 70),Z3880,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1445,Z2161,Z2803⟩,⟨⟨(R Z896 u66 66),Z4061,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1587,Z2362,(R u121 Z2942 121)⟩,⟨⟨(R u70 Z1089 70),Z4140,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1778,Z2488,Z3433⟩⟩,⟨⟨⟨Z501,Z3759,Z501,Z501⟩,(R Z1347 u59 59),Z2016,(R u124 Z2688 124)⟩,⟨⟨(R u71 Z714 71),(R u2 Z3921 2),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1494,Z2209,(R u63 Z2824 63)⟩,⟨⟨Z942,Z4080,Z942,Z942⟩,Z1621,Z2382,Z3199⟩,⟨(R u7 Z1127 7),(R (R Z1824 u4 4) u44 44),(R (R Z2563 u18 18) u58 58),Z3510⟩⟩,⟨⟨⟨(R (R (R Z551 u4 4) u10 10) u44 44),Z3791,(R (R (R Z551 u4 4) u10 10) u44 44),(R (R (R Z551 u4 4) u10 10) u44 44)⟩,Z1381,(R Z2060 u72 72),Z2736⟩,⟨⟨(R (R Z763 u8 8) u14 14),Z4024,(R (R Z763 u8 8) u14 14),(R (R Z763 u8 8) u14 14)⟩,Z1525,Z2278,Z2862⟩,⟨⟨Z980,Z4098,Z980,Z980⟩,(R u65 Z1673 65),Z2410,(R u124 Z3302 124)⟩,⟨Z1170,(R (R (R Z1874 u5 5) u33 33) u38 38),(R Z2592 u122 122),Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3578,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1190,Z1883,Z2610⟩,⟨⟨(R u108 Z560 108),Z3806,(R u108 Z560 108),(R u108 Z560 108)⟩,Z1392,(R u57 Z2067 57),(R Z2750 u125 125)⟩,⟨⟨Z777,Z4030,Z777,Z777⟩,Z1531,(R Z2299 u61 61),Z2878⟩,⟨⟨Z994,Z4105,Z994,Z994⟩,(R u65 Z1682 65),(R Z2431 u127 127),(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3653,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1229 57),(R u70 Z1947 70),(R Z2644 u123 123)⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,(R u124 Z1417 124),(R (R (R Z2140 u10 10) u44 44) u58 58),Z2788⟩,⟨⟨Z875,Z4049,Z875,Z875⟩,Z1562,Z2329,Z2904⟩,⟨⟨Z1039,Z4125,Z1039,Z1039⟩,(R Z1744 u66 66),(R u108 Z2466 108),Z3382⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3718,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1321 u122 122),(R u71 Z1991 71),Z2676⟩,⟨⟨(R u70 Z679 70),Z3885,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,Z2188,(R u63 Z2808 63)⟩,⟨⟨Z907,Z4067,Z907,Z907⟩,Z1601,Z2368,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R u70 Z1099 70),Z4147,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1789,(R u121 Z2519 121),Z3441⟩⟩,⟨⟨⟨Z513,Z3764,Z513,Z513⟩,Z1365,(R (R Z2034 u8 8) u38 38),Z2696⟩,⟨⟨(R u71 Z726 71),(R u2 Z3931 2),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1511,(R u124 (R u108 Z2257 108) 124),Z2838⟩,⟨⟨(R Z950 u67 67),Z4085,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1626,Z2389,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u71 Z1142 71),Z1832,Z2570,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3593,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1196,Z1890,(R Z2618 u59 59)⟩,⟨⟨(R u108 Z568 108),Z3826,(R u108 Z568 108),(R u108 Z568 108)⟩,(R u124 Z1405 124),(R u121 Z2096 121),Z2754⟩,⟨⟨(R Z787 u72 72),Z4035,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1535,Z2307,(R Z2885 u64 64)⟩,⟨⟨Z1001,Z4109,Z1001,Z1001⟩,Z1720,Z2435,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3660,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1292 u10 10) u58 58),Z1952,Z2648⟩,⟨⟨(R Z627 u69 69),Z3873,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1422,(R u108 Z2145 108),Z2793⟩,⟨⟨Z882,Z4053,Z882,Z882⟩,Z1571,Z2341,Z2909⟩,⟨⟨Z1048,Z4130,Z1048,Z1048⟩,Z1752,Z2471,Z3388⟩⟩,⟨⟨⟨Z480,Z3724,Z480,Z480⟩,Z1330,(R u71 Z1999 71),Z2680⟩,⟨⟨(R u7 Z691 7),(R u2 Z3907 2),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),(R (R Z2195 u44 44) u59 59),(R u63 Z2815 63)⟩,⟨⟨Z928,Z4071,Z928,Z928⟩,(R Z1612 u64 64),Z2374,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z1105,Z4153,Z1105,Z1105⟩,(R Z1797 u67 67),(R u121 Z2528 121),Z3469⟩⟩,⟨⟨⟨(R Z522 u67 67),Z3780,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1373 u123 123),Z2040,Z2712⟩,⟨⟨(R u71 Z732 71),Z4017,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,(R u124 (R u108 Z2265 108) 124),(R Z2853 u127 127)⟩,⟨⟨(R Z973 u18 18),Z4091,(R Z973 u18 18),(R Z973 u18 18)⟩,Z1634,(R u63 Z2394 63),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R u71 Z1150 71),Z1837,Z2579,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3614,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1204,(R Z1901 u69 69),Z2626⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u14 14),Z3830,(R (R (R Z601 u5 5) u9 9) u14 14),(R (R (R Z601 u5 5) u9 9) u14 14)⟩,Z1409,(R u121 Z2104 121),Z2780⟩,⟨⟨(R u65 Z821 65),Z4039,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1544 63),Z2315,Z2889⟩,⟨⟨Z1019,Z4115,Z1019,Z1019⟩,Z1725,Z2450,Z3324⟩⟩,⟨⟨⟨Z453,Z3689,Z453,Z453⟩,Z1306,(R u7 Z1967 7),Z2654⟩,⟨⟨(R u70 Z664 70),Z3877,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1433,(R u108 Z2154 108),Z2800⟩,⟨⟨(R Z892 u66 66),Z4057,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1584 u127 127),Z2359,(R u57 Z2927 57)⟩,⟨⟨(R Z1055 u69 69),Z4135,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1772 u3 3) u33 33),Z2476,Z3425⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u9 9),Z3756,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,(R Z1344 u59 59),(R u71 Z2004 71),(R u124 Z2684 124)⟩,⟨⟨(R u7 Z700 7),(R u2 Z3915 2),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1482,(R u108 Z2201 108),(R u63 Z2820 63)⟩,⟨⟨Z935,Z4077,Z935,Z935⟩,Z1617,Z2379,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 Z1118 7),Z4160,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1820 u34 34) u44 44),Z2537,Z3503⟩⟩,⟨⟨⟨Z527,Z3786,Z527,Z527⟩,Z1377,Z2051,Z2729⟩,⟨⟨Z758,Z4021,Z758,Z758⟩,Z1520,(R u108 Z2271 108),(R Z2858 u127 127)⟩,⟨⟨(R (R Z977 u4 4) u18 18),Z4095,(R (R Z977 u4 4) u18 18),(R (R Z977 u4 4) u18 18)⟩,Z1638,(R u63 Z2401 63),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u71 Z1156 71),(R u108 Z1843 108),(R Z2588 u122 122),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z3619,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1213 u72 72),(R u70 Z1940 70),Z2636⟩,⟨⟨Z610,Z3837,Z610,Z610⟩,Z1413,Z2112,Z2784⟩,⟨⟨(R u65 Z834 65),Z4043,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u63 Z1552 63),(R Z2325 u125 125),Z2895⟩,⟨⟨Z1032,Z4119,Z1032,Z1032⟩,Z1736,(R (R Z2460 u44 44) u64 64),Z3335⟩⟩,⟨⟨⟨Z463,Z3712,Z463,Z463⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1976 7),Z2663⟩,⟨⟨(R u70 Z673 70),Z3881,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),(R Z2168 u122 122),Z2804⟩,⟨⟨(R Z897 u66 66),Z4063,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1590,Z2363,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z1091 70),Z4141,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1780,(R u57 Z2490 57),Z3434⟩⟩,⟨⟨⟨Z503,Z3760,Z503,Z503⟩,(R Z1348 u59 59),Z2017,Z2689⟩,⟨⟨(R u71 Z717 71),(R u2 Z3923 2),(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1506 u14 14) u22 22),(R Z2222 u123 123),Z2829⟩,⟨⟨(R Z945 u67 67),Z4081,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1622,Z2383,Z3200⟩,⟨(R u7 Z1129 7),(R (R (R Z1825 u4 4) u34 34) u44 44),(R (R (R Z2565 u18 18) u34 34) u58 58),Z3512⟩⟩,⟨⟨⟨(R (R Z552 u4 4) u44 44),Z3792,(R (R Z552 u4 4) u44 44),(R (R Z552 u4 4) u44 44)⟩,Z1383,(R Z2061 u72 72),Z2739⟩,⟨⟨Z766,Z4025,Z766,Z766⟩,Z1526,Z2280,Z2863⟩,⟨⟨Z981,Z4100,Z981,Z981⟩,(R u65 Z1675 65),Z2412,(R u124 Z3303 124)⟩,⟨Z1172,(R (R (R Z1875 u5 5) u33 33) u38 38),(R Z2593 u122 122),Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835598 ok1835598)
