import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304358969569) (lf 286725) (lf 286725)) (node (lf 8560081976655523119240) (lf 17046839422) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15503794375) (lf 53332690051105)) (node (node (lf 46731190542357) (lf 3375401) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550856883) (lf 138550948364346) (lf 12550856883) (lf 12550856883)) (lf 1695823) (lf 128108608413863)) (node (node (lf 120409073885339) (lf 3424599) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 122610110881991) (lf 15906726117)) (node (node (lf 55528357404707) (lf 10200743941) (lf 55528357404707) (lf 55528357404707)) (lf 4228309023) (lf 105181121517887267174711324) (lf 1153051262549885104))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703019) (lf 98967321215016) (lf 3288703019) (lf 3288703019)) (lf 12101532530700077023300) (lf 141302345474265)) (node (node (lf 30238650343447) (lf 3522869) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 126458065109076) (lf 103915996881045) (lf 103915996881045)) (lf 16040714439) (lf 66527500738633)) (node (node (lf 10805813397) (lf 3375461) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 119311441666201) (lf 9298226494919463764140)) (node (node (lf 1368103) (lf 1187847) (lf 1368103) (lf 1368103)) (lf 1144019321196232862) (lf 139103053717661) (lf 140754200232120))) (node (node (node (lf 253969) (lf 3326221) (lf 253969) (lf 253969)) (node (lf 15906218149) (lf 109963242962996) (lf 15906218149) (lf 15906218149)) (lf 7969930299079227113608) (lf 1925347)) (node (node (lf 117659959230615) (lf 3506497) (lf 117659959230615) (lf 117659959230615)) (node (lf 105015777091735) (lf 128657491050586) (lf 105015777091735) (lf 105015777091735)) (lf 14430150867) (lf 15638241481)) (node (node (lf 10805829783) (lf 3342701) (lf 10805829783) (lf 10805829783)) (lf 4094124077) (lf 9150593986187708924056) (lf 16040911023)) (node (node (lf 127005875314855) (lf 17046683655) (lf 127005875314855) (lf 127005875314855)) (lf 1728711) (lf 69825498701855) (lf 8389501021))) (node (node (node (lf 270353) (lf 3375385) (lf 270353) (lf 270353)) (node (lf 16040452267) (lf 123157516910646) (lf 16040452267) (lf 16040452267)) (lf 5436448837) (lf 1062977070778040516)) (node (node (lf 119309428007063) (lf 3424585) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825655833) (lf 136354877866086) (lf 3825655833) (lf 3825655833)) (lf 121510599237781) (lf 131407411962027)) (node (node (lf 6509830173) (lf 3219847) (lf 6509830173) (lf 6509830173)) (lf 139100906021045) (lf 1810525) (lf 16040927409)) (node (node (lf 89464347826474012186542088) (lf 14362484822) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15369609413) (lf 140202833862815) (lf 8523604031)))) (node (node (node (node (lf 172037) (lf 17249050849) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (lf 14430101703) (lf 12986944728738600452128)) (node (node (lf 83418980732527781374738436) (lf 3506473) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387141674337476644) (lf 119860189937736) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 7449747535) (lf 1071984270166999238)) (node (node (lf 119859250954395) (lf 3391835) (lf 119859250954395) (lf 119859250954395)) (lf 136901614297241) (lf 999917878962176150) (lf 139104127639781)) (node (node (lf 55528894308389) (lf 12482723845) (lf 55528894308389) (lf 55528894308389)) (lf 69823216672815) (lf 123709890977949) (lf 15168323762))) (node (node (node (lf 237585) (lf 3547567) (lf 237585) (lf 237585)) (node (lf 7315267629) (lf 116559507521576) (lf 7315267629) (lf 7315267629)) (lf 119310502125765) (lf 141302345441441)) (node (node (lf 47830836371475) (lf 3473719) (lf 47830836371475) (lf 47830836371475)) (node (lf 846776247694688404) (lf 139652204838996) (lf 846776247694688404) (lf 846776247694688404)) (lf 53331750412365) (lf 13282196222757233557544)) (node (node (lf 14832345237) (lf 3506533) (lf 14832345237) (lf 14832345237)) (lf 103916399583387) (lf 123709622493337) (lf 61030076833839)) (node (node (lf 56628003282983) (lf 12214255623) (lf 56628003282983) (lf 56628003282983)) (lf 4228259873) (lf 9298167940976811278492) (lf 1040509))) (node (node (node (lf 647199) (lf 3260687) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 123157382692916) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 13745439023113) (lf 3195205) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 125359358771296) (lf 105015642742935) (lf 105015642742935)) (lf 1761491) (lf 128108474212521)) (node (node (lf 12819095707) (lf 3309935) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 122610379350219) (lf 131407411994799)) (node (node (lf 126456052383911) (lf 11275477032) (lf 126456052383911) (lf 126456052383911)) (lf 1017928978064261316) (lf 69825364418639) (lf 141304224653533))) (node (node (node (lf 1319057) (lf 3490073) (lf 1319057) (lf 1319057)) (node (lf 8781505959783715651750) (lf 136351656640566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497029) (lf 1062977070777794724)) (node (node (lf 6789122479188201341064) (lf 3440975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279136281) (lf 138554169589866) (lf 66524279136281) (lf 66524279136281)) (lf 990910679573217428) (lf 1071986469458690218)) (node (node (lf 123705863954585) (lf 3416479) (lf 123705863954585) (lf 123705863954585)) (lf 139100905971869) (lf 53332555816989) (lf 15906709713)) (node (node (lf 101716168335525) (lf 15033573472) (lf 101716168335525) (lf 101716168335525)) (lf 125908377215173) (lf 140202699612367) (lf 141304358887615)))) (node (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 119856968712216) (lf 102816082665643) (lf 102816082665643)) (lf 1035945575865450695) (lf 1585320401323032608)) (node (node (lf 117110136316053) (lf 3211569) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447603) (lf 128656283091016) (lf 103916265447603) (lf 103916265447603)) (lf 100949364644900102929465414) (lf 1071983720075411622)) (node (node (lf 4093878293) (lf 3277151) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 123709622509781) (lf 139104127639725)) (node (node (lf 125905692598437) (lf 14630469637) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866551) (lf 139103053766861) (lf 25233924152))) (node (node (node (lf 9887797121271134814212) (lf 3227913) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686315) (lf 125355600674856) (lf 11879686315) (lf 11879686315)) (lf 119310502125705) (lf 9445746397716005126304)) (node (node (lf 84023517438318590189256710) (lf 3277117) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437260579666835849238) (lf 126458199326806) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 12396644407632502292496) (lf 128108608659625)) (node (node (lf 2214846487) (lf 3424615) (lf 2214846487) (lf 2214846487)) (lf 102816351084699) (lf 136904298930377) (lf 13503516619794991923246)) (node (node (lf 56628540137507) (lf 14362001415) (lf 56628540137507) (lf 56628540137507)) (lf 1441185969646010400) (lf 53332690034775) (lf 1040491))) (node (node (node (lf 1433745) (lf 3178773) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 136351522422836) (lf 7449468967) (lf 7449468967)) (lf 14698520779) (lf 1603340847750348836)) (node (node (lf 10330428900450345598996) (lf 3342661) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 855785096552431766) (lf 138553498501216) (lf 855785096552431766) (lf 855785096552431766)) (lf 186923151433796) (lf 136904835670185)) (node (node (lf 14966841503) (lf 3375481) (lf 14966841503) (lf 14966841503)) (lf 8389107765) (lf 121510733373595) (lf 140203773452463)) (node (node (lf 26940786663461) (lf 12215001142) (lf 26940786663461) (lf 26940786663461)) (lf 55531042054213) (lf 123710025195735) (lf 140754468831452))) (node (node (node (lf 1812127763) (lf 3490077) (lf 1812127763) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 116560715481146) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15906480331) (lf 1612349146718330950)) (node (node (lf 7969822190145161576584) (lf 3375445) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638497305) (lf 139654889193596) (lf 31339638497305) (lf 31339638497305)) (lf 1761367) (lf 1941613)) (node (node (lf 1008894837821472912) (lf 3539325) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1135011022429847708) (lf 53332555767885) (lf 17248886961)) (node (node (lf 97318121824393) (lf 15436226662) (lf 97318121824393) (lf 97318121824393)) (lf 47834058006599) (lf 9371954918371161194702) (lf 140754603065534)))) (node (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 102266259734699) (lf 128653061865496) (lf 102266259734699) (lf 102266259734699)) (lf 44535120453641) (lf 123710025179345)) (node (node (lf 116560313417877) (lf 3391797) (lf 116560313417877) (lf 116560313417877)) (node (lf 103915996995733) (lf 117661971955796) (lf 103915996995733) (lf 103915996995733)) (lf 13893198023) (lf 57731273498665)) (node (node (lf 10805813403) (lf 3408225) (lf 10805813403) (lf 10805813403)) (lf 1116994424628641944) (lf 123709622509769) (lf 16980484301)) (node (node (lf 125355869667493) (lf 15704342533) (lf 125355869667493) (lf 125355869667493)) (lf 140200551833759) (lf 123709890928797) (lf 141303956054201))) (node (node (node (lf 1417373) (lf 3195149) (lf 1417373) (lf 1417373)) (node (lf 11879686309) (lf 138549740404776) (lf 11879686309) (lf 11879686309)) (lf 128107668906181) (lf 15772459235)) (node (node (lf 118209782161559) (lf 3375425) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437260579666835849238) (lf 139652339056726) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432137) (lf 136904835915977)) (node (node (lf 4228112407) (lf 3309929) (lf 4228112407) (lf 4228112407)) (lf 846779546229620890) (lf 9150593986187843240136) (lf 16040943823)) (node (node (lf 88859811120685952419553286) (lf 15435874311) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1663173) (lf 53332690001999) (lf 876603))) (node (node (node (lf 1695919) (lf 3162391) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 109963377180726) (lf 12819243183) (lf 12819243183)) (lf 15772278987) (lf 125909316706469)) (node (node (lf 88520954929301) (lf 3260743) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772813353) (lf 136354743648356) (lf 31339772813353) (lf 31339772813353)) (lf 119311307530437) (lf 131407546245347)) (node (node (lf 53328528793625) (lf 3473785) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810909) (lf 999920078253867162) (lf 16040960209)) (node (node (lf 26940786647049) (lf 13422960712) (lf 26940786647049) (lf 26940786647049)) (lf 13758963909) (lf 123710025162959) (lf 1153060608667254972))) (node (node (node (lf 46730922074131) (lf 3162407) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686313) (lf 125356808634426) (lf 11879686313) (lf 11879686313)) (lf 14832738501) (lf 13208364209916567142438)) (node (node (lf 10404368998033204142098) (lf 3490133) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639529) (lf 188022797295638) (lf 68726792429645)) (node (node (lf 1351717) (lf 3506559) (lf 1351717) (lf 1351717)) (lf 4228341807) (lf 68725987057693) (lf 1153052362330144944)) (node (node (lf 128105521160357) (lf 16644186232) (lf 128105521160357) (lf 128105521160357)) (lf 12027664488512367419398) (lf 9371954918370892693662) (lf 141304359002361))))) (node (node (node (node (node (lf 286739) (lf 17249067233) (lf 286739) (lf 286739)) (node (lf 8560118005452542083208) (lf 92369177608216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 46732801155093) (lf 3408169) (lf 46732801155093) (lf 46732801155093)) (node (lf 102266796671155) (lf 139650460008506) (lf 102266796671155) (lf 102266796671155)) (lf 5436465227) (lf 131407143526599)) (node (node (lf 120409073901723) (lf 3473751) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297269) (lf 122610110881943) (lf 16980484331)) (node (node (lf 55528894275619) (lf 11274616837) (lf 55528894275619) (lf 55528894275619)) (lf 8523341879) (lf 123709890978005) (lf 1859795))) (node (node (node (lf 92369178460297) (lf 3449251) (lf 92369178460297) (lf 92369178460297)) (node (lf 7315234859) (lf 100066832859176) (lf 7315234859) (lf 7315234859)) (lf 12101532526851584983048) (lf 123709890961569)) (node (node (lf 47830836387863) (lf 3359031) (lf 47830836387863) (lf 47830836387863)) (node (lf 846777897163571364) (lf 128657088397396) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040845519) (lf 66527500738601)) (node (node (lf 12684894365) (lf 3391845) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 136903762043033) (lf 1957999)) (node (node (lf 30239321546787) (lf 10200743943) (lf 30239321546787) (lf 30239321546787)) (lf 1144019320927797406) (lf 9298167940976811344076) (lf 136904768684216))) (node (node (node (lf 385041) (lf 3162383) (lf 385041) (lf 385041)) (node (lf 15906349229) (lf 116560312827956) (lf 15906349229) (lf 15906349229)) (lf 8560226109437932765320) (lf 1876069)) (node (node (lf 117659959279767) (lf 3522881) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015642841255) (lf 136354072559706) (lf 105015642841255) (lf 105015642841255)) (lf 14698586323) (lf 15638241449)) (node (node (lf 12819112095) (lf 3162479) (lf 12819112095) (lf 12819112095)) (lf 4094124061) (lf 1794139) (lf 17114718415)) (node (node (lf 127005875364007) (lf 10200743953) (lf 127005875364007) (lf 127005875364007)) (lf 1859783) (lf 52232909938767) (lf 8389369917))) (node (node (node (lf 401425) (lf 3408153) (lf 401425) (lf 401425)) (node (lf 12819226791) (lf 125356540198966) (lf 12819226791) (lf 12819226791)) (lf 6241787981) (lf 1062977070778040484)) (node (node (lf 119307280490633) (lf 3457353) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120639543) (lf 138553901154406) (lf 8120639543) (lf 8120639543)) (lf 121510330671253) (lf 131407411765419)) (node (node (lf 6509830169) (lf 3309947) (lf 6509830169) (lf 6509830169)) (lf 139100906021037) (lf 53332555817045) (lf 17248936145)) (node (node (lf 89464347826477860678582280) (lf 14630469649) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15369674949) (lf 122610245099727) (lf 69826438225983)))) (node (node (node (node (lf 303109) (lf 17249018081) (lf 303109) (lf 303109)) (node (lf 25841543503907) (lf 109961363914776) (lf 25841543503907) (lf 25841543503907)) (lf 15503843527) (lf 1585320401457348640)) (node (node (lf 83418980840616371454885892) (lf 3522857) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1387141674337476628) (lf 123158724870216) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6375989319) (lf 1071984270166999206)) (node (node (lf 1286173) (lf 3277149) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 972895731106496662) (lf 130307900350669)) (node (node (lf 55528894341157) (lf 13422362629) (lf 55528894341157) (lf 55528894341157)) (lf 96114251522628260181950494) (lf 121510733455565) (lf 2039929))) (node (node (node (lf 368657) (lf 3383707) (lf 368657) (lf 368657)) (node (lf 4094009381) (lf 117659019165736) (lf 4094009381) (lf 4094009381)) (lf 119311039013063) (lf 9445746397716005191888)) (node (node (lf 47832446984211) (lf 3506487) (lf 47832446984211) (lf 47832446984211)) (node (lf 846777897163456660) (lf 119861129461846) (lf 846777897163456660) (lf 846777897163456660)) (lf 53331750412361) (lf 15638257893)) (node (node (lf 14832607389) (lf 3539301) (lf 14832607389) (lf 14832607389)) (lf 105015911276715) (lf 136903762026697) (lf 69826438291535)) (node (node (lf 56628540153895) (lf 12482723847) (lf 56628540153895) (lf 56628540153895)) (lf 4094042145) (lf 9298154428528259072156) (lf 1024107))) (node (node (node (lf 647215) (lf 3293455) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 125356405981236) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 1603340847951945796)) (node (node (lf 18143619768329) (lf 3227973) (lf 18143619768329) (lf 18143619768329)) (node (lf 855785096552530086) (lf 126458870415456) (lf 855785096552530086) (lf 855785096552530086)) (lf 1794259) (lf 16712016073)) (node (node (lf 14966579355) (lf 3342703) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 122610379350171) (lf 140203773485263)) (node (node (lf 1035927981531660455) (lf 12080021521) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1613893) (lf 69825364418591) (lf 141304224653501))) (node (node (node (lf 1450129) (lf 3522841) (lf 1450129) (lf 1450129)) (node (lf 1450033) (lf 138550679928886) (lf 1450033) (lf 1450033)) (lf 7315628109) (lf 1892455)) (node (node (lf 7969714099905612644488) (lf 3178833) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3825639465) (lf 139653681234026) (lf 3825639465) (lf 3825639465)) (lf 972894631594852500) (lf 1071986469458493610)) (node (node (lf 123705863938201) (lf 3441021) (lf 123705863938201) (lf 123705863938201)) (lf 851282596235411612) (lf 51133398294605) (lf 17248919729)) (node (node (lf 92919941079177) (lf 15301640209) (lf 92919941079177) (lf 92919941079177)) (lf 125908377247941) (lf 140202699612319) (lf 141304358756543)))) (node (node (node (node (lf 319495) (lf 3195139) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 123155503644696) (lf 129204361732267) (lf 129204361732267)) (lf 1646665) (lf 123710025212121)) (node (node (lf 117110136348821) (lf 3260721) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 136352864600136) (lf 101716973740197) (lf 101716973740197)) (lf 14027448519) (lf 1908841)) (node (node (lf 6241361941) (lf 3318163) (lf 6241361941) (lf 6241361941)) (lf 833265998702641304) (lf 119311441764553) (lf 16980484325)) (node (node (lf 125906229469349) (lf 15033171973) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866543) (lf 139103053766813) (lf 206716307046456))) (node (node (node (lf 1286289) (lf 3293449) (lf 1286289) (lf 1286289)) (node (lf 11611234469) (lf 126455112319016) (lf 11611234469) (lf 11611234469)) (lf 128106595147913) (lf 9445746397715736690848)) (node (node (lf 84023517546408279781031942) (lf 3244351) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1396149973103861798) (lf 128657222615126) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14027448525) (lf 16712016103)) (node (node (lf 4228128799) (lf 3457383) (lf 4228128799) (lf 4228128799)) (lf 855787295844221098) (lf 123709622395033) (lf 13503584176538449985582)) (node (node (lf 56628540203047) (lf 14630469639) (lf 56628540203047) (lf 56628540203047)) (lf 1441185969377509408) (lf 53332690034767) (lf 1040475))) (node (node (node (lf 1695889) (lf 3195157) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 138550545711156) (lf 7449600047) (lf 7449600047)) (lf 15772262603) (lf 13134568226422339960868)) (node (node (lf 10330428896601853558792) (lf 3162439) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 855784546461073558) (lf 139653010145376) (lf 855784546461073558) (lf 855784546461073558)) (lf 186923151433748) (lf 9150634525732254580904)) (node (node (lf 8191210140627843104918) (lf 3408249) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107757) (lf 122610245066955) (lf 9372022478413690945710)) (node (node (lf 22542605918217) (lf 12482723857) (lf 22542605918217) (lf 22542605918217)) (lf 55531042086981) (lf 123710025195727) (lf 140754468831420))) (node (node (node (lf 1234000593027235859) (lf 3359011) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 97318524526761) (lf 117660227125306) (lf 97318524526761) (lf 97318524526761)) (lf 14027432133) (lf 1612349146718330918)) (node (node (lf 7969822190145161560200) (lf 3391829) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119913) (lf 52232641372183) (lf 68726792478821)) (node (node (lf 1008894837687255184) (lf 3359103) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1135011022027194524) (lf 68725987057749) (lf 15638077617)) (node (node (lf 128105521160359) (lf 15704342545) (lf 128105521160359) (lf 128105521160359)) (lf 56630151028807) (lf 8265145767599913156766) (lf 140754602934462)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128654538801323) (lf 136349643374616) (lf 128654538801323) (lf 128654538801323)) (lf 57729796874309) (lf 123710025179297)) (node (node (lf 1237015) (lf 3424565) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 119860995244116) (lf 99517816152213) (lf 99517816152213)) (lf 14966972619) (lf 66527500755017)) (node (node (lf 10537361557) (lf 3440993) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 136904298930391) (lf 16980484269)) (node (node (lf 125356406538405) (lf 16643981317) (lf 125356406538405) (lf 125356406538405)) (lf 860289795624386718) (lf 139103322218701) (lf 136904835801273))) (node (node (node (lf 1679517) (lf 3244301) (lf 1679517) (lf 1679517)) (node (lf 12685025453) (lf 139649252048936) (lf 12685025453) (lf 12685025453)) (lf 128107668971721) (lf 1876195)) (node (node (lf 118209782210711) (lf 3408193) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957927) (lf 123159932829786) (lf 101717107957927) (lf 101717107957927)) (lf 15101206733) (lf 136904835915945)) (node (node (lf 6375596055) (lf 3178861) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 8265118743802991411352) (lf 16040943791)) (node (node (lf 88859811120685952352403462) (lf 15704342535) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1728709) (lf 69825498701911) (lf 745531))) (node (node (node (lf 113261375897744) (lf 3211543) (lf 113261375897744) (lf 113261375897744)) (node (lf 16040468655) (lf 116560447045686) (lf 16040468655) (lf 16040468655)) (lf 129207314800843) (lf 130307766132933)) (node (node (lf 101715094462613) (lf 3342663) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772813337) (lf 138553766936676) (lf 31339772813337) (lf 31339772813337)) (lf 119311307530389) (lf 131407546245291)) (node (node (lf 6509830175) (lf 3506553) (lf 6509830175) (lf 6509830175)) (lf 95509714816837451367415836) (lf 999920078253801626) (lf 16040960177)) (node (node (lf 57727112224777) (lf 14227767313) (lf 57727112224777) (lf 57727112224777)) (lf 14295834821) (lf 140202833862871) (lf 2089087))) (node (node (node (lf 46731190509587) (lf 3211559) (lf 46731190509587) (lf 46731190509587)) (node (lf 797232803100295312) (lf 126456320278586) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906480325) (lf 1612349146650951718)) (node (node (lf 10404369013426501156891) (lf 3539285) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8120639513) (lf 188022327394326) (lf 68726792429613)) (node (node (lf 29139809902627) (lf 57349) (lf 29139809902627) (lf 29139809902627)) (lf 4228341791) (lf 68725718556749) (lf 1071986469257216176)) (node (node (lf 128104447385737) (lf 16912449553) (lf 128104447385737) (lf 128104447385737)) (lf 12027736546106405347334) (lf 9371950412022486253726) (lf 17249067261))))) (node (node (node (node (node (lf 1161947396767268868) (lf 17249050873) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 8560118009301034123400) (lf 98966247473176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486189767) (lf 53332555735073)) (node (node (lf 46732801187861) (lf 3424553) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 116561655005256) (lf 1482805) (lf 1482805)) (lf 5436465223) (lf 131407143526567)) (node (node (lf 102265185861787) (lf 3490135) (lf 102265185861787) (lf 102265185861787)) (lf 101717107875993) (lf 122609976533143) (lf 15906726093)) (node (node (lf 29140078370853) (lf 12080021509) (lf 29140078370853) (lf 29140078370853)) (lf 8523341871) (lf 123709890977997) (lf 1859763))) (node (node (node (lf 109961364504713) (lf 3482023) (lf 109961364504713) (lf 109961364504713)) (node (lf 3288703013) (lf 102265856147496) (lf 3288703013) (lf 3288703013)) (lf 12101532530700077023240) (lf 141302345474257)) (node (node (lf 47832447000599) (lf 3408183) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163571348) (lf 136353669906516) (lf 846777897163571348) (lf 846777897163571348)) (lf 8781650092566125297862) (lf 57731139051561)) (node (node (lf 14832378013) (lf 3424613) (lf 14832378013) (lf 14832378013)) (lf 103916399648939) (lf 123709622493385) (lf 69826438324327)) (node (node (lf 56627600613411) (lf 11274616839) (lf 56627600613411) (lf 56627600613411)) (lf 4228358193) (lf 8265136760400524181660) (lf 1153058409375531192))) (node (node (node (lf 647185) (lf 3211535) (lf 647185) (lf 647185)) (node (lf 8707709976289488486564) (lf 117659824472116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262138234951729288) (lf 59930430971941)) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 138553095848026) (lf 105015642841239) (lf 105015642841239)) (lf 1745107) (lf 136904835899593)) (node (node (lf 14966595743) (lf 3211631) (lf 14966595743) (lf 14966595743)) (lf 8389107771) (lf 12765570287955624935450) (lf 17114718383)) (node (node (lf 100067236446375) (lf 10201735192) (lf 100067236446375) (lf 100067236446375)) (lf 1728715) (lf 69825364451415) (lf 68726792364093))) (node (node (node (lf 663569) (lf 3424537) (lf 663569) (lf 663569)) (node (lf 16040452263) (lf 126456051843126) (lf 16040452263) (lf 16040452263)) (lf 7315529805) (lf 1044961022799544484)) (node (node (lf 119309428007061) (lf 3490121) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772715033) (lf 139653412798566) (lf 31339772715033) (lf 31339772715033)) (lf 990910679573217476) (lf 129207851638955)) (node (node (lf 88521357631641) (lf 3375485) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021021) (lf 53332555817037) (lf 17248936113)) (node (node (lf 89464347826477860678565896) (lf 14630920282) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111747322053) (lf 140202699612375) (lf 1720444884026638398)))) (node (node (node (node (lf 565253) (lf 1157564759124410592) (lf 565253) (lf 565253)) (node (lf 58826892337187) (lf 116558433779736) (lf 58826892337187) (lf 58826892337187)) (lf 15503909063) (lf 12986944728738600452128)) (node (node (lf 99516339658901) (lf 3195179) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387139475112755220) (lf 125357748158536) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 7449731143) (lf 1044962122311188646)) (node (node (lf 2214830101) (lf 3342685) (lf 2214830101) (lf 2214830101)) (lf 136901614280873) (lf 999917878962077846) (lf 130307900350637)) (node (node (lf 88253503491431971867082756) (lf 14227767301) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015911309487) (lf 139103053766869) (lf 25233924200))) (node (node (node (lf 630801) (lf 3178761) (lf 630801) (lf 630801)) (node (lf 7315234853) (lf 119858042454056) (lf 7315234853) (lf 7315234853)) (lf 114912455614601) (lf 8302034753247350751392)) (node (node (lf 47832447049751) (lf 3522871) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (lf 53331750395977) (lf 136904835916005)) (node (node (lf 8117414157133615939732) (lf 3359079) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276699) (lf 119311307448473) (lf 69826438291503)) (node (node (lf 30239724199971) (lf 13422362631) (lf 30239724199971) (lf 30239724199971)) (lf 11806195463340117327904) (lf 9298167940976408625308) (lf 1024091))) (node (node (node (lf 9961593105864873607174) (lf 3326223) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449485359) (lf 126455917625396) (lf 7449485359) (lf 7449485359)) (lf 120410416455883) (lf 1603340847951945764)) (node (node (lf 84626873552489231146975240) (lf 3260741) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 855785096552530070) (lf 128657893703776) (lf 855785096552530070) (lf 855785096552530070)) (lf 1744981) (lf 16712016041)) (node (node (lf 12819095703) (lf 3482023) (lf 12819095703) (lf 12819095703)) (lf 4094074925) (lf 121510733439179) (lf 140203773485231)) (node (node (lf 126456052433063) (lf 12080783412) (lf 126456052433063) (lf 126456052433063)) (lf 46734412161093) (lf 105785658228184424664121374) (lf 141304224522429))) (node (node (node (lf 1712273) (lf 3162395) (lf 1712273) (lf 1712273)) (node (lf 3288719401) (lf 139650191573046) (lf 3288719401) (lf 3288719401)) (lf 14027432139) (lf 57731273252903)) (node (node (lf 7969822190145161576596) (lf 3211601) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825639449) (lf 138555109113976) (lf 3825639449) (lf 3825639449)) (lf 990909030104334484) (lf 1062978719843958954)) (node (node (lf 725166411895472272) (lf 3473789) (lf 725166411895472272) (lf 725166411895472272)) (lf 1135011022429913260) (lf 68725718605909) (lf 15906513073)) (node (node (lf 128104447402149) (lf 15302008932) (lf 128104447402149) (lf 128104447402149)) (lf 1026937276964864197) (lf 140202699579599) (lf 140203773386943)))) (node (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 129205167038635) (lf 125354526933016) (lf 129205167038635) (lf 129205167038635)) (lf 44535120453701) (lf 123710025212113)) (node (node (lf 98966516727957) (lf 3309873) (lf 98966516727957) (lf 98966516727957)) (node (lf 101716973740181) (lf 138551887888456) (lf 101716973740181) (lf 101716973740181)) (lf 14966989007) (lf 66527500755045)) (node (node (lf 6241624093) (lf 3342687) (lf 6241624093) (lf 6241624093)) (lf 1116994424628740264) (lf 136903762043093) (lf 15906676941)) (node (node (lf 125906229502117) (lf 15301640197) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866527) (lf 123709890928845) (lf 206716307046456))) (node (node (node (lf 1417361) (lf 3326217) (lf 1417361) (lf 1417361)) (node (lf 12684992683) (lf 128654135607336) (lf 12684992683) (lf 12684992683)) (lf 119311039013061) (lf 9445746396616225063072)) (node (node (lf 100615985504407) (lf 3309887) (lf 100615985504407) (lf 100615985504407)) (node (lf 1396149973103861782) (lf 136353804124246) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14027448521) (lf 15638257865)) (node (node (lf 6375612447) (lf 3506535) (lf 6375612447) (lf 6375612447)) (lf 855787295844221082) (lf 136904298930329) (lf 16040943847)) (node (node (lf 88858040197222780681601030) (lf 15033171975) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1441184869865881632) (lf 69825498701915) (lf 1040443))) (node (node (node (lf 1433759) (lf 3227925) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 139650057355316) (lf 11879702699) (lf 11879702699)) (lf 129207314784459) (lf 130307766132963)) (node (node (lf 10330428900450345598984) (lf 3211591) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515577) (lf 126459138850916) (lf 1515577) (lf 1515577)) (lf 186922681532436) (lf 1925227)) (node (node (lf 1318945) (lf 3424633) (lf 1318945) (lf 1318945)) (lf 8389107741) (lf 122610245001371) (lf 16040960233)) (node (node (lf 57727112241189) (lf 12483436602) (lf 57727112241189) (lf 57727112241189)) (lf 11953868503918762827780) (lf 140202833862875) (lf 140754468700348))) (node (node (node (lf 1220629) (lf 3391779) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 119859250413626) (lf 11879702701) (lf 11879702701)) (lf 14832771277) (lf 13208364209916567142438)) (node (node (lf 1269787) (lf 3424597) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 188022797295686) (lf 59930565189709)) (node (node (lf 2617548835) (lf 3383707) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 53332555767837) (lf 17248690353)) (node (node (lf 128104447402121) (lf 15704662122) (lf 128104447402121) (lf 128104447402121)) (lf 56630687899719) (lf 9371954918371161194654) (lf 1153061708313116862)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3326211) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128655344107691) (lf 138548666662936) (lf 128655344107691) (lf 128655344107691)) (lf 44535120437257) (lf 141302345490641)) (node (node (lf 30238247673875) (lf 3473717) (lf 30238247673875) (lf 30238247673875)) (node (lf 103916265447589) (lf 123159530176596) (lf 103916265447589) (lf 103916265447589)) (lf 16040714443) (lf 66527500754985)) (node (node (lf 12684861595) (lf 3490145) (lf 12684861595) (lf 12684861595)) (lf 11584834534455803985946) (lf 123709622509721) (lf 139104127590605)) (node (node (lf 125356406571173) (lf 16912449541) (lf 125356406571173) (lf 125356406571173)) (lf 1144019321196298414) (lf 139103322218653) (lf 140754200363224))) (node (node (node (lf 1679533) (lf 3260685) (lf 1679533) (lf 1679533)) (node (lf 15906250925) (lf 100067638165556) (lf 15906250925) (lf 15906250925)) (lf 119311039013001) (lf 15772475619)) (node (node (lf 100066162573463) (lf 3440961) (lf 100066162573463) (lf 100066162573463)) (node (lf 101717107957911) (lf 125358956118106) (lf 101717107957911) (lf 101717107957911)) (lf 15101206729) (lf 128108608430249)) (node (node (lf 6375858207) (lf 3195245) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 9150593986187843240088) (lf 17114718439)) (node (node (lf 100617059377319) (lf 16643981319) (lf 100617059377319) (lf 100617059377319)) (lf 1859781) (lf 53332690001951) (lf 13946306041454304903226))) (node (node (node (lf 1187857) (lf 3227927) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 117659958689846) (lf 11745452199) (lf 11745452199)) (lf 15772377291) (lf 128108474179749)) (node (node (lf 119307280507029) (lf 3375433) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524279136309) (lf 139653278580836) (lf 66524279136309) (lf 66524279136309)) (lf 117112149942421) (lf 130307900334251)) (node (node (lf 2214830105) (lf 3539321) (lf 2214830105) (lf 2214830105)) (lf 103916399665325) (lf 990912328639266970) (lf 17248936169)) (node (node (lf 89462576903014139050622984) (lf 14228267092) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15369576645) (lf 123710025162911) (lf 8523735135))) (node (node (node (lf 46732801122323) (lf 3227943) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 128655343566906) (lf 12282405043) (lf 12282405043)) (lf 15906611405) (lf 131407277777095)) (node (node (lf 102815008792731) (lf 3359063) (lf 102815008792731) (lf 102815008792731)) (lf 66524279021593) (lf 1540282755446259734) (lf 13429720636300764741676)) (node (node (lf 55528088969251) (lf 139269) (lf 55528088969251) (lf 55528088969251)) (lf 8523341883) (lf 68725718556701) (lf 1153052362329948336)) (node (node (lf 6789194545579406164104) (lf 16912621692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13893181639) (lf 1843297) (lf 141304359002337))))) (node (node (node (node (node (lf 73733) (lf 141304224751841) (lf 73733) (lf 73733)) (node (lf 8560118009301034107016) (lf 100065759117336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023060679) (lf 1585320401457348688)) (node (node (lf 83417800140907063963435012) (lf 3457321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 117661166649416) (lf 33538661720085) (lf 33538661720085)) (lf 6376005711) (lf 131407143297191)) (node (node (lf 119857371906203) (lf 3539287) (lf 119857371906203) (lf 119857371906203)) (lf 136901614297257) (lf 999917878962176198) (lf 15906726061)) (node (node (lf 55528357437477) (lf 12214255621) (lf 55528357437477) (lf 55528357437477)) (lf 8523341855) (lf 139103322218715) (lf 1728691))) (node (node (node (lf 109962438246537) (lf 3514795) (lf 109962438246537) (lf 109962438246537)) (node (lf 4094042157) (lf 109962437656616) (lf 4094042157) (lf 4094042157)) (lf 12101532530700077006856) (lf 141302345474209)) (node (node (lf 30238650327059) (lf 3424567) (lf 30238650327059) (lf 30238650327059)) (node (lf 828761849185206420) (lf 138552693194836) (lf 828761849185206420) (lf 828761849185206420)) (lf 1712209) (lf 66527500509225)) (node (node (lf 12684861589) (lf 3457381) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 136904298930389) (lf 61030076833871)) (node (node (lf 30239724216359) (lf 12080021511) (lf 30239724216359) (lf 30239724216359)) (lf 4228358177) (lf 9298167940976811344028) (lf 1153058409375531192))) (node (node (node (lf 385055) (lf 3244303) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 119858847760436) (lf 1433647) (lf 1433647)) (lf 8560262142083443769480) (lf 57731139018789)) (node (node (lf 18143619768341) (lf 3178821) (lf 18143619768341) (lf 18143619768341)) (node (lf 100617327796375) (lf 139652607492186) (lf 100617327796375) (lf 100617327796375)) (lf 14698602707) (lf 136904835899561)) (node (node (lf 10671579287) (lf 3285391) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 122610379350227) (lf 140203773485287)) (node (node (lf 126455515512999) (lf 11274616849) (lf 126455515512999) (lf 126455515512999)) (lf 1859787) (lf 52232909938719) (lf 1711436585126035516))) (node (node (node (lf 1187977) (lf 3473689) (lf 1187977) (lf 1187977)) (node (lf 16040583343) (lf 128655075131446) (lf 16040583343) (lf 16040583343)) (lf 6241755205) (lf 1062975421309026468)) (node (node (lf 119309428072601) (lf 3539273) (lf 119309428072601) (lf 119309428072601)) (node (lf 66524279136297) (lf 136355146301546) (lf 66524279136297) (lf 66524279136297)) (lf 8117540287063797563540) (lf 1071986469458690250)) (node (node (lf 123705863954589) (lf 3391869) (lf 123705863954589) (lf 123705863954589)) (lf 139100905971885) (lf 68725987057755) (lf 17248919785)) (node (node (lf 97318121824421) (lf 15033171985) (lf 97318121824421) (lf 97318121824421)) (lf 125907840344261) (lf 122610245099679) (lf 141304358887647)))) (node (node (node (node (lf 73735) (lf 3162371) (lf 73735) (lf 73735)) (node (lf 10994736881380318609451) (lf 117657945423896) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127008023109831) (lf 1585320401457250336)) (node (node (lf 117108525703317) (lf 3178801) (lf 117108525703317) (lf 117108525703317)) (node (lf 11363464596172608667668) (lf 126457259802696) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449862223) (lf 1071984270166769830)) (node (node (lf 6241394717) (lf 3211615) (lf 6241394717) (lf 6241394717)) (lf 136901614280857) (lf 999917328870719638) (lf 139104127639757)) (node (node (lf 99517413531813) (lf 14362001413) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309471) (lf 121510733455517) (lf 206716307046456))) (node (node (node (lf 630813) (lf 3211529) (lf 630813) (lf 630813)) (node (lf 7315365933) (lf 123156577386536) (lf 7315365933) (lf 7315365933)) (lf 128107668906183) (lf 9445746397716005191840)) (node (node (lf 84022336846697872777953286) (lf 3391803) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 125358687682646) (lf 34638307581975) (lf 34638307581975)) (lf 12396576851988690042896) (lf 128108608659657)) (node (node (lf 1302559) (lf 3408231) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 136903762026649) (lf 13503584176538450182190)) (node (node (lf 56628003266595) (lf 14227767303) (lf 56628003266595) (lf 56628003266595)) (lf 1441185969646010416) (lf 1826911) (lf 1024059))) (node (node (node (lf 1302673) (lf 3522835) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 128654940913716) (lf 4228243495) (lf 4228243495)) (lf 129206509478091) (lf 1603338648727093284)) (node (node (lf 10330320810210796666888) (lf 3293509) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 828762948696850582) (lf 136354475212896) (lf 828762948696850582) (lf 828762948696850582)) (lf 51132995510293) (lf 15638012073)) (node (node (lf 14966579351) (lf 3252619) (lf 14966579351) (lf 14966579351)) (lf 4094074909) (lf 121510733439131) (lf 140203773452495)) (node (node (lf 1384489) (lf 12214255633) (lf 1384489) (lf 1384489)) (lf 55530505183301) (lf 105785658223678075989245982) (lf 139104127525053))) (node (node (node (lf 1543675923) (lf 3277083) (lf 1543675923) (lf 1543675923)) (node (lf 3288703017) (lf 109963645616186) (lf 3288703017) (lf 3288703017)) (lf 14832738507) (lf 61029808136231)) (node (node (lf 7969822186296669536392) (lf 3342673) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8120639541) (lf 139654620758136) (lf 8120639541) (lf 8120639541)) (lf 990910679573102740) (lf 1071985919098699946)) (node (node (lf 1008894837821505680) (lf 3506557) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1135011022429913244) (lf 51133398294557) (lf 17248886993)) (node (node (lf 101716705222823) (lf 15435874321) (lf 101716705222823) (lf 101716705222823)) (lf 1630279) (lf 140202699579551) (lf 140754603065566)))) (node (node (node (node (lf 1122313) (lf 3227907) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 126454038577176) (lf 129205167055019) (lf 129205167055019)) (lf 40136939708425) (lf 141302345490653)) (node (node (lf 116558702772373) (lf 3375413) (lf 116558702772373) (lf 116558702772373)) (node (lf 103915996995749) (lf 139651399532616) (lf 103915996995749) (lf 103915996995749)) (lf 16040730831) (lf 57731273498697)) (node (node (lf 85837127663781805736280084) (lf 3375457) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116994424628740248) (lf 119311441764505) (lf 15906676909)) (node (node (lf 98967590600869) (lf 15435874309) (lf 98967590600869) (lf 98967590600869)) (lf 140200551833775) (lf 139103322218709) (lf 141303956185305))) (node (node (node (lf 1679505) (lf 3178765) (lf 1679505) (lf 1679505)) (node (lf 15906218155) (lf 136350717116456) (lf 15906218155) (lf 15906218155)) (lf 128107132035269) (lf 15504023779)) (node (node (lf 118208171548823) (lf 3350935) (lf 118208171548823) (lf 118208171548823)) (node (lf 1396146674501730326) (lf 138552827412566) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 15101206735) (lf 15638257833)) (node (node (lf 2080595991) (lf 3539303) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 136903761928345) (lf 17114718443)) (node (node (lf 88859811084653856798556166) (lf 15301640199) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1630405) (lf 53332690034719) (lf 876635))) (node (node (node (lf 1695903) (lf 3277077) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 102266795671606) (lf 11879702695) (lf 11879702695)) (lf 14698537163) (lf 128108474425541)) (node (node (lf 10330428900450345582600) (lf 3227975) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3825655861) (lf 128658162139236) (lf 3825655861) (lf 3825655861)) (lf 1531274456545656852) (lf 7449976939)) (node (node (lf 2214846489) (lf 3449251) (lf 2214846489) (lf 2214846489)) (lf 68723570810925) (lf 999920078253867210) (lf 17248936173)) (node (node (lf 26940786663433) (lf 13422362641) (lf 26940786663433) (lf 26940786663433)) (lf 11953940561512800755716) (lf 123710025195679) (lf 139104060407996))) (node (node (node (lf 29138736029715) (lf 3227941) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702697) (lf 123157785346106) (lf 11879702697) (lf 11879702697)) (lf 15906513101) (lf 1612345848116068390)) (node (node (lf 10404224882845128286226) (lf 3473749) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825541145) (lf 1540282755446259734) (lf 59930565189677)) (node (node (lf 1306066984232058915) (lf 3441023) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 4228341815) (lf 68725987057741) (lf 1153052362330144976)) (node (node (lf 101716705222821) (lf 16643981329) (lf 101716705222821) (lf 101716705222821)) (lf 56630687948871) (lf 9371954918371161129118) (lf 140203706269886)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (lf 57729796874249) (lf 123709890961617)) (node (node (lf 47830433718291) (lf 3506485) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916265447573) (lf 125358553464916) (lf 103916265447573) (lf 103916265447573)) (lf 14966972615) (lf 57731273269289)) (node (node (lf 14832345243) (lf 3514795) (lf 14832345243) (lf 14832345243)) (lf 105016045559987) (lf 136903762043081) (lf 139104127590573)) (node (node (lf 1026919682631073957) (lf 17046683653) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019321196298398) (lf 139103053717709) (lf 140754200363192))) (node (node (node (lf 112161730035856) (lf 3293453) (lf 112161730035856) (lf 112161730035856)) (node (lf 12684992677) (lf 102266661453876) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769540) (lf 1892579)) (node (node (lf 117658348617879) (lf 3473729) (lf 117658348617879) (lf 117658348617879)) (node (lf 105015777091751) (lf 126458467762266) (lf 105015777091751) (lf 105015777091751)) (lf 8265082710607389065360) (lf 16712016101)) (node (node (lf 10805829787) (lf 3309933) (lf 10805829787) (lf 10805829787)) (lf 4094124085) (lf 9150593986187843141784) (lf 16040911055)) (node (node (lf 127005338443943) (lf 16912449543) (lf 127005338443943) (lf 127005338443943)) (lf 1663175) (lf 69825498701903) (lf 2072701))) (node (node (node (lf 139273) (lf 3277079) (lf 139273) (lf 139273)) (node (lf 12819226795) (lf 119858981978166) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 130307497435301)) (node (node (lf 101715631349911) (lf 3408201) (lf 101715631349911) (lf 101715631349911)) (node (lf 3825655849) (lf 128658296356966) (lf 3825655849) (lf 3825655849)) (lf 121510599237829) (lf 130307900137643)) (node (node (lf 53328528777241) (lf 3187075) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665309) (lf 999919527894007962) (lf 16040927441)) (node (node (lf 89464347826477860678582308) (lf 14362001425) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14295867589) (lf 140202833862863) (lf 8523735103))) (node (node (node (lf 29139004497941) (lf 3309863) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 136351925076026) (lf 12550840499) (lf 12550840499)) (lf 8707854109071898132676) (lf 131407277777063)) (node (node (lf 120407194837147) (lf 3408215) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974313) (lf 1540282755446259734) (lf 13429788191944845393964)) (node (node (lf 29140078338083) (lf 1187845) (lf 29140078338083) (lf 29140078338083)) (lf 4228309039) (lf 105181121531399715726917660) (lf 1153052362061512880)) (node (node (lf 8560118009301034123428) (lf 17046683665) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14430052551) (lf 53332690051153) (lf 17249067257))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26425d0cba108452f6e0c981fe97b325d44b94bd78ce22f565c6895097a70034005864f17a32d943c94bcf8bca143a5e6c3f30ce12f2e4718bc9929a25625e3c801100e267c5e2c7a913392f0e4c487af133925f64b9897b905606ee4a88790800325f4000897b009a06ec423887d929e21f25e0c6bf0f3d2efe38987d2977b002c004828c9777101c5d14b9f973e221a5dcc3e908912ede4ad8bb588462ece41388e497631c243e94baf900a1e725d6c3f709ea123c3384bab9202255c4bb4ba9880e1a325d3c84711af253c46b45c38b860fdc27a4ba587de19c25d1c4c10a26142a5d0c8e3173f20944ac8792973b20ac4a8879297371cf43bf4b998f262d8e5b18898972700340038b92972f09f418182ce972b202c3ce4b93884612142134b9186960a225c7c2d903560a3433b8897171b25d44964b8b88f200fa5c4c3d10c9d2e1e40085350f412dee2378b7a970b130428a850897071994331847b0e2e00fa5bec4a116f92e063a884a100b52dfe39a86ee96fb099c02d4b738ffe1fba5b5c471046e00fa227c44f159a1eac3d88ad115a62dac5898b7d16e62dac2278acd0f622b4c3d58ad10f6e2aec4f4836506c600fc5bf855b089a2dd43fb4b7f889e2b343d58ad116fa2dcc3d88ad306461fec3fa4b7d889e2b343d58ad10f622b4c4f487b715762dcc5a6839316a92dce2278acd0f622b4c5b989e90f6e2aec3a28b4c96e72dac2278acd0f622b4c3d58ad10f6e2aec4f48b730fd22dd424e855b06461f525bdc4710fa12de63c383270ab12dce2278acd0f622b4c3d58b7115a12dae2278acd0f622b4c3d58ad10f6e2aec4f485910b2600fc1b18b6b16ea2de45b987f296f32d342a58b7784220cda5bac3950726016a5b9c44f159a1eac56887b10ff62b4a5b5cb6b0f0e113c56687b715761eac56887b115a617a422b855f065a2dc63fd87f296d7113c56687ab15a21edc55d859113d2164c01f83630f622b4c5b58333046e2ce25b7c4d116db0fbc1e583c896d7113c56687b7157627a43d88ad3072a0e4c02d8b4d0f562b443d88ad316d31fec5b3c7430fdd2d964918b6392d2254a5b0c0ad01562d5a5afc2b30ce62d764548b5b929a24ca5abc1b103662c1e5838004969f01d426946db82f2199a227c6db089e2b4a596c3950bde1fda36dc6db0f662cb2371c0750519113e5a78ad1089e1b6c371821713d22d5c1ca805b09362d663fd87ee96af113c36d8b4f15a21b8c5aac7fb0fe12d3e36d87ad165b117455d46db8db61e0c2658abb0f5a2b445968b4e96a720944934b51814a0ad25a5c3d109a12cee0d582b2966313e42698b2f967623f2596c6db09962cba36dc44f042e08544f486db165a2b4c3d487b315a22aec081810100b61904588803f0dce16442518556965b1b6c2278217042a27a45988ad10f5a2aec0818101169a2cb4320803f0aae2d1623e86e696631b6c227832f16891b6e36d855f15761eb4568870316621b6c2af8abb0f662b4c3d68b3915a12cbe55d87b30e6e2b4a36ec6dd0f111b6e598844f042e08545978abb0f661eb45698ad116961b6c5a7c7030dcd1b6e36d87e70fa52d2e3c286dd0fa61fac19a4b2f93d215745a68ad30f522b445978593007d2cc6227821713d20ca45988ad316962b443d68abb0996157c5a6c5eb0bd2016a5a5cb3115a6113c1908b449693208444c828a968f18f43c44b458ff62d0e39b87f0967f134459dc82b11e12c86002818b16412cc62278329042a27a43d487b315a22aec1b2803f165f1644594c4cb0ab9113e4f48b29165e1e0c3c28339089e2cc456987a90f662b4455d836506c61574599c591007d2cc62278b29165e1e1419c833b0f0627a41ca8393165a016c3758b4115a21eb455d85e90abd113e5948b2f0f0a0ce419d89e916622b4c1ca839300b6113c22d8b32965f2ca44f48b2f15a62d0c59686ef167e2cec19b4b3f93d22cbc5698b43165a2cfc3774b43965e2b4c59489e9072a0cdc19d8787167e1bb45a08ad10f5a2aec2f5855e96830d945884b3f93d211742298b3395761eb4568836506c600fa597cb2913d21ea43d98ad1157611745974b318f522b441b28b32965f1bb458883650b260ce43c3855c965327a4597811d1652040c3208b37165a2b4c3d48b3315a22c445984b378dd21bbc1218471007d2ca6597811d13d22aec59b87ad16512ce63fd87d2965f19045978b39020e047c55d87ad15a22cf638187d696732aec3d68ad10f662b4c32089e901fa2c4459c4b2f93d2040c0808b2508ba2c443778ad10f522cba59dc9e908ba116455d805b0f660e4c5694b3795761eb45688b3113d204741b1803f08de2cda59cc7370dd12cde55d87ad15a21ecc5698b358ff61f42599c9e90f521ecc5688abb06c6115401f4b318c821bb2597cad3165b1d343a5805a908b2114595c031102b205441c4b2996222b42593c80f00092c96320845d0dd92c8e0028b218062203c4af8836963f0acc58ec951163725d44514b15962a210a58cc71b007d2c5e38c803e962b257c4754b138ff61f52588c7110e1e00fa587c45b0bd2155a586c78515f52c2e20385069613115c1e44b07809a204c4b08844960b21140264b03904625aa580c3bd07721b9a57fc0b90a152bf62038afb83821a3257cc09109d52bde17c8a2295eb0b8c1778a3c95e7046c082804f007d) (q (ReplayFast.packedGroup 6 0x33866708a8b0a362a1a670c51f0a622ab266fc7410efd337639e89f099b700d401b806d0e421e0266cca970d4a2b7266bc71313d9335631b866499a70bc400c80d699a32ae428a8aa8999f333c54786a51465333e34b8699144d3336263855f0aae164c0824b338b262cca665c4050d11332625e8634983f145c60f4cc78d6a1a2a662c2ef0f21330e5b2878c99830b8c3c84cbf92a61e3265ecc4f0f19238e4a688e2997725643c64cb98e7e1a2265bc6b70d1532d664a8c22996716c43054cb18e7a1a2a657cbe712a5325647c8c358f1e209c4ad4c0b847e00fa48ac0011302266c60582d5192a1e7c48a87a09817266c0008981192a002c0048c35122a32b44c2828d113220843d0888306120c444c38c0b130532b618787a0986b0034005800919562614146889f104e1e7447c8c3499570c3c3cf4c358a5e30d264ac99b0ffe32525dacbb50ce132a65f384d6994f068416749158a5e24544c64ca59056323647e84f498f3264c33b4c498e6e2dca605c00b000e1a4c6054c478d961e8a61fc97512412eae5d584f49203255c4804c3d965e13d260ac97511f9245661188f7104a249c48a4c0b989207825e3c23f054d264e5c68920922b1a4c35f8992800300044cd82fb1229264e6498994922b245405289870002266c04d800b0012302c3c88c15133e03144bf8009000e254c4ad8821104e23cc4348c2301ae26340b18993178e311c1cc8391072e267402d89890ffa177c3dc87ef0e96266260ac00b00121ed43d487b30f6226244ce89911332302c006800b06c21e444a9882111e6248c611898d0b1a1f5c37887090ca22652604c1930d86198a5efc71b06ce1f4a58bc36906ce2c5a5eec3f50ce12f1e13e897f059a0b4c17f81a11306008c60a86a70d461a4c4c589950a4a12f45dc4bc38c721e2248ac00113360bec4c780011336026c48a4b938b1a1f5a48ac791001a0024003895312b6208441388f310d2135406b8bdd1319239600580091811221e0c986c30c721c04331484d922a207e026881f1099000604d8c79014a028c4c38887130a0bb44c38887130a23940058009000e0a340008899113e2084413886311f2035c611898d0a4e2f7a443c8e5191a2e5c0d08009000e30fc4c98887104a219c6504887910e238c61e48e5801600240038bc3130a0bb414688991042218c06b8163178d00064c3800102c6264c0aa8c73130a00340058009000e1e843ce8c57060e1a4c4c589831726079444188891042209c44c88f311ca0a3c2138351094e267431a85610b2e135c4c64b938d26002c00483ab051e227435f8825132a249c6494001800e002406b8867104a238c4438987001a002c3d0879d18ae0c1c349898b13062e4c21181e103ca09b41fa8000993f1e143744c798136263c64f8c79193e0b844c382ed130a1ffc13e899f0f6213244cc8ca38c821e2264fcc9f1326146c612899f0f662644635c4c718d532860b180d6978f2f1c4c94c9f801a0024003816301ae218c4328821104623cc48d84d5131a130428a8b850a1616bc3058561076e139263cc2d518f131de63b84d6923323cc4b48918993b0c0c3d14c9b8e2a00fa64cc95d03c2222e414888a992f1c043bd488592ae22125e2c6cd0f452f0e6198bc5133e0e443fc8bc2992b267c5e2c8051789324e006800b0c9d32461f48660991f1c543c04b198e322c62581cb031135323616a800d000e0bb417b898513062e5c0e0879f132e1a4c368898b191a0fd45dacbb51269323634981a103821b444cb898b19170fd433b4c4183821a2a61ec00d0016001c5cb830303421e7c3498c4103c230f44c54c8985020e4419a4c8798ca220a642c5ed19071d3c3f74c81880e1a2263fc0d718fb21a4413895b0f212ffe3f88bff0fe531ee131805a98f30bdc634898298ef23d43088c759046246a639c3030f4131c663788ba9883002c00386930da23102637c969113131b634d879298d717442844c698d9a1e7a633c8df18cb25a44914c6396362202630c0d718bf256c62ec91f10d1316e5c6891698b331343c74c578d961e7262ac7250cf5314e1f284e498a3228c4ba88b8989f208c4aa486d92be21b2626c95512ae22f2625c151074531260d586b3132d311e3d787a913120e444cf4c4586c20cd2621c281059931060f08982987f00340058009000e2e5c18187a10f3e149c2988693131a262c26a88f31042220c46f81e1187b108c4c183f50382265a61dc743096e1df261cc5df16d130de35f879c986b13544c64c3384fa0c0c1664c31904a221a617c71f007d30b639e87f0985725a44b34c298a2a1e8a613c5150f41309628d85db09921422611c00d00121352610c6b30f39307e260850a983b147c3ce4c1b9636225a60cc6cd17c9305e26085110bb6142260ac00b000e304e5cf81e097932f244434bd38d2a2f4a608c3610fa5303e159897b92f6228a602c4c3180930365fe828898172614604c28d17fb2ff444c4c0788ba157a602c5830ab1300e41488a098031cf43f74bff8bde1d1402d4bfd9042254c3c84bfb8f262fe64a9896911320a325fbc27d05fe0b3a5fac82711f12fce26a8bf1924e253447b4bef851a2fb647c8beb923e227a5f4c8df17cf25a44794be5861a1e8a5f1cb5311392f8628d8b9497bb2f745efc16313252f7626085110a12176c2e8899f0f66) (ReplayFast.packedGroup 6 0x27f46ad881981ca357a33fc647139235644fc8189139a248c47989f513c219fc28b8d7713ba1bc4379864913fa13442b08d550fad19fe4fa8d2b02f2191c4e481891ab227846b188190066025c33f4d718aea134a68ec5610fad19fe4918d590c8e27240bc818913c2358c40c89dd139a23cc33f8d1d13d119fe4fc864300da01ac0348051009e14644ec8d0d07a21bc42688561101218c46bf8d030efa140c2ed829106c21b4c1d083190cfe0b4a68ec9f5124635644fc864713921a8c0bc8189030e27846b1881913ba35cc4e282d5139a26844bf805d1a3a25544ad8823104e22f44348d7f067a35c41b0831900f202044ea8163055a00c41d883b5106e0dec0ec881101aa21640594d7f855209f418c4819938a27844e489f90d461334289851113b227a468e895512b6208c41388bd123621a440c83189afb1bc43eb481980320b544e689a112fe0174156827d02c6035c06a807500de0aa419e83b1076a04e413680b310b22174408881910a2211c045804d022612ac3084d7b835619da6b1c9f51ac634aa6bcc57313d135de290851713b234344ee4d638c8e27246ac89f90d4606244e688f302f2358c4e285210a2e27644ee83d11aee01d426a4d7780d2019c07482ab013602e41b089d113aa0b9c1bb8d758f262c7415a4d638c8e27246ac89f90d4606244e6892311e605e44fa82fd1ac614444f48d75067a0d846b889d500ea058c153879504fa25544e8882306ee22f41d84d7593ea354c1514d71867a359a6b1c0c50d4606244e6817d030e05e44ee8d63067a35cc6ae8d709ae71bd41e9864a9ae31a8c6b389e90a3227641e884d49acf0bf40b1879512aa256c4118827117a21a41da81d901ad358e01980970555356632389c90312273449188f302f235646b18d669adf15842684d6793ea35944ee852b13b21a946b34d6d8d6620143cf4d6b914635a64ba88609acf27d432586f10de627f46ab84e11aa60a9a6b2cd5309aa01d41534d638f321e6c681864b0d4a27642958d6313b9340e036806b1a05358e4fa864300d613546a9807505521ee44ea8d6186c2336a6acc647139206244e6817d030e23cc0bc89f5006635644ec852b0a6214dc4ee89e9138a0f4c6ae84d30ae627f404b8d531abf35541544d5d934225fc02e807901022c8a6accd4f13c2191c4e48189139a05e4321806b07a22774293852f13d2271400c8d5905aa1e643cd830319b62744052816301aa218441588a3056e0ad40d5838313e22e6c5004d598c8627d401b80351ab2354c3908d5b9aaa0a8a6acc9f51aa60a9c2708d2b1aaf20143e84d5586c234c26a9c27f1a6135463d887b914020e444ea4d4f8a3e14544ec83d113b9191e32389f113ea190c35b8d4d9a8634fa6a5c383057135260ae807f01a1204e4b088129a8f0584422c8450099351605284fa9a8701b40358037006a1cf45cd8d418e421dea69dc22b044a0ed2323c9f51a76191a69fc7b1140134ee3d88d3a9a7b056c1c083b29a7728043fd8d2b8f5627f233ac30d040d191e47989f50c8e19d437886f30c9227f469587d09a7320ac4a8878c9a5723cc695858d1a6f1edc4f24d3580fe0a2a695c56109a22772323c17900d6019c34986950d2e191c10389f913b20c342958537139a27744e28d258106135233ac66b124605e403580670c960f2c69589d907a2277433a89f91a4a0b540fe8d351a6e0bbc4e64d3785aa09f4153809105f6271269ac051039934be17189d09a4b27d40bc83cb1a5627641e889dd0cea27e403580670f2625444aa882b104624b448d8d2503fa068433986770e461c941fa841514022784288851713d227143f785af02c6183a692c9f502f20f2c69589d907a2277433a89f90f26256c413886912aa208c48d88bd12a220ac49688a30c8601b40358037006a34bc39187250efa28043908d250cee0fd44f085110a2e27a44e287f106ea0acc4e882ff072227344ea81631a670cfc1d84d258e4a2804393872302f234cc69a87251a4a280269ac051009e0dd41cd8d35139a0d8413f87d509c20aa269ac9d1134225fc02e8285062e0ad428b8b6113c134ce3f883911a631ee44ea4d2f8ce20fbc1fa8415082e278426085110a2e27a44e281630c1e03542d7809b0a1d34b60b180d48ceb01b403580670a2a14bc36689e1138a1dfc100820707ea1c8c0d082d5060e19d44e88933014a209445482b69a5719ac036806b00ce0144367877f0402110c103872303420fbc16a8675125a20ac4a8879313f20c1c0e64d2985de0cfc1444d2780da019c3278b890796276436784429a4b1c8c5aa4b9b80da01ac3fd8b9a9a471adc1004d218ea61df268fc8370061347616a87929a3701b403586930f0134662f289e09a2f01b403586f10f021cf4349867113e1345617a87909a2708140e089d09a2314dc4e28d0f8106134a686c6a107a2192a685c803140134265f9864a964f20445934d0787ea13d2682ccff12b5340e37887809a0301ac66d4cff97ea134a67ec82312aa1e4267dc083051533e622189d899ef0f4467ac64b17e213421b7cbe30c990db61b7803906d933ce261855899e31f543e985a11631323e25d8c8e99df07041024ced88ee11cc3304cb9881e32e2675c47d007e16743904ce98992103467386890a1e1d0439f80bb00b5339e2068ce58d12338e34687410389))) (q (q (ReplayFast.packedGroup 6 0x36e616a828a9b63013c05f4c358f0627744f0806d00d2019c02780351b6236d407580f30136030c16a830506120f041dd819713f2110433389d913da13e43508c35120936c64f0806900ce013c6d880eb1b6f03cc18080c29b6301a403380751b61358e036806b1ac536c6269829f11e203c4415809b1b6136d601980989b6720ac6d8c8fd09f136a66d4828a9b570144027836118e60e6a6a9c06d00d61cdc381877c9a4327d406583ad1b361934490882b125a3634681864300da01ac03387ff1a861dfc4f887230ce20fbc1fa89d90a5614dc22189dd138a0eec04183bd139a354c3c44d17867a0a221d6c0cb13ea345c50086cb1a4227643268921105624b41d64d4d8baa18c266dc6cb19b6276268bc0cb1a9a1b2c4ec8b891a2e27726a6c92110561b2c35989d91b4e27c2681cd4d0d96363468187f91ac9340e6c68dab1a9a14ac4ee80cb0c8601b403580671a06193449089271056209449688f709aa0f2c22183ef1a861dfc4f88daf8e4619c26d5cd4d0a6e271406586430d2636346d585af0ffe350c3cf87f313e20b541ba869913920c1c18689d1139a02941468c1b056936b60358067060e33ba6d5c6931b1a353429b89c50196190c3ff8d430f3e27c416a869913920c1c18689d1139a029414684f91b53305444b4da58f6227d26a6cd4d13b136862b086069a9b27d40658da113ba353468bc9f51a2e34fa690c9f500da01ac02980510de2366c3cb86b31a41345e29389e91b4a032c4fa806d00d61ffc3cf86b313e20fd46d3882b1242193437886f30efa27f43918b351a2e163449989e5104a16c448184f49b4f0fd43ff88fd125a13d433885af0e461fba6d2c643019627d4036806b0f321e6c681877f0c9a1c8c490882b125a1ec45008d431b2935364fa86430d261a5c6a64d9b8de6366a6d0c3d109aa23dc41289270ca22e2437986931b3736944fe48c3819627d403a88c3138a1eac4fe8d9b13ba368429b89d907a2135447b8825124e19445c486931b4b20146814da38d42330c5c44da193f227d406588c3138a366c03a87ab13fa190c6d086930d2a35366a689f09b4327743c68953104223cc49184d30c9a15846d04d9b8f5627f429780910a5a13844fc89cd13b21a846cd89531042248c3268da18de2367e59a8d3e9b3b0cf43eb4d9b85de1e4a461c8c31ac93666186879e9b2f16ec500415982b2183a66dc037006a190c390806d00d6336c3be86b30e4636565ee89f09b271eac4fa4d1380d6019c16a82e91a253646661864c918736343fd88c29b1f2d9432648c3818a230c01987d509c2025a1d6c6930d660eb44f84d8d9a7e27d267cc06d00ce1a4c3528cf89b172fc426b4d898b0e1f526c3c2fb0f21359e17d8792918703146b38d64905320a44614d6793ea00cc3dc89d506c202526b0c7530efd34c635989f0875b0fd40eac7250ce1032e4fa8179106e27e40658d67139206244e68d3104fe0a8c1b08d2a819720dc4fc80cb1042237c45d88a510c605e44fa82d50f36361c4e6830d06060c3c4e489d1138a35844ea8377056a0acc05281a103aa07440e981ab13c227c428d851f1a9e27a44ec842302c60fbc1d680d70d1a0cf403a87850551358641b89f913ea032c41088a51b0e273418789c50606274418689c90f361e6416a886302f209fc6c489e1014a362c03a8d610551362e06980d10032058c4ec853113d13586321806b1ac136264fa80cb1042229441b89f91b0e273413f830f138a0c344e4879b0f320b5443181790c8601ac28d851f13d227640b1801901ae01d46b082a89b0f1e6c3cc82d502f201ac033818913920c1c188820113a227140d082b7056602941ba838313c228043f985e51a6d359e03580670d9a081a6afc30304fa0a8a6adc06b00ce0c1c1034837819620844a98179106e27c46acc6950f1920de41b879305aa0b8c17c8d5913a120de03580670d261a8c41b89c89ab327246aac06b00ce07040fe48698e4a19ca41bc2070c8f0b543c840cb93ea191c4e48d550195204633989f08cff07441d740cb8c8e27246ad8189139a05e44fa80cb138a024433f40cb8c8e27240c489cd02f227d4065867f9aa60aa2065cd5913f219fc32389c90d46357c16a879312b6209c4348d5b02fa061c49189f5134225fc02e80751b0e027c06580d702c605744f4852513b200144078811106e00c437a881b879e192a065c647139206246af867f13ea35644fc8d5b0d460b543c9895b104e21a403a8d8712aa208c48d88bd030e00640ec80cb13b214944f48d67076634ac1ba89f512fe01743df8d890c16183c08a8463006220f440d88b10f720d6a6c4c5af0b762dc45004d8785aa034c068801913b214940b189e89abf356c6ac89f90cfe13c432389c90d4606244e681791aee271417e879312a2256c4158827114621a46af82a3055609f403a89d1014a0adc0e980d29b0b09f44e88d83814a36061bb82b49aff20243e84d7780d2019c0278091054e03a413e80c29acb34ac4fa4d638fda1df26adcd590cfe191c4e48189139a23cc0bc89f5006627746a98d5b13d2358c6b282a707a2276429980969ac727d432389c9031227346a9817900661eac4fe88191abe025c1544d5f93ea191c4e48d55831227343d58d5513f9356e4ee8d5309e205e42fe853d1ab6134c03a82a7103234aa6adcd530ae6) (ReplayFast.packedGroup 6 0x152c6c68ddd00d601b4381877d0e4637642b08de1105625cc3f2837506fa0e0c4ea89d105021e24370833a9bc31a4c48b892112a21e344fc86cb0d9a1afc4ec89c913da0f44305864f02c606244e289cd1bbf148c6564ddd9bb21c0c3ae8ddb8c821b9a6ecc70300da01ac0338dd70e461cd43c089f10f9a20144fc8dd912e620ac4a8878d0f22356434e82d505de27b44e489cd0326081a6ecc7e50f6a0dd41c189d513a20a0419a4dd780da01ac3bf87c90ef53756036806b100a374e359877e9ba31bc43254ba7974e01326e7c06d00ce101c35c851f088d37360b1860a9b97020c1464dc3835619ca6dfca010bf617443d989e49b7b1b344e448a792ae229a498c9571261349e0c4828917c62e22682c7030ea530d60418b6f9a0a1e4a323c63d0dcd184e05c80f08b5717ec01b80330b5a17442d545fb80a6013c2fd80370066184c2d685d50b55184e02780530c2617cc2a489dd13c236fc61a85af0ac2191c3c28d2713f236f45b7879104fa34ba6dec9cd13f21e142d78561198a2dbe4a889531056208447e88f316de13d2693c9dd0ac21fe441387f90f3e1e144f085610d7e27b41d68d270e8e27c459889d9085e10e41e44d278f0a014401a87f10dde0cac10c48278f0a27744f080510f36209c29b8cab06120c444ec8d11038a349c4f68d858e26198a693cb3107a227c4268868d11e20fbc6524d11806a065a413c2d513ba27844e2853b104e273413e827f13a227546dd88371b09209e16a8d11010623c447c882b104e23f444f8dbb051627441408dbc906f241448f88aa8c8f30d402780530c2617cc2a58dbf0b5e15843c4864713f218fc41b43ad8d260eb241bc63b13e227744f089ed16622764365883696630fd41e884f5165e134241bc06d00ce0f0c1de844290331fe434986990f3e27246a98311061a340c4e280831399191e4ee89e100d6019c3c585390a7a191c66287910f1a273416a82f905c61a4c4e489d1040e08140c981c11b85191e3c5806d00d2019c0288035006625444a9882b104223f4479892309f213d426984d101360fbc03a83cb088603a4320869313ea086c31d89ed106e193469386f103322ce440c836b062a0e4419d4613986a27744f085af0ac201b403480670c26191c59889f91b8e1e444a889531056208447e88f309ea134c26883ef00ea0f2c0758441138a27646dd808307ea0f444e889cd13e227b413e8dc98c6e1e226e3c06900ce0b5417d80f113893716349877f0f021cf43898dc393e21a544f64dbf93ba2cc44fc86470b5e15844f4806900ce346c4e280f101d60b5403a8d319a0a1e4268dc2fb02c61e443058c7598ea2552598c053009e00dc0198b310c2e17e43fc85ac96632cc43d045fb940217e42fd8cff8b0e30f63d489fc9663191c4f089dd0b5e1584034806705aa2cc430b8d1b139a34c44e280eb062201d44e4879d13ba278461e89ed03120a3467f889e987b1b1435689d913e20fd461e84d29a63346c4e6808309a623c447b882b104a23f44938dbb13a20c1c4e4879d09ea34c434983ef00da019c1fa89d90d8a11044f683cb1b6306243274d1b98e60c3c18689d1138a272405284f911fa240c415882511e224cc3ce8d1b13b21afc5a589ec9a371a4c03680670d7227c40d584d10cee0f2c1f7844096630b5432389e10b5e1584029804f006e00cc4f485f90b5a1fe43ce8d1b139a31cc187830d13a227144e480a502c613e447e882b10c2035400c8b309a371e744ee806900ce00cc1428d1b138a02640754d1b8106134c47888f31056208447e886309f202944e883071392058c6698b318d962762323c09b13ba27842d7856100d2019c68d89cd1b6227e427c8b3111fa01d4041882b138a254432380f29b6327742b085af1a36273404d89e11b6227140418b309b6301a403380331b620c246dbc09901e536c602780c29a37346c0348067009e36dc05f4d1b813637144f04c3593ba27842d7856100da01a40338053009e00dc01985470b5617ec2d287fd0c2636fc61a8d1b0136030c6d883c1077611044ec8dc3060203cc6e2c0751661370e03480671b6a03cc16a8305061227244fc86a70f26370627c8d63982a254268dc9dd0f0e346c16a806d00d2019c6b189c501d601d46da84d3195a0c2c47983c1077627e44e488210882254c4ec8db98d4e1e4a6b1c9dd0f0e346c3e985af1b72134c03a8083139a0aa46b187f1066a275416a8dc11b86274448280a506ee209c45582b49ac70b543e985af06ea1fb46b18905104e22ac6e08b5113a1370601a82ff0e2606626dcc9dd0f0e346c2d78dc111e220ac47e87f1066a27546e189cd067e36e26e0c8f1105623f42d787ed1ac536f619f89d49ac71e0c036806709f213d405283ef13a20afc34889f107ea27641dd84409a3716bc036806b00d2019c3d080f113f2271417d8d1b09a623c4479882b104223f44a98dbd0f261fb4349877e9a3701d404182a5139930d62a380370066169430985ab009e014c2fd87fd13ca1e1c4ee89e10b5e15843e78d63186a27146d88dc10f4236f44fc88fd05f620ac4a88d1b0f2537066e088fd105623c46e28d0f139937161b087bb13a937063f8833d00a236e46e089cc9b8701446e0c4f9014a274416982ff0e7a071a6dcc08309a62fb46dc4dbf809e00cc0834dbd859a27446ddc0a509f1)) (q (ReplayFast.packedGroup 6 0x278426385ab114627e428383ef0a12026c6f9858d13ba161c4f48a011c8e379c4e28e5f0f1219044fa863f1ce227c43d0879d18e61c9416a8693139a19c4041892d02c635a40684e71914627e44028df290cb255c4324e5f9cbe39ba723ca01114627e46f988051c8d39be1df855e9c8f27442d58e0d13c2131c45189f91be6142428383830f421e74206869305aa27441f7809b009e27c405e8311139206ac15a88a9129a24cc72386789be737cc45189f913c200cc01b85150a3616b26f9c9fd1be6336c70685ab13c2131c28383bf0abe0cb44118dea9be738344fe89e1098e37ca736c3b709d537ce69b87889b631a646d848e192ae2382451c9e11be6228a6bbc5131aed228e4518dec9cd71c946e14e638f6a27526f9c9e11be6228c5008e0d13a2131c2d58e6b0a1e026c73182e31abd22b646288ac9cd7228c20689f107de38342c689dd1402014402985611cd61c8c3a987031cda0b8c3c8895312b225a44a688f3126619c42688695079627b431c86609cdb27c41f7869317ad39ae4f883ef1c1a375c349878d12b225344998e6b0f9239243384e6b8f6227d4734c6411ccf11743734df393c2228c6c68e0d098e16ac02786411cba1e22451ce0d098e16ac0278e670ff6371472987f30fde27c41ba87230f1a25644a8894d12ea24cc451867107de143c6f98391058a33341e387889be7026c6f989d09ccf27f46fb85ab13fa16a63f787af0b522752732c9c501722742372c6e50675398e1c189d0904716ac41187f29cc3013c01981049cbf013c019828102093976140845d1999396e20680bd0a1d396613e87889caf058c3084e5583120a32729c7fb180139461fa8e4f89ea19c470ecb5b12053856036806707b611225cecb9d1259383670a89e51c1a1ecc70e8a009c1b385470689e49c9b0f0c725c2830f113926036806b0e461c943be870313e93416036806b00a2014c6eb8d050f01391e036806b0e461df46ea870313e21c944fa4e4581d62712721c06d00d61bc4379877b0e6a27d2720c1ab0032078271fc27f178538f6356868a9c77200c3194bb98d8a2ee2706c7fb1c1938e60c989cc977301b40338bb89c6f1e3471accaf09a138ce3608c909c631c4c036806b100a38be35f87809c5b13042834e2b8c6e064c35886649c5323e45f5cbeb0515325664a84d09c4f02941708dbb0706389641b82b4977f0d845df4e23867a1f4a710c2b516c20aca70fc2e30f25211e423804c9c3b354c3db89f49b2b1c8c39e8d949c37029470cc3f509f52f5e5eb878c9c2f1aac3304e1593ca384e3d689fc9c2316c46dd4e0f8e262ce26e2c06d00d63712706c7b31401382e391877c9c0f058c3058c750f29344e17e8d131391380e349869b173627c26fdc3771be70b8c15a4d5f92f60ad248ec91f123916a601b80331abe200c2d44d7789822c2a6afc80313fa208c2d58037006616b42618d5f0f120cb42af845d1b25357e4fe8d378c82364a62dc44113b1208e2d587fb104627f24b3c7370fed20ae3c3845d164a0cc42af467d87c6198433e83c8904737dc3fb482180d2019c187852f1bdd1b760b18dbb0bef380c30545ab9be627f42fb8d370b5615840298051009e00d436e86170fd61f9c3ff85f313f2130c2a4854b10462744171879112a620844b3882b0f5e275413f833b0f12190410d482b93fa00d401989cd06e60d443e387ab0f5e1bc44fa89d50dce1e1419a48238b5e37cc2fb86dd0ffe27e42b0861713d234dc68d89c5009e014c2f9854b0b56130c3f387eb104627f401a80330602357a411c9fd13c2346c4e280350066208c4a8882b11fa316c6afc3731912336e3d789d498b709f41668965813613e2411c06d00d600dc01a8dff0f2233143bd82f9139a272413e8d770f12064c32087208dbb37cc4fe85f71a6e27842d585af0ac201b4035803500661b744e88e0713f2316c34986bf0d9a27b44e48e0b1bf625944b5882b104624b44928cdb0e6e1fc43be83910de20dc4412864d139a05e46af4e0b8b5637cc4fe833d06a227341818c7304fa13841524c5b80da01ac3ce879f0efe14bc2958527060e1c8c39e89c513b227a44e489f102c60fd434f860b18b619c2703c9fd1bee381a704c69b0f19381e036806b0efe37fc4a9882112ce37ec1a289d51c030e443f846dd8ac216ac69b89e10bee37cc4fe806d00d638044fc8e050efe1df46ff89531042259c6fd833d06a20d143d587ad139a27544fa89e504fe130c2a586dd067138166fb89fc9c0327f46fb8e009c07305448b4e0180da01ac3bf86930d661b3436589f1139227640d582df07ea1fc433b83750dc137fe349878c9bfb06ac15b4dfb80da01ac3e387ab0de237e64fa87370ef937de39b8d929beb1a4c3c94df39a6e16ac029804f0b1a165c2f94df184fe0cd26f7c09101e537b64fe8deb8f5228026f4c34513a934de69b85f7940217dc61e4de780d2019c05c8de5861203c22fbc5ab00a6013c2c685970bed378e1ba87f09b5f0fbc6d74de180ea25ca6eec8a3125a0acc33983750e461fc26dfc8851235307e05c8c1e9a6f00cc01b85db0bca16a43fd8d531a6e27d261fc31501220c624b9c3cb09d520960c4864c8dc324cc41288a9056517ee61f88a28b5700dc01985fb0b56176c2f285a48b5716ac2fd89dd0b5e00dc0198a011b7e27a42d284c70a92) (ReplayFast.packedGroup 6 0x1b341b584f1058e1f54028804f1b560e6c3cd850304fa071c16749238de21ffc39e875513e21e7c3ce82d50a46147c6a780cb138a276434b86511246249c4b4894d1106227414489cd061a0c0c4e48e4113a139363ff84f1058e1f5419e8b350de238c44f68d5306c2273472687550f3e1e7416a85150a46353c06589dd138a1944041892b18060a2a726ce3113da01b403587ff0fe21dfc1c886930d9a27444e482d71ce9338602d8b750bde1fca4a1c7fb166a1d543cf82d50f3a1d6c378833d11421a5c1e88d270c9624844938975129a22741458289010605e45018025060e080450381a11bb9228659a833d0e8a33845058b19010604741458e5f11422a24462856311f6134a26cc7430e8a250c26c8e4d166a2c5c73987550f3a145458c836514e61cdc3dc8ab29ceb06246cb88249ce72ad402d84c109da17bc1db87f31ce305342874e4d8e6e39c24aace4d0a1d136639b895509b239c65518b3516320d94730c7b914e1397e5a68e5d8ab20f142ad44d989b22cd458b84c309da0ee458c8dd7823a157226cc7230e7a1cdc59a8b1709b213bc6eb8adf16320d946ecc7b914f5375e6ec85270a562c641b28dd715821ee453a4dd79b4e0fd434b8e4f0b621edc56644d98e461cf439b8b350eaa1bc419e894307962c641b284d91326375c3ce8dd995ce1edc561484392be210a6ebcbaf1b4e14ac3db8ae69b4f1edc54844d987960a14570879d0f3e14ac26c82d5077a1e2414183071466333c0c4864b1b2f2f8c144499387ea1a5c4c94baf958614ac54449938ce2264c3254b17824e2c624aac73715ae2cd458c83650f7229e24a1c7fb0ffe2bb247ecb350faa23f44a18b190982049c1b484e90a2a29424a1cb17148923f658b8a428b5327c44798a01101e27f42d5873d0b5123ce4078c3c9073257c4a1480f93da16ac40789f110721a4c7298dd71402226639a8da490730eb44fc8e0d0b0e27c4163858d13ba13c403680670ac238dc41c83cb07a214f44ec86b5089120e64f882c71c1a16344ee83ad0b0e27a44fc85610f1a38dc4a9895512a20f2c1e983d112d2255c4ba88f31132246c47e84d3107216ec5d78a00907301d44ec80c513e22684036806900ce01744bf84f509f2181c30583ef013601bc242810d088603a41fd86bd05aa23544e489611072214c01880871aa3061469cc34d05112ebe2d58e52901f0b1c706858d13ba13c41d6858713d227e44f685ab134201744bf85610d2a2ebc29e80c5101e35644a9895912a225a44a6897511e624cc47e84d30ce22eb433b84fb09ea09445b0806f0b7a341602680af1092251c42f480f875a27e44f68695101e323669c88fc901f0b1c1f78e0d0b1a0eb427885870ac216ac4fc89e9175e14e429e89ed0d2a2774036806b00ce356471b895312b20f2c1e98969129a110c49188f31266134c4078a010ff6354c36789f50196272432686f10efa1c8c33981ab13a235443f9480f93f227b46ac895512ae246c4a9896910ea0fdc06285bb09f2181c305806f02b6058420989a100ba25fc36784af139223ac476895f12c2203c421883910a600140268031010e06940c1820b02ed316e2688bf10c9d2ebe4f689dd175e280434a89a100da019c02e804f006625fc6ac8e3712b225441e583d1129a25d441589d9126623f42208bad0cee13ec0d0809b16c2132c1df89d10abe397c082839105a52ebe34a85bb1ab238dc4a883cb12ea20ac6464b3f8ff21fba1d6ce0d18b616344ee83ad13e20b1c718880513da2ebc6a98b3f103320646904baf9c1a316c2c689dd1c6227b440282c70b0e27a41d689f10ac2280468285bb0d962cc44ec4b3f9c1a316c2c689dd1c6227b416383ad13e215845d786930d9627641e88b3f1b4d362e3ff879c98b716ac62d89fc999b1b2c70a4c5b8f5228046fb8b7296ff068433b482b80da019c1f783f518b5209e3c088238e02364a1d6c3ad0b562dfc41187f91999208e1d68e0d16fe208c2a78d8b13d20b1c3598a010b763762411ce0d16fe16346c589e90d660eb431e82c709e216ac2b0878908ba157c730882b065a1f24411879d0f3e365c4134e47814a25d447e84fa96ff362c1d6863d1c1a16ac01980370b5a130c5bf87889be71cd43444b7f8c7a11742af8e6106622dfa64bc06d00d61cd464b4bb98a562ee26c5c3ad0d6601b403587351b1523d64ab88f49b17202c3bf4ccd8e8e1fba1d6c6b3075a27d45d78d2a925b0a043c443ad93ea0eb4695492592ae24921d6c2c7075a38c4451cd431b190eb635683ad13d90b1e70685ab009e278426388a313f224b42918e470a1e33343c480bd058e362c4f886b30d19362e7068df30b1a27744f088a313f224b429189c5098e33343c485ab1c8e143c02780bd04fa27340418e5d0ac239c44f680cb1b1539c66f988a31c6227e26c5c51f13b2353c34b8d8b0c9d33364f085ab114627e470684c71c8e143c496851f13b2148c4e28df30b1a277402780330ac21e1431f89f10c8202f404b863b078e27b46668d4f0d2e032c3278927129a23dc26b8083139a0c0c1b082a49c8f0f0c6f98e0d13c2131c2d58789077e157c730832d0662208c6c68703164924b645189f91be638344f084c70b56014402785090a0e24b43fc87f30f420b041cd8e470f120cb47374e479c1a27842d584c71ad30f0c283492d9c1a)))) (q (q (ReplayFast.packedGroup 6 0x325a6a9c7fb1aa536b635d8dac897f01b425f427b80d609ea0b6c06902d905c6034817082e701a40b9416f80d205ba77bc6c70f453bd60528d5e9de7058c17683b09de304ac2d6803d06e53bbe38187d29ddb116c3734eeb894612543bf4ee98ef2125c3c04ee78042111a772c4c70a0d3b8e16d8b5083d707ac2214ee1804203ca76fc6df0ab9255e144889b92ae226a76ec3e70cd13b6e0a583349db31c14383803e9daf085419948439086013276ac23704353b4e2ed87f29da319bc1594ecf84a609441594ecd80fe0d641454ecb9d4619a241fc031122620fa764c5c509e93b1e3c383349d8b159c54d4ec38ef211dc3bf4ec1814a0b6c15b883709f93afe61588fe9027204c00248cf9226233a40ac031102a224264fcc9f06653af601883d51076232e4a788ca9d77092c12482b29d7323b4464c96111913ade36885370f4d3ad601080e89d6715843054eb1814a2832757c5370f453ab639187f69d5737043c64ea9836219ca3d2c6d10a3e1e92753c4af162b2c540264ea58da21e8a751c17905113a861ee86609d3f05e40ff4e9d87fe141a74dc5e50fed3a6626387889d2f218406a4e958206054a4a6c6c70f3d24ce4a68723126619e2749c3e70cc13a4619d8333023a2cda64dc71719353a3e3eb87670fa9234e4af88d29d1b07041654e83898616343ea8cf31c4b155c121811d16f600fa1cfce251a890e761cf8055073939f634d83f50f1a358c27e4e77871e2df272fc261043539062d0859f007d369e2cd859d007d353e2da8d1a97ff16e4307848509e92fae01d803d06d52dd634a878f16bf2f5433b4923854e0a8c093809691fb11dc25f48f985be14061bb82b289b31b346cc429197d6248c3ff8bff17d61ffc742892305221d1412c87ef0bb639f4366829104b21d143ff89230fde176c5f58e851cfa353c3be86f10d262dd447c84d90a022d7c47e8a4d151e2c641b487d519e2158467b8aa091fb1ffc4918e8517d623e4148874504b20e5c3f785db1cfa353c3be870311fa299c3db8a5e91fb1ffc4918e8517d623e45ba82910e8a09643f785db1cfa2d7c6a7877d0e06369c53e88fd1449369e3ff89231d0a2fac47c8b7505221d1412c87ef0bb639f45af8d4f0efa1c0c6d388fd1bbb1eec5604da78e06390247ec2df03560a4412c87450ffe248c3f785db17d63a1473e8d4f0efa1bc434985af072e01541ba88f909b21e2c27882b31bba22a44ba894d1242245c49986771b4e23f43788b1902560fbc3498e850faa33c42b0812914862a1454e8e4d0ca605e415582a90f360c3c3c380bd0a15393620a86069b4f1edc3258bb587a22a225afc6bf157a1eec53c429192462fac02d84c9052125563dc8a3e8dc306ac5af42918ffe17bc3f78723029a2e14624839912462fac5ba837511f2140474289550a12143c29183ef076e0f0c3c48e4d16720a5c14889430f3e1a4c3668bb50fa215843704bb5942a28c417b8da68dc3397c7208e771d062ed43708a5a9d072964370c2f70dc12ed61e88019176939de50382df0dc1397e5508a8f142e28cc1e8801909a22fa42114e4d8e461bc438987550f3e0b541868da7199e390472f86e115422a3c7268a169cbf296c52c8a071c9b0f4400c864b18cf319c2114da794c62b545468a3119c31a7c370c1ab0dc219c247ccbeb12461ffc2f284c70fe61fbc3a28e8289b32fac3ff8923050a13642f284c70fe61fbc5ba874500b60e640a6895489b32fac49187ff17fe140467088f917d61ffc742892316ea136459c87131cbd14065f589230ffe1cf47298c210d661fc42f7850118f61a3a670cbeb12461ffc381873716721fc45ba8e7691f32fac3ff892311f214546708e4c91f32fac3ff8e85124623e43788b3919c2136247ccbeb0ffe248c47c8ce199c233d63a2892787261fc247cc7ff1d0a393426c89270a461f5436685610f3e0b5447c4beb8bda2da247cce8b19ea369c1e8869709a229ec50b88f901060cfc5f54e8b94e23a263dd8a9a99eb33d41e88da79b4e2a22739c2770e8a1dfa493ce4d0a2a1ffc74284d916721c0c37887d50ac2249c39e8e530d661fc4280879f0d1e098c15f81c4924f333c4934e4d8ffe3a1426c8b390e261c0c37887d50ac2248c3ce86930d9a1d543f785e519e239cc493ce411c9a06243268927129a23dc19f8e8794e22d2c5374e7394f20cfc7394e858a3e315a26cce770e8a1d0c49187ff09b2179426387f31d07016c740c149029a157c612c3bf0a1d136626c812b0ffe248c73b87430e8a3a0401e805b0bde1fcc0a68c25170a1692740c4d902560a141b54e7f831239ee1e88c5a92871afc33444d98ffe248c73b84f1166a1c4c3aa879f0f3a0b54291851b09b2179426387f30ab20524450c11d020913663c587bf09b21cdc4508e5f0e7a0cf41e88943157e2b2c50b8563010638a42684e7792461ffc3f787f10bb617b42f78e770f3e1e74291851f1cf60c1c1cd82591cfb1de43bf8719097d39ee1428e79062539de3ff89230fe21fbc2f685ef0bb6179434986bf0d961b346a78e771cf30e5c02d4e77867a0e6c12c877d0de21c0c739ce4d1cbf2b5c3db8abc9c9b39041758e749c8328b43db8a349b57130428a84e89a9f1da425f84750fa1248e3ff84f1006600d4035806d058e38c46a98b350faa27b419e8e4d12461fbc3f88dd50efe) (q (ReplayFast.packedGroup 6 0x3d9e7b38ffb8f6a29526d0c7d1094e36827fcc7d50fa61c7c5994ff790862c147d88d3109a20f4c68f807b10253fd61e884229fe71ad46404ff187a238da7f7c5bb09f13fa631b863915961c945664f679ece3f9e3da8af09fc73ec46874cd3913e31745fa889d11c6020c00c83d11696334c30284269f7318e43314f679f723d743da87b914762bac7b38a1f05e2020c7f1889f17ea343c2b08f629fc70a2c146833d03122ec456e4f678f6a1ee45758a3b1fc62bbc1758a01067e03144ff89c1133e3f9c20985371ece2b947f48add0312257c34c88d9113a227c3788b5318622fd43e8864f0ac22ccc1e9821f09a6021403e8d1f10762c9c7f6c831034a3fae00e81e09fd32ec438486390d8a1f44331823f16653f9e5008a971a4e2b745d887090fa22ccc7f2c23516493f8e3da87b915d628ec179879112a631bc4af8d2915ba05e438486390cc61f4433386930ac20f2c71b4fe192821bfa7efc33f1f853f764af8adc9f8f14dc7e34fdb9c52134a7ecc5231edd3f5e05c8521080e142a7eac05f00c60792126c24d04a2077a7e9c843160a347c7d883d309ad3f464238b051f62205c7e7c07d1a613f364e889c51bce27827e5c51f1ecd3f261e884d69f8f1b143ce4fc58a6e3d9a7e1c0831de631c41454fc1867e3efe0ad83b09f3715d47cd4fbd86923eee042828a9f733d7418d87b514022bc46eb8aa89f6718dc3808fb29f6f18e438686669f6b18dc7d9c6ab0cc53d5e0c486a317332e641444e258faa1f4471285589d072c443e94dd78b1a1f543e8824309863a0c6eb8127007e2dec78c855c9baf090c261858d09da11ec01f83b91bad15ae2b58f569f6315d42b88b2a9f5f238c4334bef81062fbc6874fad8ae23e527d5c6ff006225027d4c51518413e9e28a879c9f4b27bc4dc88449f4706246f04fa18d4e2a326f0cc6518de193c6f0828c9f3f02e42844f9d835206945834f9b82c2182a7ccc4a70ef9231e42188c69f2f145c2724f95895a181a7c9c1790cd13e4633286610482065a7c7c7130eed33b667684be9f1b02e41664347868e06141444c378a2a30da7c5c28b067a1f627c4cca512a13e1e09585a49f0b020c2b184d29f0712ac4224f818d7e198a7bfc6370d5a1a227bec4c507c60f227bdc6ab0d113de63c282cc9eef0bcc3c84f7592be2d8c6624f738d2619327b8c52f1edf0c243d04f6d8d661e7a7b5c9490e613da61bb8a6c9ecf1ae43ce4f6580ca01843074f638e061f424f2c9e500b53d861eb800511a13d7e184879e9ebb1ed43dd8ac69eb71bc43e84f598ae23d5e1e984d09eab291c2d88a449ea7254c7a8c7911e9f0be41778a209e9b3d3417382f314793d3651082dd1445257e19f895e9e971ed43d98a749e933d247a58abb0b8a2ab27a5c5b50b762aaa7a4cad3157216c45634f4784261baa7a2c4eb1e870edc2854f418bda17bc02d4f3f892a127c2234f3d86ee0d141d74f3b814a13f279ccf3914460bf45034f3985d20b9c5014f3794ce1bcc5314f3595a6159c5634f3395ba1a8c51d4f31993600fc1f586669e5f3b643734f2d8d821982795c05909363ca6377891304313c9e35a86889e4b1ebc3d58a7c9e471a8c7034f21893e126c1e44f1f8f5a3c763d58ac09e2f3c5c78dcaeb0de62b7278cc14b02093c5e3258adc9e2b230c4f64f138de6192a788ca3b15ca35ec53645f580aa17e22f8c5f500ae17c2787c75d0ece1b9a786c7af1e171ea45414f09898a328a783c14f017d3c1627c8f03906e0ada780c14f01853bfe31f8688804f019c0134efd9dfa288c1708a029dfb0bdc16f8a069df728440528a5e9ceb13ac09484e49cb7014c02785f292eb16ac2c5897499d31eb43d78a7499cf00ec08249758a92163c489803e92d30a9c152823f0331258e29589618d721e8a4afc2eb129f062414449478c72130c1f1893d88ba0f2248fc6c50f45244e37382370ddd24260b182f707692416119819691d3061c32648d98d3239d2466c63f19d1231631f8ce6916f132472d48af875a355a00ec05f0039006e02f801a803f017c00f401d801e007200dc00f0035007e007801e806322dc0184005916e001241ac8b710690136489804c9067244c419483d928e20f240ec9471039224e4a388d8911b251c4664879928e224a40bc94f102d21de4a7887690bb253c42e4855929e2152418c94f106121d64b0893c90e72584446485392c2214a438c95f10f121664af885882ef25a40bb486b92d22422427c969115d21064ba884080e72314039484b918a21aa08bc91f022d212648f89048f7b258c3de449191d212420bbc87502ed21064398176822f21c408b4073909e01ca026c84b009920f6424804c80632104018483b907600c240ec83d0061001640e8004902f205c0024ef585d23bd2693c6a51a4d19f631f867c99ef1a5c67b4b6180222d825abc01316ad30d617a8c34999b14ac6664d4985da352275bc3111d6d311613f8c44904b1a644124ef98ff63712472c2dd11c902c600880b084e3018c138408980120222045c00901150636005818c8167004405940af802202ba0dbc013036d06d600981b48373004c0dc43f9802a0fe21fdc01507f50f5e00683d687ab00341ea401d800e007200dc007003512c603284b0895f0194257401f800e007a043c009010d23f603688fc9bcf148c6f34c978d56) (ReplayFast.packedGroup 6 0xd5c60651a5828e02fa8d1c7590c6144c635b8c4097e70f445f99130a3430d340c5828ea33f0fd48cec5b109e9466e05d91998bce14228cbc3511819171e05185c709f109be137818703bd465634c83f507a240d28c9c0bb05a546461ac807f051d454e0e3826522a5463e2538442994f026c653518d8342080a8c5c5870fa146260b180d08f831f0471b4f5b8ac23d6c32551878b6213e28c2c3d1230715cc268509f8d76427a8c0c6a30f1945fe2ab917d89461b9a8bdc74b0bd21fda8bcc6870a1d45de3fb875d0fe531ae05c851d18d545d613181c6a2e7071c1694249849e09228b8c1750511092612483ae9a6b18e469a516f890a12c28b6cbe7169545ae0b18d1b22d3184424384aea2cf0fd4257516586ea30b28b1c3610551458623584d0a2bf2014610515d901630828adc34d0512456611283ae80e701f4039514b869e05848a541378a2e04da8abc34d0515455610b833a8cff22b44ae8cc085630b5c4b589711136229c41482890cfe0ac28a9c25d0dd1454610b86eea29f099c1d1514d84360ce2800c2d7070202b415a4185830a40027ddc34f1f75452e3c89149989a0ec28a3c793228b358c6834d3385ae0ddc6995143901236228a0c843111e09c289fc141018544f61a880830ae63f6a89dc5b9201144e662e88c09c53020c7148d0ea26f1bc47114cd38106334a89ac0d31ad60ada899c3f51d8144c60c486a5171144be3a0825d0d1544b60e28690a2571aac66a5129879e118c21051278f2244966b184faa2471634890c4c309d9447e40e88b0a23b235c1fd511b815a13e288cc5170179445e2d787f69f830dec7e0511588c2118c2685113a2220ec4087810d09a5444608a910f8222134a886c3250431442e2ea87f2a2132cac09d8b04a20f062c69c5105842e1ba2881c38305654406267828ca1ff1cd47f950fd8d46363e0c48d8f0f1d43ee0a8814b066d43e60b183b1117a313c6c34e0b83560acc45288a918ca30c44718b5b0c96078c21386730de209ac2538e0aa1ef03cc07780b702dd334e0c48cd3051943d629190f386221e82878c1ab03bd43be1a8894ea1db18c43cb862c9b53020c6d48dbaa1d703cc077814102dd43a60b18d0f1232182a873c2c30d21439604290e387a62c8a870cdbb165e343a30dc17302da186c0a187f2a1bf03a486ec14502dd0d4e37d83530f8d1c360c5864c8e171c34385803ea1b7024415250d9807600e439050d7867a0aa286ac4fb1c3b387433b50d3835602941fa869f0032351448189071862212c45681e301aa0ea415c50d18d961122867c3f7160d43361b38369007d2e2e3e987d106ce0da45c54c0b8fa61f44331812b1815432e3db8aeaa19304042ae50c78f562baa862c7ad158d430e19f88d8a183029450f50bf823e0ce25a4cb49114942f61a8828aa1770cd411a833a86ab064c331415d86aa05741da50b9856a42841c08842a16f11742ae50b586062e5c165838f017d42ce1c88332a163113c3dd8a76a15f064c386870b05460a9c093803ea15b1ebc855c44f14ed2c860c18b209be718f46f950a986060b2a853c5731a6142960a380bca147122c09e8b04a1430ad412782b6a13f07041838202a13b01dc145495786a20bb44ab4f298f0a3ca284dc6a30f1d42661f29056a12f0bcc7ab50958e6a1a2a849c3cb09c94246032805f084e275a847c6f10c9941661e59058a11b20243ea508b810634545b1cb630515422627c90879ac61e42842c08301a5401603e8816922b00240038915177a40144c0508381aa4206425890699f70bb467d507f8986160c274507d8bba176402d507b801e004c4db90798312078283bc06900da0b1c3184c2f8e3a30ba83acfd5031227aa839c3cd084141be837806900da16ac31a50718b2e1304274506f80d201b4319506d802a41ae00884faa0d300c447750258c6e4092585c5191615419e35987a2a0cb0f2c26850638ac23672830c2f702c60eca5fecbfd1ff53f760d286729eef0ee42724f6786fa40525fecbfd0f6a3d9c57888050f6a28ec5778f7712a631bc7ee87b515e21ed451d8aef1eee254c6378f671a5205e438987b915d6417e31c86670cc61d74580505d8f722baa82dc1610226182a82cc07509d9415e260851309c9415603780b0a0a7145c274505189861634274491f8a6e247a581cb030515413e26084c31e91413660a88dca0970bb47ef50498a461e8a4b0c53712c1379605c85231bc9411e19e828aa08b14ac8015033a066155a821c7010cc1410642a8088a07f199c81ec9050dd9361635586371b0940ee1be9039867e3bca81bc33d1af940d600c8422a067052c2ae50318c1e118c305502f83861a42816c11b0129408e8118790a0571a740d58b1f963e1e3a814c3b90aad409e38d87d6a04b1abc640502392b624747b250218e121f5a80fc3ef084934d6384866686930d2469a4f6786363c347b3501d89560fc4212501b8df623a280cc46d097d405e1a2901582c60ec2809c9cd00b540466e68a1e9d8b15cc7624137898213aa07cc12501e501c609b807101f1403e09e85b91609403634c864e97fb0c6c786498797fa0a2a472c8e5130d3e562bb8f94a01701bc27c50098956183a000c009000e0004069500787d219a2802c89f18ba034a801c3e909c90d1e1448347200305ec5914fff80fa134a7fec48d09e9))) (q (q (ReplayFast.packedGroup 6 0x2ecc4f4851b0a6a27848ca89c499f31b646d28797075a1cdc3aa8a010fa230f236cc8a313e21a0c6d2806d00d633e44f08d2107ea344c39187370db2393c50087810b76202c4f44d1380da01ac3bd877f0de21c0c4058cf71af227f267cc8a313e23694036806b0a3627a467c8d130ef61bc4381921913f9344e036806b0e6e1b6450092230f0133e66d2851b13d2228c4f8806d00d6014402989f51b3648644fe880505223582451c6430c7a1acc45146838d2601b403383bd0d0627c434b922d13b11a0e34986431b4a01ac033863d1a821a143418cf91392344c3cc82049a8301b40358035006e37546a0522d8786110a915c33d051d48a63c183bd09d9488e4028c3c9b4b369440287ff1bd92bce3c185af15e635a44f0521f839a08026d2d21f140230f490f8a01075a1f443818da4a43f41bc4f4879d0d260eb43c18c210d7e1b2c4f889ed13b20ef427289dd07a2487c4fe87d105221bc43aa89e10c961fbc49085af11e5487e6fc92198ae633da6fcc06d00d61bc43798df8a3b31cdc4fa507780ea035a755c5270a6233fc4ee89d907ea3aaa40ccdc113e20a444f08e31103227b2755c3d109ea192c722cc6511fd370639e8dd49a2700d426c819d23b133fe4f085db20ed20ae261878889bb0fbc6f9432980d6019c0e083050409032626e89f101921aac19446e385023c22231c06900ce0c04078432988c603243498cff2432276426e89ed0b521e344a98c6517ce0ca404d806900ce0f4426a8dc100ea273407589c5014a274413e87a90f6a2e244fe89d502f2458a231c4dd08c627c2064c4dd13e20324231c63d1b49032690c89d909ba27c467f809b10561e444a88c1512b2238c618895317ce319437189ed0b521a8457980c9065327744f68051009e014c3d987a90f6a1ec44f289fd13aa27d426184e50796192c1dc86f10aba1bb419487d68193026c4d0806900ce01744bf83d109ea134426a83ef00ea044c80580eb138a029406489d1084e118c34681a1038227248d981e08dc730f4389921909ba27c467f809b10561e444ac8c3112a631bc5f38051009e014c3308663079605e468990131b8227743718051009e014c828921e9b8301a403384d500ea020c7224d138cc605e433083cb013620ac4ec806900ce0d544e486a707c6277426a83b700ea03ac4e2801903c20684346482b80d2019c4154cffa432276426e89f109e201ac0348067009e3aac67f878d0f221a9c16a8d131392271410280f10382030a67fc051009e014c6e085c50b762bcc4f28cff13d1488606180f0a43b325c6d24eab89ba27c4355869309ba16a45798eaaa43313744f886b500da019c90b4f899f121e42849c6f10ef52bce03680690b5e16ec31689e890570b540788d1313891376036806710562bcc4a88c1509ba23cc4ec84f507de1b0422348f3982a341a26ec8f309b92bce3c6806d00ce1a4c34d921713b120ae2dd89e9009e014402985c513ca01a42d7806d19fe18b226ed21913d216ec4f6921913d235644a88c1512a62f9c63284f10fb6014c02785f90d2a2bcc4e29227212601a403391d71a0e13e441589d9013613748e55093a126193c90e8189139232941fa89d90d9e385290cd21920dd2bce4f68d5912a230544a98be70fb613c4027805313d217e491392212446424c0628d5912a6319434a8051009e014c32586f10f66279461e8035006e1f5c6798af306c240b2913c051009e014c4ee84f510560f2c1dc84d10776158c912c55713c9488e274922180a2013c02984c3243f1ecc4f2521d939a486e04884e8a433202461e5217888e48561db844886df1a940c4836f12bd484e1b0827f06653fae4a88b1b056e02ac05282b3027225645ad8c310ce60fd476790cf108605f44168fea8b9b1f842e646fd8f5630ac5f3857309a23ffc04286fd0f8d484616791750599482e15382a3024e482a907c27f054648361ae835f007d482e121803ea413207c4a552078d762f92902cb8d0ce1480e260851509c9480623e812b007d47fe13f90daa3fb47e42ce8da7163247ee1b187d2a3f31f543e88365163147de58883690fa947d625e85250c5547ce35b91f1837e1a2a40dc6f9103547be6bb8bbb23db053c05e51eb8c7a09f413f8f29077e1a2434891e98d6e0712006c00d0016194a8f3c4010d111f066378c2b17ce0bbc1a891bb1ffe1eac60687c11f761bf61168b2108d200c44a086fc923302147cd891909a547964e2805aa3c70b5c15951e1878211128efc127012947768ee82b3056a06ac0528a16a3bb2cec55851db8dde0f143c451d980d6019c100879b03f90d5e0c58356a3af01440278053098613d42d889e4a3ab01744bf8fe38106058c8d080d71fc620bc00f4d4d80da01a46a645ab8f0e15742d5855ea3a72c4c4fe51d18256047c19b51cf8a5a02528e6c3cb0c95472e29680eaa21b08d488650f985f643e267eccfd117947261198218a38f047c08351c585ba2e628e1c63d0d21470615282a9061a06628dfc5cb070e1f928dec5bb0c0d46ee1a887c696430f4c59051b982da18c28dad1b3236209348da51b789f6122c27c51b18c9a23a48d851b59f3a2c140ef8229165509360d4824d0ce546ce0c391b182fa2c8a8d7c183051946b605280d0995f32bc26a51ab860e31a25f9c08317e546a631e87492209469e3a387f086af) (ReplayFast.packedGroup 6 0x43c1e886a119af194c38180ca821f256c62e895318de2f9c4d0805d12fe276429989c5013e020c68784d5051e46bc59081891026043c417801f01ad0b0e67f868300da01a43188af313f22504378906f000a335c69b82c305aa0b8c17789d1139a0be413e89c90f12070474687ed07821a42161c9ed1df216bc3c9895312a2319458d8c1509ea0fbc8ba800500a200d48d38747238606846b48391058608648ed4d6986ea0acc4e84d378e26250257dc6b115f5335e4a08cd715e627e44f88dc519fe1a0c03680690c6216bc8378d370a5214944e289d905f6451a69bc9f119fe1a0c57989f912821bc403680690c6216bc83789dd1a6e14cc4ec8d071c8a343269bcaf313f237144a086f120de271417d879312a631943268d5301952bce4a086f100da01a434186310b5e41bc29889d915e637044f88e3113da1a5c7554d2f87761e22579c9410e0636324a0c7d10d07161c70646559882272209acb1b16a1033e1718dc705f63992002c0050c7e27c2002cd3713fa19544078005140248e432a89ed0d0627e434a9237019d001632a89ed0d0627e434a80cf0f1a254c63292350d0627e406789411a6e27f432a880f13da1a5491489dd0f1a001409a89e912b624747cd8af313b214844e282fb00a2013c02986f10fae0cf43da89d506c2422c8094af3826a27a432a89ed0d0627e434a922913ba033c3c6895b123a254c63280051a6e01744bf8b891a1a3eb4065822d1fc104d632a89ed0d0627e434a922913ba033c3c6895318ca250469b89fd101e14644ec8d0d0de235fa067cd3713fa033c4f4880920dd033e06789410caa27b434189f90d2a48a44ee8d3713fa203c3c18051009e014c3c6895312a2319458d813513b20f0c5c48d0d0a1605e4378809b0fae2bcc05c89d11a5e404c16e82b507064422697cd3713fa1a0c4fc83611bf62752579c33d0d0627e491489dd0caa27b434a878d12ba20a400289411a6e27f43c28051009e014c4e288db139a0d8449189d505aa3d9c68d8a010ac617944f248db85ea422a09ac3bd00da019c1e18440819f25043c18d68800b16bc4a0865513da1a0c4fc8695245227743c1878d12a6319400289d917120f0c09a8506800b19544f6868313f21a543c6895916b6001406781350e4619542d78d3713fa203c5798b59140104d632a923313d9033e2d789410caa27b434189f90d2a1e0c33883ef2466141a002c65513da1a0c4fc86950f1a2574414895916b616bc4a087831b22001433b867307de405428340058caa1a0c4fc89ed0d2a3644378922913ba104c697878d12ba20a44ad8c5d12b22d6c2d7894109e21e0c4d0805d12fe44a433883ef09160fe428388db11ae148428c8835138a27a409a8847035e06a4002801f00f2058c06741359a6e27f432a880f0fae0cf434189f9027a04d417d83b0a4731bc459a51299a6e27f432a880f0de240545799109966a280280acd3713fa195440786f10fae0cf434189f90a4214644e289e9166a28043f182fb202934be2d789410f06026c1e1850e928319544f6868313f21a5491489dd134201744bf89e10f1a254c4ac895118ca2f9c4718b5b182a2eb44a089d9171234341e883f51a0e08b426884d50ce219dc27d9129022609448844941878619544f6868313f21a544f0878d12a230541de806d00ce110c2208941013613e432a89ed0d0627e434a878d12a6319469b89fd101e34bc3e886f124631c0c8bac0cb0c9934be3fd8809140216ec4f449418cd61e144a082d51a5e0b3c16686cf22e934be3418d2f13f1250632a89ed0d0627e434a922913ba1e344ae882912a62f9c69b89fd101e01744bf923124721bc43eb833d247627341b089d5247e444c1d7822912821344917846b01963f8601886d51fc1250691c8d3713fa195440786f10fae0cf44f6868313f21a5491489dd0f1a2574414836113aa48fc1d7822912a62f9c8898940a47f1e141ba837705a627424a0d22913ba19544f683d31a6e27f440786f10fae0d844ea805d12fe00c44a087b90dfd48ee69b89fd0caa203c37887d7067a1a0c4fc923b181948f611483aea47719544f6868313f21a5491489dd0f1a254c5f389a100ba25fc324822d0306134426a846b010a01f459152398caa27b434189f90d2a48de3c6895318ca48d632692338c82032a918c66b00a21b3c0e35229877a48a2917c78d245b2d9432752299a6e27f432a880f13da1e0c27684e50c82230a912c7031afd367e2c68e0c8cab18dc31c8d3713fa1954036806b00a2014c389877b0f021fec3a946558d0627e431b89f10c7227d469b89fd00da01ac34986550f1a25645ad86c113b2367c16383f50ce207543918a010ff61df26cfc63913ea34dc6cf89fc997f134c5f38cbea28b1bcc326506987a227626d2cbd50f210d661ac8c0c9b3745143c64d7980a2013c02985d51ac31eb44f24d3f821a34ae83484ae99f323b425748a380a2013c02985730ada27a42ea89e48db316bc2d892248d071a0c4f6863913ea38c469546839b4a0eb432186832452190478a468380da019c4ee83bd0d062764365922c8d07228c4f886831b4a1b644fa8d2113c2146c4f48cf9115e27f4689c6f3243133e64fa8643006a00dc39082911a7d1b6636c86cd139236943cb83d1114627c4341806d00d633e43be86f10e06192c4fe89292432)) (q (ReplayFast.packedGroup 6 0x2e44fc842913e21a54290851715fa27626f4c6950f1a254c6378c6500d2019c02e8051009e25fc02980eb01e2118c03a8305202646844e4818921fa40341478469069e0d447d54429885237a44f04dcf844e09c257ecafd13b9340e1d481de95fb0f443c6895317ce13541e8897d00d2019c028804f00a601d40748301060a404c4e48979831248ba44cc301054514f60b18dfb0a7919562df90088a7b25f43da8e4513a910a64fc80c9021e13c44be83290e4610a43ed853d0d6e1ad46fb89790a7114f64fc806d00d61dec6e386f101963642214c0050d261a8c32a432992fa043c4f48643000a22643498afd13c2340c4fc86a30d2a1a8406489c913e216a44ec8329188207044e2853d0e6a1a3417d88c307de10a43c884ed12a230548eb4d0392fa1f6c6e78dad1bee340c4bc89dc9a0725f444c869315fa27846e78dad13921a944ec805300a2013c72490131cc60c244e2810f13d216ec87480830ae627f46ea915f0e6a340a731c10f13d216ec4b189dd0f3e258440289c513fa15cc8744e498606488c3cf4dcf92fa22643498643006a27c434c89c91ab6067491184d895fb1a4c32180351c922bf44fc8dcf13e21a644e4819d1ab5373e57e89f91b5a373c4e486a513b12bf634980050d461a5435089c913e22bf44ec4e498d2601ac0338e4913f21a8c34a89c913e20bfc6774e498d260c0c3d1851f13b21a5c35289f11b5a27226f3cde7021e27a4028804f0066014c140827d13aa404c04a837d209636ac4ee489991320df44ea897d050200143c48051009e014c3d984cb13c93716176913c92f30014028804f00a61ecc3c489258986279244cc10f13d222644f88dc513f237a44f085bb0fca25dc4bc892511ea2194442889b120224c448e8bdd0ce219cc1fb81a113b2043c3ed8053009e17e44f089f11c9233344ee4e4993b2043c4f485bb075a25f44d0805d00a2013c4bf8053099a3fbc04d8f9b244e2e5c29b9013138a43a41768d0b013e15c48da91d49bd337a44be4e45800a24b2709c27d215137ee08789e900a2013c02984c7098227944ee85b50ac6182a6f4c00500a2013c02987b50f66275460789e49b8b25f408789e9000a014402780531b8922664be810f13d20014028804f00a622644e48dad13f237163c6895117b2371244ccc3d12fa37a44bb8c4f230222644fc4df7850209f45fe89d49bd3043c4f4800500a2013c0298dc58fca1ed43d985bb13aa27944f08c0f85023a624bec9d112fa272416f8c0f0dc227c46f489f9213625445ec8dc48dc30b7c1c186990dc137a661e8899913237526dbc8051c91303e60789f1187a1c8c6ea89f913a225f44e482df0d4630f4321880f00a2013c0298db72026062487e9037238936de3da87b113aa27d41b08b3c981f274461e897d13920b7c1c181ab1c92201460789f892fb01b4035897d0e4636dc4fc86cd24461dfa6e9c19d040d36de4e8897d0e460b8c3c88951163636dc4f8872513ea30f4027805100a61ecc4f280050e06399a6e3c10f00da01ac3bf877b0e0620326dbc0050d6e1a2c0d0910292fb27446db89f905c625f46e2c9d107060144027810f13d2190c02987a90fca1ec43d989fd0b5e16ec4fa89e5101e278426382c29b6f0eb43d889f50f5227f44028f629af3145c2844af38d7607340fe483980ea0a2c04889cc902b2054138410f95e6043a2e6c8391a3d043e08789fd00da01a42e686311af217546f54d79809e014402989e5021e384a2e6c5cd13ba160c70645cd821e27f42e68dea9a6f15ec1e684d099ff01a403380331b6d173640185cc98870b8c15c48a386ea34da411c3911885173645185cd20de14d44fc853313b235e4349882313e21aac7f889ec9047228c2e6906f0a66276408789fd19fe208a451c10f13fa01b40348561114618c2411c06b00da1df43788cf7104627b26e0c2f90f2533fe2e6906f0a66276467f83f51af21a4c29a89f900da01a403387231c9e19c42d7892f126a2d6c3188be7109225642b084fb0f26134c04d82d500ea03a26bcc10f13fa01b40358df70efd3536036806b0e7a374a2e6c9c50b9a35346c389f89a9b37045008af3021e27f4028804f00a60eb46a68d6092831ab43cf45cd95e601b40348d790b5e18c41d6810f13fa2bcc6e08a011af216bc7068dc513a225044e28951182a150c58d85fd13f20ba42e64d7992a230546e08a0115e625044e2810f13fa36ec4e88d791b8b1fcc1c88cda9af33704500810f1af227f26e0c10f187936ce8ca8d8d87ea329446e4d7f89961e2269bc3af072237a2685c0a30b9613e2426c48f1ff917364d0805d014a36ec8508b51236e04f442685cc92832bcc4a04cd78ada1342579c10f13fa1ea46854941821e27f467f8dea8d0709fc154410f9012043a329c1790c990b0e22e8556821f1a0c036806900ce41bc31885af12821bc457989f9021e0b5417d89c50a3a14cc29489e113b22774389870313da032c78a83d10d4203a4329809b1b662482087caf313f22504378906f1a6e27b408789e10a2214644ee89d907a21a843c9895318ca335a087c68305861f54500810f139a35a61b08e62821f2bcc4fc89ed12821bc483781bb021e277429289d90d421e4c4a98c652461043e57989f90f222bcc4fc806d00d21a0c31885af20de305427c87d5067a2504378895318ca) (ReplayFast.packedGroup 6 0x30f2457c643199a203c08789e913ba033c5008ccd034e27c445789f905f61a543c9895b18ba25645ad8d5313ea35cc03680671a162764691864d0c96032c1e5844908821b3c1f789c90cee23a40be81d31aba3282691c0cf24722802685c9dd019e280466688af13f248e468648af819e28046a988af10321bc46858d8a999b27740678a0113fa33343ff8df91a02342e34986cb20d2192a680c0cf1402190c036806b0efe1cdc6804ccd93ba043c4f48573034e27c402e897f13f235644a9895b17ce247466686fb0df2342c59588ed169645aa685c2fb010234c2666c10f13d2069c4f88d5912b624744a98c2b17ce1a542b9805d12fe4864326864b0f8e0f4c11584d301022cac476916a9647268402e897f05da0d4484e8ecd1645331e3fc82d50f3e0bdc6de46d987de043c4f48051009e014c4f084f507820efc36c41a7834e276435a81a713b2033c500873d000a479a61ec4c507b621f25d0c95116360ada43ec4e51e2a13b20d3c87d021e27a40678a01018a190c002806b00ce014439e81b913f22e843fd89fd05f61e544a9895118ca2f9c60a81a713921adc6a186891882390c1f7864d02f2081c18b91eb187a32c68c289dc987b318c5a34bd19a7619320d3c87d1742033c50081b913f20bec3ca89591862254c5f387fb13fa069c00c81e1031227345e889dd0f5e1eac4ea89f504fe13145a34bd1821e46144f44ba1819e28040dc89f90e7a21f4002806d00d601443bf86b713920bf45d0869117a230f40e24c798be61fba61ec06b00da033c500873d0efe1adc4e4877d0de206e44fc887d0c9a192c6868189079627744e6827d0b5313142d44ba180320bf443e81a707de31e44e88ba107de21f41e88cb113b916a6321866b0b5230f42724cb1800a1e4c4ac8951186230540f08c63031239644e64c7987de006417e887d021e27a43c9895912a2256c4718c1518ba109463c840d13c130f65a380ca90fb033c50086a113f206e63ff8d4c834f033c50080050342069c3498cb0834f06e44e882e1021e27a461e89d90342001443e86910d160fbc35b86b3139227e40d181a700321e4c4ac895b11c6317421284ab1a5a268402e897f014202745834c79814a3cec30180d498c7043c4f484c123ae2782459c1750c9921f6067873d140121c63e889fc8373033c500873d037227e40d080050d661a2a0dccc3d13b206e400c80cf14020bec350810f13d20684321866b0b52058c3ca895312b625746378c5d1052035404d887105a60dd41c883b113aa0cf41a291d290e30144027805304fa0a04809895f13a906e60d0864300d6019c01a89c9037209f40ce8d228373014c028804f1392318c80980cf14020bec61e89d90d420ab408789e9034219ac0b1879512a6256c4ae8c6518de317448e882918f20b4c04d80d51a92331c12781b910e221f444788b3199a04f41c5833f1a520ed469d8270999b1a8408789e900ba25fc3079031083a20ec0c5864e998f033c5008c79021e27a40b180c5009e00cc81c83b113aa0cf419a8107017e131c7224c79821e27a41ba839120722752631c1a100d6019c17f86b7040930f600280cf1402068439e8cc692fb05e46c84429898a13a2194c2b718c60782067c0cf12fa0ab41948fcd075a27846f384c9000a1e22194c329019e1c8c21489c5187a276463c89c9199a2774685810f13d216ec6d94c79987a276406783290e4625f4036806b00ce36b418389f10d2e0fd43668d5b0ef608140bc86f1034231e43264ccd819e30f44ec810f13d210a44e281630b7613c44be8329075a1c8c3ed8643139237dc17b80190d4a33344f883f5194a218446e80d7084601d41e58d41898a13b2666c3ad000a01b40358051009e1acc3bf8d410d120edc26286e3017e13941d08799059930f60678ccd021e27a421489c50b7625f419480cf0e460014028804f00a6277461e8dd50606404c874857313fa36dc4f886b923cd30f66d689f11b6e30f26eac9dd021e27a421489c502c613c44be8329019e1c8c3ed8df71baa013c05f92109bab043c4f485bb000a014402780530d721a241f784f51202246c30585631b8f35fc4f244298652033c39184291a1727c46ea8c3c888f14bc833442992fa033c184810f13d216ec194806d00ce36dc4fe842913ba15cc59889d90a6e1b2c86883b7088d10a6034806700a2013c029852f104233343d180f301e2404c4ec86cd00ea026c1a883f5139213f4175818911fe31bc14740cf821e27a44fc842913e21a543c6895b123a254460a895918621f6c19487230e4a27d46e3872d0e56268402e80cf13c216ec0648dfb1cc6183c72480c50a7e104c25788eb1a16210a724c10f13d2033c4f085bb13f210a44f886950f1a256c48e83290e561cb43ed87230e4a27d46e389591862254460a80c91bf6398c307860b00ba25fc4e284f51a0e19bc4ec84af0a5a1b3c47689dd139239247d84e659342017440f88ef22ce13d2731c695021e27a44d0805d12fe05840ad88431a3e13d433783f513b21b3c4e48e4985f209ba6fdc6950f1a256c48e8951182a043c4f4903102c6271427a83f513b214b44ee85710a7b0f4c71b40cf821e27a44fc842913e21a543c6895b123a033c29e89c49bd308a411783b495fb11ac2328610819f0ca421489f10e4a27e44be80b915fa033c6f44afd92fa))))) (q (q (q (ReplayFast.packedGroup 6 0x191640880cf1402032c0d389c50c8a1ffc656464590221914457829b0ca6272403a81a7138a032c41089dd0a6e276435283d11a1122be0d389c501962044187864500d2019c02780e901e620e629180c2902320e406583ad019e28043fc87d5067a1f44378805300a2013c809864513a2190c01a82d7102120e606580cf14021ffc4fe8c3d00a6014402790130c8a274406580cf1402190c01a82d706a220460ce8653139223643e1c1b913e1194e06581a7138a01ac033805106222bcc103464581960eb401a803304fa0a044ea836b08c61f543d789fc88c7032c06787ff1401032e0678a0101961fec23145a986c21f5a26ed11f06b5118e4fe80cb08c60014028804f00a61eac3d689f513ca1174787446388c6033c500806d00d61bc437991d90ef5118e4fc8463019e28043c68951182a254c0d389c500a21ebc4ea864513a20a041c885a913920be46c789cd06020b3416587ab013602e44fa89e1038e137427d45a9834e2714321806b00ce00d42d483051ba519164fc84630f1a254c6378c2b18ca069c4e2810f13d20b8c32287c70ac215cc448864b13ba0f2c41c84ec8c8b033c50089f905c60ab4231878d12a600140288351139a16a44e4881113e21cf40e2868a8b53319423181a7138a01ac033830b0ca6081a231c9f9019e280432186930d2a1a844f889d91a86072e2008df2819727e40678a0101961a4c77c8d00819727e406589fd08c616a44e482f90f2a033c5008951182a2c6c2d489c905f2069c4e28051009e014c322830113a220444f887ab0f5a27d44f281cb0f8520460d5881116e921f604882a890230fbc0d5895916b619cc24689511636033c50089a100ba0144027897f00a61eb47f582b713ca278404d880f898e2f3a322c7af13aa09fc0678a0112a2305458d895916b616a44e482f913420174028804f12fe014c3d587ad13ea279432289d103961f0c4f881ab0ce62dd41598723091a0dd43fa8feb1a311f0e00287470d221fbc1f785af0bca13d44f041cb8342072c1598375234d19160678a0107220b2c3f891a703421c8c40845a9987a069c4e2830b0c8a0b8c4e8878d12b22d6c3d789d512fa16a2322c79512a625644a88c6516b62c6c3d789d5034e2714185810f13d230f4035806900ce19340bc81fd034216a44e882b7013603a403a8091214e27722d4c06700d607f40d080cf140235541c889f10fe21c8c3394463821e27a44fe8c3d034e27144d0805d00a2013c4bf805320260bbc1a88d8f13921e344a9895118ca30ac6378b1b182a19348dd8179031615842b985770af2224468f8031103a192c14589dd11a2215c1e580750112139c037851707aa27848db84fb21720fd44e889f1060a3552065c9f908c627c40678a0117361ad44ec806b00da1cf43be86f10d6e27246a98643101e37044a98c650c96343432683cb13ba032c27287870b51118e0678a011aa6190c40781a7138a01b4033878d12a625644a88c6516b6305432289d90fa21bc4325864d0796032c220844907de1b643678677139220940d589cd13a202e42314645819e28046a9878d12a230544a98c650c86203c3e886f10c9634341e589dd10fa318c26083f513c1069e4578925034e1a4c68041a792da24944fe80cf1402043c4f481a713e219145a989591ab227e4494891d0f561f0c4fa81630c1625c62d78c4892db22bc49289fd187a19145a9896d000a014402780530f8e22443d789d50f1209fc140901313a20b6c4b84c3d819e37e4500497180a601440279013019e280408789e9034e27c43228b5312b224944fe8d5913f20eb4457892b1052300c49089a100ba25fc0b18351227a3bcc1da909d05120a2c4ee837504960e040c180751b561fc44f08723219e4812492c64516a625640d389f1124a27e434a8d66924b033c5008643101e22bc322892b1806069c4f88051009e014c3e887d50de20cf46638d53124a404c14488d9019627243668d8a924b033c500829113c2354c4578643101e1f54663864512422c6c0d389f1018a0d8426c89d513921a646908c7313a20ddc8ee48af8c8a2d4c4ac81a713e2033c5008d590ffe27e2448c10f13d2014402780530ae6159c49289dc8c8b069c4f880cf140200140288035187a27f432288910ffe27e434a8d910de21bcc4fa87370dd2086445780cf140230f44fe8645034e27c444887ff13f21a546c886f313ea00144b889cd1ab62c8e13f878892e30bec8cb89fc912327f40678a011bf23dcc6804645819e28044578c3d13fa33346ad810f13d2058c002805d00a2013c4bf80530c8a1e246a690130312062c0c182ed06a225c42bb85791656224469188bd11362c8a4b8c351021e27a439b91bb12de25c448e882907620dd488b860a9ab7043c4f48051009e014c26084c313c2396c4f285b11892159c68d89f89a9b09fc66d4645819e28046668737115e001402880350de21ba432289cd1e1209fc10c4645819e280461e89fd1bf21ffc4fc810f13d219143c6895d1052254c63782fb0df21bec0b1805d12fe06241a88ecd1a15348e1d883b5049609c2685c3b1076a2cac125889104e133366b28c3d915e069c4f880cf1402190c08789e900a2013c029880f1aa61fec3e886f1187a276434b864b079621f426084c313c227942f985b10fde1c8c7284c3d8c86203c0678a011aa6) (q (ReplayFast.packedGroup 6 0x445c73e8e6502b604e41d942c780ba01b403586930d3633743bd40c980ba00d41e580cb13da38c44fc80c914022cd470185611b3e38dc4ee40c9819627b4718805d082603241638d690fad0b1e4fc810f058e367c27887c28193032c4f68e3113f220843c6895116361f6c01a800500a2013c029901301921b0c35589c917fa27c44ea83bb125a274441cc3830356478a064c0cb13da38c44fc88210f1a254c637805d000a014402780530cc605e469487b313aa279406489e1098e20e2064c0cb13da38c44fc82ef10421e344a98c6f021e017401a841309e2032429c84df1b3a0a2241cc005058e24b43eb89d1067a4712410c0cb13da38c44fc869b243a27c23e1c53901911b660ad8d468b57032c4f6806d00d638ba1d6c4c10f110d1e177919680d3006417b81e4806b00d406589ed000a01743304035819627b401a86bf13f100d606589ed0d5600d2033c28107220b2a01ac06713c227c41fa8693019627b436189c9006a2744173879503562d7a01ac05d019627b43618005006a019c4f089f1021e27a406589ed0d8601a4028804f00a60d1c4f285b111e606ea1a3c00509963962034c2f91391019e06589ed0d7e1b0c35589f91392019c16a82f305fa0b9c4e689c513a209f405c921080cf032c4f686bf13f21aac4f886c313921a4c0288347139a071c1d684a913a206ac033809b17421e4a033c0cb13da001402e8667099201a4033878905360a4c07444a984fa02e418082ce875b032c4f6800500ba199c264817913f2271400c8c13035627440028e58868f017406589ed0d860a1406589ed000a00d601a81970ccd017606589ed0de21c4c02e40cf84fa248a02ec9fd006700cc0028051009e014c3d68dc6806f254c61591ba8067033c4ee810f13d215cc01b80330f7e16b40028051009e014c3c3805d13f2353480987af13aa0a044e882dd0f22254c4a88be7182a1eb43d487ab13ca280426889f508ba155c1e583c90bca1b62158c08305b60a2a02ecd4d075a272402e89c5019e27740298051009e404c08789e905e244f202ec05300a2013c80980cf13ba043c4f48573237625ac47a889b019e00cc04c83ad1a22014c028804f202627244ee810f13d215cc01b87bf0b5a032c4f6800500d2019c1a389d105b216ac1a891bb1aa23eec144828b02f601f402e80eb0f364194332405d92de24744e8810f13d2268402e804f12fe026c07080c305620dfc1c08813164e2c1468f84a90c0e1e1c08789e900a2013c02985af0b66141c4f28675877e155a2d5c033013201a4033804f0b550d1e0298051009e404c08789e90ae6032c4f689a100ba25fc1848281123e275426989d906963ffc0428d3705d60d1a1d6c0cf13ba043c01b80330f7e16b41d645ab99fe20e407443ad80a60144027867520261e1c08789e90ae6032c4f680050f521eac3d687af140227d44f289d508ba0a042d5855713a20cc42d785e50dde27843f390e1129a0c444e240cf819627b4028804f0066014c06787c313f20eb433a88210f5a27942618095104f0f8c2764821819627b436384628ceb032c4f686c700d6019c33a4819884217fc683481181220c2c15347c3819e032c4f6800500660f8c26287c309e20b1c27284ed0a2e02540c986c30cc91f0e26280cb13da0f8c3c580cf021e001440884e509da1f0c0c980910cca1b2429f47c3819627b41f184c5102213b427289e10f8627c40678033012a14b407289d90d360fd43c6895916b61b0c3e189f1019e01ac0338b7f0409204606589ed07c6033c00288190d92199470a852d138a38e4410881112d520862b091ba903338343e180cb13da014c20889471b2520466278d148ceb064c33a44638a5e0c443d140cf9392033c23189f10f87032c4f68c971b2519161c191e288c7032c4f6869d0d3e27e45dc89d88853029415b40cf819e27e421489f11392118c4e882e70f1e25645ad80cb13da014402780530f561eb46bd89f513ca0fbc4a344298852118e06589ed00a2013c02987ab0f5a1ebc4fa89e513aa130c1408bc288531ea4500873d00a2001406589ed038a06e6355868a834f24046dd40cf9392033c0d389f1037237aa0d3c51513c2032c4f686bf177227640d389c5075a01b4035842914021ffc4134429821e27a417b816307ea00642dd8ca5122e218446e860b01ae108c4489058819f032c06789ec834f032c4f6852f019f1afc6c58dea8197033c50080cb0ffe118c06581a7138a033c500810f13d2014402780530c8a27f43e190130372340436686cb13e227244ec882512522fd4214852f196110a60678a01019606e44f886451a021b2c4ec89fd08c6043c4f4842924322772214c46300a6014402787c32026191468080cb0d9a27240678a01037227c4412892b180606241d684290f4201d416a828c8f8719144fe8463019e280406581a7138a043c4f48821195a277429b857313b233dc3e14645819e280406581a7138a354c3228821195a20644ee46458196033c500829113c206e44f88d53034e27140348067009e191440889c90d3234847b780c301d5191606580cf14020a446a983ad0fa219140028789021e013c02988c31b6a1e74261875518f1204606581a7138a194e1888c6888c7032c1d686f108c630f4438464581960eb40678a01102222bc14c86450de21f5c4fe87ff1879) (ReplayFast.packedGroup 6 0x45ae3a7875100b5459e013853901dd45664f884c90a1d18a601380ef01d218a429c513d87221fda894c69505ba1e4a10cc2190dd541ce88a9072a24b44943c6511f99ea1fc4884c74300b51f3e3e79108a22f0d842d49109854a023458c50fd83820b3a3b8c7710ece0912869c5631a61433e8678558a1a3130c67990cf8aae040422a803ea19b31c414450c386120c1c01150b58a2a38b276bc3631dad42ce3fe8ed2a15f1b4429583070f4542a617d82e3140d429e17d8a18a1471ee43db8a74a11733c438c9070a0fb14ac3658d8aa0e31f4c3e8859f1e5941be3ea87d10e331c647964ff98982130c5558ff90f7629ca834c33920bf052408350598f0e024c1544ead9d5a19ca81bc7d720370d9480ac363007d40263ea87d106ca30ba7fcc4c11ff22ae426187b315553fe62608ff9156e400e3fd8fe119e23ff61b18e409ff3130426187ad15553f863fd8f2e9f9b0e4403387f705a60c147834c3f854630fc1544f3190123cc27d2c22f24793e7611591589efb0cbc6b44f738f062c2a7b3cf6714621a7456a4f678d2a1a8c5194f4595b61a8c51c4005800a48027a0c00524153cee002920e9e6300148fe4f2f800a47e25c5c00517153cb600290cc9e57001483e4c2f800a30ba385c0050e153a0e0028e829e4700148574c0b800a302a712c0051c493c560028ff89baf00146eb4ef9800a3cc2777c0051e5d39060028e409937001464d4e77800a39da6d3c0051b4d3a460028e909db3001476c4b17800a2c5a466c005119933c60028cf099d700146754b19800a2c62599c00516652e060028b8096d700145b54b83800a2e0a011c00500450096002802496fb00145be403f800a00fa59bc005166d2c460028b10968300145a04ee186720ccc0a491c69db70a24146864f022211a441d4ecd8d2a062c326822f05113b1635a873f1d5710143474e79958a1ecc5784e658d2a192a309c3050c25398e38186ea9cb700142c7858b007d39260488123024a436c3c384e89c8b0c147c64e4385da427271cc8031da538c612082a8969b00145a64e2f928e2caa713c00503260d54332847b2415385653081ab15953836002920c86e304ac1b84e07848609041554d2b8c0e416c6954e05800a1fc43f78c8502a239e2701c00516221ba26fdc005099600fc59984510aad37e63ab91a294030014167868d14021a2a6fbc11f1aa137b605e85090982025a6f5c1511db5379e1f984ab084924ae16c81ab0d320624327892112562c6c4458c030566077c1d282888b331e146724595800a16542cc803e9bab0e0c3f24dc7899636f26e0c5bb1c4d36f66db90c515e136de3d487b3158936ce3818db29b6b1bb43738261043136ce0028db50fa60d846b28d671e962a0c1b38db3219936d60028d651ace0c6c7ae8eef06ce43343e78db388de36526d6cd690dd536a61bb8d9f85c63882429c85310b5365639b86eb1b271fc46b4c25f0431359e00285910b2643347414d65800a47dc3e84d61800a1c4c7498c0a9abb00141f490030cc2199473a847d048200fa6adc1ab0d3e19da6aac45904352ea635e8ba89aa71d443fb4d51828e04126a6c6a107a210826a3c1010671350e201850693fb1b3c4fe4d2184ea1df268cc3111dc134460528a049a032ff451f4cff8ef208c413d4cdd8a36141a66dc1c30d15334e39286e093270f444c94ccd8b62181a665c2d71b01331e53c8189144932c616b82eb144532b60a6839a994f157c2ab811f0209325e01c85ac992b0b841bb901698f7097c3774c799d8a2a742b68aba98d30ee42af8557023e11e42d64c63837a0b2a61ec08305da46225e7c16f02e2048401080ee9773049c1b94b9b860e071a5a4c39716912dfe3a587ee96931d343f84b2185ae0294041816316a235ac0684af396922d42500c14d16f927f6010820493f3099402d49f5817614224f8c0051e811bf614386fc93d30bc44f449ed85f23c8a386c6f70e19169e002811b007d168e2d1803b0b4d1bf600486fc93d31a9466949e1801646ca4eec00b1641276616f90d293ab005486749d18e02417a4e6c0131f39272614090b4938b0bcc87e49a185b636a24bfc4c51e8925f64cb8fa492df0bec703496d85d6430a4a3c2eb1aa1249634c88e89187128c795467d898a19f2457c6992035228e3a091f29123005485148718e8e470a410c51120e11f0e14090b28b5718ec7be42c784ba0862087cccb00b5032e2028f2680b7001402d40c9800a31ea036c573192901ae42588fa80670c2448f40058066276406589ed07ba001202ec0750549001602e80cb13da00cc4ec80051e59014e39e902480a3219444280d5194e0782027c351006b0b5c1444033806627e402e85ab0ffe1f0a019c0c900ba043c036806b0f1600cc34982c7101a1e02019c0c913fa00cc4f0878d0f86254458d80350776017406589ed00da01ac028804f00a620843bd86c30d5627244f883b705f221c44e881ab056e026c5e78d6090e303244fe8005006a0eec4968cda90431f0c0648e048f8703246f64033819227f46f5805d019627b4036806b058e1e344ac8b5b1b2a1dec35589f107ea19dc08789e9058e03244fe878d12b22d6c4a88c1512ba20a406589ed00d601740368d950ef61b0c4e486ab13e20be4471803507960fd42108bdd084612ac019846504a206ac0eb89d11146))) (q (q (ReplayFast.packedGroup 6 0xb1463692fb0a92339c0a883bd11854bee63683b909964b7297cca6b15c62bb48158a38a5ef1ebc53f52f58f5e29e28eec26723b94bce0758312858b0b1463692f18b1a4b1296ed2dd0abd4b9e0a483b90abd0b16636847907720edc95f83bd07da132c21c92dd258a157c973815109960e840a8858700b217e41ce8e99058a142a977cf2d1c954bb654f8e3715b14bae4948b5317ea25643c684d115494ba65538e3715d94b9e0a887eb0fda17a48ee805aa5bb047c0a481049b5b38341544c6d9b5a31b41dc92dd23b64b8a972c4a300b54b8e37386eb0f060cbc2ae52dd8aae156c3c1832f0dd94b6e0a888c39186016a6d6cdad18d9498656c8a510c9e31949304dad87724a74673805b0996155c1de88c299cf099c7a38dac98db339c32e92dd25c631b496d92e507454b8e12f825909960ee42ae832302020f8497152e58cae4b361408d7e98db0e4c9664bb795de2a5c51d8a5515ca2ae450f83f518da00645db5035952228d456f8ab3206a286296ed2dd20b94b8e122803ea5c3412c50e503587ea40d24c0c00113014b7e4ec8a08a5bb4ad467386570fda4b6c2f485d5086e1fac265878925ba0a0c1cb805aa5bb195c72c91dd07354b6e1dc929ca58f01641cd52b5899640a2673cce725b649341dc83230fae4ad49568393258d4b6e67384c3258a1f441dc85570fd6417296cc27d054d4b5e6638a3ea56729b416e8a54a5632ba43928ae288e70c2c1524437886e11cc25f4ce799ce0ee495984cb25614b5655a87251ca14b4e60a87b1259f2a4494ad29515bd4ace95992cd25594ae65b28f12a567339c1dc839309964ae42ae528b8f1e254c4ac895112b6319463788e317b2247484892cf25661f943d8928b1546192c0c592d19f763eaa967c01115ba2aa45758ad3245e1c347cd81831a3e2c9c0378caea5930bbc16b8a689aeb4b243d88ae71aea299a964caef1aea29b2673cce725914b361dc929d258d4b261dc929d07420ee4963c05b258717a42658556914322843eb4ce780aa0ee4265855d2586155c9638ce7087209641338059257e0edc964505da0ba1ed4965c7b114f9417682e8a82a5931df440485f90a16354408e87d6a58f1fac3e852c38772132c9618556a58b3c9454087b915d14b0e12c8267257e1df43f592a2a4332b745548a9715e22b9478d921915a54b065408a5312be28e2673cce707d94afe21b847307d94af691792aea5770d4452552b986461f5c95652b7897e1df295ac151029233ca959c95312a231945ec864f25161f92958c7d706461572946caf115ba4a3495552af8f622b5a956d26f25414aae8c08a3aa5533c343da8a80a54f099c12f86e8a54b28ec5778a5505e628ec5728aef205629b2951cf0d25434a44578529fa5062bba94ec1510292156a94dc11b0209322e55c8ae519162a5a94cc43909d132be657878ca52f03bc07881210131385670a8a2ea52b341c5595265a4ca2a7a949c64f1e26293c0c48a349e9b3d343c752918f524a12947caef15e21e34946cb651e2d4a2e56b872515a94a26401862aa50f3d3c3ca526b95de2bc4554926b15a54a163d88ae8a5071ec4573528192ba20a43d8844f149e3bcc50c5279a4f2295293fc7a915c549f69178adaa4f748bc56e527995de28ec4bc8adca4ef2b6c5718a3914d624ac529527595e22adc2dd8ad0a4cf499c5575273959616ec55852718e4a393a937c7a9218d49b65699183155149ae2b98e36a4d32ad42dd8acea4cf16ec56452658ae62b22931c2a305520c2c04b5261914a254c3c68a6914363b8c55a525f86ca00fa92ecb570565496e01f84551ddd496613f86e90e0a3b646a3ce0d1a8d495e13183a2a4ab051c061525383120bac0f04b9d8d2a2e743394e359c6a1e42161c4cb058531b617a8c6ca4a306a4927c7290ce5458e38c87d49fd709fc8b14ba7835625645ad8673091a254458d8feb056e0acc76783f902722e9a926c4c324970ee42ae498789da01d44c352498e721cec02d52478efa1ddc12a82310d8609ea922c7470fed490e3c282a6a48318dc34486910d62071291fcff90a2e486a45ac5070a12103c05b805a871722d41c5523d812204da91dc6370d621a2a8c4c407231148e63fd908aa32718dc3578d5ca2b3052c140833b1bd608d410d4c019802381670287e713e23b4e0e18ed30f0a47ca769c1c32325381639e8e049803300476987f71aa645ac20691589da70e5c1cc87e9081a18fc90582c90d21143605c851d0a1a3b4c3f7839916f92d563a28b549a87144c6a15237912a348a91ac1bd05a548ce1cb92318732016a914c4eb1cea0252913c1bd05a1488e27680dd09c9487635e84011619483e18291fca41b1af4755520b80b610248ac4eab8e9e3aaa900c6bd0382101c5869192a3fb0e6405a82d0996f1cf465b516b817645aa8c9d19322d618fc8f951938732464a8fcc35107612bee31b8afaa3ef37844a951f3881a1a428eec2590ef942363e887192119476e0a884a323b3099c02d51d78eaa1f428eac77f0eee08f413d487790ee20ea343c0bb00aa1a1c8ac51d388ba36d28e3c27d05fe3a328e1c12302d946ce13e82ff21f9468e416801ea2df108c8b78426a3431d2c3fb519784fa0bfc63151959246025c01c819898bf0bf400c879518be034a8c4c6bd0d1d4616294859509d145d60e183970595) (ReplayFast.packedGroup 6 0x344e78992b915ce2b845498aa51a262b3a95cc78d257232329e1c03f042209d49f1824484e74ef43a283bd07b60f7c369803f04e64f0c9f1c3270f114de63d59378a77b0f8401f82110cba09d4122832727794f867068332a7bf1fa41995295837a09a2646ca91191a4a529eec7ab149d4f0e10893c304894f6e1718af6a7b30ee49ebc3bd22fe4ab29eac49509461df28bfc4cb206645fc9b3805aa7a71ffc67a49a194ce2acc4d08a189b1b363455943318dda0cc43c44b438ffe2d0a372c7850aaa1b929e8c78d25a625429e7cd0715714f369e68a3292f31ec456b8a4f12f228d29e6c72514694f2e52a8aa911b6287a9e4c38314cd4f1e917864b0de64be29c8cae715ae293c51a8a670312471281acadd147629544958a6c97d340d45f49390a78b1ec452753c383da09a297cd2f9147132d665a898ca7830e0c53253bfa6ea29726c6ca9115be363481a53bd8cae1e229ddc5e525594ee62ea92aca76f15cc55153b592a62f9c9c84c6d95ce28d417c8c6ca7673c4c327922f25d62a945768573159d3c4e7898adaa7630e0c53453af8206175c2ad52898baa4a229d6c73724b54eae53c8a2514f624ac52b538da71a02fa2fac0590be94ea6261934f09d14e9e26183b9269d4e9656a8a3312be29329d1c27d060625a243bc877156d4e8615482a3061e025a885c80122154e7e786935a91f306ac47c539d97ba2a529cdc0b500b52066554878d12a230544ac88e3157238dc1fa8818a7332a0c3d78af0a72f04e458253958596036c16953938a52486a9c8cae9159a460c5514c6d98da2ba27b4cf6915054e3e5408a770ae629c29c6c14f271949a69348aeea71b051c2ad538ba48e1ba29c4c7b50f522a029c3c08f09d145fe22d917ea2fb116c8be538594ee16ec539538385de29529c0c27d05fe0a8a9bfc45b0ba6155a9bec025062e07f29bdcab11b76285a9bccab31b762862717ce2f16094dde1fa8d5aa6eb29646838a64a6e72a8454c8d0715094dc60418caea6df3d944f34877955a15cc54c418d90ee06329b6c37714b54dae65781131c6d2d8e5b1878e9a2334445225369863225a29b3c6e704c21bb29b2c2dd05ea281a9b1c7b514f14d863da8a7aa6bf298c52582dd05154d765538a531a4a28729adcfe715014d660c782a2a6af174471653558706295a9a9ca7f26a31ed4577534f8aae4d042ae534d94fe1ebc576534b8f1a254460a93470f5e4d265378a731a0e29ea9a3cab7268b2b8c6838a94a6871e1c16982cb06023c1a9a0c14b25354a369468aeea67f1ed453f533d85c64b2451e513f81e644fc077533b95d64ce63d58af09e6f298c79b864aa66f29fc56c8ae7152628dc5768a510de60dba99aca7925ae193a999c37d14f14cc61be8a80a64f0c6415252f98312294a973c5eb00b549965408aed147229ac173837725f13c4e56c8a9f24ca38da636caa300da2b32191cf1316a625643d7878d14fd0c7e56d8a9515c62bb455b83f521522dd2162c3230d7e0b1419184cb077a31b4993892d1cb64b9c1db83b926620e8c36682590f121fa418f533187264cac9308b73092e016a993c32318da11e4986c6cb07d94b962e984a499a74c9c85a47e984fe066a3b0d2610fd21292191c2c509964b9c669865d18da0c8c59983630c2a0ef459c92cd0745185612f825904890c8e669865d058a132c97383b7077231b423c92e50b1200fc30a84cb0abe0cbc19182450ee61d82972ccd318da11e416283b9076e132c97292e707c64cc42d68039020204ac986914d871a0a048a6533189960e4c995805b092a12dc2af811f0b594b961de83b909961bb49538b01065e157c0a892e4a4c30e4c2f4805a99a70ef41dc82c518da334c72d930b24c14cb653182dd149549866368cd31cb60f6c1e582c507720edc2c1858f09c6137c2c684cb25ce4984956530d901a4c341d1526189960dd4349839307224c64995805b02de030c3b9876f092a320c2af86d3065e0c8c122817903f6063c075926124fa48bc1a38a4a99a70ef41dc82c518da4cb45998cd3261708543764cd3a65a0b146368b3308f20fb436786b5257e0ef41db83b909960f2c97383632656132c3498cd3125a0e8a95ece372615334e12f8259071a09140bc92bd15b22bbc5738a3715c2334c53452bda57a49ea996c2c507720edc95f932b09964cb42af832f164a4ab23b0c771048a47743b0932f894a016a996c2c507720edc95f932b077a054495692a716021ce402d532b87260e5402d85e90e861292994cab30b762b32993c5e300b54b9e0a892e6a64b2b7c51a902b14cd4c3602c930ca647016c924845b0dd54c86573931f8f562bb298ecab714a629ac7718a1ca6371eac57353198bca3b926d6c27f1b594b6e197855e8c2f053402d432b96660d8c78a431f86560c7c12242c598da0b1432b8617254e4b6a899ca7714ae28945418a3f14de29ec5398a09035616ec89952dba5b64b7298bcbfd1e173c2c54053158a921fb437352dd89964b72989c2e720554b7622e92dca6232ff454152fb95a62aa452a90e9143d185e97d905c8c2b174c30b861523ba016a987c589007d4bee97d81510baa1fac2f4805b261b10dc8ee530b95464c263d88aa8a60f0aa41518301012d4c16094812b05514c0e17f92d8a60304142af52ff9c6e29c297ec27d0551230e18092d8858b)) (q (ReplayFast.packedGroup 6 0x1cec882530f8b0a4c3a997cef1066d4c6622d87390dcd4c362c184e4a5cb139427680910a7d4ad685d8e5aa51b05ec0d28840a48f115c02d4c97807a325a72fd305260d38ee72f924699a737c419c825f043525e65718a3915da4c4c535465d847e0dca162c2110812195a139c23f066d03ae21c86b301d60b148bb82728caf132c02d81030abd09ce139928d0b1a10e423c86570cb922863d48aec8cbb1ad41f644398cba228432b827308f210e42b0897907da0f2c34987fb0d9e2e2c6694db186c62ce24bcc3b904e610e44bc8b33077a4174592823527b125e64508657077209cc23c84cb01d610e42af810316660d8c1f692bf076e0b1436789790fa510a65708a3708522b62669d2eb19a64bb471b8d750c9d334e5708a3715b236c452849798eba25e46894439914209cc23c84371142195c139847909960fb421c92bf077203ac634855f0b124a346698105027e38ea669c2c51142132c0758c69076e4a341dc855f0206334c401805b253f1d143fa528d84e611e44508657099603ac63485890772157c1f68439257e0ef42b083cb251a041409f86331e1e1a4c94f528d914209cc23c865707da1b3c1de83b9099603ac6348589007e4c2c2b083cb0d264f4494646578cae19761398479114210da32bc0eb058a45dc13992b50cae1974599905d13a22c9411a87d2a5ab0df47b452b58cae09cc450856107961a4c97492b525ed4a7e974929f256b1ebc97f4bb79c1a09fc9d0465781d60b148bb865d01d609cc23c83b909960edc2af811f020600fc32b83631e2a1dbc3ae89790ee1195e1398479077203ac265855f023e195c5db803ea2fb28a40d58a5a9e6f1f044a94f1395ce38dc5514d8d896e4b92690cdad04fe08cc9f04cd38e861fd43b784a491430b1445080eb22ed2ede98592ac92f3084499748a184e6163472d92ad077a0ee4985939e886f1afc98641f5846a1bb2075c1f504e6152423c82c50d7e1b2c1db83bd07da163421b80eb0bce228466944378ffe4b52075c27303ea1afc23c86cb07da1634956827303ea1afc23c86cb07da160c2c68e5b09c6137c3668027077a1acc2a483cb0d262c948be8f0f042a08d411985f9029e0514075931727460aac16a938915ba2a5c5728a3b1ed229b450f80191c150c7e56887af14ed07d695a8437058a09cc2a5831f166607d49e1905d06470d8c5bb41f5886e09cc18f85870b262ccc0fa92b50a9611e41628322886f09cc18f8587166617a42f587fb086e016c3a28d2086470f2c349832307da1ad4367905d06c642ec6f8828124f225e49578ae1146e2944214c92b14d10c8e2d783cb0d260f7436186ab0a72437482e802706c642ec6f8828101320c540798bb70f62363218fd2b5277609cc23c81f5063e16b40958129256a152c2b082c507961a4c21483ed0d9e4ba478992eb064637c49494429a55a0f2c349865d07ba1b0c355842925892fa6075831888534ba401385391b5a3224780831501de1eac5f4431fa56a4ee20fad2b504e6163496282730b1a137c95a83b703ea4c6495641f5858a09cc2a58e5b21760a0413f858d07c6160c271858f09be0f6c95a85af07961a4c78093d7169a1d1413a821121ba09a419b81a1067a10a435b81f303ea4c84079878d063e254c4a88c65182a4de479b4429804e4e440758efd08524c7a9ebc2730b1a4ab495ac3bd04e6152423c83cb0d262c948be9367276e016c95a93d71b6a00e411a85ad27b33c3c3e953d78bd6158410a8b3324d64f463d492e8a56b09cc2a483bd26ce45f402d85eb0b1a2c9472d8215273d09ce13992b4a76b4ed452953cb812e25a29e1c5e30bce016a9dbc5d30bae016a9daca95154e28e456d8ad113d228729d9ca610ae6296a6abd3b7159931b65488a35149e2a8c5f98a1884e709cc6ab83b9077a45fc63692c4a5ab17a42f587f125171d1402d501597fa2a02636c2731aae09cc26583b920664f5c3f4c5e927a6016a193c3270fd20912450d367255909ce1dc84cb04e6155a1ecc2450ee21dcc31842738772132c13983d90aba40cc4504323864631b21ecc27307720ef48bf92c484e709cc7f083b9099615740808273276a16a41de917f07961a4c1ec86b70fae0cf493c84cb125a1ec49c84d759486062451448198fae0f7c80a43d98772132c2ae810104e64ed42d487bf077a45fc81982c507961a4c9d9845f07b20f7c36993d9067a0c9c40c805b1e6217e494f8d75246a391404d878d12b631749e193ca9aeb16bc99e878f12a6256c632891d1aea27fc4cf89c115d62aa456e8a5515a649ec7cd870d030620ec8028b629aeb4cf43d88a4f1332299c1c1928b1ae920662d785e30ba620645738aef15c24b545494819a7a22a5c572881915a54f663eb8272a7871ec49deca4f15462b3461e8a18a7670ee4265855d02024ecc13953b587c24ece80a87d684e7132c1dc855d02020ef48bf93d90bca175481985e900b64ef41db82c507961a4c3a290dd04e61ad435b8691034209740e1925527661e2429c8f13004e09fc04c80eb1dfa4ed45768a93154a28dc52883511a4d4ed63c6842927694ece35b8c2d0772132c2ae8101077a0f7c01f93e31a2510a63c6895312a2319458d93c7155e298c2148a149a274f7c3b84273a77a16bc1de83cb0d2609cc9d9817927860f646898aed0f1a4ae64a88c15268d) (ReplayFast.packedGroup 6 0x1724a0ac7a914713b9628c8ee48b931a4c3c685c9281e075436982f9282950162578610927b190449e4ee587fe3b9246bc95916b65094a09895318ca324c5f385bb0b7e1704a0288d7108d5056349895916b65094a09895318ca324c4ae882918622f9c20987a913f62a9c56885bf04521f74a038fdd28091726349878d03aa1b4c25e940f0b5e3b6c349895312b225746328c3116b620a421c9415283250743d4942528460be42e4542583521cb4339542386ea4cc413f8e0d06660cd410a81990b4e0aa22e4c95916b6504c4a98c65192625744148be7280e509455b85c9284550962d785191dca0fbc3ee8670a8472a9c55b94210b96444c422540792ba20a44a98c65280d508655383d325d2507e235864aa83b0be4a0bc06300be1a4c0f181ab139e09f40318061282e0ecaa0dc215007d506638284550b0a11faa0bc06300c20dd41be83b513a60cf41998215261e0b0aa0ac69312b22d6ca09895318ca324c61886d528221ea4529824d154d504e00a80130ced50464e582f320e9503e2d781d51db61a4c56a8a310f1a254458d92bd244a499c263940d14f22ff447c8a6304fa190474c540d8e065024592c2151649502659990cea44b161c912530d88aa11fa95ec7a915b5235e46b92d09db707543498edb0f62502495e92ad0b1a422c3b387b50b5229f2983c4c30a4a4c3221cc6930796374421c52bd946a2b7c56b8999137627cc1428aa30f1a254c4a8895b12ba31945ec891d10524ab43df9005159a0be43da8f9b14fa4c1c3f2872b0e5a4af4a038fbea57b0f4c2b892bc9f7f2cac26e8fbf16094c1e13f836106ea4f249098c4502024c1ca05c233033150263d88a3515be075456b8999137627cc76d86d308261a4c3c6895912b625746188b5b255a2d4c5fa8829200a2b342dd85bf0b820be4559940b154608a43ee86731fba06a4a04540b8b1a422c82b8767087150267fb94079f4a2492114c2f90b8216fc3f183851fba50144238925030e08a4117883103ca242400e54058b823fda968c1a524570fe433b508d87a61be432550058b0e20248464edb83aa1a4c95687bf0f6227cc4dd899915ae2b7c5278a35138a062417986f10f1e03ac4a98c6f24560934551493b85e61bfc49f9403107d09360c482f30f1e254c632864f138a11a44ac8b5b186209344ae882918de3b6c395893b070e3e94968493b85e6210c49d8ecd0dfd3b6e0c482f30f1e254c632895916b631bc4e28fdd128e3b6c802828ca457163489087d700ea48aaa01c085069e0a3a09fc13f280304640b651f58b0647d28a2c18922894ffe2898ee4a7fb0be417d8a02a7f729ec3928a7ca7f3275433853f78f6a29c29f2c7b5147d0d2e2eb8e5c83ab0d2c9f9871303aa4f949fb86390cce06545998db52042115479653f786961c4c0ea905ca7cb0d2c38981d527e6417438986390cce4f943e88f15047e2cca9f8c52d15f13c8e0c986391e46199a57cc4c315f110be287842f0a114fa608f855e9733290416e8a5886974fa49f993f10c721c049fb834b0cce06548e9434b95e21b0c577870127e61a4c51d8a5515060d2c31c866705e605e45cc53df8986024c9ef53f7a7d24aa2258c81f11de12c29fac35116c512c6211842508c212c29f9c65b08714fc69f492c4a7df020c17880d2a7db433c2ad87870dbe0ce29f5c23706654fa60ea93e78e024ab29d8d3b115dd4f8e72d8cf28cbb2a54542857315150cb6961805a84e716ac0758667065a1b0c13981968c5f040432e42738d86075411c92c3277645dc13987e70c5d4eee1c9932b872a016a961c457258509ce139917702964f54884ccf500b538ee2f48b6689274eec19a432d83aa03ac33384930b560cb261dca9507ea2ada2d5c27f1afd0cb636181970d86200c64b93e309861fac1c983950f12016c19684570abd124e07586670d86075424981950b56383423a846f1c7630ec1c9839504f61df45be932a987709fc19d854b02061fd43a291088b5709fc669854f0f11124e36181d51876065c36181d50472325c9f18393072a016c3a184570efa124c2d553e384e64eee2a5917698771754987823922ee0e4c1ca8c3b00b5075607593bb03aa18e433393e306564f9631c86c30eba4c9648286e886570cac3e852a586c62cca0eac63b03aa1a4c9dd8f3115de1b0c075866727c629549438951182a25645ad86c1152e2b4c9c18a3b15ca065c11f87d71e2a15842c6876f0eba2aa42658fcf254a3c8499252a58c5e0dd49529329871e0e3402d5325933e27fc2408457094a0fbc2048677157227342de8d0683ab07549414e6b835639ac5ae9102a5a7254496987b12651075636193bb01d6199c9f18f4f120a065c11f87d703aa43ec2a3854b1e42016c139838d06ea4c929f1c5a9032a2cca0eac0eb2776199c79886c10d861a4c0cb823f0fae3c543b7875d250e25444ac8b5b032e08fc7a7890503aa18bc1ba93e30aa20ce41409324a7c70dd47a78657071a4c963d893248c5f065c11f8239120a0ccc1398281020618ba0eac457094a0fbc20492d324e6075499453e18f622b7a9efce5b09d94f661ff83c8a7af132c2ac85570202114401f462f839209a402d443b8c6210ec3174273920a09cc0cb53bba55a1b0c07593bb0c72199c9e8c90516494eee13f93b989962f0a9d1d31900b54de63c3833aa20b)))) (q (q (q (ReplayFast.packedGroup 6 0x11ac7d544298e0e10a2931c35d031e09fc1514cc39986508a8b7c03904fe0d743e2c18f24c515f637986f90f8a27cc4cc8a9115460f442be88db165620bc476801b22dd07e6094930503f20a928e9c64123a536be320845d079236bc77754318036109aa17c64108ba244aa16c7af14f550ae3d78a70a8531ebc537542595b6508e54a8d0d154d505e080930f27da4ec60918630a747190422e9319220a195a96dc03f1c1a04a41554d478202157a306c27f1a8e00fa214c35d04f208540c7824482fb05f4214860d0e064a0a934cf2d0fa910a60be842925053b967cd8ae18c0e2cac24288ed045110a630680eb02fa07543699415085216343eb9121024e1ed401f836314fd10a60be933f03aa1b4c0be860d24d203aca0a841325b629445708f31159e10a41408ff702a20e3402d845b0e72398c971821516652b860be860d03aa1b4c075941525b629449348413244a2b3c21482811fee3b941c6838f0f064e8a214ca3705d62b640c48aa515c227dc4cd8a69276210a40d586e123c60f4c39588a5115631bc48e828d128e4f662678d2aa5b70ea45928b32a4d3489493484c701d618d2868c10321764f8a772c38f071a016c22d873925b61baa0acc031165623bc0ac4edb8e560fdc3384159960a12bc0ac460d82fa2282114cb05095e056c306417d83aa3b6c114817d0e064af20bec22903aa1b4c76d817d0b923b942c683a924be260a772c1d504524af25d2ce5b21a118d6320845d27b108a60ea86d31db605f42e484c30452163438180eb0fae0ea427291210a5a477a114c1d50da63b6c0be85c90d2608a45d286f10e0e1d9c3b48ed91cb618d483f8ee5146629341798d8e9dcb0754369907f0d263b949438b6508714a6651f89c5144941fe72d84c327be024c94c46358a4a18d4090907e974b49fc76d817d174a03ac11481d50da617243498ee58daa1ea4855899d13f628e48c0895916b650947728a5325f2509a772ca3923022574414895b123a0be44fd89bf133a0a14a1193f1143a346c0b190310762045477253ff84fe38349914ba581d6075498386d2845308a493f45c98e0a115425c83e50b1611fa114c1d50da63b6c0be85af04521a4c3d487dd147246044ac85c916b62e924cbc21f007d26360308063076517262d793ff24e908a62c182c282fb3b6c36a81d50da61a4c0be89ef132e28cc56a8aa124fe1efc38180eb282a4894565878d12a62f9c63787b51eb229eca0b8a4d03120bcc4e28c0d045e24ea0bec22903aa3b6c36984130d26172438180eb282a05f44ca89eb153e489456487b514f2263492fd01b167926363c6895b123a25645ad895317ce158471b860708c2497c126498397fa29e20bec70301d65054349922502fa28a4517878d12a62f9c3da8f59144a505c510878d12b624744a98c6f18ca271c4d289830e061efc36a8f9b05de3b3441f893f0dfe399432689dd00fa3f3c831828a82fb489438180eb282a1efc36a84130d261ed40be89db131a29c4a0b8a431aea509e4e282f92302254c6328c6f0512251c806834f08d23eaaa0bc7031e5a0ea413f8db316661d7410a94171cc505f685587030f1a256c48e936f02f9497e3958d3f890a19c2126c5611666134c3058607043e34fa0bec78d12b22d6ca12941312a62f9c7ac8c651926256c48e8c310f6a1efc36a82f9049a3e6c77283750fbe0e1c1c1925f0ce215840be941d890a181aa0bc5510671505638184550972164423f541197fa29daa07c4b908fd497e1d48a3f147a0a047fbd3231dae497a1d4cf2d0fad05f6421882d05f21584599860b13da087c1d4801d1fee05f40f245c983aa4af42e49414a8132e9c6bd44418ede11022e4c5c90452075476d86d30d2646044a9895b18ca247421c936f1b3a46044ac8b5b284a504c4a98c651926256c48e8be705f21b5420987a9215609345298f9b1eb23b941c387df284619c43828455097211fc2b08607090a3a9a772c95117b21ed44ae88290fca501c3958fbe8b930be476d81d50da612f4a0c86930b92175c2e98ee520571ea44fd4ee59b3a1e3c4ac8b5b2826254c6328c930daa4aa43d4824d00b6294c10b8e0d04fe508c199902b071a29aa2e4c1d50d261e3c4ae882912b230c476d86d304523b942e45323866a0ccc080941a9dcb1a4ca0b94108b9317246cec7a9154d1726349878f12b22d6ca09895318ca324c25e94190daa367445785c9280d3676349878f12a22f643da895916b65094a09895318ca324c4ae8829182a2f9c25e94190daa1ea41268a5328461f943958ee5156e508427c911309ba2cac1d8813116091726a11824d14a508a60ea8edb0da616bca0785c9244a08a493984c7281a4d82114c5af244a08a451785bb1456131ca0687b5144908a634982f90f1e48941148a9d0b762a6426385af1b3a131c38185af0f6a40ac5388a5b0502502410a83631dae0ce41c68149264536761ba837d070629c452d82811dae502257ec95b123a254c632816315fa18442308e6484532574414895b123a4894381822900ca018446bc06313ce18442b08d9d076908a634992250e06104c46b895318ca24944ac8b5b2826324c4ae882918622f9c3df86d5049a3e94114941d1491235e91286930826235c855c7b5215550761ba837d14ee09fc2d48ed7166517262e4927ea8331c1407594188b93) (ReplayFast.packedGroup 6 0x506410b83390c1a155408088a0a44b2b7451d8ae512b22d6c4e0899f13fe29b45d38f10a12f14b490d4dfb87de19da661c17d03aa2b749698cc31bf63a9c19e8aef0d2649ec52a9383212e1e3c5b18a3b12a601d4632843922421a4c9c1878f12a61b3c54b8be718ca1efc4cf89ff1552417436a922515a64d8c2b89434a4f7330c969817d03aa2b746fd8ea724e749cc82e4ea795de15842c685911e5a4d8a6fdd2d319860d941b18dfa99874b4c8a18cc31d1e397e0be8a8315a6075456e8ae515de1a4c2b0858d16662aa410f878d12a631949b18e5f1ae649ec349878d12ba20a44ad891d12b22d6c4e0899f13fe104c3678a3b05f2494499f93b102c20d0c3088ea707614ec668f8b2b108623b40ad9404a6c72aa45418a55067e4ec272fc69315de2aa410f856115061efc56e8ae51cbe49ee7f88a969cbf2b4c3498aa90f1a2574414895b123a254458d895317ce158456e89c1133e27fc20986cf14760be447c8a6d1cbe0f4c57e927b09ae287c0bc80751185397e2b08e5f1f3605841a186110762121c1bc8ea786f63a9a72fc27d18ca20fc49f86ff0c9a05e472f4cc3a5a6450c0be8ad315de2b940ea8cc301ea1f149c1936319e21d9c3eb536394aa1a4c56e8aeb15de1e3c4a98c650e1a31bc4e0899f13fe2aa46b982290aea347c88786cf152e0f446d192d1830632bc03e8b26a21f295456e8a3b24f244060c4910084532bbc57586930f1e254c6328add1ae62954386895b123a25645ad8c3118de2f9c4e0899f13fe45b47ff82288f8b16a43b38f2e81eb05f457581d515ba2b9457789c1133e27fc34985610b1a164459985930b0e2aa410f8ad30f1a254c4ac895b18ca31bc6188b5b123a35cc07a8a5527063f3c8b68229952e1b3c51d818924a24cfca0181179a3e2cac8da88d3164e23b411485bd25a103d6349817d15522bbc3c6895317ce1efc13f80f5067208cc5a78dac81eb05f457281d515ba0c6c554821f15de1a4c3c6895317ce31946b98285221e09fc07a81170f8a1b4a08bc2850d261e344ae882912b624744ac8b5b043e0c6c4e0899f13fe104c3678a3b05f2494499f936302c2045c1d8807506ea34829b1cd1f16563efc42188ed027a08a299fc7270ce2122c772510f933e27fc88784dca5a705f4578933f1e1a4d8c57887ab15d604ac96953b18d2629549c1878f12a62f9c6378b4b05122a5c0c486cf14754cfe0ea817d267e4d8e57882c324dd4cfe5788add15de1a4c99d87af267e2a0a65ec17d197a2bba99fc56115e227044cf89ff27461bc43838ed9174a04a4554878d12a61f046c88a5502f21a0a969ced927454a0e2c387d10ed24ec458c52678b0e3cba5f1c64f17c600d292fc25f06692fc65f888249e8f08441994ca98b1a33c458bc7d116322c5c08e924d2241324e816912091433b6439d8f46864b32a44a9417d864a4a0c0ea8325114205f493392af20ba1b3c3498c9309861634797876701d616a43eb833d0f6211ac5274c938f1a16bc4a8925f12b6247460a895318ca1efc3d88c9313e62a8c9678da31a1a174411692d2a4cf0c940ea92af064a499c82e52d3959a3eb437f916d127e15d441f526791421a4c0ea817d0d9e0c9499f9267098633cc2ab8e251e6204041dc876709ca44842d480950f1a145c96952678d9e1a4c92f8f310f1a1ec44a98c6519261efc4f98acd1546368c686822d24ce15d42b88faaa67f15842c6878d255e499e4a98be724be1ec45a58aa2a4bf1ec4548432591420c94933925f267d49ce38180eb075235943b7930ca4cf0c9493988a0864b499c450817d03aa5034192936324bf1c0c0758ed724be00ec01e930d0ebe50fa76bcb330a92152ca1b43258d261b3ca1c870301d60c9426187d70fa2448419e876f024e4c341d4803f06c64f94235c2ef130d0c9636a87bf0d9e1a4c19287b51312274c5378a710f1a0f446d1895326d638dc632846b1a190c9634994390f1a25445ec943d0fca0dd4192875d1ec50c9638183251fee3b5c01d943ea87b1c8ca1e803b007a50fe320925aa87b1c0c1928ff708ba4b8aa1acb4b1a1a2e242ba9434864b1e1437483250fad50ee80d87d8a8731c0c2b08b330b1a15242a5878d12a62f9ca1d943786c6085498587850671503693388a102fa1b3c0ea8693286e2b54546878d12a23054683940d155d50de34986cf287250daa1dc7b51d0d499e93388a10b5e49ce661933ea4cf0754450817d24e650ec9129266a87716bca06c4c7281a4d8a939c5af24e650e62c682c2a4e71a4c367870301d650e4a1d922524e550ee349878d12b22d6c471895317ce319436a87bf0d9e324c912943b28661f748558bdd15320f446d18d0d1eb24daca1a543b950e16ec54554398b5e1c0c26394390b1a33cc2ab84e52242115428b83a9205950e62d794378f1a254c5f38c650daa1efc6498cc30f6a29bc53889d307a2368c5a58d0d26d611ae2359435845a3eaa95ec06500c21842661c703274522869568cc3114143262618e690e0e3b6422e8e5b2191330e0ea92bd2552330c34987a915c61e344a9895918ca2d6c21c8daf898611746d781010b1e1572a19c06500be277c1fa8424997b1a4c65e4cc399862282a11c1bd00b5506625d941899871b540ea817d0d9e1a4c3d4899d13f62b6c54a8aa719860f446d1878d045a254c5f38b4b26d6)) (q (ReplayFast.packedGroup 6 0x17a425f4493807600f46ca41fd83fa1b3c07a8737197a124c7348e3b166a3b5e599859104f24ada734c5871ec5124e07a8737197a499c24981fd0d9e1a4c3c68951182a451c8778e5f0b5e35a272fc7370fdd32f624981fd0d9e03d434987fb0f1a254460a90ef197a45dc2d785e5228e35a66b48d939a0e2b8a6b4cd072859339e320845d22fd32f607a87eb0926327e96e82c28dcb1ebc52b449381ea1cdc24987fb0dca1fd476b8b348dcb1fec3724493825a03d439b84930fe21b9639b926a89271cdc4018b250926327c88081010dca339a64fc7371de2327c372c217169a45da249c7eb274507f609681fd23a604b40fe86d301d603d424987fb282a2ccca1d4493825a07f407a87370926440408086e50bd21dc407a86e50bd617a439b87eb197a339e3748785067532f610b805a892703d439b930f1de2124c71d8771a7761fc2249c0f50e6e1dc401d8455275a1bac3c187851efa124a3b8c0f5007e040437287eb0a924c8c3c28f0e8dcb03d48bb93bb08b60db6265855e83fb03d439b8b2503fa1fec71d87ef0fe217ac1b6854916690db6673805a83fb03d4592873703360db40fe8e3b0fde1fc42f5861500b507f607a8fad192e2c941b6819b0ee2084c5a682c282e31b948bb412d81ea1cdc09684c302e21d9c76c87070e0a163c2e48cbd077a0ee46c94171825a03ac0b881fd0b9300e49ef41fd8d9e03ac26180f503fa00f422a858b2202397a0fec03f04f210a439b8fe5031e4e041228213039a07f4154845d1e5107f6048802503fa0a547844171825a1b4c2e48171162f41fc01f417181ea04b40758737164a07ec0b887f10fde190498a41fb898649ec276417181ea1cdc0b8917703f319044ba417181ea1fac96e412d8d2603d458b8ff70e6e39a43b392670f1a254460a89531856319438287071db21bc491286cf0a7249e40fc942524e60cf49479267228e1fc43f78d690b5e17ac27c809b03f605c409685550c821bba0fdc30b03f603ba947c4cb24f711749a741f98e0e3b643b3873703f21fc43f785491ad21bba0fdc1fb055549e639b93ff24d70e5493087eea44b03d439b8e690ece1c1c912926aa4e71f1c3d7938ea4d7190422e8d939b261bba933c5e50fdd489638287071db209fc1af8101191206647a082a9011a0c626cacd95007d24f6265893ca28f2adc887c7af14e539a607a87371cd144060758737007e115498692e30ede1fc258bc7fb162d43bea148a9483f304ac3c281f89b2b11546ca50059eca2f4c4578bad1a553df63f58f7d0abd3fde07a8fad90061cdc2ea87ee9dbf50ac5534ea780fa277272fd34f2241381e588859316832d043ea4daf8c9a27743254835906a23426b3c52d09c9330e1778a4c997b040476f860c974b131c13e8f9f09523e342f185e701912c5e6b38d649213063c01f48c796ae0ada2bfc913174908a67038e5a83b300c4486857e83af0b7415a41d58242048c152417d94121ebc50e40f582fa32f457781d509861634747833d03ae1d9c07580f514aa4e0c4c340f5997a07542c68e8f03ae1d9c0759121098603d41d48451269d075e2c68b1683ab05f40eb86cf152e32f466185af03aa2b745728aef1382267c4ff869315520f440ec8ad31b461e344a9895b18ca24746868f9b1f5a08b468f822925a22952114c1d502fa2b7457281d70d9e2a5c5778aa90d26330c65e81d915a61e344a98c651a1a1efc2d7895b123a3eb46d1822d133e27fc7cd883f127e1bfc36a80f520b907662d790050ba24e0c8a38ab883af05f40ea8aef198632f43698daf15a6104c51d85af15ba2b944e089ff0d260be43c7895312b2256c4ae8c6516b6317448e8829087208a426684c30b1a13b474784e500ea0cf42968a1f02c643e448490310c1e035c0688139049607640eb864f0ce6122446383d4845307540be8aef197a36bc114931124e632f40ea817d15ba3a9c72f422982fa07545778cbd0da636bc5698a3b05f21a4c3c78aa915ba2b944a98c65087231bc20987bf133e27fc07a8a5524f206244e2922508d20a0411486d51fee24ec1ba940684532bbc51d869305f21e3c4a98c6f221e08a27fbd4151fed03d665e8cc306c21f1459985490a9603d438d94369b5f28ec56e8693200a2954179879312a6401452a880918de257c9338a82997b05f45788f0d0d2605f40ea8add198616bc65e86cf152e43bc577878d12a62bc45728c652202203421c8951182a36bc52a9383279e0d443d58aeb0986178c2f3805b04ee1cec10b90191db2163c4c350198efa40643754daf8d262b743678a972202130c6d792e51cb610a499d4daf95ba16bc54b8aef15a61e344ad891d220231744ac8b5b247a287c17d8d1b02c61584307912100ea035c20e8daf251d440655483d124d543be65e817d19861b3c54b8ae50ba22ae457785af0d26366a65ec17d197a4e621acc3591d7932f60ea86d3082605f451d8af1198616bc56e8ae515de267c4ff8693197a4aac17c891b12a625646328c6f16b610e4457910115a649ec69f8a1f27e243bc52a4d3f9a36058c2bb85791a7e183a93dc5af133e27fc554908d0ae63e6c3038d3f965623b425784891a7d44065778add2556254c57893070ba6175c02d8693155249bca0c91011c1a49ea880cadd18de28ec57782f91382267c4ff8a5524f244043e0527b84fe) (ReplayFast.packedGroup 6 0x2d6c217812d06b21eac30dcae3152a294c55b8bdd05de1c8c89e8e1886b31e344ae882912a22c6c4ac8b5b12a6319456b8adf15d2293c5668a9115662f74177872306ae1fd489e8375244a16e430d432d885e0c6c09680f50d261fec401832d0b5e17941ac82850ede1e344a9895912a2256c4ae8c6516b6305448e882926de344c20986cf1b261eac4ce89bf15c62b6c5538ad1156e508451c8f9b09f20be49288bad124a2cac9cb8fbe924b1bdc4924d938f1a256c48e8951182a25645ad895317ce319456b8adf15d22b345518a351566309484682f9200a134a689c6930f1a254460a895916b6254c6328c8d22322c5e7478a8c8edf09fc07a87eb0bca17ac2f4876701d61dbc40184c30f120f1c02d8d8f25ca11fc3678b171c1a08446894d8f8a964ad21acc0f5065a17942d787fb100604b434983590f1a254c4ac895112b631946378b5b182a24749b786f508261b3c7a788770f5626745718adb154e2b445298ab7284228e49e38e550e1a2eb49ec487795d2293c4dd8999154630943e046f58f1a254460a8953191a3fdc32e88770f56364a1acc0f5065a17942d787fb100604b434984cd1bfe254c4ad8c6518de247493d84130d9e0d6420984cd1c423d3c2d787ab133a27ec5688a5314724be438689c524fa1bd41ea88d100620d3c82d828e86b33d3c6328ad715be2ba452789f3133228d494988af1b1e062437c8358a4f7489493cc7ab257149ce3938b610ced48964a88c15259d0cb607a87fb0eba10bc0968693227a0cb420986cf1bfe45bc71080f512b22d6c36784130eba44f43fd86931aaf1eac4ce89bf13f62b8c5358d57147145be4ac8b5b15ae2b7c4f989bb133228d45338d5785c6502238cd13d0e32206e943895916b638843d58ae314a629ac51c8dc30dae271238ccae9149e18361a89390865b03d4217875d0ff61d9c0758803025a1a4c369871910360cb46ff916f12a625644a88c6517ce2d6c60a860d1aae388488cd16d1fcb21dc3d58fe515a1355e61292248c1b131c5968e9b0ab2155c1c9832f00b61134306432d81ea130c19692e490371c6407a842f0eba44f43fd8803025a1a4c99e878f12a6206c7fb8c251c320cb65968e9b07260cb2612cd5715d1206e07a87fb0d2610bc3ae913d267a1c6409684c319e6155c08183bf184a206c70cce190f1d206e3fd869315ae2ba452782ef0f1a0d5c40d4c25984a141c89e91188e3303d43fd812d0d26158438c8dff12a62f9c9128e2122db1eac5538a9507a24ba27fbd16d1fee499e5748a4f13e626ec4cc87c1154545b64ca89eb136e2b6c54f87c114953fde3d58aa722da2a5238cc6d30ece03ac3ae80f510061fec217812d1cb6162c10f87191bfe256c62e881b031e38349318dad27020b5418580751cd339a43d58e8795a229ac55b8d95143939a67d68ab2903725744148951182a2c6c4ac895318ca206a70cc7ab133a27ec5718a9514d62adc6f6c95916b60fd433b8bdd0e4e254460a8b611c31206e5ad88030eba1fec349913d22ee4cf41ba8393072a37b440d4e218f562b6a6f6c7ab133a26fc4fd8ae300b629ac55b84811c41206e56f8ab3175a186a38cc58b1cb6163c36980f5165a3a6c89e837507261c6491e818f1b5a13846f6471980b6120410f8693267a1e3c4a9895112ba319458d88290c361eac07a8a6b056a026c905461b95ae2b7c5748a4f13e626ec4cc8acd1522299c8fc881b23c606cc36c442f81ea3fdc30d842f0baa185e2c39264885f03d47fb861b025a3a1c20986cf085e16bc2f286930f1a254c6378ca90c2e1c649338f4f0f1a256c48e936f12a230544ac8b5b12a631bc6328a79131226ac53d8a7d14ee29cc5388e69144a28fc99a8f9b1ae62eb437b92511caa133c9d846178f1a254c6378ca90ac22ccc10f8bdf0c2e499e93387b915ad499e3dc8a4f146a062469446179e9e1e344ad891d26de254460a895916b630c44a98be718ca29e44c489ab14f629f453b8a7325fe29c45128a3f1f360f4c7ff8bad24a2045a217c0f51fee186c5b48e87085e04b49328b3317be087c3678ca90d261e344a98c6f0fde1c8c3a286170f72293c51a895f15ad185e7a7878d12a230544ac8b5b131226ac53d89d314fa29dc539805b14e2289451f812f175a49447ee8fd0885f131c933842f1c7645dc3a286169d0f03d47fb86930f1a254460a812d20fe3a1c2d79273259d3a3e56a8d07155d1c6659a87191d1d49ce3dc93489daf2ccc38d8ed69d0f03d47fb861b19521a4c3c6895317ce04b493285611d0d49ae1e38e4aa4cb1fbc3aa8b349d0f3a1c3dc922595ae2a8c5a58a909d0f3a1c53c507f898e41fa30dc12d258910ee25e85d508764a24299861b023239728e9c3970fe145fe3a29230a203130c83fc5e524ce38ec8bb874500b617947404ff7825a03d43fd92c49a7f2b7c4cc8acd146a28644578d3e9fcb2b8c5538bad15b635cc4fd89bf133a2a54a12934707ea2f741e886f70b7a19dc128936b10893eb65668a1914ce36560b191ac83f30cfc235412d81ea07e43b3812d19ea1cdc5a687ee825b07e407a87370ece499c38186f1025a1a4c71d87ef0b5e17ac9a586cf1cd21ebc6ca92649cd34a6453c4d959692016a0fec4c30ab24a6c27641f981ea07f439b8d9503f2339a6cac2c301ea45dc96e81fd164a396c6734cbd9cbe))) (q (q (ReplayFast.packedGroup 6 0x33d20b8c2170e8a0e4c88281710dd517365a68745219110be07a917701ea04b41c9839500b610bc71d457f88b605749f48b0e8afb116c2bf442f821a04b4576876727464c6a096c10d01ea04b453f842f0afa2d545a6457d83b20cb2217c10d01ea04b43fd8a7f085e2d343f6832d0877097c73185491ec510be07a81d914fe0cb63dc8ae683b31fec72f415d9db24c62096c10d2699045e2b0855c821b10bc196810d0afa04b4710812d01ea10bc0ae85d512760cb4086857d0d26045c36984130f1a25645ad8d56822f04b407a815d0bfa10bc196810d0afa045c83f86930a861b3c3c6895322da25644718c6507b21eac4ce8aa703b22a521ecc9ef065f50cc4eb412d81ea10bc0ae85d512760cb4086857d022e41fc09687db0d262b5c56f89f3137626645518ab30f1a2ba4533895312b225441718c6516b630548468bad065e2a44367940914690cbe1fa8bdd07a2343433b82510e664dac37d85cc82bb03d4217832d021a15f408b907f0d261e344a9895912a2256c6328b5b182a247419786cf07b205742f5846b1c4216bc3d5843a8afb2f7c59987c488774dbc21c899d137e2b8c5538ad11472508453584f91f3649444928bad015a21120aec3d9065e1b3c08b80f5065a0434142842f02ba388407a893b0d2641fc18d87ab0f1a25744148951182a25645ad895317ce319421c899d137e27ec5718aa715a228e4a108a6b05f249444928dc3175a1c8c3fa837522263efa21cc7ab156d0f6619786cf0826045c34980f5065a1e344ad891d12a230544ac8b5b12a62f9c086907f085e04b456b8adf13e626645668aa315662eb47ac83d90b5e364c12687c487b30cbc36784130d2603d43c6842f025a24ec8b7432f822e1a4c07a832d0f1a254460a895911c6043483f842f025a186c197815d1c410cbe349812d01ea0cb483f81170f1a25644718951182a186c5ad895318ca0434217911902bb3f845ef8b32822f0434196842f01ea130c08b85d50b0630148fa93930aae040c08086d302da18c43b4875f08da1fd4706803f065e063c1ec411781ea0cb4654842f021a09fc83f8117087216bc2f5843b0d9e0574235c391223d10ee34986d30f1a254c4ac895b18ca2d6c62e891d08764dbc4ca8ad5151a2abc5ee83f51cfa1c9c33b809b16c206845fb8a628873045c07a832d195210bc086827f20fe11ac367893b02bb3884349878d12a6256c6328c5d08724fc418c8f3912d21eac0ae446b8d261b4c3c6895312b6319462e8e210877130c21c92e51cb6162c3d5818f06ba498c6d6938105aa0c2c0aec0751d0d045e07a832d1952043483f842f025a1a4c56b8adf13e626ec4cc8acd15662ba43c6895312b2256c6328b5b18ba247421c811708261b3c9f88a351a7e429c50c88af0b7a16e40b1815d0ac215dc2bc9121165601d458280d103520d66279867682bb058c4a98c65115e2574414895b123a2bf430884af11d623b44218b2b04da057208bcab309861b4c9728e5b0b16063c1ae92631b5a4e0416a830b00ea3eb2086c0f5065a41fc217812d0d2611ac1ac85af0baa1e344a9895912a2256c6378b5b182a24749b7843b08261b3c2be8117021a2b545188ac9155e292c92884f9175a1bd454f8f9b136e2654976860b0c0e04c42308e2e821b17542d7857d022e17ac2f4810d0deb15847f0410d9e9e1e344ad891d26de254460a895916b6254c63286f5196a04344dc8a4d15422b2c02d870d1ae6091c77284f4821b3d3c65a878d12b624749b78951182a25645ad8c3112a62f9c63294130ede35cc27c84d3175a402c227860b0c0e043409884af236a23b4510870d16551dbe54e8a431aea28a430586070e1a40340b084611d791bd65588a99155a263c4d88a2b1ae63e6c9288925267e4ec22bec78d12b624749b7895315ae2b7c5278999146a21dc0c487bf284d10ee34980f5065a11ac1ac85d50bd617a42d7907f085e04b436986f525163b5c7f0435988d603d4196842f025a1a4c1ac86cf250e254c3b7857d08761584933881b12770e448bb457d885e0cb41ac86cf0ede104c23580f520fe04b4349857d022f1eac08b8ada8edf1c6407a4117a50e256c48e8951182a25645ad8c3112a631bc6328f4f0f564f1c4ce89bf13f62b8c5538ad114a62adc51c94210e1a494472a8bad00fa133c04281168afb1a4c943895318de2f9c56b8a4f13e626645668aa3146a21dc0c489c50f7e3f847ac8b33043e24ea1acc46b01ea0cb483f842f025a1a4c2a186d3039e0d642fe857d191a1dbc7104c8d8b0e3f823b7c76f0f562a523b7c78d12a645b463287ab133a27ec55381d9a84a50841e886f726d607622becad715be293c4f9899915462a44559878d1b460f441fa895312b2062c789936b18ca2f9c4718d0d20e615f40ec435981ea10bc1ac87199fc22ccc38d8db08c372b5c56f8acd15462a4455992cf07ea0f446a685ff1e250d66349846b0f1a254460a895916b6254c63280f5065a41fc217812d06b23f947fb446b81ea11ac2f585e9065a4424217446b8d2611ac36780f5065a32a4217812d0e321d0c9dd917688d703d419691011952130c217812d0d261dbc2ea85830aae0ee42358dff12b21eac5ad861a88d72ba4527835108d51dbe07a832d220232a409686930f1a1dbc2d7927919191dbe34980f5065a32a4880878d12b2) (ReplayFast.packedGroup 6 0xc6c96a4d5580b23552002c243000935c60428d70a78f018403183b49f731c247dc53bd810a15d47ed53ad8b7a4e9e0ad860aa5734ae4766800301523f42396c3850e5a1f929d1c6951eb23b345d68d1f10864dee39481b30ce50cb6688832ca5db1bf41a3476f8e021dba95cc6951eb23b347d58daea31f1fdc16687450e864e6a8b7cdc5067e236c57651438c723b76384866125da198a72ac3ef231d1f2e3e58edd1e5938969bd8a649a23344495c8099100a49e472a8f630ac2161c9c98e85087a46ac7af9142887b20147b18587272610f429b879c887b20147b187030fa62ccc93c858727263a1411d823f067a15847128bfd0f0210f416a8ffb0f6a45ba21ec7a7087a081a9cbc8050c764bba9c9c5910b262ccc58c87d304763f7e3c08ee9097d3956688905c9c4b29dc5398a831412370452b4df994b62a7454c8a43141a40e46288ee29a234ae459f87f90fe6099c71d9233073634440a185871bf22cd2688d2b924f2076414880990ff21e743cf82d5167e1fcc133837507360524712878325de344416a83110a6e39547ef8a7b14f228fc52b8a2512560f4453752ef9c321c4c6054fdf9caa3f7c825c7b9149d3f7e19f87b915ae2a446938a349cab39545504d119a2229c453b8a73147e28245908a569a233f7c68882b5115631743dc93bc9fbf296c51e8a611fbe281a688ceb11a22412c3dc8a18a0970cfc8258af315593ac67588a989c4b38942af85910b262c641e392ef16714e4634f8a38a02f2b4c50f8f6914da28ec8849016a44b4e2c7868a81244a2a9a740c7ef0fe638ec3a28e80a7174e2c5544a2f94c223e4517538b94aa2bc49498ad2a70327e410253638f622a8a9a5c19327014cfe31c8e5895e7020c16d8af29a3314dc68c533d93b228e299dc53526294cd60c9830d039b081c101827703994cc629a830f0f4d4c6e31894010ab540f631c87010cc2198c1dc903ca62b0c443d3530d8e2e1982983c2d705c2281297fcd8b0ffe3d7c29d52f38ffe4b4a976c3b923934d9c8e486eca5d318ec330491f8622247a971d36d14b628341708a9d1532296c50692e1a02e4b766288d82a5a70c0c3cf4d8385c2360a968ca4d1466285c5f98a8ea58f24c44ab8677231b05e48c6439f86ee0b8405283f5073d4ae69cf8c4925893a062638e8100b54ade3d48ad2a56b046c04b52a995e24a6e50f8dc514a94a663d78a52a527371450f52659e164994786928f95e24cc49705289a4ea43a450e52659e1a2a9a8a1cbfd262234045398a7114ee28242dd90e89fef1ebc7f34e5594e2395454c4fad95a637de3d88acc9baf11f423a878093071a7c5184797a15a2b4230bd275268d026607a8ff70132130c6eb858d0f2e13a49d384e4813303d47fb89830ff2185c07a86cd013132b67148a1281334a247fb80f513062cfc3fc87f304ce1b2c1488b69004e49942c99233073632b40a180991bee1e6c9794df78f4203a429d498381ea1afc07a8ff71306201c8a1498381ea1b3407a86cb01ea3eb49448df70a46260a7d6c0f50d9a03d43658fad250729ec7b7c7b515c927a629b8f6e9307260c5fe8d0114e228945378a7713d228227d6cff701ea20147d69143a506450a7d6c0f51fee2014944869313064c447d68bfd0ac229cc5378a771ec60fd42dd93fb1c9d39fe52a8a971cfe28ea7d6d31117fa29cc5388a6f1f5a29da944c0f524f23fda93ecab31fde2b3293cc80517be2ccc837526795022a9c578922595a2287452991b5a662412a3aac755143945be5548e29143d45b626185830a4e139289fc3d1152d44660bc807525b13fde07a92c518923fdc9cc510998a223e2880c091061e14bc89f50c9945629141758d26a00b14d47b74df7898e37dc2844ff781ea4b1462492a89fcb09f46514fad8b762cc279cca7b1ddb1ebc5714ee5867e349a76bc7b5155137de28383bf1bed3af6551872515513a9e56f87ab15c53a3e5408a95147204b45354e55950a296c0968a289c5f130c2c68e249c331c742c887d09bff2da402d4df78aae37dc2af4db1814a365617282b69b272e3445c4d5786ee412a6a6c0851d4d34fe3dc8a349a2729dc5388a3f187a282265ecacd02c6286265ac193260532361718a6696bb29dc52b8a731b2a28225a2c057258d2c3e02b84572601263e233941e9277063c9c049278e963bb2489c45b122523b68bf87f290ef11545a24755954e343c529432b8cee09ce49a88491a0d05c63fd8ca8825b0fd4086c8f916ba356a07ac10d01ea04b419582730bd217ac0b8875510ed22be493805a82e305c402d4877a21203d23aac0f510ee0cae389832a84e7043409680f5115e23b443b863b04e61d549dd87f491db03d4086812d115e38ec43bc76710ed22be38093a286571fec19548778c7609ca40dc717193604049f1476f8c724c62096c10d0d8203d409685e90bd617543b787130ff62cd459c8b330b2208ec25f87c5a5161df23b7c0f5025a175408686c10ede4b14249c6390e6e1c042498cbd27151dbe08687670eba4b1431c8e66825b04349f980f5025a1c4c59a8b39166608fc37ac63b0ccd1b4e0ca8e5b25c904b607a9177021a4fcc07a92c50e6e1c04096461b99e644840a4929a825b18e495386e92392199a086c0f5025a1c64086442f96661c6c8fd410d821a03d4096842f169a4c840b8c1710ece)) (q (ReplayFast.packedGroup 6 0x3324864c5610585332616b83831662332448d89770c0e4eb439687e50e56210c47584af222a23c458d91b0999323d445389011ffe40048f184f503663322839d27515a22adc9448b3106123abc54a504b9e1634663d48d189aff19046bf4d1995ca2aa455c8ad315ba15cc6e28a1f1a3229b41848eaf152e0fd41e886971696316c73f88f111ee05e43668b8d11c6322c21181a1002e080a757c6cb1d5d34665548ad31b8a287c1a8857313fe27044cf8ab905ae3f6c9de904b123625ac9d687c706a6346437c8d1f0b72210c0d9837f23c6229463786fd0511346603a8b31152e181c305846502aa34ac68c8489090a28ec34c8e4ea0972aa456985731fb627fc4e088f5113649b47fdcd4d05113c2e3c581d90fd31ffc71d8f0b0bd61fa26a3c45b1a8e05727e3c7a915513c2e3ff93d318374cac3f9443b887628fc68885d524f23c2a21dc43b24f2306c688443b9a2217547fd41d9887629fc9a8843b03b229447e3904315d935ae0b182e11b0635ac8d650438ff62f7c5998fe7a2c62cd27e3c43b25ed3bb631c904293431214695443b83b210ec5268a7b24f23bb221dcd1103b210ec51f89a124f22a047868f5b8bd217ac7ad49a194ae29cc5388a771a2216bc93c8a81271e1b745048f0d0b5e17a42f587ff00b610f43a282591bf226845378b3114f110ee0ec843a9edf28545318ed79b7620dc6c1443b88763fdc93c8ffa887734442f485eb0ffe3b5c93c9013087a1d1421d904a9daf1ffc68885eb0bd216bc94c84d91dae3d6e249805a9daf3b5c3d78e8f9d1e2ada76bc7ff1bf21b2c3cf82d50f5e2adc51c8a6b143a06ac0528f049bcf2c6c60a900123c613d4664c1b113a907660e98a7f03b24d443d78aed169a1d143fd87b915ce32b621d8b5483a707640e985d5250607640e985d5195a29cc54182852712161c40387d10faa090c1b58123199229bc3788a7111b21c0c53c93fb132533264038cc8995b07640e985d5195a201c2c387d11ba31c0c82e4cc98a623322656c1d903a6306e2ea8ff6964333ec50a49e984ee50124d0c6bf1f8e23f63bf88fd0ef1074e0ec81d314f63dbc55885eb0bd2016c53d833f15961ebc5718aa1087a0dd41cb8a6516420b5c50b88d90ca637e456a8a331a4e2a3a4b6cd0f143d245650f8dbb14d9124e1cb843d8ffe1d143f8436f92be306c47c424d862225320e9c1d9092616bc0e98a73150229c453b880511b229e41b7843d141209349a48a6f11fe0f4434b8b3118ca3d6a21eca7714e22a0c40290e90ac23d8c965436f94f22a042f485eb00b62d541ba839714ae2c845048df90ca629bc1e893aa849b1b2c4f4843c83a707641b78493050a074c5fe86cd049a3f9c4028f5f08790936142824d17fa20148d586cd087b10f482e424da51e2b420e9c1d906de124c2f485eb0ffe074c35f88d91b161e7c55b8ed70a6e0c441848e8e83a7076424987ff0bd617a41b785af050a09346fc89150ca6074c55787c5950e0cfc86441d38b5e124c1b785e90bd61ffc48a833f0f8a26dc5648b17151a26544f58a31123223fc481890707ea1a7c1758be718de238c5ad88290512251c83986771f82347c12481d31bce210a3e2c7ff12da16442c98b33097e2c6459c823b0f89245655b805b15b62a543a283d10d2e341c3f888ff04b2097c9628c651ba24062126c7ff0bd617a42d78ed70ffe0cfc65689a10a76362c3d086cd05aa24541268b17142a23fc6378cfa849b3e6412688f3112d32b6556805b141e2d541ba8fc293431ffc365879f05aa245420989a1049a2b2450a90e90ac21ee47b18ad6849b0cfc7cc8897113e30545fa891d09ea4dbc1fb896d0ac232b47ac824c92db1f447b186f112da34fa7ccc33f19f6257c50149a18ffe0cfc8d589a11ec61c0c39b8b3304f21de24d0c7b913413b5e5688a1d00b60cfc7e187451bc53ace1358f9886df124c5538ed706de236635f939686df17ac2f488050b5e2a7c46c8df9150a194c514836f0de21f4459c928b0a922ccc11a87b91cc62a8a329c8050ca537e636585371b152366402833f153a0a1450682ed02c637e48d58a2911b2257c378889f0fa224747594df9a6da37e2a03cfff1b5d124e3df87af14e629c49c78f0d14ee16bc8748a0906a21efc2f485eb0ffe016c3a287f104b20e5c52b92c505ae501c2498a78a80f2cc453786cb1d6e1de451286f111b15016366877889273f1c249540399f6284a773c533097a3b9a196c08509a507666888a7f0f5e34445768d1114fe4d440ec832c974f1a645d34d2b801234aa006c6990019500634d8bdc8ec3115c3b0515982a245626b0c6c11ac1497634b8bdc8bdf1d1c31e91a7190a1fbc2f7925ca7e720245ef8da720dd4fa63a388010fde18f42ef87f102a24976064869100b6097c1df86eea3630ad405680ab24b93f8e1768fe29f7f26347df41599eca0562695cf651a55382e34b8e0a801b00348d853e38df62f42369c4c30da51d861ca87609f870bb47e153df8072505a9c9c587272539ae1758e6a99a709fc6694ed38ea23b4a62fc6a718bd456602a9158a22f09fc88b49198aea24622bfc5e90afd348601e8d20999b158c666514b85de452a74ec7871d392e961808ba4914300e44504635899618d29abc51126ad49860a89260a7b313046a153cf8d2a1e4a91fc4f1247d14362ed850ca5ab) (ReplayFast.packedGroup 6 0x11aa20dc1db12ee1e2c0ec841b14aa1ec46ea8a4f250628f220dccc900023f1c0ed896b0f16076420d88d910fe2bc4419857323761eac3788aeb0c721afc354487f8f524e4443f483395e229b414087ab15d6371c5e1441b9f8e076c4bb896b19921e2c0ec8cfb08363d846ea857323762a5c3d586f10d8a2bac32ec6390d51106e4bb841b0cba4a4c578465d8b761ea43f2929114d628741ba86390e02441497b809b1735106e8d887a9124d0006000878b03b25014000941f1991000666481db12ee25ac48d8fc70f160764000865d082620cc20d46a986a2198c354866090671b1c95b441b8d8e2364419841a906b1ea453548339ec20d442b991bb0de249bc31c8fdd0cc61aa61e5817923062fb401a441b8d52341c597841a8d5316ec93a8a6d0502132c5e1926e88371aa42b991830836181a354caf114d64a4414093b88cbb00047e381db12d633243c581d90d521974419866d1d0d20ce7438f151b8a3c2c53546a98002076c4bb891b1f8e33243c581d91196468c336816305da020c0e786430f1620d447d884b01ae007c41989390d5119b60b182ed010602948d692f710c22c6c60a866d09f520d60e78643106a16ec7858a6c906b343c2b88d251ae2308c0b182ed01063d94468883501ad23464318c6f07ae23448ab8030919733240ed8977277a232a67dc8d9199119b633684f3056d232e8d887a911b2249a000ccc90d8e3f1c0ed89770002104c465853b1b1621fca0492cc91974fec4654b8da7263cba465c87f13fe27044658a6d05ae2f744978c6f11b23d841a885731fb6247e37e803491971e2c0ec828109962f0c46c92ac90ff16ec72840019f8e33240e781db12ee25ac48d878b03b20004062865d119623c45c68c1526ba41b42dd8fef237e13d47b2872d0fca0fdc1c1887e91971e2c0ec8cc91f8e076c48d896b12ee000432e8311277a46c42dd87e506ea232c4818b5b0ce6068467d891f14b133ee14082ca924f29ac0198a9491971e2c0ec865d236216ec39691bf018a190c8368927126a2ecc67d8fef09ea0fdc41e884710be232c057807d1ffe13542b883d6a77b4d746eac5bb1ba94d7648f8a96a59b23645784927a0da03140e78927236216ec7f791bf09ea3d9439683f710ff013441e867310fe217c0da8003015d249e83686431d52249c46c8f6195e249d46ea4927984615cc8dd91831ffe11a47b0465d9e2a247c54a865d23761eac3788a910c72412c49392a1a512016a000c1cf0fd2468c04182ed02c64a8447888fb171a30544258c0320da000461e80d7013e007c4168b270ce605d46e552a1a812468c69283cb11b23f7495051a3943e16ec6ea91a2a56f362c3ff824d0a7546c654b803314d9468e5038f0b8c764b3267dc3d90066273a41ac01f106a0f5a467d1a301a9185e1e5842283b73324785941f1e1633ec7e38cc923624adc6648fc7119e23d4611861711b20bac44d8865143a020c0b180d703b6372a467c8cf256f236456848cf91ea308c30b86430f16236448088f524ea1d549ae8d070ae21aa41eb88cf127146c68d892b691db1a4c51c93d30ffe1a7c71d879f152a016c6fc85eb062623b45b9539d8f564796548869f14693a1e9e987ff1c76500c8f24cfb999233eca0f878b03b2113c7e38cfb11ea33246118e872362185e46c8901114e185a8d8c8f523060f2c9378fdd8d7e3bb2743cfc719f63324a0488d911ea4d7470ac6bf281933ee3c581d9280a1e2c0ec8cc91e2a46c44988fc719f63f7474386bf0ffe3d7c70a86729fbb37e49ce4e8791ea460c1e586bf0c763e4267dc78b03b2332478a91b1113623d47e38c2319f63c544328fdd143a4f4c04182ed187a3a1c04d839117353f7649888f50ae637148c18fff1386280c1e586bf27a61ffc7ee8eed1c7628648f29251025e4fe28d8ccc9277a46c4a0fca5511b250563d48a52a3634ef46648fc7282a46c456988d9282f1ea456851b191b223d46118901114e505c30bc9fb15e249d430b84f500660fdc8d88a6aa82f1b1c47a940d230550567e393bd1992226c46c941519f72b44509835119f55056a0486c711ea4d74a06c3cb1dda4ab2a04cdc50f52287a9decfc719921e2c0ec8f15277a50169e987ff1c76404ca01c5eb072a1fca9ded3bd27f71ffc12653bd913621949fd8351277a500a9fdca1d0ffe020c17691ab1d0d4ef636388f51b8a460c1e58eed0f5628627e3ccc90f163f1c0ec53ab94520bac52d917d22053c563fc8e199e2a386480d4fc791b22a9c3f48fc6a72f38ec9b6d3bb00b617ac3f9415f82be182a9a8c15b0c1d4bde61e908109f14b2e0b1903102b146c61c182d723614a9647a886511363f8a94cc0150022004c86a528f8fa24a943e9528980aa17ac8b1c45d0cad412e3a682170c82346622e86ee99931e2c0ec8cc9085f20142178f2e99933c2c9448d191e161e2c0ec904b15e22b8c5538adb2522116c6e38cc90ac21574839c1010c820572664d27513f626fc4ce8ad115e22adc8398cc914d5346678592890f16076478591630bea17e40a78151173616bc68c8ab715e22b445718aa7133a26fc4fd8adb14d64a4466485611b8e11748194b9b85020b345cd82d2a2c73c2c8b1928994a61ea452a51639e161e2c0ec904b156e2bc45688ae3154e2b6c93a929122c629ac941c2811afd458e4fd89bf133a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e488249779e161afc000880b1f9225dc02c84b70746323c85281230b0a16249878e9911a1323e25b86bf10164cec0918589261e326c13c8ee8824718c409f816d0ab2048c763497780023f247858c8f214a44d402d89770b0a162474c930e92ef202c8a88977032a4f5a8abc21127ad4546706835f097646e289ad0a50d7e202c46850a58d7e405e40585350f39323e00086bf10164cec012805b04ee323c80b85890202397280bc2770d7e326c01f89e9032227e41004fc98d7e0004405805700aa1e746c48d250ea6162430f8c9b0eed3df631c82150e161bb27b0ce511e2b4b4456a4ea5a61a1984238803e9d3306545db499395ca2ae454b899315b93a161a88a549d0318ec4964d9d956e2b8c54a8a1d147227645354d8980aa015c8b14d2582060d2a684c10305020e3c85d8d01a61e4f5a67dc8070b0e36249478365203611dc5bd86310c564ebc29a816c8003000414185e50ffe3a02634d19512d128be4cc89bb13e621124cac995136e27ac42248d985b6372a450c51f1d49140e13b81bd04090e8680b8a82866328bc53b4283850649e4198939e850700041988d110bc60e8428188d9100a3a1414185910b262ccc9c984bf16321b343e9823b0efa1c8c9888bfd1e2a29ea141c4c70faa1f4458c811d0aba0f1c1418e988a07489498b84338d9a3cea1d0c3a1066241721d0c001066234442f385e311420e8480a850308661ea49c545038662000401385032822499468043a18bce178c366830707421e8a450c8051ec62ccc2a488a100b5140e291850292ef09fc9d0810110710cc62178331255920e692f83388c6b2b8c5298a39107229aa198c001066210bc31a864108ba4f0c39d91508c6b131c6348634866310bc19892ac923f1e043bb825b04f50cc648f842f12ee00041988a3b14aa2bc41a88a9705d62aa46938f6115b92e3621792ac866310bc956897700020cc45c68cfb0f524ed267dcb8d00020cc44bb8d250f5231de5538adb152a0f4493b4b8d900a33ea4bbc001171a25dc5548ad30d9a147c5f28f3b1d0a2014954497792ee00045c68e85100a4ab24bbcf7d00021b345c6851f17ca104c0e78f3b25063a1440294170f522a9c571899d143a294c56d8a6b13f626fc1c192a51f86246c4bb834d069e34dc2d7872d0fca1cac9654b8d9efa1b345c68c772432247c3668b8d18ee2bc45698aa900023cec94d4c778d9a2e3463b891f255931de8528f7d0d9a2e3495686cd171a49fc3668b8d1b3a00043668f3b171a505c36a87a9133a28745298adb14d62a544fd8c7701060e0c34b83d10ae215d47e1834d1f5634220e6c19d039931de4ce8a1d14a62b6c5358a9513f6020c1e8816307061a5c7e48c771f8623dc256834d069e2d4c7d5864a971b20145c650a59fd24a0c956503d91de12ba7f4c80523553f1e0d0817904013df600088d91ec34ab4198c4c70c723f7438083b9220a0cc49e1855e9e770c448244f15944a29e43708a569d2b0c3c8244ba58d8e4cd2219c51f098e02e418490490a0610cc2854503974a02e418492968743140ca1182cf05a21e141d0825f04ce3462749c21b066d3a1e183894c98c70a041c68c6294430b5c16f8a209ccf0b5c15a4e15810644d2703c593166630bc0c886629a6f131c2838509077e42942af4675898e19d4283437384860dca692c28101720c249084cfb9c0e4a3a664c3e10cc12fb6a0583329653116c5944b01820216b2493c7b1156500063c581d90fd2000493c8927255924e63ff84d8924f1e2c0ec8001123f09fc6bf49138e76085c92c48ed8c7621fc41987151d25232e2b986dc90ff00e40ca8b829067383401f810119a51c9625c84428cdb09fc7068f3b054a0654046803e8447199c075866280031e2c0ec87e900022ae467d81db8f522ada000ccc90f16076400082231e2a2b8c0ed841b8f562b7a0edc6392096106c1ca805b0bd21d2c489845b03b61fba20dd04b22f64a82111cae511b249fa000ccc90f1607640008723044619b420d8ad28cdb1c8c3928fe9159a1c0473342238f160764000866d04451aa690487328cdb1c8c20dd3d30ffe2dcc71d92e684473f1c3c581d91992236411187a914aa1afc419841b12d623d470a91828cbb3f74956441b8ae646ec378865d24dd088e664800111b21c8c57892b11fba1c0458041db8dde132c7be400180021e2c22781d881cf42ec10d40018f16076420d94050f160764664841b1e2a00040ed896b123622f47e3866d0826088c073869311da40f49ce40e785ae039c1a88573278e3f6c94c891f17b9039e1fa8f15147227640d58a1d0cf224d449b86bf1b164f4c3ff8849115a38ec3cf8d070566016c07080e70b5e0dd474a42238826088c349869f25fe288a111c3f50d5215cc8dd93ad253239445ee8dc50b7224bc49a8be7176621246118d711a6e3ffc269943309f602bc37e885b10be2cac409883d044606bc0bb46a98826232c535466d8f160764664841b1e2a00040ed896b1f8e21fc49386930cda23b42b991bb0f561bc435486391d0e37e48f2492785ae25ac45e892706a215cc8dd87ab278e3f6c37892991272370c48fc92f18de247a49cca27146a1b1432e4927855a2a5436287ff1bf22346189879e90ff332420d8fc70f16076443f8dc51d0e37e452c88cb8d7e4bfa43fcf1514d60e443ff87f30bd6) (q (ReplayFast.packedGroup 6 0x4e9453d4baba3be0cda5c6c52b0da21e725c3c5e919051d263a491f08ed307041838a011d1910de21b876896fb132c22e8ca696f31d243774b778abe155c08f8b0e96d7096c5b587ff28051e6e08183950bd6015407384cb04fe15643cd8c971d252dae12d87ff27a638ec02d4b09861e25824fcc75108023bfa3b9c3931aa5195e3a7865684b7104431f825a8b3300143bd442fa8160ce212dc4110b321acc4c9842f0b5e132c5918b8d0e6a37cc34583ef0342096c2eb85e708ba40cc37385611de21bc46f582810ee62ae452a8af109ea3afc8dd47738f521dcc4f4c38314d5096e12d805a9327127c2518688922715541e440e781ce0cea12dc749042e346212bc25b04ae1a2a30cc6190c3a1e722ccc4110b32244c67d89838c7a4ab24bbcab914aa29b47718a1e92db25b45544913882216644898cfb2559244e39a8d010f4f085438386e88b33104431f85988f373bc472e4773956e49d45358a5309ea20dc8f14599885e166495684110d661dcc2658d468ee710446c48721887603245be868a8b331044359863f0b321cfc32bc40b0d1116b6060817302a5166621784110d66166426587730e420efc32b855f0e82040434585ad04ae11f423a877a8ee7155c2ac81030ed30efc21d45998b323b6408087538996301a390c42f192e1044359868d0d121d044fc84cb0436040c591932e8c67102c584462f95522a5c52a8a3b143e2fcc56e45999b1246a402d458588021662238c5bb1756375221dc68d13f21a2221bc49d09321a22208c001012e1754688910b100238ec9dd4327861e2e1a162c63b0f11037e40586cd2675025e00080970ba234442e884c70a36142466e880b0f3a1e8433a83bf0d7e1b34987855f058a104469b80df0c661da43b983c3064e1e22208c5d1098e33741e18c0e812f000404b83ed8a62202c62b4265828618ca11ed14f1d320e8a0e9c45108fd025e000878b012e074c21d416d999e05b454641c9955e2a3456a8a6326ee28c2091cc6d15ad025e0008123012e3cc49568641122505b64c18ad48247025c0008f311326025c11e80011e6225dc0b68123012e016420880011e62202c0e4861904ca1e720e4c09700b210440008f3112ee202c0e48265a55a506421b893c83931dfc3bb825504ea072486c872106e611c423d833304c31e143c383c883931c141f6893c8247025c11e80011e6225dc091816d871a1e9a091c16d012e0164208823d00023cc44bb8123257e24f4956412380aa202c091930f042209d43be8269000a0ccc14081c882db025c11e80011e6225dc3d380551e62202c1409005071a02fc169825d04ae0ccc19d877902020dca04bc23d12ee000440593b7012e05b413f82610c5e1d7c13283a3024616142c48e0d17da2eda317c001101625dc11e816d04c24edc04b862f097612dc02d8e0d04fe040c69283390b12502c9d0462f84fe202c31783a30ea6048c3be85850b124c3c1208bb68c5f09fc405862f028643b431985890a6a1e6c9e5462f820609fc3a98df121760cec3be835f261e2dac9d7426184fe0004802830318d105b600093b704c205b43178265074518be0008f3112ee08f49db809702da1d7c349880b200a342441a805b093a4c6c2b087a9155239fc56e416d80023cc44bb823d276e025c3d3800110160a048028d0900b612dc317877d04f608ec01c823102d918be25b8f311a12202c80282810c5e436476a837302db05b419c90ed0aa2153c6c688d1878624b2130c0011e6225dc11e93b704c21e9e63b87a915522a5c56e8a6d14aa28ec1a88a211a4d048e09185350c5518be9ef8ed884c300044058281200a342405f9172812f08f44bb80011e62202c31792d3012e0e8c02b810304c209fc8ea84bb1c1a0ce467f8237261e4fb439040978002202c317933104fe08f44bb8f310ea61e9c132805b096e3ba439c812321b24c3c04b8d208f4f09fc76187791c1a4ffc39090d904824e82317c23d0002202c3d388d100023cc44bb823d0f4e20d44058d0900b612dc8ea87230e721ea43178aa8906b2a9c56d8a9514a628e45f98a1c8f4f405c000475384f608c411d833284cb015c130cd890ea508f6000880b0d9a4cec012823d0ba6175c02d827704c20c343d382050c3209943bf42618002202c366933b047a174c2eb805b004a25dc13b85d70ba61b34405879d0c321dfc3c089f9040209040ce423d8002202c366933b004a08f413b8261061a081c0c78d0084c308f413b80550002202c366933b004a46ac4bb8f3104c20dd48a7925713d23b0c100817904824c3c01f872102024fb419e883515ca2aa454b8add14da29541e8869717c5098611e800110161b3499d80251e621e74130810116ee3b6495646238c462a8a5bbc001101627a44c9c73b255918be78d89928c471eac553426184c2188c987800516ed188e8ab93790ab1098613b86cd101627a43c082610c46187c5bc83368c47015402c826113f20cec199862f040108f6000880b0d9a4cec01291ab047a0e8c02d84b702464c3c13c8ee90482487a11ec6cd0002202c02b81030c46050c6c4875315e63b1c31887770efe08f49874ec78c3e0d2a579c6cd172920d641a87a9156e2a9c5298af31439188e081880b0d9a4cec8d580c102a61e74311834a9d3309643bf497780023cc44bb85d70ba6016c9568c8f8e02) (ReplayFast.packedGroup 6 0x32457187e909863a6c3f987230eca19c43398dc307de068451c80e18a1e141c9be80e103fd1aa613c818f040d137e6608a64846307f42c692c503fa162c72d858f0fd208c426f84e30d5209fc7068d2106ba36b41528395072249540c7816f004e2fa2354c1fd0462163472d80c90fb61b4c1c886a88da703240b687db194e1aa61f186a884631fa40fe858d0b16396c0b680c901ea08c41c887e71c1a1fac40d86d30cd11fae13f87eb0f223b5416a91fe8fd725645ad8ded08361eac5598a9115ae323453383f5116e1fac5ba4ded95c62adc54a8a6b15b60fd41718d5b16ea28e43f5c1a104f24d640c78201061600923f3c0c90fd203d43ed87eb0d532bd43c8895911c61aa2118c0c90fd203d40b68ca70fce09fc7068d210666024410882330462009490f8c3e994f0a0489e90bb0e8a1d0c5ccc10300b51f9e57a8b990f211aa63f38ca7083616641ec8af50f2225645ad941312a2305458d87ab1566293c5339001175a3b3c3544dd592961cca653cae3133a27ec55b8a9515d229ac2cc8dec97331fdc39187e70fd718ec98647e792b22d6c3f3841b0f562acc548925d15ad1f9e5718ab7152a16645ee41fd82e24b14261816d0aae07f4340c5590206491a2ccc6950d362a320fec4c302da155c1dc805503fa10de3a283930fed05b60b887e9264203243f480f50baa17a40b6858b097e396c10f858f0ac205c42f285af169a091c3a28275086e23f43bd87eb000a326c11b824104d21a043c687911ece0b540de8b991daa024415544378baa17a43a283930b3105b60b6843686e735645b28e6482db05c43f4932102da49341f184c306e609fc2bec3bd0f110dce08080c90fd203d40b885d50bd617a42be828108d6016c3f383df097e0dcc01f457d879603243f480f502e217942ea85eb0bd216bc57a879112a625644ad8c6516b62474945936f0afa0f7c25f803f169a09d43bd86f108363994411c7ab15ad05b606487e901ea17542f284c302da4484272853f011e326c974437384ea23f43bd87eb06e64faa2becae3133a2adc54a8ae914d60fd434d8e7d24e62f720b6c5d50bca1fa426192e5019203d40b885eb0bd216bc89084e50a7e488c04780e501c615f4411816c970f1eac533416d82da12fc01f8b871ece09e49c081cc970f05b425f928b0c1a073613c820704821dea0b6c03d039a05b430648b795be2acc5489377146915f6571899d13f62adc54a8ae915b6016c52986951ab20fd473e839305de25449028b750e4e06841688b6114d504661858e26820b2f2c21340c9820a1794261873d1d36032402a8dd50d6e0462064c1050afa1cf426180c90bca016465340c98c7e3a6c06491f28afb041439e85e509861dcc5c38b2d00b6103c2838517116d139e56d8a53138a28e2082c4e7020a160c2ea82c2820b139c2be8105193e4912082c4e70e8e18f42be87e90bd62d344ba88a3020a2de622e863d16f23c3c12f91a69dab42a43c84ec7a66e18cc7a94b998f222e64350932c9d1f2adc6c18a6a8cb7196c07544e78afa10de0b892c4823305241cc855f0c7e0efc8964105804e130c31f84371dfe1a2c9a7855d076e070c273810524aa4b9418a853f023203a2457cf2515d91a064ad891d21de3c949b7899d137e2b4455b860b0c0e4eb40b084ad1f0518ce6378f2525822b6a0dfc751037e18fc345457d8c6618f43a3904b169a15f499592448c67130c457873d0d021dcc8bb87ef072a1d9c07586328c1b18349ee46338c7e18cc02d4681915e130c7478e5b0a921cf431f9261169a30b410882750ece09a4075868107913a3e7f085d5115e1adc35587e924c230b43b380eb09864b9431f892d224201d474748af915e0edc39e8efe915f22bc3b9873d0fee0e54761c65700b518363d5860c8caf18fc32b4b878ee644f41c882810e9e434402d48af8fd2130c2f485eb0baa2e1c39e88af00b61fec3f5859922421394761853f0502070c9ca4ec389864b9489080750c7e228c7474ebf95ce2b643798aec9d1f4c8457a879112a631bc7478e9995b64aec9af4e8f9d1e3a4e35086a3144d3a3e7a6895318de3a3c52992f905193a3e9fa93dc8b33396c2c5854b042209d425f8599066d2e1e2ea85eb0bd21fa431b930d0cca10ec3698197169a2e040df923a8fd31fa43ff86b30e7a2e1c3f787f10bd618fc3904e3b82c20ec21aec27f1b5a0d7411983389bab1fdc0a4855f1b1b0efc77f4d538ffe3db2693c73d16e534961ca81030b592c0e1a88b029a2318fc4964ca7a48e329a3f4c7ff0fd134268d282d29a030a046c74cff872e1fda64bc5e90bd61fac02d81bd1e0e0b42581cb03237531de03a856109d131b62f4874b0c8215f257cc6391ab908a629784c32436024418782290a5e0c3c57c80eb0f45301e96e8c948fd331b471d907d0e6e31242f585d50fd21b3447e827700b51fa63f48c6d18923d6c6368c490baa41f439b87f1192e38ec65484c318ee097c12c90190e0e396c67d84e509da01d42978bed180e1ebc5398a57144a4b7c5374cfb87720ef43774c6d9c7631b266ec52f21e5333e1869262992f41fc7d34c6d995231b49b692c499070ad462891f887370e6c3f6814924d6157a63bcb730fe217ac1cd4c6d995233d49624c57959228545318a791ad62aba603ca1715962ac453d8d6b14c92fb67478ae2976f))) (q (q (ReplayFast.packedGroup 6 0x280c76b8a22830306046c8417f82fe2754582820d03f105fe1fb8be71232400405589d5160a05dc0bf81f99f622cac0bed1150c0d03b6599854b0645032606480ed0baa200c8fa40ed81da1cdc0fc817d058603b20fdc05500b2491431e872082fb03241ed80ed0e6e05f40fcd42f1cb505f607681fb0b9a03b20b8c0d5138503b606483db0862032407693f1043a396c0fc87e90c66130c0b88e5902fa1d143a1805b07321fcc3b183c3087e110c2708023031e4c0a0beccff0fee0e6402d858f09862c3a0b8c7e902e210c406480ed27e207e44bc817d115d10c606480ed27e208742c58e5b03f21fa4319817104fe38343f38c0518da25e402d874304fe3834636805b096a10c46d68ded04721dea218c07509c21294224421d898607e481484c301da032484b81f90ab2155c3f481712242415c03a84310e8a1d0c5cc821c886307e4218861b0fed10c60fc913d01da09fc89080750986032482b85c9212e155c3f4863302e210c425a844d0932110c01f8e0d094b008c9ac82d51cd110c6261855902061fdc1c9805a87fb00848e540ed81920f6c076431783823aaa076c171258a07e407687e9019218cc40d863b192103b648781f901da1fac2c78e5b0fce25e418b87431a4a016a18bc7e9019207e43f58e5b0fce03b4487860d062e396c31984c300b612d41fe843124510ff601183fd088510c625a81cd0862491c25240ed83f21fa40648633098614b40768103072a18342af87f3077e1d8c21f40ed83f203243f48633121e1a0472d87e70b1e15840b884c301d918361ca87f681db14b40b7805b096a112421f802107de10143068d43062a01d406180ec8c1b22dc57a879112a631bc74c8f670c1a294c57192f914722e3c535468189861a042ab490f82e2243c96249798192144c69b417d9daa254458d817d1e4a38ba487c1f9086d22de5288aed1d7e4b2458147eb83f219bc064476580420802319c6b501e907e606483db03f22d32216c73d0d6a1a3a0fcc1f901924fc43f485af02e210b42b08633115e05f47928d1b15a118ce1c98b76885b07e4890807501924fc42f28f070fd205c4261842d269e087610e83c71cb1087610e8b5c885b01d41c9827f085a0b34169829f04ba0cca216d321043b3b548548e4a83f303241ed8b4d0192130c0fc86c10c763574332930d0a5a396c89091df032e396c8908171258a09dc81680750fd205c42f280c90726322419b831704ba1d9499041f983f2163c0b890dd043a4b1213ac3050042140a10ec1f91cb609d42a4854b0e8a17940b880c90fd2130c1c98bab0422363c780833704d21e1448783c9000a068407a83ef0ef610ac216922901e20b54319821d264118ce7108ad6843b2dd475341ff939641d44e341f98e8a17940b880c90fd2130c27287eb224214b401c807523be046c2ae83c7077e06740ff821d116e4d343a281f9072e0e947b392870c66254a1d2c277252907e61d281f90d2a315a0ffc4c3224201d406484e50a5a1d143f48171072625e4644825504ba3c9c18b80f503fe3bf4734d3211daa392e4ad8c5d1cd138c601092169c5f3a3c5404ded800a38c26cdc31703fd35e69648af514a1359e1cb923483f307e45aecacf14fe29a455a8d6b143507e63c6895b18ba2bd45ae81f91492281451e8be91489329e01081c499271abc31b930c8cdf130c6b3866e98db0e4c7a34bfb8cce1a4c0bc8bfa980b0e5408190ba97d3058c17091ac97570e4468047659daa256c62e895318de2bd436481ff040a05e400b8765051a291450280a501a52dde13f8d8e92f3130c27291210a5a40b45d5490f8c7e243a233c46708c2181a487c401079122de8178e4a8fd7130c27291cf22411d965308ca1140d038622d8b7681931d9407087370192327c3fb476581c2032439b8c6d27761fda369c1951f6d19be2618c930ab103263f480e1019217340b8934c8c93166434d869d0c721c041aa8a26819319bc07085af0bca05c406486490da650a2337c5e50b5e03840b880c90c921b4c33740c982e2032457180e1285a1b4e2f585e92096016a337c16d221d192654a816d156d0e9652681f914f508c618082cc82db1a6c6cd40e1898605b407085830aae08c440183b90c361fca118c16d01c2301408184c30b06155c401924703fb0e4c94f40e181c21fa4990816d0ff638ba070c0e125e207f2070c23101c209fc1d681fd0b16383472d816d0fd21f9c1de923d1a6e13846d682a5031e0c62070c1fd0b1a4b143f481fd0462396c2b0816d019203d43f383a501c218ec1f1930c81c32bd43c88951163625645ad88e312a630ac06487e901ea05b4261841b0b321eac5488ad7149e299c30691bb068e09e437886490cde05e4070466f8e463a6c3bd8375094e478c337842081c319c433983ef034203821d2c16d03fa396c064858d04621f9c3f4856115c62b4454a8ae914a61a6c177879312a625644a88c6f18622d6c58d8a6b0da61d940bc8adb006a06444bc8a39074a43c23f3c391194d1d9652982ef152a0324571869b0f26256c48e8951163625645ad895318de31944df89fb133a13c410f87db0a8629ac3698179006a193c6c8834f079e2cac68f890f0dae19c41f98e4d217204ec2e746d394d603245718a950d36294c3f480f509861b4c1ba897923c6075c13c81a1013635e49be46d394d6) (ReplayFast.packedGroup 6 0x324311431d9706064401f43158b7a446a0fdc20d001a1dcc9628b7903f5097e2de84f301562d5c33b42219ae24e8a106c00d03a71d145ac418185c61e544a88b1b1b5105fe0068e5282df0d041d782210639048e41e88570f22254c63785711a622c1c04381751a5103b61a08b2a81d71ab431b843a801b2d34075800d01da10f2090c63d0d761d22076c0c9082218f43a6825f1a3100362f280ed01d6412c8a380c90bca048407680eb2096076407a8f39001a1e343c8869b0d3a0bbc0c086491481003606485af0bca091c075904b0242076407680f508360ab42188f3902de254c4ac895112b6257409181d318ca2f9c6188c15123a20a400a83ef07ee13e4265800d0d2a1a743cb87af055a2b6c0bf933f22de294a006d36f18460e5c106831f1f361ebc04d86d5062a465c13e933f14720b4c56d82f903423d641378fab00190c5604d82ad048e294c18a916f1f82341218fd04b063d05be0b7878d1ab2331434e8a79147e289431c870106a905be53b938f1a36274c4d5895312a2256c0918be7182a24741fb84d309f24eb40b74431819203ac8258ede88373b7c8a3824708623ce421c801507ee106c3c687910d3a2bd40c086488837254c4a8895b17ce2c6c48e8c2326de106a21cc1230f1a1e446c3869b0d3a0b8c87787af02fd10c653b89ab13a629ec540938f14ae33044a9895b02462f9c48e83f707ea460c9d68607103e119c81e441b9b521ebc53540ed81da03aa18ac2d5244e3d3a106c78d12a230548058caf037f0f2c49e416fa0163412090c0eb209603b49a680eb02420fbc076863d11461d3482585e50b5e048c3c687910d260b8c34581c315ed04865bc8df281db1d343fd8cac81d717a4064874501d6104421e87ff0d66098c12c8c210d1e23f42158cde81d7179406480eb01ea05bc07681d90242451c0648a9914e62ac43a287fb2086474c5228af514ba0cfc3c8837711b6254c4a89313141e31bc58d8d3f004234a48f182771f8d06063c88d8705c605fc3d78a25141209d452b417f9472287413a8a6a8243048407692c4824303ac2f280c901da07643a282470b5e1fec82191d315ea1e444a88121182a26644f98adf14fa293c53384f906ee02ac6f34121819216bc3a285e501d603d407681d90ff6410c106816f0826254c4a8895b123a4dbc6ec81590242305427a83f720da2f9c6118c65048e25547cd87b9037e29e20acc7b914ed04867c787131b4103b6076932101da179410e80c901da0e4c0b784130bca03ac07a87450bd616bc0bf827f11da05643c8878d05aa3d9c13b81211daa030c01089fd0d52081c12e8833066600ec15090de82b30e4c13f8623048e254c4ac895112b631945f38c2b1862305448e8c2309ea13e4836936f02b2106c3d58acd15ae30947cd8695211a0d4c57041598136091c5748ae315a22b6c7cd83f70d2a35cc0c08a6b1ace0b341698a3905aa0c040d0826f02b228720c0c69507ee02ac0568b0513aa2cac37b818082ff05bc2f280eb01ea17ac0bf8f510f220b5457a846b04ea325a0bfc0c90b5e03b4311816f0826091c4a9895112b62f9c60a891d09ea13e4836936f089e05fc2b991830c0e182c2338485095e04c458a417f81d603b406485af0c46254c5f38c2312a2305427a906d12b624749b7844f09f2026c1f78b1b18ca05bc209824715d2294c571891907ee06fc56d831514d602ac0568b6102fd0c5631d839309960a04169825d07ba244c19d41bf8d2a35cc3868031165623bc58284af26a105be0df904302de4b120e9c951182a35a4877416f837e410c99081bf04fe0e4c06490430bca03ac07a85eb0bd216bc18a927b0f220b540b78333067618ec706854b19da1c541f081d282df097412a80671daa2f6c0b74315a4f61e342cc8a8f0d422b520dfc1bf258a03ac07a87450bd21fec47e825916a908367308aa2837f03b499085e50e8a06fc7a8879102422bd20dfc0ed0b5e17940758951182a4b3c2f285af0f564d1421c4121850206f47e640ed872603b47f040eb81d61aac4fc85e501d61aac3a286370d16070c06485e90bd61c845aa843b07de132c45185af076e08343c48cd504fe0a4c09081bf02463b545678ab515da29a44658a1a837f06fc538420d8bd217ac07586ab0c6e10ec1db88a31f2106fe9718aa681d70834075412392a2305427a914681d7048c82192c5024603242d7839316aa06fc0e180670602188c0758ad915922b6c50a85731a35087621c8ab2837f0e4c5aa85e5037e03242d7862301d62b645578ac91462298c5468adb0d4e387c2b98e3712a2256c60a891d1c9a13d2075c0c9037e0e4c5aa862301d62b9c5488c251d260f4478940eb87262d542f28439024617a40df839316aa17ac3a280eb062a4c7c749821c862b0edc1de843a81d70324091839316aa188c67a87450d261d9c075821d159e2a4c5768ebf07a215cc975864a843b09fc2d7878d12a2305427a83ef099618fc34883c904ba155419d41238246083631989f8824703242f285eb099606fc1068123072e2d54763412381920874218831502421ee4091444d8f8a2912090c0270bca032429c85eb024110c653f8a79064729bc96b8da2843b2a945388a9f14863dd4514420d87262d54688831502de048c3d5883482df009c29c8121a44205bc0908f0122cd06fe35b81be83f3)) (q (ReplayFast.packedGroup 6 0x2d7c6ac45e58be600342fc45d588fa16922e6c5630b5b16c44a9895112b62f9c60a891d09a2467430383cb1ca903ce049830f0a5e392407945ab8312316a2ccc5fd09e22b1c7a485670db915fe2b186dc8aab01d429c80d12102461a29ccac704b612ce26184a58c7e2c8a22bc1b7102621ea221ca5512ee287c45388bd1de5101617683510ada38a218ac6390e16199c0ca8db508de00fa099c315157104c6099813105690d6e554913f15b908ae19e898683a70b8450d400d801a17540e9822b1cbd0d2e0ca866286631624987831f83222e0a0fec3910fe5074e11581fd258a08ac0e9939683fb07f40e9800d1872016a0fec00d0baa1fcc2c381490695074e0fe81d32589097e3a887ee83a700342ea81d283fb08ac00685d503f908ae401800c843b19c45ea8e1e824b0b74894895312a231945f38c6f182a3b346b88f59041a0c5442240c98d3a1e4a038c74523a5003600680710192349c20840e18d76366203dc0c10b5a054c0928e5c80e308ac006807b00e2087426380e1258908be31b8f7a845701c43a1807b001a131c1158071043a3a6c3f780c92586115c3b0855f09662c02115c071081201ea10ec071001a2da2038c00d00e2016c10e89672512327a112c3311595087603d800d00e2016c1158225043a4b12115c4c7029a0524737880e844b01c4064932b06b608760068b7083b32f9c6378ffb09a101ee006807b03b2327c4b341d980f6076426586410afd07660ec839500e2016a0ecc00d12ce01ea04cc83b1a3e205c12f80ab214101ee04c932101324b1403d80c9013201c4006913d0e860d6a03dc099258a026410e8099044a02640ec80f5063e01ec3ed82e30f22254c4a8895b17ce305448e841b0456113c2b99183062a34c41e58075257a1eac56f820d045e1a7451a92ed149e064c33487151b5908be1718d3100ea1e444a98be71846254458d895916b61f04527822f07370dfc1cd422f85c6190c5828847103e23244a587331d52205c0559401056e0f5c0d5845f146a064c6d6422b85c61e444a88c15083600344fd8ad115c610141158375045d0e6e0d982b2845f0b8c3c8895317ce254460a820d18462c6c6cf422b8e861fda03dc07b044b2e1c535407b9d4e0b8c3c88951182a106c112807b0d2a208a03dc2e30f22254c5f38c2312ba20a44ad891d12a2305458d895916b630ac5d6844f0ae6460c69887ab13e62b5c3e08f5906a60f44695807b22260e6a03dc2e30f22254c5f38c2b0ae60d4c7ac89f31a62254460a8315163625645ad837f00f628ba112c2e30f22254460a841b12a62f9c611895d105225645ad8c651d4e0c6c00689fb15a22ba456d820d062a1a546b9937b160a210c117822b080a1d0c3fb837522260ebc7df82250dee3642202c07101920d6e3cd805a83b302649628099043a003439e87f7072a01c40ec86931d8507660648099063e003439e87f706ea1e340fd895312a225745f38b1b1052308c0ec89f3159a30945748a67191a134c3e09113149e0e6c1ad8ad6873730ac5f38f5906a6207442b82b516a202ac04341d9863e003439e87f7072a01c40ec86ab1d850d6e31b85aa83b3003439e87f7072a0c6c038844f0f561e344a98be7184625744148951182a2c6c632837513f629ac56d805b05c60c546b984812226076471b922f0c9632bc1168fb1103a2c144588ebb075e0a1c1ad41d980b629ac1ba83cb07a22a543198ec5080a12d477a8443194e2872033c1a100cd05fe5b88b692465026604c800d16d20034038923116e10566119821a813305fc06480990e32076204cc17f0f7e0324038800d01322a8c4cc89bb13e62b345598a67191a2b7c82180f50f22293c4a9895118ca2f9c6378b1b182a35c4106871914fa0e6c2808ccb15ae06cc95c409981321c643dc8a72813305fc38c80990f72295a04cc00d0132129403881591bb214e43c8895312b225446328be718de2d6c60a8c2308360c5482187b913a628fc1cd8fbb274629e21cdd0430ff64bbc3c18b7107361fba29cd04315e9129606487191cc108361fb820c886309f4218443d95f6070421c920f170110e60e0923a886302d4118441b802a004427d89b086830704906425f90862c9c05591b6841b16e427a41fb802a004489289b083730f443508da3195e05e40c0c0751fd5048e1e88cae80e30034064807108221d445b9407180e206040068122830301c410692c482df18dc0dc412380aa2df2038c07120960e4c10687451d360872038c0c909e208340fd807103b2412c990407183f60324106800d0a860d0404c81811dbe1d1467f8f3900e242b43d7874519fe295c660895317ce460c1e587ab1dda29f2038c4f1048e27ec4ce89bf15a22a0453582e306ee1e444a9895112ba2f9c4278b1b182a20a46c18501056a0c5488981b10156275421c85b9108620f4091886f1a3e01c40b7418183f600341a0809909e20324106824708621d1467f92c508363ce40c0825f0d2a4bd212fd0ad25ea1e344a98be723060f4c1e8857309a6254460a906d0b7a16e4611895b123a2c6c4ac8b5b18561ebc1a989d314ae4ec4171807b80f6097c463418193f626744df8ad115022b6c53585b90d2a060221bc9490e6510c61a080c9041a3b7a1a0c00d086d08be6b9870d1ae22caa115c78d12a62f9c61191111a3e08bc1158d90863f) (ReplayFast.packedGroup 6 0x3d2493a85431cb614e43d793d714e514e62dd8a6d143e14e434141db8c32419c28a84471ada354c09a81db0b921ea453686dd143d17262e48a1c83b7076c55c46198c3201ee6b68d5300f636f2259ca611426360c53b407ba0ce111c3598d6d1aa6095c0b2807b09661cd495645c990ce29aa26dc81b15a629b45788ab9143e2a0c77e92e08967130c28a863f1dfe1a2c1db840b0b9212cc2f2882b04fe4c02259c51500aa071413e88af09c225a203dc6b31b1a0ee48338515088e35b46a982570e7e1d0439a84db09660e743428075224215442a4807b00b51a1628a938915a629b44638ab889b7130c28a92a313921a145914135826a09f426d863f10561da2457d38d253a30ca3b4c135060635b46a98dbc8e173cd457846e5860618663598d6d1aa609f44c1876889b704d41818d6d1aa6095c30c413584ae1acc09a830d12722f946b684db0a2a186226dc135061a35b43598be51272095c26d852f0c3319245b5861889b704d41868d6d04ae1e5c26d8a6b2766159c52f84b30dc9136e12b813512720c346b6879709b61c2c66788b1115e158450e856727ae2842458c561156e159c9eb8aaa915f219c2b387a90a71219e6e08af08e17095c09a830d1ada1e5c1868d6d12724e245788ab9143e1a0e6038a8289b7095c09a8939061a35b43cb868315e22ae450f857305c22aa426d881b25c22a0a341c93904ae17c41868d6d27122dac26dc4b30be10a7e31f8788826b158412b81650d6622bc4588135001a354c3ff8d8b0e7a41f416a830f1f4e0a6414f8a6114262ab426d8907115a360c53b93d3185a15565b991d5072a12542f244db9b7616bc693429f801a1e2c2bc85770ace2ebc4d9899114be2af44f18a11145a2aac352801902c6029406a886310ce21844328c6511c62c6c45e901d27c642e468f4299943a28e45688a6b158a2a5455b81631c2200640529082826b158445886b3026a419c1878299053e287453588c515e2370455b429f8ac222bc09a82990ace1acc14d84c31192139214dc7a9158d0a6612b88b10f2d04d612b8561115e22c429785150a560a6414d8135215a14ac29784cd0f5229b451d8cd1143e2a5c3858efd02c6006406a88611636360c54185550d0504d650e8a3915a229ac5788ab7152a0e0c0b182e10032029409a8e96853722bc35985610c7e131467283b709da0a6c3c4429982ca0a7c3cc829905420a5c4b442998c7e1acc2b088af053e1e6445b829909b61e22463ca1f1ad62a0a45bc2a724861e1c46384ec853f1acc3cf829f116e23261de88c7876e339245bc8af0ac23502457c257115e15fa458c80520dd22be2b0800d0ffe3f9c32448a78fea2aa2437cac70f6a29d23fac7b3153515fe35988c50afd18667fb938e8aff05942bf8b6b1b7a10be13f88051e5e0d843e98b19260a047c217457f84ae1864584939f24f23d243fa857f155a298476b8a768aff1fd47a48f5d14e629c452b857f14e91fd67a58a1e8c3318641878d6d273d186612b81650d6614ec8af861907de37cc95646199e1a21ba12bc6b310164b4c6cc863f19ca0efc12b87350d16071489786ee84af1acc40592d31b3218fc12b8ce507822c8c82e425790161acc39e868b038a098c12b86190fe921be54a8a1d147229ac5538ab715b6075400c8d450d4a4134211483586720ccc0a4914e90373da496a93548fd729b4379c7b514ad197655e8ac50de62b02149cefb1555075654a83d115b5070e1c18a5e82cb18dc3598293101620d432e8c9d060609f43b481d51efe05bc8f3840d076e102c0e1853b004e198402d816519350756149880b0eae075232ec7eb076e0a4c40287ff0cb91fae31b86b3045e1fac40d484f8f5e2a0a41ac2930ffe20141f1865c852718dc35992d31b321e7c40d83b70782335414987889067283c6e68aac90474b54159425784ae337a40dc63719c608ba075c22f0e7e03aa33ec06b01ad075631b86b30cc20ee43a0873f06aa21fc1db83dd07c2016c3468027007e071464e830304fa075440d867d119a02ec0a88c32903702d440d4165816a059440dc08d01d119f633e83dd0a751fae26c875706a91d8e85d8bb90669107e28a84c1083e13ac1db87eb12fd107e28a84c1083e16bc85a83b72451107e81685150f460b543b188231066227c48e841f15e22b4450e8a6b14a6058c1c1881b0761107e419889f123a317444e8b530ec614543d182d5104601d43d4899f138227fc5698add152e287c52a8a6d06a2058c7798f950c1e182c06b838106fe12ac2bc841f10864f8c68f48338ec614543d182d500ea208c4099415205a0094145835115a22874535816307060a341d9817904d608040d091031156247440d482380ea22f444d8813282a01d445e889b11822474816828b103713041a88ad1143a058c3058dbd255a158485b481394aa42f4578480f8982142c3f5d1ed0a0d1e6e28a87610f361f123f4c7b10f662b023f3d359007d1f1628a84c11e851e6e05e814f076e42d23b1c6cd100a3e9a3b0c4c124511d468cf8ac68e9329b46fe8ae48e333b5c5364715a3c213aa385c4cd0a5e4304668468187e62c1a0afc56902bd192663c8ac515a2158c55346338fa61f441b18da68c470014838461b8d761e7a306d11909a917e60a785e48be719cc3268723212517ae5538ab7158a158c65945e98d2a)))) (q (q (ReplayFast.packedGroup 6 0x1b4460e45419482341c52244bb8b1e104223dcae514da28ec47c8a8281bb09f496c847b24220374491863b07c6199223dc63719aa198c23d8f40896f06842bf446d87b610fa1b6c50b0a0a141a0ccc24103310b1e4c9843a847b2a2c2da8a9683e3143c28484070a8104fe0a88e70822f13bc27684c10a7d03a609f870315e2213c09f870315e23b6438286f101d22cdc53687350c7a2bbc0e782e308da254c61587ad158e04040f8823d0dde085c08b835114aa4ffc1b683a2847b1c0c57886f115a61c0431e873515ba2bbc171846d12a630ac3d68ac712a22c6c76c810b13fe267c36f925914aa46ec1ab8ebb0aee20520f8c13f1db21c0c37880e90c7a1cd459b8a6d15de0b8c236895318562574414870503e21adc11e84b715e22b4c3d68ac702021bbc10b811706a229549ff83a3058e015c47e423d827e3b643818af10de22cdc5368aef05c611b44a98c2b0f5a2b1c080870503e21adc3b684b7022e0d4452a93ff047a0db60a8836c822f1f1c6e38116896f1c0c578845d218911b63c88aee858f0dd40a68143075e0ecc1a8816314aa287c185808d1d6907c635b87350c7a07c4381877e83e303a4406416b86b649b2074c0e9101205ac35b846d0e0e371c0f888090d6e05ac31e88a308da3b6439a8689096e0b1c02d44b7877e36f407fc0ff0ab911b640487350ef6189430e82c31b790b1e9bf8dbc82d71dac09f416788a61b9a09fc6b7169903a659b8a6d0d6e1cd4577859504d609e413b82e302ce00fc074805b074612dc3bb870315e21ebc54181f10f222574414813f0c62174c6de413f82aa05ac8e1813f076a37c474240e98e6a1adc31e80e90d1507c69878dbc82cf1c1425d877681d32cdc2ca827704f21adc39a863d03de079c0f880e90e06369c37486e70eee1f64163846d203503a6577826b14da0b8c0d0873515e22d145418cc112a625446158c6f16362d3437887051db21db40b38b5114aa03a48dd8ab90ac23cac3184b5182ce0d7c8f592db1bd618c2074ca6d10260adc03a809b014a03a450f4b4d8e6a18f43bfc77f0dcd2d1679e8c511045165635b8aef0b2a1cd431e86ef0eff0efc6f945958d6e1cd43bf84b70ef21bc425e870115ba1c0c5a2805b152e1c1c59b8a6d0c7a1b7c34586a1058e387c4a98c651a1a2aa42ca93af1b792d1631e88a2966f070435b8b34965f2ae44b68b2f12291d063a0873f00b52cd631e909496431ed43dd8ab9001a2aaa58aca0f14562a1c54c8bf3155d1d963b28d9a961f0c047c64b038e7a3fca580c71318112bde72d909695eb0bfc9318e410b510c5e1cb8399062e016a309c0211f3e02e43098145179d2b86350878c95b300440098acf856e26a255ac6c9192118ce02d85df16fd0d963198c2f0b3a0d943ea4aa58b8a49c2549c7b314d9294631c87090fa2198450dc479181527f63ea859d1d052726142833f051227247cc8d7493f328b44af8abc93932c8454f49878dd60f1c59b4983955e3dbc53c425b968a1fc425187f2846f201412d403984fe0d8419c8cd3007200f411b85a50b5125fe697866084b70d843ea897f001a163412d497f86c21f4c3ea847d177e09fc7708237007e04a48e0497984fe0d84834921292ef29bc5438a0b1dae29624b4c6a32289258e3848639207d25560d5895916b61a74339494b8d6218dc346491986c24d2a489c56317dd243e2d886dc8f331acc6f946358b2e3d8a2bfc37523c50a663898b34852b0c3403d425784ae39e4208825b24ce481c12b8e7904b6499c2bf841084af0a6414a86b304ad0a6660c8ad10b922bc49ad87b30f622b1414c8ae8875b0c445e242998532179c6c44299898248a405e87c4852b2b8c56885c90a2a28745358af1147206ac14a8a53062618d43d188a90d261b2c35f8c31152a2b6c00c9252852b2bc4956938904fe3c2212bcad10b9214543d186b3052a130428a82571b1613a4476935a852b29ac16a8a1d156e0a54293879915a217240068ac51c22241c4568c2d06ea2d4214ac6b30529095e3598257061a14545f08d8b0a2a13048f7922907c6107a14acd8b184217244058ad084af0b5431f8257001a41f46c585150a4e0a6212bc31304ae0a5456883ad0b9123b66de92ad1cb61e9e31e87350f4d17262e48ab6919b2aa42b98af0918f09f471344bf91fa12fc8ea45058a0a053c21d48b78102134a458c07b060615fa457c515061e03cc04890f690cf18dc6718f7e9057103457d479788f20aa498284e30b491da67fc84e883eb0014095864103e91a16002812b0c82199c0fac479077207d401f45ef93c600344ff4555881a3dfa0d3c257215a1ea43df807b061e0c341818257034e16bc693857f0aaa413c27884a509b512fe25f803d04f515563d4807b061a0c0c35988c51571069e3d4807b061a0c0c0d385550afe2ae426087af0f562a0c3418aea8aab069c00687ff0f5a2aac2f78f1c834f069c03d830f0f52287c00687ad1421069e27887a900f60c34181813504ae1acc0b1860b0f5e069c5368a570ffe1cf49e985550fe1069e0d3891a8d0718f459146198f662af2076c34301d9111e57885b5158901ee6b6807b1aa6186457887b5088e2a0230ccd6d00f6354c29cc7a9109e111e5b58dbc83b73b1402d407b9ada095c3cb8619088e258c01286b300f61aa483385151ada354c12b81db0b5e) (q (ReplayFast.packedGroup 6 0x29c45398a6f12ee29ea226ce89089a280e3dd8a88889b20dc4c189770899260e3dd8abe92ef2cc42b08f630b3525b67a58434906f28c453c8a63162e2b5441b88f89287007c3598805195210420fcc01f0d9a0c4c40287a1003e1b2c35986cd03ee250c29d8f3112ee260c4b6875b03f228145068a0914060b5c77241f99b7623fc6378bb713b207e4512496d947a288c52d8a0717e629624a1c01f0d961acc36688050a4e0e8c4a1895f84b6253e47e840b0e6e166a1d1c805074633c24a1cbfd22651c665418719143d1fa600c8e0a8f03257c638903a8eb72c54522471b8e36417211dcc39078201c4918401f8476201400f8f2f1ba2201400f8f2f04761c0c38dc00d0b350f065aa85df16e1007e11d871b0e0607dc4028ceb1c820f043ad878105221fc43f7840b04b2179413d801f2356096a3c0c23b0e061c6c599861f8fd2432c56343c184761c6c7208b3303ee1c0c67583c1003e166a205c7f102a21fba1e0c61f100a1e7c11d83c1081637e43c048fd80b617943a28b728f031c6c3818b19023e2ccc00283131912166a205c80507821e0411d871b03ee1c0c6758b1911fa1d1402d8b33100a102c3f983950b35102e0a8840a8f033bac5b4440b8b36086c8e843c184761c0c0fb83c10c3e1c6c7208b330ac2102c3c088050f3a1e7c29b8312881708ec38181f70c3e201438d8e41166615843788f5f0fd2295451d8add15ca2fc44b643c184761c0c38d80051632047c1e0840b1666166a48fc7030b35102e140914d06690f0630f88050f3e08ec38d8e41166607dc3818ceb0ac20c4c7e283c10f0a339420588fd0e7a1e063f48a3b15ba2aa466c8e7e878318fc3c483c119c9187e11d871b16661c0c11b859ba146377453e44359eba2a0a215cab10b8a2afa141ca3d14c6253c511423b900a1f443e9812b0f3a10d401f901b04761e0430f8fdf0a5610ac498800d050637cc006905c886b2014095803d0b36167c23a891f003e13641b541f7900a1afc38984350f3e1f443e9812b047600fc23c8475128607dc48f4a1b94361f4221ac7130d7e20143c0879d0fa21f4c30f8dd702563f7c01f8435047e250a597c27f06c23fac19c811b12f12c361f1866695930ee498545d58faa17543e94a61948a3d542dd800d14a9284e31c88c681f3023407c497f8c7625fa507c1510bc9255e3638d9892631f447c387d2924718dc70b48d9811a0c0415245e18f2e1f5a18acbbf0e1235945d88b8b02560c521a5c71f0695177e2ef85e0917718dc7c883b710cd223e25185e490d714c45ca482d90021e7240ac6390e023e02028c17900a117862f0805a900f467c54e47d98d6e070431f868d0d161d044518b3715d61f643dc8a828fb30a0473b82d3028e039a102c5271729080e36682ed018a073c26689ff13823fa48d590af060e2bc44058a97004a1e8c5698cd106a2058c1028add0fb22b941fa86970406201c45e891b12d63bcc1da913b275a0d4c1258843111e348a403c697258d1f6659b90c6840b3fa457884c50f5e2a0c1408bc3218d080e8d5880b15a63fa457885790aee3cd42b0816306a2133436683070f46334428a90af152e0bb43ec8203100e22746378b5b11760ed4135820519de0684645480782f2130c5c8828f150601d4496865909d9080e18386cd213e081c101826b03420ed445e893119151f660b18351060e27fc4cf87d9213e081c1018ae504d606841fa83b51b2619da3ecc16306a2073c142817912ae22f40ce821f1a151f1e31c877f8e021db61f186608ecb18e41f18f908117035406b806f01151b4634683b71f21025e3278b5312b2133462d879315de025c56385630ada2b4c3688af08dbf1a6441d8fed21c51b4640390048ca71b3c3b245fb904a17ec59d461b84fe0ce224ec6e9093a1bb22d1c27f1945165613f84c91945151627a84fb0b623bea241c38d22a90e8e80d88050b3e3cba077c52f061e02440774201961a43f20f7c8a10049007e5b585a3100a007a07bc339066605241d1401f96d6168c11b856103de3fa43668201003e03dc55d8a61155a16541888eb70c362a2c5658b3115921edc5288acc81ef007c5b585610b4608dc0f782010d9a3fa407b86d10ac22dac2d18237090629148748a0e89072dac2d182370a8a28145238dc114aa362c29d84830c131edc527454596d6168c2b090e114221ecc597879d0a76120c3db8a1889071c0c39b87d30eee12e480d40f796d6194c2d1401f96d615842d1823703de08043668fe9039e0c6c5218a9b14b6194c54c82d7153a276c4d78a0d1d6236ec0b188ff120e24043ce886b109622b448d853b17d203546a49001214218242098077003e20b4436884301ee120c2a242018522229c14890f525f61ecc10046d1947a43a4503462597ce187426986f11c46076230ecc6517ce501a2caca49155a43845094201948e2aec8748a1083df2dac2d181ef153a2a6c2da85b115520a4454c41ef8b5e2dac2d181ef0fde1fcc13383951bfd07be2d78b6b0b4608dc7a48595158e2b4c52a90f5143e3e1447d8c0310962b4c2bf8561143e009461e809b1fd229b446c82b102f20cf43e986f10afe2a5c36687130f3e2b7467b8ae50c7e32e410081ef11fa13248bc420184021d6c345459596d6168c11b87b3148e46ac55d81c30ca628447e1833d0fa61c0c3d88ac08aff) (ReplayFast.packedGroup 6 0x393a0e4cc3924620f02096c805211504361fa832a81b7250c00f86cb021a0e8c1b7810d003e1b340fb80db0746096c0e48a3114f2298c0968aae8393043400f86cd03ee1b2c01381fd01b644040e485af0d660e8c12d89430d26201413981f924ba1c8c59f84350b8a20da0fcc10d003e1b340fb86cb004e07f406d91010746250c497893718de22b40fc810d003e1b34365802703fa036c88081c90b5e1acc1d18943100a17142d88435044a2dcc2cb91d6821b096c0fe80971286007c36586cd0d2607dc4028a9f150a2a6c5148a5b021a2a641488ddf1552290c2a093aa821b0fd46ad810d126a29c44248f31100d096e04b801f0d662a841d186cb03fa1b3401380db2202096c13740db83fa130406d425b812e007c3598aa103fa250c36586cd004e440421581c883fb07f4402908b03fa08dc04b89431d1507f604b8943003e1b2c35986cd0d2607dc0fe825b07462a1454d8a291542296c5068a431aea45f4178801906523ac414888f284b7025c4a1801f0d66096c550879b039210ac137c95f15c9096e04b89431d16250c226801f12861b34137801f0d96250c1b7879b1286096c50887bb1411096e4ec8b2114e507f604b801f0d961acc36681f714622a3456a8a9f14c628543cd89d9155d025e4a18805012e0a440fe831304b6257c9f9894e8627025c00f880500e20c4c8bb8b6924610c4e04b880500e207f419385ab052213344a1801f0d961acc36681f70b5e177c29d8c73130e1d6a0fec3270b56025c14884cd003e1b2c35986cd0d2607dc4028f31085e14ec3ad87a1062607f41c885af0fe21c8c7b04327812e0a4400f86cd03ee20141938f31085e21bc0e485af22ee2da41ca88fc864f025c2668943100a0c9c4af9005123e250c40287d317d624c24afc943039216bc3f4cc490b350c9e04b8291099a250c40283271316257a2d5c0971286007c3658a890fd225dc2d5498b900a2f7c837830f064e0a444a1801f0d9a09f403887cf04f624c423a877d0e8623f48bf843092ef007c3658291150e250c54486cd03ee2014798842f151616c40e4886f83fa0c241408391059a053c88f47e9803e1b2c0fb8a8d12862a243668a2714160bdc3128f31085e2a2c52081891225189600f86cb12860dba2d5c7bb14dd025e00f86cb1286025c54487b3152d025e4a18097046e21bc2668097003e1b340fb86250b560c0c13e8c688b57025c11b881b0c4a16ac1e8801f0d661b34402897714762b9450f8a6d1dfa1fa24bbc097046e250c7a54625812e16ac11b8943003e1b2c3598693100a377c9f98f490c4a2ae44bb8ae48c4b18945658aad07ea2cc455285611aca2b32312c563169623c460a86198f6a4d222d5c94303ee189204bc4cd1286007c36586cd03ee20142d580971fb218bc30c88050b56025c7ec8943003e1b344c58a2d148e2fcc508498b83ee007c36586cd099a20142d580971fb223ce3d9862e812f16ac2668943003e1b2c35986cd0d2607dc40288f30f66295456e8a3b0c5e0d6c0c482eb012d23ce55e8aab145a2afc52383d117e60624508900d200a24847a488f2930f3c542668d0711fe31bc4bb8a4b14f2285417689c88b5707dc00f86930d9a1acc4a188370b5624ae3d98ae48b5707dc00f86930d9a1acc4a188370bf62a4c2d587b314a916ae00f86cd07a21a4c0fb85ab144206ac2a09103206920de55e8a2d14be2afc5638a4703560b7c2a091028fd7035405189cc81b714bc4028ddf0f4207242d78b851c5a036c73646dfa3da142a139caaf150e29745158ab114e623e42a0908b148907264a181f703920a441398625957a17ee3d98adc850708d44c34273803e1acc0e4829104e62b9400f86b312861ecc55f427383920a4414185fb100a07dc00f86cd0d661b2c139862514da1fac00f86cd1446062434988051e5e0e8c2b08e7b2755189600f86cd19621acc0e482910d9607dc312847b07460d6c81a46259286007c366838316761ecc51645fb928617ea141c1c90522250c14185fb94aa1ecc5234283914a31bc632880503ee007c36686b30d9607241488273196217ec5118283226e20922fdc2911286007c36686930a8228b42d5c7b3147515064548b5b1862229463281ab1ab606249298417201909ce5468a41144e29645478a9703120b640d58383220617ec45286f118de345c3e941c99286007c36581c9074609cc1b7ca0314dd09ce0e483a3003e1acc36681f704e628c453c8aaf14c604b456a427383920e8c00f86b30d9a09cc5398a4514ba28ac1b78ab084e707241d1801f0d66250c139898314f509ce0e483a3128609cc226ca570f76297a139c01f0d9a250c0e483a304e60fd46ad826f945a1eec51241f9948e27e453a41c9803e1acc36586cd0d26072454c8a8514522a8452d937303560fd470e41c9900a11347978561003e1b2c798894303f2031435986cd0d2607dc3df81c9135a262c5468a41144e275c52c8a8f15160b640d5892b07a6150444e889f16a630c45ad8bf5104a09bc33986d71ae23eaa2a0c3d30312251c7dd828d0c4a01f444186de8393007c36586b30d9a07dc2a08b1712062d6c0e44541900a11347978561003e1b2c35986cd07a213444788c15277e16ac6838541125628aa2d5c01f07a21acc3668693149a16ac519444d9286007c35986cb0d9a07dc4028837089a))) (q (q (ReplayFast.packedGroup 6 0x3a323b9c05900aa17943b9482d803e2bc23fccb3f089a1fe2400c52b098a464a3f4c3090f451d7e24f8b3e8c1b2ae46d88a6c885f31945f3860d0c9d03ce187852f01e610ba2d5c6ad0b5518ce28a851b18f2000409a863318f200042b0825502424f0c161475b8e6a1ba211cc82b0471190e321878b1e661a540748ae48e9b0f8c275458ba7fe1c142c58ce68bc339041b385a11c8230bc0ca85e105521e1458645e19c8206542d08c2f09c61bd2112c22504fe1d34720858d0f9206542f086f48e9b1c4c2d447458fde1fc41c989f08ceb177c60d463397fa2dac49845d18ffe07f22cdc51b04ca36f42e886750b0610421cfc73704a909962cd839f100220b431987f304ce1d0c3af826500b518ce2cd87450bbd166e1cf882d0d9a1d34400859b0c66283c006875b0bb61fa23adc01f19d22fb23a6c39f0d9620b21cfc39f0c674fa412a41e98c6e1ab439e8cb71efe07a41db8cd4873f146c1cf8a87164224c21cfc39f0b3720043198254873f0e7c3a682550e0218e495385df18910e7e54389310a6214d42cd8a8d15aa298c1cf8a148b37146c54389310a4e14c429a800d003e260c3ad8be71406166c52d8a5f14d60f4466b459b8a6a14c4543800d15162a3c2cd475b801a229447f875b0b5e31245428a931416360c52c4a9387ea13ec3db8292930724c40068982951f31242d7875a9517241c4568a87126214d400687bb1b062842543c74d10020e4c1ca85df16ce016a542ca911432386c533474d8e9a0952537c6bb188129763a18c1a94670c2c2174a2b804212f429992151dcd11b61ff846c93eb17649ec45dd8bba27d2128c67704a219c2514c30121b5289e3ff93d303ee1e8220fc51506120c0c3b0436f8d9a0dbc219841e944714bc6104a219006283e67a8a0d8bbe1fba503c73d165927f6164863f0d21096612c805a8d1f1adc0e0868e86571e1487342c7871e0caa100c305040102de264850b0a0e02dc31f82c6840302e4206820093f30f2c79049e9812214bc7b880f3101643aa4ecc511081e141a38bc7171c651b66303860b08ca1b6231ac8090c69258626984d11ffe4392372c30912c108e63728238939b126c50749c9860601ea4c5c52722b9261e2e0935080d7135403580d292f3101c26385d10a0d25de04b84d292e31ecc541495f8a4e253a319c6330e99253e35f8b94928718ec46345f78ace17da311c7ff235517de2d885f7233d12c602486231ac9028e1fa88df11fe13ec2e180a3096124c600f891e8f4714bc3d1459d923e167438d491f95024e7c0068ce88b3b167454187fd05051676404870323163d2a141c7030e6e3d8c2ce8da7050627f229ec98f0a7923f60e0921d05a5230e26484a9118606f479543d787ae3ae425748f38d422b845b2864a91db0c1446ec5210c25236603e828c919b177c3f948c38a3a3e7a20ac41509a11fe63fc87f0917713143c4467d8cfa134a3adc4f10eb5150635285408b331ea42cc4823855a208a458c8ed273d03be26180ee915f09f446c48a789862bda450c2951161120e140848290df09f458746478e8e191a433c63b1cb120de1cb920a900f158c9d34805954e1eb454d47f5958a2b442d88ab68fd727a457842bd857a28f23e2c3bb1f2109a610b82688f4327c460d479b95a2058c50e475b9c4a4dd427c8d07014a282a319cb49073218ca3a6c8010fe61fc43a685de8e97233456943898ae6343a119c1291c821634119897882830e2476787e481df023c2c784e881870c3c29780271bde03bc0a080c30b9313042e48dde8e630244461472181721f1238fc2d90d323e8a313c1ab05b21a6483c40498faa16847414047808e012439846258d5a3d7c12686ad195622ea2e4c30f0a46486c45786271bdd16ae206886688eb1324291840d15fd11360a88720886b130c72d84e509d249341f285a6885f0244875442b8a56311a1e0c00d15d6007c99c43a3870245021b7c51518310cae3a0868e833b1aec183819c864f17245684313a60e281c1768a3c857b0e0c52a4291898e148c05b919884731aec18388a1004a067684f8cef04720672139c40d1dfd09be093823f05420daa12ac255001a007c956425b949e1ec452a4255803e07be78f81ef15d108968048e410e3e47ea0fec01f1b7907e63598be083ef17b45b341ef8f6e2b12096ca1d14d6294c5688aa71aae2a0206dc74b0e9a016a04bc075196901a63638f3b174a0c340f7401f81b6025c4a18805003e13c4148806918e614543fa8cd080d301a440280db003e3f6404b89431d16145426087a10ec21f1415e857c80d3007c148809712860e8c453401f81b6025c4a1801f0d961acc366869303ee20140348f31085e3cbc1d18a9d14862a7c5428a9b14522a8454c85b1233e06241fa8e4f11fe1c8c632908f126200f45bd84750efa09ec12a84930dd63af2034c0db012e250c00f86b30d9a1a4c0fb88050c4a04b44e98989144a29d453d8a7114e63dc4504801905ee07f451f92d700d210d403881f919e2072447e833d14ee12042d88163233e043447f890718de212c72187ea80d300641fa85c5154a39446528a7d0e46220446e870300d23acc21241fd900a025c8458a70825b025c4a18e890c4a250c00f86b30d9a07dc09687bb157e291c55589f9112e30547ae859b12e2341a0fcc3f508160e643918b710b5e) (ReplayFast.packedGroup 6 0x4c3c2c4819508090c7e72d858f063d0a5e36380f4851f00341478a55052e0b541a583a115de326c25d863712821d5c53782d714d90d2e006828f14aa0a5c1e0822303222ccc72d8af108560d2c577442b801a2dac42743c1801a0a3c52a829705aa18dc1d08aef1dee104429782ed143d0e86006828f27050a5e0118a3b05e62bba147c2d5001a0f04215819300462bbc14783a1000a0a5c4bf442ba4860aac002822287830b5400683c115de008c363879f13061884270807b00010f06094878b0782065401f847d08f20a3c97443c182520b541e082a30f0a101664d82228783001431d822287430b5415282ab04fa064c53682e714750d2e006828527050cce23c83cb0ac200342c3858d15520ccc3c286370cb200045778325270638d2192cf2d05460aa416a8075064a1e42199c65b16660034703834b004628ec52a8aef05e61e444a98be7001a1634554856120c90bc6265924a851f1aac07a42378d6e03d2102c5b7100d01261028ffd00910846267828a840b2d043e840ff899604ac22e80fe83971cec374821324b505ae6de8b6b273d03ce3628c1c81470ee43304023803e2bc401180f30a721b141f48eed04a9008e0798a3b15ba028c52a816b15ca0a3c295801f0d962bc40e587e90046095498886cb0fd2295400f8af106a214ac1758189040a0f2c6cb900c840b0a0438a8449205a12d43b181fd89060e3c02d41cb86a22b745728a3b0d320624536804f17c622741e58c3116b6189c788801707de11120b5c25501e61ae40e540a38146007c0d38af0817b09f42c240a395ba03cc0518a3b15ca1a640b5827d04fe29b423d81ab11522d6c33b80bd03fa007c26d40bd87de09f43c3851f1d3a142c0a780bd03fb0c3c757416b95ca03cc0518a3b02d629b416f81fd040a08441d0882c842307f42ca8254840b147c1878c4683fb03cc10281fd061e10444538091178e436a102cab9147605ac53682df15ca06ac07980a315a6008c50f8163014a0814208852b0986007c26d8237094e12e425a8e0d04220dd415c88ab18ba24745f48c770c2108461998335086a08445cc42378d9610442959216840b287c55c8a6d15a63d242cc8719046e2bc20b5c0f30606007c578842b0a7103ce1788a5501e6287c0518ad3152e081455c8a3b02c6007c578816b02ca2b9434f85f714162b1c20884c3267e09520b5c01f15e20bc452a81a7014608141788a55003e05ac51d8cd915e203cc50f8ad302c62a5c55c8ae50bee282c56384c31fca0f020b5caf115722a5c569816b11e23054450840485e328ec54b80f3143e00640518ad305e214d4554808302c619f400f874a8a6b095429a83e31fb914d651d80f3143e0bc454b801913fe267c4e08add19b2062400f8af10a6a24a4444889f03c246440d085c9104a2b943598b348b931be437d883b06a242748b888168a6b212454b82051572028c28d85351e9213d229aca97147633640798a1f040a2b7414284c30a6a2b945059283262114d651d818901e6287c1788285152e0064102863d0d661e2459a81a103c2220458d860d05024c4228dc3ef07ea1e6457240f3840a2a5c51d80f314da0a3c29780c314aa007c578851b0d4a06241a8804f113a2d6c6de8be309860f2c27288b115ca06ac645451b84aa0a3c56e80f314da030c52a8a3b040a007c5788ab9152e1ab431c8701102a2b940bc89050d3e06ac1fa804f0dd224cc44e440595ca10443a840f3851e009c05180f304aa1b8c98842bb81221d32102c0270146081429182bb1552130420287211bca3e7c73a90dc880b20b420286b311891016013820505762aa42e48a55147629b42608523152e2b9434f851b15ba0624202451b8f7e009c10282bb1552172412a8dbd0e0218e49e88222857713341474205840a028c00f8af115a62aa494d88a1129d0a3e00f8af10f5e24c45b590c4840b28ec54b8a1f0032028c56989ff133e270428a84c1040a0aec28590b5013616bc0b182f705ca218c4328c6518de246c00f8af10a363e543058ae50ac21c2c2bc869f240636ac03a85350d7e327452a8351051e390c0c2453587962bc41dc8f1725064ea228dc6b31be60952172c16305ee035215dc3b7098214541028761003e2bc43d58fe515d5081610284c10a2a1b7c85a4205840a14541db8760840b007c5788a3b143e29b417280a3034e2b941d08595218d028e51d83ed152e007c40582bb1316149c572869f014631cc0618a1f0b36282a051c3ed152e28ec15d898b15ca1a7c00f8af11016295410286bf15ba062428d8ab907ea028c50f900514da3c444978c6f009d028e4c58ae515720fd410286bf15ba062400f8af10d3e17f44ff89c100320bc41a88535079645b4563828907ea22746378b5b04a2028a29ac69f18ce403228dc2bb003e262c2cd440586a21c7c5f18883125e189c20b8f108577202c15d8c21003e253a15dcaa9003e2bc440583ed152e28ec28d8535143e0aec57284110d3e282c563856d080a295496983030d7e033c56e835b02f2316a202c01f080a2bc215dca3b07da2a5c29a8a1f0032146c55c8aa910161acc4508a550c5e020c178863712821b447c883cb00d6029453682bb0f8a1e22356cadd0d5a1f1a505cab914da02941fa81ab21a9280e9948332929f10446de45318a62253a4c1c30d1ded0c5e18b8307243a)) (q (ReplayFast.packedGroup 6 0x22140cd89950d3207fa0cdc7ab13e60d4417593c7117a226c7518814832f067c2c58535139600ac022802d008600a4020819f145e065c2a88584832f14d44e5851b02f2065c4fd8351219a4f1a0cbc535039e136c0cb823f03361aac3c28f910cbe146c3c38a1b167220244ff89e717fa16244e989df125a23120cdc535139600ac022802d008600a4020819f145e073c4ca858713f6066c2a8453589b6067c13f871a8a37136c17589cb0a3627dc16a807a8a370bcc17389cb04fa273a26dc58f0a6a27dc26d8179005600b40208043008a00a44ca86a305f2146a2c7c5c913ee136c0bc858f13fe007c815458f803e27ec31b806300be018403287db04ca1cf46a985ef13ce38f416a85670342163c30845c985f217244eb86a709b605e428d458980c201942dd85890c1d1726200819f0c6e3c9c39e89ff005601140168043005201042cac7b1145d163e6df81dc8b1709544fb458998ea1e422c3c2f303121a8c4b48c871fa9136e0158045005a010c0148041033e28bc26d85858f5627ea26dc4db139614d44fb855185e600ac022802d008600a40208d85132a06243518fd51862256484d4547803e27ea29ac19f04a9136e29a89f7003e136a29ac02b005a010402180450052067c29a89fb0f5628ba29ac2f90a6a01d40158045005a010c0148041033e28bc02f80610a8e26548c0895b12ba317441480d7138615241518301139e26341c187b70bdd152619e93c68a8f18dc03a805f00c21e444ac895b11c6317406b89c3011a30bc333866307961a4c35790908a6b0be43c8895d1052435c9e344bb867a31649e3444d93ce27fc9b792bd0b7618cc4ef419f889a067c4fb82f9097627ac3808eed1f6a05e428d86a707ba275a28dc51b0f1d12ee031819f13ee0be402f86a3089a12ec8c044db834e27ea120c7ad0bdd067e26d89fb034e067c1208fb313d509064e584db13f6113459a81a104820d4461888bf05d64f1a120c18900c6017c17581dc833f18f40e789050a6a067c120875a8a6b073c482844d1dda197c1a5451b97923f5226dc4db13d618f422687090cc20f2c00f89f705f2146c76e85a90ac2178471a89da8a37073c22684db13d618f43848fb9120a1d6a26dc01f13ee1a8c17c844d00c6017c3c784bb92b230c40f181a11669113622686b305f227da226c44d0d6627da226c69300c6017c6fa89591862238c0f181a10d2618f402f80650e6a1ad4348901f13ad110e1ed84ea875b1ecc4d943a38c7a43fa161d1690c150646320845d19ce4c2c9874023888606442938af30045080e366879c8323110c00f92ad003e36f4101802303220eb450f41918322080c26184e90046080c0628191183240b485b420395a6008c22184cd0a5e14ac6688a1f152e0e8c35d844d14aa007c1018af114da16640c8825505862cd428d85af03423b02226c023052a0e8a224c6c712850e8e221852f143e008c2248a5504060e8a224c01f08862b4c2668cd10a562a5c2978a1f02c62b9457885f7158e112413e8d7f218d112601186cd088614ac2978025061a1aa456984cd19a22a5c50f816315ca17dc56384c3032214545368255180e2a0c867858b0bea312a221c01f02d50e8e5728a1f14da133428a852b19a22a5c21589171172225c43083a3009e20b21d1ca6d143e0b6c56982850046073c4e089ff02c62fa469d913b050e110c1da837f074510d644a827088570fd472344058a3225e21e0c3e91a810e864c9844c86df05e4027434b8c7a1d6a199cbcb07b10cc64ac88e321210a5e00689b2851f1a9c211422389923f5a0fec78d12a62f9c7ff8e371ae2438a0c8c00d003e05ac006858f0986008c0c8852b03fa0c44186809587b6025427541fd801a008c2958bc4832300340c88583004601b41b78ab915a6396c00f8af114da07f41888a1f180e2a0c9568707164907f6006802304f2007c57886cd0f46287c0128c07040e2a0c1208b25255906460068023060e1b343ec84111cb61fa48578a1f004a080c3548a5480db01b4111819103fa00349cc800d00460c1c5b587e91286287c1018a5483fb088c0068aef15e201b414781fd0f22254c5f38f0d24de18e4647876f00b60e3c6c485af0a8e152468093c3157249b45b68f8883fb0034111939f0446003403692ad050216249878f7d042a154422d81fd0675088e11181918d560a5a036c00d03220a5c0368af1044718ec1114297801a03d414b802280db0034036863924dd0c7e3938dc280db1efc006819115ca0a3c18f8aef0662295443f930f1cb62b4c55483a11812198451d83cb0d3a01b218fc00d00460c7c2084331801a0a143df8191051e150c2f7835106962aa42088aef06662b4c2c4800d03222b945368331170628ec0bc869d23890d2e006819115ca29b472d858f0e2e0c7c5c18a97004628ec0bc8aef0d3e47120c8c00d051e150c2f78637080a2bbc0c88ad30d56088c1e0833311622aa2199ca5515e227043c8895318de4bb4409422396660ccc9864191801a1014577828f0ac2267c4e085430bde4c3c2c3858306962bc45548a55032228ec1118a9719260f2c71a42239b721a9c79b41918b0e4c3c0c8800d0c6e4f9c1114405801a008c31b86c71c0e0c7c0b543c1801a2bbc1a58637051e2bc4355887f1cb61e444a98be7074219841e5926c874300349f3434b8c6e) (ReplayFast.packedGroup 6 0x1e44eb80bf0d420414278879312b6317406b80d5011601bc42980b280f3270c13e8027138e0bfc0228043008200b4014802b082601e40a6819f12f905364e18027138e07048e391b3029a3b140ff419f850a065c02f802d00c200a49e7869512a6256c6328c5d01ae022c03a8857054e22340bc83d50c9d01e60cf89e71386065c01389c700be01140218041005a0184014802b03ce25644ad8b5b18ba247406b80d500f2026c8d9897d0d2a0cc44ef8f65077716c41a2c5bb0bdd0cc6020804300560114014802d004e271c04d91b312fa0ab427880b317ee217c0d088932455079e0cb8790833f270c0228043008200b4014802b033e276c1988345132a04144eb851903ce02ec0ff85d9080613242834105832e017c03283d10d4204143c94345833e009c4e382ff0326033a198c9c3004e271c0cb805f00c20cc4199c9eb196a01d463f4331817e270c0cb805f00c2079c04d825d98fa03520f3c9c3004e271c17f819700be01140218041005a0184014802b236625f49e7869512a625644ad8c6516b6317406b807504ba0aac0bc8bf70342079c0f684bd0be509760cb93cf12ba20a42a4419f938609f401389c705fe065c02f8045008601040168061005200ac12e80bf0a4a067c4ca8331236625f49e7869512a6256c6328c5d01ae01d415381790c9e13144b94331805600b40208043008a00a401389c7033e26540cb805f00c2026c19880d512fa31744ad93ce833f0bfc0cf433184fa009c4e382ff0382471c35e832f8c7e280205fc9c3004e271c19791c72366053405f432f93ae065c01389c700be01140218041005a0184014802b12fa1a6c1ec88e711c6212c4ac80d7279e01d465a89ea84bb065c02f8045008601040168061005201940158511098217740ff85d913ea38b428489d913ae0fbc04d897d0d3610947d780d483ff065c01389c700be018402d9197037a0dd45fb809b131a44e406a419785c6273c01389c703fe27fc0cb89ef038218fc65b419785c6273c0ff89ff0bde0bbc4e582fb1386065c4ef886f07221eec4e9419783fe17bc17789cb05c6273c0cb89e705aa009c4e3806100ca16c4307891b1202313c8cf8d5913ae27ac0cfc63b033d07fe17189cf032e279c0228043008200b4030802900ca00ac0ff89df0b76183c48d8c4f065e25f43c6869304b90cbe01389c7008a010c020802d005200ac59b859484bb065c4f3806100ca07fc4ef85bb0c1e246c62782ef13960b8c4e782d5004e271c3d88d5913e6284c4f541ff85de272c17189cf05f6270c0cb82d5004e271c0228043008200b4014802b09520704264897d03fe1a6c46e89d683ff0104021802b008a00a40168027138e0b8c4e782fb13860bbc4e584a9038225f40d0819713ce01840328cbb16b621a44f9878d12b624743d9860f257a278c2d790c883c71b0c4a141dd8ace07743c64197832e0b8c4e74197832e0bec4e1419785aa032417789ca8193009c4e388c301921e0c26281970a661b3c01083bb23c1067e36488c6832f009c4e3819713d6078c46340c9804e271c461827d0192067c0cb89eb1286078e01389c70d261ac4199878c833f009c4e386cf004e28ac4e3419793b6275c350878d07a20cc2064c0911022063c8c24027804e27dc17c819f20560104021802b008a00a4016819712fa009c4fb869d173e009c4fb80c913960104021802b008a00a4016819712fa1a7425d8041008600ac0228029005a065c4be806300be009c4fb869d03c606ac4e7827d1faa05e403082a305520c0403a89c318c21e52064c041008600ac0228029005a065c4be802713ee1a740e7806100ca0a14064895912b62574618891d105207fc389825d1012235a12ec19f04ba279c3da89d31c32278c2da936e84bb067c79887b513a5032601389f70082010c0158045005200b40cb80c912f9067e01389f705f20104021802b008a00a4016819712fa1a743c7825d004e27dc17c89ff033e27ec020804300560114014802d032e25f434e81cf12b22574618882903fe1c4c2a48b3884bb009c4fb82f913fe067c4fd87fb0082010c0158045005200b40cb897d0d3a4fcc83789e70f1e15840eec95b123a4af20cfc02713ee0104021802b008a00a4016819712fa1a743c6802713ee0be40cf89cb12ba20a44ad8c5d12b230c4020804300560114014802d032e25f401389f70d3a018c02f806103c606840d589cf04fa0ecc1ba82cb05a60c040b8c09b02e1067e4ae8829004e27dc17980cc804f009c2a3419b8ac61842066c351278d009e0cb81cf0336272c06682d505ee0b7c4e189cf1d5e009c4f484110f5a278a066c19b1396065c0e780cd278e263419e834506ea274c13f819f139e0e0c4ff8a2704ca1ffc3f987f11bd6223a0cfc27f1c26071c02c825d140503360cd89cb0082010c0158045005200b40cb897d00c6017c45e88c1110a247406686930d3e1a644eb89eb07da067c6c589ff065e32740bc89cf03560772197c041008600ac0228029005a20542ca419f93ce1efc0308065089a14ac308800d0c91037618180dd19390336470888510ca272c020804300560114014802d032e25f4031805f00c23f540f18179034206ac4e7827d06062e5c153809b00ea03344e18eaf09520cba0cdc041008600ac0228029005a065c4be81cf050a0bac1a893c7117a))))) (q (q (q (ReplayFast.packedGroup 6 0x976007801102c6097212cc121136226f404b89c11c7226f404b89c1001a26cc09089b106ea09644d48399072e27c402d8b69054d09664de82fb03bb00444de80130cfe0ae204bc09713520b8c0098097135200444bd8d4a812f025c0ee89ac812f04844d8809704b231ac1d64259824226c42648097024226c42908259134a0c14309425985f20cca04bc9a3012e269417e8332812f268c04b89a705ea004c0078011002a2dd468a89b712b2256c4718b5b18ba315406989bb01061b0c31c8701135e38cc4d68eed0d36185a04bcd8712b6317417d8013001e004400a8b7501a6025c4db419f84b2269c0cb89bd002600540cf89bf06aa26a41718b75136e0cbc349869b0d3a26b44d28b010e26064c3c290070cd21f2c4d783cb07ce1f5c2b08324865f065c4de835513520b8c1974355833e26fc3fd89c106aa26dc12c89a704fa04844d887b113760dbe2648bc286ab065c4de8013002a17a20cfc355033d0cbe0cb832f13790d560068354868b269434e941284b309644e0800d13661fec1534259832e26f4009801505de09644da834510120dbc4dd8da518a90dbe00a8013032e26f41778b75136e18e409089b1137e1ebc4d58c0f06ab1eb44d9434584b226d400a8013032e26f41778b75136e26a456c88a5115222b46378b5b12ba315470f89bb0d2618e438088090cc60dbc4df4259832e26f4177825912f62b62199c69d065f1e3c4ac8b5b282509663ed81970bfa005400989bd05de2dd44db880d0e260a1409089b10f22254c4ac8c6f16b631544dd863904b22ff44d584c9125909663618663099205e44968d29135509063da89aa833f1ea44e041978ffe065a034c069061a1122090c241138209643ff819f1366004400a825903ce13fc47f8be70482270413289b5253204844db86970d3226b44d2801f09b241f475b89bf134e26bc1c489a28243067c4d98011002a09640f384ff120e22b44258241138209944da92990242003c19789a50d3e26b46fc833185ca268a197c79f05aa3a1c56c4259937a067c4d98259054f1eb44df4259a5321a544db8241138204842788013002a1fec389841b12062d6c33d87230fde3e3c3f887790816125412c4241833e0eb20f3c5c50b62008c13289b4833f066c4de800d13820484278801300220054892841b224e1a7434a8903134a26dc5ad8c5513761c0431c8355033d077600980150d362d7c3c6419f85de269a0cdc00d032f27040b8c01f029b1ea44df4121802600543498677126a21248364105a4a6269207ec7931ac641b207ac6af0c6e101c640843f092e13241b640cd89ea2aaa064c27d0382471c17f832e817f1674045cce90f762b1203cc7ad0ce22afa032ca611491018e10a80fd08a600fa02bc05500ae280c07b406185a60b34182915280bf007c561404380860c446a94045876e1992021c2650d761d1c31e8a6f0d120fbc34581a10242010c02f800d008a28443d68a1c808b01843d6804505c2297a030cab70fea29ac05282e11e09017e344875f0ff101163d690ad15560a4c52f8f030a89010e4f88d26808327c445a4007804e001c0078844804f009c4fb85470f520902015c2d71905009e0cb87910086257441489511636009c0d08079139e065c280802b0081010e4f380cd0bde27fc0cb814d06ea1e44045895b0b5e24745b892bd0ace27ea013c02713ce01e44e781970f222574414898d07060ddc020c9ff03fe274a016ced10fc900ae03c89cf032e018c03083830765009e0cd802680531784413402793be02fc4eb819700be01943c8895911c6009c1f784250d3610344f74027817e275c04585af032e1e444ac88e312b6317406489eb00ca018448e86110ac21e2c01389c7008a010c020802d005200ac4a5897d0d3642441e5810513b6158c2b989e313f603d438992e8820b277c0cb805f00c238b47fc851709da41dc4e140c993be02fc4eb819700be018403286a1020a10944ed83ef1c5a3fe428b81710a1d02fe01389c7017e27bc06489e70336277c31f8ba883370eec04540c9804e271c05f89ef019203344ff40c9897a1af4401873d1ce6283205fc1e70192279c06685ef13fe009c4e386cf032e018c0228043008200b403080290056256c4ae891d10520ecc1ba819b13b602fc4ca869513ce4dbc0ee85af16e227ea0cdc06100ca066a05fc4c5033e144c05f89de833f18ec6ae40cd80f2273c0cb83830199032601389c70d9e01e44e7819f13f6202415389ff0706032434a89eb0f6229444f942a7833e27ec4048045008601040168029005607fc4e982830f7228ba0cfc19719fa067a0ffc803144233d43a18674833f01e44e7819700c601841d98f3d06ea0e0c4e989ff100633d446640c980f2273c0cb80c8829b065c066ccfd1319032670f8c4d131902fe4f385b126dd02ce5bd901a80f301e44e581970f22257441493c7067e274c06689fb1e62279c03c89cb032e009c4e3806300be01843c8808b12b625741dd8c5d123a20a44ef92bd278e0ecc2b0833d067e0dd44e98281066a391481689c301ae020c4ed84c10afa13b2045c197204501e601389c705fe01e406489e7032e079c13e806300c201944ad895d123a20a430793c707660cf41ba8a2910de276c4ef8ccd068901e601389c7032e017c03089c30666270c14282ad032e017c02080610052) (q (ReplayFast.packedGroup 6 0x4212035c0531382090403589a9001e004c4ac8c3103c205e44ad8c5d00a6270400880df10de268c06980751fd6053206fc09713720e341c7805b081e1d044fe84c90a1e178c1d6406b8026254458d8053138200446a5405380f626f4009801100d6269407a89a905ce014c4d68ba11b71014e06f89b1012e26e40b88053136d05c603d89bd00d6269407a89a905ce004c0088ba1213503d603589a501be26c403d89bd012e26e40a180f5135a066c4db909b00d6269406f89b101ea26b44ad8c5d012e26e40b889b5001e004411183308337101c31b90250d5e1d3c3468687087503d603589a501ea050e03d82f9137903d607a89a7135e037c4d8814300d6269403d89bd012e26e4009800f1b721a9c4a98c1317ce05e426883cb07a244ac4db40f580d6269406f89b100f626f404b89b905e603d46008ad881eb01ac4d2807b137a0bcc06f89b1012e26e4456895d1b7226b407a89b502e3176c7b98b0281eb01ac4d2807b137a0bcc4d788ad12ba36e44d688a517ce037c4d8800d1366025c4dc85631f0a426c26889a3136e0f2c29080f480d7037c4d889af00f626f404b89b90026003c0088171134e01ac4d69201016e26a44d193651c2901ae03580df1362025c4dc807b137a1cf435089b7081a08ba035c06b136a065c4d7800d1366158c03d89bd02e2269c06f89b1012e26e461a89a3040226a416e8793163a2b620cbc0970d6e26e2035c9af01be26c40b889a7012e26e4206807b137a025c4dc85db032e26b400780110992141c28e89a305ea020c03580d307a221844db8b1b15f62b620cbc4c9161505c606f89b1012e26e40b884c9032e26d42ed8b0a832f025c4dc80df136205c490089a900f626f405b89a305d2097205bc6bd080e148405b4171935e037c4d88143012e26e403d89bd001e00544d6817109a223dc47184230d261a844db863703261cf4022822e828700344d98097137215842b1856d136a26fc2ed87fd21661f4412f8c8524d2016c23b81430c61037e03d89bd01be26a4171813482e3025c4dc83cb07a238ac4db413589e2048603d89bd210e106a06fc4f100f626f420d884912b61e444d7807b137a025c4dc82f905f60bbc4d289a3134e037c8e389ad068248ca06fc4f100f626f420d890311c6025c4dc800f002a037c21e89b701e71a847fa40df80f626f417c89a480f703cc03d8c15083501ee430807b135a03cc4d880971372004c00881211352037c4da813513462c244d382d7056e22ac42480cf8022005427e91870b76033a09ac00f0022058c17080d4824301ec4d683ed0242218404b89b900f626b435c800f002226d409a89a71612268c17289a5062e228209ac121135e218403d89ad012e26e40088c3d0dca268a090c861012e26e403d89ad0d72003c00890af0fd226944d180df05ca26d206fc07b07da26b203dc07b01e626c404b89b9001e004400a898b136a05c44e0800d0ffe354c4d98a2305aa079c4d184f7120e212c696407b81e626c40078015135e01ec4d18121136e0f4409a89b520da240c47184230d4a037c4d24135935e04844db83d101e626c40088015003e26fc8c188f1182a13dc7f781e7019d048603d89a3012e26e40cb8624819f0a5c4e0407b819e01ec17689a680f7033c16a809700f626e2067c0f3136226bc04b89b9024226dc067800f0022020c0698861182a41b2090c9af012e26e4007801107a201ac04189a702420a544d24121935e0f4404b89b9001e0054352842311be2f9c09a84d081e7025c4dc800f0022005407989b7032e3f2c4d681211346066c4d286a5033e26bc1e8842311ce212c17281f91369067e04b89b9032e3ea20cdc1211346025c4dc81970026003c00880e10d7608e44d38fa713520c4c70a89ae8243025c4dc81971f9626b407989b70026003c00884750a46377c4d489a70336269416c812083371aec98a41218d4a062419440f3833626cc07987b3138103ce04b89b90e7a1552067c165134d025e04b819f024226c406780f3136e1a5c34c89ad0afe2692079c1211362025c0cf80cf0d263e9c4d78013001e0044079879f0f3a26b416a85230d3e268c4d28e8712ae26a470a89a6820b1fc43f792a713e1033e009800f282624dc44581dd136e033c082941303ba26dc49b88ad126a2ecc04b819f024226c4007801504b2309c3d289af1fea26b212cc2d5060e2b62067d41303ba26dc49a8bb3024226c404b819f001e00544d380cf0afe0c344d68c271fea26ba067c097134e504c0ee89b7125e319449b819f024226c44d2825913520c0c63980cf184e147c0bc89af171226b212cc19f024226c404b8ddf134622b400980111b29077649b88ad111604844d88097033e004c007801103ba269c4ab89a504b207840bc8acf019f377c1818c27019d09660cf809705aa2f020eec937115a24d462e8097033e07744d7825913522b6416a82d9129a269212cc097033e04844d8800f00223f6474389a327de26920eec097033e048461b89b0812f09644d189bd012e270400689b3024226c40ee82e305de26a44d3886f07221eec4d541dd84b2268c4de81dd0f2225645ad82b913520d1409089b1099223b44d6869b28250ae64a88b1b054f004c00882b683bb09644d189bd024226c404b89c1033e14340ff89a913560ddc0ee4259937a0bec12e82591369) (ReplayFast.packedGroup 6 0x24e46de44578f16115c04184d311f6300c3d4835100460ac43118a5e820b041427bc2fd0ffe008a26ec6390d8e1dfa26dc4771b790bf623b82fc820b1e2c22b80cf020a095225fc93127a629743f744bb955606ac34f810c89672ebc54d446b8722124c235814f17350416380863909661cdc08244b398921c0413286390e6e125e3f889cd0dcd11de3c5805e88af017c562444d829a3752224c05900aa179221fcff31aee2eec35a873f0a0910f61f48445078647846ae443b8ffe2dcc25f849523a910d60d58b3b22060dd45a18022857714bc15d4425898a411220fc3e3083d108e049841b96321f5a207c4c120a5102e13e8a28880f0e446848c888577131415d419d8f924e1c5884025833a42bc01244058c2a3d1a1f3c223119d0f66262909687ab013421a43bb8f3a202c6c5825683d307a46a943b78c6e3e421d6c2ff03c509be1378666874732e43a08cdb00b50e669f28a54872f0ecc1c4c22704bd0bc60b182fb22921e5210dc00d00aa040c1c4821b04fe039c0a88cf30b1a4ab210dc3890206130c1cb858d206633cc17884510436406c813439786aa0e262618d8908ba19048198e5b042a4c2c12190fa86ab0034956434595de2b745ce8ae48683040c19a90bb08aa03fc01f421b80aa130c72d821b206613b487d845120362ee2199c59915750cc67ee8ae8865f1c7c4524329957e0c5e6838a88862712cc556430d869e38ea17ec7a915890bd60cf80f283fb05c40794027a56202ea007c00f004e07f2176c00f004e1b62174c027001e2582076c02701d90b9e00780270c390616013800f03090b9600780270d010b66007802721c50b5e0078456831b009c0c64099801e009c04c41d9804e003c0ec4125801e009c09242b9804e3eaa110c00f004e0882155c027001e3532153c027001e36ba14bc0271fc50a3e00780271b3d09ee0078027174d097e01384dc84bb003c01386fc84b3009c00787c08483003c01389e08473003c01389dc8447009c00790b88403009c44841fb804e27520fcc0271f6107ce00780271fa107b6013800f1fa5079e0078027160d07860078027201d07760078816833f003c593419b801e009c5824197801e009c4234171804e003c421414d801e009c40f4143801e009c41e404d801e009c0264135804e2072090c027107d00c6013803081fb009c41d40f5804e2caa079c0271a3d037e0138b6081b3009c5ab40d3a4923bba067c7a9004502ee51c8a6b15c62a5461d8ce0812f3a4c7d08a3081171df48ee827a80f70d8485f85d480d709f43488273038a07cc0f682aa80a71b3c21f40418116247a00ac7870a5a024422140138ac216a2008c0931631003e03d89bd001e26a417182a7115a257403d89bd001e33044d4400f80a6131400789c1012e26e403d89bd0026268c00882d505f20bbc4d289a7038209f4907917500b6065c32b401180220482009c011136201ec4de82fb01a5004600789c100f626f400889b50026268c17d825c8027025c4dc80530a2e3b4c0204011801e270404b89b900a6176c60b89d922d602ec67f805a801f014c03d89bd001e004400a806b134a0be406c89b11ff2004c4da8511019e268c06f89ad0d4e317c3ca807512b2238c4b9828e81bf025c4dc84050759033e02980971372103460f401380f626f403589a505f2004c12e89a2802701ec4de805301b23fe44d8806b134a0be404b89b9001e00540678fd70c6e26b46dc80df0025036603580d91349037e4ac817911c60a3c1e586ab0cc9036603d89bd05f204d2069c011002a449a009c07b137a004c00786a7193236e2067c05300f626f4009800f136e426c3518959186241ec0f089a702f21cc2035c06b012e26e431b80530f6a0eb44d584c3125901ae03d89bd00a6033c03589b1183e268c17d825d136a4d5c1d6406b802a26dc03589ad00f626f4350878d12a2305483540cf936e025c4dc80cf2366269c06989a3060a43f4140824081a701ec4de89b700d626b435082ef0f1e256c62e8951182a25644718053001e004400a825d136a108c06983cb00ea03644d88ec91366448c0a640d980a620840a640cf80f626f403589ad0d42025c4dc80cf13460bec206807b137a03f44d840cf80a601ec4de800f0022005405c89b10f1a25644a888e3182a108c21280cf09fa3b241e584a7136a16bc4d985290b0618b406c84ee80d7025c4dc8401012e26e435e81c10d1a18f407a405380f626f404b89b9001e00444d7806b134a050c4d182fb0f2225644a8895b11c6305462e841b01a6037c03a89a700a626a40e08cb5236626dc05d80f3135a1d048c4405380f626f402989c10286268c17d879112a22c6c009801102e1050e0a1806b134a014c4e089af00f626f404b89b9002600444ac895111c62c6c60a841b016e26b407989b70d6208044d481718706310a079c07b137a003c00a80f2828701ac4d2807b137a025c4dc86b7028626b43c8878d05aa1a844db863705de0b8c4d388c71351050e03589a500f626f43c8809713721adc03d89bd05de0b8c4d389a9038246cc13a8ec5273501ae03d89bd028606ec03d89bd00a6270403586a7135a025c4dc8c1508360e8c07ac7b1137501ae03d89bd03f601ec4de82f900f626f43c980531382025c4dc8013001e256461881e102f201ac4d3907b1b0a053206fc00f0022))) (q (q (ReplayFast.packedGroup 6 0x2c6c1c081310761017e3df8dbd1e3e200c39b805e80a312b430180ed07610116171895318de0a2c4ae882912a22c6c8ad81d71de603f403790408087013444a402b899223b2013c6951f4a3e746c840258f6228d200fc06f056900660b480b501e1000600f804302d6010c00c8001004a00ac54a80270a2a166c12b402b804a006429586cb0775009e0128a6b00022b8c00c8a1d156e4cf4012801900861b341dd8527064d00960218af104aa4e249418db6800300040158a38800300640008295004a009a015c04315e200ac53589c914a6000456d8019143a262c568878115020a0412a8db709862d1a019c14d11dd00ae156802793161acc00c80430776145419340198056006401380330502010c57887b11e122ba2019c0432029009e02182291cf10066013801900661b2c0614033947229ac57181ab00862bc40008adb14a6191436585411529009e359801994d61e8c1878a53000214bc16a80430fd628e456d8af10f662b14261801915c60cbc59d40198f460c3c297804315e22ff454087b3158a03bc12a8b351db246a40e24001808605ac4af800100862bc400c83270066009c261804505022f0c942404580864e7a013c043004e2bc2019c043000200641938a1d0d7e49d45688033154e14ec64e8a5321d2011432440198d7e006453587e900d1009e3d984da8033010c35f8027003228e4231816a804f010c15d816a8033073c15686bf00322b8c46483b680330b7c0e7804315e20e0c1568001006619ac05d80270e4618e438093251029000600081650032132450e8a530c6e1afc5f08ad100a2011428a83bb23360e8a022c04315e20114553405180861afc5f08019143a00040b28a5315a2111c0288aa70c9243a2028c00109921afc31b8cb90a2a10341b640198002043423a85aa8003043451c86bf17c200cc54a804315e22b8c34f80190a463a548248a53061229ac73587b315d22b1431c87010ede000407782910396016a00cca1d0d7e2f843cd812d0032000420f8c2880331afc0198a95021a28e4571869f00862bc400c8515193a1d9494240198d7e2f845688043088e043451c82f700662a5400c8aa70c923734874891b14a609f406e830300a1043635f8be115a2010c2198a1d021a04b41838c29154e104432484471b9a43a448d8a5311ea25da096c043077614542088e78821b010c35f8be10866059441583bb0a2a04b45b58e788067010c0b580330a3e1b142608af904a900ce0198069808605aa019c801006501165b591b5126100ce362886b00d200cc0218af115a21e6c086852b08222a9c2f58045123623d426887b107960cc2086c04324ea2b440348033143a1b146238c9d2186294c21e8411154e0114874406980862bc4034853707da1ecc562800101de326c0d34069808614c419340458ac210943244043808a010c1328ad1001a043450e81e90a3e14ac3fa8ab70c922a9c0348a6b21d24bcc52941e9808a362a086cdf9008503ae31e874723cd01a61328ad1001a243c00340458d96010e1328a9500d22adc00687f50ffe03ac086804512722b6c0218ae3268e30ec34b879f0c46241c7278311115a1c8c6f1931c808704340218254821b28e40758265152a01a455b800d0fea043457193470d3e240c5ad81e91b3a124c21d872317b907a603487ff152a28e434f8c3b1ebe35ec535410d84ca1cf46938449087503ae1328a9500d22adc00687f50ffe1a4c36686b314722b8c61d810d1c9e06ac3918a6b16e611ac0204069873e1ffc006874500810116034804502ca294a022c6c703d23cec50e8069105629ac1708637001a001c16d8aa704ca2b44324808312263f6c0bc833f008a2a0450380ea80d31b1c0f48f3b143a0b6c5538265001a2b44003806914a63e1447d8c030c46289c5358931067e0ac20f4c00d05b6099432487f503d24d1c47f8be712721ffc126875485b7003400384dd0f6e2ba2051c63b01450a4e03e808505e9033e067800d0f5a001a101c5a11631069e31d8e32828b0bcc0c48bf9213503e6010830b01f228ca082d1f70f1d038679f85f90bca051407840d58d9e28aa02fca0f1b79001e12a8007145a017c52382eb020a2af40c4801f158a136c3ff873718921fc43d7893119ea1dc41c8849514be475402786b3112e2afc58d843480bf007c02080d50d962a2402f8abf09b61ffc0038a2d063633d425f85af13e211ac25d8a5e81ab017c55f801f158a136c3ff82651576001c516878b19564b4c3ce8a1114be035449884bf144e16bc55584bb119612ca06ad1091929017e00f81a71589001e3c5805f000e0bf432482650a722b12003c007142200ae3668462800f174426c85d12356291c0708abf14be0b6c0828abd0ba22e3454486970406031417e801f0d9a2b147d385770af22aac1498163085600ac4908917117221841bf838127c644ec00380d481c3174410180c5020a038435d8025148e3e9c52f8aab0526058c6e08023003e2b148b2802a84072aec405852704050bf617e8a9b09ee3374508801f0d9a46ac5628fa70f3a297c555852706662aec60384bf0b5e1b7217ec4f705fa136452342fd88ae284427b90f508ee2b1417e8023020a2af422b8a1109ee3adc54483d11556134447888f5182a25ac8dd87af0cba12fc02185af0651115e22b84771589115e3df8457148e) (ReplayFast.packedGroup 6 0x1efc6de8ce9132208ec14d837507220e548fc83af14be27940ad8ebb23c6007c240917103cd0a6e0038ac300ce1e444a98c2b23761bc411d87bf1b7a3c7c14d8aab13e2259a14dcf1f000e2b0c02f8abb00ce1e444a98c2b2376104c1a88c0d045a31bc145895b123a254460a87bf053636f2158c60709ea1214176429b92ce16bc30384f508ca268211dcf1f047633a214ac69505de46bc0c188b31d9a416c9178469057103260038ac30f1a356434980c9157d0a4613e8f2d115e1f9a141c48703ed021e07e82d910aa021a045c15b01aa0ec203dc05f0ff601ec0bf85af011507965a582c3003a0eac0f24265812211ca12ac3eb045708ac3eb410d8c6e394c08681e2849b3e6c15340ed8e6e1fec07687f08477085c37583c70dd1074633584130b5e27c41948aaa809f001c561805f15760bbc3c8895318de1bc46278ac106a2030c53a8ac713222afc01b86472352297c225804f008a01a4116837506fe048407a8967033625242d789f109562aac1f8872f092102f60038ac3017a1a540e88a2c846316bc71641f78b9e050c48841d1957a18e455a41578f8644f410b89f0806f055c2d78e051556001c56181d1158a019c3c88951182a259415681570b5e38145558007158607441188a47006e2b141a881f714ea0e44140806705a613140e08a2d1b923d5c55e4037800e017c5628ac300ce1e444ad891d12a230544a98c2b17ce2aec4c88a9b0c9235c46e2803709f23f3c8dd8347275a02bc116885901e508c60fb8a7507220a040038ac300be055c70281d1158a019c3c88951182a2aac2d78abb0476192427c8d1b013608c4508423b83ee29d4140823b1e122b0211dc1d10f562b120fbc24d03a307440f1c7fb185907460ab85af0722022a0abc15714ea394c12641578e7a44f209ec4c90d0504e60ab80a101a103e61e58cae81ab04e409e84f880bf017c07c8a4680bf030c53a805f01a9072e91c8ac482cb0d8438d41199c1a0fac33382a11a8103e69f9805f1589018e10b821500c6355402d40d59e622b1205ec00715861a9c34e86a315122afc05e8abc80cf1efc02081d105aa001c561811900ce2af417181e314bd019e0038ac303ee001c56180f903a2019c08c80071586035454486a10f1a25645ad81cb0535046600381191585019e0038ac300ce046617c8a2c80cf001c56180f903a2059455e80071586019c54d87bf0c9209f465a807505f6284431d81190d2632fa0b2c1d105aa001c561823b0d261a5455f825514be09f48e391b30c7e059212ac00705c62b0a11dc00715861efc0e882d50f1a254460a82e305f61ebc52f8a1114ea09f46de8391231e21bc16685af12ca2aaa033c0071586019c07cc2e314bd019e0e8827d000e2b0c07c8a8905aa1efc1d68abd15c21a844ac87ab16b62b0459b8abf05f6284404890db1022131411f8179245e0f2c91e84ed15560dc41fa867700ce36f207cc1d1000e2b0c07c81f785f6284207cc52d01f20f620e8c00715860bbc52341758ff61c4c59c8f2f08f2406a078c0a102e1031e1c0819a81870c6c4b6831b000e2b0c17780c70b5e030c55d85db03ee2aaa063c33f0636001c56182ef0476095452f837704ae254c4a8895d02ea01a46378b1b105234a414585011b02456c1d7824903a201bc06380f084af001c6628ac284ab05fc126c7af158908ee0038ac305de1e444ae87af10522b14699817f14bd07de3c8817594ea254c3d78ac512ba20a44a88b1b18de0cfc0038ac305de05d42d7896d02fe394c0fb8a5f157e2aec1bb806907364c4c2dc915b07aa0eba0fbca750f5e2b14404828303ed05d653a87af158a030c3da8abb158e2024141871a818729d40ba80c30f5e2b143da808b158d05d60038ac305de13c40ba8790845f02dc55f4175800e2b0c53a833f05de254c4a8895d18de1ebc58d88291a520a2c56287b51f822b1c0458a5f06ee14046c0915b075e40e40e8824900de03c6058827110f2217a061c00715860cfc1428a5f06ee0b8c4c88aab198a254c4a8895d18de2c6c60a88291a520a2c28083af02f2402c0d0817503a209241358a2d05ae194c18b408b8ff6022c3f887370e35022e0038ac30ff608ec55d817f24661fb424a80f1148e48e45ef827d153641bc0618561157a346c50883010f9e1ddc04586930d9e2ed471b40f1a4660dd40038ac30ff629d4177833f198a257441483af04d603c438181f78f722b020f4c39103ee0e442fe81e90453456444741f78fe21fec0f741eb872216bc0f4cb7103dd075e0038ac30d461a545168b37157d017e02f8ce8806f15ec1778e350f2211a401b41cb84fe1f6c1c882ff18c60b2c74685df03423ab4572800d157d05ae05682b5027a4222043c4d526d6021a05ec401017a1abc1f48cd50c6e3244117894b0eb207aa0b4c5af1e92396c33740bd82d21abc31b8c91193613146ae852d0a560fa47c880bd012613b4002932682d31abc31b83e902d209f47c841698c6e22ea0b2c2c9140104c6026838a825b09f45a3410d8d560e82078d3d516d103be0778a7f001a1eec56140ef9ffa3f82076c3950726016c3a1870316d2126c37583210fa503760fb8cf50f41030e38987f11f1e1b0c045403986c2175408f803880f741bc0068bbf06c209fc59c85d50f9e01ec982830b281502ee07a87ad132101a64ae882912a2)) (q (ReplayFast.packedGroup 6 0x383c14c8a9b01ba0cf42b08aab05123ffc106808b02f6079a022c045003e2b1401b8a4704ae254c63780071586030c53a82ef00d3383c0ba86c3067a3b2a022c01f0e262b1201cc01f021a2b1201bc045006e007c562805f0ff636cc83780390e35011602280071586017c55d80371536007c5628991158e25b430f827f06c23fac152870305aa16a43c8856112a6256c4ae8d3117ce247441484d1079601a40e1806f08e6064c5088abd02c6020468d8b4b1eb218441d883b30b7e089c027406f958e070c52f801f158a187c381896d000e2b0c5169313157e46a407b806f281501a60038ac300be2aec01b8a9b003e2b144b6861f158e1c0c2d48561008a0d8413f82a505aa1e444a98be709a22574414895b123a34c47ae828513220bfc1808a2d1422058c0408d1b0c221f84230906107120ec2022c0071586017c01b8a9b003e2b1403a804512da187c13f87030b5215840948d3109a6169416a82e305f22f9c23c8a5f145a254c79180c91579011603a80450ac2007c5628b13003e2b141b0871b00cf1fec6d94045800e2b0c01b8a9b003e2b1469882e305f6297c03d8a10806f007c5629239008a007c56280371c8225b430f8233042a2cba022c01f158a00dc720859f0b4201144b68d2120be0d72022c01f039500de00f8ac5006e16a491c896c806f007c56292390e06187a00fc7bf1b7a3c7c39b8069006e2afc674801f148e09fc3df8dbd1e3e019c0038ac300be2aec022812f165a0e5455589670f2216bc6f5895112b6346c7068b1b182a2474508845f1a0e13d4303843107ee297c257839b006501a6674801f148e09fc78f87bf00be3c243244045808a2a6c674801f148e09fc7848f1e809f03d467c4045809e011402d404f99d2007c523827f0f7e36f478f8217072619047484045800e2b0c02f8abb00ce1e444a98be709a2256c48e8951182a30ac6988037157e1efc6de8ce909020114555804f14be44f42d786071a0e119c695835307ad013e02f8abb00ce001c561879112b624749d68951163600dc55f801f148e1eac78f87a9073601344a4873312aa28b4027878300d22af43808c0880d305c4475819b00be2aec033800715861e444ad891d12a630ac5f38b4b06a63d6416181610175013e00f8a471e3e168c674404580ce001c561879112a22c6c4a98be7003e291c3df8dbd1e3e33a42f6913d2342297c1ba82b50992026c71f850f157a100c5a58a88806f013c2648069000e2b0c3df8dbd006e297c02f8045153633044a98be70c923c7c3a38ce90ee6016c26883cb0c7a032c5448b4b157a01be3558eec80d3001c56187bf1b7a00dc52f805f1576011454d8cc112b624744a88c1512a62f9c3248f1f0e8e18f46748b2d072a259c2d78607019a0fbc20a8f271511013e78f8ce9003e1a0c52340459e3e18f400f8a4719d21314591401f8f7e36f478f8ce900ce001c561805f157626441a8879112a625446378c15051601d400f85610c9215cc2bc8577098a013c240829b00d200dc52f804506ea259c2d7823b01fa21540378b2d1556402c6dd808880df016c10b8cfb09d901a6027805f0f7e007c324856106a2019c0038ac315761e444a98c6f051601d44ad891d12a230544ac8b5b157e01bc5d6806915561224247860f02c6103c508406f800e2b0c34d869515120f0455e4069957e013c02f87bf003e19242b0835100ce001c561879112a631bc145807512a230544ac8b5b175a01e455583f31512144c3b4404f8f7e36f478f87371e3e017c3df801f0c92001c56180670f222574414835119d2013c0e8806f076a47e4125817100d21b8c52f406f9322017c55d801f0aee15e4027823b01fa21540e8857306a2019c0038ac30f22254c637828b12ba20a44a88c1516361efc6de8ce902b6058c0b88089048e0924805806f15560adc4f882ca8477017c3df801f0c9213142b0835100ce001c561879112a631bc145807506ae209c55e41d180be2aec00f85770af215cc3df86490ac20d44033800715861e444a98c6f051601d44ae882912a23054606899110a203cc69d816314220224207900b1555013e02f8abb003e15dc2bc80071586019c3c8895d1052254458d8351181a1efc6de8ce9132216bc300913d076a47e469d8a5f1d760e040fe401f800e2b0c033879112a22c6c4ac8b5b12a630ac1a887bf1b7a1eac78f8ce90f5246ec378829b0476007c54482bb0592279402785af227a297c03481d1157e491432383750932478c0d0887083a31a6c1cd8143009a24444a485cf0e662f72027c29b000e2b0c02f8abb00ce1e444a98c2b23761bc411d801f15120aec1a88c0d045a31bc145895b123a254460a8b1b0f7e36f43d58ce90f5226447ca905b05da097402781d107360b2e89e8a5e85930a6c0038ac300be2aec033879112a630ac8dd86f10476007c54482bb06a231bc145895b123a254460a8be70f7e36f43d58ce90f522cb455582c90b5e3e5482d860709ea341c20a804e85931efc6de8ce9165a2aac1ca812f12a22c6c4ac8b5b0f563c7c3d48067000e2b0c89e924514be2afc1cd869b009a10dc5ee42bb800e2b0c033805f15761e444ad891d0f7e36f467484810956016c3038b2d0b722aaa14dc7bf1b7a1cdc78f401f86a2019c0038ac300be2aec3c88953185646ec3788c6f0516257441489511636) (ReplayFast.packedGroup 6 0xa045298a6b0ea60b742d78f891c6a0fbc0df4059801a00046de84cb15e24a44576899d09021ce43b7845b1652016456d855f0ac23d1451c85af0ba62b443c6895312b6319448e86070c82057498c897502161bc45538d911a1a14f40c3804e80b32bc4948864100022bc49488dbd046e132c22d855f093e1dbc56d8b29263221dc378805900022bb41308df307960dcc57140599b7a2bc49488b2902ba04ac08680590996116c2af939f18964c8a086cdbd273e03fc92480bf00b6116c2659073021a174c2af410d80024e7c6de80ff249202fc02d813715da2cdc571876f15b61a540898d5912a6319432093190de24734086413789964f0c3208d46822700045768ab724ea13d46b18d5881ff000459b8ae305022bb402a838f0206362419a90bb0b5e053c9e184cb068203fc55b90331db200fc23c810d1f1213d416a890305a23de45ad81a10dce1c8c33d410d87de24f205fc217071a0e9204fc00115da287417d8ab7133a003401c80bf15a21e6c3fa87911a3625444ad895d0ad2159460a891d1052171c27c8bff233a183c04f83ef021a2b8c683804f095e34ec4758171033e06bc1058840821b1cf434740bf801a07fc05f41058e261fec6b0878512fd00de2608a1f006e29b44688c1e806f2bc450f802305c6041456e810d14aa04a44a98c6f022601d40478145051a0a2c58c8a3b02f20cf45c987d71c8200dc30f411395e2287c2078203022504a63c8802282272bc450f840f1c82145c8288137077a2b2430f410d820a2b74798802304fe48fc91e836104ca16341e587971e664aac0bc922c820b3cc408283610449041601182e314aa1e444a98c6f021a01d48238104821b0f8c09b410580ea023c61787d709c618ec5fd866081ef003401c40cf9d3a0ffc8f68ba28003033c00040db838a47ca066c47d08de1baa064c0db229d030e1408b46817b1ecc0034089879611fa02fc93114fd008e0118aee806f0d8c00fc2150111001e01c861f000e2b0c01b8a47018629d402f8abd003e2b1431c825712a631bc17780bd067a406c14481791f7234d423c83b91e1e402205ec0390c3e00dc52380c314ea017c55e80bd042a007c56287090c72095c4a98be7176240842b08e4115362744268890507961b0c33040bd803e2b1401c861f0e1218e401b8a4704ae254c637800715860bbc37686e9077234d43308179051202ee19e80798eba2ec202fc007158600dc523801f158a095c4a98c6f019601e454480390c3e2f9c02f8abb018629d438180c908be3d6480d8a9b0fae15847208215017602f401c805f1576001c56185130a5a3d2468d8a10817b00dc523801f158a001c56182ef098a00e430f8703020a0d2c05e8abe817700e430f8037148e030c53a8215003e2b143818179031202ea065c2ef220d032603c8a8900be2aec0038ac3006e291c177801f04ae254c637895b123a25744148039158e01ec3d88c5d12a230545f38991057203cc0908031138a2254477890d145a032407b8a11019603341c381c3074e05c40158bff155503de0b182970b020b0a066c05f1576001c5618037148e0bbc12b895318de256c48e895d105200e4563807b132203cc54480cb019a013c4c38170819b00e45638037148e095c4a88c1517b2017c55d85bf0fca2134395822f1555032e01c861f158e00dc523825712a22f6402f80cb14be2cdc0158abf1e921cb2065c039158e00dc523825712a22c6c5ec800715860bbc02f8141073608bc7a440c9945a1b3c01b8a4704ae257441489511636254c637800715860bbc02f8abb0512348c0bc81631422008406483af04d609c41038ebb060a297a064c05f1576058c508815b0072187c5638037148e095c4ac8b5b03860e1459b81d7005605c455f8edb155501ee1a7830d05161f8482d407980722b1c3d8861f003e2b1401b8a4704ae2574414895b123a254c5f38c65000e2b0c02f8abb05de26440378a9b098a1c0c03d83cb079e08ac72080c9043e01e2064c0390c3e001c561805f157600dc52380c314ea007c562899104ae254c6328be7158e1ec40378a9b05de1314024870300f60f2c1158e41042a1f343508d91138a05e405dca2d011309e4122407b8072017c003801f13222b0c55d8037148e095c4a98c6517ce25644718ac70f6201bc54d86a112ba20a44ad891d05de193c325818b00f2263c2568e57237a181c2108a1115560fbc28b823080f30ae437f830d02c224fc1c383850caa0132037cd711eb234346d1822d057100e600f8ac5006e291c12b895317ce31940038ac300be2aec0618a75132200e455e900301da2a6c5608f5900f201bc54486a107a2368c38684d503060a4a03cc0071586017c55d8037148e030c53a801f158a1fec06e8aab20062a6c0768ac100722af412b8951182a25645ad895318de2f9c63282ef132213ec27a813b0b5e07ac7298a5f04422afa037c0071586017c55d8037148e030c53a801f158a1fec06e8aab20062a6c0768ac100722af412b8951182a2c6c4ac8b5b12a631bc5f38c6505de26441f781e914be40041108abf03c612dc2164045a062182c0798113069e0a2a01cc037148e030c53a801f158a03b400f8ac5006e291c12b895d1052254460a895916b6254c6378be7000e2b0c02f8abb018629d41778991158200e455f8045145a1a7492890030ff6)))) (q (q (q (ReplayFast.packedGroup 6 0x31ec794410585aa05447a782fb140a02e426480e119861a6c39191db0a1e0fbc5eb40e1838243f41688785081a47cc8ed850e816b3d3c0a884f100ca01840b68a4d016a25445708a4b0e8210e205acf4f02a20b5460a84f509f20fbc04d82d121fa0a0419583990e9e48ca01cc4f100ca3d3c0a881c1198600e40b68a4080733d3c0a881c1007101860a882ef05f6281405a82d523fa0b441778151071e0e6201cc2fb001a281200cc55f000d00360a88f4f0d9e09d40108cc305aa00140068039003212f477388092026128424f87771f1e0734315870319d500e616a81511e9e0014661800d00724e0c524802b148a0e6407080c912b624743d88a4f0e06018425384b9237a406c68e40e182ae4f1201cc6cf04ea00840e4802b01c205fa006cf4f00421b3c29985210a5a29245228a4302ba29540068039020a158c2d680c882bb1f6c12d8521148a14cc03281511e9e1b3c13a82d527ca055c06487b312a2001c60a84f90136190414087032632016c1c782cc82af1b3c1ee8eec81df02e418282ce800300040774151800235e20a7c0010689045e0008116826f00049b4411b800207c208cc00126a503a600080e882270004972410d800230fa085c001063103fe0008a3681db00044cd40eb80022b9a06fc00114d1034e000853e80cf019c00240c98f2235641778a4a817f3e9415c409f9ab2137a036ccc114c6356453240678e062ce43fd8f6300ce03b439b812b06d608d43208e0280c71a847f840618d9e38c2020c0012152074c5344005800a0d540f74005800a36f439b8001000a001c3d68aed00da018c56d86410dce0efc02086930d2a3bfc57140418002001400387ad15da1e34000895318de02fc0028dbd008201b432086e9042e27c42ef86e70936179422983bf000e1eb40318adb15da0184571868910e2027c6f5833d1c1a294c17786b725f20a2204fc28123d1018600080bf00da00146de80410c821ba410b89f10bbe16bc00387ad15da2adc4a88c1509f2113c8ce8b1b12b22d6c4a986e7093617941ca812f0bf20f14104806315b626743358bad00c229ac05580df0ce61e2413f8a5305ba3b3c0fd818302ed018614082d300c2027c0e340bf8c8200146de87f7000a01b437380410dd2085c6de839508b2016a031c00100da001400387ad15da01046de86390dd21b9c10b8063227a29ac17180bf09922cb43fb805b06ea1264069850e817f01b431c86e707720004002806d0c721b9c02086e9042e36f405f839500b612642408375000e1eb455b8063227a29ac576899d0cc21a4c9208ae30f1a254458d828e817f00146de87f700c70014020806d0c721ba437383b900c609fc33386610d862412031c001000a36f4020806d0c721ba410b89f10bbe1b9c24d85e5072a0ee42fc844f0b5e001c3d6806315da0cd419e80bf14a60d7c7068ea50cce11bc0c982a1053a04643248d1b092e28743608628817f000400387ad15da0bbc36d8c0c80db1c0400087051db2001400387ad15b61bc457680411b7a01b41408391227a28843f8844f0ece03ac57180ff017e27c404f8d59060a25441668c150136032207fc00105022bb42738e0d19121f0c0ab811b042e0a940e38301080d03ae00080051b7a010489e8281000e1eb4576863d19b644c44c984e700b638346f5406d8002001400387ad15da01046de8a6b00da07fc31e844f05c603ac51c8cb70d6e228c6f983ef0376068400280070f5a36f458d8c15056646741ba8ab713e24912075c001000a001c3d680411b7a1c1456d86f115da073c351918109ce06644a9827f1c1a30fc63288050c96075435a80ea80db001400387ad14d62b6c571806d0002001400387ad15da1a546db86d505c6387c1bf838112a2305407f8b75173a123422640ff800a01046de837503fe113c00387ad03420abc07f80c9a30e2ada036c001000a001c3d68aed15c61a54535899d008236f403682e31c3e01644ac8951036606c45ad8b1b182a0ad404d80c907260e5402d848124162adc05680ab03cd032600280411b7a032407fc0dd0fee1dac13489f08193001c3d6899d156e2eb406f406d8002001400387ad14d62bb40d0805985c62c7a002c00d273e00140818059249250ba02cc4cb08ba1904006939f000a040c080803f00b2155c924887680b300349cf80050202152c76c8ce6800b00349cf80050ea611740644005801a01643d48023099611742ae806d15ba190c9cf8005050209fc959879312a629544cf85611cb60964554400581fe003402c87a90046132c22e855d00da2b7432187530b5e19049cf833b066a085c0fa800527860f243738ab907de1c8c39a8e4f15c903fe00680590f52008c265845d0aba01b456e86430ac21d4c320939f23b605443778975042e2aa402d89f91c6d034e04d8d5e80b3117426580590ab90326a1784a30c8208549858243066e43ec8ec4059801a4e7c320845d01a600040648ab7099611743208561001a4e7c5788aed0ea616bc02c821b02a2175c5538ad102160cd400281f50dce0f2439183ef1f1211c417c8a6b01fe28e202cc753001a4e7c086942f261e01642f2410d911e4c3c9db8191042a090c133833681931174320800d273e04343a985e72786085c24193670dde00140648336821b1174320800d273e034e080810301a5042e0008aed04fe) (ReplayFast.packedGroup 6 0x54c0eb84c5020e13aa0aec3752426206a0a9c0530022005443e817901220a34132852d051e425c27781bf020f0f2c3d9816c80a7004402984c5020e144c221410782ba39040eb856100a64fcc146828f02a6075c2b0828f0082063c3c8895112b62c6c48e810682db2b7405e922e82bb004402984c507b613b2049c3b9000d014e0298093084609f4260823d0f11024e00880530846024c38d410d8c7e10fa049c2030126057401f851304fe08cc202810d0d9e0ffc0b684b500b637ac7164053851e4fcc14684230ac2075c0298e4102a724ec3d9810995a62b7450f8a3b04e627b2029c28f1daa4fcc4a8895b16362474211856103ae014c083c31304e6054a029d3f30846075c27084e3098a1584008827f046604343c483c300a6129c4ad891d1f5a0366139860680a306fc7bb822a802348e40088e41054216840eb805101220154035c7b300af1eec541405584fe08540c58057020d0146150829300220a8406c81090b2e16842f08e4103ae15841478041031e04dc40d821300aa04bc0b9806b0f2225444ad895d1636317448e88290f66260454b8add143e29b45728a830d4225bc72b839b0b6601440cd406b8e6a1034035417395a61ed453b41099c821c44262859701a613ac1de83b901824c2c8e492fc81b30a8426286411cb20044150810909c201d42cb85e103ae1584147804101b21e444ad891d2162035c0a9c7b3202104262cb84c503ae15841478041216209cc060827d168e1e444a8895b182a247441987b3152e467c57240c18b2e075c0f88e410b42084c0b985e1053603041ce810902a5084e32092491dde380c22c821300b50a8691c801103ae1ecc865423d8e36138413e84c50b42075c11982a3078638b428591590582041c6f8418f8bc2167c0c78e4081b3103440740d78f22256c62e8981123a16d42db85b3047a2b7450f8a6d15ca058c72b80d101ae027420c80d916e904de09b82a8831f09fc6d68137831e04da139c5b10b6a2ae2008cb3d24724fcc00841138f624f22008c28d051e1f5c378801115ba2a5c35088f31b220f2c0bc82a08023131400887d71632044c1dc82ba80230a3c14684c10faa1f5c378801116321d9c3ab83cb077209cc15b82bb8e361ecc12c42b795ba0dcc57242a18022044c82c8b188023130400884ec852709f4784426f9e5a0d84262871d07d618ec13784ec851f48e4011828f0e060a4c14ec7b303ad0a6e25887cd1c8209fc214810d046604da149c5a904ad0a3e10d829a851b1c4c2f083a9005218ec3eb803b007a0a8477c4041a472010414940eba492398a020c0eb051a4ff4147803b00822c6457a429381d60a3417d8a090f6a287a146c28f0b3e0244262828c85230be451d428f81d6010413e82d51e5a102c15282a3012600fc0c793fc81d748e4020802304fa1ec478480ea851b0f7c27640418522010416a828d051e0a4a148c291053748e4011429385c648e4536429180820b54146828f05aa01041468256851f0b8c379428d86c247fa05fc999017d031e1bf80c6826b160409a890a84eb001c78c81ee84d7052401c42698392376a133cea90ce619c40d982e484c71b9c0e3803e84c3071c0f7425d8e46086212cc101000d095e3da805e828f051c1694249860219b2000c0011c1d091e31b86ab119219820f3c1e70fae18ec664901a848b1b0c12281010c76028c330819108f207ba122c6c301460062121d0090fa6074c80d423b8c761db211bc4c11f2d08a60f4823682ff1fec0bf82291c01076e0ed82c4846f074c01f41598c3620e40ac423186c2484c62292b5054a0aa417f940a845f070c25241998d6a06620e5c1d10396016a116c575116d08ae0f79341000d089e10d8022844b14b4629422183fa0ec210dc7b101d5039e073844903d507f60b0815b03f9082e3db80ea8413100c28740718ff605fc03889f0840f03dc033860883ff092492740ff8e4e2f3206fd3db01be0b7c07f41238d42048a0fdc4a904c621ba067c513019d06667eb81988053131401441f58a861692084c5430211041e2a1810683e3150c2f840078aba001a0f7c557000d07ae2ac800683d3164c00341e78a96001a080c101000d040e081800683c7154c00341db8a9e001a0ecc54d000d075e2c6800683ab114400341d38b22001a0e8c5e7000d073622d80068397178c00341c988ba001a0e3c455000d071626580068387131c00341bf8986001a0ddc0b5044101ae3c2806a833f07647ed40cf802a033a0ccc0b7118902562628094832702f478841918d860c7209cc2e10271061634a8d9080130024149400b801606120c6c00b0319062e01e835c830f4aac011417786020a420bac281140505b6289846c80c30c1403040ed91ca03b20aec59f2131055e321802281d3019c074413f991a03aa082d3830045038685380ea817b3ccc01140b597a603b2030c0b90992038201cc55b000d00361778f4f02a20b5417d8a05017a291401c8061016a2904010800d0d7a140c0ed40b5817a291401c80b4817b0bec5028f4f02a200ac52081051e9e05440d082d505f6281405c84c901c2330c34d80bd07de2d7c70440bd9e9e05440de80b90992143c4f893c3017a4e0a082c2d502a23d3c17d8a050172132452080ef05a20a040828157027e20dc1cc415782a20a043c28409077e48cc9c187b1149e)) (q (ReplayFast.packedGroup 6 0x1c4c0d380450086007c0088053001a00543df805500fe13043c8895912a2256c5ad8b1b18ba2474047899f152e2b9401b869b02c6014404a8aeb0c7224b4536839b00ee025c1c080a11ccd025e026843704cd01de03b809d01a102563db8044811f1ecc022407f8f22254460a892b0f662a5c8cf8ab880ab011402990b0808b010c00a87130022014c00681d7037e1f5c12a901a8087010c00883988087004452a87b3002206fc048825a803f005435587130475005600a80670e36400c00ac045003e00545418add00861eec0df40438022041452a8a83067e04a44a98c6f051601d4021851309d21eec0eb40438022041452a8a83067e014c094895318de0a2c03a802301962574414895b123a4c440e78ad315721eec7e0833f133e13343df81d709d214b450f816320720d240608d2306f216e40214015803e095c3d9804500aa144c00f81d7002901563d9801100a600343c8895d1052256c48e8951182a254c637801f008a13343df81d70e3601241cc8bbd21561ed43818a7314f21f5c27c807b01960cf404d80c1181a0a2c0aa8163198e01d41fe8a0880931ed49c2401f898a011400887bf00aa007c2898037018a01242d080948093007c02283db20ad007e008805300aa041456e812912ba20a44ad891d18ba254460a895318de3194569899f004629540228413157201fc13987b715d601240ab8703011e030c57285c30196025c50f852d019e37847d18e410f9a05e400f8a3a812f256c48e81630206057c027860e811f055c1398ab9004646744cf8413122a14b406780cb0ac232cc06c8161090a013c23384650c9501fe55c802300a62b4c4cf801114aa13343df81d700fe023c50f8163012e29b414080e706ea452c0758ef2812f058c05280cb1a92030202ac0550f66024202ac21b0f66011400881d7011e025c289905700aa13a204bc053008a075c04780910022003426687bf00fe1e444a9895b12ba31bc62e891d1052036c04b898101d20a0407383750f624a0403d8cbd01d70d34060408f8a5a0894274901b011e106a073c09103ae0044075901b07ca0894276902d01cd03ae0eb841b02020cd2074c01100a600343c88951182a2c6c5ec87b11566299c9e484f5200205043f2802d091a03960268f6a81b70244008825a8123075c38180910fad025e02990aa8123038c80d407f83ae00442d781eb0202106c1b1901b07ca05a2022c4c50022014c04b804501b62954011810515062b7454b833f02521a844a9895b16c631bc48e80cb0f762b4c4cf8a55099a1efc0eb80e50122287c2d7816300fe030206dc7b301b503960eb840f046e0ee411540db80a60044022809703ae024438d81d12492035e3818268808b025c00880530f7e03940758a55020a00dc08a8aeb0e061b8c575802315a62a5c0b18d1512b6247402889511636254c6378add133e29b406580db15ca0e6c08180d7008a03c411140d7818a16dc0cd80f500fe15a406b40db8e6a18f407491a901b504563db80e4821b093c0a741038aca2bf2075c7b301cb025c0088053099a1efc0eb80910b5e07440e580eb01ca2bac52a8023133e041401b8add15a62a5c68a8d1b02c61a844a9895b18ca247438680c120b604545b140e580a6025c00881d7012207440e580eb01ca086a075c1d7042e03ac38181c7206d03960088053001a025c0eb80910b5e13343df825b089e1ec44cc8a9115ae1a84570895312b62574637891d1052032c03d80c1197a103c047807508360cf409340c18c1640c409a4091812207ac0f78517205a0ee408b4097812e030402b87b30183025c38d81d7012e004438187d7021a0dac11a80c109da0724115409780a6004404b81d71c82039414e8a5500462b4c54b8ab9198a254460a919f0f4e2b92072c09703ae432c14e809780a6004404b87030fae406c071813701c600343c88951182a040c5698a971572467c572873501c9040e3d980e281cb19040b340e3838e001c069c2690206492204bc22701a62bac3db809681a71ecc04bc05302a62c6404b881909d9025e02981530836406c1b1833d16323cbc008881901a6139407280e300ea049c34980971ba61dd40ea847e81a7034c816809309c9054e080809309da139404780d2826f1ecc011412784b60bbc5b1410d824e047404984ec820f1eec2ce40cf809208940ce903681830ee41de86ec812306fc7bb81ee80ab40b404940538c6a0106798871a805303d40634011a472004200bcad306fa29da008c0111e5a167c020923f00520d9c1b0801700d61c3c2cf81bf038e07bc00384490296492410c4051895616cc307404180220d84020827d1e121c6a020d239002e00a4008836110363cb42cf826f067a0a3c02087b315a62b7450f815705e1010600b80111e5a0d842cf8369037e071c13a40298c6a005e0b28010802b06fc02884e8802348e400b8011002a0994029809100520aa4a05840b09620a3c020810703ae39042d087c900aa0d2c7b3879512a22c6c3d9847a802f014c1498053020e17847208011002e04dc06792390181005e91c8053020e12c427084e300ea17840eb85970ac200441478041018204341ff85fb02da054c00b8441088905b60ab86951596353c50b41538f1e256c62e90b10f66328450f4107967a014e91c8011051e014c048852d002a099443e828d02f2) (ReplayFast.packedGroup 6 0x1be12f8121246d01b614287bf063600541ba80be80cb1bdc5e8403392a6319400f8add15d6011456980011552267c38d80330fb202f41488a3b00da00c40248a548063254c5f38f5912b624744ac8c311ae205140c4803101fa020c9178c0d11de20c4037404995522b7402481b9071e0e3454b87410d6a18fc08740338002007c554804515a62b744a98be71eb21c6c4ad891d12b230c4637899f14da0b8c01981c3045e096c6b880cb006203f4477883100ca1a8c0a28189010648bc606806f899e0792032c95b18ba254c6378be7133e014402eca97052e066450f405192b2238c4a98be70d420f445a593710bfe50c2019c01f14da0b8c0008aa9008a2b4c56e895317ce3d6438d895d1052254460a8b1b18de267c55c81330b7200a40328d71019603cc07a8171018e3aec8f183b3035a18041744029803e29b41718001155201145698add12a62f9c7ac895d1052256c48e8c5d15d6267c142827f06c206e402880bd14760174014857502c2444c161837f006500a64a98c6500da00a4030406d8dee23a2030c2e312ba20a44a88b1b12a62f9c63282b50566033c05581a3010d01760628be902160172028ca970d6a073c0288a1f00420c2c354809e80a3256c62e89511636058c05283e6804b058c1cb90f8803f1ecc00f80250f1a4f8434a92ae804b4abc000804500c2007c9b18df712b624747cd8c5d12a631bc5f38c6500da1efc3d8899915be1a54054853d00a2293c03780cb15220ae44128025052e00ac50c4051808a254c632800100c2007c9b1806d0e3637dc3d88adf0d2a14f405481c31332256c48e8f9b0f6a2574414895916b61efc1428051002a0e340e580b901c232f405fc02704be0ec2054c04512a22f64030801f00024d8c6fb87b115be1cb434a899912b624747cd8c1512a631bc5f38c650f7e2acc93e820d1eb202fc52780cb057228bc054824c817f00040228061003e01b44a9895117b2256c48e8df726c61c6c3d88adf0e5a305493e8ab317ce3d6404d86951f360a043da895d105225645ad80bf0fca19cc1ba81a104620c0416840bf850a2b7c3df87df017e0b5417c80e1222e4f340e98176817f08344cc8027145e097c045406da6c601b44a9895112b625745f38bd916362474414871b089e1ec47cd899915ae04fc9e48a6715be3d643f2802702821cac989812101b1007e95780db01860184022801f017e1e44006827d038a0a7a05fc0610186036c00f87b5017e070c3d88d1114f902fe030804512b624747cd8951182a254c6378be718ca1efc61187b115661c6c93e84f501363d641f780bf149e01bc0658a9105721ad44e28a3503820b1c47e40bf92a62f9c03087b11eb2254460a8045000249f404d871b0502256c48e8f9b12ba20a463287bf236601241b08a3506ea0e341c786a305f202fc02d8d0d0c9a2a440bc8ec5057e0a8a00fc01f038603545708cc11daa066452c40d5803e1efc4a9895112b631945f38c6f17b22c6c48e87b51f361ec44cc813f2792299c53e87e5045e1c8c5278f590196440c03782b903422a444e291891469007e335801f0f221ec409f409fa22e0d8413f8cd303a6169c152401f92a22f6458d8c150f622acc09f93c914ce13d43f2848d003d01261408361009101863d992af000201140618061013e00349b1879112ba20a44ad891d12a616ec3df87dd0f6226645278adf00f71a5403d409fa55e030c2df85c100c2000402285af01aa070c9b187bf0fba027c3f082850f62266456f86951ab22f5c4a9895912b625741f78c6516b63174414850f01721ed404d80e1143232f429e80d1004e0ec4040825e813f044c957809f12a625444ae8be7163620a43d88999027e299c56f80270dc20e6c7ac80e7809a03660fe889500d502e625480b9034237ec2874061a55e03540e180c30b5e011400087bf01b2003406d879112a625444ad8c6517ce2c6c62e87b500c2023c3d88a4f2792299c15a806f01362a440cc811a80c3344407380611fae0c8a073c11b0136344a04acd730129036e000936281b308bc38d40d5818616ec49340cf8dee3e7432640c3808a42aa060c1d304c102b64e281b480f72f5c6378be718ca16fc29e806f00f63b3407a88d507f1028638486e90dce24141dc8d34811f03b44c2407f9aca07a40e98f2d1d05014e804824303d230ba022c08f0082011403f8add02ae4fcc52a810500022aa44cf87030daa20243df879312a62f9c6378f3115063ef406580a100a60ae2050cc6f18ca193432582e7055615847c5409d81aa04c4129810c812f00049fb40958e1a03ca048c56f0659023e022802280ff1c0c4048bb10fa2369c11f8684808b3cc4022406b8766373c1d84055890a121c7c44037962200dc01e83a880a711a48b0405180020dd49e4801584fe0052024d213238e08c4a058898808b1ed42ce40438b9602b484440379622098a00fc16b1d9e039200ac86f046100460ca81808003005400880010022008c12b80110046007c3d981bf0121007e1138011803e019c008401f8e36400c008c0150e26069c01b806b006e010c00a801100a600343c88953003e31bc54193111a521b0c0bc8fb90e35007e0088053003e00dc0eb80150e261f5c022804903a21c6c9248268809306fc0f581ef023a0efc6a8850e808b00343c88951182a012430c4037802a))) (q (q (ReplayFast.packedGroup 6 0x29543c8895312b225444ad895d17ce31bc5ad8c15123a20a46b8820d003a341c54b802914761a74928805d0336251c0fc80f508ce38d202ed3ad20c6022a014c6c10e2600a40e2915903ce179444784b509361dec0038279045100763c88951182a08344a98c6f17ce35c44ac8b5b133e16bc2de802914761a74928819b032e20c44a381f901ea07cc71a8c35079a06940bd801d1825004638989190b520a4451d856103d2074c34e8b6f002200fa029c009003e1c6a027c1c300121c4c361804f0f0a19841f080a3032207a40f7404f83860b14004404983863a02018c1c310cd007e31b81c51259004e00d8009008a1ec45698013003e2954018871b09e22b945368cc112a22c6c171839b12b22d6c4a98c6f133e01240258a3b0d3a1d2498989471b860e04393819b032e07cc0fc885d1a36000e00180b08097014c0e18713048a1b0c0e581e700961f5c41c81e903a61e140c8404b867a1f3401a80931f2501265728a6d0b5e00a451d869d0e92370c09d848f03ed00c65728a6d1982254458d82e3182a25645ad871315721c6c0188d07152e1b040e282c50f0a3a82018cae514da16bc0148a3b03561a741ac874880531c4c0e28244803f29b4660895317ce0024389801e804b0024389827f0b5215840f481d3007e065419283cb0de9007e38d827f0b5215840f481d303b6134c01f80750315004e5368cc112a631bc5f380090e26361449181790796004c52a8035067a35bc3eb401389a2004c38d401b80024c22004c227003e2b7400481871982356400d4009803e2bac3db8008803729b43ec8ae4802b058408882c3076a0ec4475824b02e100264ad891d12a63194000801f155201145698add15d6267c00a8f9b004a003452a801b15ca1a546b9870d024203d444a80290e3600c451d8033143e00245368281005603bc54b81a11a1a1b5c0a7400994762574414895916b64dec1388d3d03361c9c07f8bd71d522a5c1f786cf0a42008400480f9088900ce4ad8c5d12a631bc5f3808302460a5a014caa912a631944cf895b123a3e6c34a809510b235cc3868951182a25645ad8c6f17ce2ae48448d07041a2a5c027860f02b6058c0fe80310376287c3948a3b14da02bc0108b9d0d9e0c148c688d88037007c0128a55008a00340008aa915a6256c48e80151f3631744a98c6f17ce2b744cf80290386006c35086a300b9006e5548add12a62f9c7ac899f18de032c07a882f024222544ae882912b2238c0188a3b0fb229b40198a1f003602dc54b835b1696368c0918427050e1814691403392b631744a98c6f02c601dc6e5823926e100a6335801f004a2954022800d00022aa4569895b123a00547cd8951182a254c6378be718ca2b744cf8ab91eb23e2406580f311a600cc05e86a10fb229b40998029030646bc1fd8c0d00aa0cf43038561099e35f4328402992a631bc0658951008a0034014403395522b744a98be71eb2256c48e8f9b133e31bc55c80cb01e6234c7c4866b12a23054632803114761f6453681330066060c8d7922f1712364426783fb00960ac2019cab9133e254c63780cb12a200a660a8b1b0131009600a895916b6254c5f38c650002007c554804515a62b74575899f00ca1c6c3dc8f59037200a45728695004a2ae40198163143e02040288a3b14da24949288dc30e4e07f2012cadd15ca1a544a98be71eb20a144ad891d1f3625744148951182a25645ad8c65133e1efc1068025143e020451d892524a203cc12f808b02e100964a88c1515ca083456e895317ce3d644ad891d1f362574414899f1b76027401240298002007c554804515a62b744a98be715d600540328f590e360a144ad891d1f36254460a89591862267c1178ab9211201245368915015604cc6dd8081005202f451d8bff048201841578d0280cb254460a895916b6254c0008aa915ba0b5414882fb05c6287c53687d902ee2b9434a8051157210bc27a83cb06b60fbc36780210e4901460e180b903f6072a019c31b12a631945548add0d2a35cc142895b123a3e6c4ae882912b22d6c4cf87bf0c1e0194036806f009e0c7c536401592ba20a44ad8c5d12b22d6c4a98c6f17ce3194000801f155201145698add15d6267c0198ae50d2a35cc38d87b9002a003412d8d710e1a025409080f5006222544178a3b00a22a5c14b8a1f00e62ae40158a6d26f609c469e81710e4e122c10e407392a6319434a8be71ae20254436870d1ae603f44ac8b5b12ba16f404380fb0e5209445ce84f3035e01cc0ee4015808a2b4c000801505220bec0408a1e802b2aa456e81b90f72254c6328ae50d2a35cc2d7895916b6267c00a8a1f010228ec4929251010e2ae40e180b914da09ec0c9408792b624744a88c150b7a08340a6819b03fa23bc0fc82c2802b0a144a98c6515522b7457286951ae62574414895916b62f9c4cf87bf02c608b400a806504be03d455c81ff03c243e2040c27f06c20c2c2399117054602340e98908802b0c6c14281c309e2254c6328aa915ba2b9434a8d730b5e2574414895b18ba2f9c4cf87bf02c6021c00a806d071e0e342ba808100b6135c068835b01360822043cadd15ca1a540b1806512a631946b9895d105225645ad895b133e29b49bd808700de03d40e793130402064a032c95d1052254c6328064810f058c48e8c5d0aea020430881390505) (ReplayFast.packedGroup 6 0x11400087bf002e267c5548ad315ba2a0c0ab878d12a631945f38c6f000e003452a80cb1f760cfc145807d054e3d6415c4007808a005c56980011552002456e81570f1a256c48e895916b6000c00e8a8300622b9400f801306ea0dec1bc802f1f36001c2b08043007a181c2448670800f1c0c1d48029038e035c391873b2492053c0e5814b0342001a017c01d15060de41bd8add02ae1e344ad891d12b22d6c4a98c6515ca1b543df85af005215840f481d3007e087c0168671091608040b8803d10ea23ac01781610dfe3434161402d891e1132014c703006e00a439181a1029d007e00b8add0012000c0ab878d05220bec0328a1f0b5e011c0bb401384fa01fc5548add02ae1e344ae882912b624744a98be718ca2b9400e8a83003e009c009802d0ac21f346e68a1f06022d3c152402d95ba267c38186d50f7e0ea422f81c7057239941e5940f06b5004e56e81570f1a25744148ae5004e0074541801f050a25645ad895317ce267c38186d50f7e16bc016814f0ce20684245802903d2074c01f8033007a06a40d78012806704bc10940298e060ea401c8037038e09ac92440178012000c00e82ad0daa011400087bf00660df400b9333070a2624538803b001a28fc3c8801b12a6256c4ae8a7b18ca2f9c637891d10521a546b880490fbe14f40658b9d01ea0ae414a8028809316ec3f1807a807700741be8a710e0600ec53d86951ab2254c4ac895116b6305402482d505f20bec5128a0902ee01440e981c7270a4d2421784b9011101261be801d007629ec6ac895916b61a541c3838506ea1c0c02587df173a19c40d08043075200e40e382690e7649240e5814b000f4d0c00340439ab2256c48e8f9b0ac2507401e403984fa1c0c1d48037038e49240a38038807b07a40e98997009d00ce0048003003a1c0c36a80450066030c024803d001a1ed4064895d1052254c6378c650f7e29e451f89890d2a009c186853d008500f60248033018600240018045009a0be417d87b5003a1c0c53c8a2514121a546ac817712b2254401e81c7008e2d6c5ec85af00a21f94224825c809b00743df87910f6a0132027c1710f22254c63280b50d2a14f4079404d92ba20a44ad891d12a22f644a98c65050a29e44c48695004e14f4025872d0fca3e6c395825f0441012e13e93850386328a024c0090006007400d9360808f071c0e98703006e00e49248149086100ee38187350c7a04b437381e303b200de1d4803b01821e0c01b40338012000c00e809680631c0c39a863d166e1b9c5fe81c7025a07641d4401d8e06034c00e802583a60714071401d89060a0480d8335067207141c7821500b600fc0e681e904b1003e0f4803e8007002436a804500021efc001899f15522b4c56e8a6d02ae0b8c660895312a225746328be718de2c6c414801d15ca003c40d8a83004e208c47c81b1003e004c19f853d033e084415c837280273d64009401f82c20d0c1d84013831a0ae40c2400f9982254c6378be718ca0b8c0ab899f0daa1efc18d801f14aa35c476687bd0a7a0482001c0090daa011400087bf004a0074001881b27ee00343c8895d1052254460a8b1b17b2254c5f38c65011e42ac3da8a5714f228fc53d801305660ad459d8695004e3d646b8839b036200cc15c800f0fca399415384cf0e56029c0f64003803a00040228025001a1e444ad891d12a631bc5f38c65011e002436a87bf089e000c3ef87e127820e141c182bd14b6298c6b88ecd00221a545ce80f5057222cc014c87b0159000e022844f00121c0c069801d004a00343c8895d1052254c6378be718ca023c36a87bf0052000c0188a63147a1a547ac80271ae2010e15c8e6505ce418c108403180121c0c3c8895d1052254460a8b1b17b21b540098b3b056a0e6c01880338b7e17040a1804d10be225403581630c02415469840038f2225744148951182a2c6c5ec895318de2f9c0478ad514ca29347ac801305660ad46b8915b01ea0ae4558885b10f625144e281c30066010c3f28141008e000c0db40438b5e17040f590550ac234c2014c045089e002438180d300020094006879112a22f6401480318fca00b63918268805316bc2dd8a99038600660e48018804b002400f881b0002011400e93f7050a1efc85587b514ae29e44c48a7b05c63304989869512a625444ad895d00b231945ec891d105206cc29e8027004a1f947cd872b03fa01ba012c5bf0b82039a00fc70301a60d842d4861b03d2074ca0d401d8012006e381873504d100260048226802315c40be4009801200443d98aea80231edc004c71b00360024024831b003601140088acd00022a8c575899900121c4c559801f0b762b7c00e800d149e1e447c4895312a2256c4ae83f707ea31bc5ec8c15123a20a4548872d00ba00a40cd8a3510e6251c107928d03e500762d4856103a6346c1248a1880371c6c008804515d62b349e48a67027e33044a88bd9163630540098ab312a631bc004801b15be0074527804b262628d200ec01100020094551401b94ce1c4c1178a4f0096091a009c5bb00861f947c4884d1d9e00b407240118036002402280130f6200440248a83003a003452a9311009e1e4419f86c30396254c46d8277037a31bc50f8d29060a3a7a00ec009002600c4008c71b0f62006c009805315ca2ae40228ad3133e00243898011001a)) (q (ReplayFast.packedGroup 5 0x2a8a003c00300ce000c3fd871b20de0d8413f8c1116324c1408f81588007000c09b8011008a0034007800300121c0c00087bf0f22254c5f3800715522b4c2b184d10796004c31c86611a6a1b0c482931112c6028424e875d016605d2009c00d0f22254c5f38aa915a629542b184d121a602444cf8c6f0daa2b740ab856b0556364406582b88023000c09b800f000600240228001000e2aa4569856300220a4417d8887166e287c56e8ae500c6356454b80210d9e00ac2e68ab88023000c0008007155201145698563001e09f400487030f22254c4a88be7182a13441e580110c72198449186c115ca2a5c8cf836f15710046001800700ae0004022800700062aa4569879112a62f9c56e8f5912ba20a486980750ac6267c007827d00120d84152830105fe042450f813d02c608b40368ae4801f000c09b801102a20024007863900060114000800715522b4c5368a550f22158c4a98be718de13441e58d351dda05e4361803501760282008c003026e0024007888701be000c38186d5008a00040038aa915a629b451d87910ac6254c4ac895b17ce30c45ad891d09a208141e58d3512463bb40bc8ae50d261b040d58a971826077c20b841d04da19e40168606801f000c004804500021efc00887bb001d004609b81510daa1ecc4cf8aa915a62b7452a812921a6158c0ab8953010a01f40cf8e3704720d341e982b91b21003e0018137000625c400180090e06011400083610b5209fc2b0800f000e2aa45698a6d1a360b8c6988a1f00ea3fac239940b067220d408f80cd03e9003e00487030b52158413f836100061b5402280010f7e001c4cf8aa915a62b7453682730b6616dc0ab82e3198238dc6988063027a256c4ae83d300ea2b9448e88291fd60a9400a8179030a0ae40138de902ba058ca05830b143d001e3d980038012000c003801d001e004c5fe801100bd004e00e8016802300040048003000e00740078045001a004c00c879112ba20a44ad891d12a230545ec895318de2f9c3818a8314ee28fc9c28a730036017453d872d002100660e18bc28027007431c870304d2072439d86ed2392443403c8fb8802329c46b88a7b131229cc9a48011041a1b040cd8fb901ea05e469c4007800e04640048003000e003c009801717f9004e022800d103600245418a571982254458d91030342004c53d9313144a005e361914280271cd40b7400f8c721c0c18a91431e1e071c1dc83a90da6003a001c0090006008c009801d04ad004e001802304ae001e0048703004a002438180d3038a001c0098c4b0c824a9a009d01b066e085400787d6800f1c0c069801880070024001801d0daa) (ReplayFast.packedGroup 3 0x2800301ee003c00680031c1e0a640958561067a1c4c0338007040e0bbc07b8001002217f40fa879108be2fac4a98be718de00246b88fcf0f6e0a24034800b1469004600180f7001a019c3fd87b7159a0d94083400d800603dc006800f80ce082a006c011001a000c033807102fe1c6a006c00300ce001c0088003040e03dc000800f001a1e444a88b1b12a62f9c0048c2321621edc0098a6715ae2acc1cd8124801f003c38d4013a1621edc2b1899915ae2acc0318d311c6a3f3c3c885b1010a0f4c11c895b1f12303448e834d199a03f402a911c8023000c0338040801f1fec06e40098f6e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h61 h64 h81 h97 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u33 := (R u97 Z1640 97)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3296,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1000,Z4014,Z1000,Z1000⟩,(R u97 Z1775 97),Z2439⟩,⟨⟨Z434,Z3508,Z434,Z434⟩,⟨(R u121 Z1255 121),Z4088,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1958,Z2630⟩,⟨⟨Z616,Z3719,Z616,Z616⟩,Z1404,Z2201,(R u120 Z2780 120)⟩,⟨⟨Z852,Z3903,Z852,Z852⟩,(R u32 Z1540 32),Z2354,(R u120 Z2911 120)⟩⟩,⟨⟨⟨Z187,Z3331,Z187,Z187⟩,⟨(R u6 Z1060 6),Z4032,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1820 u44 44),Z2473⟩,⟨⟨Z480,Z3570,Z480,Z480⟩,⟨Z1312,Z4117,Z1312,Z1312⟩,(R u71 Z2003 71),Z2661⟩,⟨⟨(R u70 Z670 70),Z3775,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,Z2258,Z2804⟩,⟨⟨Z898,Z3940,Z898,Z898⟩,(R Z1584 u96 96),Z2374,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3380,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1102 70),Z4051,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1847,(R u121 (R u97 Z2531 97) 121)⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3618,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,⟨Z1354,Z4135,Z1354,Z1354⟩,(R u121 Z2093 121),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z717 71),Z3817,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1483 32),Z2275,(R u120 Z2839 120)⟩,⟨⟨Z933,Z3977,Z933,Z933⟩,(R u97 (R u65 Z1681 65) 97),Z2392,(R u61 Z3166 61)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3432,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1152 71),Z4069,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1918 6),(R Z2588 u122 122)⟩,⟨⟨Z563,Z3654,Z563,Z563⟩,⟨(R u32 Z1381 32),Z4155,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2156,Z2739⟩,⟨⟨(R u32 Z755 32),Z3868,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1514,Z2329,(R u120 Z2892 120)⟩,⟨⟨Z975,Z3996,Z975,Z975⟩,(R u97 Z1725 97),Z2418,(R u61 Z3227 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z3304 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1004,Z4018,Z1004,Z1004⟩,(R u97 Z1783 97),(R Z2457 u44 44)⟩,⟨⟨Z443,Z3514,Z443,Z443⟩,⟨(R (R Z1291 u25 25) u58 58),Z4104,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u7 Z1968 7),(R Z2641 u123 123)⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3735,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1411,(R Z2219 u123 123),Z2784⟩,⟨⟨Z860,Z3911,Z860,Z860⟩,Z1552,Z2359,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3339,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1073 6),Z4037,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1827,Z2480⟩,⟨⟨Z487,Z3577,Z487,Z487⟩,⟨(R Z1320 u122 122),Z4122,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2013,(R Z2673 u56 56)⟩,⟨⟨(R u70 Z677 70),Z3782,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1462,Z2262,Z2819⟩,⟨⟨Z905,Z3949,Z905,Z905⟩,(R u32 Z1595 32),Z2379,(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3386,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1116 7),Z4055,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1851,Z2560⟩,⟨⟨Z529,Z3633,Z529,Z529⟩,⟨Z1365,Z4140,Z1365,Z1365⟩,(R u121 (R u97 Z2104 97) 121),Z2689⟩,⟨⟨(R u71 Z726 71),Z3824,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2304,Z2845⟩,⟨⟨(R (R Z948 u67 67) u81 81),Z3982,(R (R Z948 u67 67) u81 81),(R (R Z948 u67 67) u81 81)⟩,(R u97 Z1687 97),Z2399,Z3198⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3437,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1158,Z4074,Z1158,Z1158⟩,(R u6 Z1924 6),(R Z2593 u122 122)⟩,⟨⟨Z574,Z3683,Z574,Z574⟩,⟨Z1385,Z4160,Z1385,Z1385⟩,(R Z2166 u122 122),(R Z2748 u125 125)⟩,⟨⟨Z772,Z3875,Z772,Z772⟩,Z1526,Z2333,(R u120 Z2897 120)⟩,⟨⟨Z979,Z4000,Z979,Z979⟩,Z1733,Z2422,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3318,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z4023,Z1032,Z1032⟩,(R Z1797 u67 67),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z463,Z3546,Z463,Z463⟩,⟨Z1296,Z4108,Z1296,Z1296⟩,Z1979,(R Z2646 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3754,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,Z2250,Z2788⟩,⟨⟨Z884,Z3921,Z884,Z884⟩,Z1573,Z2363,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3353,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1086 70),Z4041,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1834,Z2485⟩,⟨⟨Z496,Z3602,Z496,Z496⟩,⟨(R Z1343 u25 25),Z4126,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R Z2035 u56 56),Z2677⟩,⟨⟨(R u7 Z691 7),Z3787,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1471,Z2266,(R Z2829 u56 56)⟩,⟨⟨Z913,Z3959,Z913,Z913⟩,(R (R u32 Z1610 32) u64 64),Z2383,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3412,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1129 7),Z4060,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u97 Z1883 97),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z550 u44 44),Z3641,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1373 u123 123),Z4145,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2693⟩,⟨⟨(R u71 Z732 71),Z3858,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1494 32),Z2311,Z2850⟩,⟨⟨Z952,Z3986,Z952,Z952⟩,Z1707,Z2409,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3456,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1186 u56 56),Z4079,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1941 70),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z578,Z3707,Z578,Z578⟩,⟨Z1389,Z4167,Z1389,Z1389⟩,Z2170,Z2753⟩,⟨⟨(R Z790 u96 96),Z3879,(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1531 u96 96),Z2340,(R u120 Z2903 120)⟩,⟨⟨Z983,Z4004,Z983,Z983⟩,Z1751,Z2429,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3322,Z161,Z161⟩,⟨(R (R Z1051 u69 69) u81 81),Z4027,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1806,Z2466⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3564,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨Z1301,Z4113,Z1301,Z1301⟩,(R u71 Z1997 71),Z2651⟩,⟨⟨(R u70 Z661 70),Z3759,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1426 u96 96),Z2254,(R u120 Z2793 120)⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z3929,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1579,Z2368,Z3097⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3373,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1095 70),Z4046,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1839,(R u121 Z2519 121)⟩,⟨⟨Z510,Z3614,Z510,Z510⟩,⟨(R Z1347 u59 59),Z4131,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u120 Z2049 120),Z2681⟩,⟨⟨(R u7 Z703 7),Z3799,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1479 u125 125),Z2270,(R u120 Z2835 120)⟩,⟨⟨Z923,Z3967,Z923,Z923⟩,(R u97 (R u65 Z1673 65) 97),Z2387,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3422,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1144 71),Z4065,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u97 Z1890 97),Z2577⟩,⟨⟨Z554,Z3647,Z554,Z554⟩,⟨Z1377,Z4150,Z1377,Z1377⟩,Z2145,Z2727⟩,⟨⟨Z746,Z3862,Z746,Z746⟩,Z1500,(R Z2325 u125 125),(R u120 Z2888 120)⟩,⟨⟨Z963,Z3992,Z963,Z963⟩,(R u97 Z1720 97),Z2413,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z425,Z3498,Z425,Z425⟩,⟨(R u120 Z1202 120),Z4083,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1949 70),(R Z2619 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3713,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1393 32),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2770⟩,⟨⟨Z845,Z3885,Z845,Z845⟩,(R u32 Z1536 32),Z2345,(R u120 Z2907 120)⟩,⟨⟨Z992,Z4010,Z992,Z992⟩,(R Z1768 u33 33),Z2433,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3298 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1001,Z4015,Z1001,Z1001⟩,Z1777,Z2444⟩,⟨⟨Z437,Z3509,Z437,Z437⟩,⟨(R (R Z1263 u73 73) u81 81),Z4089,(R (R Z1263 u73 73) u81 81),(R (R Z1263 u73 73) u81 81)⟩,(R u7 Z1962 7),Z2632⟩,⟨⟨Z622,Z3721,Z622,Z622⟩,Z1405,Z2203,(R u120 Z2781 120)⟩,⟨⟨Z854,Z3905,Z854,Z854⟩,(R u32 Z1541 32),Z2356,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3333,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u6 Z1067 6),Z4033,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1823 u44 44),Z2474⟩,⟨⟨Z481,Z3572,Z481,Z481⟩,⟨(R Z1317 u122 122),Z4118,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2004 71),Z2662⟩,⟨⟨(R u70 Z673 70),Z3776,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,Z2259,Z2806⟩,⟨⟨Z900,Z3943,Z900,Z900⟩,(R Z1585 u96 96),Z2376,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3382,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1103 70),Z4052,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1848,Z2541⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3619,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,⟨Z1359,Z4137,Z1359,Z1359⟩,(R u121 Z2096 121),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z720 71),Z3818,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1484 32),Z2276,(R u120 Z2840 120)⟩,⟨⟨Z942,Z3979,Z942,Z942⟩,(R u97 (R u65 Z1682 65) 97),Z2393,(R u61 Z3168 61)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3433,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1153 71),Z4070,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1920 6),(R Z2589 u122 122)⟩,⟨⟨Z568,Z3656,Z568,Z568⟩,⟨(R u32 Z1382 32),Z4156,(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2161,Z2742⟩,⟨⟨(R u32 Z758 32),Z3871,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1516,Z2330,(R u120 Z2893 120)⟩,⟨⟨Z976,Z3997,Z976,Z976⟩,(R u97 Z1727 97),Z2419,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z3307 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1005,Z4020,Z1005,Z1005⟩,(R u97 Z1784 97),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z446,Z3515,Z446,Z446⟩,⟨(R (R Z1292 u25 25) u58 58),Z4105,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u7 Z1976 7),(R Z2642 u123 123)⟩,⟨⟨Z633,Z3746,Z633,Z633⟩,Z1415,(R Z2220 u123 123),Z2785⟩,⟨⟨Z863,Z3915,Z863,Z863⟩,Z1560,Z2360,Z3052⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3341,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1074 6),Z4038,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1830,Z2482⟩,⟨⟨Z490,Z3578,Z490,Z490⟩,⟨(R Z1321 u122 122),Z4123,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2016,(R u120 Z2674 120)⟩,⟨⟨(R u70 Z679 70),Z3783,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1465,Z2263,Z2823⟩,⟨⟨Z907,Z3951,Z907,Z907⟩,(R u32 Z1601 32),Z2380,(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3388,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1118 7),Z4056,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z532,Z3635,Z532,Z532⟩,⟨(R Z1370 u123 123),Z4141,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u121 (R u97 Z2107 97) 121),(R u120 Z2690 120)⟩,⟨⟨(R u71 Z727 71),Z3825,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,Z2306,Z2846⟩,⟨⟨(R Z949 u67 67),Z3983,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1693,Z2401,Z3199⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3439,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1163,Z4075,Z1163,Z1163⟩,(R u6 Z1925 6),Z2594⟩,⟨⟨Z575,Z3689,Z575,Z575⟩,⟨(R u32 Z1386 32),Z4161,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R Z2167 u122 122),(R Z2750 u125 125)⟩,⟨⟨Z778,Z3876,Z778,Z778⟩,(R Z1528 u96 96),Z2334,(R u120 Z2900 120)⟩,⟨⟨Z980,Z4001,Z980,Z980⟩,Z1736,Z2424,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3319,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1034,Z4024,Z1034,Z1034⟩,Z1799,Z2462⟩,⟨⟨Z466,Z3548,Z466,Z466⟩,⟨Z1297,Z4110,Z1297,Z1297⟩,(R u71 Z1991 71),Z2647⟩,⟨⟨(R u6 Z651 6),Z3756,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1422 u96 96),Z2251,(R u120 Z2790 120)⟩,⟨⟨Z886,Z3923,Z886,Z886⟩,Z1575,Z2365,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3357,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1089 70),Z4042,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1835,Z2486⟩,⟨⟨Z500,Z3609,Z500,Z500⟩,⟨(R (R Z1344 u25 25) u59 59),Z4127,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u120 Z2040 120),(R u120 Z2678 120)⟩,⟨⟨(R u7 Z694 7),Z3789,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1476 u125 125),Z2267,(R Z2830 u56 56)⟩,⟨⟨Z916,Z3961,Z916,Z916⟩,(R (R u32 Z1612 32) u64 64),Z2384,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3413,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1130 7),Z4061,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u97 Z1884 97),(R Z2567 u58 58)⟩,⟨⟨(R Z551 u44 44),Z3642,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1374 u123 123),Z4146,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2697⟩,⟨⟨Z735,Z3859,Z735,Z735⟩,(R u32 Z1496 32),Z2313,Z2858⟩,⟨⟨Z954,Z3987,Z954,Z954⟩,Z1710,Z2410,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3477,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1190,Z4080,Z1190,Z1190⟩,(R u70 Z1944 70),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z579,Z3708,Z579,Z579⟩,Z1390,Z2188,Z2758⟩,⟨⟨(R Z791 u96 96),Z3880,(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1533 u96 96),Z2341,(R u120 Z2904 120)⟩,⟨⟨Z986,Z4005,Z986,Z986⟩,Z1752,Z2430,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z162,Z3324,Z162,Z162⟩,⟨(R (R Z1053 u69 69) u81 81),Z4029,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1811,Z2468⟩,⟨⟨Z474,Z3566,Z474,Z474⟩,⟨Z1303,Z4114,Z1303,Z1303⟩,(R u71 Z1999 71),Z2655⟩,⟨⟨(R u70 Z664 70),Z3760,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,Z2255,(R u120 Z2794 120)⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z3933,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,(R Z1581 u96 96),Z2369,Z3098⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3375,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1097 70),Z4047,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1842,(R u121 (R u97 Z2522 97) 121)⟩,⟨⟨Z519,Z3615,Z519,Z519⟩,⟨Z1350,Z4132,Z1350,Z1350⟩,(R u120 Z2051 120),Z2682⟩,⟨⟨(R u7 Z704 7),Z3810,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),Z2271,(R u120 Z2836 120)⟩,⟨⟨Z924,Z3969,Z924,Z924⟩,(R u97 (R u65 Z1675 65) 97),Z2388,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3424,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u71 Z1146 71),Z4066,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1892,Z2579⟩,⟨⟨Z556,Z3651,Z556,Z556⟩,⟨Z1378,Z4151,Z1378,Z1378⟩,Z2147,Z2730⟩,⟨⟨(R u32 Z749 32),Z3863,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1506,(R Z2326 u125 125),(R u120 Z2889 120)⟩,⟨⟨Z967,Z3993,Z967,Z967⟩,(R u97 Z1721 97),Z2414,Z3211⟩⟩,⟨⟨⟨Z428,Z3500,Z428,Z428⟩,⟨(R Z1210 u96 96),Z4084,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1950 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R Z604 u5 5),Z3715,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1394 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2771⟩,⟨⟨Z847,Z3895,Z847,Z847⟩,(R u32 Z1537 32),Z2346,(R u120 Z2908 120)⟩,⟨⟨Z993,Z4011,Z993,Z993⟩,(R Z1769 u33 33),Z2434,(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u120 Z3301 120),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1002,Z4016,Z1002,Z1002⟩,Z1778,Z2450⟩,⟨⟨Z440,Z3510,Z440,Z440⟩,⟨Z1269,Z4102,Z1269,Z1269⟩,(R u7 Z1965 7),Z2633⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3722,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1409,Z2214,(R u120 Z2782 120)⟩,⟨⟨Z856,Z3907,Z856,Z856⟩,(R u32 Z1543 32),Z2357,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3335,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u6 Z1069 6),Z4034,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1824 u44 44),Z2475⟩,⟨⟨Z484,Z3574,Z484,Z484⟩,⟨(R Z1318 u122 122),Z4120,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2005,Z2663⟩,⟨⟨(R u70 Z674 70),Z3778,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1459,Z2260,Z2817⟩,⟨⟨Z902,Z3945,Z902,Z902⟩,(R u32 Z1589 32),Z2377,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3384,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1105,Z4053,Z1105,Z1105⟩,Z1849,Z2554⟩,⟨⟨Z527,Z3620,Z527,Z527⟩,⟨Z1360,Z4138,Z1360,Z1360⟩,(R u121 (R u97 Z2098 97) 121),Z2687⟩,⟨⟨(R u71 Z721 71),Z3820,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1485 32),(R Z2298 u41 41),(R u120 Z2841 120)⟩,⟨⟨(R (R Z945 u67 67) u81 81),Z3980,(R (R Z945 u67 67) u81 81),(R (R Z945 u67 67) u81 81)⟩,(R u97 (R u65 Z1684 65) 97),Z2394,Z3178⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3434,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1155 71),Z4071,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1921 6),(R Z2591 u122 122)⟩,⟨⟨Z569,Z3658,Z569,Z569⟩,⟨Z1383,Z4157,Z1383,Z1383⟩,(R Z2164 u122 122),Z2745⟩,⟨⟨Z766,Z3873,Z766,Z766⟩,Z1517,Z2331,(R u120 Z2894 120)⟩,⟨⟨Z977,Z3998,Z977,Z977⟩,Z1730,Z2420,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3313 u96 96),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1011,Z4021,Z1011,Z1011⟩,(R u97 Z1786 97),(R Z2459 u64 64)⟩,⟨⟨Z459,Z3519,Z459,Z459⟩,⟨(R (R Z1293 u25 25) u58 58),Z4106,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u7 Z1977 7),(R Z2644 u123 123)⟩,⟨⟨(R u6 Z644 6),Z3749,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1416,(R Z2221 u123 123),Z2786⟩,⟨⟨Z866,Z3917,Z866,Z866⟩,Z1571,Z2361,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3351,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1076 6),Z4039,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1832,Z2483⟩,⟨⟨Z493,Z3579,Z493,Z493⟩,⟨Z1322,Z4124,Z1322,Z1322⟩,Z2022,Z2675⟩,⟨⟨Z682,Z3784,Z682,Z682⟩,Z1466,Z2264,Z2824⟩,⟨⟨Z909,Z3955,Z909,Z909⟩,(R u32 Z1608 32),Z2381,(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3390,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1120 7),Z4057,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1880,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z548,Z3637,Z548,Z548⟩,⟨(R Z1371 u123 123),Z4142,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2117,(R u120 Z2691 120)⟩,⟨⟨(R u71 Z729 71),Z3830,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1492 32),Z2307,Z2847⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z3984,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,Z1704,Z2406,Z3200⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3441,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u32 Z1168 32),Z4076,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1935 70),Z2604⟩,⟨⟨Z576,Z3690,Z576,Z576⟩,⟨(R u32 Z1387 32),Z4165,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R Z2168 u122 122),(R Z2751 u125 125)⟩,⟨⟨(R Z786 u96 96),Z3877,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1529 u96 96),Z2335,(R u120 Z2901 120)⟩,⟨⟨Z981,Z4002,Z981,Z981⟩,(R Z1745 u66 66),Z2425,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3320,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1039,Z4025,Z1039,Z1039⟩,Z1800,Z2463⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3550,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨Z1298,Z4111,Z1298,Z1298⟩,(R u71 Z1993 71),Z2649⟩,⟨⟨(R u6 Z653 6),Z3757,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1423 u96 96),Z2252,(R u120 Z2791 120)⟩,⟨⟨Z889,Z3925,Z889,Z889⟩,Z1576,Z2366,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3359,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1091 70),Z4043,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1836,Z2487⟩,⟨⟨Z506,Z3611,Z506,Z506⟩,⟨(R (R Z1345 u25 25) u59 59),Z4129,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u120 Z2043 120),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z695 7),Z3791,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1477 u125 125),Z2268,(R u120 Z2833 120)⟩,⟨⟨Z919,Z3963,Z919,Z919⟩,(R (R u32 Z1613 32) u64 64),Z2385,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3415,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1139 71),Z4062,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1886,Z2568⟩,⟨⟨(R Z552 u44 44),Z3644,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1375,Z4147,Z1375,Z1375⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2700⟩,⟨⟨Z739,Z3860,Z739,Z739⟩,(R u32 Z1497 32),Z2317,(R u120 Z2886 120)⟩,⟨⟨Z955,Z3988,Z955,Z955⟩,(R Z1715 u33 33),Z2411,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z421,Z3479,Z421,Z421⟩,⟨(R u120 Z1193 120),Z4081,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1946 70),(R Z2617 u49 49)⟩,⟨⟨Z580,Z3710,Z580,Z580⟩,Z1391,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2759⟩,⟨⟨(R u1 Z795 1),Z3881,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,Z2342,(R u120 Z2905 120)⟩,⟨⟨Z987,Z4006,Z987,Z987⟩,Z1754,Z2431,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z163,Z3327,Z163,Z163⟩,⟨(R (R Z1055 u69 69) u81 81),Z4030,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,Z1812,Z2469⟩,⟨⟨Z477,Z3568,Z477,Z477⟩,⟨Z1306,Z4115,Z1306,Z1306⟩,(R u71 Z2000 71),Z2656⟩,⟨⟨(R u70 Z667 70),Z3762,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1449 u25 25),Z2256,Z2796⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z3935,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,(R Z1582 u96 96),Z2371,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3376,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1099 70),Z4048,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1843,(R u121 Z2525 121)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3616,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,⟨Z1351,Z4133,Z1351,Z1351⟩,(R u120 Z2054 120),Z2683⟩,⟨⟨(R u7 Z706 7),Z3811,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,Z2272,(R u120 Z2837 120)⟩,⟨⟨Z929,Z3973,Z929,Z929⟩,(R u97 (R u65 Z1676 65) 97),Z2389,(R u61 Z3129 61)⟩⟩,⟨⟨⟨Z315,Z3425,Z315,Z315⟩,⟨(R u71 Z1148 71),Z4067,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u97 Z1895 97),Z2583⟩,⟨⟨Z557,Z3652,Z557,Z557⟩,⟨Z1379,Z4152,Z1379,Z1379⟩,Z2152,Z2733⟩,⟨⟨(R u32 Z751 32),Z3864,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1512,(R Z2327 u125 125),(R u120 Z2890 120)⟩,⟨⟨Z972,Z3994,Z972,Z972⟩,(R u97 Z1722 97),Z2415,(R u61 Z3225 61)⟩⟩,⟨⟨⟨Z431,Z3501,Z431,Z431⟩,⟨(R u121 Z1246 121),Z4085,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1951 70),Z2626⟩,⟨⟨Z609,Z3716,Z609,Z609⟩,Z1395,(R (R Z2195 u44 44) u59 59),(R Z2776 u56 56)⟩,⟨⟨Z849,Z3899,Z849,Z849⟩,(R u32 Z1538 32),Z2348,(R u120 Z2909 120)⟩,⟨⟨Z998,Z4012,Z998,Z998⟩,(R u97 Z1773 97),Z2435,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3302,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1003,Z4017,Z1003,Z1003⟩,Z1780,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z442,Z3512,Z442,Z442⟩,⟨Z1286,Z4103,Z1286,Z1286⟩,(R u7 Z1967 7),Z2639⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3724,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1410,(R Z2217 u123 123),(R u120 Z2783 120)⟩,⟨⟨Z858,Z3909,Z858,Z858⟩,(R u32 Z1544 32),Z2358,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3337,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u6 Z1071 6),Z4036,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1825 u44 44),Z2477⟩,⟨⟨Z486,Z3575,Z486,Z486⟩,⟨(R Z1319 u122 122),Z4121,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2011,Z2667⟩,⟨⟨(R u70 Z676 70),Z3780,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,Z2261,Z2818⟩,⟨⟨Z903,Z3947,Z903,Z903⟩,(R u32 Z1590 32),Z2378,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3385,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1110,Z4054,Z1110,Z1110⟩,Z1850,Z2557⟩,⟨⟨Z528,Z3632,Z528,Z528⟩,⟨Z1362,Z4139,Z1362,Z1362⟩,(R u121 Z2102 121),Z2688⟩,⟨⟨(R u71 Z723 71),Z3823,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2303,Z2843⟩,⟨⟨(R (R Z947 u67 67) u81 81),Z3981,(R (R Z947 u67 67) u81 81),(R (R Z947 u67 67) u81 81)⟩,(R u97 (R u65 Z1685 65) 97),Z2395,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3436,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1156 71),Z4072,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1923 6),(R Z2592 u122 122)⟩,⟨⟨Z572,Z3660,Z572,Z572⟩,⟨Z1384,Z4159,Z1384,Z1384⟩,Z2165,(R Z2747 u125 125)⟩,⟨⟨Z769,Z3874,Z769,Z769⟩,Z1525,Z2332,(R u120 Z2896 120)⟩,⟨⟨Z978,Z3999,Z978,Z978⟩,Z1731,Z2421,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3317,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1028 u5 5),Z4022,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1789,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z460,Z3545,Z460,Z460⟩,⟨(R Z1295 u58 58),Z4107,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1978 7),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3752,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1417,(R Z2222 u123 123),Z2787⟩,⟨⟨Z882,Z3919,Z882,Z882⟩,Z1572,Z2362,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3352,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1077 6),Z4040,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1833,Z2484⟩,⟨⟨Z495,Z3591,Z495,Z495⟩,⟨Z1339,Z4125,Z1339,Z1339⟩,(R Z2034 u56 56),Z2676⟩,⟨⟨Z686,Z3786,Z686,Z686⟩,Z1468,Z2265,(R Z2828 u56 56)⟩,⟨⟨Z911,Z3957,Z911,Z911⟩,(R (R u32 Z1609 32) u64 64),Z2382,(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3410,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1127 7),Z4058,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1881,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z549 u44 44),Z3639,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1372 u123 123),Z4144,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2135,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z730 71),Z3854,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1493 32),Z2309,Z2849⟩,⟨⟨Z951,Z3985,Z951,Z951⟩,Z1705,Z2408,Z3204⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3446,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u32 Z1174 32),Z4078,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1940 70),Z2613⟩,⟨⟨Z577,Z3696,Z577,Z577⟩,⟨(R u32 Z1388 32),Z4166,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R Z2169 u122 122),(R Z2752 u125 125)⟩,⟨⟨(R Z789 u96 96),Z3878,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1530 u96 96),Z2336,(R u120 Z2902 120)⟩,⟨⟨Z982,Z4003,Z982,Z982⟩,Z1746,Z2427,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3321,Z141,Z141⟩,⟨Z1045,Z4026,Z1045,Z1045⟩,Z1803,Z2464⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3563,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨Z1300,Z4112,Z1300,Z1300⟩,(R u71 Z1994 71),Z2650⟩,⟨⟨Z656,Z3758,Z656,Z656⟩,(R Z1424 u96 96),Z2253,(R u120 Z2792 120)⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z3927,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1578,Z2367,Z3095⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3372,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1093 70),Z4045,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1837,(R u121 Z2516 121)⟩,⟨⟨Z507,Z3613,Z507,Z507⟩,⟨(R (R Z1346 u25 25) u59 59),Z4130,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u120 Z2045 120),(R u120 Z2680 120)⟩,⟨⟨(R u7 Z697 7),Z3792,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),Z2269,(R u120 Z2834 120)⟩,⟨⟨Z921,Z3965,Z921,Z921⟩,(R u97 (R u65 Z1670 65) 97),Z2386,(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3417,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1142 71),Z4063,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u97 Z1889 97),Z2570⟩,⟨⟨(R Z553 u44 44),Z3645,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u32 Z1376 32),Z4148,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R (R Z2143 u44 44) u58 58),(R u61 Z2702 61)⟩,⟨⟨(R u32 Z745 32),Z3861,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1499,(R Z2323 u125 125),(R u120 Z2887 120)⟩,⟨⟨Z957,Z3991,Z957,Z957⟩,(R Z1716 u33 33),Z2412,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z424,Z3491,Z424,Z424⟩,⟨(R u120 Z1196 120),Z4082,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1947 70),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R Z601 u5 5),Z3712,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1392 32),(R (R Z2192 u41 41) u44 44),Z2760⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3883,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u32 Z1535 32),Z2343,(R u120 Z2906 120)⟩,⟨⟨Z988,Z4009,Z988,Z988⟩,Z1763,Z2432,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z164,Z3328,Z164,Z164⟩,⟨Z1057,Z4031,Z1057,Z1057⟩,Z1818,Z2472⟩,⟨⟨Z478,Z3569,Z478,Z478⟩,⟨Z1307,Z4116,Z1307,Z1307⟩,(R u71 Z2002 71),Z2657⟩,⟨⟨(R u70 Z668 70),Z3763,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1455,Z2257,Z2797⟩,⟨⟨(R Z897 u66 66),Z3937,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1583 u96 96),Z2372,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3378,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u70 Z1100 70),Z4049,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1846,(R u121 (R u97 Z2528 97) 121)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3617,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,⟨Z1353,Z4134,Z1353,Z1353⟩,Z2059,(R u120 Z2684 120)⟩,⟨⟨(R u71 Z714 71),Z3816,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1482 32),Z2274,(R u120 Z2838 120)⟩,⟨⟨Z931,Z3975,Z931,Z931⟩,(R u97 (R u65 Z1679 65) 97),Z2390,Z3158⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3427,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1150 71),Z4068,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,Z2586⟩,⟨⟨Z559,Z3653,Z559,Z559⟩,⟨(R u32 Z1380 32),Z4153,(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2154,Z2736⟩,⟨⟨Z752,Z3866,Z752,Z752⟩,Z1513,(R Z2328 u125 125),(R u120 Z2891 120)⟩,⟨⟨Z973,Z3995,Z973,Z973⟩,(R u97 Z1724 97),Z2416,(R u61 Z3226 61)⟩⟩,⟨⟨⟨Z433,Z3505,Z433,Z433⟩,⟨(R u121 Z1249 121),Z4087,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1952,Z2627⟩,⟨⟨Z610,Z3718,Z610,Z610⟩,Z1403,(R (R Z2196 u41 41) u59 59),(R Z2777 u56 56)⟩,⟨⟨Z850,Z3900,Z850,Z850⟩,(R u32 Z1539 32),Z2353,(R u120 Z2910 120)⟩,⟨⟨Z999,Z4013,Z999,Z999⟩,(R u97 Z1774 97),Z2437,(R u120 Z3295 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
