import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13429788191944845393964) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 3408225) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557138589) (lf 138552693194836) (lf 106115557138589) (lf 106115557138589)) (lf 1761367)) (node (node (lf 1302663) (lf 1085498367919587536) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 11275378728) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 51133398294557)) (node (node (lf 10671562903) (lf 8523620417) (lf 10671562903) (lf 10671562903)) (node (lf 3959840787) (lf 16644104312) (lf 3959840787) (lf 3959840787)) (lf 12101532530700077023240) (lf 15369789635)) (node (node (lf 2080595991) (lf 3506473) (lf 2080595991) (lf 2080595991)) (node (lf 12953526425) (lf 126455112319016) (lf 12953526425) (lf 12953526425)) (lf 14027448523) (lf 57731273269289))) (node (node (node (lf 172037) (lf 139104127590573) (lf 172037) (lf 172037)) (node (lf 11342766243) (lf 3359083) (lf 11342766243) (lf 11342766243)) (node (lf 69823350956063) (lf 136354072559706) (lf 69823350956063) (lf 69823350956063)) (lf 999917878962176198)) (node (node (lf 1204243) (lf 15168323762) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 1089632) (lf 11879686309) (lf 11879686309)) (lf 55531042086981) (lf 1135028616763703500)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363464596172608782372) (lf 13422960712) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8560262138234951729288) (lf 13134550210374361710628)) (node (node (lf 8191210140627843104918) (lf 3391803) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1531963) (lf 16107601972) (lf 1531963) (lf 1531963)) (lf 114912858317001) (lf 132506789388489))) (node (node (node (lf 40134926082057) (lf 13503584176538181550126) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347790445215167578120) (lf 3252619) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 140200551866527) (lf 128658296356966) (lf 140200551866527) (lf 140200551866527)) (lf 977398781112287384)) (node (node (lf 14161240211) (lf 8523833403) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 1187847) (lf 11879702695) (lf 11879702695)) (lf 1630279) (lf 69825364418591)) (node (node (lf 50031738724379) (lf 3260687) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163456660) (lf 1966225) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314800843) (lf 1062977070777794724)) (node (node (lf 1335331) (lf 3260743) (lf 1335331) (lf 1335331)) (node (lf 105015911276715) (lf 139650460008506) (lf 105015911276715) (lf 105015911276715)) (lf 14430150867) (lf 61030211084363))) (node (node (node (lf 1286277) (lf 140203773452463) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 3408255) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171377) (lf 121510733439179)) (node (node (lf 99516339658901) (lf 139104060407996) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 14228185172) (lf 132503030849709) (lf 132503030849709)) (lf 127008023060679) (lf 53332555735073)) (node (node (lf 1286173) (lf 3162395) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 125354526933016) (lf 1515577) (lf 1515577)) (lf 14832738507) (lf 131407277777063)) (node (node (lf 1351717) (lf 3391829) (lf 1351717) (lf 1351717)) (node (lf 68723570860061) (lf 13422559304) (lf 68723570860061) (lf 68723570860061)) (lf 12544200348022960848916) (lf 131407411765419)))) (node (node (node (node (lf 1204357) (lf 132507057873069) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 3375461) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100905971885) (lf 125358687682646) (lf 139100905971885) (lf 139100905971885)) (lf 1540282755446358038)) (node (node (lf 1695903) (lf 1085498367650955440) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 12483338298) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14161600707) (lf 68725987057749)) (node (node (lf 14429642899) (lf 8120967233) (lf 14429642899) (lf 14429642899)) (node (lf 12148170899) (lf 17046757502) (lf 12148170899) (lf 12148170899)) (lf 128106595147973) (lf 15504007331)) (node (node (lf 6375596055) (lf 3260715) (lf 6375596055) (lf 6375596055)) (node (lf 16711622809) (lf 138549740404776) (lf 16711622809) (lf 16711622809)) (lf 13893198023) (lf 66527500509225))) (node (node (node (lf 1220741) (lf 9298240007368015970476) (lf 1220741) (lf 1220741)) (node (lf 15503532199) (lf 3244397) (lf 15503532199) (lf 15503532199)) (node (lf 106115691405487) (lf 15435874400) (lf 106115691405487) (lf 106115691405487)) (lf 999917328870719638)) (node (node (lf 5570207763) (lf 136904835801273) (lf 5570207763) (lf 5570207763)) (node (lf 15906218149) (lf 15436128358) (lf 15906218149) (lf 15906218149)) (lf 125907571876035) (lf 1135028616360984732)) (node (node (lf 119307280507017) (lf 3547567) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363464596172608667668) (lf 14362484822) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979623499) (lf 128108474425541)) (node (node (lf 53330676293663) (lf 3277117) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638576050203) (lf 105565599039546) (lf 34638576050203) (lf 34638576050203)) (lf 941365585509941392) (lf 128108474212521))) (node (node (node (lf 7379382255801213173892) (lf 132507192090799) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 3449251) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581121) (lf 139653412798566) (lf 1581121) (lf 1581121)) (lf 1794139)) (node (node (lf 46730922074131) (lf 2072701) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 10201653272) (lf 12819226795) (lf 12819226795)) (lf 56630151028807) (lf 140202699612367)) (node (node (lf 10404368998033204142098) (lf 3178773) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819308711) (lf 16912621692) (lf 12819308711) (lf 12819308711)) (lf 1053962173263995074) (lf 61029942616103)) (node (node (lf 3422871587) (lf 3457353) (lf 3422871587) (lf 3422871587)) (node (lf 855787295844221098) (lf 119859653066816) (lf 855787295844221098) (lf 855787295844221098)) (lf 14698602707) (lf 61030076604459))) (node (node (node (lf 1679517) (lf 9372026984762365821102) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 3211649) (lf 1400875) (lf 1400875)) (lf 869299194305118368) (lf 999920078253867210)) (node (node (lf 6641530511650192507012) (lf 140203773386943) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 14630838362) (lf 106114751766697) (lf 106114751766697)) (lf 127008023109831) (lf 1859683)) (node (node (lf 10537361557) (lf 3408159) (lf 10537361557) (lf 10537361557)) (node (lf 31339638497305) (lf 136349643374616) (lf 31339638497305) (lf 31339638497305)) (lf 15906513101) (lf 131407143297191)) (node (node (lf 29140078370853) (lf 3539285) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570810909) (lf 16107765832) (lf 68723570810909) (lf 68723570810909)) (lf 119311307530389) (lf 1071986469458493610)))) (node (node (node (node (lf 1335431) (lf 139104127639757) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 3506533) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401697948) (lf 136353804124246) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 122610110882003)) (node (node (lf 139273) (lf 1007667) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 13422862408) (lf 7315234859) (lf 7315234859)) (lf 8338874188302428700867) (lf 68725718556701)) (node (node (lf 31338296188951) (lf 3195139) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550824099) (lf 11275477032) (lf 12550824099) (lf 12550824099)) (lf 128106595147913) (lf 1876069)) (node (node (lf 12819112095) (lf 3309873) (lf 12819112095) (lf 12819112095)) (node (lf 101716973658265) (lf 109963242962996) (lf 101716973658265) (lf 101716973658265)) (lf 16040714439) (lf 128108608659625))) (node (node (node (lf 73735) (lf 69826438324327) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 3309935) (lf 15503581351) (lf 15503581351)) (node (lf 12953575583) (lf 16912449632) (lf 12953575583) (lf 12953575583)) (lf 136903762043081)) (node (node (lf 10134659219) (lf 136904768684216) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 1966213) (lf 3288719399) (lf 3288719399)) (lf 125907840344261) (lf 69825498701915)) (node (node (lf 119309428007061) (lf 3195149) (lf 119309428007061) (lf 119309428007061)) (node (lf 99517816152213) (lf 1187936) (lf 99517816152213) (lf 99517816152213)) (lf 12175328513094859710530) (lf 130307766132933)) (node (node (lf 87045020344130017658339344) (lf 3522881) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 94905178124558541550665754) (lf 119859250413626) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6107603027) (lf 136904835670185))) (node (node (node (lf 630801) (lf 140203907735759) (lf 630801) (lf 630801)) (node (lf 128105521160359) (lf 3219847) (lf 128105521160359) (lf 128105521160359)) (node (lf 35738221944865) (lf 139653681234026) (lf 35738221944865) (lf 35738221944865)) (lf 104576584825608357357961290)) (node (node (lf 46732801155093) (lf 68726792364093) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 12080701492) (lf 16040583343) (lf 16040583343)) (lf 98530627489893313900199942) (lf 1144036915530088654)) (node (node (lf 120409073885339) (lf 3227927) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819259543) (lf 98966247473176) (lf 12819259543) (lf 12819259543)) (lf 5167996997) (lf 108202919607636519910162470)) (node (node (lf 12013838499) (lf 3195211) (lf 12013838499) (lf 12013838499)) (node (lf 855786745484361882) (lf 128655746220096) (lf 855786745484361882) (lf 855786745484361882)) (lf 14698569875) (lf 109412288167125515646877738))) (node (node (node (lf 385041) (lf 132507192107217) (lf 385041) (lf 385041)) (node (lf 10994520702001000833058) (lf 1106053) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1597507) (lf 990912328639266970)) (node (node (lf 7822230220957885309060) (lf 140203706269886) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7084346957107568115856) (lf 15301927012) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8486466157489772093574) (lf 6778806307)) (node (node (lf 12684894365) (lf 3178789) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023593) (lf 102265856147496) (lf 66524816023593) (lf 66524816023593)) (lf 8707854109071898132676) (lf 1071984270166769830)) (node (node (lf 88253503491431971867082756) (lf 3473751) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187741) (lf 117661971955796) (lf 106115557187741) (lf 106115557187741)) (lf 121510599237781) (lf 68726792478821)))) (node (node (node (node (lf 1597603) (lf 132507057823917) (lf 1597603) (lf 1597603)) (node (lf 10846892702916925472774) (lf 3424615) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1564735) (lf 125358956118106) (lf 1564735) (lf 1564735)) (lf 122610110881943)) (node (node (lf 1187977) (lf 1666398938913718322) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 14362386518) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 139103053766861)) (node (node (lf 10330428900450345582600) (lf 3260675) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339638579221) (lf 12483436602) (lf 31339638579221) (lf 31339638579221)) (lf 119310502109321) (lf 57731139018789)) (node (node (lf 14966579355) (lf 3473717) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184553) (lf 12080382004) (lf 136902151184553) (lf 136902151184553)) (lf 53331750412361) (lf 136904835915977))) (node (node (node (lf 1122439) (lf 69826438324271) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 3424627) (lf 57727649128487) (lf 57727649128487)) (node (lf 12819325103) (lf 16107995236) (lf 12819325103) (lf 12819325103)) (lf 119311307448473)) (node (node (lf 10403111059) (lf 8389615707) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 16912523388) (lf 4228243495) (lf 4228243495)) (lf 8412634141899923931268) (lf 53332690001951)) (node (node (lf 7969822186296669536392) (lf 3326221) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846777897163571364) (lf 15436226662) (lf 846777897163571364) (lf 846777897163571364)) (lf 129206375243971) (lf 1062977070778040516)) (node (node (lf 106113677893785) (lf 3227973) (lf 106113677893785) (lf 106113677893785)) (node (lf 105016045559963) (lf 128655343566906) (lf 105016045559963) (lf 105016045559963)) (lf 5839151171) (lf 9150634525732254580904))) (node (node (node (lf 9887797121271134814212) (lf 131407411994799) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222793) (lf 3441021) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115691421881) (lf 138555109113976) (lf 106115691421881) (lf 106115691421881)) (lf 104576584825607806998102042)) (node (node (lf 117108257235091) (lf 16980476092) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416605737) (lf 12886007872) (lf 35737416605737) (lf 35737416605737)) (lf 118210990497987) (lf 1144036915261587614)) (node (node (lf 120409073868947) (lf 3424537) (lf 120409073868947) (lf 120409073868947)) (node (lf 104465954128022) (lf 116558433779736) (lf 104465954128022) (lf 104465954128022)) (lf 7315529805) (lf 131407277777123)) (node (node (lf 15235080355) (lf 3178833) (lf 15235080355) (lf 15235080355)) (node (lf 33539064504365) (lf 139650862661696) (lf 33539064504365) (lf 33539064504365)) (lf 46734814781461) (lf 130307900334251))) (node (node (node (lf 9961593105864873607174) (lf 132507057856721) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 1187973) (lf 102815948431523) (lf 102815948431523)) (lf 6644342851) (lf 68725987057755)) (node (node (lf 10256524826167014998022) (lf 8523849825) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959857203) (lf 15704580202) (lf 3959857203) (lf 3959857203)) (lf 57729259970569) (lf 7181459523)) (node (node (lf 14832607389) (lf 3260711) (lf 14832607389) (lf 14832607389)) (node (lf 12416622761) (lf 117659019165736) (lf 12416622761) (lf 12416622761)) (lf 5302214727) (lf 57731273498697)) (node (node (lf 99517413499043) (lf 3391835) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021045) (lf 126458065109076) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573217428) (lf 68726792478765))))) (node (node (node (node (node (lf 286725) (lf 132507057873125) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 3440993) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472885) (lf 139652204838996) (lf 139101174472885) (lf 139101174472885)) (lf 52232641470487)) (node (node (lf 1433735) (lf 1085498367919587504) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 12080021509) (lf 129205167055019) (lf 129205167055019)) (lf 14161584323) (lf 68725718605901)) (node (node (lf 118208171548823) (lf 8389599329) (lf 118208171548823) (lf 118208171548823)) (node (lf 1482931) (lf 16912449543) (lf 1482931) (lf 1482931)) (lf 12101532530700077006856) (lf 15369789603)) (node (node (lf 4228112411) (lf 3522857) (lf 4228112411) (lf 4228112411)) (node (lf 16711688377) (lf 128654135607336) (lf 16711688377) (lf 16711688377)) (lf 14027448519) (lf 66527500738633))) (node (node (node (lf 303109) (lf 9298240007368016167116) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 3391851) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823216705583) (lf 138553095848026) (lf 69823216705583) (lf 69823216705583)) (lf 999917878962176150)) (node (node (lf 1543675923) (lf 2039929) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 15301640197) (lf 12685025453) (lf 12685025453)) (lf 97926681079912863791333380) (lf 995415378645057692)) (node (node (lf 88520954929289) (lf 3449251) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363464596172608782356) (lf 14227767313) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8560262142083443769480) (lf 13134568224772871192612)) (node (node (lf 1318945) (lf 3440955) (lf 1318945) (lf 1318945)) (node (lf 34638710399003) (lf 136351522422836) (lf 34638710399003) (lf 34638710399003)) (lf 132505178595533) (lf 132506789388457))) (node (node (node (lf 79791760605864921497911300) (lf 132507192090855) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826474012186542088) (lf 3375481) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 17114325167) (lf 16108011622) (lf 17114325167) (lf 17114325167)) (lf 1117012018962530456)) (node (node (lf 7748434236364146507923) (lf 8255266907) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 1105937) (lf 12819243183) (lf 12819243183)) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 50031738740763) (lf 3293455) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819308723) (lf 16643981329) (lf 12819308723) (lf 12819308723)) (lf 129207314768067) (lf 1892455)) (node (node (lf 2617548835) (lf 3342663) (lf 2617548835) (lf 2617548835)) (node (lf 105015911276699) (lf 109964048269376) (lf 105015911276699) (lf 105015911276699)) (lf 14698586323) (lf 61030211084331))) (node (node (node (lf 1417349) (lf 9372026984762366017742) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 3441023) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557105825) (lf 121510733439131)) (node (node (lf 117108525703317) (lf 2089087) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783081) (lf 14362001415) (lf 106114751783081) (lf 106114751783081)) (lf 118211393151171) (lf 6510321697)) (node (node (lf 2214830107) (lf 3195163) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542185) (lf 126454038577176) (lf 35737953542185) (lf 35737953542185)) (lf 15906480331) (lf 128108608413863)) (node (node (lf 29139809902627) (lf 3424597) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738221977645) (lf 125357748158536) (lf 35738221977645) (lf 35738221977645)) (lf 1531274456545656852) (lf 129207851638955)))) (node (node (node (node (lf 1335429) (lf 139104127639781) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 3391845) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100905971869) (lf 126458199326806) (lf 139100905971869) (lf 139100905971869)) (lf 1540278906820018198)) (node (node (lf 1695919) (lf 1085497268139327664) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 12885426181) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15235342531) (lf 53332555767837)) (node (node (lf 14429708439) (lf 1729451534465302592) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 10200743953) (lf 1532083) (lf 1532083)) (lf 119311039013063) (lf 15772442819)) (node (node (lf 86441664369572614550798358) (lf 3522861) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288703145) (lf 139649252048936) (lf 106115288703145) (lf 106115288703145)) (lf 14966972619) (lf 132506789404901))) (node (node (node (lf 1351813) (lf 9298226494919463764140) (lf 1351813) (lf 1351813)) (node (lf 11745419427) (lf 3342701) (lf 11745419427) (lf 11745419427)) (node (lf 106115691405471) (lf 15704342624) (lf 106115691405471) (lf 106115691405471)) (lf 119311441764553)) (node (node (lf 1812127763) (lf 16712007896) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 15704342533) (lf 15906349229) (lf 15906349229)) (lf 125907840311491) (lf 1826911)) (node (node (lf 119309428007063) (lf 3383707) (lf 119309428007063) (lf 119309428007063)) (node (lf 103916265447603) (lf 14630469649) (lf 103916265447603) (lf 103916265447603)) (lf 58829979639883) (lf 128108474425509)) (node (node (lf 35736342732825) (lf 3350935) (lf 35736342732825) (lf 35736342732825)) (node (lf 32439015923739) (lf 109963645616186) (lf 32439015923739) (lf 32439015923739)) (lf 1080978823360118928) (lf 136905372803273))) (node (node (node (lf 7379454313395251101828) (lf 140203907735783) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 3473785) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356162593) (lf 16108044394) (lf 35738356162593) (lf 35738356162593)) (lf 51133398278219)) (node (node (lf 46732801122323) (lf 8389615725) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 11274616839) (lf 16040452267) (lf 16040452267)) (lf 56630687899719) (lf 140202699612319)) (node (node (lf 102815008792731) (lf 3277077) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819308695) (lf 17046683665) (lf 12819308695) (lf 12819308695)) (lf 1053962173398212802) (lf 57731273252903)) (node (node (lf 87650737709102135901454371) (lf 3490121) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 855787295844221082) (lf 12885688384) (lf 855787295844221082) (lf 855787295844221082)) (lf 14430134467) (lf 58830516477995))) (node (node (node (lf 1679533) (lf 9372026984762097385646) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 57349) (lf 58827831877675) (lf 58827831877675)) (lf 869299194305052832) (lf 8191345281055680184474)) (node (node (lf 7822122132367603810436) (lf 17114710238) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030833321) (lf 786439) (lf 132503030833321) (lf 132503030833321)) (lf 7896134315035445444742) (lf 6913040483)) (node (node (lf 12684861595) (lf 3178785) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119913) (lf 138548666662936) (lf 66524279119913) (lf 66524279119913)) (lf 14832738501) (lf 1071984270166999238)) (node (node (lf 55528357437477) (lf 3359063) (lf 55528357437477) (lf 55528357437477)) (node (lf 95509714830349899919622172) (lf 136352864600136) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 121510330785989) (lf 1062978719843958954)))) (node (node (node (node (lf 1597575) (lf 139104127639725) (lf 1597575) (lf 1597575)) (node (lf 25841275035683) (lf 3539301) (lf 25841275035683) (lf 25841275035683)) (node (lf 9298023808194401632412) (lf 138552827412566) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 119311441748167)) (node (node (lf 270353) (lf 811091) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 14227767301) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 121510733455565)) (node (node (lf 10330428900450345598996) (lf 3219847) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550824083) (lf 12080021521) (lf 12550824083) (lf 12550824083)) (lf 119311039013061) (lf 59930162520133)) (node (node (lf 14966595743) (lf 3375413) (lf 14966595743) (lf 14966595743)) (node (lf 136901614280873) (lf 116560312827956) (lf 136901614280873) (lf 136901614280873)) (lf 16040845519) (lf 136905372803303))) (node (node (node (lf 188423) (lf 61030076833871) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 3482023) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114341567) (lf 17046683744) (lf 17114341567) (lf 17114341567)) (lf 119311441666201)) (node (node (lf 10403094675) (lf 136904768684216) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 16643981317) (lf 7449485359) (lf 7449485359)) (lf 125908377215173) (lf 53332690034719)) (node (node (lf 6789122479188201341064) (lf 3244301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447589) (lf 15301640209) (lf 103916265447589) (lf 103916265447589)) (lf 120410416455883) (lf 130307766132901)) (node (node (lf 87046201075363972919820304) (lf 3547567) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 94905178115550791936065562) (lf 12483035194) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 5704933443) (lf 9150666052579048063176))) (node (node (node (lf 237573) (lf 140203907735727) (lf 237573) (lf 237573)) (node (lf 128104447402121) (lf 3375485) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362575905) (lf 16644964472) (lf 4362575905) (lf 4362575905)) (lf 104576584825608357357961242)) (node (node (lf 46732801187861) (lf 14020088513050138345532) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 12482723847) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98531217785703672605851654) (lf 1004422578034032798)) (node (node (lf 102815008776339) (lf 3277079) (lf 102815008776339) (lf 102815008776339)) (node (lf 12013854871) (lf 102264782405656) (lf 12013854871) (lf 12013854871)) (lf 7315497035) (lf 13208337187768711561254)) (node (node (lf 15235063971) (lf 3244363) (lf 15235063971) (lf 15235063971)) (node (lf 1548349) (lf 16107700288) (lf 1548349) (lf 1548349)) (lf 8043744303020015894674) (lf 109412288176132714901618730))) (node (node (node (lf 647185) (lf 132507192107185) (lf 647185) (lf 647185)) (node (lf 10994736874783114616866) (lf 139269) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4765294659) (lf 999919527894007962)) (node (node (lf 1237015) (lf 140203706269886) (lf 1237015) (lf 1237015)) (node (lf 8855234388183685070992) (lf 15435874311) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8486466157489704943750) (lf 7181492323)) (node (node (lf 14832378013) (lf 3162407) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023577) (lf 105564391079976) (lf 66524816023577) (lf 66524816023577)) (lf 1695823) (lf 1071983720075411622)) (node (node (lf 95119098552483) (lf 3490135) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472891) (lf 119860995244116) (lf 139101174472891) (lf 139101174472891)) (lf 119311307415701) (lf 59930565189709)))) (node (node (node (node (lf 873787397950718084) (lf 139104396091597) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144904496058220550) (lf 3457383) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738356244527) (lf 126458467762266) (lf 35738356244527) (lf 35738356244527)) (lf 119311441649815)) (node (node (lf 1319057) (lf 1859795) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 14630469637) (lf 11611234469) (lf 11611234469)) (lf 46734412161093) (lf 139103053766813)) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661834789) (lf 12885426193) (lf 33538661834789) (lf 33538661834789)) (lf 8560262142083443769540) (lf 59930162274341)) (node (node (lf 12819095703) (lf 3506485) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184537) (lf 125356405981236) (lf 136902151184537) (lf 136902151184537)) (lf 53331750395977) (lf 136904835915945))) (node (node (node (lf 1237127) (lf 69826438291535) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 3473779) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819325087) (lf 136354743648356) (lf 12819325087) (lf 12819325087)) (lf 136903762026649)) (node (node (lf 12013723795) (lf 8389615675) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 17046683653) (lf 7449468967) (lf 7449468967)) (lf 8412670170696942895236) (lf 52232909938767)) (node (node (lf 7969822190145161576584) (lf 3162383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 846777897163571348) (lf 15704342545) (lf 846777897163571348) (lf 846777897163571348)) (lf 129207314784459) (lf 1062977070778040484)) (node (node (lf 725166411895472272) (lf 3162439) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 103916399648939) (lf 16107651130) (lf 103916399648939) (lf 103916399648939)) (lf 5839151123) (lf 9150666052579047833768))) (node (node (node (lf 1286289) (lf 140203773485263) (lf 1286289) (lf 1286289)) (node (lf 128105521225897) (lf 3473789) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115691421873) (lf 139654620758136) (lf 106115691421873) (lf 106115691421873)) (lf 122610379350227)) (node (node (lf 99516339626131) (lf 16980345020) (lf 99516339626131) (lf 99516339626131)) (node (lf 11215841098488869093392) (lf 13422362631) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 127007083520195) (lf 6510338129)) (node (node (lf 837756402579759250) (lf 3473689) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101167016493206) (lf 117657945423896) (lf 101167016493206) (lf 101167016493206)) (lf 7315628109) (lf 128108608643271)) (node (node (lf 12013887651) (lf 3211601) (lf 12013887651) (lf 12013887651)) (node (lf 33539064504349) (lf 116561655005256) (lf 33539064504349) (lf 33539064504349)) (lf 1531274456545771588) (lf 130307900137643))) (node (node (node (lf 1302673) (lf 132507057856689) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 10200743941) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 53332555816989)) (node (node (lf 10256777031044682629126) (lf 8523849793) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187619) (lf 1966087) (lf 3557187619) (lf 3557187619)) (lf 12101532530700077023300) (lf 7181459491)) (node (node (lf 8117414157133615939732) (lf 3375401) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416622745) (lf 119858042454056) (lf 12416622745) (lf 12416622745)) (lf 7449731147) (lf 57731273498665)) (node (node (lf 125905692565667) (lf 3440987) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100906021037) (lf 128657088397396) (lf 139100906021037) (lf 139100906021037)) (lf 972894631594852500) (lf 68726792429645))))) (node (node (node (node (node (lf 548869) (lf 139104396091627) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 3490145) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472877) (lf 119861129461846) (lf 139101174472877) (lf 139101174472877)) (lf 1540282755446358086)) (node (node (lf 1695879) (lf 8892402629997261095088) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 12080685108) (lf 129205167022243) (lf 129205167022243)) (lf 15235326147) (lf 68725718605853)) (node (node (lf 14429659287) (lf 8389599297) (lf 14429659287) (lf 14429659287)) (node (lf 12550840499) (lf 16912539772) (lf 12550840499) (lf 12550840499)) (lf 114912455614661) (lf 15772475619)) (node (node (lf 6375596059) (lf 3162411) (lf 6375596059) (lf 6375596059)) (node (lf 12416524441) (lf 16107503656) (lf 12416524441) (lf 12416524441)) (lf 14966989007) (lf 66527500738601))) (node (node (node (lf 565253) (lf 9298240007368016167084) (lf 565253) (lf 565253)) (node (lf 11745435815) (lf 3441003) (lf 11745435815) (lf 11745435815)) (node (lf 69823216705567) (lf 139652607492186) (lf 69823216705567) (lf 69823216705567)) (lf 972895731106496662)) (node (node (lf 1812111379) (lf 8121032761) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 15301910628) (lf 15906250925) (lf 15906250925)) (lf 112713432342723) (lf 1135028616763703452)) (node (node (lf 119307817394327) (lf 3482023) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363446580124630417428) (lf 14228267092) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8560262142083443753096) (lf 13134568226422339960868)) (node (node (lf 35736342749209) (lf 3522875) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064487963) (lf 138550545711156) (lf 33539064487963) (lf 33539064487963)) (lf 132505178595529) (lf 136904835899593))) (node (node (node (lf 110512261243017) (lf 140203907735787) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582280) (lf 3408249) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 17114325151) (lf 136354877866086) (lf 17114325151) (lf 17114325151)) (lf 1117012018962432152)) (node (node (lf 1220629) (lf 8255266875) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 1187975) (lf 16040468655) (lf 16040468655)) (lf 56629748359235) (lf 140202699612375)) (node (node (lf 50031738707987) (lf 3326223) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416606375) (lf 16644186232) (lf 12416606375) (lf 12416606375)) (lf 981897982156300482) (lf 57731273482279)) (node (node (lf 2885984291) (lf 3375433) (lf 2885984291) (lf 2885984291)) (node (lf 105015911211163) (lf 116561118134336) (lf 105015911211163) (lf 105015911211163)) (lf 14295916739) (lf 59930565173291))) (node (node (node (lf 1679493) (lf 9372026984762366017710) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 3473791) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 122610245066907)) (node (node (lf 117110136316053) (lf 8523735135) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849705) (lf 14362402902) (lf 132503030849705) (lf 132503030849705)) (lf 127007486173379) (lf 6510223393)) (node (node (lf 1946378261) (lf 3244315) (lf 1946378261) (lf 1946378261)) (node (lf 35737953542169) (lf 128653061865496) (lf 35737953542169) (lf 35737953542169)) (lf 14027432133) (lf 131407143526599)) (node (node (lf 55528088969251) (lf 3473749) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738221977629) (lf 126457259802696) (lf 35738221977629) (lf 35738221977629)) (lf 121510599237843) (lf 1071986469458690250)))) (node (node (node (node (lf 1597573) (lf 130307900350669) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 3424613) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7084401006900703232156) (lf 128657222615126) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1540282755446259734)) (node (node (lf 927837191354318982) (lf 1007715) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 12885991488) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14161633475) (lf 68725987057693)) (node (node (lf 7895918115861830975622) (lf 3162371) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 10201735192) (lf 1466531) (lf 1466531)) (lf 114912455614601) (lf 15772442787)) (node (node (lf 10805829787) (lf 3178801) (lf 10805829787) (lf 10805829787)) (node (lf 106115288703129) (lf 102266661453876) (lf 106115288703129) (lf 106115288703129)) (lf 16040714443) (lf 136904835916005))) (node (node (node (lf 1613957) (lf 9298240007367613317292) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 3162479) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200686117051) (lf 1966176) (lf 140200686117051) (lf 140200686117051)) (lf 136903762043093)) (node (node (lf 3422740499) (lf 16712007864) (lf 3422740499) (lf 3422740499)) (node (lf 8707709976289488486564) (lf 15704563818) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377182403) (lf 53332690034775)) (node (node (lf 119307817394325) (lf 3211529) (lf 119307817394325) (lf 119307817394325)) (node (lf 101716973740197) (lf 14630920282) (lf 101716973740197) (lf 101716973740197)) (lf 58829979607107) (lf 130307497681093)) (node (node (lf 53328528777241) (lf 3408193) (lf 53328528777241) (lf 53328528777241)) (node (lf 67623924883483) (lf 116560715481146) (lf 67623924883483) (lf 67623924883483)) (lf 1728595) (lf 136905372803241))) (node (node (node (lf 237585) (lf 132507192058063) (lf 237585) (lf 237585)) (node (lf 128104447402149) (lf 3506553) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592305) (lf 136355146301546) (lf 4362592305) (lf 4362592305)) (lf 51133398278171)) (node (node (lf 29139004497941) (lf 8389501021) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 11275395112) (lf 12819226791) (lf 12819226791)) (lf 56630687883331) (lf 140202699579599)) (node (node (lf 120407194837147) (lf 3162391) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416508055) (lf 17046839422) (lf 12416508055) (lf 12416508055)) (lf 1679437) (lf 13208364209916567371846)) (node (node (lf 11208532131) (lf 3539273) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844155546) (lf 125357211287616) (lf 855787295844155546) (lf 855787295844155546)) (lf 14430134419) (lf 109412288176133265261609034))) (node (node (node (lf 918828892453732484) (lf 9372022478413690945710) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831894059) (lf 1105925) (lf 58827831894059) (lf 58827831894059)) (lf 869299194036617376) (lf 999920078253867162)) (node (node (lf 7822230218758660702340) (lf 17114710206) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607917) (lf 1106016) (lf 132504104607917) (lf 132504104607917)) (lf 8486430125394151096454) (lf 7181475939)) (node (node (lf 14832345243) (lf 3391779) (lf 14832345243) (lf 14832345243)) (node (lf 66524279119897) (lf 139648178307096) (lf 66524279119897) (lf 66524279119897)) (lf 15906480325) (lf 1071984270166999206)) (node (node (lf 55528894308389) (lf 3408215) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187765) (lf 138551887888456) (lf 106115557187765) (lf 106115557187765)) (lf 121510330785941) (lf 1071985919098699946)))) (node (node (node (node (lf 1335443) (lf 139104396091621) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 3359079) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298010295745849426076) (lf 139652339056726) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 119311441748119)) (node (node (lf 401425) (lf 811059) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 14228168788) (lf 7315365933) (lf 7315365933)) (lf 46734143692867) (lf 139103053766869)) (node (node (lf 10330428896601853558792) (lf 3227907) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1482805) (lf 12080783412) (lf 1482805) (lf 1482805)) (lf 128107132035269) (lf 59930162520101)) (node (node (lf 10671579287) (lf 3391797) (lf 10671579287) (lf 10671579287)) (node (lf 136901614280857) (lf 117659824472116) (lf 136901614280857) (lf 136901614280857)) (lf 8781650092566125297862) (lf 132506789404873))) (node (node (node (lf 319495) (lf 61030076833839) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 3359091) (lf 1384489) (lf 1384489)) (node (lf 140200686117039) (lf 126459138850916) (lf 140200686117039) (lf 140200686117039)) (lf 136903762043033)) (node (node (lf 12013707411) (lf 8523849851) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 16644087928) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 53332690001999)) (node (node (lf 7969714099905612644488) (lf 3260685) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916265447573) (lf 15302008932) (lf 103916265447573) (lf 103916265447573)) (lf 129206509478091) (lf 128108474179749)) (node (node (lf 106113677910173) (lf 3178821) (lf 106113677910173) (lf 106113677910173)) (node (lf 94905178124557991190806554) (lf 125356808634426) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 5704933395) (lf 9150666052579048063144))) (node (node (node (lf 368645) (lf 140203773485287) (lf 368645) (lf 368645)) (node (lf 101716705222821) (lf 3391869) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362477601) (lf 16913399932) (lf 4362477601) (lf 4362477601)) (lf 104576584825608357357895706)) (node (node (lf 83417800140907063963435012) (lf 139104127525053) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 12483354682) (lf 1450033) (lf 1450033)) (lf 98531217821735768159698950) (lf 1144036915530088606)) (node (node (lf 120407194820755) (lf 3375385) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819161239) (lf 105563317338136) (lf 12819161239) (lf 12819161239)) (lf 5436448837) (lf 13208364209916567142438)) (node (node (lf 11476983971) (lf 3260747) (lf 11476983971) (lf 11476983971)) (node (lf 35738222026805) (lf 136352327729216) (lf 35738222026805) (lf 35738222026805)) (lf 1744981) (lf 131407546245323))) (node (node (node (lf 647199) (lf 132507192074449) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 1187845) (lf 102816082665643) (lf 102816082665643)) (lf 5033730115) (lf 1810525)) (node (node (lf 47830433718291) (lf 140203706269886) (lf 47830433718291) (lf 47830433718291)) (node (lf 8855301943827497320592) (lf 15436144742) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1646665) (lf 6913024067)) (node (node (lf 12684861589) (lf 3211559) (lf 12684861589) (lf 12684861589)) (node (lf 66524279021593) (lf 109962437656616) (lf 66524279021593) (lf 66524279021593)) (lf 5436465227) (lf 1908841)) (node (node (lf 99517145063587) (lf 3539287) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665325) (lf 14227865684) (lf 103916399665325) (lf 103916399665325)) (lf 121510330671253) (lf 59930565189677)))) (node (node (node (node (lf 1089541) (lf 139104396091565) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 3506535) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738356244511) (lf 128657491050586) (lf 35738356244511) (lf 35738356244511)) (lf 122609976631447)) (node (node (lf 1450129) (lf 1859763) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 14630821978) (lf 12684992683) (lf 12684992683)) (lf 55530505183301) (lf 139103053717709)) (node (node (lf 84122774184073) (lf 3326211) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638464533) (lf 12886089792) (lf 31339638464533) (lf 31339638464533)) (lf 7969930299079227113608) (lf 13134568226422340206660)) (node (node (lf 14966579351) (lf 3522869) (lf 14966579351) (lf 14966579351)) (node (lf 136901614182553) (lf 126455917625396) (lf 136901614182553) (lf 136901614182553)) (lf 12396576851988690042896) (lf 128108608430249))) (node (node (node (lf 1368199) (lf 69826438291503) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 3506547) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 17114325179) (lf 138553766936676) (lf 17114325179) (lf 17114325179)) (lf 136903761928345)) (node (node (lf 14161207443) (lf 8523833451) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 17046741118) (lf 7449600047) (lf 7449600047)) (lf 8412670172895966150788) (lf 69825364451415)) (node (node (lf 7969822190145161560200) (lf 3211535) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 828761849185206420) (lf 15704662122) (lf 828761849185206420) (lf 828761849185206420)) (lf 120410416439491) (lf 1044961022799544484)) (node (node (lf 864779649745649808) (lf 3211591) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 103916399648923) (lf 136351925076026) (lf 103916399648923) (lf 103916399648923)) (lf 6107586627) (lf 9150666052578913616040))) (node (node (node (lf 1417361) (lf 140203773485231) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 3359103) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691421857) (lf 139654889193596) (lf 106115691421857) (lf 106115691421857)) (lf 122610379350219)) (node (node (lf 117108525670547) (lf 139104060407996) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215908654132681342992) (lf 13422878792) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 118211393167559) (lf 6510338081)) (node (node (lf 981871590655615122) (lf 3490073) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954029718) (lf 119856968712216) (lf 104465954029718) (lf 104465954029718)) (lf 14027432139) (lf 128108608643239)) (node (node (lf 15235113123) (lf 3342673) (lf 15235113123) (lf 15235113123)) (node (lf 68723570860085) (lf 117661166649416) (lf 68723570860085) (lf 68723570860085)) (lf 1531274456545771540) (lf 131407411962059))) (node (node (node (lf 1433745) (lf 132507057660081) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 10201636888) (lf 129205167038635) (lf 129205167038635)) (lf 6644392003) (lf 51133398294605)) (node (node (lf 10268893331) (lf 8523817057) (lf 10268893331) (lf 10268893331)) (node (lf 3557187603) (lf 1966215) (lf 3557187603) (lf 3557187603)) (lf 12101424440460528091144) (lf 15504023779)) (node (node (lf 1302559) (lf 3408169) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 11275075624) (lf 16711622837) (lf 16711622837)) (lf 7449731143) (lf 66527500755017)) (node (node (lf 125906229436579) (lf 3490139) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021021) (lf 16107864148) (lf 139100906021021) (lf 139100906021021)) (lf 990909030104334484) (lf 68726792429613))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132507057873101) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 3514795) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472861) (lf 14362083414) (lf 139101174472861) (lf 139101174472861)) (lf 12617996332616565440534)) (node (node (lf 1433759) (lf 1085498367919390896) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 12482723845) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 53332555767885)) (node (node (lf 10671546515) (lf 8389402689) (lf 10671546515) (lf 10671546515)) (node (lf 12148170915) (lf 17046683655) (lf 12148170915) (lf 12148170915)) (lf 119310502125765) (lf 15504007363)) (node (node (lf 4228112407) (lf 3195179) (lf 4228112407) (lf 4228112407)) (node (lf 16711622825) (lf 136350717116456) (lf 16711622825) (lf 16711622825)) (lf 16040730831) (lf 57731139051561))) (node (node (node (lf 1122437) (lf 8855504637150434525356) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 3457387) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575611) (lf 15301640288) (lf 12953575611) (lf 12953575611)) (lf 999917878962077846)) (node (node (lf 3422724115) (lf 206716307046456) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 15435874309) (lf 12684992677) (lf 12684992677)) (lf 117111478853827) (lf 1135028616763637916)) (node (node (lf 101715094462601) (lf 3514795) (lf 101715094462601) (lf 101715094462601)) (node (lf 11363464594523139899412) (lf 14362001425) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1663051) (lf 130307766132963)) (node (node (lf 53328528793625) (lf 3178813) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064422427) (lf 139650057355316) (lf 33539064422427) (lf 33539064422427)) (lf 132505178579145) (lf 136904835899561))) (node (node (node (lf 6198790635083801870468) (lf 132507192090831) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678565896) (lf 3424633) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9371810785588751483038) (lf 138553901154406) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1117012018828214424)) (node (node (lf 29138736029715) (lf 8255135803) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 10200743943) (lf 11745452199) (lf 11745452199)) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 10404224882845128286226) (lf 3490067) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416606359) (lf 16912449553) (lf 12416606359) (lf 12416606359)) (lf 1053955576194228418) (lf 61029942616135)) (node (node (lf 2886000675) (lf 3408201) (lf 2886000675) (lf 2886000675)) (node (lf 102816351084699) (lf 117660629778496) (lf 102816351084699) (lf 102816351084699)) (lf 14295916691) (lf 59930564976683))) (node (node (node (lf 1417373) (lf 8855513644349823500462) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 3506559) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 869299194305118384) (lf 122610245001371)) (node (node (lf 117110136348821) (lf 14093884496544365527102) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607919) (lf 14630469639) (lf 132504104607919) (lf 132504104607919)) (lf 127008023044291) (lf 12986944728738600452128)) (node (node (lf 10805813403) (lf 3277083) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023605) (lf 16107372568) (lf 66524816023605) (lf 66524816023605)) (lf 14832771277) (lf 131407143526567)) (node (node (lf 55528894275619) (lf 3490133) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723839311925) (lf 128656283091016) (lf 68723839311925) (lf 68723839311925)) (lf 119311307530437) (lf 1071986469458690218)))) (node (node (node (node (lf 1204359) (lf 130307900350637) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 3457381) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808194401697964) (lf 16107880534) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 12617996332616565440534)) (node (node (lf 1187857) (lf 1007699) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 13422362629) (lf 1417261) (lf 1417261)) (lf 15235375299) (lf 68725718556749)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 11274616849) (lf 1466515) (lf 1466515)) (lf 128107668906183) (lf 8634112179769926238370)) (node (node (lf 10805829783) (lf 3211569) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184565) (lf 105565196386356) (lf 136902151184565) (lf 136902151184565)) (lf 14966972615) (lf 128108608659657))) (node (node (node (lf 1105927) (lf 1957999) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 3285391) (lf 15503515811) (lf 15503515811)) (node (lf 12953575599) (lf 16643981408) (lf 12953575599) (lf 12953575599)) (lf 119311441764505)) (node (node (lf 82814444134824463330082835) (lf 16711876792) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 1966085) (lf 1433647) (lf 1433647)) (lf 117111747322053) (lf 53332690034767)) (node (node (lf 101715094446217) (lf 3178765) (lf 101715094446217) (lf 101715094446217)) (node (lf 103915996995733) (lf 786449) (lf 103915996995733) (lf 103915996995733)) (lf 12175256455500821782594) (lf 125909316706469)) (node (node (lf 53330676293657) (lf 3473729) (lf 53330676293657) (lf 53330676293657)) (node (lf 94905178124558541550665770) (lf 117660227125306) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5839167571) (lf 132506789159081))) (node (node (node (lf 368657) (lf 132507192058031) (lf 368657) (lf 368657)) (node (lf 128104984289447) (lf 3187075) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362592289) (lf 138554169589866) (lf 4362592289) (lf 4362592289)) (lf 51133398212635)) (node (node (lf 46731190542357) (lf 8389500989) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 12080021511) (lf 16040452263) (lf 16040452263)) (lf 56630687948871) (lf 140202699579551)) (node (node (lf 102814874558611) (lf 3211543) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819259559) (lf 92369177608216) (lf 12819259559) (lf 12819259559)) (lf 5436448843) (lf 13208364209916567371814)) (node (node (lf 11476967587) (lf 3162443) (lf 11476967587) (lf 11476967587)) (node (lf 846779546229620890) (lf 126456722931776) (lf 846779546229620890) (lf 846779546229620890)) (lf 14698569923) (lf 109412288176133265261609002))) (node (node (node (lf 253969) (lf 132507192107241) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 1089543) (lf 58827831861283) (lf 58827831861283)) (lf 869298094524989600) (lf 999920078253801626)) (node (node (lf 7822230220957683957892) (lf 17114579134) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607913) (lf 15301640199) (lf 132504104607913) (lf 132504104607913)) (lf 8486466154191170060422) (lf 6778806339)) (node (node (lf 10805813397) (lf 3522851) (lf 10805813397) (lf 10805813397)) (node (lf 35737953443865) (lf 98967321215016) (lf 35737953443865) (lf 35737953443865)) (lf 15906611405) (lf 1044962122311188646)) (node (node (lf 55528894341157) (lf 3424599) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187757) (lf 139651399532616) (lf 106115557187757) (lf 106115557187757)) (lf 121510599237829) (lf 1941613)))) (node (node (node (node (lf 1597587) (lf 132507057823949) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 3408231) (lf 56628003282983) (lf 56628003282983)) (node (lf 9298023808193998979228) (lf 14630518874) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 122610110881991)) (node (node (lf 663569) (lf 679987) (lf 663569) (lf 663569)) (node (lf 90673421238059478307651620) (lf 14362001413) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55530236715075) (lf 121510733455517)) (node (node (lf 10330428900450345598984) (lf 3252619) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339638579237) (lf 12482723857) (lf 31339638579237) (lf 31339638579237)) (lf 128107668906181) (lf 59930430971973)) (node (node (lf 12819095707) (lf 3424565) (lf 12819095707) (lf 12819095707)) (node (lf 106115288604825) (lf 119858847760436) (lf 106115288604825) (lf 106115288604825)) (lf 1712209) (lf 132506789404841))) (node (node (node (lf 581639) (lf 69826438324303) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 3391859) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200686117023) (lf 128658162139236) (lf 140200686117023) (lf 140200686117023)) (lf 136903762026697)) (node (node (lf 14161191059) (lf 8389615723) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 16912449541) (lf 4228243499) (lf 4228243499)) (lf 7822338331541218279556) (lf 69825498701911)) (node (node (lf 7969822190145161576596) (lf 3293453) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996881045) (lf 15435874321) (lf 103915996881045) (lf 103915996881045)) (lf 120410282221763) (lf 130307497435301)) (node (node (lf 106113677910169) (lf 3195205) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559979) (lf 126456320278586) (lf 105016045559979) (lf 105016045559979)) (lf 6107619411) (lf 8855486620552901755048))) (node (node (node (lf 630789) (lf 131407411994831) (lf 630789) (lf 630789)) (node (lf 128104984289445) (lf 3416479) (lf 128104984289445) (lf 128104984289445)) (node (lf 96716463925156082222497824) (lf 17047617662) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 104576584816600607743361050)) (node (node (lf 99516071190675) (lf 16980476124) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622121) (lf 12885426183) (lf 35737416622121) (lf 35737416622121)) (lf 113812943986883) (lf 1144036915530023070)) (node (node (lf 120409073901723) (lf 3408153) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465954128038) (lf 109961363914776) (lf 104465954128038) (lf 104465954128038)) (lf 6241787981) (lf 13208364209366475784230)) (node (node (lf 12013854883) (lf 3342667) (lf 12013854883) (lf 12013854883)) (node (lf 68723839311931) (lf 138551351017536) (lf 68723839311931) (lf 68723839311931)) (lf 51132995625029) (lf 131407546245291))) (node (node (node (lf 647215) (lf 132507192074417) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 1089553) (lf 129204361732267) (lf 129204361732267)) (lf 5570601027) (lf 53332555817045)) (node (node (lf 47830836387863) (lf 8523849849) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466419) (lf 15704342535) (lf 1466419) (lf 1466419)) (lf 44535120453701) (lf 6913024035)) (node (node (lf 14832345237) (lf 3227943) (lf 14832345237) (lf 14832345237)) (node (lf 12953526453) (lf 116559507521576) (lf 12953526453) (lf 12953526453)) (lf 5436465223) (lf 66527500755045)) (node (node (lf 125905424130211) (lf 3359067) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399665309) (lf 125358553464916) (lf 103916399665309) (lf 103916399665309)) (lf 990910679573217476) (lf 68726792478797)))) (node (node (node (node (lf 73733) (lf 139104127590605) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 3539303) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823350956091) (lf 16107913306) (lf 69823350956091) (lf 69823350956091)) (lf 122609976533143)) (node (node (lf 1712273) (lf 1728691) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 786437) (lf 15906218155) (lf 15906218155)) (lf 55531042054213) (lf 139103053717661)) (node (node (lf 101715094462613) (lf 3350935) (lf 101715094462613) (lf 101715094462613)) (node (lf 93089501971846011145191444) (lf 13422362641) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8560226109437932765320) (lf 13134568226422340206628)) (node (node (lf 14966841503) (lf 3359035) (lf 14966841503) (lf 14966841503)) (node (lf 9150449853405299277976) (lf 128654940913716) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 12396644407632502292496) (lf 136905372803301))) (node (node (node (lf 1630343) (lf 13503584176538449985582) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 3539315) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200551866543) (lf 139653278580836) (lf 140200551866543) (lf 140200551866543)) (lf 1117012018962530504)) (node (node (lf 12013756563) (lf 8523833435) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 139271) (lf 11879702699) (lf 11879702699)) (lf 8412670172896167501956) (lf 52232909938719)) (node (node (lf 1269787) (lf 3244303) (lf 1269787) (lf 1269787)) (node (lf 846776247694688404) (lf 1966097) (lf 846776247694688404) (lf 846776247694688404)) (lf 129206509461699) (lf 1062975421309026468)) (node (node (lf 864779649745617040) (lf 3227975) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 103916399583387) (lf 138550948364346) (lf 103916399583387) (lf 103916399583387)) (lf 6107586579) (lf 1925227))) (node (node (node (lf 1679505) (lf 140203773452495) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 3383707) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389105) (lf 122610379350171)) (node (node (lf 117110136283283) (lf 139104060407996) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318524526761) (lf 14227767303) (lf 97318524526761) (lf 97318524526761)) (lf 127007486189767) (lf 6510321745)) (node (node (lf 981886983818403986) (lf 3522841) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104465551376534) (lf 10201333784) (lf 104465551376534) (lf 104465551376534)) (lf 13758980293) (lf 131407277777095)) (node (node (lf 8338730055520019054755) (lf 3375445) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860077) (lf 119860189937736) (lf 68723570860077) (lf 68723570860077)) (lf 1531270608053633044) (lf 131407411962027))) (node (node (node (lf 1695889) (lf 132506789224625) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 11274616837) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 68725718605909)) (node (node (lf 118207768879251) (lf 8523817025) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840803) (lf 16643981319) (lf 3959840803) (lf 3959840803)) (lf 12101532526851584983048) (lf 15772459235)) (node (node (lf 2214846487) (lf 3457321) (lf 2214846487) (lf 2214846487)) (node (lf 12953526441) (lf 125355600674856) (lf 12953526441) (lf 12953526441)) (lf 7449862223) (lf 66527500754985)) (node (node (lf 99517413531813) (lf 3318163) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557138605) (lf 136353669906516) (lf 106115557138605) (lf 106115557138605)) (lf 990910679573102740) (lf 13429720636300764741676))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34762e0862b0c49346e4e48d19924a292c4534d179256290c4534d1595461bf43c7876e9a271e54688c84b1111343e487898d05b933f6012801f19f93436201846e9a170ad44b08d09921e33fa683c30306fa0d6a682c1af153d340e3c988aa9a03100c46c4cff931a0154539845505b933f627f85770a05262627087990c621dbc44d862484e3015402980030002051c1388967145e262267dc2f907ba0c8267cc99319ef297c50a4cf58ad601b2679c49f0e4133c6375871e99df12d42f9833f080233b61ff806c99d7230c2d8889899a315846684ce98b8218b43114ce78e7a1cec2b6881900d9339639e873b0ada12da66ac59119a9338e43085910119338614287ec99bf088c3cd876e99bb210c3f64cdb8dda1fc43e64cd994be288266ac2d10119333e384801a990b1bb43e9414b829630ac45b8c31190a236c66a8ccf190a052c61588bd186622dc61888c3182e2cc45768aa107fa0fec0368cd90cde14cc66588f499b3052c6158cd5199e22f461983b911e1335e13f83d099ab052c61588bd18662cc44618c17199e2bb465d8cd3887e23b2667c14b185622f46198ccf15da2cc44618c171976214c6164ccf990a052c61588bd186622dc61888c3182e2cc45768ccf1996163433783b911b533462b188d6999f052c61588bd11de30ca666c2750799332e220843f0119332614f88d8998f176c2608493092132160a58c2b116e30c44618c170d322cc4550869b00da0fec64288d8998b1c0c4504cc390a223aa65fca0b197b295c5224ca596be03445cc4c939466286a639cc73000d237606285dc82972cc40a58c9304fa2a846528c31197a0ff4036856111b932f60a58c930fb632f4652cc9302960a0c142827d16622bb455088b5117230cc60b85430a8214ec29c801b011a01b46528159062611040bc83ca994b324c0a58283050a2cc45768aa1116a22e46198c170a8632ec00d8c9d82b219b246ec14b19261f843ed8283194a30c446e83b7193a23b46194ca596622bb445a88b91866305c65d88ea9927052c1428aed1542324c44d8539182e22e46188ca5197d33064928a0e997307b45be4caf893e176a654c6090bba329e65789ea994b2a84576814b050a324c29c8ca49927052c141827d16622bb45508c93194e30cc45a88bf1862305c0ab815902a202346458c8100da1f9434c85930cd1329e649814b078a32e2649cc930ce6305c45c8c31194e32a46498673182e22e465ec8d91861329660b88bf194a30ca649cca902960a0c142827d1926305c45c8c31197a1f5c65fcca70fc91f5e3eb88d8997b1f6446c4c9396622bb45508671197630cc45a8c3119261a6c0364cbb8d961b240464ca9995230cc0a583b7197332d46164cb78e0a228265ac84511d932ce49089e10bb932c62ed8caf9256277a643c00703de321a654c14b077e0a1413e8b3115da2a8445a88bf1862305c1fe806d19271a6433885398ba2173c00d414b96622a840a58539113622741e78c93195230cc45a88bf1862305c1fe83fb0ce232b634c806c9953324c0a58539113a0f3c1e8889b16622bb45508441087e326404687e9195630c445c8c170d9219ca649c14b0a7222741e783d116622bb45508c9d1866110421f808d0a6a1504654453982962cc45768aa1192630cc6578c990fda14e41e783cd06220c4c656801a8a732bb45988c93186632bc64c87ed0fce052c5508cab0a7230c445c8c170a82023421f8c9f07a132be6498c3302962cc45768aa108820f341e8889f06220c4c00d85390fd632ac61888b9182e1b2c3394cab87fa320229ccb311542150c29c8ca9982e22e461883fd07f601b2649c14b16622bb455088b5117e30c460b8c930a8632741e78c9f86220c4c00d4c9d916a30c41fe8c9e99271fac64083fd0d360f3c44f867082972cc45768aa1029605ac649815702b2322c6508c99186622d464f8c3119023272650c7e70fda0aac2b1806c9927052c0b58b311542305c65088b91925052e5988aa1029605640a78c17117230c464dcc8111b1052e5988aed1542322c0a5815702a2326c00d8311079232a43f387ed19021504618808d116a32aa0a5c14b02ba05b460b88b91862237c653c8051859052e60b88b9186222fc6198aa115da322c598814b1902329a64dcb3115da2a840ab8151191a150c64087ed186222d464d4cad96622bb42a1853f182e023445f8cab887e30ca654c19716622bb455082d1011a216c2c68c33193a22d445f8c31182e05446404ca1982e22e46188c9d16622a840b583fb00da15846504ca78fce32964228c2c994707840ef4ca1982e22e446b8c30993f2cc455088b5117e30c460b83fb0a7601b264ecb3115da2a843f587e90e161c3400d815902a6305c45f8c9b9866326642e885b0119325e49e8c9580b224c64898930992732046184c91921e032c647c90d000d323638585430fd5322e385870d003532260038c8780b22434527892e990b207461649cf939e293c4ec4c83942a1d32640c813102201b263fc5410d9219a263ec30507da0f2a63dc89d18c531e6270862098ef127c5f04c758a7a1242639c0791222294449e4c71927a01e2637c92314b131b651a8a5f148531ae24284810fc931a62e585cd0035319e111876e98cb04143124c6384521dba630c15b001201b262fc029016605a40ad807b00d9) (q (ReplayFast.packedGroup 6 0x1de0798181022208e415c84530eea29fc108818101e6014c53980230042000c0008a6b1ace2a0c19289931256267c4f58a21146a297403b821b154e25cc4ba890f122625ac4b18147029216dc69186bb0d5a34940d982b507aa0eba03bc18114ea29b402b8053000a000c0008a6b0e8a1d2444c8aaf0b6e180c54d814911ce258c4b38abb1226246c4ba89d5043201dc15782b50a5e32ec3e988eb108a2aaa229c60114fe08440d1813f021e29d453680230042114c55983871a0e0d6c1ae8a8305ee227c1858d3d08322a1c4bb8329132a24844e38d6b154e115446088c5118e2aec5558a9b088632ec6bbc5430ce535ae69e8025003e1e6c63d84c109b635a627f8a8e92ef29d400e83d307ba0f5455b8a8b115e22b446c88db08de1ec42b782e900da1a7c320445580a629cc0118021000600045358329132624ac4cf89eb075e0ad410c897512ee244c48b8963127e0524698807888a729fc1088455114e2914490899505ee008c0108d6706b62a0c1bf845292f320f403c46e39252267222acd691ace2a0a15cc23914fe0844088818101e6014c001800114d635ac3ba80fb129e254c6b3891312362a0c4b18979028e052410c821b05f2231c15c82b50dc62acc6a389931256267c22a4d7587320bbc1324d73909623aa6b8c6cf10a602326a6c81511151b8e3ba821114ea00940118021003a1ddc5578aa31a0a2a2c1778a9f1a9a2a0c192899b124e279c48186e3156e178c40a8a9311ae2364445869f0ace35be202806c9adb23fc55d4d6b847229fc1088111030203cc0298003000229ac07d894f12a6244c48d896312f2051c0a48219118e0ae415a8d6715060be46b48ab31a8e264c495899f075e0f545458d65089535a60118021114e291452b89950649359e181837906b535963d68aae9ac7177c6b0c92713cd357e2ef8d5d941e28cc4f24d5b864a35664f38d57940e266a6aaca5713c1354e1c988b09aa333044cc4d4f902a23626a6c38b0406097a6a5ca5f14b93526375802500461c8465fccbf114d350636286289a7f1bac390423981e608e43ba8d3f1566112c6828a8a9a7f1dd41088a7514da1dfc3c28789155e2a9c5518a8f0dfa1dbc3b684db09be212c427808d157634f41af843111fe2a2a69eca6d003a34be187830d00353496539800314d601e410e893f1a1729044bb4455875e0f54545844b870622b2138c77f1a162a9a11cc239042204440c080f30046008400f827108aa2acc6838a830896091c4be8921132a3494543830b06b60e0c229ca8b08a60ca2692cd071a1f351c5414d0985f20c92225c21100a629cc001800114d60ac46848d0f043a112c03c893d1226258c68cc147118e0522684c2111a7e0ac46838a8300a629cc001800114d6343c10e844b00f224f44898963028e0be46938d2f075e1146495899e8897341c54185731a122a2c22889c1150e0be42258d2f111a223c49589eb142a15fa4e0c30b13820d7a225c5731a122a2c228844b1a0e2a0c17c8d2f14be34f2687c053000225d44898963028e05244638d409a1329d4536838306ba10c4217808c88ab0444011801f08aa34624e0ca7514da10ec21c808c88ab0ac41388111030229cc535845500f2342449d44559382115468b82b1030201540298a73000227ac69881491a1e25824e0c2b11a4909c611c82110222060407980530046007c0008a6b01f625344a78953121e244c48d896312f227040a38149118e09c45598d071506351c4ca892112fa35041234d4785f2351601180210649350e1c188ae9a8308446838a8305f2349c697892b1a7a34fe20c844b06ba0e0c5454d2785aa068c6934d3d85aa068c4cf83af1a4f0f4c2288a8b070611ba67fca8f09c23472138c023003e09c410b8cff1a33091c68acd1912fd1356259852484e32a5c10880250046007c002800314d62a9c10e827100ee0ac454784d5048e13fc1d48980930f0e3c1928a82875b1e3445543ab89fe0ea649389ca863f202c46c4271804a008c010898709c2291468e89211526278450585df11261c8468a4239842204440c080f30046008415a827107560e9c1d682390752349c3ba87450f021dfc3a58a8f1566341c541831f132624ac4f58a351a722a5c69e8603113134f630285af152634ee31b88aa9a7318c44554d27830209c41d383ab022203cc6934d3788662aea2bfc4cf0c0a15fc3a643a98472060415a8271075a0e9c1d583a904220444079805314e6008c0108003000229ac553821d12ea25dc4bc8913122e246c4b1893f12a6052403c80fb0d7616dc69387751a6e2acc6838a83063e264c49589eb146a348a69bc7750f0a2abc55186fd0eda1dbc417884b09822aec696c6051a57239c4f78a4914c5349e0118021003e091c4be897f124224944ca8a4b1a5934861c788ac9a171dd43c2878915462a3c37e89bf89c21dba4c4ca41137d261e4c48d2a8473060415a8271075a0e9c1d58211022203cc02a805314e6000c0008a6b0472342c0a48d21152e16dc6938d2f125627ac51a8d3100f224f4489898704e634d637988989a672a3c26584fe9a6316dc35d84cf0c0934be01180211326290c696c31f1506341c695c8a7156534a61bb8d0c9a4f0ad4692c00314d6087468489729a471814260876f0dd22262690c2b5000229ac30080fb1a12253268fc5b10bbd) (ReplayFast.packedGroup 6 0x24ac490892713ee2974500899b000a2aec2198d7b06b20d7454182f706d20c9c4568a7f07a6093c233400580ae29cc0028a6b0d621944373857500f214c441c88e69b7b0b340464dbb86c20dbc4d3cd6514fd25860128021003e04644ab8921132a27846a38a831a3e18b454f8a930cee178a02ac05500a600040a38961121e269c1f54d878046007c3ba87b11b0d36e61c788ae9b6f295c4ca4db58efa229a4c3c0230042261c4574d659aca22b26d9ca57141536c640e806c92bb281c4ae4daf8f5622aa6d6c8ab0f562aba6d5c8310ead36a652789609b4f19d41e988da9b4b1724362866c9b2f242454f42b3860a0f2a088caa70f262aba03bca7514da23b447786cf0d9a0aca001c13f01e6044400180771a0a2a2c6cb8d9d9b3a10cc2138da3957636864608a869b3b29d45368d9d156e22e445d88b515362a1c55d830b07a223bc1af82c71975367653a8a6d1a7a2a1c46088c5118e2aec5558a9b11da23bc42e8cba9a33014c0008d189b2f2a2c0d18a9f1b2e10cc217842715762a1c47e8ab31b3a23e455b4d9f804a008c00f8d85115a22bc54987750c6e090c5478a7f09fe132c4ea8aa69b3b0e0c0118021115a366454182f9064a1dd4011801f132a24844be82431b37359453f4d99870622b453a801d08060c0c683833908de073412682a105e61e7c1044d979516008c010801f1b2e2acc1c18d7b06b20d7454182f7064a2654490897d08da22b416a8d8d849e36326cbca9f1516365c4818ab69b2f04fc6c88a831b2a0bdc17c8a8707e60f2a6caca7514da008c0108325132624ac51a88fd15762abc47688ef108a212c4298cbb15562a9c54d86f30b6e22626c9c8f715753646201837708d1363e45d88b5150e10f455d4d8d847a29fa6c5c3f90795362618583589b0f090c53f4d85804a00846bf4d8389fe29fc2658229154d360625a806c9aff16bc2ef4d7d8bbe2a4a6bdc30306fa0d626bcc92512fd35b644c8d6b9326297c51a42b3811a214c557407780ee2a5c0d1813f01e629d45368a9f035e2a2c1598d691576230445f88bd150e2a6c555842b0852172404686c30a8219ca6b4ca7514da10b421a8437150e023446286cd1556326447542b385662aec46088b5150e2adc69ec3f318d30c2c1e542b385662a6c46388b911862a1c55b8aab07e60f343eb88ec88a72084036407780ee106454b8111030203cc02980250046008400f800114d6114c6828a8b01f60e0c15a894f06b22a0c48982f7113e34f41928963132a266c0a48921124e271c4f38a21152618b445886250eea130426c8d6893ab1e6c3a2c3991159114e03b84190302014c539800114d62acc2298aa7089e03ec4a6890f12d606cc3a28aaf0c07212c47644539566106400181110346113c545845314fe0dfc30149798d3a235a159ca7514da1724362866d0ce618a40d088f5090e15842c48c990a8d09c652b8a5480ef2a5c1388ab3000604440c080f300a6000453580fb129a253c4a8890f1226245c4b5898d12c624fc0a3814900aa014c53980230042007c4bc8a7f13aa2a9c6828a8b036601dc55d86b118d22a0c17c832513262654495892114ba25f4473823d05660b72634c077157629d45368a730046007c00e8a6b1a0e0ad4118822f086231a4046857309d201e4312862d152628844ef89e11256248452e897d11ce0acc11e4077870610cc1ac835d113e08c403b49d594fe043c02a8a730046008400f874313aa2aec54f81af0d622a2c69b8a8305f20c944c989951256248452e897d11ce08f441e82dc9a6f0e0c536801d0606341c15a82cd046600540e68339067a10040758d238c5a22ba68fc37d115d27560d18a6d153e06bc545838308660d641ae846d061a0b041194979870e25e455382290f360d6c69e84e718f525e60298a730046008453589d51576341454581b30d62347c54182f9064a264c4958a5d11ce20ec4bc4d1f94ea29b4539801d14d6341c15a8225044210c4634808d0ae601e441e88e714ba24ac4ef8a21152633a4316858f0c49288601280211a3d27561c381a3153e06bc545843306ba11b412788ac92ef18b42e08624923710b463e46bb9242285a138ca97000604440c080f3000229ac07d894d121e25ac35d8aa7123609c453f42b586060ddc1ac4271856a24ac52e8a6d003a0ae43ba82710f0a1e241178aaf15462a3c63486fd09c21dac314882f10961aac4738aba923708a40298a731a0a2a2c0d9837f11fa1d2e69b835c8d771aec3a4c45314fd1d1647e8aba8d77068c0298a731a0a2a2c0d9837f11fa2aec2198603955e1156177846c88a71dfc15cc023003e345412142b594ea29b401280230042007c4bd89df04861dd43bf87850f122abc5538aa3151e1bf42708d1d0ed62a4c427884d0bbe16c404685ad153608e6363862884370bbc237407794ea29b403b86cd0d9e023203bca7514da18a42748769011a10dc47940038222060407982390572114c15a80771122223c3ba8a7f0422014c0118021000600045358d6715060c944c9892b13d6115430284c10e96086c55389750ede244c3828963155623140a344558dba2a7a15aca7f042210641ae837f089e2a2a03bc0f30302044411c82b908a61dd453f807715660abe1c388ac80ef03cc11c8a7f00ee0bdc1088d6706be0d6c541837f05f22a2c543843d1ad9))) (q (q (ReplayFast.packedGroup 6 0xc944ca899b1242249c4ab897d138e279c08c8a9f035e2a2c1c18d891b3e2a1c10888c10e95068e6bd837d1b1e2adc0d183ab151636242198da2834735ec68382cd0042007c54f897f124a256c08c81a3035e3664545497f92fe27246c1400389fa03cc001836107562a2c4c38a8306d2267e53f8025004622b46e489d50eea1e9c4e38aa7154624843758a0b0e41261e07984fd00060d841d58a8b021e2a7c6bd8433157610c4217830314ea23e455b84031b320cec0b781ba92a30f741d843a3942a297c4e24003803e008407984fd0006254454583831b122a1c1d18119130e2a0c1c18d89150e0be445687750046008400f8325132626544cd892b1242249c4cf897d138e279c6cf8dcf042229fc1ae82470832349c1d8498789fa03cc00180f719fa25445458383115a1dd400f810f00460ad46838303085e08446b28a7f0486260449389cb1a650e8e011802112ae256c4908925132a25fc4e48d830745254668280250042007c08c895512ae256c4958921124a27dc4f0897f1392360c5418951130e0f4c55b88db0cea178c5498695153e2a6c687c5b70d5a194a67eccfd1a0a37b267ecded003e008408c895b124a27244bf8025004622bc4558dad070e1dd45478a7f19fa13fc121824705ae132c692498787ce254227ec0f3152e13f469b8a9f1122223c01280230042007c4c3862d1526177c4f089e71242249c4ab899b02320c940d78a8315160e3c6878d69157636246d049879122223c010801f1afa04640d78a8b130e26644cd8925124e37a44f38de5152535f6012802112ae256c490892513c237a46be44fd952e03cc27e8d3786c222b469b8a8306d2366a69bc361115a36ec545810f155e1eb43c98d3689fb2a5c00180f31bd618b454f8a9309fa10646878dc71515343e6f289e7124e266c1c18d891af6343c5434de594ea00940118021003a178c33a8689156e236c46b83d30806101c20287ef150601b4194881f0bbe26645518893124a283c3914dc7883200940118021003e06bc08c89571af62484541899513c20c9444b85de89fb2a7c3168a930c622a3c27e8a8b004a008400f8dc71bca1b942f189e11242271c28187750895379601180210cea1a2455b88db07a6100c1f98a83150e0ca417c89970762248c4d14dc7804a008400f811912ae24844f085e30cea1a2455b88db07a6100c6e344fd804a008400f81af023224044ab895b1576248449289e11392178c33b86df153613f42e486c51bc937ae6f58ded9a862a2a6f5c0f3152e37ac54980250042007c54f81af0232255c4ad8aaf124224944f089c91156178c3ba87ab0dbe140c5474deb8042007c6f4892512b6341408c4de991561dd42e086250982009400f89c909fe36b45474de788fe13b26f2c4c10c51378e1be88b09bc30fe446f4ddf82b20f426eec81700d9346620188da930724a44c1496390062212002c19f059a111a001c0f3027e000c00289631b3a2a2c68c8ddb9b2e2aca68cc13f1b3a2a2c1d588910046008400f811912ae256c4908925132a25fc4e483251b062a0a4b1c181000a34644b18913129e000453580fa80ab357c679400580060604079800500aa2aca6ecc025004634fa6eac4b30e7101566cb8a8b00aa0db46e0cdc11505364e40d888a80ab365c545813f0042007c08c8957124226546e08a831a8e254454383d300aa372c6c94dcd8806353a6c6c427079531be40d8db0822310cc15a4005800a000c0798d8d06c2044455d83ab151610cc6e68d7b06ba24ac5418a1506d222b46ea8a7e87570d84012801f06ca0dbc5418a7f1a0e08a44568aa70eea1ec45478dd509960eac50e496198de278a088c0f3000600146c683611b762a2c6e6892b142a04444b08a829baf1bac3a6411181e60c0c6838d7b085e22b46ea811114da1d0c11981cd0672100c55b88f9153d37563ba821104521ec43d38aa7151e2a8c2658dd38dd61d4a6e6c361021e27146e68a8306d2373c53f4dd19b0a2a4a6e7cdc9115937364e283031a0e35ec68f842f115a1dd46e48d33822229b4012801f003a1d0c1198015039a0ce419e840101d618dc6994dc98eea009400f89d50f6234cc5534d8d821e008c010801f0232256c492897f1392360c541895107a6372455d8dcd15160e0c219846706ba0b541088d8d1159372600f80210232256c492897f1392360c541895112ae24844ca80231b922a2c1c18d89150e0e941924d89884e36226c3c2290ed9360e0128023003e341c1be8211115a1dd46c382431b062a3a6e6c601027e0f4c6e58a8707ae0f5455b8a830606341c1be8d1f11b60844456833b0be2361c3204dcb861610f41e54dc992022a7a6e3c951150537166d9897c800b000c0c080f300a6000453580fb129e244c4b18147000a37146e1c36d06e6370c5414dc58042007c08c8957124226546a38a831b2e370e5458dc1856a10cc55d8dbf91fa2a7a6b8c6cd1a13217c47549a789c21daa1d1cd09150500160298181000229ac07d894f1226258c0a3800301e62acc0028419074635ec541895106c225861b489a692a3008c010801f02320ca448bcdb712ad015e4768d7111dd001655980530302000453580fb129e244c4b18149028e254448b893f13a22a5c00180f3004a008c010896106c236ec54588af0c5a2a7c54986770b62178c4ef89e113ce) (ReplayFast.packedGroup 6 0x29565608a75011e03240678c888d1b399438d849303e22c440f68b1503ca07ac52a8a3703c2127c24e8497164a2d041be8b3116521c4403f807b00be017402d8e6d0b5a16dc3468b2d10561a5446d85fd07f20cbc06f815b0ce2151c24788a09cdb18ec59e86ed00fa01ec5628e67067a17a406f810d06b622b445087931cd707641194e2d8f263442346cac114ea023c44785bb0b6e001c596890d121e24bc02c868d16921a5446b468d813a026c34688d3120e38b2734c1af1639399e17b83051132231458c4e658c6218b4590849f1649398e04f809d0fde222a0f8c1f1168139565288910992f325c03c41f183c207c459c809d01321e5c114826083e307c45a047518fa61f3c2a9852e83e31d0c4f081e1167a1bb404f809d013201fc03e8e550ea21fbc3f887f50fe61c6c443888b169220bc43687ad0f5e2d1446c88d703e20974108874f142a24ac52188a71cb62c542018e61963a397e4848b309cb7027404d83671ca3388458e41f187a62d1459089e11caa08d451b89950dda0d8412888a7148624ac50a874f0e9a070c26584c51652394434a862f165a2c3446181f1113225c41bc8b1492e30bdc17c8b19087a0d7c30c88ee83e32b0453a808f112e16fc003890d121e24bc4b8805903e2396606683229ca32c842658b29098219d45928e510bb616b4314812b0c8d39560f0809d01321dd43bb87790e32099c5a28b21072618dc318863d162a2c945948b0d1aff03446bf47519416078459e86ed013a026c38e84930ea22c8424f8b251caa2d1472c83611cb62c541b38b1d08da2cc42198e5d91fa2d3272dc361013a026c181833d067203945868373163a11b42018433169223dc5a64e59967a1bb40f08e55168a027404c88a7148624ac50a8e5904ba08443a7882f10622d3459888ed0866395a72cc1e11caa2d14598837f1caf242458e4e55813a02643d6838704cd1d4604f809d01321ebc44482610a3e099c417821109820d843a88a151256290c45383871689394e17c8b189a23027c04e8d109ca3127c2658b290d8a2cb459885b10cee176a727c92f00b139364258b409c97027c04e8e498eea38a2723c1ed19e53916376809f013a1fbc5a0888b10961dd43a68b389c8710b42354e418c6218f45948b0d1c7f16bc71ec0d10bb938ee3ce8375162138e63c1849f0e3938de6af871c9c6b18142ef8e33898238c6249851e991f243c6474e2f89961812716c3d308de2c72713ce27149938ae3f78e2991162d0270cc775013a3862713cd610bb9389658e8e23969a3886219846c9c3f03441914e1d914e0d842374e1b8a3e2c8270ccdeb1681385e24f8e158e3a384e6ae85da9c2322842468df90cc2235a707c26b04de194c3288141028a14b42948c889c1b354438f44118902157c25e440f8822019c2074e0b839a0d3419e4e098b8619b24bcce071ade206c4bc4e0791b6236434f8c6e9c0b1bac3768c4510863132701c37f1c0308a41324d6f880e35ba6ffc5690aca1ce26fec84f045a1db26fdc37f06ad37e666885449bef23ac477843719a935962748d649beb15ac25b4df397c218c46034df18ad612f26f7c84f111137b601d803f0c522b926f5c05d00be027c415888a9bd32fbc3c38c3e9b7f36fc61c4dc99b86207c4108dc89bcb376c3ba8dcf013a027c590888b0f0e205459a4ddb8eea00ac0168a910f021e1c5548aa51ba31bf439e4dcf9b86207440d8dc9995a01b46e3c40711b5370e46b88d9080a32b26e0c369008204626dfcbe90f0e2e126ddcdb117ca1e1c5c04db18ef21dec5ba4dad8b9219cc334862901721a6c0ad4da3831e066c2354cad8d3632b26d0c58d0b0222226cfc8510b4a22226cec43311dd366e201833a9b33137c3b54cbd997a229a6cac7950ed9363e0b9856f1b61360e17784669afb08841ad49c9946627226b4c30306793596426876a9a8f08bc1ad4d3790961db2699caab0fe22a8a693cd55148934964938a4c9a0b0a9c0364cff93ce1c8c4938a1099fb0e244574c99872a22ba53fc395115929ae6aa85e2939708441ad49c186c222b23a4c7491565261e4958a150ea51d260008a7b130e2a5c1c488ad115e1d2431d8dd0933f21144754987800229ec31a88af00020e2453d497f949227ba4adcca70c09253652f89ea8e9327944928a0f0e91247e67b8a088e932abc3ba87930f3e000e3a48aa6800303cc0018ab31b8600023a4cdd9154500060018ab301e629d453680011b7e2aec6cb8a8b1b3a10cc47788ed0332164c64c808d15560b3c46289c1150d13f610887548573080c3d1873a800300040018ab301e6247c5458dbf15762a7c21982b515062abc6ca82f711da0d641af884b06fe08443a48aa68367207407dc40911b101de265874c80a71bfc4504001952e000c5598d971516000455d843300ed0006079800315662a5c0d98d9715160db40298a730042007c0008a6b057224844ab811902fe23f407d42b9804a008c010899513c2351c1928a8705ee225c6c484270bbe0dfc1af8a9314fe084427e82b88367000c559891f151603cc6e040fb81f606cc4a2c94d149e25aa27ec77f0f1213f248fc0031bb51d2e1c5845484370e2c10d44fd99fe2a9a1d5c30507da0ce20d1c079123e2512001c0f309fa000c0d18a8307560d841b28369133e2a2a1d5c1a3150622440118021003e)) (q (ReplayFast.packedGroup 6 0x386670c8b309c4b242446d8403163938665a2832f161a04c404e809b11fa242471249ad818a26b45a481310dda18ec07286390be22d145988b1516421e0c70c8a451242282c0f8871e9c33229c47e8e5b169926b637687f1135a2c9431d8cfe935b26b467fce7f168926b6759863d16622ca45908689093e33fc75a432f81421c4419789ad1d0238645a28eab16613ade1c988ac9d6b16bc2ee4eb3966218b47328b250e461a2474f4eb180be0174388882b167a1bb404f809d1bd6221c3c9882f1d5f01dc59c4eab9692027404d8907163a2d0423788a91bd538665a48711167a1bb404e809b120a386458e871f08de282c1b08cbc9d5329144534e818e22043c1978e811d52017c02e805b14f2236446d88270be203c40758015002e02dc1848eab11413ab63bb8c6d913231b44534eab8e1e34443ca86469d53017c02e805b14f2236446d88270be203c40758015002e02dc18488a11c5a1c3a750c90116393a2e3ba87931d162ce2740c32f1d423a0446d4ea7845e1dca752c22f0edd386e04f80990eea1e1c70d4e8180be016c7404ea1967a1bb4050810f065e26b4062807f00f6017c02d8a7911b619d42f88b2501d6005c05b80b30a8e19cc36c8e97168a39943918e9f9aba178a740c5f10d4526c62a38672935b0cbc3f78b3d0fe223645a4432f821e031459e86ed013e027402d8a79065e2d1474087ef0fe22d245a08e9f066e0cd420189ad163a26c45218a451256248450a89e111fe2d3446b88870cea17c4417884b164a03ac59c85dd016e02c43a685af0b6213045948d4116593a7e740832f168a0f4c06280a1162a0db41948995124229144538e6396821dd47314e81865e2d141e980c501422cf43768e81162a0db41948999124a283c38f87750eee2ce45a08d111d2f2d34741c8fd16613a0659e86ed066e0cd44d6871f141624845228e811363100c58e8373114d26b604e80990eea1e141338b10865f043c06280a1167a1bb403f805f00b629e44d68b290c5a399459280f101d60cbc00a8017016e02cc2a389b10e46283c49289e50bbe178c2d886751d0526c6388809f013a1fbc5a0888b0f26317a4d6c3d3021e1c4404f809d00b629e44d689b10fde2d0444588d70f2617c407880eb065e005400b80b718bf1c3c45049b198be2cc2494c9291361317e08783d3018a028459e86ed18be1dd438f8a09141e24ac49289eb142a26647468b211d2e3a6674d8b389d2f1dd426587530e9a08444178831169a23ac35586050c1a225c07983271a0e2c52746c7ab1681317e02d8a7918be2c8431b80f1066a22b262fc0a1167a1bb462f871f141e24944cc8e1d11593a2e2658e4990621d3270ec3d3018a0d8419a83291629317e3c3877916822c4459c89d51a222c744808b4c935b03140508b3d0dda1c4404f809d00be01745a4882b116e1fc4598823b164a26b452c8923141a392438f49ad8be21fc445b809f013a026c02f805d11a6241c47c8679163a2d045a68b2d110e222c454846d085a23a462f8e08847716bc34489610bb9028659e80a11242255c4d68a171c3a2d1474c8e9f047525864b088d284771bb40f08e97162207b458a8b1d013e027475280c51d4e2ca411d8b0d0c7618f40908b25164216bc24f87870bbe27944928a0f0e3a1fbc6838b410422221c456882f0ec23a3211dcb1d16223a9406281e106de3a8418180f306720f4c1ac84191d160dbc08c823b08ad3a9e318863516622c8458681af00820dbc08c4ea583c235a274fce1d168a3a7c751c37d16293a8674581129d3f07b474ec38716213a6670e8b451d320e641c78b1103da2c5274cce1d168a22b40f08e1d168a3a5c58881ed162a1c4404e809b00be0174237846d080620ac74c8e9b8f262d0274cc09f013a01fc03e8b41110e10cc4364e97813a02641338e958f5a2d0273cc37d1cf138760508921142e291470e8e609d27132c3a94e2391fe2d3270ec1e1167a388c70e8b110dda0dfc04e809b0132097413382110eea229c2378403162a396c5a6822916723a46418874e9c3b027404d81ed0f0a2c542018e1c9c970ddc2374e2383c22cf4376871100be01745a4882b1c462c44725809f013a0264453836104ba099c5a082110f2e221c59c882f0e9d388e04e809b0f0a229c1b088f71c453a3e11781de9d1b1d3c59c4e8b835e2cc2744c49d0e393a1e24b84c309fd3a163f888d29d0719c45964e778e3a07c63f788d6814307c458881ed014239dc5a28b31162a0ddc72b4e7781422d1473b8e81969239fe4818b309cfb16cc2da8c889cef07c458880a1168a07b458a81e1166239dc73c4e7b818a35a273cc303067139de2018e569ce30c1c184801a9cdf1bb43f984a10e3902860f88b1103da2c540f281eb146e282c4f081e1167a1bb4050837d1cde2ca431886350c5a2c845868b250f0e1c743f787f10fe62d2446b86750bc6176c2d98a549cdf2cf47378b250c6e2c843c38e709ceb1e4c4564e7394be2552738cb3d0dda1c743f787f11692235c34a85f1165a0cf42db8e669cdf1bb42d78e670bbe031419e4e2b813e0274715468d9a222d02050c1f1162207b458a81e503d628dc4f081e1167a1bb45608a75011e016c53c8e6516521a3459086370c7a2c945988b0d094212642d78a550bba1a2c02c892f121e243400380a101d6399c736c37d0679) (ReplayFast.packedGroup 6 0x249c4cd832307060c2c75d44f99d82228403d807f0da6197c65486ab0cea027404d8ac514f213e43468e110e021c0c00d8ecb0c863884095c1310256030a765c3831d8f027404d8e209c232ce45928b2919521aac33a809d01362cd46538b211d8e3b2c5a283bd11523842765c6750d562c945948b39166a329c5908ec71952027404d88a30c863b2c73387b5072e3846236846f11d210b446a8e109d972cd404d8099065e3b2c1c081329d97027404d812b1c413b2600a80170e1d1a36450868d0eb23a3621988ec9c5327b452b8a3689f322845948b251cc22d147148cb70dfa333c59a832f09f2030c1de88ad02562c340688ea2877b1dd41de4e29964a2ca42d7807f158a29e459c8e8d0e021c0c279801b1c522c8432084cb0c0a27ac49589df1d6a031407e80c29c53027c04e80990f4a147c3968e289d1b2ce45928b29166a329c5908e8d1d8d329e2d784cb093e181465385da9d8f027c04c8ec70916121428f4ec7813e026403f8ac500be29e427984bd0a3d3b163ba877b115a2d045888e67073a0e4c27c8b0d01a22c52667cac514f21c1c6674ec386063af637e88a09c47027c04e88a70eea2d0469fc8891116212c40a8b390eee2cd2654cb25165234fc5a28ca90d5619d403f807b00be016c59886d90d52242458e8e23161a3aac74c8a451242278475a80d102222c52755c09d01360d847104e99813e027404d88a70eea2d04444888b11d223542354e238b5e027c04d8099027604d41cb8361018a2c4475a89df13c224ac49089eb148a181445384c10eea1e247554d3f915e2ca459286ab0cea34fc711495b92b63ad269fcd1f162a16bc0688eb513be2794495892513d6283c1c38b111156181474c87750982027c04c84cb16421e9428e8b35092607b469f4e9d8f3e2d0271dc49309821472711c389161932a60798b25165216bc3558675013e027404d80991c762c546548b450c123b0c4f580c501a224ac58689df148604f42ed83610926229c3ba852516421e243be8b1116822ce41cb8889163a212c7114ca9964a19d43558e3b162a03cc59485af1d3a2c340688ca89d3b026c04c805b14f203f41c480ef027938ee7628e3b1a3e2d1271dc0f3165216bc30489eb1256277c52185db09263a74184801701fa2c347638e3b1642127c59a833d04062c441ba8ebc9c77027c04c807f158a149428e877509e638ec4534ec7813e02641b08379114e2c443ba87890a4a2c8274ec09b013201ec5628e9d02193b160798b29018a3b0e2d78ca89d83017c02d865b0d453afe4a68a429d7b1e244534ebb963a0f5458c4eb180f6016c060815c9d57148c5904d2593e634944534e9d86f604f2708c8d700fe01f402e8e9d050e076c0ee8e110fc93a7603f805f0fd21f9c32e848f0a89399e04f809d108a20144434e45967a1bb405083bd1c561c7c504892b146a28542f284f90e22027c04e809900be29e46888889167220bc3a684c109962c8431b863d0a3e2c9458684bd090616bc0688485162a399c45045e596622d341de8eab11590ef60508b3d0dda0ef45a68b410f563aec590871f123e3a2a1dec0a1167a1bb41de8b490fe21c7c504892b142a2d043d58eb116410ef60508b3d0dda3a7438f87ef11ae2d043d58b2119e62c9472285e5077a16dc5964e9d941224ac5a087ab0f262c8459c8eb90b5a16bc2db8b25077a2cb271ac5af0bb538ce0e988a089f313e47468e331c6a13e431b8b250b5e2cc40508b3d0dda1c4404f809d0132017c02e8e2b0e3e2824507892b124a28544f28eb50bbe19d434484931692147c26088d7104e34444448b39105e1d32740c3871c0138d63ba8e33168234444568b390ef63a72719cb4109f22cc45a686b70c6e2c942d780a1167a1bb404f80991c5638d44ef89e5125624944f58a0f0c0a38cc3914e358c6e2c945a68b310c0201fc03d86d90b5e027c04e809900fa017c02d8eb50bbe19d4344867709262d24596851f1112236c43684db1202151c58e86690cde0fcc2e8815a94bb16bc04f809914ba298c495892313be27bc71a44f9964213e43ba87790f0e2ce458889ad870e3a0227ccb2109f216dc59685ad167a02844d68b2516820ef631d8b0d16420cbc0508711167a01ec02f805d00b629e475e882b0d2a17f446d84b90902121400b867111420ef40ad4ebd8dda027c04e888b110e1eb43c9882f16222ce402084cb0e9a285449589c5141213fc38f84930fe217f434a8b4889f32cf405089ad164a13e45a08e459662028459e86ed1d5e39145a68ebb0e3e28244958a151d1622b275dc09f013a01fc03e87ef1c561e4c43688869c8b2cc475780a1167a027c04e88ad0f262ce42658eb91256282467887ef0fe2221c5a4882f11ae391434a8a1b165a249435689f10c093ae62658b3d0dda27ac50a86050e9a1aac759c82f11d53abe0508b3d0dda027c04e88a91c56222438f882f141224ac50a8eab169a34447574eab9202398e1c18b1c89f32cf405089ad164a2cc431d8b0d0dda1dd43bc878716822ce45888d11169a22f435b8e2b1cc624ac4aa8a090e4613e47408361073239a408c4e81813a02647004e6393d628d4304889901e60bdc1148e19870e0d6a4d6c6ed1cc50cbe0508b3d0dda03141978b0d135a2c9470c86350c7a2ca45908e638b5e127c2ef89e5124a283c3918e6319e5)))) (q (q (q (ReplayFast.packedGroup 6 0x1f402e8a79158a3c5264fc93d0b92023c03e805d14f22b1403f805f09ce3b744508c9f1e2619cc2a3880510861f9c0ed82869dbb1d6c3b28edc9e3729e4562801b1a5e331278cc017017226c226ac7770efa2cd4590862b09a93c5e47a834f0ed91f8e3f183d09e2b077464582889e2701ec02d8f0e9a5f29e45628d2e9e2301ec02d830b1e1f0c3c0ad4f0d8b9218a4084830b061a36b42a1801a9e1701f403f88a106a60d443b988ef10d139c653c8ac51ce22282784c39708c93c1e2658f018c0a1d3477dcc9313e13b8e04f8099158a01fc2918525094e13ca68bc74d1a2e285249ec93d168a2cc472e893d168a2cc40478ee2927b3bec49e808f00ba016c7808b4d11de22bc45588eb168221bc46c84591a3e3c1621e840c9e032cc47808ea09d33027c04e807d00fe3b7474c888a9e07027404d8419198d3c0649e8d429dff027c04e882f110e3b6c4028b3910622cf277ec39d16213bee02d805f0d4d13563ba877d09aa2c8277cc0c506c204f226ac09f0132135277bcef316813bd63d08dd49de7205404f809d1de31e7c4454eef8b8218826abc9e71aae0c8a776c4930bb532f665e89e09a1b027404d838f1a193bae00a80190ba53abe1e988d89d171bb438f493f927e01e26a6ca67013a026c7108b15080610cc2354a5d8996182a4d6c09f013a026c4458edd11aa20bc235841911ce297406889ac9a531e2c39c4a6786e60db458e89ad9a522c524a9cd3f168123ce21988f2927b2cb402d805f0d4624f4353494180f22504517895301f124f6598808f1dd22d1431b862d16422ca42db86ad127a2d3445f8b41135a2d3404f809d1672132c30289f113e628cc5038a1b14ce353476e88870f3e201459a8b3d0dd63a2a6a6cb4d013e027404d807d00fe20bc43688e7100a240420c888b163a22a423649ad813e027476d8793108622b44458815166a1e4c4d68b110f0e3aba49ec62d165218dc59088eb168220bc04f809d109624f459c84cb0c0a27c45198a1b0e9a1dd43bc8d4c9dd32cc40478e831dc62d3269fc09f013a1dd469f4ee7905e221a772c30311413b8e6ce8e569d2b3a544564e6392122d12502ca071409394600b8159136138ee28e8b209c3b227c2a18c8d078e19ca491c09b01320e5431d89229bcb03cc3064cc7870611b2560c43d11d913e659e8845110d023e0478b4909f233fa53ac775114d24f6425884516721bcc59e44f9811e2d2449e809d013613e459889071ca113e60478a751691023e04784f900fe01ec34a86d294eb2cc44838e62927b023c03f807b0db1248e072813c811f023c5a68923169232a427c862d127a22ba523c427163124f60478b4d12462d24497c38311f62c72495c09b01320414492c3890275248e27c807f00f61a5436b4921941633c2047c08f1681244e379874c921b0c2c1e4432b883223b2047c05b00be1b143538e67167a13e459885c100fa01ec02e808f163a24245a2862d115e22ac3ba87ab0f5a1e4c3cf8b1116722cd4379890d105e23a443788d906562c5420681ed122624ac50a874d098218941858109114205741e881dd0511244e4c98a090e42387424985fa8657017c53c832b066a22842fd84850971243645587930f5622bc48688ec92233b24450490f83da33c2486c07f158a0d2c1a186251142122c276408f9d1a1b14596805b00be1a9c7338b3d11862cc427c86ab0cea2b0453a809f013a026c047882f11d2212c236846b16720d841e988d507e6100c379888b16322c543ba82f907062d141bf8b11124a1e8459088a714862914523892b1242248c50a8a35132a280c3a7874d11320c841918217042a131426485bf03d2001c1c0890d12222c344878913019a24bc49e805900f2166c0d386e6924b2cd43ba8b39013e026458887b903da18ac1908993133224ac4928a15141e1d3471d872089f3017c02d84f9198e1b143514cc7998e13e4592809f013a017c02d8b4d16621a8c5a08de5100a3b043ba88fd1202221c5a28b1d10861eac3d6879f167223645908b11166a0f4c1f984030dd62c6458a82f91d9a0d841b488af0c6a2c32770c1ed0e413b7e31a8c989d83201404f809d111537965a68675013e027447e8901168a2c7476f88ad1156222c1cc86310fde20545888b21166a37947604edf8cea027c04e809b00fe01f43ba87ab0f5a1e4c3cf8b21162221b459a88870fde2354760846e9dbb027c04e88889db7027c04e87931111249e49388a09db31e344354ed78c6222c276ac0d106493b4e74a8b109da322643a786bb8d7628da767ca631433292450c4ecd83da0c846a88cf29d83127c1c7839b162a2c340f680d11d3e1c9275dc80516813a66402886c9a9b353459a4e5b8832239a713c381027538860688e27114d3846082813a9a53027404d8d28998f017c02d86a889f301fc03d84f90db132a647b8b4489f3017c02d86a900f601fc369865d164a2ca45988ca91d821aac27c8e11061a0c0c5a2889d0d5619d45628a79162a0c3c00d8cc71c4239061b08e5a998f16bc5218a45125624844f589e1198e1812710c9091d322c72708cb250cea1a3418688ad113a2ca433a8ac514f23a7459a83bd1c22215459c8ca71642143c28b8491061e006a708c89d00fa017447687ed07820a1a346c389164a2c34320868d124f0c0c58a468d86c20bdc72080d113ce) (ReplayFast.packedGroup 6 0x38760cd86289a9b214c4288bf115c234be0468cbb8d9e32c622288ee8a33212c4228a2d1436214c428882f0a322fec5708a9516462b7c5498bf9011a235c0be87ef103631bc0b083fd02d62eb417c88c519462fcc2db8d2e994732ec505c66d0cde12342a345199096211450d88510a32282c46b4a1b8dd61bb46204a0b993e206c2e185fd005a333c63786bb82d619c228cc82f1096211442888d71a9a327c43782ab0fde214c28c85fd0bfe226c44f85c50b8e1aec6228af5155222b431d8637003631bc1b08b6317ca0ff414583871b762aa418a820f1702077c0f6804104221c7c6e282428d77387445686370d762a445508a0b15391aee31b82ab0fde31bc1fe828b143630745d88cb1118a0be4265877911321aec3a64a1b943638a426587791e021ab46158e271765286e51d8a33141e286c715874f0e9a08442658add0036328c6784e2b870e36ea70ec7ef16022ad45a18aff15663134610808d18de230c0be816107fa2ef417c8d2f913228ec51b8a3314ae289c4f687cd0f9e34c4294826b1c551466417884b108a214446b8d4d10e621bc3f783d310a6124c0168c6f02c20ff470e8d2f0a3222ac5808b4315fe2acc6268c21177a023446182f902fa226451d8a33141e289c39187cd0f9e07bc29585291c5709b464b493b949e24ea28cc493196238ac51d8a33141e1c74391877b03c214645f582af1b7514662f386370a32129c5c3826704c208841a28c5e9c5738a431b8c4d1c4e2ef2714cbe71756389e46182f9113138762498c45176e22ac456863705f20d841c38b811b7607b438e8dad9aa20c826a6cc9f10361fbc2d685b70bfa124c0168c6f199e17e40b586711962306c697c4cb0ef232a2667c4810a8d32c6610863717bd32a63a6891f923e1c7264fc02902ea31ba516c853108a212c61d8af1154a30d461b8bf70de6235c4378c6f11560ff40b5862d0c6e2ed46048be3184e231417c84cb145a322c2d685b7183232ec3364c8b913238a43024a2d8d561ab47048c189417132c3bc86ad1e012786014802d0bf9258e0478b3912c624845a483bd195126565278a2c92430ef45a2808f1662248459c88fd12c72d346b98b4092430d4c49e8695164a16bc30083bd16622d14047867512c6190c31f8b45166a1ddc48488fd163a2d345a08eab132a399c453850f014229147158a571241265659a86eb168a1ddc3a1809f01323aac4538a4514ae282c4f089951916176c249851f0f6a0e5c7634c8b9cce028438f87ef11b20f4c20183f3162a2c6450ac2f9064127ae2ed8d5d0e41258e59a8777164a16bc04e809b013201ec02d8a7900be23f45a68909163a353458689eb142a258c25e8411002e173c339815b085a0fcc2354a15942a03cc30549eb93da27ac52b8a5f13c2290c2ee8ef9114d285604d80991c4d283621e835e877b2d0449e8f210d2a2c941de8b3906a63bcc59a8a151cce2834641cec51c89285649e8f210d2a2c947798b3506a62cc41de8b390cea2d3474c86b70f56329c5904a0d927a3c8434a8b251de62cd41a985af077a2ce433a88ab0eea1eac590849f19623ae24f1c7ab1dc5258e04f80990982132c71d492f87a6234a1e3ca5f19050ef61de83c71d363b045a043c7925e0ef4382893d011e016c02f86a90b862284697870500ba017c2a186731e260f1c70e8cdd105924be1de8e9b1682027c04e884312c514e652489e2877b3a6c1de88aa891f0c2c45043bd86a6180449e809f013229e402f848f0e0e1bf459a83bd0a721a5425e88ad16823b74722851f1c363bf43204539925e0ef624786fd166a0ef41a9448f86a6123c29c892f925e2d024d6ca49141924be4568b49013e0274444884b125e2d32346c8f9169114e659e83530c0224f453c8ac500be19d434a848f16823bcc6888b35115a2d342f288bd0d1a22842e78539097a26b470d8cdf162126b649e8b3106a61adc34a8b250c022b1403f84eb0c7a2c344d68ea0891f1e341de8b3486a724f4047807b14f22b1459485c91dd22d147918c9f0c52123c45083531e1a285459c876f0f263c2a50ac93d1e461a545928b291dd22d1450a8635161a172424788a1158a023c64f807b06062c540688a791e1a2cf433a86f3199e2cd40508c8a999f3c8c7748ef71689322e3188b211cca1de474f8720891f2ca40478ee9168a24f42e48c9f0c5228543188b210c6a2c347918695164a01ec02d8a7900fe017c33a86e9113a333c59c8c8b1e323c6c0758701091e2cd47888dac9917023c49e8b290b92327c3148a79158a04246454f1b8b9218a46678b39113a1ba43188b210c6a2c34592807b00b629e403f805f1e32151c0758dad1e362cd4788ce650ef202843908a0f146627942f180d1162a0df41fc833a999f01fc02f8ccf0e0a3c6264fcb291dd22d1450a86311e462b1403f8f110916327a788c93d165217240478f111141327e64f84ec942b3ba45a2893d165217240478623142a23bc739c34b115d285649e8b290b92023c7748b450c42130431180f31e461a545928b3114f22b145a6892b02122c3478888a10dd2322c59e8ccf167222bc4558d1f10620d841c18775162a1d3458e80d1142a06bc739811292b329244ac4f119e2234bc2438672993f327c5a04f239dd22d14790cb491e3f2cc447c8907169a3c767658b1c9dc31bac3bd8ee09e2b)) (q (ReplayFast.packedGroup 6 0x288e52b8a229e8f059c2344f4583320f2a7a1c5b717e1363e46c8d8f11b53d06403880900d924ee49d80789e7f0a7c14449138996244a49bc05913fe24da79ec6bd1e7716dc3024f3991261c7279bc67917e53cd60c9846c9e671bac5fb4e559caa001a498c0591262263a4dcca4113713cc60628322936f29444db4f2f87e62362796c7b11e4127be2db8a4913de1822795c7b111593ca60e7820c9e4f01140994f2583ae07541e44f23808a18f409d4f218c7a22c278dc29b07913c663d88ed69e270a141e44f11860a0f22786c6c511e93c2e2e488a09dfb06340b381ba9df31eb44564ef78f4e22b2774c5b717e53b7625887389d8f03cc1ae4ddd87a20f240b58ca0904b20646ee4823904601ac4124911818224424ddca4f13753b1611483569d8308bc1af4ea580d2019c4134e998b861a5446d8e091cd719a4155816b19a201b2714c6fd09be1dba70bc7091d49385634f869d00d937b6034806b081936f60cf84469b630cf419c817501d533ae218810106b133966728ccb805a1cf248fc5690b5114663758e1680af146402b803b007a341c56849178f5a3ada02bcea3123e015c2218916994716c470a49e7946e226248bc91f1d46245a4bbc1f70e751466751891f0c02146436285c911de23ac6f68853122f11140464519862a328c507891712ee279c008801314e22bc43cf8815115a22ac46b88d90c5a05e46fa851907f61a8c5168567040e095444549e79d46247c02b8ca3122e25dc7518a0f123e332c71485190c5a18d446d88d90cea205461a8c19186e2ed45fb8b610b621bcc17c80d113ce1772651cea3123e212c6b98d030f2623b436786170ee2267601e8dbc922f3a8c48f8805108a23644768917076e332c3f480131bf125de7518a0f123e286c675862d115636c471487750f5a0f4c1f98cd3133a25dc6514ceb94363a8c507891f1cd61fbc46b88d90cea1464669899d19462b745748af915c2127c2d885db13cf279c6758a07147939ae7518a0f123e39ac74c8cd390a6334a74cc99d1d32328a735ce6b1d731eb41574ea38d9a330a74cca1b15ea2b745748af915c21de471d4e6b9c5218b4507851911b220143f7891f1cd6212c6b9879311da185c45683490ee139ae50d8dbb1d423a644778cc3133a11147354ea190a63a7e22188ec9d331b3c3668dbb14362674735c08d15ba2ba457c8e3b15c138a6507851911b2205440288db0cea247c68188ab0eea1eb443788eb11da1b1436686cf1b62110c0468af515ba2ba45668af915e22b840f686f30b6234ba6d8c5c11c0e3696014802d0bf535ae2d88cae941f18c46d74519922e214c4288845123e180428c8a0f0d8a172434c88ef1bda02340cb819b0ce618a42438546941f146446a8179141e247c48b885110a62674422884b07a635ac0358063054e10146d2801315ea2be43798db115e21e7c51688ab0bde37d26d8cdb112ed369604686cf11de066c67486a292ef00ec01f8ad915ba25dc5664d6b8a3223540bc8675141e245c4298851108a212c18a891f081a3674367808d002229c457a8add15d22b3457c82071ade25e43c086f30ad62b842d88a2d15e235360f68d2f893e27aa516c79f0e81146648f891710a2214c4ce860111ae0aac40a881b10de22b445583610c6a146436285c911de19b40cb816b18c1283e48f891710a2214c4ce83150c021eb445688ab06c20e641ce8631141e34bc15588d5102a10340b58da50a31267617b82f91a9914664518519108a212c1e9899d145a30d460c8b61186e03443798ceb1ad60c8a516c84b07a6127c5168c1b18522d8c2d8867701a2355c2ed4d2f91ae222c0bc82a30819283e4388e28922f0f4c48f88eb11da1b343678a0f1cd622b4455862d0c6a18c41c38361088634bc04682f915b22b745768acd15c22b2402081af01a2046448b83229cd7247c47688eb0d9a1b3c50783d30eea1e4c3cf87ab0f5a110c697808d05f200ec01f8af515b22b745788acd0dd625de1b18ecd12ee2b82732c5c10c5a17e271dc49f19d61c746608a3a9c5316a42b388d6941f10d4202840708b602345388c6f00da235c4b8c567110d247e300805b00ba027404f83531de6399c46b88db166a0f4c48f8b1912e223ac76d88890f5a283c765840c941f01f45628d1f11521864308830306b639ac45049718fde2cf4376886f115a22ac1b08e6501421c8c5078a3313322854751491f8c020d4c46d83d311ae1fbc7798b351cce2cf437683f9162a2b0443788ad11560d8431686350c6239940508b25161a2c8439180d1123e284c3718322923f0be444a82f7105e212c42888531a9a0d4c46b8ef312e22ce43f78b350422127c3bc891f0e9d35366978ca3007600f45064ca3811a332c6514d2f95aa34ba651c6cf11dd28b646b886f115a0d8445587ef1096211450d83d3133a1de424f8ecd0e3a283c5198999064603441c38b4e933b235c40d83d310a621444228a911be62b745ab8c6f01a205ac1918ca3133a2f7c4d985b10cee27a42ee451990a6214442585191a9a235c4378c9f1c5222ac3168c0b109621444298519145a353446b8c9f1c5221bc455862d153231bc1fe8baf05f218dc5ee88ad06c21fbc1e987791b5a0e1c5bc4dad83da36b44874e299602304404685c10bf238a42fe4e2b96020232714c0810c561b3c6f38e2791de) (ReplayFast.packedGroup 6 0x26cc32981470ca13f5e6138c090d5a3062596cb2d0026003c00889f89fab0be44f34fd3873622ba4b2c9a519b2383c3e741478c0a18247e7818113ce051c17d891512c905fe0bf80ab02c6051a7e8c38911593f3e37586f1000d3f3646088c718493f2e2bc80070a621e1c24e85530e493f2646b88db080e32027e3c30d0465270e66884910ada15ac46b494582fe05040a281b1128a03e2003c0370af2134c00389c29f8b1fbc33a88d69f871a1c7e0c4a10bb53efe48a89d29f7b1bac4f34fbb972e1ab45ca4fb997ea2fcc3568bf09f6f14e44fd4fb58b6e18227d9cfb306e20d9c5b74fb396e60dac5c74ae187aa2b827d8c8c1117e2ec27d7cfaf1f62305c35e8c069f631ac435b8c049f5f30cc60a86ad184909de13b87e89f5b30bc33c8c209f571b3436780129f5316142c785229f4f0a146ee4fa581ce100419d4fa3987e1e145c54fa1832606ea7cfc82500da3e7625a873e9f370b2c16781de9f3308b43b94f979e821f927cac08b0b163e4e3f68acd050d3e463ca876a9f1f22ec45b8bb89f1b163c2c584909f17019403086a713c13e2604080850da53e1e01f803b0c493e162c784f29f0722e445b8c1c9d231bcc7484f81985619e460e4f7b9ef63dfe62887f1187d3df60cc815a9ef731447bb8c3e865f0cbc59a4f7994361fc438e4f778dda1c727bacc4b0fe230e2665c02b19953dce04386d89ee300ac014833c9edf1c3436ac30711411b4636a80890da13db604280810db13dae45d88b517813da62e2870b11413d9e0ce810c9ecb1c1c3b54f6386760d041838208809702640254f618e161c3400d4f298bf605dc2fb4dad8612171c4504d4982120d6269ec8b911762ec2584c2990fcd2bc600a830915e12c1601d803d06b92c06034815a95fb00fc01e877295f329040ea83569593073c5644af583da33ea578c0df15db0cf419d82a704112ba625c85f695cb1e644584ae185f20d8c56ec1ed06412b662a1849095ab18dc568c7a511612b363f2829f0fd92b2614d8206958b07ac6784ac38ef636b255cc3bd11ad2a763bb8d4880372ac400d4a5f9532297a52bca9514ad29465468a50949f2ae45274a4995422922520cab5148128fe55e8a3e947b2ab451e4a3b952228ea51cca85147128d653e8a34945f2aa45174a07954a281a4ffca8113fd27f654489fc93f32a744fc4a71884e34f2046ca79011927de53c89f693e729dc4f94039804e00e2017ca6f005d26ae00e89aa94db00ac794404b804e012a023c027008d01260138048808702440188042811b29c4046401380260232008c0110119003e007808c80372bf400d4a5f95ca006a52bcae10035294656c801a949f2c1400d4a4995da006a520cb01003528fe584801a947b2be400d4a3b95ba006a51ccad1003528d6564801a945f2bd400d4a0795e2006a4ffcacd003527f656a801a93f32ba400d49f7958a006a4f9cac30035020e041801a8103020400d403f807e006a01ec03d003500e601c801a805f00bc00d49ab94da006a042c085003500ee01d801a80b326ac02c40079356001a03cc9ff00f12476517891c923328bc48c4915948224524e8ca5113a12616527898492e7293c4b949479492251a4f3ca5713cd072e52b81ca9367295c4fc49a194ae26824a1ca5f1285269652f89f6852f26cc14b4935936624d24c5c9b31349257e4d9895e815f281c057496f940e27f24b6ca0713e5226651f889892d328f444c4947947222624a1ca35113124e651d8898852f262c14b41cb92da072a49ac96f0395062e4b4818a815f251c0574079928601e202cc93900b124ce4998058923b24d402c4007923a001a48cc919000d245648a800699c31c346704e0f918a383a71dc6ed1c7533be0168cee9d9b1e1c7664ca98dd632a228cc7790a31363e04d8d8e922302fc4884e2186da3882728c5d11ca137de01f8df693c718dc4f14e0b861a382a6f5c09d1bd536ae3798daa9e5b0e747964e298f1e38a23a2c7a70e893b061868ec09e470e747914ceb870233aa6c5c3051b15243e3bd890e9bfb1c246fe4ce3807e338a16ec09505b933763828cdc85b7025416d41b1812606c207cc03301f1086601a8218843b00d410e44d1806e1342269c03709a5128e01284a299bf1c2466f459f812e167a2cec0970b39010e00f804281ab008406a4cdb916e336a76bc7a51dad3ca614d8f289ebf0e3c1d5491f813e247a495c6351255379e01f8de69beb00b46fa4df1805a37c2279c03f09e513ae01f84ea89df00fc27744f1807e13c2276c03f09d912ee01684ba809700e402545a9813e16a22d5c09f0b5503a601480e881db00a407640eb805203aa077c02901dd0bce04e82f285e3027417841bf813606fa023c039008d012601c80488377026c0dd4cd5807e3352086c03b021912de01684b681e300a407842f5813a0bd2107c02b041d06f604d81bc846700f411944bd805a12f225cc02d097112fe01684be841b00ac106420980560822105c02b0415081e01582069dfb026c77e4ccf8abe333a208c02d08213d763d388b09eb70c2c7624f5982f21aa403584169eaf011409d4f558a8219a27a9c5410fd534d62d0851c946f295c51b8d349ea3201446c4f4f837211ba7a6c5930b0a22227a5c8830b0e222a519c5410b29289e5198a269e93011409e47db8fb619c24cbca49132d))) (q (q (ReplayFast.packedGroup 6 0x13ca8bac16d079d45ce1e5829d07a145c615983cf05923cfa8b7c2030e7545b621e83c8a2d7127c2d89133a2661c720a5c8bb02962eca8b4cb310022003c5244c8783ce321a8b3c6010ea608441ab835b088a0432820c7052081459637882fb13cd458e1be8356a2c30f7433f915f864645766ac85dca2b70e341d551598d9a217c47a515784520e1c1315155818e0bf41914d818bf217ec0bc8d8099db3e946764f93913a3e4a8a9c4af2235454600880130075453e421876c823b12cc85a85ff113e04bc08e8358a29b18942c78de6a29735448655149896a34a28a3c0970122140c58f4e998fde201474c5145902a235a85bc5b10ca51d261768886803f008400f87491a8a42dc53d514385460bca817c381205d45062ef913f9ac225a270fc3651c3d44f637a89e6a2770aac20651398a1211fc25c513787a62852893ca1912fe449a89acd590bbd44ce6608938a26300c401a8aef03da090a229c81f08a544be84181ed166544b624d84faa2571bfc405802b005a1cfa894c0370066182a856c05913b90f6e17c83db2159324617c83d920b20c946488e4ea24f132c892c74d1126181286fc30d21bd448e37b82150e9d4486240911f8abe12e288ed0dd0bf9446e2e0862b0bed44662e186950bf1445e31e8ad0a22b157c33851138e761cfc3d284b6a2230da470f510196ce440460f510f896617ea886c5b90c09442e316878d116144263c68c38a20f04e409d816f0379441631a88b0a20716bc3024ae58c7a2b92492c1050c6a2492880d091181d43fe187830d14a131e63188c78a1fb0da472c83d9192943ee2c185aaa1f33df433850e3a1c619a287bc8030e7143d639f90f395921faa878c5d1061e2282873c78b0dfa205439d467b8cf6439a877cc4d0dda30ea876c30d21d71c3445050e9861a3312873c1410ca543960cc80c2a1c7066433850e184621dca86fc22b06ad43760b480b301d1436e40588dea1b313042804e5985f20f6c72c50d7884a108c63850d58b32131c28050d38ffa2b12868c55d0b51433e58a800f0026004451c4f378d123cda866c5c10bf5432e375877b0e41432600889fea18f004452050c5814616ec30450c397ee43065fe90bf8f3e112a85ec83118890006010801f0002045285dcad715be3f7456350b989661d0285bc99b12ba045285ac4b30bed42ce50a83d92163078c64450af8b7602ac30450ad81a60c9a855c5b501961772854cc931271429e3758ecca08b1a5446b88db0b86411473550a5819e0462851c8db11b2208465650a1893e13fa84fc6f10dde395284ec6b720b9426e6148831185540fe81f8e3d213316cc2da8e54a1031eac62a46e1933625746b08999139233040688041093e42046e086e10a05425e249873ca12b1bfc39d509383aa0a1a848c5c90c6a408a847d06f1902370a839c63d20e542362d78c14a117355c75a508999821c7a843c1050c6613843125085845e13a482a508381220254123504b968a2ad48255081893e1e1c2ed889319e541fe23c89e692572c344958b289fc729f4548863d1fc541f63c9844aa0f718c47ed50798f3e2ac283bc6ed181941b646c88d720da101433a899b195a3584004800b001a2a641c188af0c6a18c453e8a3b01a241d624f85e2a0e71e9445550718c6a29f2837c69b1b8d41b646c88d707a610141de8323195a0344835ca9914fa40ee1cd903aa0d32d5431a8fe2a0cf18f47ed5065954a20545585063871241863cf88aca0bf1c3413d87e6a0bb16bc304505b8b5e251a82cc2f907b6034c1915057832611aa82ac013001e00f23e9c7cf0aa61f4a809c73d0e720734809504d8dfa200c82650538dfe203c39f50518082140a827c6fd209b1e2c39d504b9b9e314a824c1ed0e4941162038d6f19a215b433890450bf939ae46d88d71cd619b274cce8b17f51aee34a88db11ae0aac2e189e11d321aec405881f00da05ac0ba86710bfa411e2c58cce8d771a5446d88d70556170c4f08e990d7605d40368cd10ce241160598f7c8d770aac2e1869513c217e42fe86370ada12e403684810d75410e4ec859c9f8319f47e0504190861daa81fc68b0d0e325281ec36b07b30be41ec45d9864a224c2ec8720a07718d445750399aa20c9281bc49f206b14e42ed4d5b81a2356c71e50338b6616d464750318f0e33ca657c5b10cee32ba817c105026d40b631a8cfc945716fc48a43a78fa20e9c32a48019002016451541cb84de072a815c62d115540a659b8af3192d409e3c48be2a04b17043179023820a188a810c6f9203f16f44f3501d842e0854639501b8b2e222a80cc597110d405e41088d8a02b1cf439c90138552081a808c8151101403e6ff85a8a01b04141ac43d987b226ee0f48320936b26ec4da50099016402470a88d6a0170e0c5e1500990421bfc46c82a7053a1cfc3f387eb095a16346fc500791b233448005005934627ec70783aea0071bfc40588d711b21ce42b5900182f21a8a7ffc3890c813ff60688ffb8cee17727fcc4cb17d13fde3cf873a9feb1e7c4554ff3870622ca7f8c78d08953fbe2c884ea9fdb1bf43c6876a9fd7205462b4fe98b8a12b42484fe7884a108c64b4fe5913a0d627f1c8af07060e245aa4fe18eea1c7a7efc63b19f93f2e0a28c889f7f3efc7e54fdd8c763f4a7edc79911553f667e4869f0d3a32046b788d8828f) (ReplayFast.packedGroup 6 0x41c4558919707aa4692838c4fd06c20d9481cd071115d369e17b8a111426358437183231b4e178a56ec39d115d2346006800b00122b748d684fd231e2a5483c8aa5093e46e48d88add0eea180417b800d00160024457919307ce2944835839901a227fc8d081ed11a240e4392519389fa463c54a9079154a46c456e82f7001a002c0049193003541e683c8adca37346c456e84fd231e2a5417b800d001600243188635152228d455080d10d1246844f051b791da1b3c366843501194686006800b0012127c2f189e90dc60c940f691a0a36346c41b088aea3632b7427e800d0016002431a8a35234f0da48d0d19b15012b764e084fd1a7222746658aa509fa463c54a8a91093e2b744cd8d612342178c3448aa0a34313f48c78a9501a229f431a88aa95bb22746658aa509fa463c54a82f7001a002c00491a101a229f431a88b107360e7454689ff07ce2b728d0c89d19962a9417b8027001a002c004802b06460c941f381ed14a22a041cc826705de006a8cfccc12091465e3cf9193154927864f08aa4a0cb201400d44fda36213f44574549827a04e40c781bc89fb46c454c8aa10012002c0069197149e152433a84fd00362a548d3889d115a41943d58aa523422a4227ed1b109fa2af454c8aa10012002c0069197149e469c2a486750d2a18dc4fc8a91117e16dc8cf8a2f099638bc4f689f11366324c3288527156222b444e800d001600243ba879f154a1bac7808e49105e28f48dac8050fc9467e006800b0012467c45651b1953213f455e8aa10012002c0069197149e469c2a482f7113e22748d886951b4a18dc4fc88a9152222fc2db8ccb154a46d44f689e70dd61bb45548a3d235e13ac42b83450ed946d67178605155213048d751b1952a16bc1b0867505ee2274006800b00120e2451a91b11152332c55283031472356c1c381ed13fd46ce1818a84a3632a8454a91a7113a003400580091156419455291ad234300340058009194e4682832c00d00ca00ac3889065222546b67f18a3a89fb0c2c27e4c61905e3c0227eca990a920034630889f00c201948d688ed0b2613f4430808d0d9606743518da50c6e13ac8d788ad0ec20d728d7c89d068a22a43b744fd8012002c00691ad11da20bc54c854918c22a848d3889f00c2019451791af0d9606744fc86a30b6e369431b8a911c5e27c464984cb236222b41ae877509f946c654884cb113a00340058009070e22a44ff8ccb1bb62a943758f00a35f2a640068009001628bc2a49197149e31847c291ad11da164c5448aa1234e0bdc016802700ca0234369885310ba0b3c34a85ab155a2a5446286f30b5e279c64589ed0996417451d80f30a3e1474454835ca35b2a642a48009001600346308aa1234e23a40cf8433235a28bc8d78443011946be54688e908322a2433a82f7113e227453b8a6f00c20034005801d00ca00243648f9513f21a8c55683030b6e231c6d2863714722a441ea8e2f12fe40128d6c19f113a46b42c7834f869e1dca8d6c89d001a023416691ab8eda1dcc3cc84ea98c323ac47782d118c2217c8d4c445011931861858a8911d62a848d382f7113e0184006800b00ca00245178c6113f21a8c2db88c71b4a18dc54884cb1562211455686f31915469e44f800d0016002435586b70d5a2af44fc88eb11de0b4463084410786469c0464c6191d623bc168889f14f2018c0308065088a023463091a78b1a19ca8cec42d11dd465e550854900c2019446486a7113e1aa46d28637232e46728d2c30b13f9467622589071519465e8cb800d001600248cf800d001600248cd87b7233a23e455e51a38ea603dc80e519da33a1b243658ea10119467644f800d00ca23ac4cf88ef10a621442a3808d032e19ca4f0c79f003515265508a99113e0034005800913c22a542a48a4f120e29448ce8aa5217e006a8cec00b001200341818a390d1216bc2258775233a27fc0f690371522127c4f586eb23432aa48cfc79300354676006800b0012466e3d6801aa32f2274016802b20f21cf28c9c00d001600243c987ad0f5628bc4ff90a7152146462508499191140de006800b00123f8a2a4caa123222af42a489011519152644f89e100160024006844b1a8615243208fe38f56006a2a4c8d70fde112c3ba8d43070611248c88abd06162a24460889f13c22a540058009001a2a8454c86b70b5e0bdc44e8a7900c60184032810f0c7a3f8c8c98c61232e19b44fc86770a92419471d8519206e28f455484eb011a216487051998de63c0281bc08b05ee003400580091c76146451e8aa910ae3e4a2a4c009001a002c4fc80650a4e1524328880b13f640dc5525197913e1b4436c91958b1619c28c9c029004e06dc0808132a323227c4f0806300c2235c46d8303061610346ce83830866112c6a188ed10de164c8c891930202049404682c508d9464e014802706ba04cc16781b7011946461c1806300c200247b38fa10c820d7423687b1059e0bca8c7c89f0c5a36928c6c19303793a2e0f78e8aa317203c406806ca313039419d51878c16461677d8752a307132c3c080410ea60e8e1d18500a30312242c184f2a2ff13342678c72a2fb1024205806c99eb236446b8409081633d2682c8d911ae1cec0bc8d04a2f70fec1fe8e1500da15b446b51798d761a5446d88d707f60ff42b6806c9ffb16c47fe517788fe)) (q (ReplayFast.packedGroup 6 0x36944ff83691abd3696006800b00120e1c8cd88ac952b00340058009149e2a548f98a8c955b03446af4a958012002c0068a4f152a2af447c8aa0952b2a8421980090016003452784fd12062ad4558838323960d5c556835894f30034005800914be2a845588a79149e240c48388f9156a294455e8383086647fc4f088ec94f30024006800b14be2a8453c8a8d1202476455e4a79801200340058a5f15622a8453c8a4111fa2af46ce86cf13c246da53cc00b001200348d88a3914be2ac46d28383152a283c225906b23962a4453c836913fd47fe27e843102160d628fec38711671eb44594a998e0a216454c51fb90aa23b28fcc1950219357e3c3849f1abe44d21f1c3e303de0ca28fbc4cb23eb16dc3568604a3df13b4314423f85b207ac11f51578082455a8f6c3d505f22b0a8f5c10b06bd0fa61f480cd06512ab647688ef033a2ab28ebd1d70465023627e84331b3a02340ce8358811b13f42198d9d06ae23b4167808ca3af0b3c8eb51e980c6002c004810d06aa021c0c7823308da1e4c179512b89fa00241ab835b207310c40864a7995420074552800b0012003453c8a39093e473c4ff81ed207244ac5088a131ac21b8c2ed86750d12293c8f588daa2570074552849f001a002c004912aa26b07b489a889519e540e600e8aa50f0e002c004800d14f228e444b85af0dc240e452f51cf801a002c00491cea3c7125c3778720a387084413151a9835e044a8abc4c509fd39de33a8e76a25741e400d4f7190b623aa756c5b70d5a1822556c00b1d5a39b2046c59301192aa624f8a858d1238d253cc4fd1ee100ae013802b14ef1e6c8ab4a6f8b5e182a22cc6690b261f920c2c85b0d9223d2054c381020a362200ec02d00562ac48f1800d001600248fa8a41003a293c558890514a229e447b8abd086647ba00ec00d001600248fa8a4109fa29dc537802d003a00ac8958aad1562470c40a89ff0e7e1d048278aa9150a1ba43d08a2f11b22a441e98da714a247a48f683f308b228e454488a705f223145228a4b148636dc4d089e71926352c19180a90e9e1d3410884c509920d5c80e841908660ec455e818511cd332e22191a888b32ac422c91ef19962af28fac00d0016002400d802d001a002c004802b217e28b45468815149e47ce4838aa0a3e30b341194e6d859e08ca014c4fd005200ac73651ef89fa002c47688ef13c2214c0ce823306bd47b641786ff155a20c47468abca3d70f4c1f98a15151147a627e80290056479e1bb833c950b13f41b0836b150929e61bf87a314f1470e40a91c2a3cb034451a41c38392070c19051e38f1637428f0c5770b3d477e45b8a36a3bb16c433f85dc93770f8c4dd50cd8c5e43328edc28307a147664848ab100ae2ad2756c85f1d59475e16387e6a3ab0a0c21f83d0a1630a241e741e983d242c28e9c79b11614746422801a9aaf03446ab8e3e8dc3034437051cfa396006a8e6c7ab116544d60f687872269472e3d68a78955300b401587750efe2aa28e4c8150035471e2c48772a38b0b1c14451c3805a00ac3d187408e3325a444c89e71ac21b8c52285df064a1c6445351c1805a00a48dfc6950e4b170c2fe455b8ab61c926d2c62d0b8236928dec33d08b20cfa8ddc5b123752aa66e88aa8a37703448b051b9885a46ce1f983c8a36313f4014802b08060cfa542cf71150913f6006800b001213f400d51ad858a0bca2abc5550aae38d28d3c6330c4546962d88e20a31f0e5c7d04f8b87760a1a756c8610119376e112842f06b92a6614187e689fb13f46ed4a8185ee31b227eca8106c20034005800909fa290417b889f113a00b4014802b231e2af48d28a570bfa469c425885310a22114517808d155a1bcc21b88ef03261b3c3658a9913f23e2c2db88c3235a235439f8ead154946b6235887311b146968c78abd15022274016802b234a2a9439e873f10de469e1a188eca34b0c0c5408361231e2af4006800b001213f452091a513fe1e144538a4b192629146db82f714ee29bc00e8a39086607b447688ef064a20bc425885310a221140658a2f143602343a7874d224605f4367821722fe2a628d2c37f150146864028f2ea32f35544f387130bb541c638d85e29503002c0068009150241c455e4a81950210cc6ed4a8180520024006800b09fa29041818a3905ee009c47688ef1096214c4288845154228bc0468aad0de6064c36786cb033a2a644fc81330b6e230c51a894306da24245218a511502229a8c9c4330c05463e006800b001241c627e906d9482332e47e8aa094f3009c0158a7895030034005800909fa290444e802700561dd46658aa50f0a2a0281bc19f03320f326edc00d0016002427e8a41151a369e4848aa095032a0453cc2ef04cd27864298851011913f627e91b291a30b542cb8ee68dc307b4370832489fb0024005800d11a2293c27e918f152a22744f08ccb115622b455286310c6a0d845488a35093e03446d38a79070e2a0253cca9105ee07b46ed913493c30024005800d13c20024005800d09fa1804838906b234e40dc54884fd231e2a54300907120d6034424f87750012002c00688d1149e0bdc53c806100ca369c89a81ed15021e6c51786eb0e3a1fbc46b906d0d4544d624f8cf3064a224c89a5079801a002c00487930f5a28bc77089fea0e313f48c78a950012002c00682f7151a) (ReplayFast.packedGroup 6 0x1d34910c82f1d19487e4838b30a43b23e45984a4785f2291a90dc09b01320dec09d521989261ce290bc6691659485607285f8a2ef148c8bb852498fb109c909816918f9484e1bb833aa4230bbc441520f8f0e07b47068ae09e230fe4788511f98d6447a906c35b23e20d62905c01701d5482614287eaa4030cf419c81752401481e1828339240b0fd41fb806ca4070c1c381833d06721cec39e81750ada4806155806c9aa71e6c6a951a399ee253489286050c1a20ec44985b90b76468a892ccf7129a44928f4c5c123d147fe381873ea3e7174436381550cd947a631685f6a3cb15bc0bc806c945716f451551d9860a46228e7c3fb11b1472e46d88d707fa31ba8e4c5b118d94706640840b11b53a263fd8e88836b46dc23481b500d946de1768466a3631b3c8cac43711dd462e430843511d925964618964a3030bbc445517d91ee24145ec517b8eda1dac26d822f007d45e62e191951c11459e05e8f66946b2c340088013001e28d28a8c89f06ae0d6c0cd810ca25714948c0852081db02dc076510d82ea03a2851c5171be93c1602e805b08663c12847c49f1c6d421619e80b71b61098604e809904c222a412e447388e6443267ac07d00f601fc2d685c30c0a1ab45964009801233d283cc00922f141b6004917a99db0024676506b801245f2832c00922a1114e0048452a0ab00248c54c9b8012326a7ecc0091fb134160048d049b0300246c04e6b801239aa822c009214540fe004908e9b8700246e15009801242127e4c00920a93e9e00490449f3f00247cf4f9780123f227c4c00920113e1e0048fa6810700240414f6d80123e227a0c0091ed938560048f9681030024040403b801200ea582c009160902160048084807b002401e4e0780123e1a01fc009007d2bf60048afc9b1f00246c74ddd80123852412c0091049373e0048ddc9b9300247a04db1801236c26d3c0091c0d31be0048c6e92f300244bc4d6f801237226afc0091add339e0048dce995b00246564cab8012339a036c00900d932860048ca099030024640492d801232aa021c0d1035e00741f18119207e24b40214c8787a60c9a4fcc17902da0f32046c00913ee02344fc86371492290400d8979121229424fccc8711b6357c4fc89f71b4e006a7c5c56d0971369e44f881b193e369625c85fc811b00244fc89f7011a227c64385f902ea236a6afd1c913f1332e2b18546990f00244fc89f711aa381c00d49f993f2006a55ec63902692a86004889f15412ad62af854495630a747c54aa585460bd2550c62d1f0d27e64fc88d6952b05ac0ad49f9801227dc703800913ee29244bc8a5113f2240451f49f98012021434e86950a8a22744fb8e15053a1fac51e83fb13fa0f4c33a8a4912f229444fc80571523242452049f9801227e44638a4905ee00bc4f989ab14be3e242db86ad11de35cc20c8a2f200a1bcc4a34a8d851a0ab227ec4fd00352a2614d82869503100c0b988da89fb100c27e881d11b129f637689ea89fb100c27e88da94f305bc23544fd801213f41c78a41071627fc1b089f71b9e27e42018e1514ae16c446c906518de205451e8177140e082446186ed0f0a2a0419f4a3982e606ea4f0c16d02b913f64fb840309fa0bbc17688d9001231bc40a8f6302ee236a27ec0090806363c237408d98de006a032c7050ee5018e19d833f07260822030c379041100b62508499190d00ae0f581e5191100a63d0801a804f002401e803b05ee0be450689fc803b079c17d8324801b10cc005c37f06b900260058009001a007455e906d147200340058009004e29447f1844a804f007455e890115410076006800b00120074550802714822424558919314a1009e00e8a3900c600ac3cc844b1562212c4768ccb08860bc46cf401d94f2180427e800d00160024550801d148224240468ab114a20e041bf8d9d08663d9c476835f10a608ca00ec00d00160024013801b147229e4300801d09fa003400580090f5621144f088ab0e1e111431b88a111de1b2c2e94027952a00a451c8a790c02018c030802d004e003403288eb11da3e14665843d08661614364840d0a3a236c31b86a294732a5453c801d154a13f4006800b00122a4453e8a57238227e42db8d5f151a369c55a8fdf00522a8451c86ad12022af46d28a2f0dd6132c3bc8e2f1e0227b44f8882f1b6e324c4769167087a0e1c5448ae113fd36966af8a8d15422ac44808abd00ca35cc6d285850b5136966af8a8d1b4e2ad45508901157a2ac403187930056212c476888908860bc26afc009001a002c54a8a7d14ae47044fc8a91003a2a948d88a391abe0d841c1838106fe290451a89ff0f06229c0f680411496290c6bc894d048608445508a7909fa23f47568abd01e610cc1af4d5f801200340058a7d14ae36947ef8d5e9b4b002c004800d1abe29e430084fd0016473c456912b23d20d64558879323e129f6548801d154a0034005800914fa29043c18a79093e16bc54a8da506c2229c5228d550bbe369c52891b10702479451c4da5801a002c0048a7d1abf29040468aa09a4f349c2ef408d801a002c004890911fa023253ec01d154a127c53c85af001a002c00480291472357c53e8fd10eea2a8455890790f2628245088a2f129a0ea42658e2f0db613ea046ca51011a2af26afc00b001200340148a39003a2a9453c85af01a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c945a0809b169a33fc3468b390dd62ae45a28a670eee229c526895d1496324c7338b3d1cde027c04c8c83164207c4678871d0142124c24c85250a3a1ebc2608b110ea6243c56281e5046e2c5452a81191a3239a2641cb25168233fc3468b390dd62ae45a281f11c712ae604d8b4d1cce2ae464187ef1b2a22aa67fcb2516821a3459c86eb01362d345a48cff09f2346c6cac7750f56485c38e4d1b81362d34388809f013a22244228dea9a27240c5a24d0d81363b2c5a64ae9802a2ba267ac361115a3b2c58e836f1da532fe59485af09822cc403e807b00fe2ca427986050912121c77f4b19802a075c574c1cd1b61291e79c85da8d1b1a34590809b169a027c04e8d13168127de2e284a7065d1a363468b40865f17dc19785fc8d1b026c5a68e2d168a212c4fb8261013e0274444879716220dd43468773197e291a4b1c09b169a01ec03f89630b82170c36988ea948f027404f809b169a212c44487971622221c3f78e2d168a27dc1178a470e3e1c7471c81ed09262c9458a830312c617042e185c70b8a3db44754a4781362d347168b4516621bb459e8e67124f240c5a4468d80820dd44fb868d0982249c68d84fe924f13044fb849f124e2c924b1c7110e86258c52385f6924f09844538a4b148635e44a6824313c607b44934a47996e02824fbc09b169a1e0c9178b4493c72cc42e08cf5165124ae46b8b488d1b026c5a68e4d0d1a2d1410882611d361db2346ce5f163a026c5a684330c062d02335c4331bf517964258d948137026c7418b448137278c4958b25077a496c58e871100b6017c04d8ae924be17fc2fc85c50971026e4958b250c5a2ca404d89e31642496c58e88e313aa2c443c385e51682027c04e87931086222204dc9e3164224ac59283bd24b62c74471871104c2017c59c86eb0ef2497459492610bca026c00b85c7097217f405a88a081372ce492e8b2916621adc59084cb00fa01ec03f805f0cd6433c04d85ad113e170c2e28cf51e02495c4fb854512da20bc4b48ce11ca519ae5988d0d0d19026e31d925d00f6043459c8b2916621adc59084cb11c601fc36c83bd013a026c03e805b00be433c07485fd097212041c18d8908da2c640ad8a47118219ac64585b71659498692d8d431639497e7ee8db901d12ba600b85c715d149761de805b00be399431691e9207636e425c921d802e03a24f1c92b164a48745a08a0f13c548764958b251fb718dc7ed492b92562ce492d8b1d20fa2d02495cb4100fe01f403d925b163a48745a48d0d219e1bac04e809b070611b42378a4707a60fcc58c88ad11823ae43ba87ab16222c840f68ecd19e60da4504892b0b5e250a92dc901166125d64ba821ca4b31bac3a74eb1861601ec2e185c70b8a3ac44fb83d103aa0d5c1af83890219495e130807d00f601fc45f88a10b862cb292ac30322c5494e1858f0aa4a30734104524f94c625fc82e524d8ba2173c4fb524b890e13b2924c80511ad491e2db86bd1c5d491643587e68d1f1a3c24d85daa487026c04c805b027a04ec05880ee9f8f0d647e3835ca4831e34456523f83aa0f4291ec5cf114148ee21e8358a47303dc3608608a46f0dfc7624c9d8ba2327291ac1fd067d48ce075833ea463150c3344c638f22318a917ce2d168148b624188a0a4570cf40588db0a453122c279511ba23613ca913c695127948960ac83cea4471fc438f5217893e2c828dcc21512293e2e44e837f06b13c562db8f069e0703643224eff8d561ab490b4edb8b5e3c1a75dc63d0c6e03c274bc485097939860ac86709c87253471744f9813e02743f787f109f1369624284b89a7f027404d8e4284c33c7c5a48d3f168a0ef446b8ebb16823c7c5a48d3f168a0ef446b889b1de609845a68da510de22ac1978c83164a18dc70d85fc990738b459c805716523bcc6418b349b4b3c7c5a48d3f168a09845a68e2d16723bcc02b8b29166a0ef446b87ef11361ba404f809d11d6222435587750f562c842658da51c3617dc59285af093e181438e8db313d9386e2428f8a9b4b34fc5a28f1f169209845a680571652027404f88890eea3bcc7228b3484c33c7c5a48d3f168a3bcc59a8b3d077a235c3f786e9013e026402f88e3117a3bfc73087070e12340c76d8793065e02843b387651b4a2c9425e851f1642127c3918a09142209846a583a91622386c2f28b290c6a2cc4586890120a22c7436d8f0311cd098602e8917041a09826d2c89b0c6e3692730cf1f169234fc5a28eff11c63bcc59a83bd11ae1fbc46d809f013a01f403f8b3910da22243ba87ad0f562c445908e611652132c78f8b491a7e2d141de88d70fde226c2f28ca90926127c2fb8b249cc30f4c03e807b00fe2cc44808b1d1a1a0fcc81d90cf16322c34706c2f906d22b0a69fce9716823c7c5a4809f013a383459c8d3f102a235c44583530f422cc4590890924462c7269fce611e3e2d2449088d70fde236c1e98e671c1a3b2478a8b35167234fc44e889b0dd2027c04c807d00f601fc7558d192372433c58c82f915862c4465f871d0e3e124c05085f7164a38e459087af0a49383678f8b491a7e399c44e86e9013e027403e807b00ba01fc3a186fd0e1234444258b3512c60a243cb888711b62c443f783d31cbe2c747558d192372433c58c81ed1c1a285278fcf1f19fd488e75586e90efa132c4538a4b1926) (q (ReplayFast.packedGroup 6 0x16bc28c4eab8ac2151a74ecbb503da2dc274dc6730cd205b40ad4e9580ce1aa2745c0b902b53a0e3bc8be89cff016c00790649cd31bac7344e719852241c5e74e698e9a1dec5c24e679e6e2fd433f8c169cc71044339866902da15ac3544e5f844a0d5a72ec0d106ca46a272bc1bd037e05bc02281389ca705d420b4e4d870e0f440ea82329c9306746ca4e45888638b2720c6cd1ee138b642e88ec9c4b0b444334e2380b60044009800f149d386e29085230aca12f26f5c19b19a9376e02282669b3301141324d95859e2aa602d8aa89a93016c3678fab0022003c01e803b06bd00ae1b4802a9a2716c46894d418f7e3de269fc7f51d1521961878d4890c7016c0b4806c8d4b218c04588648d431a8403486a4828f16dc0a346e18f0e44d2015c7870dc1008e011802a805b008c0164d1b806e45fa689c2f922c1344601a901c9a1b1df47834cff85f246ea08ec639023933d65539028997f0d8c8f649bb86c626ea33dc817229111ee463867a800f11ec003447d88fa3f3a641c8c320412d362c98f9496931bcc7244b458ef6434a5a0c7091f312cf6386920880cb21540324b3986fe376a59ac30b22d92cc63808fe896530b1c8494b258b12492a396c72d1c352ac60ed8ab09513073c5444b218a42160c2924b1d80b600440078013145d2c5602d8011001e004c5284b119b322b12586c0b923f12b1602d800f0026004457e4ab9970e08a4622499d80b62672554c0111f91299e103873e94ab257c4f44a4787e6236a4fbc6891ab5278e1bb843306ad258e3d283bd86fa22b2047c01503fa36c202dcb31011e2c7402d89071691027e1be833a80b72d040478b1d00b62cd45988ef31cc5027618888a0811f0ef4047805b166a027c04e8ef116810d4e2e088a0811f2cc45a28f1f1692397404784931d560d4c1de88d686a719d41a992271c462c9452289539aaa38d249ec61311550986020836f048d023e047805b166a098439c83bd877a2d02047c05b166a023c74e8b44925712342a2408f811e2d02493c30b087a0d5a047c3bd1d062d344938e7f1692235c46c808f1e0a23ba493cb3100b62cd41de82610e7e07f4495893d11ae249a495c261249a3b92491c303020a0dec1ad4921802a03a21dec05b166a20541de468d860636c4915801524190ef678f8b4881371e7c690407f9dd6228203ec0e507220cf203dc3790671017e1ce88b080bb0c2c029405b80ba017c02d8b0d01362d34598807d00f601fc1de8b490d1a433c5a08e2d1a361eb43d58b3916222c844878a111ac2248431d8635164a2aa4594492180be0ef43468b4900b62c34598892124860e6c4838b1c9243017c02d8fdf16191a361de8b4900ba026c5a6805f00b62c34598892319322c9431a863d0d122ca459085af0a321a321dec05f01362d345a08057165238b459c8e6700b62c341de8b110ef6391467e43bd80be016c586839d1d29017602f83bd0fde0174495468da45e2ce227cc1cf04111356062834081330a143f3405f968a026c5a680990eea254c02f4099968a2cc404c8926865f17246a04099968a02645a041f19aaa36cc52340a184420d5a04cc0991672026c5a68d110f2a2c8404e809f1096221c3f78e67167a1bb4388892103e229146d9871d1c721c7c2498b25014217dc44f896283e32cc4712807d00f601fc8678e41114d02663a1809b169a399c59e86ed0e22248402d8b0d013e02640f88a45148636cc4a6832f1642135459288d70fde1c7438f8493014214742928cbf0f5e2c444878b15020a486a197c09b169a399c0f88a43129a29146d98b3d0dda1c4449088d70fde1c7471c8493164a0cbc4f185c109962ca20f8c09b169a2cc44538eab1cad017e68d8b4080b7026c5a68b3100b62d244818b45120e3c7202ec09b169a13e45a0405b80be3304525868d1672016c5a2877714ce229a02dc09b169a1c44490805d00b6343446d8cf5168227dc206807f00fa01ec86783d301362d3402f8a130dc63ae47828b1103da07c24fbc09b169a2d0402b8b291cce1a3459c891716221dec7228d1e83e30984190832905ee03444508b250b823ac202fc68d16721bac5a08ab900be2d2404d8b4d09f23f8468d405f95722d245a08b3100fa01ec03f8d1b00be433c0f68b110f5a344a02fc68d16721bac55c8b491682026c5a68a55163a13e468d87750e3a124c02f81f116622b14689884504c201ec02d807f077a47a44758dad0da63df42e189f70ce12b161f68d3e94ab2ae490f8b4893ef09842e185431ce120ae21688ec80bf2ae45a480a100be2cc41de8d1280bf2ae45a48b3d0fe207c45a0868d16721bac388809f013201fc02f8b2113ee346c3ba8a550e39017e55c8b49167a1fc4388805f00ba20ac0f88b410d1a2ce43758b31013e027403e807b00fe1de438e8493065e16b42e085c316522cb43568ee71e0d2ae60f88b410d1a2ce4375809b169a1c44598807d00f601fc4908e6711ae1fbc26a8b210ef21c74249832f0b5a17042e18b29165a1b4c35688eb105e3c1a26ac09b169a1c4449088d70fde399c59c84d5014218dc5a2877719e1135655c87111242235c3f78b390dd6027c04c88ab0a4a3b8c5a2849309aa1c7255cc7111242026c5a68e6713ee235c3f78b390dd6027c04c807f0eea33c438e80a114ab124c88d851c83e31c4467f89211662) (ReplayFast.packedGroup 6 0xb0c443530f8a4e1942986c19f0b260b44985c00f002628fa852c593033e0b4400841ab83564292984c1090b9a18a2983c431133a0c0c1bb842f1cfe0d6a97dc01125f5215e42c88571cfd4c16426884f1cfd4c0e4448881054a0bc2980c6cf021611140438ec10ed23eac31485cd01014bfe42588f0a5fb0c0c1bc8ec4a5f7139c274800f007d4be6009800f0022297a97bc30306f24b2a97ac90916294bce00792f18022006a804c231201218a28f0c4010375140e27f91e10a050bd6132826305420bd2977c30306f2397a976c7090e0e00ea975cdb101d64ba6033820896231db41188b10a5cf0a8417952e58b0613aa971c1fd06794b86118844306ad4b7e42f88611cfd3eae7d585cb0c514b7621e88f4a5b716bc64552d985820bca96bc56f25ae11ac2338173073601b414f8efd07994b5e2b782a500da05b44fc83cb057e0c44179880505114b561cc846708d20ba40b9806ca25b1fa43f281dd050d155e2ab912ca5a710dc47652d199a623b44288e7ea59b235496652cf81c20cea966c33b01c231ba965c22906b5195e33f8656a59310041ff806ca58f15b403652c58b86382433481510a7601b2961c89b0fda2b3459452c194fe326431e87b6a57f0e241c380469ddf18b477752bd8f6218dc1c388b0a57723144618bb0a557369c95592b89b5f18dc6d752b991b2235c95bc69d20d537ee1148433001a37ec080889d18f6338c6c352b5853a0a2a959c4431fc14ac60fb873ca55f07d419c52ad91b6235c955c81b20d54aa657086eb1ad93fbe3b68fef0edd4a9e25a92a583fa1cfa94cd29918254a8e0ce819f1d810a061408010a5432f1c4848c06a53f1b4c47a529d90c223b2949c22f04421eea7ced2930812102c7ce5293913e0cfc94985ed2537114c46f52999206301a94bc3cf032e057294ac43900214a4e44f80e7067d0fbe1f883ef00d94a463c78b10a51f237c946c3fd07f601b2945c8db11ae0ff422952898a52325a7cec89b00da114c7ce5287a396369c1fd8ddca50b212c60752838d7a3c1a940c4cb191549fe0ae806d032e0fec13c83c8a4fb49f45bf877f186949f63bb8785170106d661786771841016e02d81b4a3cb016c8f2520180b64802903c05b240d472e02d91caa407016c901400980b6002283cc05b20f141b602d906c99db016c676506b80b641aa832c05b20c9114e02d8452a0ab016c82a4c9b80b6326a7ecc05b1fb1341602d8d049b03016c6c04e6b80b639aa822c05b20891aee02d86ba9b87016c6e1500980b640227d3c05b1f4d3e7e02d8f9e9f2f016c7cb4f8980b63e227c3c05b1f0d385602d8e148023016c008400f80b6003a009c05b00253eae02d8faa9bbb016c6ee482580b620926e7c05b1b9d372602d8dc8993f016c64f4da780b6369a637c05b18dd25e602d89789adf016c6b74df780b637da6afc05b1abd339e02d8ce6995b016c6564cef80b633ba671c05b19c532ae02d8caa808f016c023404980b6012266ac05b19a901b602d806c9943016c6504c8180b63202496c05b125927861e783c9032e278293dc795109a137e26f8770a4f3016c554800f0026004401f8770a4ef1bac3bb871c9c230e147085275900a1fa2939c05b0d2e1a4c0365271913e17142e3833d03ea00ea937c0e502e205cc8c4889f0bf1488e3769222a4db0a9c106526b82d60572934c36522a9499e38487071481499602d906b11b20aa419f50c780b6004c8634e2b80b61b243658e2aa4bb016c92e86cf0d9a003a931c6ab11dd498672a8c9505f626ea92ec05b0d9e1b340088fab1481496e4768d9506bd495e02d820322de1cf42b69200a40b016c902524d85560aa41a0524b81c20e347b1524380b61e6428f851b0c7a011a917c05b19021f9a864c05b00264322913c05b20d6205476e4deb80b60d6c3b78deb0ed9487e2c685c90ce60cbc334921b82da3a2a90bcc53120630b2904c90517a53d160cf8f44a3f313242cc8500a3db0c3c00a8d0706fa02c457651c18d2619c28ddd14918ba22e46125149916a22fc611513598aa434e45a8c5680c3016c872914910162354640881302da05dc89a830521a60f3c19f828500c144d68729149100a446c89a517f8fd61f941658286a293016c8a488d907f2439488d8fb117821024835856102f245fa8d4c05b0022003c00989fca293016c872911b07423f348a4840920d605e446a856122fd45b63f2916d0fd145fe89a805b108a38543f488ed22db1c348b0c2c9050d4526872911b0742236440291359776231c60f511b80b61a6434d906b1935439602d91c111ad434e02d83f91936236c0bb833aa07f016c81f50d180b6205476e8d04a16b016c25990b50e721cf4794856f055201b2459c39911653bee77d860ca127227444d819d21c940a62c484870a8926fe3ce89bea04304241af501d83ee3e6a7f4c01702193f8643088f49d1706547454fcf8f161db27e4c78f0ed93e660a883ce9f2b13743104f7990622e7a6ccc7af1b313dc62228443219d26164c28e4e85c30b844434f6d8dda31b279cc19b0185096602d8259008d3cde2c090d09e3f08946fd4ecb893e3b2a78ec9e714c2239a782c38306ad3bfe2a184ea9de7127c2d786eb09961de477889ed142e38bc472874c9de336cc6aa871d119a176a773c7f119513b8e24f8ed389963b2e3bc8ca89d63))) (q (q (ReplayFast.packedGroup 6 0x5c58053e78a2a159425f537b80d201ac20950f98a1211fc25d4cb9a6f632e487c93e925294dee65c90f927d20044164899d27ce1c0c39a937aa7db314c62a88f718ad4fae30b84eaa7d3067c0cb8e08a7cf4f9c38693dca7cf021c87c85c3003200549ac815b27ae4f960349391a6f212e287cccb9003243e49c887030e6a4f849f2801102ae067c3378ccf0a760a1425b87e70f1e1e8443553e586220b349f1c27f03bd4f8621f844100214e4687c8cb908224e440cf9294a7274e4c62a53db9eea31529e0c89b11be0ee433853918cde055c94a5253a7224f0287cc019002a494c44d8729097a104403490f90cd1494e65c93db24a61e943d09388a7bf3dac4608bbea7bb0b4416487e6a6f70c340ef525399724f6c28a85090032124c25e841127b201a49bd9252a7834f0462e537b802a056c00882c305a219c44438b410b5a235c0f0877526f54f6e00c84bb096e1c0c39a80690abe494e92993d9833e065c3375253802a00444ce815b059219c444f81de998b11142218010997333149298cb90a2e02242e1801522f217e49ebc16902b532e69298cb90b8643a284dc58d110d32e60448cc524a6006400a84b900d2056c8bc4b4991f2426c65c8b489d2730546248e9317dd4f167bd93c527ab23e461353d3973223e45d353798a2e17e24a8c2f912a14c5618688a0a4a73314045808900324de4381873524a614cc2c6858b222612dc3d088eb262a111a09dc139027605bc07753d18de61d3a9e4cbfd0b5e303a9e3c5c90c41494e9bc93c724a6235c9c1c79f2731494e66293790112022c9e384470e6a1c0c92993830b261f949e484b1262b4c549bb53cfa5924f361bb8338a7972ebc2d78baca7930c3400c84b725264f229c1c089002a19bc0ad816b27054f260ef806b0515494e0448cc50116494c9e3d3790e6a1c0c6628089003200549ce815b00d205ac46f9113096e4ec63d09376a6f3331404580890032005425e8411097601a428b815b273a111c6a19378a7034e045fb5379998a00649bc9388a73b1b2433753798822022c044937324a7111c67393b8998b0c4492985c3198a494c9ce801926f21eac25c806b0abe15949d8509ba1364e6c4d68a190e422d229d8c5c30cd2164c21393b0a137298c47388f921354ec63d6808b27614f169cd93c4969330dc6048c3517c6132c5a453c58e4235049e1cb9f03da2e0a9e0c8b5117a313a9ddc45f110d4ede1c69188a6f3494c8bc83b9087a237c9df50bda17a3132947cc37106230d2929d39d0032494c3d5879f0975494e9ce801927761e843d184b700d615949db939d27764a3c3d086c910a2494c9bc53bba73a006425e84bb00d615943d793b700324e742089373251f4a3c9df53b9a7724ece9d993baa77f109c8bed17d277b3164618890917ad4dce364885126e54ede2c993b6a777316447e8c30a77330cc62d890318b94ede04593b5884e4ec29d9c8f711f230ba9d8c2f1110d4ebe19c833f06f603aa957c393255d4eb61c98338a757317460986b718614e169c28c08a753315c60786b718594e9e38488a0a74b1d545f384cb18194e8e60793a198ae310c6258ff9106246629cfc6051ff33fe4621539d887a4e5c46b8c54a737286c61b86f318694e6662a939798ae4e5647c8c2ca727315c47d8bd2a71f4e3c60a5391916a22dc628538f98662a14601538d967a1a942ca52538e06494a9c5cc110d6e30ba9c4c8d726ed4e1e3448c2ca70b1adc613538391be4dda9c0c689184d4dfe19c833f072203aa9becde126ed4dee62a8c4318722ff461686eb0d1227aa947d37b0a664a3a9bdc66f0772237a9bcc7350e060c4400c84b70abe15943378595078a13bc3b181dea6ef485c62a53758d122f2a9b9c6690b8612f425d85650a1216529b8c51326df159425b536d86c20d6a70ac06d0a7638527ccd2051f314dae0cd819507a14da6623867f183513ee26585af09f60ea44b4536780d201ac20a45538aa642ca9b2c1ed06c6090a918c5cf246136d61b68db4a6c7085c41a874ea6170044985536185c64d7e217846ca6bb32b4202869b14e2109c0ab935b88ce11ac1c081baa6b3170c8bc8ccf0ce14d5e34a85c3208a235c405845302d605d48bc8671199e17f29aac88711020afc14c87a305e145f68be8bd511f6316a9a9ce350bb616c460252cf80da4b2496753519bce18829a7c30112854d3642a88f4a697227419e534983ee33929a3c1ff06814d1637e87910ed93f2e0a08fcaa6871b3c3668aa8a5231bf4948534183320c2c1e88f45053a0a22942d28511da10cc950533f985a19e460f530d8d9e1b3499e8231261a227418693210ee54c36118835f261a187c5a0533d861e003c1189020a677003c00d5339861a020299bc8d711b6101c2295335820a0e041ae4f9590a623b2315c62b1f294cce024825ca663110c2228012a65f17ec79480e8a65b08941ae532b8bfa04842fb4c7b8f3a136c63d532985c609727d5c01309c63eaa84bd0970bbd4c9e222810706bd137e42f84dea64b1114991c10106b9344e0688ba91a262f5a990c4e7007d4c7e08592dea63b004c00d530da3d60d7c81092df25da4c5c01d51eb888a47aa852d0a526194c6e6ca876e98c71bf46315319821610c41af52fb89d210c421792faa62f139c3b953159abe2382989c10925d948de6f59236a623) (ReplayFast.packedGroup 6 0x12fc6f88411116a500a580c4111be2005c09a85cf0ce522d600b81350b9e19cc1e0c6c9266104d60b6819702b500a665c8135005222d439493dd16922c0425685c327d2429476c941d010a4ee43cf878d10d61f9c1e08052a14b170c76c88e90fce0f044504ed98b8638241e180529693436c1fd83fd076e01b42af87ea960322d49e08b010f4a4ee2580cb01005204d445a872927ba4f04a0c93790b263b649dc4b01826a22d40148cb9246232745a48b009eab481419f48b580523d542e188b511be0fec1fe83b9222a01b245ad4291eaa4fa401493bb285a507409a8cb90eea22d42538fe3277122d69f4941d0d56170c20c912126f219c44178593214a0f140098e23116a1fac51d93b90dd21c1458e88e714c6286403b93c525f150a67aa93e900524eeca16941d026a32e447486c918d64de489088d7285250be88f8e22a85b10e401453bb9eaa4fa42e18029026a32e49188c9d1c1219a404180850772448446f8e23278228fc00d87ab27754f0621e80289eab00a409a8cb908224f647308b011eaa4de44748593002650b49e087eb076e237aa16c4bb010a4ee4a15c7ab0f3221aa9bcc7e50fd2226c1e286709eab0b446358082960319a4337889b078a1faa014c8d7160200a42568cb927d204d439493dd1eaa2d340078a4f26f24ee43cf9396a6f300a49f4813516021ca49ee8cb9095a3d545a6800f11d21f9c9f982870532221c00d4f558b864f7470486691eaa056c2a0806702d6458446f87e7149e4de451f88f714823b663cf8ed8a6f33d548e84029826a2c0439493dd19724de40cf8b4d0026003c0148a7aa82b1724a0a5379826a2c0439493dd197248c453d87a11a3a006c7aac5d11eaa003a68ec197010217443364a7ba83229ec25b4b4980525062580c8d71a3a32e409a8b0127d2170ca13942b002e003c8bc859327ae4de45a4542b9a3a32e409a8b0127d250ac2e1942d0a2e129ca0a8f40a85b4484338815b00d2019c6d2917ea857347465c813516024fa42e18c7f1c4632e409a8b0127d234742e18c7f0026003ca1388e91692447ca14cfe31481447e009890322d12d2688f8b490971509e2e186690cda44849eb93789a3b32e409a8b0127d2170c04582d104ee31ac88f80830a2e14242fc93d70162382468e84430db12c0620893d904ee2c049fd8669169a164c74b8b4980d645b2580c4111602004c33884bd113629ee035917e84ef0b4413b916c826b235c5a481350e5229ec2e1935927cb0f0c4504a7b99722d2439a813514f64f94a13879f0f4a50649cc8e6127fa4c72a13c1352847109ca115425993a4ed43344a7b81160b2416193f1199e39843388083077205442558a7aa84710f48be541d801e162c730c5d11cc104d646b813499db0c0c1bb8ced067113ee5e08c5118062fbc5d38c49182a0be437984fa826b04d45a49383283950864348ac4a83b04d49dc54198abe120425b41358866235c09a4a7b855a01b209ac135169229ec3cf939294f704d48be4001800229ea09acb490e5232e409a84ad0b864d649ab88a1017e506209acb490e6a1ca465c81350d92333ca0e879f283e228433880bf1efa01a49989112a83f173ca06541d826a4f9436488d708864cc47119169120638aaa0cca51149e241c52453e58112333c9ec4e1385f20f541d8413596921cd43948cb9088a384c44f85cf0ba200f401c803b276a0d6c33793d702b601a40b58167096e444c19f85170f5204d41cf4e13914219b433480bf27692d2670985c3169232e49ac8159276a19a41dc88df07864f92a0bc8870f654f9621e85c3277222842428f41278b18b470353b5999e12040424b4991ae4ed45a493989d3b3a745c64f799ef22e729ddc8f7218d4e462658ca8a24f0ddc5764b49a7ca4ed47c78e1327d21064249877527221aaca0b85170be6506436c85930b0a4eec9dc87ad0f2618ec44382ed08b63d8c5a48c4f18ba304c6238bed1062239c8938a6296934f149e98a09142633dc3718b49283730fc5e08b6d17160da457a54198c5a4ee2a0bcd43277150563618013001e381a9f2d3b527ca4e62a09c387115d4f9670993e9276a111c16882c301164f92a08c47f09d5503e05c810ca813313c4188c46a7cb4fcc44353b59c26170c9ac819727ae4ed436484430026003c9f2815aa7eb2f4c4838c2ca7e714542b285a8a76b384c9c8d359032e4f5c2e186690abe12049c84e1391ae4fcc7098cb9276a5024185940f0b9e4fd2a07c4bb0f321c3c247940d8ba2006aa05c03b24194ed665c8e1327e6502420893d927ce1eac3d684bb097e173c009806b0cd2164c9da5409a77e10449ec842d27fa2c54009800f1c4612ec4828fe3218d4fce21c8e1399724fcc46b8e12a80f315ca02cc5327ff23f461653ef8606366a709c41127b243e43ba8e1327fe4fbca01d3b928031eac9cc53ff882219c433785cf0b9217447a04e1388224ff42498b011c254ff6364866927f7173c2e880849c274e74338866f0026003c4ce8e23113616b44748a5722d228f450387730d12384c6a04b018026003c58084bca7f3132c96d53f391ae4fca9fbd3f7118222f45dc53f79782231462853f3a7e610bc9fb53d781664f5a9fbc44327254fd624288a09f1f3e3c5df88c5189d4fce16182d127ce221a9f8c5cf0ba2020a739ce730c321b629f7c4bb097e)) (q (ReplayFast.packedGroup 6 0x4d64a2e85f8a8e31634667546f908a4ee2a36c3dd07650a0638682810fcd51ae31288a102121c3401d54698cd2517433854679d1a4ef2a32cc13188e38bc5f6546386b20d5c01d822b1cfd4eee9dd9461a8aa235aa2fd359223251760cc93d6a8b7516c3dc8379279e09341ae545b91421d741af4ecf9d9e239a832c00f20ca2aa41af53bba7764ee2a2cd121097215ac334545783da2e92a2ac6951be1514e1738886a8a31b2436593c4a89f003c0ad544d8cd2509c0448ccea77700a447786cb0d92513474688531b2a39fc1af8ce72775513601488ef0d961b247ca8b1522d2242471553bba7760c341878a410106020488f8a4e8783310c4188c4a80530f040149445890a22d62e7848e805300a42b588b50782511439487352226512e2e1848ea8930c4ca23c31100355116014856b116a4db41e084bd0d2a10f49cc536d8f3e1eac25c48b5878200a49b69115116942c621c830b2161510e339816d0d514db601483c1277e4db2a11cdc328654db61e0936d27da10b4580536d80524db41e086952845510613e87eaa6db4db41e08029277f473c656536d87824db4240847f27ce4efc21f844100261b244288594a87f1a549bb5077a0ee302245ac8b527714db61e08427005222d49b6869522f94ef69de943da87a2f544838c2ea87b240c4828bcaa78f1b149e34f55860a3d529b6c029078237c46fa87a126d950ee13c801aa8734f7413e94378fce1fac2a0886aa6db4db46f85435833639fa9b6d377222b32b4548c3fb208922d621e83c08cc31b1454843c1805215ac1e087290e6a22d49ee866126da44543cf91130d2a4e629b6c01919722d340cf8012a14717bc85151158cc20f0401494032229482601c825ca22b37d43d090ffa77235bca194661916a0f043948735005215ac4748cb90cc21e7c88985c311423b66186920891d3197447487e48cc300a445a8cb907821ca433085c327ba111421988a127760c3c87f90c7121245a265cc5cf1971198676c88b507821ca49ee80290cea124c3ba8df50f52445444f85d10cc21f9442d8445198a365473f92f9218e4db48528a56a22b4f7433a8493088a10cc45093bb061a0c3c87f92f92192431c52b837121493b6645a83c10e524f7401485c9114232e454885ef24e6188c0cd80bb04f600ea65cc0170a863b62548cdf5214614249e348b5878222d45488cb9222a50d40cf86d90116111c6b79382a86b1e7c0cf86c3002610bca19cc57185a4e7e4808bd2a22b32e41e088b5033e44549dc86d9011635bc223511599722a4445a819f0d86004c9f9842f2622445462b4cb987822a4425684a908fe22d40cf80290d561ca433a84930d8a23a4364899d00264fcc3b9931117fa303c2d78e3513be25349cf4a9180520f04548869519724e0c65c802928062a4265cc029152249cc2f783c1116a196c39486c911424fcc65c88af0686228265cc8e919723314904c30f003532e60cf87492622003c8b492f5218d2a4645a80290cb60f0439a87290ad619d43ba8df52146444c28487a90f422a449f68cb9241150a660085af18252a4633a86c524124dda45ac029116a005c2e78a90a7832ffc5de8c4d182231145d185af1c6a1bcc17c913e9ea705dc0bc833e916b00a47a98695116a4f049cc53cf86f235a29e0c8b500523d4c1e0879f280522d60148f530782170c394844311693d4e1e087350e5200a42b586750eea37d485191130a121ea43d08f5327da4f1c904cd6f224d44e618193ce9ea715ac88993c71ea619d42199127892600245fe8c5325423ecc852ccbd1c693d4e2b5911308662c06629920918a928ce1bd8d68916b42949dd88a0878300a41e088b5033e197413b8a3318d6164c0094a33878200a445a865d04ee067c519927304f61a542b584b916024e640cf8e738d924cea580c7ab27721b247394a338ad637c474b8019169a004a45ac029116a2c0434a8a33224e4e6213dc27b00221c347a951278d2a1eac9dc4fe38606449a519c029078222d458084a70a2a15ac89c8fe3146649ca9bcc3dd07ae2e3a519c445088628cc42d905f998a4cea519ca3320be4cea7f1c99f078139ce22284431c46003c8b48903218d22d62b58fe3097d0f0601483c10bde22d49e0819f28524de4a1493c1033e00a445a83c10bde170c2b591390d8639cc3125401a5920cea988c2d126214f0645a802907821a54a149401278150c6a168c3112022f5aa16c8fb11f22f2aa14c3c1116a00a4a01c69527714f06014856b07823f8e2e191210972005c76c48b580520f0434a856b116a067c47486c927e64f04a018013001e00447f184b8a8070b0c21a888727d34fd462a53c18d9223a40cf93c1278b388c88f8e2aa7830b0c4439376916b0f042e18029116a005c548c4811db122d61e085c3152200a434b856b0972110c85288b50f3223ac2c686731222056a9ddc30d061e021245ac8b511d6217c2c68ec91db142965488ccf001e3b6609a8672952302240cb8ccf0ce522d621988a1061a0c3c87f8a9114910f06014856b082243e49f38df11d2e12fc00b85cf0a2e04d445a8673033e0f048528ed926f31b640458d43088d3b6676c8624a14b0f040cf8cad0b9e429400984470b261d24a03511597a623fc62950a5833e022c65c86d89db30d444504cb99e160d443124b498b5e27aa45ac0290ad6) (ReplayFast.packedGroup 6 0x335ca284a7b81060214040942090c70a141e8425b82ce00a4182886304b615ac2fa9273240a3c6c7aa425b90c6170c0b3830504b63e7c53d85170be622a489084b9067a2284730806b03a6466c1044a7b90c6170c2fc80df02ce096c7cf8305005229ec8909459223e1b0c9da511f84b6059c43185c31f3e485401485f914f6448406f93931af529ee06f80e7060a12bc3d58a7a9f3f0c1412ec7291141096e0b38de110c6170c182802904b6145c2f9825d224239847cf911f0076516a88fc5c3060a4e9a7cfc7b91f3e07d4a424f9fa79e1ee26facbcd0fe22f4212ec735096a3d5212dc1671bc2218c2e180290bf2039c06f825b1d8637d489090e3091e1c24933808304b937d618284af240a01b41e482b304f209d40ab8a4104bb293c042911e84b7218c2e185f901be059c6f0948502ce218c2e180291bc248542fc80e701be3e7c9be855f0cd212bc02487b921c615946fa830503ea09743618593272650ec19c825b282d50ee3dc8335282e093c1ae537d860a48149be806c9f3f37d418287290e6a12d47cf920526fb0f2413c94849beb0c146fa8305096a29ea12ec30503ea004413f821f05ca0f2419a825c9beb1ecc2578a7ba40a01b4a1d83c890c7059c0148a7b0ad637c46fa92050f420acc0ac886294f7059c182802914f6145c25d87291e161cd431f864111520cf40908d7aa2b70cfc098833894f7059c0148a7b1cc237848ad84bd097601a49be87ab003652dc1f693e8a96f0c141e481cf1a2d52d63448bfaa90730f44818c26a6fb059c6f093b922b600a40b38a7b1bc239849be9485060a4dcca41801104fe0f241f693bca92f293c4818a48a2b7347c8ad54619ff2182a9f1cb3d00354ed66bd837d292e518a919d3e30021456e0b3802914f637849be8e610e6a1e8425b8069277a0c141f6915b24654e1e3f2947d10d54df69be816690c71cd418284b1240a3d541e482b32876218a53dc3050abe1044902873507920acc7aa815910c609f413c93b482cf3b64a308a7b02ce4e1ca58c79327314e4ea4b810ca70f059c9c385c31db229ec9c987ab26da4484034806b0ad652c431686690ce2438c7be86d9002a2444045884729693dce0458f72a96b0a1c3f454b18b8651a42fc54af84620d5aa54d47f24194e1e0b38ed90976145c6a181671db212ec3d593869db33b649ab8ed902ce1e946fa88d6a72729ec9cc538794f64e4a76cc167270629ee0b380291db229ec3c68799224212e425d80690ad6170c33088a10eb223b276cc1670d76235c46c856b1be232b41538729222529ee014816714f63b64a5485171a864e1a3eec7dd114152a62e191210972516403491c10d961b247be944f1c5a24429c3c167005229ec76c9386a77730d45c08bcf15c22e729c3c7b127764e1c2498bbb1886452e61c8b8517a62e840f6914b15c14eee2e187ab26da23bc8908069238223b436586c910a6513a9c3c5c3270e448425c87b700d215ac9bd83930cc251a419d53878f62170c9c385f527630c0c1be8d691142074c57653878a2e170ca2685f91ede037c00d4ed982ce29ec2e1872911421e7c76c4a7b8052059c53d84bd097601a403585170f561ec49f48db911de23b49b386cb235a119c235839b0375449e0f68b4894f7059c01487290e6a1e7c3d291131bea50640348661114223bc47686cb0d92521c53d88669e1f4e1c62a4d17867e0ce41ca80ea8cc3227c33890e31e1d059e9dd81671a2e1a546fa87a121fe4eec0b38d170d2a37d43d087a90cea1dd46b78661224d345e9dd8d170f164dda68bd3b902ce428c2b593bb00521dd49d884b30d2e49cca549377277a1e8ca57882f10a62114a5892c91a2e38ac4774d17a96a240c6238c1317122fb46278d17174952d65f08c07185230ac5be8d17173152ce4898c4ea9630bb423594ad08cd52be3a488f10b0a4fcaa56c38129573e846ce54a9a78e3c342c884eca7634ec46fa54a7820239fa0b3c8d702cd345e379836b0996345a08fc357023e0d7aa52c66f02b6174433454a3955239fc1ae54a18b1e13b2a4fc5d12915527605c803a8473172411c5497833a525a9c5d38b18b5526e0ca8628a93323e45d95497832a19ba846d08d1805059e0b393b8a6ab4d543f3549585d211aa22cc54108b101ee181807aa92736541ae54918cda19c43648ccea91f30a403b8be082cf235c0b3548b913e0d7c554948d0079059e0148167056f1b2c477427387660ec415b8272a8db22eca3654838d96503a63fc84511e1059e0b3937685030dfc5824167a906170c0b38c7f27e64eec394884505021f9c443935505da0b9c1434167a776520c2e1935902ce522a7a3c16b1e8d522e39488a1017e0c3400d4167a9064d642e193bb0e5200a49de88a111da3c3c43b816b02ce11aaa41c02929061744477948b26ed523644f822b06bd522e36488ed10a6431c8b489031c4552265fc8bf11c5e2f6aa43c89f1f364fc253cc17514f152165278a491206290253dd41914f651f40085483a6ee4eec39487a1283212dc33880691e1e2282a40cac516822bf2a3fc0b100754eeea3093baa8fb1f9416587eaa8f7304c6008ba51afe2daa0f9c1f303bd51e6043886aa6730c3c99c540f805223ba832d065044a0d5c1af8385281d51de43082270ee551d647a94710cd151ce0ff8338a7774eec9bb544da89a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b2436588ed097612fc25e87b100264f0c42e800927363bea25dd1d10d921b2c01480e904b623b4417856b02ce097435587750e521cd43d291130026217425d53c38d524fa4033817302f251128e8c25b01d215ac0b3918f84ba447ea11939884bb1e7c3d584be82cf096c074856b005217bc34a825d02ce1b1416fcd431f3509763c687990f2612e48c7939882cf03a434a92730d2e17bc12d865f0ad600a416f88af23a24fa412e8fdd07323e843db84a702ce447c1f7829908d547468e8936c85bf03a434a927304b619742b580291f364e6416f8f7305da1eac6d2941727e61b643a4819310da11ac8ccc29d0fd5447e1f783cc9df7290460742e185c230da520cb8517fa30e48938ba0897712ec607465b9226132c77d44bb9896310c9e48ff92331097607492730052197c32d825d095a059c520911e85c34f0c4f542df81d2197c01484ad24e6059c520917306263d0212dc2e101d212ec34d8cad04b615ac014911505be501c8c7c6c90d964a7400942df8f6a314c9ff8c570d921b2c00982df208e357c235918f08cd44566b790a398a6411e616890917a50b8625d82e11efb339c5174ccd87f63332170c0e9097632b412d86c90d964fcc009885305c1297e18193ae8977096c9dc86cb0975096e074802902ce096c88a945484b715ac32d825b097a12dc12e87a12891096e32f90a30cb649cc52091730626096a520c31104f20f4212dc08328a22902074c0e90b9e120446b825b0cd114269c68ba484b7411c0748481090a096c284802914be3df49fc544588d646b44764f7d8b9e524400b8c5527ea0e0c7be53f9a08e4e629f1c6c30d8e004a9e3c59310d14ed618288a0a71b2fb46008b89187a30c40158b6aa71352d46155373a6e63ddc5cf53739eee41245c1535587920afc233504791ae297c28480e90052411a922c2e708d5411e8e88f9b0902173c00b8383208d474636486cb11da214c00950478ce23df67a38f7c9f3750c462e8c33120e2f62685cf071869335e5f18bf718124fe461a4a5fa88a03a2284c0e90902173c33488d70a1128be5178c5b17aa24046174a2f945e23fc47e8bca945f30cc4848bd88fc321848704515972607b45bb42199a160862284c0e90902173c87193b909774ddc3648013277a4fcca1d4459a40a0f221ddc5af1c5d096e2e790e308b251f400940e98052335c28488d701d219a42af936d11de4e62074c1670a12235c66b825b0052124c1dd90471cc219c4871815101d21b2436288ed1b2a28bc18893a70022097413f8cd307924fa445081d30976145c6a144bb94be12ea074c8d72732059c66b850904b6235c1dd90471cc22924188867102a2438c014879f0f564db425d806b0aca3e6c1e4841701d2164c247888703b211841ab43bb8052059c92283bb0a2a474447643bb8052059c922850926aa0eec3f053558f3e1eac8908e611493293c51f88f914914cce62588bd18ad297e25c87b700d6105c7ee82e307324cca074cfdd01d2399436c4a2f947a293c52f801b0eea1e7c3d58793140e28ec51788ed0fe2132c4178ca89f3707742474a419c0e3d021ddc02902ce49149c68a410052059c922850919ae162c3f191210f320eec4504a418052059c922850919ae1ca43c684590776014a3f0d373271914269c4802902ce335c28487e114823e6c33883bf0fd2235ca374f9b8abe104483683ef27792906014816719ae14243f0872911ae3e6c9aa917d0abe0fba3f0cf1311c21f8464e8a41149e23dc63f8a3e8fc33c4c3f08e6129091f8633383cd0fc223b49dc5245967a199c43147e3913a199c3f14f1386223c4a1ddc3130776020c92253738cce447c1e553558ce20efc3f54f9b99ae1ca422c8167108a1f9c9f9827d1c2a0fc49aa48638622218a28ac6cb062605648ea941c8a13235c9dc93b527c6335c0b380292922055c28485150f5e44849b9801110a609fc10f82e505a51456284816719ae4ed49f18f9b04b600a43dc8515278e235ca48815106225144429827f079250ec1708416a877214ca2953c799ae00a4a3a450982ce335ca488157276a0c449f18f9b00521ed43d985170a124f1ca3a86c920c9505e2c28593110d4f8e0b38cd70e5202749daccd702ce50948238e61276a29048e59496a37346e449953b582ce335ca129047271b398400d537d82ae0f42933c31311413e6e66b8f9b02ce1c14247511f8626006a7cdd11f02ce3e6c3ca84bb0052180c9dc906d11c13e6e66b81671f364d640ac801b23371c2404e50f98b1e164c3b94f9ba23e335c0b3825b097a12ec20890f900d61e7473090e30cd2083c7cd88d727d93e6e364919b113a3e6a8cdc01b0e1248cc3b09480a23f059c66b8729091d3e7e1888a7a9f37511c4504cd782ce170c2e88cd7223e12ec20887ab27c6235c2e18cd71f3e3e6c88f84bd00d6096c25d87b1041e1eac28b806921f210449f385d1113e059c014801b24ce0f2c0ab919aa4cf350c20b4f9b99ae170c88f84bb0f621eac25e806b1f3e096c014820f0ba2227c44d8f9b0035447e2e18cd70ba2059c3cf87a528324f8c46b8cd70b863e7c3cf8029281a447c9cc519b913e226c1e58f250cca4e34919511f8f3e1cd444f889b1f3723bc47686c91f36219a7cfc78d0f3212ea66bc8d70052059c66b93b89e37515c5c44cd78ba2227c47794850cca) (ReplayFast.packedGroup 6 0x5414a2493f911de214ca1a5525986a2fdc1dd8c08aa472edc5d78bab279638baa90c82f10a62c74008800f00264be451d8efb140d547e22289b1a89e004c4d8551d91d621bc46b551b8b921b14a8293f911de214ca89918eaa2f4fe4a8b55199d42388aa8bc8eb11de214ca8ac4451c45544e362819b032e19cca2491d0aa23170c7be950514f21c942fc85170c8a1ee40dc950f872e11b27c3c43f1f0e020aa13d4272a1b170c33693d70bf9542e2d48886aa132114746455580ce1552169c43505a5541e47693f91989541636288eaaa0710dc36588f095b3173c56c5405801e295a7becf7d280a315aa80c3d307e60c8c17c8bc0a80b3df4a0254ff8d2a170c46d88d707f241ac2b6856329fb51a439254f78dd653daa7dcc810d3653e649688daa9ef33c4016871ca9eb09f491254eb995a0ba42334fd582b202127ccc8c11fa91f6e0a887db1f314ca634c94eb1959446e88d90e4959b2b34962421f843e4ca2a79c28503bd53c638681dea9df05bc0b8833aa23f19843368b25223d485631c9214a9db01b4a75c1ff22714d3e819934f191d531e10481d3039e531a82bc19f20ad53a616483caa9cf0be44a154e5805215c2a71c0c51d6953866ae890e84eb09d41e454df8d2a369c92488d718de327c0b593590e494d861bf9360a9bb207420288e0a9b7004c8b44f7d9efa4ee22eccdb31b6e17644f354d9802a03aa535cdb501a229ac52254d79d92499aa68c419083e53445ea54d5975e0be45ca54d397660be45cc54d19abe533e1bf8d8281430c3405054cd812e024459384cb0a0152e61f794b89cfb178c2ed80d31cf9532e2e185f6a99307fc03d44d583c21352922c53b16793ce618992451e72003aa63cf990a761faa7ccc3051f3201b2706c3dd1c1953160ab9173281d3e1e38683111f0d530e59e8f130a760fbaa60c313248920ee41d84cf0e994b1693992c4a97f0fbc213830b2971432600790c8a97b41ac46f54b987960f240a894b895b31c2c56c54bb842e20f492c54b984fa01b2a5bc037006a1d4a27cc29b09f152d625087fb0e3952c61f988e0a1bb1c9431c90dca95307b4911549781e60d6aa4ac10909b200faa42d30706b151ee1b88373169d51d65138a64a27b44f4859546f81fa00eaa2dc3030e7e0cf438087032951515e399880d240151560708340a88b1bd43a65437a3ae51141159436a89318a42878622a6db0be45d0511da81e49cc88e45558b86039c9b641a3834627742aa5447818e3442a22c1d523ad510e1ee82f9075d508e1b5837516a1155627f85010aaa167a360c6c111cd0636398818ca83b03441b481149b1b0c2c6c6540fa4e638229d7c06722e60fd40ac93aea807507464e42d390a60b9c1694c6b98d64ff29fcc6c919854fce5f684cb18250f0e1e1853d0ce54f9e42888f0a787168c443529588764a52912c31324494f066f0820519594e1e59e828503be15043f382cf10d54db693985fc88230c140ac8411193949160ac8c9d22e60f2c339927302f2158435451ef871a4b3a863c00f218d29762d78a5ca3a32c94314518f802639fc8f7517d8a82211c3f250ff8852491276cc439001d12de98484b69d2b45cc939498d9276263416e4e6390623c02635c53d01092a3629e8012897701ac74a44b782ce18a2208c6730ac24814159c2b3079e0b2414442ad8ff2325a0b3c7010e0600ea074c38f15d900a60b3802911de03a212dc6ed187103a60c6825b01d215ac25d86952961096e0b3802911de096a146c5cf0026055c339425b831a03a42b593b90d2a096c0c6878b21fd096e25f8795280d06360b3802911de063412d82ad01d106360b3802911de096c146841101d215ac25e85cf02ce2a34339869b195a005c01484b702b6063463587b5145e357ca4a4c6b84b60a3420880e90ad612f42e78167151a19cc00b869b096e056c0438089195a31ac646829d11b131ae9f3886d0e9228ba546c25b051a03a42b584bd0b9e059c73144b781d215ac12d828d097a173c74b848e851b059c01488ef01d2096c14682ad8ad6463a146c167005223bc25b8ed9002e03a4146869b0902173c0b3867302b6021c0448cad0952006439a87290ad628bc6738d5f0f764e1c1748a8c851b059ca0793ed096e3b6424085cf02ce19cc00b80e902da056c0c6825b0ad601b4254847f00321cd40148775051a31ac6468877053a11ac8be428d8ce605b40ad818d010e02242b5806d0cea124c9fb828d10da47448be82ed110e11b4156859706c24b2427d93c10702229c5228d5511ee51ea8e8c16d223f3a2c31444b782ce00a447784b69523020c43348b59b3a2c0225bc7350e52096c074856b096e22d488944b7a1fe096c0b380e90ad61e84a0c84b70b9e19cc0b6806d1522096c074856b0f4250640b384b70b9e510a7aad3d10eaa132c5f3425b82ce00a4477911f04b6059c074856b0f3e4db400b87ab1b4a448434a92730d2e170c33991d1091e056c044808727e621b43a48f9a88b33d54182829b08b1474612d879f0f5644842e181670ce603a42b58da526da1a54939802918d63234a3e884710ee0a74009818d08d63e6a77dc6eb00ed096e014825b02ce23ba12ec03f0076189a12dd40301d1059e074856b04b6059c25d91d10d8a097225dc78d0f3212fa12ec0e90ad6096c0b3825d0cea00a4249877523a2)) (q (ReplayFast.packedGroup 6 0x1eb43cf87ab0eea4f7c4978bbf156e2c0c5a38bed187a2e2437588790aaa4eac60984cb1d222e9478d82f9191616e42dd85591fbe2daa2acc4cb00820da48d18a0912f6264c4e2890f04860f6472c85010ab246e243cc7b30f3e24bc61e86eb18021ecc3cf8c3d0f562fb45df815b133e4f7c3d687751f360b7c5d2887905f216bc9c68c130c6a299243ccba51e360be465442df8f661e7c0ad87ad05be21e2497c7b30f3e4f543d987ab02b624bc2aa899f0f5a1e7c3ba88f916fa2ecc6038e9127a623e45f084cb165e2bac54f86eb1fbe2d7c1b48af51332264c64991a311ca523a748c5c3038d38365bc8bc7172a0d8c17c8ecc99db25b44b44cdb86d23b32654c943141233ca26ac49f00aa0bdc4a18a0913be33cc26a85de80ab127c19d8339018a078402a4af1839a00f2497c7b30f3e056c4cf87ad0f5624bc375942d11f22df45f08bf517663bcc60382df14ca4f4ca69863507ba3b341b48b5e90f30e3c3d6879f0f56350c18181c70c82226c2e885cf19d613bc5788541108e45f443c859495e30c0c983946294cb1724a9c8622838f0df40e342df8b920b7a497c7b30f3e4f5216fc38f038f3dbc18193b111424834385947e82b73b9c72d81c71dce1ecc3cf939b1f1e1eb43d5877502b62efc62e8c4f156e2c0c5a38bed187a2e24618940905be4eac60984cb00ee3f7c892865b19262dac4c989c501e6299402088e709fe435420c90d7093a35ec87e8ba485bf18b416f415b838e3b9c3d9879f27363e3c3d687ab0eea178c0ad8b8b17de2f046288f7f1866155460a84cb1f363f7c5b6892f1c1a2e9a497c38317162bc41c78bef1fbe0c0c5b680411952285c50e8db304e20ea4911850103c21b7c497833899533a4c1088d072072458a2aac5c319d2545c777415b8a9e1ecc3d58ee7270a3e6c41887750f661eac3cf87ad1dce071c2f187f12736170c65488f916fa301ca479391142e124c6d98a232446243c66d81e127a6149c1c78af10aaa3f7c67686930cde4e4c0ad81971af532a66748eef0982153c31687f1106232a42498f290bf602c447c925f11f62f2a0e3cee7038e396e6148c490db723e462341c79dce3e6c77387b30f3e4e6c7c787ad0f561dd40e38bbf18ba313c6008bed28121b6c9d58a5b9db6304a36dcc31171230f45f68c0118ba0e0c81d8b6b0db62e9417c938c8db7127c181868d03c233cc5048a111a9633dc1d48e9120a2084436d8e5b22c5071e3d9879f1dce071c2f1d3d5187d071e3d98ee70f564e243ba87b30f3e1eb477387ab2b0255fc2e4939b093e178c7c781c70a9f23e461541c7893e1fc44188d411d9628245088037098213242628cf719b20ea43108e9119b61f3c47c8635038e2df454f8bb30a9e2d7a2f1c5c90f661e7c7738f8f0f5a1eac3ba8bc11efe3dec6198a1119821a246b08a5b0bc6234c06283d307ba2e9c1c78f630676019c25d911eab0355fc947938997de4e1647c8be0a51f4e6c9c48c3f18124a3c9c28edaa713127cac09585181a30ac9c486b7194d56163f888312722560e47c8c06ab034e3c6ae8f7aaaff2fd447c8c02aafb0be41ea8eccaaf730fc47d8bcc8a9f41449a7854f13b2167aabacbb51f322e6a8dbc3ff236d54e63109517964a3322947d28f187d50d65fd883118053b9e47793f911d6214c43780291dce170c70486930d2e547a88ac90717853b9e3d988eb10a620bc9fc943511de1e7c3d587752a2e11146629331163a4be40078a3b140e28f452b84cb093e3b9a65ec99f18a6267caba903f17a522d665e8eb48f6722d43d99539222a1ed2abccbb312122ea2abbc5c30d2a39aa3d9cf7d0f661ebc62995751b3a2f4aabac90918591ece45a9539222a1eca90dc8eb243623baab6c81f0d32235aa9ccf7d2a5e54e47be556b92122f3aa9cd5392ada330c4778909088a4cc48b448b59efa55ac45a9517120a55b2ab9cbbf2ae3240c5d9556f9852240c623556d9b3a54e447793f9088a2c5245ac8b51ef9540eaa69502aad7314ca978f7ca56b36749de521ba43e3892664c669243619ca0f9c22103e64ad46645569886a10dc863505ba0b630420fdc82103f61cfaab3cc432792312caa58ba0aacb2e045c186f316ee2de45c18b6f0b5e539aab1cbc5171e3b545aa556197662eb45c68ba91cba2d4aaafc58d0a8d557661581af16c9556e10193ce952317442e793fb1521556604480170a7a056c339555791ae32043ea866f02d6236a86ed0dd299555560858e7eaaa72e6c3758b9caaa32f4c1ea8ba0aa9f16442c6849101095536044808710cd552e37994e6a43f164490f5449a89223baa8ac8ef05a25452aa4c44525e5512616885c92a26512466a921f1cfd551e650829d082555161c581f5068150061c59400aa871bac61c5541886a10dc711553f85d21192979c01325e554f66008c131c7e2e92a85ccad0d320a8ca85552daa5a23b2a9dc853086a23c2a9cc44311dd54de220808129831744a6054438ac219ca9ebc8bb288538267048725032e4f5aa9ac6ff27ba1f9c544873eaa6732b440e91ce959b1504566465d859249d432e9248aa6337248be552f91de54b6222844327f2431aa73c8c529cd54ae21a8f94aa370c2ca8d5529966e533458f551b887a4b4492d54358d8a50d4a8d5527887a23baa92d52517c53a5632f8e94a7134e2462754358b92) (ReplayFast.packedGroup 6 0x331497c8a35001e2c548d48b1d004e295c2d780d1147a0f5437995a386465686a738992ab3f539c4c98e1ea43755b440a8d04a31f23ac90d88ef1c8221748c7559d97d21e045c2559b9796387c5af5599840601ea901c6ff1dc9414e0fe9202925f24bc82955978542222a829cf9b20a6315447588512a2956360fe8ce4aaaf5064a8ed47d15121faa9cec39d1159414e7cd905327d145a6a8e88eaa0a723bc475885110a64cc4222905322d148260688b66a3a3302c5ce8b8116c62f942d78aad86d22ab28e1c1e12385463e2e48631231e065c0cd91d10ce53a167c78907178a1a247425053920e2c52742cba9179a2f449bc8e849df70c0c2e885cf22a22bc46d84cb9816605a40754a918ef6488a46ec2f7112e237419d49ff8dd6127cac4492f826a112a3d9c56f0ace222a27dc3dd27a507ce3c08b7e826b1ecc49786bb125e1ecc27d81350f3e07cc13dd56d208a23bc4758e6b11ae173c40584532abe38940b5939c83e71ecc09a87a50f3e13ec77d892f208a4e843d38d6f031a23bc4758675195a2354153905323fe1cfc7128a91113a1634664920d07121caa09ad58d09f627fcacb87b30f5a24bc475813511ae236c6f682ab2aae209a09ac7b3070e24bc47784450f5a23ac1688699195a09ec71295930b1a04d4339889b113e07cc548427b995a1a6c168885b1972320464d827b1552003c55282a72411565e6ce84faa893497c6214df7980e355c5af49ff9bee13ec49787b311d627fc3db94492b1a23bc834951d1c4a1634ac595958cea1cae5c28bbb17422f4caa8836305f21caaac9c9112b1d5476477844505a2216c82fd33120bd37de4ff87b709f624bc3d988ef11d6370c6fb906f207e10dc712858d0b0e562c65688d5054a5474454839b008e14746f8cdf10b9e5562a8ec8af08de18f40dd49ffab1a24bc3d984fb11d623bc16887ab133e21bc661951d11b21a6434d83d313fd564645781330c81563e00b85d12abe19ca4ffd39b1ee211149988cc5136239fc8d4800f14ae227c90682f9140e28ec4ff83611d99563627d892f11de23ac9c9911b1c4a1634ac5869929d641ac03d892f0f6613ec9c9911b11d623bc712858d2b1653ac960837d0d19562e47788d71d4a4f62a75c699195a41ac15488d889f724bc3d994eb09f5545e084920ca9d735bc3cf9432a7434114ab6906a811f1e9c0c6837d06064e342e885cf28160c0c0fe808f25c6516c07084529997370c81f8ccaa2032e9c5f78b8b00562db2848c90117862dcc5c7802b16a941d6656869b0d320e1c6af82e929d611bc21881baa0d318f467e44fba7421ecc27d87b10f5a2ff461c8ba118861bac5dd8c5711820be45f4849f0f6624bc3ba8649185a37cc30085c922020344735867520ea2794660871d1202545a6f9cc0f27523fe496d44fb925e13ec6218c4919ce29965e78901185113ee3d984fb14ca1eac3188d43286529963d990910b924e8449787b714ca339c735869b18de23641e995130dd6518cac28df3174e2fbc5c58b6d05f2336a6f9c6012b0e41a44728df2a0d341a45be8b9917962d7c1b78ecca0d324045b98b8f005641a2ac4d13f0bb5561ea6982f92a7324045c744fba74224bc3d984fb0f562eec62b8c3917422e149e488c10dd60be44a18a091326243c57095178fde370c5e944fb925e1edc67393a10eea544ca8b953911b639ac46b83d30b5a1fbc1e384fb2b0b2f047bccbb312022ea227dd3f728c64e4424f8f7909f61b7c619539196ea2e4465f8bc29ef31bac24f8e0d272244cc17c8f78aa73339ca8986750d360f1c6378eaeaa2f544c402924911b219d41e983c6aa2730fca52cbcd2797240461343c78dd6518ca4783c727962eac74e8d2ea91f2e9c5f78b8b211a35321e3c3c728f32f84472c90117850f1e375849f1c1a38d465384cb13be23941e35463980650de5fa890117894ca69948d18a7b34f64a52541ba726370c1c7906f0806346465692c121530aa492690a906714e863d9892f272650cc181837d1b8634642b79201055232b29c9c1b3195a4ab29c6c7a706fa1c9c77250a9816a03aa03bd0a900ed3bee2e48efaa4bf303c5fe8c391d622fa28dcc08928f145f6a9e8b6a905b15bc4165163980630546ab8b6c8e57303c5fe8d5716cd1b5638186d48e4f1cac393945aa24b1e9c1be8303031a1bfca2b8ee528b617442e781fd28150e8e1d1874ca23f303c9e493a927414146183808e9ef71bfc3d3818d06fa0c0c77294570ba2173c39f943703fa3c3e01d8d069df723bc90d88eb2a263904168918e9de751fc5764ee7893e2fba765c4451b2a39fc6834e9186060df46628d7b22c6518c0e681010d1939ee6078bfd047630b2497c15b125e315c6ce93e89953078473d492f82b61562468cc3911c6303c5fe8f0f17d24ea46534879838e0df496085d10b9e1a348a881cd0035156647193988aab312416fc8f91851056e16f8c4702b630a44cf88f918910b7e0ad87b3133e1eac3d6879f0eea15645f78c5d05be170c2aa8c15038e2e9c7ef8c3f171607b45e083dd05f2132c5b6941b00820da44cc8ac31af2272464987ef048e14044688efa85bf1ecc3cf815b133e156461f87ab17de300c24f86eb18ba2f043d68b8b0eea30cc34482df174e0be40f6802b16922db48488c1485bf056c4cf82df1f3515660ad87b3133e))) (q (q (ReplayFast.packedGroup 6 0x1dd42ab4a3b801e004c0088a3a8aaf30e45f4849f0776329c2ab89ec9c1b0be418a8b670e56387c33a899311ae202cab34c87862a30e45c2872b1f8a32fa4ddc39d1ded26560088a56907f0e1c1e38641115d0f1e3d882ae842f4dc410b8ba9222a0f1a2abcdb31ced0f1e7358bb2842f4dc435582f92032085c7cd9163097a155c83483c717862f6432ec4cb11824b6a1e3d1631d720f5418a951326e636ec33a83c68aaf155c25ec4bd1829155e7cd82f90b5e155c5ec8bcb15ae2c6c5aa8bcd11823e640688899128627b437189df0c12545c6bf8e3f01ea19d40168c8711b5155e2d782f907aa155c1b28e1f1aae264c33a94e7128649244608c508aaf2d7c4808b6c842f4dc480c8e85062a1b24365951922c6406ca83939d1c1a1b2c36482f90d5616bc10b8b151786214c7ca84cb0cba322c4628bd0842f16bc8b188e305f20f549c88c2715462ccca928be316fe27b44f884cb0f020d8c6aa8db713ce27246498f010aae1d4c84589bb064223147278217046e265486a883ea0374dc474290190d921b2ca8c901b1d424be280dc6cb0d921aacac5916305f20f5480d87ad0f564e44aab501b87aa16bc17c88ad06c23ae480d92491c8a19d46ab8a34a0370f548b182f920362d84acf8c36a0370c54a46899329ce5594aae901b1855542e40193dc9c1b2f1c6048bdd07aa38329c8cdbb26e619d434c869b195a329c2d48c6f16ea236457082a31332221c6499520a6e736ec18a88d72492542c3f78a092722127c9b9558b9d422c52aabd52516c227b46db8e1eaa170c5446b92490fde32fcab2548d87aa0be470f8ae1169d406674286ab178a30048b18bf728c61b2436590192a0e4e745ed8b771b762b8490789990fde324c46b88d92a42542a80cd16317ee2fd45f88bc5062a2d64a46864117b622ac26587790f5a2ddc28a8ae1241e01044cc87ef1af2272464982610a02548416ac2d5203152365e28b59035e458c5fb87ab20363ae45bb501b95c232fc4cd87ef140a235c46c8675195a1b9c151901aa2c71e7c8b188aaa73b1eb49ce5405a15653da742ce8527e915a62b485aaa6eb00441868cc5291a2282742ce851766241c5d451158d921b2c75091a89d0b23247cd8e8511760be435586c90d965014aab85af1286279c4ef899313da0eec9ba9585222a541e3d593798c7a22aa88ad11517c14dd618a937905f2387c9ba8e3ea80b211447688451c8a541c99894049d0b0c549bc88bb05f21aac742879f115a0d84a2f95570b5e250c4c9832301a23f44ac2cb5f120e2d52a97c5b9099a322a742c8bb05f2232418a945f2aae16bc4a189e714a6264ca9789ed1d0a0eec5e58c2717c22b847968b7caaaf301c4838bc6aa5f0c549bc82f91192294c4c98e852b35517e5e2890717e94dc612c93712096517a6c9c5a71b25545e069868b0bb9517e6ce93b8a82b034c2ee537184b24dc4629538d8b864e320afc01502bd3bee2e48efa8e530054a2f47278e521c9a7cfc3131f3d4d0634a9340a64f1b1ca0a530d88864c3296bc19f25ad235646a8f2ea1a31e8486852278f42489a925c4012495195e2d88656a0430c3c9934c7d861e40821fbc3f718f93e269ab8f88a89b2154a82870523f635c447586cf133a1dcc56282c90fda4f742b1902880870d940215005918640129c6d44d0bed1f6e3ed806c9e73056479c527f9d864e320afd27f02bd517e1879516a1bb1a5486e47278dfa1c9a4c6c09513193e7e44e8f9ea6ab10a49aa42b3860a0aca9a0d45f29294c36430930ca5af021c9a048d591aa4b5a932c06b24c935263668d48a497019c92551578f02455a8b8c30522e13b2e1688ecaa9771deca5d445980d6116268ec19f1a39527e2e7949ea4670c4491953638de64d8a32bc8b90cad400e7c490029f0f21747c344b7913612daa36c2f928d9254645d8950a55f0c1c9574ea78e123a9a315c5c10c553f2637e8fc8a9971ddc453501d8e0640728e0c5c3238131f61818c7c83f71c0c0fd54958d2a532aa43c89b290d4fbe1bb93eea7d7163c9f552e3860e4b8a33dc6fd0cf54f7e47193dea2cf18748b34ab589022ad28f2c2ab23c9376e1cb8ddaa12b202c84a508b81a61a2c845537184b228bc12c952ea4372fd44848bc4a31f1bfc40587392aae1cea8b4c563104d4406090920c84f718c431194950c41096613d8259026a389622594329bef30e45d08b6717d200ac5c2492fa20230fa12cc27b125e04d49c98ce704b2201492488d90cea38941e98a0f1fa222b41b08df72b0939ae4808bc09bef37c417c8df684b324bc09a88ab22c609642e48a0f1c4a39aa8b1d045102a486c46b8701195a0a9c1518a2d26e2222a12cc27b125e04d445683611fa2339c9c982590cea1a6434d8cad18de23641e982a311063d2c4369593010e0b44167810d06be0bdc6fbd4631be2458c6fb8901178e355c5aa4e258d321a6c6568c6f11b23686151858191163d2c2d444bd978e2404603425991ae39ac46d8c6f1036173c0b588ad115612f43378a0b0c8236842c4858104b2147a6f8cb99171e24045d3427b826a22b41be95a522d224bc47788eb088a335409a88ad257e0e1c7e88d9d115656948c78e250c82161c28f8df12b2a09ea6f8c8eb0b1a562c34d8df0ab4b24bc47588ef05a204d402b899f27264fe467388ad06c23f447b89331088a) (ReplayFast.packedGroup 6 0x545c6c2899712b226b46218afb167e243c5c293910cea236c1e9939d0ef23a0c0219388a73b243c5c28b3f15f61c74a7b849f24d24e245f453919c7e497c9c4cf2d16cd47569df88d699c33384189815923a94dce0ab886326594dc679193e8a65b021c365928f2a6d4ca621f844116294a3e2a1828c9f0f10fc22092f299c321741418f870e16150c3f6482d8d9206142a0885b19c24fec9fe8673097620b41e287e8a47b12ec4164f239146085c7919117aa66472a791cf231f35394e1898f4522e6394c0614e4d86160d64726835ea22b1c2c91e4f239146085c66993f91e4643de365865c9e47334c47784411e46388a845c779251d3dc604381570cda19cc2b08f5909761aa41e781771e723dc42a3801905113dc62a1828501013c8e66988ef08822c5448394da9c571e7c1de483f9176230462e4217842e20fc791883f042e314c52dca5b27f238acab48f9494b723bc9fc9568932b165c373483f842e00e45d1883f18b24e4c629483f842e50f2348c6ff21ed085e01c8217107e26548458039042e1a4441f89950dd2096485f83031d72112c6a1939b0f5619049258ceb2a621b62348c25914b62e743488f711cb5296e41f899514b6422e7b8939894b726547b882590d56445c84586d9217e112c6a18eb90eea1eac320924b222a560462e8bed2812296a845d08b04b1473629c85dca22f26547b88e6aa22b071c44d9530a117067c0ce8d7a932b096436486cb13293dc66b79329283526561c7843324aa2654a51483f84b220fc5d04dbd85ee3c1241fcce7174a4f4c36486cb2a56433a10bc039042e2e74621825927263e6c36486cb1ee1085e41f8039042e2e849f4911b27424e6a10bc6eb0dd2096410b8f731b7a422c9c991150f3e0df4181925520a6495c1195115aaf630f2845cf9b22c6554a10bc6f304b21b243658f710dd2554c5cf8217219d20fe01c883f18862e745e78c292726241c6234e2d920e2efa41fc039107e422c7169432a11738b412c86c90d96422c88a8b9525f2445c22192eea22b1aac5d093a1222a445e9d0911b06060df4960868d1df653ac45093b111b63b240ba80eaa22b0f1c7064f2b87263caa845ce2d27d1412e90181c69f1f252406a4e2d9c5a3e6c9c98df09c5b096436586c91c5a3dc67508e7f1552341a716d0cf1ee23e5241fc83f28c5265616788ec907f096436586c9132a3a845fe403980724dc4716883f1e47316c82593b2907f412c715883f26ed3b1e1c2932c9c5b00e49b88a2f18a638ac41fc8532a59017e3d6805e8db71ec44554557979a387c5b04039a6e200e436d8c291d8e38b45e78557107e310a763c6db123e396c348c6c90d961a4458e4e85873622b248fce71188d1b6e48f8e2d0db537ce85f8bba8db71b6c48f86eb1be64e622a7c54f18a137ce67390bf0bc630f248fc6db28661b6c3758f9b22c6544a36dc6eb0d921b2c36d891f1be538b66b7903f273537ce37992f3086a23b442e8c4a923f1b2c364952b001e004c00890bf140d1b6e36586c90db6247c37986e925e6550c625880b10ba4f74476491fa7d21b6e36586c9107e1b6a474c889123e220a41fc6e922c64e6c4229249100a23a447646db9d42197658a94db120e388a10bd50b1f2900e69b880391852197410b8c490db6339c6214691aa56310a32ecc29179e085c2abc9011891085e36586c9163a3a846214039a6e2085c01c8c0f00722eec34885af0aae00e417c865d273235bc81f8dc327ee1fbc49c8cc11be630e47428e2c8cbb0be42d7865d1ade40fc6e193f70fde24e4660883f187238b64878b848cbb315432e8c2c8d2300e45fe455780722eec01c86c90d962ff43558691181e0e6c7168d6f115a22bc3ba863d0aad38b661685af073638b4aa088ad115e23b43ba863d105e3c042658bec9c5b16bc1cd82f907ba22ec34489431916294c7fc88d3222e4bcc7ba8c87886a38b2348c6cb0d921aac18a8691207e41bc7d08c8710ce3a32643cdc3207e35bc21a88ed058a11b423583991abe10148f2820f0ac6521c54ac67112222a52348cc0f05f216bc3488e232a8223b46ca885d1f1e279c4f6905d07063b1a348c5af05f20f7445d89e7113227b4371905d01e619745af94db22222ce45be465d85f216bc45d894313be1a2471f8b668073339c01c8bbf1766197447c8bc08cbb1b24365952b235100e618a8ce70d560be43488c870072406c79182f92116317432e8beca11716bc17c88bb1916132c9c4501b8736406631e91cc8073321c1cd8ce70d561b24365952b001e39fc00992f90022388c01c85af117604ec645863d099628ea643cce7180255fc36486cb2a562652348cce7190e39ac3488f23982a301c6bfc8f918251a4685f82f90d5616bc7918aeb165e2d7c6198c31184e03444608f9907ba22644a189ed0dc6277c82e83271afe38fc07a869100593c8e17c86ab1e46317446092db09962fb47e2c7ab08953c8e2d782f90d1222ec4a188f913be39de71f8b6c9cd755fc6004c878d921b2ca9583830866528a4cac00f0026265210bc2171776085c9b886ab05f22ff49f49433190e303c9e48e6b20e639da706cc391d06155a643c21727d22ff418a8bd32aa220fc7068c869d0b18f402287b11f521b640ce81931e4539de7e88775031a3fe47808c8b105e23144768c4b101654d2735d0691fa2)) (q (ReplayFast.packedGroup 6 0x4114a1980431d72283c81694631be242445e08e83186542466f894632a2642445d98c2917962d7c5be8be129a60f541b790a6a1234244480958717510276381809ca11753a41e750659116220416282f0a08b50cc88b8f9a8a1330045b58509174a30f45c48bed1f0b225c5564f7b8fe22e7a7b0c77919e535fe18890ea92b30e1c6be8d7f070e35f44ac4f558a4614842b285aa9e1f0e548824efb97662fd45e58b5f17320f5470f4eab873a4412748cbc1180630cc5d38e8385f224ba73dc17701e139ae1c38ef69cbf19cc755866c9cb70e1c78c49598d861b1c30c8aa912b137de29084851c3535fe36186c700224c9a6bec30b0872397a635d59d18852906100873a941b04146be495b9bee30b2468d4fb23a9085e4ce835a811f00ec01e835a8087228c10b808f141a010a416c46d08ce08ee0b881ba8087023c6038c15008608ec6738d7e900f44fc71e45878dd61de402a408f808608ec45182170b0e010c11d8ce71cb6010c11d8ce71cd6010c11d88071f8a339c047882d184e30c48458be0905b228c10b830b0086109c1c1835901e6497c108823b19ce201c047939b089616bc3ba87ab230e132c5f688f917dd201e11d88a3042e010c18584272972201c922838306b2497c75c844b1a86445411987ab010603f4320423b8086228c10b823b11a24e6402188a3042e291c6e18cad054a4d7211dc08f0086228c10b903f12b620b4670823a92b7010c81f93988b0f54ac2c3408f808642fc0474911915621e61cd8640811f010c04788791146085c468c42d11de23b4a8186c91b2a0e0c493487980861ae66b79398811f228c10b80430dfe109c1858383222a43c46c4835700763c94a6183f120a9010e45182170086283435c4043811e228c10b804319a6161e9fc823b9bb20ada021c0430fb6023e468823b011e228c10b8043286621e4411830506fa10f44938d7b1222005400c81d5039a07647058e9111420f44903868d0d9214cc331812125ba22c42c394e49223010c451821728660df449388d10476023c43c93db060a2bb411980c5058e2cd41e98c55189622dc73d48d1a866010c45182170726234421e80a091a3010c11d808f2866228c10b8305087a4bbc468828905364eba468c8a3042e10f46bd887927b60c141e8936b122241945868c6b0cea3cb4a244879860a0fe446c88db1d4a32b4a75829f244a345a11dc8a3042e08ec43c8ce1133e4fe436582b690f3010c11d87dba7263e6a22cc5af12b508ee04788a3042e010c11d8ce1223620b43ed932d08b2003c7b047db99c200449f0937288b3010c4518217060a3a0c450423b811e228c10b80430476226c385870d08b221e47958c5711a2310a22cc3f90fb653d422c47db995a378440887da8477023c451821700860c145208efb1e1e4e1c43c8bfd0fde228c10b8305275a0e4c1e9833d018a30b462a90d304753c3e021808f148207d443c4efb850a005418283f91e224abc1e781511902345ca1c94c69483228c10b8043060a43c488a8459807a3c3a047c0431c56023a208c8171db9063603480671051023e451821700861044520830506fa10f44938d7b011e1c04381816728fe056422c91c507a1023e02188a3042e104421e8d7b01e60df449382111482023c1828f7b091e43c48b185ad0b9e3bec5788e9120a64b8c79290730d921dd40c680c507a64b74a2d882f0fde3d547c28bfc9eab3d546144f859eaa310462388b704753d567aa8a1d12da5182759c6ff060a07f4a794a418dfe0df4892905322c510460218a410822447a397c067040a32aa208c79f1146085c182837d20a622c48b1889b0e023acc3209045040608143978047241a2c340b382b3082248147c285a70a3d41169038817096228b2759c79f06fa414c8b1870111360c147598203208a4832759ceb3102e1e7c1be9053146628b406b856b1e8250928b1c37d060a3dec24790f1241a173c01d511f9482010c1de87750f4a447a520c8a3042e010c1828a409d670e547594f7b8f4e0e4c92b4eb3860a4814903833b040a03840364e83a22a5032520c6ff06fa480c87891151df629043cf880320a645bca054a419ef629fa047ca4107f20c141be808f20a60ce49e0845302a245c2520c6ff10164f0439f80290e7528366078cd327f2376497c42b7955239fc1858a0c8087010c451821714822f2c7418bd711f22f645e98cd327f24ca415b8b149d07458c5e94a418086228c10b8e8324c2290475993e8a6e345cc1444e838086228c10b93711482241c74193e8a6e3010c930cf9b22c650ca7aec3871eb9497e1858356a4131334a22504581fa059a791c8c91f353ace66993f91bb2536a741ccd327f2388c365951511d538363cf86909bb31b2c22088ee9b0b3ae46164a41a08a55b494649db9b0a35746ec49598616386235ccf232865010e79194331e4630e47918ba126e2228c10b91d529f61fbc791804317a506a676490f0808730b46078bfd0086280c0d4459d806e00cc01a918683534e6c6218c4b035219d446d83d30b3a0f1c5c2836303da243c50986e3065241a4904459d9c1a2fa43558eb31dc506a62d78eb112b22e144878a091422284c67b894d1ac21b8ca8b90ab0ef62e1459f8afb155e16bc52084a1093215fc9b1926118e2276c0d486b90b3a1b9a4acc3c724bd010e9cd85af0a72) (ReplayFast.packedGroup 6 0x1e4c2258663222e010c3c982810e0a1c24383889d045a12ec3618a3f001e10e499e4a3f8e121c1c51f8a5111f6293a25dc6d91ee63d042c785850b260564a018771153212ec11482f121624794442466584621dc2093c6fd113613843188df70c4a22c409380468cc7010c140822d0cca1d748e886630d863b6463e466380860a048e8822d1ee6500c14080430e0a4744384822d1ee64e6465683fb0cc519be6688e608ccb010c14087090e0e227444d822d0cca1d942c7803f24f21b640ac861f0c2e422c06188b1066a05d410b80f08ccb010c14087050e121c1c44e822d0cca022c2c980850ee205643378a988ccb19944ce8a490ee1199633292790ee2020c1638dba8ccb4f1c165911e8503010c140907d0cc937f6043808106262a6243cc879115912fe2b584be99970a641444c8d89f20f3a634c42726b929ee84692f0850308b402186650f261aa41408dfd25460042468c9ed0c090a06021822d0cca1e4c35491171f3e4ed4468884320820a0470a815118d2491453d927891a3010c116866525ae1e4c3549245191a35dc00788d11b7532363c986a9002e3232354c58f0b261daa332c6a9045a010c247889f0b9e17243328ccb1ca2021c0cf83d110c6075443491aa9ca3004413f83d1248a0b443cc84eb1681332ea0f848e991b1b6499091c498d3067c6468d770a86438c7ac8c68991b06740cf8e5295334dc41e84a7b90b20a0c3f68dbb0a8600fa505c2c505821db2468c2c705961db2354c22d008643e4247822f27f519be1a488ac8a672e84272cbfd279210a661c8b67170a2ab45f443c3980639dc60a428184fa20243f3422d80860f0c88b822d11361c24382828102b232741e286730976022c29986a8878b05642148c9c845b010c1e18793078a4c6c11643c580860f0c3c98f9f045a21348b7876b0ce613947ea422d878608b40218793087649121e1c043078a022c1e1889b0e0e1c24382808502b2327433985610cde12ec354c6a9051205e4912466f878a0f0c44d80430e121c1c04281590ce632742b0870501164a34331d2251e7e4752215c39b15c90f0e9cc822d0786010c18888a1078a4cb421583b90cc6236a215c66f06221a64656928d04f309e41e743c3845a0f149fd8a0b11420f0c04243c580860f1444d870526fa481c0ac8429a88639421e2c22d252a08b402188d1085610a492283c5284123460218a99078a23442e785d114f5234611693e5276a08b454c83c511a219b425d8f5921610f161e285cf0ba2172404092ae878b010c3cc878d11a208b479c815702b20f146659231247a323279cc0430f321e34468822d0ce619b42b08543247a1aa49ee81771e720204665c95924c12a66468822d0086491454c92ef19963e7e2e785d11aed332e0ab8043276a332c33984871f3d2a660ab82590102174454c5245a38a267466a876c9533010c9da866d0ce63d642b085430d5235dc0bb831321163ce2468c043248a08b4021929511a12926168886891a3282c24785cf11a229ea505c5d124cd08b69b991172982010c3c98281045a21348b1876b09ca08bc042428d893e2f72140c7070e122922116c0430f26112c88b80430f260a041888dfd045a0044421815722e60f2c1e881d5051a01a40bc8a0a851b495420b4281a22e53040218793050235dc2e78a99270e121c1468673109e05443b686a9058215bc2b388849aef00f401f876e953319a43368157238a121c01f4281a9820a0454c88431b922b1457e815127e235da9c3d1170976010c3c9876f0ed600f44278d950b9e0a240ab93b51eb20f3263ac4e518e94df68e88042a6e7010ca19939926bb2754271532d8b1a162475352af8b9e010c9f8803f15fa4abca159260a653004c0088958a64f1c1c3848958a63708bc8b152f198062fbc5d38b8b16da2ab461f4a99a9820a0454c8013002200fc95752ef8ede1dac1678868a55f4c6ca40526189d6520442c92f0a48b1c1490386991ca24742903c043193a4742901c6ed291d08b63b6822d03aa4df493c4f5b870e3d6a8e8c7090e0e006a53ec49f14f947163b78d950ed545be2c685890ed5458e3b685910edd44fe1c38d7ca24b1bcc3e7511f9b76020a6efc7010e0602126ddc3131bbd07ce6dd8be303e630d2875c2a90419434e0b7846ea0eb3b6c7b8d1d118693be6024826696771cf439c856300d91cf639e82a90e710a0612c81572982218c0404259810e0224947404380860a043628b3b04b1332e0448f7096771b14a9346b989823d52140c7db00860a043188d4285031f6c35c8ce7008640ec14082590d8e1b0c1c1882d1c46536c47c930a8d73010c14082590fb61ae459d9398952b236c202916915292cee81d906f0d8e1b0c2e48d43089618643db8b3920ea4f8ca278ccb0ce11ae635c87da95b31c04772482d85ce10bc4164aab95562bdc59d8c9695472a8c5778b33192d256601f803b0c511a961cc8ef885031f6c213828106160e0c021900d24be172424781d904660b0416383d11dfa11b2271c8d5148d0a0602187db07063624085842710ca497c185900d0b9225646be80a115520a0429e84e30ce619a40a890750d52159c2b5856f0b2a2b6435282ef0f5a222a10bc1050712085c80650a7888e528a848c2e51ec308941324e83988e30f43758f608fb750cc3ed8e82a08b1eb47554e83a4c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22740c28f870d8a170c39285f70c8a4cac098835884731b2c3648acd00221c3a05fc185017e4ddc83688da817f06147c39377013a1b1436484f1030a170c45091bf292a535c3228f0901c62b3424886670a6e3334036409d813a0d443628664813b0d4436285c304721bf404e884b0f163c346b28b412489027611c86fd06a21b142e1885910be218404e80bf24e61a5423f8a8d0e7a33242f7862288ff0d4442c86c50b861d7c66740bf8dfa170c45086690cda51c439880bf2a1a4c84a4d409d8dfa170c45086c5013a0c4c6ec895884730d4436285c308fe216442f886116761a5c34989b104721f720aac1551cbd08e60cb819b2b1e397c11c801926411f7623f8b3b06a2170c42c88610d8a217c34b869313621f74667d31f0c511f762e184e71cbe1f740aa8ec1007d2cee42c847f06a21b142e186690cda4484a8691f3032a4c9c11c862309ce00fc317955f00d6170c45083071d352166a82835088ff0d443628ce086a30d4423f86648f7b11144ce466590aa23aa23fc35110aa1c1436486cb158a11fc2a184eb00ca26748fd447f8e0a216416491fa86a3170c23f866506a21bf445087bd10963c5a546c6fd22de333c39c818d16750d460c283510d2a2a3423f88ea968302246fb4351830a11fc1a885c30cd24484abb8e0911ea2a3642593768eb31c1c38480808ccb0614332878b287e1994014847f06a23824477473180320744aaf85630e7d00a639880288ccb11fc6b98185287e061423f83510b8619a433686650eb11ef60c28b4126ed1d663de8f0511d623bc3ac8197001e2a325a0c47f2aed1996043942688ff11fca6f86c90d96061488f93c488ff1b243658b4119c61c1c23f86cb1ce511fe3648ce30e0e13ac23f88610cc9338e23f86cb0d9247149228ce311d911fe0c2943f0d921b2c5a0847f2329208e2b188de88ff1b243658b4106a2061423f87070dfa3d649c680831e061c9223fc8610d921b2c1a885c308fe228441184eb1d925202411c5c3095a1c94870848728d111fe1a8847f030a1b242e187bd104651dc01484eb090e53f223fc86106a24d0423f90e09d9302d405f8ec888ff170c9f5847f090e51a48df4ac58d921b2c5624c758e0e31d40094a8d951a006c5a0822310be471a784c311011937666ec801286a30d44670c4bb25ba10f4185885f298a0ada57ec1b71e1112e66268c3b0fe231621e2c7830f0a2dd21a8c6cb0d9246aa0c2c3511fb606121a8c1850b8612e43628ce91dde13a427383c50fba32dc1a8934c8fbb33242a38e5f00d23a2a1e2c1850d8a3bbc27384e90c5a170c8cd87dd078a381a3eec1850b8632dc42a87051afe338418987dd15fa2b349474e61844e1dc26fbc8f5032e397c33987e1890e3d9225cc1850b86447425c870510aa32dc878848f15fa150c7228f928973170c0c2911d222e0e241c3837d09721bf43c690f11e7e35da25cd117030a170c8e891211cc237dc36486cb282212e403491c1223e513a25cc4b91b4a1f845664df7a24251646fb933111dd398689085c3030a447424787071b4a516434986c90d96398404182b6a3a30df41c485c3030a44748e88f05223e47543658acd001e36ec00d51d5830a447c78285c31d3623bc03580672a3d47460c28f051bb246ae88f82b6a22f170c0c2911d222e22b436586c90f26447c8cacacd2675447e221929ca22f061495991171159447618693a685eb08a417a5117830a1e4c782954911dd44363ae835aa1ef1bb4907505f961a0d7a7eac363169d3a6e2e1911c9a770be45dd4acd8d921b2c00947dd8b861b2442d8541159a19cc3858fd48a7b06f40b781730bf10d0e37f90b4830b34ec72283431bb210f40c282b68687170c69d8e450a7a0d0c477818522190d0e722844520be23ac09a885b115a003c1a187dd1d35417e22286c920bd3e1e3648f868cbb448439687e88a7b34ec42288ed133e1b2c9fc94df0a7a110c32e472da2421cb43f64add8c762b7269dcd3b0d9255dc29e93f927d134ee69d90f710ce23ac886c6cb25e543dea6f8d3b0a7a443487b88eea21b111432e4d3b9d4234ea845c907184e2df45d9920f173141e647485c3110e00a42d485fd0aba51a27b9d3bb176d3d6639680289a773a7c7ef8d3a9e8341e4a4a4d3b8a7a021c41782d11a763ce49f44f3f895a4054454932e9e73170c34a94ff11b641e488685fc9a7734ec8784ec98b8652443924d3b9d9239ac7648d3b113a23bc36286ab24b603cc6358c4317d2312c32d8c0e9e0b1b24684453d8a7a1b246ce453d9e7214f444e8e77001e10d44768d951e0934ee3d28d3a9e7339dc2e18f390d924674475858d1d3514f629e85c3262914f68788e770b863ce436480850a7a467474d4f399fba39dc6ce843307061b144768f6729253b6621983831f8d36ee3c98dba9cef1b2c8ca4e5384520e1c6f58ec49ca345bc24391c4855f1e6c1574e15a5d62bb242cc8590fd937de339866902da5562331c22d1bb208b402186630f26334c9fc8dbb909649e2331c22d0086198c21e8ec125be23b2331c22d087a010c33186c9253a0ada5a0c019002213ac4308b4094a30e545724a3fa9de06f2331c663008608b425d931d045a34240214663808608b425d8d09001d12ee21f8fe08503159c2d5422d808608b414087070e121c1425d8157033e37f225dc0430cc6) (q (ReplayFast.packedGroup 6 0x386a05fc7b122ee14847aa8565017e01b201fcd350cda01141cb813901ae00f40db821f1eae00fa12ec62709b2097201ec6db0b4234d402283970272035c7c99377072e011417785a504ca376c29181cd09ae00f236cc5a1008a1b643d88fa88db301141cb8d350cda06dc10f86d31eae1b6210fc1f5043e004236cc045072e34d409c80d7007a248a369c6d300521b622d0c045072e34d409c80d701ca37dc73b84fd0cda06dc2d084d71eaf2ce400945a1808a0e5c69a813901ae03946fb8e7709fa100ca7684a50a4214743d785a10ad2159c46f4f498ade1a8a6fbc39701c206e47a44d359bee3d5c1cb804501fa0c0c7be90e101c2046c88b84031cee297ca3f81ff04ae01b423284a5260e135c69a51179bee1ec63d88f92a1c337dc3d887af27de4dda7becf57072e039493885fb280215ac90a4f6180523df2782cee71e0a1772773c5b10b5e301273bc1f5060e100c9bf4df782023d5c1cb80451dce39dc7b08e7f09ae03f46fb4f61872e01147b04ee79eae0e5c02280d701c2046c870947f1dce148426b8e7f1ec30b8c7b050e1803237da773d47f094a4b2403682e91dcd089e11382e304c9437e2d0851e9f87307c6168ead181d3d5e7ab8397024a3f0c21984689f873d5c1cb81250c7a100c7c9937705de367c6cc874b086e26727c9c7af26ed3d5e31e93b902424fba782ce670cee308a773c26506aa119274dc08b010e0b8c132899d08c939de1cb80451e92148c29081b90aca4b249a3806c9bef00ec0fa822104c532f676282291bd532c61c78fa49613039c1ca863b24de04f2566cb050e72022c1628acd11012c1639c8f4b11162b36289900e958b16c46124a5b86ca0f9c33f8d56947b00a43f681db1f2645840458087253d202637f90550e7e08140fe917f0ac201b2365d3ff18ad1b2637e879123891b166018ee7187d0b3674d8bfe835320245848882832f1fdc3fc893280cb004c0078011147900a601481970352010c8fd88550e0a23ac0328ac4835306a40cb82cd26ee51444cf42cd832e32f436486cb207e41e20d4ce45032f00a40d485c90d8a23ac47782d1032e3d5c90f93f90cc610b485141a9805206a452d80431e0a0b347e186cb1cee35cc9f442cda3164a7443082cd05864fa43c98df694b706a49bb93bd19623a849fc8a5a952b06dca87465fa53230420d4c029196206a40218f05223e3f0a0d4d0e119ce43846ce86c9086623b456688670cbe0b1454a8d6f196236540d48dc320de3d9c1c0846706ae437c6af91e50cc214dc58250e19962428c9fc8ea120f132c63658cb0a1bb142c3b84acd8d961b248c58acd001e0044673801aa0f3431c97a94daa0db1e6c75b4fcfa67231ec26d92429a2f3d4c68b4fc39b764bca7d3c96d0c153e1e4d08e129eb34c048f54e5f82ae397a40cc8191109162637e878b0ed50cbe08191a6832f17240cd81970b120cba7abc00f26513cfe06b955a9e2f1114998800f011d3c363848aec9e07080c3a04eff85360a2235ac20307220ce2267c4cf0d69094618182509cdf3f0c6ae8e6e9d9308a49a2425182020942537c037006629bc57146b58d6a440a3dccc530f7230e274dcbeb093e30ea63bcbf518ee309a739c6fd1f9d398640186ff24312506655820100d9231646286ed19150b26019894080cb00a4021870510ba1b2c36486c5059a0b2492280650fda1e6477f43ef88ce11b41f792c9055638260b88414952b197c6b784350d961b2474f949f1b2a0b141ae8dc320de52b454a91e508d5197e21a83f30cbe236a6fbcd030ee223a42858dee9bb32ea4a738b8e99c730a43be8be099c302745f287838f0630d2666c37d06064b82664c6ed29cd2d063ce8e608473236c11c88d69677504480a465f995a197c666418598522fd45f083bb180d00a60c2802929be4ef459d8d9c82ab005c0aa4b3b8052537c0c293bd0d921b2c59d885314b52cee01494df030a519a52dd42f14b52af651c846a951b0a8444249b1808a2af20aac1551361137e11484de8b1316243394a7990961e543b8422b888608ac186835e92b30e14022909090b32c4c8978b0e805300a40c293771fb2428a3eec04522ed1ee63c28b848e6330f46eb8c468e4b1ea495842d3816a0232014c029030a4ddc9ab82d28d271e3c37e873c8b1316242438e5e8cdb0e5c7ab466783fa47fa13ac43f04e90b4e34a94ff11ae236c16982ab104d12be62786ed1879121637488a088ff1c1c384808286a31e7412f42d38b8612bc2b190dd0ce100a61698029133e0b4cabb818526ed0b4e01481850d921b2c1698fd9278a00a464382d285d71bd4a9742d3805206149de86952492428a128c37b06b100a60c280292aee4ad205fc2eb03fe099a04ec7770efa2f8a014c09d030a1b2436580bf29be00a434b92730d2616a49de93c505da0d4421a943b23ca209414f84670f7209441694029817e537c36586c9030a4f1405f94df030a4ef423f86c90d8a0274429835105ce10d483c84850052209453c8724890b170c3dc9511271a19141cb846d08ce04b415592c70bf911fe05f94df0d961b240c293c519a602fa1a8c85305ce23a213fc2eb04ce0aa444240bf830a4ddc9ab8185287e02fc0c293771f4e235c46d94ff04733a9489d40bf830a50fc0c29377013a3e1c05f889d04720d44242870f04fe41b41e44351817e) (ReplayFast.packedGroup 6 0x295c8ca942f011a22847ec870e856f00348648065218e39fc554837113562c52013c0130022003c0178a070dd600a459682b71c4622e44f38027219e39fc0889194856f004c008800f005e281c3758029165a13f4867802713ce231c15b44fd8026004400784fd232927f64618a3693e7202c37f90f4805f466458a802f00ca431c0078aa90022004c73f843306be0234a1749ab86c228ea017c065218e0044009800f14ae50bc0148b2d0b6200348648065218e1dfc8cc8b150026004400789f3135600bc27e90cf29b60dac01388a70cee29149798d551b6e2054855951711b20f4c1f98d5f13fa1534463913ca33301942249078801b00348cac06520f10ade15b89fc801b536c03290c7001a23f4985517f8cee16c46ad4d279b6a0344693400d9cfe2aa400651779d7e532a01fc797007d3e1e3558f008317231c0a181a5083a1afc07b8f87031502be17c85b7028a03d40639155015e266a703c2f925510196008800f0026019400d4d758a723ff2527c383147710cc1ae4a358f5a35d2047c7932081019673f801300222aa40078d07219e01941c190bf1b12023c1ae8a0713fa0bdc219844b0d4a4c2c3ba87ab0f2643244608a3b163a07b43758a3514ae33cc0218a09165a16c44a14a359cfe2aa41c1835d08664c2c00780130022023c04694db11f2388a032c00f0022004c51a8e0725f239fc5548d07219e536c3698a4f133e00a46dd951b004e36bc0328b2d163a4aec51d86f30b6e429e35692809c0f18b47034a358022004c0078a57146a293e58a930b1202536a51ace7f1552341c8678b15214e28d41b280130022003c0148dbb2a36009c5968b1d13fa16c44638cff07aa293c70f805713264be46ab89430cea1bcc9248064a14f004c008800f0712429c0148dbb2a0e2cb458e88ad1fbe40b451d94db0f3e295c97c86770d5a329c50350a780260044007808f0616429a703c5c11c0d1be62dc86f913cd45be1c98e74a2c3300c3448c5ca11b0c0c92b48e991d24234981515b8c3e06748e2514d9a32340489dcea51e9140761178f08947f0e541818925201a064451f4e538f360c0c97b93131ca535de023852498fb318c27382290f221bf48b18ec918fa35dc1868ec1203a5552419c52b10661f32890d1e502f21c2c39f856b0902466403651178b8a12b42fe91e50e7d43860148bc9183e542460e50df965600a45a5508d8b5201ac1784f9380ce1a9a4a9c95313d93dfe384875908fe021493c4f7d8b8622827abcc07182619e46024f0995da02c470a4ee993ba140a773cbf518ee176a646c30523960fe446c8c6f1ea605b46464edd980e16bc5fa4e9ba11a00a4701ce031dce2fc273bcf7f18b939be60c8c230fe2307270dcbed093e30f2075c0eb02ee2382701cee71dd137de3c983bc9bcf295408c4ddb844a19aa69ac8bd117e307213cc31104f133a6a39806c995318b42e08ca8997b18b4a094ca9a29a33a264cc089033a379c7774afd8b8217ec99780b1002e33a4a50862494ff47dc6124a5f820a04ea4e8c94d23ed208e102806c8f63205477a45d386263c22264c4c5099231ca2b2c1b517fd14467338c23186219dc600448d8a22012a03fc79b115901561c486ad06060154625848d18aa19e403f8f2d17d23f7c5fe8ca718861c143cd8cbc80ff015462585651fbe1c3418186010c9201fa2b2c7110aca123462a8679117201541818389021e16dc3568aaf15f62bb406280e501ae2ff40478eb508e2277c4d286510ca63ad44f28cc113be253422c905d215e15e40c080f9129e274484f94b50a61123664c87b100aa312c18183890d5a180432487110c7a18ec5f48bfd0cee329c621870511423bac57680d701c2174c640848d1a021f9442a94328f63015462583030d5a3cb45f48c990c762ff433b8ca718861b6638286c98f36394a02ac60100aa35542d08c9880ab230c3768303071216dc3568601155e2bec59f89ed0d9233f48348a7f1fbe16845f4877517fa277c4f291f70cee127c7378055134a33046218b4907f21944329871d0f362eec29687f5170a07947e546c993da1b2462b8ead01e604449f446c993da238c36c86c927311b6618183891e5a2fa48fb8c431d5a03cc96546c991861bb418183890b6e1c442b2939f08064edc5fe906909aa2fa22d0c6490c7a18ec5f48bfd093e19dc9a945658eea36fc31e8de28a2f32a42ef44d9a2de151a174c19d0da5087e4628c5083ff12a428f40bf80da114c76e403f85de380a01ec21f007a18e469a803f080602fc28b850f03fe532403641ff88060e5c0ff8d9b2a8a0c2427e82e90ac2208a0ffc0d7080607fa174c89d113e12420ffca5f049a359a05fc03f0806087c01e86391a6a0e5c02280bf05d20b8c03681ff01ae39dc27e82270606456c124843106b9129621b846883ff100c69a8397008a366c7939545061206dc11384fc817f00fc9f7821f1bb607fc0368397008a099401f8403007a035c0968af11d3602fc113425d81ae13f2113c4a50026135c86f40bf849202fa01fc03d044e04b431e8f93007e376c19b8e4a844f34d41cb8f27056a0c0c22e833a843f34d41cb80e103723c9a05fc43115f900fe1779376807b34d41cb8045027237dc33680d7036e168436c803d043e097401f80bf007e00f469a866d036e01141cb813901ca1e7436482270026))) (q (q (ReplayFast.packedGroup 6 0x1e842084d9186060d646c8818f203d352694b83611b9a51ec1818b7316fa49e447e8b8b170a3674a9584331a91373694b8b7d1212240c5b98b89170a100c46c8dcd249631ba94bc36116de3ecc1b68b4f16fa49e447e810517162e1451d8d9d2a564d0a947cb830fe22dfa941c4ad0e7d4a066ce8ceb24ff444c476527b85ce4d7a93ccb7d11fa2e2c5c28d9d08663a84746884b10a20ba47e352718dee279c0e4875289fb13f45ac4f4991b63d2446c51c188164702795c4031f2e340464d88131e5542467208e45197732ec00748119022424219bc0190e065632075c33701d5123607e8167091a0202937ceeb0da9499e0cf86d2a4cb1e9c75b50d38e4e3b927b1c40318de207443d90d31ec5400646b900111b1498603386a2a4af1c0c1034acd959a0a841784d298dfa34a2184c3070612020291ec0e106f60cea918c2531016439418f800902f2202206dc0db010148b6282936e834f0da408b8115034e511a890c8ef11da5534889c5930da5436e41183389fef1bfc4018ff682df05bc179c46908de0b0c1794f2b82ee0e3c7958f62a1231bfc405831f11ae05e403682a72242444a7d3c6ff0fd65474564928d227e436a755c79b1d55204640888d70a1b33442b589f286270c4c04043518b1e067400742e59f4e25a213fc2290f2e3b14965819b1bd64c1497687090ee2042407e82e525ca012413f820d04c50b9611487970ee249ec00782e521220d4428690eb110948961c293229fdf00643848fee868718dc1a14feb8dfe1ce439d951d15920f9655a858d0fcd0f8e4238849001d0ca63908cc1149617544f588a718b6010c6128677186500761f18325003a0ca417e83e52321004661985d50086309433b8c49182a3ebc0088c3f194e41a45f740118712418462b400586060e248068923000a004243ccc33243e2fbc7f583f31782100c5d382f91ade3f3461286ad0cee18042d885d50e8a0eb462491f713da35544d989fd0bb6194462884930a4e27ca1d6c78d10f20eb27f5cfeb11b1487e3d2844aa2f7005470b917b0b2221a275ed1f31d79486660b88f91849485644d87e70b1a1faa903c7e70fda158c2a251ff8cc62fd460b85b1155947ce2e685cb0101476e47588ed19a6067c00751d986fe36228eac43923b54746946869d2395111e044808b088d466e33b8c24a15342a407d4d2b98ae18241e08d2aa32b2fa46b58c38a27f3ae41c3919b232a50cc89f95272686249a8cdc3c723361e6c03f88ab073a19028cdcc4317fa466c33a8be9181e329c8e3ce6b187147166d98d5528091f5e3eb9036a3833a9446c51bf9ae246c4220843f001d46c66b888ef253a46ae367800ea3371aaca93919b234f3ae462b519b8cc646643588d84a3333ae460f51958cc61a84797856f07e6109c96a51719ffa2e8234bc6970085037606e8080993b48c464e8080a2b725fc29c8e03030a3c14a44514f86060df49068087033608cc92a50858c6a22a431690510f1a0c0c346920d0e6a185493f501fa9de06ea37ac6f5203d003621b843500191c962e385c50102226c2598724a07318948ad8620a0531aa48e24e1d913e42123b5c7050ac640a43b549618d622fd212ecc3f184e1ac460c40b1a3ba19fc4b04085a6421dcc70e899c81070e2c041808508060c0c11492f725fa4fbc03d811b1bd6095c2374085913a1c1c384825d1b35020e058840306064bdc03d8083021207d404292ed0b962282058d2f725fa4fbc0589038a27b17442e78080a1eb18a431184e10c8d38760cf8e1c84bf1e5c177825e81074c1c97e40818102020a86bc38b1f4a4b246744083810a020c007476b8faa1daa867c5ff0bfa170432250c98d8a4e3a0a6c14d0ce1431e11487971e1d41e61cd91049f531e4c7424fa1909e21340074f558d7a308a360d0d70d8231c2787c705229d398e5ad8b7917ba2fc45568c08825304a40244e5786f64032708cbd900522f2226fc443088a137c0074c7d808a408c0828e110326395a631cec918fa08a46318cd503360d6c273933888ab0e5c22a47a98f523752711c5b700ed37862d892829a2f1af47314b2d8dfe202c58ec8d70e722c562b58d0485b70b6c22b4a57888a003a51bce9b1286264c2ab8bc713c22dca2abc31507aa0c842ab948d0a29281e5e48b7b15c230624f0c315179a2f140f685af1ada558a2abc55717ed26ae2b685f689fb127c5ab42b3860a0fe41e782b300ce01ac14f86a31bc11236916873880c70fe446d8063091a00a4059c6950459018e1fc88d911b615bc1298305002a018c64d806d22e202cc932406380ce05dc031448d87f2236446d856f04a60c144f0829f1bba01b468b8177039e018a14dc30507f20e548ec83390676198c07080d7091a0a6c03688d90ade236a246c30507f24a5c78842b79f523d52129c30507f2236446d831f08a620840b68f5303fa0aca046cfef09121dba013c38f1a02100c68c8027080634041c792c108a61ccca2a4027804e11a447781731f41009e21b8435147211bc15282f28037321c7208013a3620192008cf0f0c6a28fc491810504a61234313400f8022003c009801b00ca41e40068b1d004e464c985402780ca009c863402f8f0a52a2006c065218e0034985802791fa536a006c00d21920194863877f0e86004c008800f00522cb401782b7114e291401385ad0b62) (ReplayFast.packedGroup 6 0x101c95691cb100a1fbc289845f162a18d43b48b831a5a24045aa8b8f178a2ea417c802a8ed32404805445f915a0e2422f47238dda2f444808c2a88bf041c1e1c64111550b965b882f916dd04ae5aa8b8f155a2f12083c8ab115a3ae40aa8c6f0002236c20383d3255a472c40287ef0a26537c3168637020e3ae400088ad02aa31bc46d8407115618dc31694df06c2327c40e88050fde144c0958c191fae302461f8be30b6e3a84178828b11d220bc425939b03e6342a095d4df05ca04ac5bd8b7d17162dd45bc86ad0b6e3a84178828b11d220bc42581f31e0e2e02095d4df255a04ac5d38b97172a2e647dd8b911d4216dc3c382f1051623a4417884b1e0e2e72095d4df11b60f4c8e581ed025628541e18999178633043c3871e82572f045d78bb317622eac0958ea10e3e0bc4504828b129a23a48fb884b176d0f0e0f688db07a628546a883c285cb1ba49cd86ed18a23a8442582e51ae50f0e65f81ed0e46483c2498bef17ca17f4750884b1ae6226c172c6a911d1041e1b0834d020e52941728baf20ee2f1c9078bdc85cb07b41728bc917a22ea42db86ed1bb2264c50a42e5920230ac5628be082572dc43c38baa820f54e45cc40c381860202000c155103a041c439800111da22b422f82c31d720bc2000ceb90002144c0aa8805103a32b41e18faf1bba380c083887318de05dc0b686751cea340c6fb838305e20b0c16082bf14161dc44fc86e9113622743838f7f09821d64061812b01e60b94a6a860513ea257cab082f91be10b961728b9517e22d6c83b8806878722b41c18eb9020e055440e82f10116021c1618001267a11fc5054107915a0e1c08341df91da067c4754107877a22b42898155020e077c02b828b0786541c3b4892f801e1b4c42988ea8ed320746ee88e31d3620149cd836118de05cc0b68cad23ca19d43f787651b9611143ac88ef11da1aac41788710ed22394427888d175923965cd8859176922363ac884f171a2dc45d98bb116a6243c6ae8ffc909f011c74d884f10b22e7c5b78b13159e2a0c5cb877b12ca3c0450484c11c623dda42cc2f9146d213e5ca8b79197e2f1a3b4d39b154e2cdc5798c1b18822edc7b9896513251d9621b846a8787077c02b88ab115a055440e8ddd1ffd0a2e7a68cc283b705b44fc83cb03b60a220efc10700030554402851327360ef445588ad06c220746ee8c6f02da32b48f286750fde112c7e881df0c620a2c69a8df1051652947018a6500020d365b9890116f90d164808bce80033ebc487877b141228445098cf7129a26944a1895d130652ec17d82fd000212f442c86050c12346c91c81810ca62d72145cba7171630fc62494e10785077e0f981df0b5a225c23094a505160d14696892f17ca2e445e18cbf17550d1618583cb079e123c0ee90b0851730ac60b8be11c762fd20efd2f103be0c2c1e583cf083209a4a52828b17322df45f091ff16bd0a2e1a286b105150d1660d8bdf0a322fca145c28b17f20d145fd428b9be224045aa8b73155a2f0a0efc7592a26077c6f8946305f228b20efcbb7175614645d64107877a22ac456815518de05b440e8ddd0a2620148f2844b1fa2356c0ef889729a6041c318805725e2544c4728d2d1be2068617c8bad155a2d4a083c1df112e0bdc0aa8805103a32b48f28c6f02da22b46ad87591fa2112c1de8513041e22ac0bb81731bba206c320821f1f5e1b44283884f069a136c28588891bde3e843b487650516041c0d0484f8c8210641a48ebb105e21c44738a6312fe12f442786048a0f2f0417c8ba683bf0554402881d23ca31bc0b688ad1ab63f4422583bd06c222ac0bb81731bba32b4289881b111a19040ef821f9d42212c6b98d9f001e067c47641df8c82380c3ac820f1f5e1b44a89821f069a136c2858507111237bc7d087650ed20a2c0d08fcf020f077c01dc10700750d368d78e971f221dc47b2889b1efe0d340614e9790e23e8492181a11d2e0d343b7421f88320d2475d882f10e2087c427c4c124863a5c3b7421f909e2f0410f8c14909f213c78e4ebba1ba2222446c81d1bba32b428988050cea1fbc02b888c9ab70c2c1e5843b079e42c41a48fa103ba1db2446c631111a2c54472892f170724045e6492f911a34b43ac892f170534b64808b7297072e0c6f8492f91261bb44978bfa97071e1c0f6871f1422284c6b086e32ac6155c5d88d6b17592c563188c2b17322df45f08c2717962b1687b8bb2925f28b45cf8b6f172e24bc5c84a2d945a2e0c5a786ed100d28b60f68d5b16ba2d945ab892f8dda1e1c8b5488d986624bc601484f911a34b483b47db971630fc6018c511bd2480a3acd2bb1772231c60e4461958a300a1a2c8bd1062239ca3a912482ab055446b88d902f222b4455846100da357c151888b0b0218dc285900100521f6c3b783451142385c7cf415591ae23640bc889b11561184036906b1abe4a34151888b11063d2c2c086371d76142c80080290fb641047d0884f0eb2424c0aa4461915a05e403587b30d3a159c2309065227e245c20645138f3e205428988ad11ae23640bc82a308c201b42b58567145a09548324b05962a235a289c8150f3e222c45588d711b21ecc0bc858100da144c1538a2c959b2c14566873a98f318c43cc84e118f2164c81c527991de10dc0074dcd8102003c94884a92a9d20b6043882c8823)) (q (ReplayFast.packedGroup 6 0x4400087930f5a015ca958d9d1d1a3b6442882e880230044750801d11de330c52b401d802204ac03b801d00ae175400f884f00021eac3c987ad0eea144c35586411a3e087c083412b80ee007400880570baa007c00087ab0f261eb43ba8513191a072c0839527087a1aac476882f20e901de008812b003a004402b85d5003e213c00087930f5a144c194838903960d34402875900ed0d36427834591b237b4800407780ee23920e5c84f00021e4c28986e9273649244028845200e1f9203bcea10eea0d142658077105e23ac3558c8b03962e6c17c8bb480ef1dd476d80770d560bdc4778cc3198a3c5a1a2cb9d186a2f3c5c08bb706c655f2194c0110baa08da00ec0110baa007c42780010f561e4c3d6851317be00740958bab118e223411bc1b3255a0e5402b884f00021eb41818ea1259a0bc48008567110e21444978ecb04a104aea938389061610f41ac819d25a1007600087ab0a262f8c3c98be50dd6004402b884f17be2f0c58f87ad16ea2a3c56d85d5003e1dd45ab836f025632348e58be1172219d40f68ffd01a227ac4f486e3003904ae00087930f56213c5ef801f0f5a144c5d588c7030a2232008c0010f560044a3c8bee8023213c0088c251792240460b40118baa04ac00087930f5a144c008823706fa347c181868d0e5238540e981cd1a0e0a5630a88a0846f004409585d500021eac0c2c6411a3d0046000879302563b7c0c2801f109e1dd47d78011046e19dc4808295178d08de6148c070dd6132c6538d170cea439461541858a262f3461f8513279504ae2ea801f00021eac3d68513030a40b497894a5030a40b400f884f00021e4c3d6823702562dec5cb8aad16b908de5ce8b81155a2d8a095c51300021eac00f87ad0baa061481692f1069a144c00087ab003e1eb42ea8185205a4bc445f812b1be2127c55681ed1c0e432c5a98a112396358433a8d6a830b175400f884f00021eac3c987ad0eea144c11b8185174e30fc5ec8b8b18921b140f683630dd60ca211bcc19180a2dec60d8b97093e07b48658a091f5e390a0c2c0010f26007c42787ab0f5a144c11b91cb1f5e19d4a5285d5093e176c4ef89e5129a33040c28a2d052a302c7708b94852b329c1a24237917e00043c9801f109e1eb43ba851311ca1af4a8981cb14c9087e7b885d51c5e27b46db81cb17362ed45b08bcd05f20d942ab41cb9c5e27c464989c913da36cc265849f0dd626346e984ff19e608dc172401f80021e4c42784bd0a261eb470185ad205a007c10f837d06061a343948e331c29007e42784bd1c0640b454b80010f562d6c2898b370f5a2a6c44b88930eea0da40f6801f19e6354476a401f909e12f4701801f00ae50dc230401f909e12f4701902d152e00043d68a9b0f562d6c020879316f2144c59b805708c2225c447877511460e0c394882d01d6087c2dc8369003e07b46858b2317e62fd44b085bf0b7a072c4be89c714c234b412191f9113a0c2c1868d11175a0a1c21288e7105e50d440287e68397213c25e8bf315be2c8c00087ad1536144c59b81ed06d21e4c5bc87ab16b6225c4498775119236cc6db890f0e420c84192849d1d320a540668f2f175a225c4498801126628ac10a81ca9a5b0da4020895712fa271c12191f90422525c0d34d0b912e16c40158c1692c325845f94b79983616c45fc4b5b97be16c45ed4b37983216c45fb4a9b96f616c45bb4a9796b216c45ae45b980d6019c35194dc81d74fbc1818f6301d636c225ec979097a18b42d6851300021e4c3d58fdf1a3e2bf494388af068f32a41a38da7114237b46d244bda5563f7c9438893109e00043d587930f5a1dd428985b9178e2a5c6048c05164e2b8c5ee8b7918162ebc5ad8b95180e0d8c02081ed15c206bc4cc899b198235e44ae872126ca098408c849d042a0b6406684bc8b7316dc2dc85bb18322f7c5bd8a9b172e2d745958bb11792306c60b836315c201040d78999133635e44e4895d166d2e0e58a8116966f045c9b291f9162b03dc6884ac5982a16dc612446388c606dc1f18886946f4e6c3ac89e6945b2dd45bc8e2f170127865f988c710b1263637584cb194e322c33a92490eb125965d38c3f17822f645c58c491f9a381a472cc09175e2e545e38b791c0e302a446cbe317222eac5ba8bc31c0e2f9242ccbf7175a2ddc5fc8b931c0e2f12427c0010f26537c02147239a7e263225eca2b1265117e33b9588843f2e5c2d88b9282ab330467941079cc62e52000c51302aa2014637800123964ab446d84071d7222b44558361020e117c318863d043e238c9fb95130e46238c25e884f11c6544c42c8901176521666f8946305f216bc6b6948c909f2e3c5b98bc717520be44f0428b8112021c436421f9d72000495688ad02aa31bc46d84071156117c31e8631020e0d848e5881d100a1fbc289885900523a843ac82f10516087c497939b03be1114417887111de1aac472884f16aa2f2c5c78b73178a2ea45e482f903da45fa427d39b0eb2213c5d68bb317622edc33b888c909f4e6c4b28b9717262e645ce8677109d259617c8557133635844b28b4f16f62df47fe8b7692cb0be465f81ed1852306c5b1917f17f121669fb8ba7187e31445e086ed10b1117e08388ab115a3ae400092ad2396117c1c487698c82144c02b8e9088bf041c45688ab1d720554637800111b6) (ReplayFast.packedGroup 6 0x13f46b0861b27322fa461c8c430dd6146419487ef1e5e2eea30dd1f319be184c8e946118f4e062a2e9c25d2866165612e80011f3642fc352800104ba17042d692f10a124f4c47c957f16be2f8428acb7d155a309a27ece3d0bb613f45b042d596d6300416a8bec8a27307c5b38ba119fe2eea25ec3d124d60f2222ec89f11361b220d5c1ab0d0232cc4ab432d865a2d547ea8b50865b0cb41b4836516e50cb65c7836f16dd0b565d28b89155a30f212ec5ad23e617242e0825d05aa0cb420c845d0002310c662843d21221b341a288eb0fde20bc02b875917fa2e842778c1718562ecca6984bd0de63bec4cc8993144e11443e6864f1c2513be69d8c1f16ce2eecaa884e39ffa356470f44bd97962d7c5d994d307aa03448ae8e1e8903000460f88c3189511768f9832d08ba3a8c662445d84ba4fa21a6c8c318450d1e5e28b55171e344c5e4432d8b9a172c47786cf0d9a459ca4542d990b6217400742d585aa46c216bccc509d23a9a16ad1f31ae23312169c23922760d12146d1f30f3624f466f425d9a8618446ce4237a336300a111c001286502ee73580bb043f48c440840bb843e1e3431685c100a602ec8f48afd1e52018c40440bb8f1a12b465480bb061a2a8210fc80b1cd6425410f82230c5a17044588053065a074416985d322323faa111c6ff10161ce484a918f2832018c879421f8dfe202c39c9095095a12ac240918f00c63e9a0c5c703269104ae0008bfc81d7000461640af844626fa051d343278d015e0008bd2803f14ac94440118e0a47ec42a8665033e1b4c5a6858f1d4d000602b8979015e028c008801f109e00043d587930a262fdc5ed8bf317f22e4c3758bad118e0be4075902d17ea429c5f840eb909e00445f980af175a231c051851317ee00043d6851517261e4c5fc8b770f562f6c5918a9300ae350c224801f0eea2d643b4836900820be43758f99128625f450b8a091326091ca5d872107b2396416e849d126102be02b80010f5a109c46a91ca8147015c1c18d43109e00043d6851327de4aac2018e790b72494468391ed024203aa02bc0110146015c0578d1f0c5a518a057c0af014640b4008801f109e00043d587930f5a144c095862d0b8222bc1a38afc825727845d640af8146015c008928728c5028e008801f109e00043d587930f5a1dd428980a3191a472c9438bf517262fdc5ed8bf316ee2fe45f886ad23ee07b437584cb1e0227b44178db31d3240040358cd10ace221c17882bf1d421fa4a1a40a38022007c42780010f261eb43ba85130256028c5d48bb5162e2a1c5b88bb1176e2eb45d786eb1fbe2d4c020836f015e2e3474e818b12ca09746d3892f07a62ecc2b986ad035e47dc0d089ed13ea36cc6db895f23c649a45c1418b8082132c5438ad3162e1af468b8f0723462ee4417897b138a201413082d50a0102be00892ab1759028e008801f109e00043d587930f5a144c0518bf3118e216468f8641046e518a051c12b003e213c00087930f5a144c95580a318322dec60d8bc9172e301450389931c0e25347e687591c5e1aac4cf40a3918e04ac9558fdf003e00043c987ad0eea144c47280a3154e30d45798b8116c62f3c9dd8b9d008207b41b489990dc60f5417c8d79113202bc9b282610de2427c16b89748147144c00087ad0f26007c463812b255623947ef87ab0eea132c10f8da707a60974497857310a2330c47686ab083238bc4f689f113ea25b46db89b31392324c4af89292a520a340518b9b16fe2f34613804106d2062c0d7847b0a02115c2cd82d705b22a8a051c4cb0dd6374c1948b6f15062e3c5cc804106de06bc7438119022e028c58a432985f225a2146cb61169e2d545708b5084bb132c0ef8445105e2114477939b1f0d087e28980010f5a1e4c00f88c702564aac472884f12ca491c4f694a50dd63e646f841a189964614717412b8022007c42780010f561e4c3d6851317be2f6c5d588c725562232083cfb70ca100761ac83571ece00541194011800200441c1821f11ae350c2ea884f0f261eb4083902d105a40046688567003a3f1c30c810b0c36003c51c859510ee11b200ec51300021eac00f8107205a00743d685d500220e0c3c9872901d64bc4427821f1e5e3ec446b8675083210c4095882f07c64e6c194825d034225a4ac48d61051a31da0d0c2e529a61ac45ef81a1172d0ca67d88f1d11ce534c5318a610a72176caba828d8baa127c27e8bdf1ffa2e4210fc81b10f6357c0e5cd8f08dd041e42785d5002216e41c18d43003a00043d58faf0da2190408381cb024a040493d800f043e04ac40d887b1abe11ba10fc011070649ec00087930baa007c42787ab0f5a144c271846908da357c43f887b19a2235c89685950cea4e6c3ac84c109de00641198dbd19ae562496d828c8397041c00883830baa213c00087930f5a072c46b90010256159ca298fc6839700446a180010f5617543208c6f0372000443d8011070617543d587ad0096564464f846e825700442ea884f11b2235c800845b12e1041e0088d4300021eac2ea8641109e00747d787930706007c3d6804b0a2620bc43788771a023cbc46c88d70cea041c03b884727361d643ed812b1f8e106422e88e72b22298c06291cc825703cc092846d08323c74473924f29a9041e16882cf24f604941ae4077801e04042188fc6803b)))) (q (q (q (ReplayFast.packedGroup 6 0x101c0d891ac8a6334642b788d8893722741ad81d9241906c60778f26814b0b0c973406180aa180431f80610149060e0728d19071a4ae49268ddc814b2fa402a80a51886314c9bb86cb1fb236740148433189623b43558c1f0de620bc2db8d0c814b0e04300805518a64ddc3658d9d086623b442f86d3036e129423684052359018602a86010c7e018462986cb23160e5c3648dfa80c32fa402a8c5318863fe43be93770d963f640148c4b183e1bcc2db86ad23ea06844f682110052307c4fe82f70cd50156087805520d23f7c67e8635181e20445f48043183e30b43568bfd188619dc6538c391cd62fa40218c1f0d5a2ff46218677194e30e405280610ed102965c28c432b3a11245fe8be90086307c33b84cb23ea27b46aa8e35093612544bf8a0313e2324c4d986ad08b216c459f8afb155e42dc328927102ca0294647891512d6274c0d888090a62060c0c081430f7e196c5dd8d2b105e20aa0d8c0750b3206c437348119fbe2ff48348be919fa30b431a8c0f00aa010c60f86771886132c8fa89ed1aaa38d424d849509261ab46538c3913e2324c4d98db708b216c40878b3f15f62abc5e9939f18ae26ecace8b8527d2018485b865124e205940528527191e11d44a480d5062a0d8c4f983d901722eea030c48100c22042404c9b30b6242dc3289271014a245468889d3127e1d5441a85308e5320bc476413b820a0e240258729147e04ea3f0c4cb0b6e1f6e3798d168ed3315445c91350ebb00a460f475b81ca28ca2d0c143192d11d6329865102ca11d4644429b8b6e307a055c07f07f624b46ee88d680ff236c34f8c9a80ab168462b85590712490461c8085181e03ac03f8055183e446c002407f87122b94920807f1b7e2e1404285a1275203ac61c8be91fbe2ff424f8c0f2792315c3a18afb155e2e840f6875b05362eec46082f908be1efc7cb903f0cea307c71a89eb13be279437786f1129a269466086092206194485b80ab1f7d1d6e2d09432853730e45f4849f1e5e291c14d80b30fde19d45d08c1f232a3574824445f98960014376845f183d16862d0839b231622b4364c43311da1d8442f9325294516862d087ef0d92315446c80850da230e40148c1f181e0e247ef8fd101d6400402a8ded124e10f43b088ec8b431b2462a906700fe02143688dbf18722fa45c28029183e303c7ef8cfd01d62ff42d08055093e27948cf8ba08da31e347e846c98052307c46483891fbe49045fe8c390d92312c9ed86ed27ea30b467e863d17d21aec5c2879b1bf51b268fd843327d1187e2168468842f18ec45740ff81fe4bb2042c389020a021444f8d4723e502161c4863520463194274861f033e021444e82168c3f219430f40858c6a31942749023033e085c66a830d061e021230fd3210c3e3b0226cc19f2489049e27081271c2e47cc26c46bb8cee127c3c38ca28a9303942a44661800a174601493988b9f00a462b447f873a186c31b80490c5a1e6c23f4563a1d608340358580888f1e6c1c38446873b18ec1ce91d289b331e44d344bf8f360e1c78c911d0092111e53b84471c0111fe1c3822914ee38047f7844785420832215c029000a3e6a14fc2af008508b6320861a81fb102445490a8800b158c07e80050d3232b46e18d5f054a0e0c096c46f08ce064451c40fd800a1a64656867500021844021842b01fa158c6b78dc3207622b44578d5f097e0a7c15482a500fe1dd42378467025a06dc926822d088e227c21790f1061a31d404044479142173c2e88e8f010108b63748bfd17d230e45c28c0f1742127c89340fd805200041cd9432800b03f4308847f085600141c48001008600a4116889b113e173c2e88081045e0d6c1ab810109b24cb422390f920de4f6226cc4eb1492520207ec47f0c22010c07e88a10606198207ec389113a136407e835b0eba22b2330c47f071222b4000861100862284014822d0f1a236c11c8d5f080e334433040058712010c014822d0b9240ec31a8eab020a31940029105009604ec3ad90f08cdf000462b442b800218440218029085650ca30dc38723a514ce114877088ff11fc30880430a661bf4878453380021844021802908fe14cc116823920da174446b88db055645a4a3493b08a6711fc2e880010c22010c014822d1ade370c75288db1abe334433886611d1622841c1910d089511fe0008611008600a4116847f09b2158c6b78dc313aa3a9468c86611e16186c3cc80010a65186e22585638052088a26cc7070e12020223fc8d70002184402180290ac611fc3c688270556236a23fc47f0fc23dfc26c447f8b1a21a4aaf808708fe3942308c0b30d751206240802924a6000499940b3805202cc3318f4111b618ec946866f1e711206240834c80ff0e7403f45d391de342495985958882003a1a6cf83069a313a27ed28b1bba20848e740b9861610f4a9388ed0b265534433925b05962cd41e883fd017205720b1c16323e6227c1c484fd141a012a27ec6350b8217341c48a5e84bb0e6430d416382c6165461641638b2a097462b85c10b2a2ff42e48595183e16b48f9825d0b2a2e842e981c1117e19dc35884fd08524e6405d8be9155e2bec59f8b67170a312c0688ffd06d201044ef89e9134a257c37186510ca6370408a852d0a52058c055891903d232444b3817e89fb19dc45f85c10b9647cc2d683990c22) (ReplayFast.packedGroup 6 0xa56181820924a2074c683829502192b9618183ff05da407c7254ad196d62e241b78bd727b60da45d28361236e2e245b5837509720da45d28d7b01e6495410893db06de2f5c1de87ab17da347c3ba83611cea311c18184af1526494441683ed245618b46098aa1803a2a5e265815b230e16dc7374a93952e4a3c5498a9b96ca1fc45b04a9797122dac549c375097249549288e78950f464c9ed4a778f2a16944404a65909620aa52fc3ed060a0fdc1bb84271b120d5c0ca83cd058e075477f83aa832b297c0ca801494bf52740ca8016947f37ac1ab4a3d8f2e484225fce53097d28e61c38c628023513400848658b16499a13bc27710c92026382880884ef09dc83e8bba945b10cc8fd419b86fa0c0c1ab8d0703363fa24f9c37d060608bc4f94a0d860644744508707010127ce1ab8d0713c3066c08649d39ede02024dfc1cd040d26ee3c6918e84ef09dc43241a3a6c6068a09dc635027509de6f982768b5704246544569896615a42d58dd50e8201ac92b48b18c5a22c24b8d08d2ab6414c4b5c701010109de13b8eb9177501fe03f92b721c9182e3168d4284ef2edc5da8b710ef625c40148bb104ee1bac305862d0c6e2ecc5d78bab12d616dc3568ba9131b4884783460b9a8621920d1c4cb0b6e271c4f6860b1a6203dc0d1496b920e25aa4b8cbbb00022efca4c8bc084ef09dc5e08f7900862ec45d98bad0cee25c45db85b1176a1bac1c1898d17561de424f89eb1776078475c868d1d3926365dd87ab115925c6816827717822edc0218bad17622ed45d7897117560e2480c8bba84ef09dc4328fc5177521965d988651c5a2ea2472c63d1fa509de5dd8bb500862ec45d68001177e19fc4b08bab093e16c45db85190bb61fbc3f889df177225344d2899f108a1aac47686512a46149c13b88e492eb1ab465349718d7a329c33f896b90ca2efa4b2c63b116121fe5d591f7175d1d6643f875892c32efc20780291a792526184833e927b18c43cc8de292630bbc219811111aa1d2c0c791e091cb1b3436791a891ab10cc1bf8466911f3e740fe815c8ab7156c2ed488d81e63ab243fc02927ed21de1c2863318f921be17e80cb064921a64478893112e1762432c001177521660ae88a090671bac0d048279bce177223ac02108e904ee042813a817300a405c41ab819e06aa3dec5d51e09155e22485568dab037ca3540278002009a2e6d4d31df5171e00094d08b8b0c24779418b8032062a271c6f3106512f61868a0c896f054c6fe430f860648f213dd1f304f5097618591d484570c0c72b41bd98f6037a0b3d03f000905762e2816681bf0c340ae408181be02020a7c14f0101054e0a980808213042404040d981b2020206bc0d7010105660ac8080816b02d404040c18182020205bc0b70101059e2e3808082bb0c3c04040bd817a020200bc01702b9005600a815c821b00540864137810a394c12e838318c612fa077c30301de04dc36786cd133a059a09bc30301de04dc3de816786b221940b38ee4826f042c828830301de0224045813709ba12dc9848dcd1b62080c119413781de04dc0848ddf1dc904de085808920a20c0c07786232012483477b864682170c0c0778e57020a248c22284431f564d0c80486d504663cfc04040ef9136227c2e085cd23e6172c085835b06b208ac1108af1086633149a180ef1c3a04dc0258a3f10b104de26e86330c4d03be8f9889f02160d6c1ac8cc5104e11142e6843d086608842e084bd01de06f42718133026e18cc02544e3805221a46108bff17462f545de8c2f16d20f5417c84e290d33a8c823484f985624245e84827913e042c1ac85cd06b647cc1159343198a10cc2e58af1109e0ce4413485999ca3a8c949484f913e042c1ad91f304564d0c1ac8cc5086617342e58af102ea0cf4413ccc3214612f676b81628217042c082916711de47cc21984bd19891b2e4848b98897b330c823410b8c2a47cc2e0810520a21b2c8b3810b0b96173444f8b6917fe2e8c25e8bbd104e36745ea44bd805210f457c84bc904f0d94068802918420f5417c8323133635847fe8c2e8d972b440b146c9984630c43568c128687241c5e440ed9cd603b436441bf80aa2d9a0bdcc8711d623bc42d843700c903b640586cb06861a8441390550dfe213c43490730f4a18c42258859202a12a4040830f114203b406080bd1c8a08cc1af9021087a06fc0bd4869a122213c1a1880310bb015432048599dd643a2407cc3117ae06bc5b54343a0aa1bfc1a183530b8218b4186830f1e5212b455043439016200c37f884f0c760d0c44f85c70b8a020442c880f1152077c47588ed22a204349ba858b087a4b0a407c80b1006203a42cc85d10b633143ea880f88964fa23eac8a9003a23ba1a1c343101e1bfc24788a121da0c3c040885910b61f542788b3090b328f4476853f2661213e6a1880310164fa21a1d0730f4a18dc259804722560d0a41fcdad1ed20202413c30306fa515c1de4821a6d22fe2052c46f014a11a2408d1611865202687890ed01011d763448e3c8d9700a4364c80b10064e62335d05301b60cea207c83f1ed62efa0bdc40f02f50c4e18883128cb715bc234846702e60a9403644a58c021ab43ae93a883631e147b640618c02015462980610c724ddc36583810866367494088ed0b261b4c181830f05d206dc252846d080a)) (q (ReplayFast.packedGroup 6 0x112c3c9939b1a8618b43ba83831fbe36bc1d18c4916da30545f784cb052a2e9ca5483691412284c67b86e30ea62bd41088277093b109c92f429588961e4c7ef8daf0d4a0e0c4168d430c5a0e8c6248bef182a132c5b68c3327361dd4240845b060604d42d1843110f62b9480f82951c9635a41e9849d0422341c0cd810d0101127626591831ba6285c13886df11a504d61818c1518921dd41c192551af600741088233039a03cc7af9187026a2b121d1c77505be4e6c240845b270a560c41884cb1da623e4489849d092e2d7c50b8a1d0082288c4b683a30f9a491c2ba852f139e167a315c8510b2b165447741a38082285c0d146258b6e1afc07b8608865f05fc315832f001d04e606b946f02710aee3a982bb0e9917ce1bd91888a9718b41c4837d15f9116e02d8a9287ff18b46dc42e1833239320bfc6cd2355016e464805b15a104862db8c6c80b705fc09088b71eea1fbc464845b11f239dc0148e6f0d4a4a3c0748383089610cc6a1882d0c5a0ffc02d8b4f04ee0c2c3ea405b9a8618b43528ed90866112c1c180290606016c92a8cb1003a08cc03688f10032382c42888750a9617c42f9857082ff3f7c090c8cd116e4e6c7ba88c91662010c73785b102fe406c09087bd0fe2127c620877908b63bc44f6897523ee0b841ff87ad20f105fe54d817f15e23dd431287ab1192116c47c8e770dbb36e43208013aa563a8c009417f9eea18943d587bd0f5a4a3c0208b31119203a445b80431cde16c446588cd1a6627440688aad19fe4774413845b186e2ccc4ef89e90dba06b43fc89a512be42dc72781151b5205fa312cb31119222dc0218e6f0b62232c4668f7508b623e473b8d2115e2189471e827713be20ac669842d233a26942c992630ca6003c09f819d1c992d4631d8d028ba7174c2c291da966f169400748b7919222dc73b8b3716a127463fd87f7186d22de7ba87ef11922d5c2198df5116e27425abc6031ee92d4e753810906aa1c1c3b94a778586003a299c7970a650d3e44e834e909b213453b4b5191ee12e24cecfa1133a1dc24e8c90509711e0e04e878290db10cc11589308c4b23243128ad08df7220c7a5886c8c4b3dd446486250f261bec598804316a239ba37dc8c913a21bec73749d191922d4c0748f750c4a1eac3de928f0f26241c6fa89d10c160ffa5a8cf750c4a1e4c9cd87ab0f7a23245a980e9251e0f7417c8ecd19fe048454d4625920e37d44648b5301d24a3c18a8e85153618940148b371cde2d3c1ff902b16a11bee01486fa8c4b23243124b539eea241c3528df496a333fc5984b4f88b619e457883dd05f23dd454989d10f7a406c6d78a9b1aae2cc24e8c2f9169e1fc457a8c4113a2264a5a7c5b7186e30d48fb89fd13d92cde7ba87ef0f2622dc000844b1f3522de3c9911f109635cc3018881088a16146dd46fb88b6189647c8e76839303444134121871204847ba805f166d048661a939b186e1fdc3fc88b716662bbc46486350c7618f422d938107fe2cc402187bd0c4a16bc2658e6f0df6048422c89ed13e2029c6aa89b319262a1432884750f8207243ab4b37966e1dd479081f2966f085c59888c9008639bc33f8b37186a4e6c61b88b7115e18d431e8fd70df60ffc3de89ed1db626cc3e086508c4b1adc7eb80291ced03fe5a786250c42040c07f9028969f226c63391f2969b139c06f468f8092380222dc68f184d0c66964845b278503a618c80e915a312e4a4189030d1f1fc461543ff981a1fc460440e98d1e2b441ff836101d24f6a090ce032b1225a424f896d0df503a681d8e751a863f7c02180e91dd62d3409093b0969b0c0c24d88a081d30c0c88080e88d1f0c64947836127b62bc41b584b91cea0c641ff8ad127b64a3c578836b09720d8410b8b3120361ef481d81f3008639bc701867f0d1d2cc65fd87f117ed1ef65f387f117c51a3e9cd868f13be27944a68cc11c8e1bee7eb95248d1f47742ed90ab14421a3c069849f092a30dc5778b3318123f5c3fc8933122a1bec61a821503410c6656883ff06c24f6c2578c3d17121ef45d28f1b06d612e4240901b17da085c3c38c011c3633cc5088cc11ac240ec60094290bbe0c6449c4b15885e10c40074aa186065212543d30704551ef63de83ff15a24f6c1b08c3d15424ee23dec36107fe2b441818029086604447378ceb06ae08ac0798c13150e2c5404582331c1630c406280e51d5a30044f68d550f792c566ca82e911e12a8680d8e7515412b461ff836127b62a4c61e8b8917ae0dc41b184b9174a39d480c8aa1988e2fb47ef8043152f300476f8c130d9214446534a9395262f344838c2695271fc45498bd092eb3b7c606897518552a4e4838c2a87ff2b449478a9b06de37d45688a9b251e0da4578830306ea12e41b093db0fde112c6a18e750eea1eac9cd85a324aa35ec10880f300b62a4c9288a97105a0fb434687f10c5a31046068aa117cd016e03583ff00b62b9254bcad1251e2a6c1ba84b927b60da422587ab17c60d8473a8c3515e21fbc2d18d7b01e64954108939b1a861dd41818a9324a220b41f6868d0c5a007454b8c0895f316dc8c34af19ef62e6a2d1c42f0862003c73a8d430606168a568c36127b61fbc5c48b6b06d20dbc1ba8ba517ae12e41818e751a3e2b4498384310b472b9414a8e79237a44e4346845b0b4617c42f9909b0ae1) (ReplayFast.packedGroup 6 0x31740208c3312ba0ea486a8e870a0213fc27d87130ffa30cc5f7859b18ba0da40208c1516962aec5838f9b0dca233c08c8117018e033407b89331c9e112c48a893b0f260bec109832119f23a4a27dcbef171622c45b6804118661acc60a8de9075230fc3378c57120214044ae8c5d06d20c543728f9b022e03cc22583830f26362462482770a0e13ec56149018982132c0478c4891631acc7ef872318ae30545f78c33000242fc62e90c913be25347d488419892010c53f422384463e6a395c0e508a51ace359872b1fbe300a395c6b30baa04ec81d86b38cde1cac39186b30d8a1ef685f8c568d671c8c1c1872b102231746018c3317de2db45c59397217e30fc6f486b300573e1401546b398062e9c73a87bd18921a3423086b28f9307844f547bd80861dc66fb8c568e57182c391cc5700023e6a36fc1af06de045a35fc62d1a060ffc57e46b383c21bac4f545a386fa0c0c4f985a28d5f19bc62e46258fce1fac2c685448ba30f2421d8439001d04be3d284b3116204bc86640f581ee03d46394599871e100c233846f03222a040dd457d898210d228bc4df070e06f476244ef936e128a25dc08b010e1b4c25d445f85d20d7a21ac95322050f0647588ed0886067c456800f0692163c3b843a787122592169c91111590876040833a81fb0344847407981fa315c417807918960ef445588ed083223ac35588ad03be30b40148c1f037e015459f8aaf15f62e8410e8c0f0da616dc2c78433087a0d241c38bd304ee1dc45c283d505f2310c11f863717d23fe463591f700820b4a11fcbfd0cee1caa10ecba111da23ac616802900aa1ef40bf902b086a2ff42778bd281fb238c7128079837e08fc10e83a717a6182c07e83c10f322fa403c878d000a307c11f821d074e2f4c3cd8b85008230e462586ed106e20e457d8fdd0eea303c1c180a5174207b41b48c6904ee3e64a73897d13da282412386250e450e9e07e88e3089250ca15ec5c1141908fe07e8079000a307c2d88bfd0b6e303c3168c2d1202350c5e9421d989603f45fe83a700f20af45d0806304ee0bfc44a83c10f1a30e43cc8be9093e1e6c3a180050eea120441c8aaf167e06fc60f8b8500820df426a906b080615345e9836f035610a44be89c71202140c4ec89dd00b225cc10e823e885336cc6aa85170e410e9e62580fd17fa0f043c68c390f321e6c03c80050eea12043768aaf167e06fc60f8b8517d2279c8b58041093e271c3fa87f308be5624281868121590af607e83c10f361e343cc8bfd00aa10a2013c005004e0e4c932914d1a32340456e825b9bba4794152812c81fb315c02a882f00f2077c74f88eb02fe1aac002877501fa39ac1e3879b2736096c15e821117d2310c5628c1e857b0c0c70c819b22ce04343878ee484b730e441788ed087a23ac74f817f04ee1aac0028ba105f2312c60f8c0f1ff216dc46240fd80f220bc476843d04ee23ac74f817f0866106435580050eea03f412d82bd22122e8417c8afb155e2cfc0df8c4b17d2310c5c28c1f185a303caa88ff9008216dc8fb82d393e225fc4e490050dbe140215ec8eb03be3a7c007858f02fe0df468f8641057a1edc5068ea702b90af6393888f1dc9096e3d28c3881fb01e441788ed087a09dc4758e9f02fe10cc0ef800509021c4412d8799057a0df468f91c10c6e03f4346820924a2043468342bd97421afc607425b8e2223ac0ef8e9f001e163c476843d04ee05fc21984190d5600143db8ea704b6057450682390cea312c5c28ba115f62abc59f8c1f17a6303caa88ae105f216dc4cb900484b700143208d1f05a502961818d91014a10c480f40798ba2312c62a8a670f362e14533878d04b62a4c5f493e92732299c3c693db090206fc3c6879b0eea0104417882b04ee1d0c61c8c1f185a1aec5fe83a700f209b415e857d174252a49eb8451141115f60878db9071e18b4219811113e623c40ce8fe90b890e9e33c85990d5e14ac2be8501138e09c44d98a23074e234a03ccc2d0d762ff433c8b3f155e2bec417882b04ee238c4208a3100f21acc5048a5324463a2446981eb07c224da359c82f105609dc0a18c2d0d6619e422889a50ca619542db87c9181e51b454d4ad1979219e45eb4549872a18ec5848548958b303c2db81a0953718b46dc8ba095271e64533c3c118ae20bc74693e8941b28349d847e3861644542e1848f21da32740ac825d0ce245e40078d1d0fc528e66fb8bfc93a3210c3f344bf947212fa4e7c7111f461ddc8638c4892eb2efc6278c2318262e9437985b729cd25ae3bf89fd1d51029620180a50671114e22982051b0217ec19d84ad0611114e19e84530681233635686b71c2115a625987a50c6e149429085830ad1232e7be8662813f0c0c04f4453913a445c18444099bba102422948b78e0625aa229c69f1bba114c10288b7067e22749418308916f3774102869f08a617d439f81fb12d5207e035881f14cd21d608787d5800206fa3dec8eb11da10fc0bf474d983e45c40df416982d2065235fc29b17a62e147038c428bc7077c74f800e8b4722845768e1d016e4ba4905459f8dd6127c6b183288aeb0004621454fa4ca2e12297c45b0cfe3ac214acfdf0896350c352862d0746178c14a8b7d11f22e2a14acfdf08961a946a1862d07460a542a743a38f260e0c4168ed91b3a3a342c982e8852b))) (q (q (ReplayFast.packedGroup 6 0x4f5c13487e70fd21c2c2c580650a8a1574988471397fa5424a2f44618df2154c13982711aaa22ec1ee88c90742118428888d30fde116c3898bfd28be267c422801b25a623b436985850b161d248b647139aaa09cc2a986f908c209c41ee88bb11921444469845b21220f7413985531aaa1be423088c90a2209c445d88d30fde116c38989a1062a4d4c63b874d133e211438ac8ed0832067c9eb86d304d2162c3f447139aaa18f43188e9b0bba0344ac28fc516cd11866128c0308c219fc71e85db16da18f436246f980521bde13985cfa34e031a2a9c2730b9e154a37ac4b50b01136635484d88bcf12b42f383ac8d6723b476c885b05d1154e35984d3136636dc1388d5511760f7417c83150dea42fc1c18ef7185a06fc5578afb183e49045c2874d0cf2310c1b48bfd11a639648aa862d181e16dc252865105d6154a37ac6b309a636dc13888bb07ba0be418a83a127ea1e7c75c88ad1fa20d846a28cfb03c23fdc37a8aeb1796173460b8b7d18562d7c31692691cb2301c2db86f70fde234c3418c8321651bde56686e913cd1bd66db8cfb03c23fdc17c8d450d66134c13888bb07ba232418a83a1120e2b5c5b98ad117a20d1c5aa88d30fee18b472c9155178e1be485946b39a8622ac3cf93f484e709cc47d8db707ba4e5447c8bcb0dea309c3598a150dee3ae45be46f786d23f7c5af46b383c207b43598b7c8deb4e5447d88f9217e2f2a378d0bf179109cea16827311f230b485f8c2684e7238c9cb8db704e6010ca1688f91cea1a941b08af516f909ce37888e304e222ec1ee88c90a22486446988f92afe4e5c5758a9f0b6209cc61386fd0de91bc647192190de223ec37b90c317891bde47185b111f23e6437493970deb16c433f8c2704e20f7445d88d30fde35543cf8eed0e711bc613888bb07ba23243788aa717f22bcc60d882116f2234c139c7f10ff61ff426989a11b6e22ec1ee82f91f32459437787151f9609cc1ed89848de3238c45d82f90dd6279c90c85b12afd1b961b08f308d5f1c144e844d389a62c6c337c907165d134e2698b230aa22d0c6db8b3f0cde33ec0f086b3161e07b435746b391661eb41cc82ef0c7618dc77c466f9fba1a945858369161d15464818b2e89a709c445d83dd05f21544469866f168623dc86f85b1232e2ccc2698b330b62279c59f8abf00e601c4037805114e601340278d550f1633d437a89fd0dee42ac3ff89151451134e3378b4311760be4138855111ee437c2d889e70dd20f7446987ef0e72124c269466f8aa2355418a866f165616c4597875d120e1d345858b1b0736406c58f8d6b20c22cca357d0bf166519be32490df0c4b23e459745518d122cba269cd550bb623dc2d890de88fb00a4573447788ee41fa23cc4790ca2440c2a8847d0af2128c4da84d28beb47cc84345f18606248c8f8900c8bdf0c0c90944a7894e48742fd45cf8052031c75c85ce8b3700a49dc459780523d8406387a71ec115c60638b8b06d6316a29ac5f50bde114a280c303279913ee378842985fe250a207d4f911ad053689e817902ea05342a180c287d352bca53835881b303642fd43e580321c3431243ad81be2282190c799077908de11b8d210f32010c9cc84031e5647047a44319a376198c20742dd8e9a30b2158c4b10a4908de90f822284271bfc84a880b15921ce41f287ea83871e9469c41358dfe4254405951d0e722ad425884a901162a2431240c798ae070c11180c7026a18dc62b87ab1fe504d661f821318921bac5c5877b026a2e9c0f680c718662d2c55d8b071806010c612823708c2088c3378c5d2732406c5b6836913ee3ff417e82fb13d627944f484a1093233043718915168a0fa449942138e46031c83d80c7042630545c58c3f026a2e9c0f680c718662db41b48c57000236bc62e8c031d3627dc3ae850713be198c4a68c25070622346c441358ee21c8c0638135141e315a09ac0c7026a084e80d8c56826b0e3c0638303026a49546bd8213048f2ba478442139b5e315a09ac38f086204d47f48246826b0c0c1c7835b241a2ba431b8db8818f2e2c35988b1018e2e9c391838f0f7a30fc6f4821318921bac09a89c519ee3a4c1088d0724aa066c2188247821a171209ac0c7174e2e2c5f786b311621c8c3de8de916da084c624830318660e3c1238cb1187e1bac60a84cb0082140427f8c570b2e124c0008d43089631744168135052a2c542188dc9108e0c64572809f00da17c429a8570848f30fc62486eb17de30546018e9b0d8a210421489ec84270e3c73a8c56818f2e2c5f788b116da010461986b3062a0da40638c031d3629ec068821317b206bc41382371022198c02189bb0009084e74d8c03182a2fbc619887918ba1d744ef894d075a2102063c0c718ae000462e8213052a3e6a109cc570387000485f8f9a818f1abc06386ff062a2e2c5f788b116da01043598c1503860ea462b890110063fdc7068ac9092613fc3c089d11891070e4cd8c57018e1bfc5c588b116da0da418a88031fee38340f08ac9095a12d467d827728961892063cb8b11622db41b48bef00822d2c55d8b07187e37a40f6866f18ba315c0638a111302266c8f1824704860fa410881c3121e31243c98f0e83870ac43fd87fd126624dc4c882dd07ce45540e18914818f2fbc3598c15171622c45b68c3f1bd207b43378c571202) (ReplayFast.packedGroup 6 0xd8e7a38194857f35e44d7809501260d8c22b88fb083223b45a5415182a20a741228f0f16520edc15f860316950afe1978625168d05464218b13065e2d1c122870500e601c40378051009a013c1d88aa30732054424382bf0479121e1e98095012625f46bc84d3135e2c5c6e78ca108320fc458d836308ad0e66027805100de01c4039804d048a0ec4551832f168e41047878cdd090e0844189823d162e078c4be4151809e0144037807100e6013412283b11546210c589832f168e1c141cc8211047a25f42698b17079e33743f38dc902a21daa11ec1ed012a024411e824106c60dac1b4878716362d0c585901b163d0e661228f0e85531c1411a8ac90732083c15489d1167d0ec640186ae873308d4564824507321a4459f43998e6e1abc59f432f967e091411a81a8857f084478741a98e0a210c40287e70fca220c44081a9057e1574178832b9abe3d42122c3b10a7e09141b0832b0e0a08d41b8837506d62c6c5858b1308064fbc92583030672320467584f9065e0e643af922e8a7f0ec422ac551168d0f6647b8b4a848b09141d8cb4307571e4c59f42458eea02540488a75149635e44e4824504222cfc3ba87050122025c42187950ee6436458f43998e0a1dcc42b835a865f1c143b0822f0462035c007853f0fc90cae3c58b3e855b308c79e8c128537273c62b427387160eaa0f4c39905de1eb451a891704ce07342b141e3819a031c46493b88247048c57f41c595fe2acc6394123920a2b5a066c029018e26846db88bb07ba232417c8273242e4ef41568c2f184e11542b980cd18561bfc422832b0fce09a41d784190cba31fa066c5731b6e0f7417c80c7055a30bc0918b7d06d60c8c0628cfb03c60f6490b88c9277a09cc6138455153e2bac014855309a626cc4d082711176320c0e288d30fee0a6c7e589e7076251b42d685b10b6e16fc20c87c717ea197c0f48655019a1aac8278b5f2a7623c431790cd065e21449a841c5953e2bac26989a105f21a0c3428933209e07148ef8c288ae70ab40918b7d1b6e031c617836b19f6078c1ec8273184e2a7c57580290aa6232490b84d31366268413888bb07ba0be43f78803104a234c7c081610d06320c4998fcb038a0ec4a3691df13ce1064ab787cb25fe1aac32c4123818e23249de84331192031c9de921705de09cc1568c271b6e30bc22a83dd05f20c5409183230ae6205c1bf83ee8c9712cc39285fc8ae70bbc3d192111e96193442994db17ea2a54652412385de1e8c1b0836d04ce11b45af812303723e2c655445587ba232418a83a103c228541b5836d252e2d7c1778201086623547048454855b031c014855311924ef490b827304e222ec1ee8315120619e461d88d30fde0ab42b98c4d0dfe21143f38ac90b431e8c908457384e20f7445d80c70052154c33c88d3120623249de921705f21fdc3fc86f7018e00a42a9921705f215cc2d084190dc916860638ab315fe134c4d093d712a209b40a085a0855b09c41ee88bb018e00a42a9867911a61fbc139890318762acc57f88c9277a485c26989a105f2192c62687f70dee15cc37c841927ae2544136814102860ab237cc85111e21b348278c110e26311237bd5690dcb23bc3018c4511da214c92e87131821192e13883dd1176031c01485530cf2234c3f78273120630ec46493bd242e1bfc325884518fe1f9432ec58b156a1cfa326c7a305de1d047a5888b096a12cc2d4429b9342320c3e2829a838b193451581c528d909ce01480c704e6154e6108903182d09ce1398711018e09c445d83dd11924ef42a989030cf2234c3f7845b108a23b4325c9a1108a031cab48ea308c10cae3f4826906560eba2a9c8c9018e4ef40148db704e236cc45d83dd185e154c469864b03de28544528d3f19e210cc7c091fb2add192e13883dd1176154c46986830d0a2a7c575802909a6288c17c89330cba3e0437689e70c9628ac13787d08cbb031c46493bd2a1209ca2a9c8c9018e4ef413987112a12116a14dcfcb076509ce90b80c7934209c445d83dd0aa61be437b80c711a61fbc22d829b120e1b94139865d183d1b9661c8bcd108a006c230465d8aa609c41ee88bb018e234c22d87ef0dee268417c827327ea006c60784610b6e215432e42739176031c13886f70aa60f74469845b0fde2684139429b8dee154c13883dd1176031c469845b0fde26846168273908a424423040c78df24cfc2a98273018e0a5417c83dd1b6e031c33a86e50536232437b86f905f20f746db80c70cea1b947ab82731f02212c75c87148dcb18b473286e5115d1c5637c85531b6e0be418a8a0727761c4e2db91de8537232437b86f91eae09cc2a98db705f20e8447588ed033e1b4c04585851d72281c98185b70f2628da139c6750dee031c2a989a104e60a6c9fa8daf133e21146e488ed0832067c9eb82690e5a47a4369858b0fda226c385870d01ba17f214dc6f72a12232437b86f900363d5c2a988bb05f230e460f85b7053619767de8c4285370e8400842738cea1bdc06386f90aa6268445d88c905f209cc61c93f500363d5c230885518861bac14d89e688c31c5447542739b5e267c42288ed0832067c9eb82690fd219742c591e9125d031e13984610e26031c8fe8c568e271be42a989a104e2355445d83dd11920c5428888d30fde116c38982dd133e21144768419033e)) (q (ReplayFast.packedGroup 6 0x37bc1618602836b0df444f889b0b463c2490641a99a7a231c6114039900a00046808ba3036a081c0d4803911b1081e40288d91086201438287e519a2357a0dac8051a02000461d88d7063e2cb46af87a30a1906a6000880517d6236400083f3177a339c0e888c71fb22ffc2d888051a022e8c17c849f188a1bac0da95888073357c40280010b4e061c61d81a9188a00e45c387af230106a642181a8830f1bfc86840398002357c2d381870072316a0c3c4051abe0fcc402884528763344896403983da081c0008fd917fe357c67381d10b620fcc5de82f90a9a0f4c3df88c1007230444a189931abe169c00083f3177a0be41e98fd917fe2014888832716d203143198463205d00e60268001177a23043bd81ed0e860be45ff8ab3119218042d7905b0072250c7cc89a303a228244c989ed142e1af438f83db22220c9ca5d883b1002032c148905d075e061c164420b8f5e4842103c0011c0a1bac3768c45189a06a63ca8805242206a20e8cc1f0002308208ccf551825039e5e586a51859024e8ce88ef11d64fd4027c44110a224ba026c04f16860afc0278b43009a2c3c3378b1b0d4a2cfa046c89b0119024620485fd096a12b4835894880fb0bbc1cb8d98809f2cbc02789091635013e0498b13009e01345878b2f120623f459f8b471696437c177897900fa02445854097aa5605fc6ce4095948a532a049cb2f048a2c6c0268b0f12062cfc0398b4680e32934a65404f809e01c459f407d886636744768a950b26444c6ca933480e32cbc0268b0f05de01c4589836d161623f45a58d9d086654ac4768a9502fe444a039c4031b1e086a038c65d009a2c3c4368303126210cc940406f80fa07d40ae404d82322d0c32c804c80a30c0c20193cc809b04645a1804d009f091458d404d967e07445a38119168601341b080e706d60dd45898b0b1a32100c96688d8809b07445a38b3f169625e459190df165e19dc08c8b4300de01c40278073009a014404a8cf50efe024c04b88a7149a281437382058d5636720e8c1190551072618189e28233046415f41518b8218ec8128925032614f2048c09101262c8c2d886770391046659f866f163601bc038804f00e60134028809519ea024c08c8b131f8a2c7c3c08151228e54a4249903b0d7e2c2c591804301a22cac6e08a5523b905460378071009e01cc02680510cde2c6c08c8b13138e27340f18983162e0e0c85f842724be2a8c108823c823319bc58d8119086618945a5411980de01c40278073009a014404a8cf5217e2a8c375844b0f562c7c3ba8303071e08d492a8d7b0422046411583ff048d046659394cd0996261c4e24095812a115c5a14095967e04645898205163602542ae8150812b081458d809502a324145a34095823208d404a81d102a21e2c44e90150e6e2c120a8c11916260254027807300a201c4026806f02a22aac11a8206840b04645898095009e01cc0288071009a01bc0a88aab046a0cbc5a18b3f040a081e5518563168e14fc0e8820a840b2cfc1978b43040a205422a4205967e1e2c08c832f1686025444e8235209e0744103806b0aa234145a3411986060252073c36b06062c4a04acb3f009e0144037807100e601341028aa302322d0c3c2809516260dac243912e812b02545a3804f00a201bc0388073009a0814551811916861e1407381e109a6091458d8ce708060d841ba8d9b161603940708f48812b013c028806f00e201cc0268205154604645a1878501ce07840a88aab012a02449118a131306420c120836106e2084458d835708660f6208cc151009e0144037807100e601341028aa301ce0784048809307560e643c38b3f163e2cbc2b9895720ce3f6c5858b230232034426d45739aaa00045a38a0f20ce3f6c5938b0b164616bc3ae84db9bee2c4a1ccc04f00e60144038804d00de2aac841839912f90eae1d589c0873336cc91182be840b2cfc1028b4300020e645a34205967e081426d8b1f0f12039c0f08d15210508163c580e70dfa0dac1b8837516262c6c585820519d647bc7d08dff102e220226dc4db167e15cc37e8f9110962d2c32c8b428ae700047f68b2f0cbe2d1a26dcb3f09b61e3c07386fd046a15cc5a180011bee2cbc5a38fdb0cbe1db480981cd0e6e48b454682068cbf212c47c8b4a8ae71bf42b987b108a915ce26d86fd01ce10443c782350aa22d1c40a8739245a15cc32f959700d9197e0338207039a179432ecb4b0cb323f45974573902a489c46c456386d607b43c2802f1b8a420a073c457168611540738b1308ae2d0c2aecb3f0a7f0dac027807300a201c4026806f21ce2a8c0f6878509a7420c243cd7914960ec222bc399057f0afc5a34399875619bc2258b1a865f41f459f42bf80022cfa073c0e707322d0a073c455057e03140488093065e091458d840306720e34585811912ae25746aa8a4d07622ccc37e93a11656039c59188a70b621dd484b40e781ce102494d43b18f0a229a197c36106e20ce42018b1a857f09148f38b1a848b24245974151865e091415f8150873337dc59f42bf968e0afc58d93f5120a37dc5a142bf9a420aa62a88b4282a32cfc1548151209a2cca0a8c1511626210c1978b47048a3c3c108823d07322c6c1f382be87330cbc5a382451e1e084411e897d09a62c5c185870514ca109c6c68b4b11ee2d0c46583831b12) (ReplayFast.packedGroup 6 0x22bc31b87b6854b22b445786310f6d0a3612a890716fa309c6158a91185109565e78bcd16e62a445e842478f5e146a122c7ed0b16481a0d4c1a912c1048e18481228237046c19d424188060bcc06380fa822b00a41c683ed060a246c21681151e8e06dc00b80150247035c19d411797e61ab45fa411587da187a07fcb85076230e2063c46f054a0bca03ec3090cd500d62c088e105da3772018cceb1f422c42015c031160e00ac15f8afe80671e74270863301fd00c6575802b15fe00d4579890915ae464c57d402b95d600c44a6802b00662b8a018c03115ae00d4579807d15b600de3cc844a806700cc01b860d1d5a1adc08a403192aa00d4579807d15b600c40198aeb018e2b3c5288ac70dbe048a063c0c715be255403e8adb006a2bcc0198e5d20ce2b1a063c955006a2bcc03e8adb0f3200c401992bd074e2b2c1938ac680fb01f40158ae3006a2bcc0188033006e2bec0008b0315d6091c58380291cea2b9c5a883610b6e0e64563860713da27d44af8117035e2b5c1c78a65159e031c569407d95d62b7c03e8aef093e00ac57185af006600dc57d800116062a144ef894d0c0e42741cc811480fb01f456380350da22bca08ac47d160d01f603e8361006a0954579407d80562b8c56f803515e601f42d780310066034408a8955129a44a2091cacb22de2bea015c03515e600c4019803702462bbc83d8adb04822b1c0158ad7048a2b2c3c3828d15be127c27f89cd12be0c9e36f8aea851b00d4579862d1a062bea122c241006a2bcc14684be805700d4579907b04820124091802b03d22bea015c241158e00d4579907b15b6048c5778acb048a18b45758adf00562b3c1c782559cea2bea122c03515e641ec56d812315de1e1c1208ac71b722b3c1b4913112fa36cc1c18d2315be03443704241806a0214579412384820e0c56b8aeb120e048a120c03524822bca03ecacf1bee2bea01ac32700fa2b8c01a824115de1de43bd8adb1cb62b2a120c07d15c60c9c01a81c315b61e047358aca806b01f457183270e8600d401b82410dd21bcc3758af715de03b41228755105e2bec3cf8ff7110622b44558255159a026c0e1902b0e721ceca0c8ac90fd10906193807d15c600d401894b7142e287c6d98983048a2bbc19783a915960904898936506d22b5c83c8ac6875352dc1228aef143a0ea4193807d15c600c401b83871a463c6456f90a115b50cbea5b824515de28741d4807d15c60c9c0188037159e0cbc72d839315b6348c8508ade865f0c9c56794b7048a2bbc50b8db300fa2b8c3a1837d1a3e0eac691863103c22b7c6798ada848b287c4c1807d15c60c9c3a1803500620914567926515960cbc12181e107573b7c1be8d230d190cbe03e8ae3064e49941b088ad210a22ba122ca1d12ba091456f832700fa2b8c0188033205a39ac563941d15950916193807d15c60914815432795fe01f457182bf160e2bec04b8ad715fe242457542c3888a110c0bf8cc3001d0aa636693e6847b0e1425e407b840601ec1c587a304060bbc13390532592100440b8cab0e821c049a584b101ae0122091c327160501f61548ae70b6e00cc01b807d0732183c4f68d5515d60b0c0918aef0ef21dec57d8adb1596000448b8daf1e5a2c0c5678adf0eba2b1a091c2a915ce16dc019803700fa0e6430789f512be27b46aa8aeb058608f40188e6b15961e0457d8adb2a0e36bc5638adf1ffa1b7c5678d2115ad01f61548ae70b6e44a41618aff0eee2bbc57d82a915ce1dfc56583ab160601f44018af70de6205c2db89ed13fa0bdc09183d9159d048e10192010716048a03ec3ab16060b0c3bb8aef0efe2b2c3be8adb15f60cbc58382a915ce08f403e8adf1baa42e43748203159e0f642db912887b30eac581832f160e00d401b89ed13e2078c6498ad30eae20bc560407d8c0229bc33f89ed1aaa38d4249874104062b3c4828e3f03c62b5c5638ad324220bbc216807d10a22a546ca43ab85861ddc577877f15961df456d8afb065e2c1c11e8601006a00dc40a88d721a21ba41d58adf14de27c46498757105e23ac80888ed1106077c2c28a76875742e41008ddc865f0b0c1548ae70b6e00d401980370d7a183c4f88c931b562bdc1238aff0efa1ddc57d8adb15de23dc0c38b0285870aa457385b70e8600d4019803705862bfc1978b030732183c4f689f11366324c6e987530eaa2bbc37486f3105e2bdc07688b915d61f9433c930e87331ab4575432f85862bfc193c00115f50b0e1548ae70b6e08f430082c315be29bc2ce89ed0de61bac6aa8af715de0c9c5968b02864f19fc57d8e611c690b0e575890312122c0c57d897915ad0afe47e8aea85530aa457f8029160e0afc58188ff15f6339c56b42bf85522bfc01488f7160d0aa60148b07048f2bac57d800111f22c0a11ec035006600dc3ba824715de374c50e896d047a2b9c0148b0715d61adc306423d847a2bfc57d87ab15b600dc01a8775048e2bbc6e98a1d12da47dc5754247847a2bfc122c79f15f5090657d8aef0dd61dd401a80310f561eb456d8acb26ca44c41b481ed19e642ea11ec241159e228c7b08ae70b6e1dd401a8033006e461c11e86eb06d62bbc56587a315f509064518f6115ce16dc3ba8035006600dc8c386f30dd62bdc57792311606240c57540d98e061c0406c423d914e3afc89442078f2a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23247cd8d7327e9056e3e3844b0f8e081446493991f5e1aac3c9815b0f3e010c14a94bf00d64b123e3c8c9277a08149dc4437886e2a52332c2ef152918ae1bf81bd045248da13cc69f18dd057e34e8ddd0d2a4a340af827881b312cc77a889b01b10a866d393bc84cb098c1508264840f1e5442582072605148602d8c1e8687347c1de8fdf0c6e18b437487b685a741a43db8fd083a323647528f4880b7305c0008c2306861cf422490e100b62e5c8cc8b7b05a62d741b48665183207b40008c230e7a0744a548a130dc633ec13b862b14ca0b82169d03b0cca306480d8bdf1fba2fcc24f80010a2246645bd805b172e07b40e88c0516921bac60d879305a5016e0008c230e7a199460c8df71836148469087ab17be1f1c5ae8fdd1dbe2fcc2888c051d62329c02d86ab02f51f1e39e85211a42466408783a30e7a004c290c0010a42308a3d3c3a105c218aa0e8c77511460744611844b0a411cf639e8c1686c70e0c6c4842706c6363239ec5cf1146074447c8c22848300041c78403048243940b98f488a432f244838c1689371cf439c8525093637fc414449b8e721494290880d21f5054683986351eba012c0a8813a85831c0c37e849a84cf080c3d3839304c6099c1608aa51cf118ae13b8cd30c5623aa378c603183d134e26986ae85c310f447685931d42546c0ce82e08ccb305c3788bc9183e00044838c2289b3136433247c591da21943f246b38036321c21986b28de3112437844d989b247ea378c6f1183d1ef600084331b3a350c476912102fe18641678a4e8cd73e2433547b18116021c36947739dd63dba3b8d0e5145e428c422880511b206cc83583f90edf15848b688ec8aeb15d4193440b82ee102c19d42198432121a3b6d3d1274900d637e87b100691dae4d989ec806b205433d878b1abe00d23aec4cb0fb509b6136826b003d16662528c2c84af063c1ac40a580020df4028859904ae02923aad0bf18a91d4e0008be8857f0c3415f474d87a20b1c54c474981be042490640818102453c7f44741896614842928583245244ac85a473b993232a22b4c8eb11d21614981412f997a00042b4812f008d16ae2d584ad0a9516ae2e0854b21d216aa396c41b003d1cae34e8da11bb91c8e0ae85fc8e431704772449b8e0251bc24d447d88fa410a38ac06b1f251c4e44f84331b3a4a048b38ec08be70c0c2f946f9887a417c6e546f781ca1cac971815c8dd328344f9815c894b129460742f58dfa3a0450582f483f717fc2fd8ddd03f60572097c12f0ad101be44f806e8dcb31bc4708ddd05da04b2046c15d0b8208bc04646e197c21e0461446d180ce20641508caa8d9b30c43248c130d9251948fa884b09821622360c7a306f225c22a3c8232271150e2218a568a77226c952815c866b1bfca8e873e86271e8485c42ab91ae236434e8d5e84b309b4137802a82af0c24677414d8e021c0c06b4131829a04c42e182590a861c2c871927304fa51041559036829b04c400c8157010e0c2c21d8a988263055c098940f062610ec8b9413182620c4c2e1819f033a3a540a690e28263170c18980891cbe067c74a90e30a8e01a40ab83d1096e07547a285c302ae4d642fe819d033e04c419a835c8263170c0ab93590bee17f40ce819f124204c41ae414d82ae0f2c8b9853b10c60534036465986b60d6410886588d7f0a14a7846bd86020bfc02646af8ff21fdc22a4691985e30449c586ad00523082341c47b003d19be00088c918861bac30f466ba0061e9c10f465f9e662fe232ec69d1bba357c80b46598832071231dc4d308a918965f4800117d9187e61c80011879187623e8454838b3b3c92c40f5971223e45be404d809a0712015c02b009a03d20d1c02b009a068a00fc04d0056007a23ac02b009a11d20d3c04d034d184e015804d2389183e026802b0d811326015804d0991181e015804d2321065e02681968593013416445a380564d3a2cec04d005639f22b9c02b009a3f2a2b1c04d0056468a011c02b009a008a016c02b009a00b22aec04d1a35154601590988a7f00ac819453d809a43f228dc04d00563f9a27fc02b123113ae0158e5489b70134015900489a700ac64744bd8056013463844878056013449f447d809a00ac49d4463809a247202cc04d00b1115e0268c9488ab013472741478056051a222c04d1a211006015804d1c1d0f965e588cd178d0f662658458878b0f148138b7e8733488c61e8c01095e386c3904353967a15841f2432f910e4c4417842bf86b627841ab41f9984630f460085b11c3627aa0e9c1d3039a0cbc11181f906a64fa41cc82bf1ce10d4e0fc832f0002310c183832f0446074c45085ad000200a40fe81e107b21dd43cc8be906a63bac5fe944d183e30b461c8c4b0cee29f21a9c32f04460c1c0e988a107b21e640fa804b06a615244f943d98052074c0e680190ede22ac8b1861309d63f6c775439984464fa462382bf8f2634da0fcc307065e088c0e9874303f207340fe81f507320d4c15f93e91b5e012c2a483a99a0e4954222810c87330c1c197822303a6228401481cd1dd6341c30a8d1e865f074c0e6830721464ef451792ab005222841978eeb10a2214c8f5800e865f0c1c0e990a3277a28bc9558029114223ac0ef8eeb0c3a3a8c9ba4327985255ac62242f387f245d47a442bf8002377446d8333115a) (ReplayFast.packedGroup 6 0x5be0248b5f17c207a428a405f91922f2c0b78b99185a017c5af8f9b06ca00a42908cff04ee0716a93843d0c060b8202fcc2d20c617546168f2300be00a47338be1184e069461487931fa106ae3c985e280bf18d402f813a82df05bc0d3ce2b185905be5e585d502de010c61485211cce2f8461381a5185a16c43bc85d518ee2a7c48b8b7d1dbe2d7c773804106de14644f281ab0ff61ff44e480591dd106966038023194d05be6fb8c2c8263482c033816e825319dc4ff41198f6e004411c40b381660fcc1b140fd99b2250c3e687cf05fe14b4294826b0c75023e2d880fc80571b2462a8fc5026231548168129038a1b3c0158c011c362fb461e854918ba304c08c8511194e10d462384c1011d04c6094802b180215240e2873d0b621b3c70d8bed063230f462e8ab716d601240d38ba505aa2ab406885df13be27944f48cf7198224a40fc8c4702623a0c37587790b3e0bec17e81e103de0c6c18b8bbf053e08446e9874f18aa131441e81e909d613245eb898f034a108416d429f870e098c24e87ad27d109f611086be83f31b641868446834f069c0fc891718a907e60e28bed0056311c3678c3d0ef20df437581f90d1904a60158c010a92071439e85b10d9e2fb461e827d177e0c2c094829f188e0cf416a837d14be161c34683f50733074c104433d8056300436784af0a92071439e8c3d17da04a45c48787053e311c62e94091bc2304c13e8bbf015204ea14fc1a717da00ac60086cf187a04a45c48787095e15240e2873d0b622e942888d4c825309f45df830b0d9e0e1c14f833d0c36117496593a70252111a19ec29f070e09f45df830b0d9e12bc2a481c50e7a2fb40158319180230f462e8c4728121de46f08c1302c60cf431a810520461aac32c433d97da1b3c61e8c470ef2152462e9409053e2e941c384af005630040e2873d0b62386c5b5804901a203f42ef93db13be27943d68cf7198249648e18e82853f09f45df8549038a297c7cd427d8d9e12bc0e2802b18022fb461e854918ba09f46098119053e069c62394090ef23b6a14fc02b180215240e286cf095e1cf42d88e1b06322e9417c85112b1109f613e8b89074200ac6008549038a1cf42d88bed0d9e30f462e829f174a058c17c833d010a18d46328c47281228dc26087790c2d0cf6367802b1802386c5b584bf01a204c214fc27d1712071436784af00562fb461e8e53188e1de414f82ad03f3078428881f8855b0c0c1c393cf1cf205d470e94d92416317a14fd04518a909f65f686cf187a08d43c3827d03c23c6c181837d067a031414f8c1307561b3c257802b180215240e2873d0b62386c61e8df727b638da14fc6cf095e313c0158c010a92071439e85b117da30f462e875d211e311c6fb93da84fb1b3c61e8bed0f0e15240e28c4f00561cf41cc8a111ac2090e60085111ad5071601580430a921b3c14f81c50a120e2473a9398838b00ac02181a79bee3152098c54900560c6460086cf187a311c02186eb0e7a16c48a0402b9862152462e8c550dbe00ac24093df2292045e18587e30262170c88a869724e60f8c8768dc904fa045a015c6df188e152462a8fdf16d61b3c61e8c5d156e3e6c75c8d43089636bc1c18b890c5a1dd45f693f3105a304c9d580410ac625544e28e8723f207144f88c932976374c1088215057e00ac0d38ba51a0e066e0cd85c4838b152462e8ab71712304c7ef8b6b0dbe311c2b1897b0d9e30f430282ad0c1a16ec07980f71f8e111420c8243038a0564a0446df8a92317462a8793089650c2367c7550d9315247cd46b7aab6483230bca170e61152630b8b89078e152230bc6170a9200a411a83bd174a1adc62388ab115a3f4422586310c6e0d845b58bd727d21444a9e89df13d21b8c027827712ea0be42ab88031fd5013e170804e8d6f185c1de82350a9200a47ed907b0a22419c8be8d551402112c014854920f61b247ed851118624fa44078995040d185e84085488b9b17340bdc6b302f5173621991208ad30734119441391360c0c0148e79067a05d49bd95470826480442d829d12561faa2a4cc551d7217342258b890b9a2fb42a48c13005214842db86c918aa178c62394650f0227c46498ea10ad220bc42294b28bc7212c6b987b10ad117366188bed0a92304c01485210b6e1b2462a87750f5a1e7c3c98b89187a311ca3286eb27e620cc4fa8f010422257c41788eb1d1a0b845eb82770352381c5d2837d1a0e03cc2e68b6b042e2a5a2e6c0410dbd152662a854910a2214c0bf95148a93315475185e28a831e4c4258d030c0623ac75186cf0c2e2672297d14308d1125e430902b02fe1d7c777424397122e9478d836904850c1e043844115310a3638085cb27690816183923482d305ac0ca409f87a60f5c04f8277087a372c0b48d7a82b7032c069863a82b3010c2e1904a822f1fa40ac854104ba003a049c6b70d5a173c0148520809f23bc02788ea8047232435587c702b60f949fa8f9b120e267c0148093182e301c0a58c2b04ee16dc1eb82051ce21bcc2e687750f561eb43cf8be100962df47eb845b0a5e422c08b85492b0a068c6d98271146e0a346a08e8911a60c0424b86850045173648388c91f361aac9fa899f1856081473886f30052305c2db827702960ef45cc94d303c622643718eb91fa22df4ac285cd1b5e2f8437081a2840b)) (q (ReplayFast.packedGroup 6 0x2ef40148c2107a62f54617867504f2377414782a305c2180c9318c45196a313437981f91d4223bc007925d02fa30442db82e797460be44638ab30652251c4b784db08f61cb432842e19bba0a8c13c82b38a8607e6a0b8cc280c328bc0fc843d00c10a66220843f001e21444028cc30b161fa41db88d8839f28bc01493bd0ee2073a030c1f9214628bc03088ed11de2114116c85122260ba40cc830b25ae48fc1af41f9945e428c750822d145e428c7508029277a07e461d8815228a23640bc86a300d637b42b3830324de0a6415988510a86003c477819d06b20d7c1bc82328567205447690110f460cba14cc84b0f1640420fcca2f005230845ff85b10aca428c9de8c2f0e2207e40088d731096180c16b90ef0a862e1c2c2820717d61aec0a587ef174603ec19741f98d2230445de82e1145e428c75080291842231c5ff85b10aca4ef45ea8c2f188a0a6465386eb170e2fac3bd8e0717461dc495681b305663134178906b23ca07e42d3853912fe28644a388870bb6133c9b1885108e61af40be800e85af35cc42586030a66163c2a14299977a0b8451780291842231c2b28bff182216dc34890a31d424ef45ea8c2f188a329c3758beb0f5e0bcc4fd86510a4e07e46268805108a1fa48968299110507e646389fb0ca2280c17381f9083a14ac16b42f3945e00a461088c70aca2ffc2db90a3277a30bc29c897f128e177475682f9018a03cc5d18d67255a0acc9e7906b04921eca173c6eb118e2acc4fd8a2509b607e485b865108020c0417f81430a5614b42b9804d0fea20d43e742e1945e00a485193bd17aa0f4c1ea82b317450b5e227841b08fa1b9a159c303255a06cc46c8f49102a102c7a983790731073e1fc83051e920bcc7a9816d039e0aca129d2ad0052094c1fc830511b23d2496682f31ea60e4427c429f97fe16c44fe42558892000448f41f98a5219f432841e5872e3d3a066c877047a47ca027c8c91f3601045e281e50c5a2f1c5e18bd3179e2f2c014852123ee27b4066804f04ed07965e18bd3179e2f2ca098b731e4600a47fa8521115e2f3445c836103da079412a8a091426253437191f715ea2f1c030827683cb3fd45e6899f0d5642445e786eb005214845e385b70996322c17c87a704ed035e384870701ae3c32098c341067204c4184416f8706109c1b1835906ae0fc40ca886304ba08ca06ac14101aa13fc4a54137934a42da030ccd31d4605fc2ca404180820e240308e7500a901060308137008205bc0d2d30d02fd05be09b80610082046e0b7811b11e905be42f8861263e150c0078ec1260247cc8f58b4d0c5103be666817f01de150c42f811a81df0df418180851af64954077901c8237150c04fc2d709d247cc5a986288083018409b80410baa027c01488c9120e4fa442587931bee22ac73a8641078e0d8410385d3068d027e1c18d430c821e644564061813e0df40b78361026e079403085d50c820b540148041119206940fc409f826e079403085d502de190416a88ad0f5607e2030c16f03ca04dc02083890c7a046c5ee829f07a6027c5e1843308ce018423482ef05ce049476c409f8052027c1f38b90853f05bc31e811b151e07945ee8be5021e008c09b80290a4222e42d880410d1217544648055053e1e9c5f182770dd60b6c4f69103099a0b8452c8a5322b6251c4d284fb218a0be423d85a31f1d0b86469845b120e21147468bc2823705bc31e81e5004604dc02086890baa0b8408d8055053e54944f682db84e2268416d411b85c204dc02a83d307121e9c13b83dd07ae0a7c5e68b9b08660444234830302350b860f28023026e00a429088b90b62010434487111ad6277c29c8451134a296432980550f4e09dc16d83d7074a250c4ff8eb927362f3c359899e85b71e9c13b80290a4222e446987ef08b6241c4cf88450f8a3a34230889b171e3ae40e342d5870622b41e387ab0b990a7e1c4906100a905be16a8d43026e1e9c09b8d1f005201042ea88c91d7233f40b741e5826e00a4020902d03ca350c16d8eb90f4e347c14f42db83ca0b566a193f483f307e45e9429f8baa23240b7c32d02dd079609b81e504d73a84116cea3197507960f2813711924fa4318844b1b3a1edc0bf8619167107960f2903b02a107960fc81e5045a1d145e9422d83f2079409b802916ce2f4c22581e91a8642145d0851306d22e120fcc9070081079609b8029008217544648e2b0f3e42fc456902d06c206963d3816f920e0d1a042c45d010a12fa0a5c7871a9904de020805f91f2173a020c0411859016e163823280830104507805f1866175402d80430a42301c02087ab2a0e22b45af844b17960df40278b9929a6296a02dc0410f56016c02f8c331a0604dc2858517040d04de4258e7514f20d24476405fa85a016e7e2804180be01041cd805b20c230b202dc05b17c2309c0a581371859052e2ea80431852399c0d2413780be3ea4020405b808240ec02f4041985a017c02d8b99071e17545af8be102962a7c04d8e750d4a309c63b81f3008630a45be85211cce1bac02085b11dce27ac28c89df13ca07840f287fb13923d7c281915704ee168c4ec405b8baa2d7c02f8be1062a30b40fc805b0086198c13b94d307ba42fc09b8c2702de2df44498cda83f3017c61685b1217e05ba0f4c82b0706549c24e8d890b26392209bc1370459) (ReplayFast.packedGroup 6 0x2f4c02a81bf174230b4252813b0cee0cb406881af13be27a44d2895f0446194c089843d083a12ec09f80f31d822a6204cc099029e054204cc663010a054c05d8099055e058c119810d029e497c1c483c2821b198c0868163887207ea086c2af010a198c0a980bb0466053c185810d06bd054e77590ec821b198c0fd82af01324de402380bb010a00041858b0d045a218c1e587df251a228405e9167044e549c8dc40bb81320b0c21040998132053c8fd84208133053c2078663055e02ec44d870d0e16018c04c800105a639ec086830b045a1f7c0a8c8ed08410436207830b018605b46408c9b0d460ee41df8cd106be1fa40fd823281770abc33180850616228477580bb081e04340a7c43d084104ee16e8bfc821b0c2c1af91d70466320414189f88177198c0428eeb0002026415787b7017a122424180bb021a0e2445492bf1fd214742078089050104361578663061608b492f8283046502ee33180851dd602f40008099055e1edc21d90691fd10266331866a810b02cc03182af0cc602140a8816304261e9405d4085827602141fe813b0c6202140318001055e198c0868099091e35fc385827b02121b5426e814f010e10ec0a98e4c829f019472286d6813300041b791f3050a026494a835303f61144435410d902624b4107814f113647cc2e58285021a3c4c94a8b3506aa137431383470489053e4968c810616123c6bf870b0fb2053c1e7413b82c6074409d416382c60ff620e842082c7000421f413b80c6058c24782af016604ec331830b196e35fc385810911b240041fe8cd101e2030c1dc83bf06be39b43f441d180c6058c24780010cc60c2c22791e503a23d243ec9174889f000422e843fa37e10fc5fe42af889e44fc157845d88421146207841c889f3ae4223c02b00822ff221fc041024f108401540858f32021409344218166088a20ec0010171106e490921d0e1e21621fac67717f90f9e13b8bbc87af173c62d43bb8a5a14a431d418d86060d6c574920c812317f404884b50e6e52f204cc70d013106262908c21031206345e4430f860641ac1878ce8876f0dec181906b061e436a0a6c7030dfa0534a37837b0d6d0eae182837b087a0c3c6e5819506b10e7e26e800e85331c0494141bd908a0a6447641898312306c60b8521184223f40de8c2486c7462c0bf425da316342493c41898312109c60f825d18460d8c0c485b907e63d245238f511b1e43fc0ed439987e610b447788ed2226415c4398f2e866b0fcc216919d11da1f5c8894189866a30940c4839e866b305c29088fd184106261b187bf031230642908c2107322e5c5d882f90e86305c1d58a37148a23f419a94cb184a307c1b5836d08662dec5ae8665052d0eae70183358a42308460b88fd183e025c612418987322e5c5d882f904ba308c2908c21182e0d8c5f988fd184a307c99b8815012e19d446c8c051c06357c668856b0ace0cd460e87590de625a44f388071ac225b450b8a452156133c0c48bdf07561e84453918106d62dea0c4c77d122629741dd883503120b221d9c80b063e357c66884b106690eae12e8c230a4230843ba877f183e2dec40a82ef074f23646c98d5e8743197499b436384ba0d8c611439f889243821ccc5210aa6308c60f84031a324aac29886a3072f05dc9f7439188063d421b7d1f3050a48521b2d4cb0eee0d844e593d082bf1a7c0af436392f2307a1abc16b00290d1e2c991b90dad0cf60cc8306837b06f45e484330de10cbe2198a3b033a0a5a0b4c30b0ba205a41e8431b85a2067c2c9800e86330bbc1c5846685e70ddc1818b1508ca407c0c78aa0845717c40828a8704564bec8f98f8d0c5109762908552845b0f241e883fd032907ee18582cb059e09741e4816906bd06f62908c21031b242460b417591de330c2a1411f887a08b2086c31129e5038e37e810d01c606f4450410d8f1e1bf4259810d06060c3480a410d8dfa2284071c72509661a4c3c78dd105e626fc37e8dd501c620547ed85e52771038e44f831901c61e3c37e872509661a4c6e882f3137e38a42e0815d1baa047c02381750c6e0e7c58a835f021a021c9bb880b0e2645ea0bac4b30f1e1bf40fd849a823f227c18c80e309661e3c1d38639070207ec58040e38e4a12cc349878f1ba20bcc4df8fc91c52227c37e8dd50bd20c6c0ba80e3023e41542a18a4882eb1e3c37e8dd50e4a12cc3498dd105e626fc7e485e9063617b40ae892102ea236c0c6885527da3fcc9f4431b8966209443880e31aed0c663c786fd147e12cc349878f1ba208a411789bf05f7057476142f3896605740fe8dd085cf0e2c846421b8fd61f9c8dc858d1b2906461778467043648440c88fa081fb230c4f3830101f90b863f787a885871c1426c40d98c72036214bd27f1b390a3e21981ef985e2f549de90a3145e00a4610806125560a845d183d323a22ef413c88d7228a49243f78c6f193e30ec8778c4d02e20a3c161869103de35cc0cf86d30b0a0b5c5c38207241e2faa147d2ab00523084301926303de3e540bf88ee83df30ec5d18c45197e2e1c17c88c7156630442db8329128e25b414784db083a07ba147c5b71c5e2fac4638947144a138c44c898b15660bac75680f313622da412c83b30c9e1f420f7cc3b1746231c194896f05f2251c44c8ab309b61004173844d03de0a5a13cd2ab23a2))) (q (q (ReplayFast.packedGroup 6 0x3f7c84882390d3e129c06f841b0bf6124c027807f000a452c13b4011809e01540028277002202440218189118e380c03282f9009e03ac5fe81bf0cee201c048804f27d215d411180110de61bac04983871cd60f1c0cd8c36812703ac03f804303120014027823e8123013c02a80910022190430d804f00fe03ac0028223005208fc0c44091812205b40c44091a0ce0044002804f00fe03ac1e3823e80cb013c03f8ba08023013c03f8ba10022019495e804f000a09dc17c93e90c2239ac0488188811b132c0464091800a09dc463804f181e16647fc866f011b16dc6454065a57a0e740248387009e01fc3cd82f508fd00460278055009e2f4c03f8011009e2e82008c04f04462e14032807f008e0044027800504ee00a40c4815f118e16dc0768c431c0e30e2032c04f181d00461118fdb00ca1e34002801101d600a40c4804f00fe001402b81190cea303c049809080cb01fc04680290312013c00282c31156015c1e0911d10be150c93180650472303c33a80918b6e2f4c027807f1742001413b83d505f2013c6df8be9037e2abc6258b8518722b840f68999132e35e426d844d04c1019637e85e72029015e9f4804f8122013c11187931b5e40ac75c81aa809f088c0488daf00ae18b475c804e80af02446d788ab0f5a0194027c07f01d6015c0274091800203ba03fc163022605bc65e81b500fe1984075818907ea044c048818f036a06bc03f86611d6e1dd40c4939b17fa16c45f48c39093e1f2415641b5922e044a0d7c113031e012413340f78b6e018c4a380f7144a06520b7c1130726063c03f809104463bdc48b8eb7005206249cd807927d22fa43ba8575181e166478a411780520622089c091031e06bc0328117005603ac1118029031219e4089837d1c5602040b781cd1cf20f4c16d89ed120e39c45e191f7178d06be08b93e8834f303c2db93a2822f045c181837d031e024400083bd0f6e1c9c44788a0822f00040c780911a3e045c320418f92c602440c785d506fa0c0c1e3868d031a074c784418f831e04d609580ee80ff04d41be807f02c6088c0cdc8af2122190209ac09100fe010c0b180ef033604d41e380430ee606d40e34135800a1e9409a419b82c601fc048837d01de000478c8116831f18dc68f407f80fe058c0488005031e088c9f4891706fa38ac0e3808103a6104a0c7c62d1a3d058e1ca821710ea03be089802a8123058c0c780ef0f1a0c0c49e8091066e3af2077c16301de170465e8a0c81df063c000816300aa03bc1114163831e00040b18c0e832b1f3c13687cc831f058c0c78df7181d063e6fb837d005601040c2cd2317f9058e0b181850056010451c41858c02058c43a83210309035e44e80d682db00a411141639fbe058a048c78d0dfa223c20488a101220c2419884ad1ba1058e836860106061ba44f986fd10b103ae6168d85000200ac0208bf501d6088c6d7854100c903ae075837d000200ac0208bf51f3636bc6c28bcb0356057a075c22301d6348c0b18e751859058e0758d851796058c56a81a702bd058e6038c2901d6001413b80290312231c0b68163179636145be810f184e1dec3758e071732063c015802302de0844457863703422f82040c30315da0204906418f9b0a00041a1416f9a0e0ea40cd416d844600a40c485b70b62301c6918bf481d72fd402080eb0055058e3ea8b5f005601047ef8bf482bf015c6038c2917c22e642658c2d005206242db800504ee0004015802303c6234202bc05704aa310a02bc15f00ae303a0afc15f005206248fb89f1192616dc0028277118e241c015800118d62e145d08e070c3e19ac62580791225057e5f480578002241c015404f971e013c02b412780ca049a0a9c0050689053e014818900ca001413b8ba105f240b419681bf024e2ff42d880d10cee55448af41279a4640ac2d587b6822f0df469188af077a0a940c6861521a50196000802b022601943cf902a82270104a2f4065800200ac020945f000200ac00282231a460df42a58ca90e760d2c15480651c8a116c9cd8113009e241c8458be082272e3c4838b9880af015c01540ed8c6e1e943a040b38f02068204cc56f1355018e2db8ced0c1100161858063013200a42e180051ed21f8c4048695022e02ae9cb802a800b001404c83830855001604c80ab115a00a4002938281570264002802b0052018c7cd8295272d02660768099087a02cc7ad806301561072059c099087a018c18580b3024e044c47695271bba02ac2c9833d07f609d4032411380c6049c0ae80b3013210f40f4830b0e2a053c0bc811324aa35ec0ca83d1058e08cc65b8a98829f10f41858b351b9605b40ca835f058e08cc65b8288824f02cc031830b02be03b2089c179082d02ce04c80b301db02640e281e927d102ce21e806311da549c22880ab092e217c88982e91d824b5a04cc12701320e0c08980b320c21274076814e82a3063c0dd414f8706362424e842700c60c2c0a788590e0252743a6414f83aa3c941e8936b07e20052076c063061603b437f8859050a086a089c0990166018c18593970d4a05bc14a410d8b820c2c7b48d7f021102ee1dc80c2816702641c18e75272d026646494310b9d018e031802b0082026421e8bfd0c061e9a04cc063010b00ac020957e80c7021404c84810cc6380c059806300020abc0c4830b17fa) (ReplayFast.packedGroup 6 0x31340a281410775004631c8740800b00a440a80d911ae23648688179113a1c0c351848d247637b2000c00100220014009801b00023f7c011807e800b2754009801b00023f7c01186e8800300140008c42804700140008c430022004c00d862d071e442c6a982bc800b0104000803709ea001411a8743004e1edc021802b0f02004400988a30c02008c02783d70b2e06242db8e2f13e20724219817b19260844394876c809f000401b84f5000a08d43a180270f6e1564021c01b00260044201840911b5009e2258010800b001400081be800b00140208011004e00042db80570311009e00080110026006c1c78029031216dc01340058022004c1c7801b000a348c0008c0e80830004008801300360e3c013cd23181d00160878005004e004400980a51a41009e0009398800b000400980050dd6153c0008c38800b00dc2658011002618043a180270056008c71789f11926013c4f68d210eea00a40c489b3008219e43289271000a09dc32981431e0e068415d857b0431010600880130c021d0c013802b004634843ba803716fa1d1461386eb1319009e00980111a420004013801a80030104000802b0022004c1c78e75122e026c00d81590529010600880130036000401583ff031201042e780430b6e560a021c01100260e3c73a80410b9e000401582df0022006c00983ff0082173c000802b2b0601042e78011002634843ba801b000200ac1ff8023071e39d401b8fdf122e026c04082bf042220cc9ea40418022004c00d8fdf122e34841ff83a280370044009838f006e006c02a80010136348473a802b1dbe1dd402180410046380c5fa8bf717e22fe441982110392017a02ac05500370044009838f0036010401580011a42100c03a874502621ccc68040758036010401580011872004c008801b008200ac6908167031216c401b877508060e3c02784d50dd61bb400881670002004c6218c4b13aa090200dcbfd000200acabf8bfd006e13d400886dd0027006c01b84f500ea004c00889d500f240ec08d8bfd1fe2256a03cc011002600dc27a807510ba350a009c01b00ea00dc27a80111cea340c1cd8641002601d4000808480eb006c008907d002201d40b3802b00524e5a03ac01b002241f403a801b0022275401b8189018e013c0028277070603b403c8c0f037e2abc5d08b851872166462585b705f21bb407385cf118a3c747cc94e7128e018c26184c7084629844c98a2504b2183c3e9853c81db00447ec8a2d273103ae297846c81cf0044225843304ba23b43b0832e815704b4470409186c6097203ac01b1fe2004200dc01100ea42fc00d80910022059c0158023006e13d4008801b008601d435281f302ce00a40488fdd0056173c00282770aaa4f4c47c80f5153e301c5af8c2706d22bd4265856313250246063804280eb006c014801100af059c055401b80ea015c5c980e717f20044027800504ee03ac5fb812b005614441ee80910036116c4698bfd14b226b448786a516ed0246015805f012103ae03a805721820042073c00504ee0be45fc8189006e013c7018bf11f7238bc4f689fd13ce078c5fd865f0cd600aa02bc0111146039c1eb80571fb21ef202bc0111146039c1eb8fdd018e00ac02b801108963ae41d140e78312024435888e3018e00dc27a801101ce00047ec844b0eea069a073c09111f200aa02bc0910312310c01b800504ee303c8fb80571741024603a809117ea031e31680ea81230624048807500222fd45cc8c29180e30ac7ee8b5f018e00dc0088449000a09dc61680e700022df401581e30345031e01b84f50022112437080e716f9024603a8189006e0044002827717ea2e646148c071fb216dc015802303c627b4717407583120044020802b0baa024403a8745043e010401580010baa06242d8800504ee310c09d8ba11896552c4ef4091806e010401580010b62013c0028277188606fc5d080d10b3d01d6020861e806f01d401b8bdb0082189201bc03700220e0c4568d430f3218c416a4037806e487c008403780ea0f1c008844b012200dc076804300221eac22388e51a86143c08980ef018e101420392d9023247c400c8eeb03b20eb208dc00526da09da08cc01107060d640a88cc6818f00441c181191f2e23840638ea5037610c412b4119825a4b640359260822700441c1889d113e037c4e18d5f20023d2446d8173018d03be021801107060d6c0798fc3008627b46aa813a81db00447e28236806f00dc00840918c6203aa03ac09100e903ae6a1801080eb01d4008860b17b901d603a809117c101d603a8091802218dc6a140758ea601d203fc9f305f501d60088fdd00ea1804015801117d2112c1d1805e80eb00443528be880cb01d40a440279fb2009a02bc1e313d9013e00282771146231c46080908023015c07585d500ca010c0c486770b6201040158011009e01fc111857502a61fbc0768be9029e14648e340ed80ae013c03f8ba10baa0194021818901d6004481681bf1ffa27a4371800504ee0be431886db03860cb42ab8bd2812723ac74f817e8123062401483d680af015c0278c4300cb088c00881a50235015e02b83870022013c0c2405780ae13d43a18011009e049c5fe4057826a015c008804f00fe01940978be880cb004465e862d0e86013c11188ab0f6e004465e87430b8218b4027807f000a)) (q (ReplayFast.packedGroup 6 0x16dc3f7803702da4aac0ba88d711b2002409586ab0cea066c835875903de159c147890917a22d545e287f5194e2f0c0648375038e1ebc123888109823182147cc2b16be2f2c5fa87f506e6032685294cb116a290c06784fb01910a3608b81111a0203cc7568c30819303240124283970a1e245f442818fde009c14082830866150c221828502cd027e2a1885f034a027a142c2d703f203ec17842838502180c3f780271a02059a140c2810c0600aa140c433006d035e384870706060deca3792cb01ad09fe0d2915911ea3f847ac800e837b138470b85f4804f039c01381bc81fb291407e8a42804f2e640738a83022e238c2198ba100fe2e7c4818ba512f209ec6ce80970c0608fc4768e9b171a1aac0138b95173a05f4417836106fe1bcc5b7877f12d6229c78082ff0602292c2ae8c9326c5075e84883350765009e3d88433019a1b4c174819306ba0d6423681d705de009a066c433019909f617c95a281af1bf406b40418dfe0102115c019045506463cb819083b7019c0ed414d8e02053213dc097073109e632486a684ef192435140158c92005213ac6490d4109b63248eea84cf19242a241898ce20622132c69b0311098e29b818884c31a640c442598d8e062212bc6c30311095689e818884a317240c442458b860622121c42d23b20c2c1af83d103aa0b1c1198a7123f6005a0cac8c3032908ae1bd822a83230e2c0c842418c92090a11fc433052d08e618586f880631e540184077870201da0edc17903b508de06f827e82b71e8c4a0402980520eaa010c02102b50096012860684634a1407a422d885e3c7a113c37b061d0536184814c844b0c4413e42238f3a18aa10fc5eb0a69086e20185308433479432d40a3859e028a10bc79d09bd084e46184e2837f0e140df420f909639ca106c69d22a507fe27a878283f70a6c1eb40af8e1202ba0fbcce3026107cea4180a483df55e41f341e9aae60f9a0ecd56f0159074e94c80f483a34a8407a41cf9f460f5a0e6ca9d025d071e6a48134838b4a5c09a41c39b2e04ba0dacfa1036906fe082823d23e606fa002cfb3037a0d9c0028bcf0103056416b8166800b06f41b38005178600dc0ac81671d4200a40c4807f02ea05fc5e886ab178e230c37984cb0b6e0204645911305f22b045d4410180fe005a03cc669031100160de83671f6600143d78bd2800b3ecc0de836706da2d5403c8225000a040473f835502b2059c066c85111d900163a181c3037a0d9c7d9836d16aa03345e3804506c202248838639178a16bc7d981bd06ce0db45aa804506c200dc0ac8167114a00a40c4807f10a205d400285a517a24e6c560858f179a220428f88c317521fbc24982f92265070e7d98079044a06f41b3836d16aa03345e38aa9006e02040b3407986c206f41b3836d16aa2f4c03c8037000a056203cc1bd06ce0db45aa83611f6601e4022826304ca0834186835a80f32f4c4ac804504c60784066874301e6040473f85a500f227b46d981c3179a1ddc375871f02b21fbc4288880838701140fb946f09ae07fa03cc3e5178e417403c8639178906fe11492cb06ba227406f84e7262e0c6c31441bd8d962e3a0ddc673031102067d9836106ce0db45aa8081179e08a4992815881030d9c1b68b55020202241b081590052062404088a50a864c942db8bd103be0d6410888c30de620bc17b8ed080f301143d780790a4602242608de5220d06d63cb82290a664d146c3848b113a09fa084c89d0e1208c43838108835f0414763410982120d7a000c001217906ae000828e80c3000403041a9800207ba0d3c00104f1068e000829e833700040e7418f80020a820c2c0010f7105ee000869082e70004867416f800243d2026c001009905b6000832682d70004877416980020b320b3c0012145058e00084b882bf000482d4159800228ba0a9c001277105460009406829f00049d9414980022ae209dc0010c7d04d60008b8682630004617412f80022aca096c00117a904ae0008642824f0004626411b8002316208cc00117d5044e000864481eb000460840ef8002191a076c00117fd039e0008ba2818f00045b440c180021eea056c001188902960008c3a813700043da4087800201fc9dc40859f6a16dc05690af12d225bc329407f80fe020642281bd100a492446c8081080a1dbc6af4081a492020440281bd108a00a40bc840d05460a740fc922f0e1637e493a4081900a06f442281b311b243943b7906a80ff2114746803680f31ebc3ee4075800230445f58bff1d6230ea011c0231861017e0008029031230442db8691003631647d68650809f00a40c486ab02fe3ed46094017802e021c045843d061600a4560925b059605a200bc04f00be005a013c6030465005e185843d06be005c45081d904661d9c5604017861610f41af8029002e08cc0ea802707a20664a934017861610f40148ec11532030403a8289079205ac00b4075887a3b04185802900ce005e00b833d2a4d017e00091d92779015e38084830e7d013e027952680ab0004629404f833a05fc8898ac0808727bc52c402787920d5c1e8401b80360d3401492528037006c8dd8027108a1da2020c30b003211041468ee504a2120c39f820323ae249c19986f8806f00049de402b80024dda013c01b03522b048dd40239d5a304a00dc0010b35004e0008ab3177a) (ReplayFast.packedGroup 6 0x29e18a811b20a247cc0bd812b014e0a040a940a7a0a247cc07a80ed0fde226c15c8047026a031c09780ad031a029c05e811909521e8489540db8fde0bdc0c48377112a22440978ec3015a01ec09a804702ee03b48288191025a151c964816107ee17bc46e86af07ce036c4ef82ff08e2168a0c8cec315b21d22096c0ed018e04bc07a817b0256029c08c87a1019f169c15840a7912e22543c081a107b2132c10a80cf014e04b421a417786ee05da0c4c377026219e434480ed048a05de7d28547096a17f42fb88b71dea1c8408941638212039c17c83e7026f005c0a9412d892a134a084c7ef1e5e0f9c17c81c101cd01ae09b89de80cb109c1e4849d26aa119c7928cca80c30984036405987f23c446c58cb906760cfc1bc84f880271c440b1801307ce1fbc00fcf2f0351004e38881890026058c3f7801f02620f5c3588058803f1fbc09387f30fea1c440b18055002606240cf85d50dda06b400f80e700ca01ac03040fb84b2095c007406b880601449f78227032223840bb827700d60824928892329b101961eb88bd01ea16bc4b4896d20ba03cc0328419083e0ad40964065917a251c4fd8131025e1fbc78e81a9044e19dc07d401f87ae22f43fa87f30dda04c409781bd003e20dc41c806501ea16bc4a38329134635844b6951720ba115c28d84bd03020ed2032c839106e20bc3fa87f30dda04bc3f7806503be018451e813503da0f6c22b84bd02fa33245049031023221343ca89a7162a042400741df8dda5682083c227035101962d88059844e018200fc1bd07ae22f43fa87f30dda04bc125801f020e07fc2da85b303be239c0f38a6314c2265c4d08a2307b60ed402c846313ae259c032875083ff0f5c45e86ed1e39041e3768131025e069a00fc8bd0fea1bb4098812f0fde108c212824d0b6219dc0a580c703fe3ff400f810683ff19dc2d881ff13f611ea126c41f044e04b2125c3d7117a1bb4098812f01ea16bc462894706523c745128d61190a545c2bc851a837b0f5c3fa86ed026204bc3f787c3037a107c09681a7044f236446b82611abd06f613787c307ae22f43fa87f30dda077a0a5c1bf026a052c08c8795037907fe0698539132e178438d83da83bf04c40978f1d11ce14fc53184550a72265c34583db0e3616720d6c71102c604bc09381310dda1fd400983d703121fbc3f98055033e00040d380ad117a07040738061035a0ca444c94e712723c746b0896d0dc628246498419044e077c0ff81350ef607b4865925907b60844012933510de0da40634227826204bc07a84cf2a2e146a0d6c12f02621bb43fa81a7117a1fcc3f785b303be00842a8853f137a115434581ad026a07fc4738a630a72265c83883da835b1a2c2d780f50b661dec0f683db1332264c4cd8cc11926352c5028cf324b2375c473821109a210642bb93350dce06b406341df8dda09bc0f381df026a1dec10a9123126a287a0efc26f117a07fc4738a611342077a0ffc5c704c2235a0efceaf075d070668081a8834f22f42d88677128e3c744fd8423084a1a0c32840618baa01820cdc0f3020a066a0cfc5d500c20be468080e68337427407a41898e2201540b180ed12f206a20a0cb1526b504ce03c945d031103ee45e883710721f0432a814302821872009c71100aa058c3f7801301da25e46d381a711ad004e388812702c6015407d8013026503ee07d86ab11d503ee07d813384d603d207dc131022e19dc2d887f50fe61bb409787ef0c0223b447581df0f62003c2c288810eea03ec0738133015a329c08c87af026a066c064843d07cd004e09881170cee049c46180550fea1fcc376860102f604bc417885310962144056800f02fa067c4f68a1700263cec0428d31026a13343bd84450e9d067e08b85b7024e230c0978d551366279c0648eb50bb642dc17b83e7014e11d409f81c1060d004e38880550262045c33b85d50b6e049c46181630fea1bb4300817b033e1c5c71a958913be269432890b7002609ec030401387ce0bfc009419f909602b408b860102f627b42db860901e6285c428882f0baa1bb43a782110a86002c030419b822e18040bd89ed1e76133469888c30dda04c433b8085142e04bc0cd882f22261d3c0be8444833706ac47641338262045c33b8d730c06212c3d8819f001e21342c281191102052c3cb813481f71fbc9558d0100c1032646189b3044e14b4328407188b61fbc0388c131a020742038c45b0fde01c461e8c271a0224245e6407188b64e6c3f781170192066c0ff80fb186204cc6008677022e116c61886ad194e2fb401b845b0fde0a3401e896d01d201c2099c3030be61d6c15380371b3a07246759251049a444c90840fb8fde4aac680921b0fde235c46c906b0ace1534680817502f2463495582530eb219d43558ea101f60dec08b85b70606276c09981ef109e092c127c4cd093210d2125c1750d563a8408b85b70fde1fd411389ed142e1824079835b06b20d94159882f05e2093c44042279366279c85b82ff0ae504ce1bd8303148a290c6aa894d1d6a182406280f314660d6c099824b0ad107fe3f78c471a0205b20cdc7ef022e1dd43bb81ff24fa1c5c6238c2917ca089c02292ab11ae0024356856717f219d42be851e8193066c06482478eee05b2064c19b273603220cdc45b0fde24c4680828d01d245dc62340c9822e)))) (q (q (q (ReplayFast.packedGroup 6 0x2740ac88e31d36045c6d98d551366288c4f38e390bb61004329865106020bfc0648bc2808b056404e802902ce09ac0e881ef255a19d402c88e31d3605d435587590606045c48481c3000e04845be808106f205b420594cb18de09dc1b980090ace01c428c8b5f01fa2f8402289ed0f5e147c2608f3a82430dc41d840fd83de1bb404e815911c63a6c08b8db31aaa26cc51189e71c72176c20086530ca20c0417f8be1019312643e781430a5613ac06f84bd106a05b2003c6ed148a290c6aa89b313ce253427d81210bb61774329865106023cec064849f02ca050c00387f501fa20d42ae4059813a486a014c30302b202741fc843d005201620cad4cb02d9064695681b300c101b640588d7063e05e437f87e70fca0a74668806c831f229c8528a450cea36dc89b88e0831b16c43409414805b1fbc637871f0e3a0584016418b8f5e22020c4c81503031e2c37e8b051a5105de7108b6c82c7008419241218b623f0204ec09d02b2047e03f8166813b047c04e8159022e009c0d48167109e0014943816311860424376826b03de0be40d48167022e037c1238120821306a45e68909184d037e30182170a861694103409d823e056408b8027013a13f43ac81a902ce213c00281ef031e451406f8109102a0be4395816d0eea1bcc090409d8352047c0ac8027022e00140b3884f250e230c0f782f902ee05b49cd809d04d6048609081d082ef047c0ac802702ce4a1c0f782f9022e213c46180050c0635cc425826b05ae08c42a183c50b6e163c4538ea7069e29140ae848513cd042640a810881bf1bf440a80de82c745146a788151bba0a9c189413390fe2eda084c5c1228a353c7518ddd0d3a0a9c15185a90532221c276885302fe389c00740df8cf6042204fc133034a027c06f88f509ce333a0afc5b717763324625414f8d5a1ac460a414586062284037c5c102ba01bc11082be823f4aac0b340b5816a317a026c7bf001a01340a2826f023e285a0a2c12f090e0134222898922461d5c3c084d0826f03b42d888c30f7e00340978939128e3c7451389fb084a1f3c0ca86810801047e511912482131e2c682410785f20f9a081c7a31e0503c644e870d0e16087205fc1b7017d0376345868707d6118c4d440a385de028c63740bf820618cc33640a3880e0792049c407017d01a618a836b0389014600b8bbe803f10a42d1400d801a0152009cd9d0866024c0519334801b049c08380ad0de6007c1eb81171186014400980a5026206a422480dd01da16c433b800d1192353c04b8d5f01ea05ecac4854d05d6023448584f509de29a2006c01f07ae03740d4812700260144083800d09ea046c08b809700d204041f340c388221cbc96740698fee04c407686770b6202b437988c3025e03d40bd815f2b120bac4fd84a308f6042202fc6770b62201a006c127003e0f5c08b80dd0352004c0288107015a1bcc46180a50fde046402f87c1001a04d43c08e23028900363d182ef00f648440c5888b1e961604429800d001e403c03488ef033a066454a889b113a1c0407880c280bf04640568097022e04c407a805f0ed647da06ec1a90026029400f83d707421fbc0d5814f0f460bbc03d92110c9a04dc08f81231e96214c100889b113a23bc007819d0326066425b87650186037420a414f803e0f5c0d581a9002602940938107015a1bcc08b88c300a21fbc0968ef5012e02360bd8119011a03d2096c89d0e021c0c04b823f1d4208cc0964145812e03d209bcef50f460bbc37a8738821326e40cb41078026029437e801f07ae1fbc08480550f16413c107884b0e72162409b8583020d04de3688885049226fa099c09f04fd04b601d835e8213007c1eb83150501041e282900e803f004c052801f0dfa238c3f7815102a61e2c58e401f83521fbc00980a500a2042400f810711c6089c0a94107824e02b437988e301da22f409885b10cee068c4f68151035201ec17787a301ce1bec40380c703362ce200fc10707ce238c3f7801f02a5041e093813100a2042407680ad000204d409687ef020e053a096c6f3117a04bc2d886b10cee251c44c8f1d034e27ec212842305260a4485b8651028a14b42958445126a0132084c109029d048e3818976823f1c042568738821304240d441138dfa1e44520406184ca0182028c0510351042e00b83e681f30dec08540a782ea047c5604051912e225400980a50262049c09780a7022603b409b83e705f2039c028811b00aa1fe43fb8689025a03e407a817b019227b475680f30222054a07cc09702a501461f382f901ce05341c082ff060203b408782f7026204bc20193ef00a20edc35a80c503fa048c23884ab09d608ac4a780f502f603e412a826304c204ca07cc897112219dc75a89df129a269482e8653030203e209bc7ef1e5e04da089c0a7002602943f7811302c605dc46f813682ef004c05280a70226058c1f9813682c70bdc1f382f90702039c8c480e525924b8c25a87228227029c00980a50fde044c1f382f90702039c10f814d0a763b92089c137021325e402a40a785ee004c05281270fde042402a8163014e044c13a812d822e054a089c3770d823e9410f85470ace19ec29d866703223b9406dc53b0d82011c1bb8701116e1c9c22988810226147c2c884f2814f0ddc08d82f70fde062406d889b014e3e940ae92a70a8d) (ReplayFast.packedGroup 6 0x109c6c14035917e019400990c7000a0e4401a807909ea23f402a8bf480f322fc0328013100a431c0028391006a0dfc17780731e96460458a84671abe169c02a8bda80e71ebc47e8be080e323f46154065806a03b40098005007205ac05282ef046a0dfc03280ad0292097c0418237036a0064218926d08cd0196002837f005a03d42d780130072049c45e800d05de20c4771811902f61ebc6c98d5f1b0611bc20c8427162a3c741f38f4b05f231bc54080e6806b004c019c979000900b6002801305de09ac019802d102a1e8c596918100c201c401a808e80c320542c08567228900d60098033005a1e8c40a812323e600148c082ef1e96168401a86fd1f42044c8078093012100ce0398004805b004c00289790066004c1358005005a028c030807100ca30cc61f8bef1806312405487590a0e089c2d8812880cb01940578005002600b4051807100ca00cc03080a90eb2089c02acce100a901960198061005a0014038800d024e04c405680ed014a001400980a3023205a43bc8f7714223584657822680c300b4019801304d6001401c807919c201940308c33174e30fc5f78c03189219dc65785b10dd634bc6aa8a45114e0c5c05489ff118e2f02030c013006600b40328079000a00e403080ae80cb0014051822680c3338445f80a900ab23f461385b1173230a45f094d317661bac2cf91c912720c740aa402d8066004c13580050892232403280792736023c3f78c6f02c201546288c3307ae2aec5d38c3f18062db4624836d01a21ddca658a45148636cc6db8613005a49dc69f83230bae539c06e4055802609ac019806500f2023c40e800505de1ebc6c98d5f00aa018446d408f800a0bbc3d78d931abe082c37d88e105160b4455e40558026019403c88bf011e02bc45f8033273616c402a88fd184e2e64a698b5f194a0db438c402d85fa00b2047c0330026019403c939b01ce03b409880c700be01540834079800a0bbc3d78d9306550196019801304d6001403c83d7174e30fc5f78c030d8a2db46248ce11b6a349c535836d01a21bac52285b50cea019203cc0ef0066004c055808f04a200141bf8055105a03ec3118621164a01e40dd82651d15023e0558033011e015404d408fa7360294073811901da003406380ad0ef2023a055c005002620140558226816b2014002884928fa3cdca2940ab8066004c0028039100a0bbc1bf80ab07e6026e04d80af91fa2fd204dc09b014323f45cc409b8b6222fc67080fd01c223f45d98be1194a167a032cdb31b6e00b4a8088e080af00141f9806480670014009897900261e5c00282ef00ae00cc05784e11b2647cc6af80911f4222245a08b368123368c82b816e80af004c3cb800505de015a044c005044e207463780611b8d015e1bf81bf0d1d0156002837f07e6109c538830b1afa02848d98efd2a7e0a22009c055002600140a88d190436045c02b839704ed015e002801306ee00146808d190306096a009c151002602240648057000a10cc11f88ed2a9a2cb40eb80c080af05440648089000a004c1d08117016e02e402b408982a2001400993370cea0e8401388e32316024412e8e9b0d5610cc05f823f0112064c0758381008e04ac1188b6717fa034471084590eea1ae414140138136054406f80b90192045c02b8005086623b4aa68d9d2226004c2c98867058a0aac2e08ea50282357c8f2820d0ada05cc490921d0169026e06480df013600140a88d9d086623b42c9882f004e01a40c2811711c642447ec8e451d3601dc07f80470256292c64980fd01c239a426082b709c903866138bf701c22d8207ecc2917f22d8c070c6771c41037e00281511b3a10cc4768593004e03240348117231602448fd800f05d2066407f8243148630e40af8c0e8193054405fc0051b3a10cc4768593017e0324aa68867222606bc171936104762352064c00506fe10cc6ce88ed0b26424472282d91f2e0ba40c9821906b23e2c2348ab10fd615846af40bf800a0dfc6ce809104520cba05bce41190e05fc93c40a7871a06e4070813c813f2d7c5cc91a517e9027658a83e88103001421391b280e3041403880bf16720e7a038c23d0c6647cc6324059a846071202bcbfd1896310c5dd8ba1170a16c417c806912d501162d88f42805316dc0d840078abe099a002c167000a05646a7914502f201fc0038117013a09ac13b80a71bd900160d4810900b2001c00280450052290c4a68a4502ce056400380271aaa045c0c68a210b6201fc13581751436029c355875913ce0be4a6982fd29aa2edc33b8caf049e051a022c109013a05640228007000a009c0b3807f10960b5c56080df078a229c521884f199207ba022c8e30b5a027c74d4029832a0422003c00703510026aad820300ae02da003c159000e09ac0b34007800e00a4181815902ce06cc0ba8ea1102a0024081866705e208cc0fc82b308bd00a60038167102a00a2003c159023e001c084402982b23a8430182850a85001e0ac802902ce09ac038875900b201140038bd0808b01144274071862a0a040384007813a056408b81750d56238c1358e9b255a19d40f781d11516001c5e586ed03663a84181808113da285c75680f3019205b428c94cb06ca2f0c1b0882f08160d6463782770566159c0c582f081932f2c0ac811705ae037c5b986bb1785020654581ef0dda)) (q (ReplayFast.packedGroup 6 0x26e00080e8812b001423a409380020fba048c00103d1023e00081d8811b00040e9408980024d9a015c0010055021e00290b68107001449c4081800a25a203cc005128d01de002894280e700144f3407180022ada036c0050ca501ae0008c4e80cb000408d406380022daa030c0011801017e0008c4680b30004618405780022fb202ac001182501460008c3c809b00143e74049800a234a01fc001171100de0008bbe80430084017c00103e50086000802103b2000401580950002006c01481e9000a000401b81170dd6009c17c89e70b6e025c0e9402980020402010c00103e60004010808700550086000802b006e0084000802b003600dc53281e9004e00a44818c2b005e2df2014c0010036009c015803714ca07a417c8117189e2e2404b8001000a00a40e9402f95ea354401740338002313c52194e700a100860108032807300140b58015128500d60008c5480670dfc019402186fe0082019c03f009208a40da8431244900b600080368043088c3838236803700040a9401580020be408540138162001600d8001800a004c000830306ee005400281911a323404205856f04ed00560028403276e3e943724001802600144bc8013002a20540c080330262004c00a808901da19dc00080f50b6e039c002881500420f9c17c8039024e1d6401680ad0de6023402f95890f42031c249838105821ce2000c005002625e4019813100260054044826b07ae1ac4073881500420f9c17c8039024e062405680010de604da019c013002a00cc0268035004e015201ac015000a0e840098015006620540c0804d0072001440a8021011200b401a8433266e353c0968d5f0ad6207c13690e8809b00e440a8021011200b45be8c071732534c615836b0b6e25ac0c08c288067004c1358033009a015647e8ba6809b00cc0098005002a25e41358039102a0084044802d031200d2019c033173100e6002802d063e49242868d5e806b01a447e8c511716141c6018c490b6225aa019c013002a0224002802d006625e437f818700da49240c480b503ee211c33a8077013d00ce0028013002a30ac4bc88150042534c0168b7d00d202245fa85b1031225ac61440219e5e001200ac005002600b4019803504d6013401083f3084e29c418580810152022477e8a6d00b243fc23582ed051207747929319246600540ed94b10fde21ec6b2927d114e29146d9803900aa23f461f8b8b121e312202acc2716fa243c614404d802600148d08021800a004c4bc803504d600cc0168073004200e60508ba6804301a40108c3f18662e2c0e78bc10a0e300c46386770b620ec45228d551b6e45948cb81f1031a42ac81e8024804323f45d982f900d223f44608c2716fa2fd43c281ed076229146d98d551b6e21a48b289e7064a40f482c886f0dde00942ad8020806b0014009803500720fcc2138a710616020402b8381161a3bf41af90ff08d607541768288807301cc01a8033000a004c0168759007210cc7ca89791d1a009c11f8603008a20bc428806902fa4e6c93e8077114e038407e8a451496290c0e689e719262534a6a82e505fa482492c857f088900e601680390eb223f461f8c1518a22e9c2b88b8b0a0e00a201cc759184e2df46158c071732534c1b58028806b00cc002801312f201fc4028073234201140168035187e305455d8c33174e15c46018b8b039e2f0428386ad03da19dc1d8818f118e22d45228a43093e034c06589b30bb2465c4a6861308f100d647e8bb317320be4016806911fa23046138b7d180e3b745fa878503da0ec40c78a4508ee12846db9165207a058a019c005002600b409a803901ce0294006812702d600cc1eb826b0866367407a8603006a02b4504890e8067004c0028039024e04c445e80730d62015401983e714e202a44bc813f018e03b47fe867700d500ce30086b1000a00e409388bd001a00b409a82f9009a00cc07686770b62017c0a580c6809b0be409388bd015a00044878a091a9633dc66c894311ce52ec10985bf0b7a1094026405580e6004c0028039024e22f409880f500aa0f9c538830b12f204fc07680570cee0e0468780c71aea27ea02ac07301ea16dc09886b10026001401c8127117a0be47cc94e7065227b44ef896f12f203b409b80550cee017c84e8839106e032c68781430591015607a85b702623fec0764035886623b42c981170c0216dc11f82e929ce066412183e6805b0014009802d102a1e8c8c082ef074e0182016c035000a004c177802d06fe020c60a8035005a004c00282ef06fe020c1eb8c3f00e231243bb80731866053c02a85b700f21d649cd80630806392c01983191502300c58a8c6f00ca3d2c3d78bee80c7004c02a87590b6e01c462483d7000a0bbc2838ba713ce018c6458a4501e6132c4538b3917de0db43d78b6d01461bea041c00502ea10cc79a823e80f30014177803912f20e4403f807918062e9c61f8c3307c619dc0fd8431152a05da039c08900250196002840309a900d6009807100ca00d447e8c2880e300141bf82ef0f2e020a01ac065005a00d4009808900e2023c3ba807311fa1f84603408f802600141bf82ef010700140418d5f10361ecc46b40838396001201ac01300aa00144028035044d01e64028055000a0bbc443820b1e6e46d493a889d0e1a3d441168405050d0156002837f07e6) (ReplayFast.packedGroup 6 0x14012903513f5003e000802100ee07844ef94e3068100161ef830105fe0e941dd8656800700b4001800f000a018c4818092800b003c00d8013003e00fc01780570f1200ac0008005060633ac0888d9d00d61ec4889805f06a21622017c0790069007e0158001001e006c0098005022e00bc00f8067029a072403c804b1b3a205c35587b10ad21cfc2498903011a023c5fa8be1099610d2017c0010026003c00d800306c20394971800102ba017404080e5022207240a6806700fa51bc25a806d0ac212443b18233011613c2009c001021e003c00d8117002601c401b805102220074079810500b2018402280550cee3ab435689ed1aaa02ac2ed8057093200ac018803300fe4e6a009c02b0002006c088810500e6003c001807f1b3a026c35587b12326000400d8117008a0724181801f001e000c1b08569012244e419c808f1206071c017808d0a9a0f4c0098bf480e7003c00d801d803a0002007c0010036003c498802a801f006c01580010606376c67580cd001d019e00083030a8e019c8f74063807e0dd40314033806635544d980731d6a021c18082ff01a9004e37580490026296452989ad12fe26940518b4524ee021404a409396fa0dd45af406d800217f42fc8735095a055a025c00106ee0c0c049804b0f161bf4036809d1aca04ea049c0010f161bf417340838d0a020a044c00106f2051200fc67f003d000e01580030036464c016403180020c0c06b80308007000c0154081800212cc0728639221e17fc0ae853b23ca081203ec001071a414c0ae8303029a228200ec1c9022200040728e0b1fc5000e016800300be006c00e807d00ad01ae000807f00d61bcc08b81c90222025c10880f300aa028457c407d80b21df408b88a7148625348fb809700a9007600e8047800201ec04b807d008d007602f801d00fe01ac02887772996292c649804f00df00041bb81c9105a08cc2b4806f1631013e4988000803b000401e803f0222025c6ce877f01e61ec4692804e800b03e40004003805a0014001877f011d000e000800300f6240c5be4005811e0014001801b000201ec03f830306ee10cc0e48097105a084400e8233114e23cc8298a4b105e1e84649876c800b000c00d8001071a01ec08b81c9012e367403c86ab0f62229c1198569148a290c971875b1aaa2534062804523ba5222001c02d0002006c001927d01123382001c08f0102006c03f939b08b6045c04988a7148a290c6d98271000600bc481809124ee33c45fa8b7d093212840f5867f0b62001404184548127020400d8ea9000201fc22d8db3005e240c93b8c77011300f44984081811e008c93e88a7004649f4481801b00fe116c040408387c20122040ca451b66292c649807f005e30ac67881e100df00041818377086607243ad8211105a4f4441788f3012e0072011c01b000204442198377060624c43a5802321ae01bc092809880d3094437f806880fb000418183771f4a151c25a882500f23bd42d380da80db00041bb9053029a029c41285470e7212ac09c40478f4201e40958047019e000403c80470f420ddc964854700fa1c042548525164201b439c407980020ddc3d08303029a030a036c87d05e501a6772800080bb00041c6862f0ded00ce18a8000804f017400b4001805600b40008015a326006a000c02d0002006c03f8017004e045c019806900ca00540568131024e00341f386790de60f7404b804901ea01b452c403380020d84219807f002e00ca036c5b700f100ce17788d508da02240b880932956008e17780971b3a10dca0b86d280030004016401f8cf22fd2000c4490036009c03f8117002e00040088045003e019409780f5002a049c00683e701da078c1ee867f13da28046ab804914b2294c6ce853900f2269435581311c6a1bcc0368fb51e7642ac04f84f7128a1b9a00fc01b0866180c00d811700020044022843300fe005c013801f0066017c01b806b05f21bcc039896b13da00fc177837f08ce11b4011808902e203cc7f2815a806710cc03f8017022e020404187a1114e240c04780910efe2fd45be8cff05de2d7c54a8d9f0da63672008c0970035000600d807f002e009c08b80970162000403280ad01ea0054093800d07ce16dc37983dd00ee294c02486790261000600f801b004e025c058807f002e045c000805f006e015403582f90b6e1bcc019811700aa16dc02f807f00d61bcc03c89fb00e627b400b803700e210cc02c80a912d6229c35691f51d5a11ec008803f0e8e03cc031837f015e3f9417040b1803e006c219884b0dfa1e2c10792ff01c63b242c486a9045e2cea000c01f0036009c04b843300fe005c08b80810106229c481808f011a02443bf8c2b0b6e0f745be86f304fa0bbc1bf80c508ce11b4325808902e20002041ca4503c655c2040c081114e240c0fb4081948a290c0f1894d02662eca008c3810f4203640088219023901362e0805c8073109c4864021a112020a00fc02101ce006c015807f002a05ac093800d035600b40988065022e19e404b80f50b6e020c0408039144e25bc52980b1009204fc1e983dd01220f344768269105e0132002c005003d02c60028d0e8003000413c4085800a0212027c001009d005e00080168047000401140af800a03da055c001048102a600086cc8147001427d40a180024fca04fc00508f1))) (q (q (ReplayFast.packedGroup 4 0x6c08b800b0012000c013800704da0004406803f00c208e402d8b348003009c21e86ff006200048eb88ed06be0b6402080bc801f006c00180170036000c00586ff006210f4a938ac100be0b640cc8862800f00240018031009a001c029880d23e600fc022804906923c4a003c6ff00d2123c8f9836f0032019c0038b3c8017000c005801f002d002e0ac8003001600bc01c84f900a1002e001800f002e002c007811f00060024018802f004a012c65c8032801f0564001802f001d002e0058003002e002c00180310042004c044843d0e160d64476803b05b1002e0058158801f054421394ce8017003c001802500aa00bc00484271b1a2c34005824908cd003e00d800f002e000a00fc07f0055003e00185c100620084009848f021a1c2c031835900ba02ea004c009001e059a004c0030052007a000c0090001019e333800080c703c40004061ab32000202fc83f00010106020800080bb274c00040598392000202bc07b00010156139800080a31404000404b9236000201ec03d000101267598000808b4144000403fa40a000201bc111000100d61bb800080670cec0004031860a0002017c3ed000100961c5800080430de4000401f801e0562009c00103ea0892007c0010006045400d40058cfe16c4041804907a60f7c007830105fe) (ReplayFast.packedGroup 2 0x34093811707ce00d401b800501e6010a005c0030002006c08b81310cf2004403f800d015a002403a803d009d002600080ad014a008c09a877b002205ec07a801b00fe049c08b8037003a01bc0798a1d12da3ed2003c001025d000e03280018036000c00b801b0006000421e91fa8003000c00d8017001e)) (q (ReplayFast.packedGroup 1 0xc02b8135015a01fc09386f3008e016408c82110165000e0008011014a02b400d807f024e1bcc00480ed001604d43bd80170002000c003817b01ea) (ReplayFast.packedGroup 0 0x15802d002a00b400080110036045c07a85b702f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  intro h44 h56 h58 h59 h64 h91 h112 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2777 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z3759,Z884,Z884⟩,⟨Z1519,Z4121,Z1519,Z1519⟩,Z2170⟩,⟨⟨(R u71 Z308 71),(R Z2906 u128 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z3906,Z1043,Z1043⟩,(R u65 Z1673 65),Z2336⟩,⟨⟨(R u91 Z506 91),(R u64 Z3274 64),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u57 Z1235 57),Z3974,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1824 u44 44),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z697 7),Z3514,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u91 Z1407 91),Z4042,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u71 Z1988 71),Z2657⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2797,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z926 91),Z3801,(R u91 Z926 91),(R u91 Z926 91)⟩,⟨Z1544,Z4137,Z1544,Z1544⟩,(R Z2217 u123 123)⟩,⟨⟨Z368,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z368,Z368⟩,⟨(R u70 Z1095 70),(R Z3924 u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1710,(R Z2376 u112 112)⟩,⟨⟨Z557,Z3331,Z557,Z557⟩,⟨(R Z1291 u58 58),Z3992,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1849,(R Z2565 u58 58)⟩,⟨⟨Z735,Z3591,Z735,Z735⟩,⟨Z1428,(R Z4059 u56 56),Z1428,Z1428⟩,Z2038,Z2685⟩⟩,⟨⟨⟨Z161,(R Z2831 u56 56),Z161,Z161⟩,⟨Z974,Z3854,Z974,Z974⟩,⟨Z1576,Z4153,Z1576,Z1576⟩,(R Z2271 u112 112)⟩,⟨⟨(R u65 Z412 65),(R u57 Z3118 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1142 71),Z3940,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1746,Z2401⟩,⟨⟨Z590,Z3386,Z590,Z590⟩,⟨(R Z1321 u122 122),(R Z4008 u56 56),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1892,(R Z2593 u122 122)⟩,⟨⟨Z792,Z3647,Z792,Z792⟩,⟨Z1465,Z4089,Z1465,Z1465⟩,(R u121 Z2093 121),Z2703⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2850,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z3882,Z1000,Z1000⟩,Z1624,Z2307⟩,⟨⟨Z459,(R (R Z3210 u122 122) u128 128),Z459,Z459⟩,⟨Z1193,Z3958,Z1193,Z1193⟩,Z1780,Z2450⟩,⟨⟨Z633,Z3441,Z633,Z633⟩,⟨Z1375,Z4025,Z1375,Z1375⟩,(R u70 Z1940 70),Z2627⟩,⟨⟨Z845,Z3708,Z845,Z845⟩,⟨Z1491,(R Z4105 u112 112),Z1491,Z1491⟩,(R Z2142 u58 58),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z3775,Z894,Z894⟩,⟨Z1525,Z4125,Z1525,Z1525⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 Z312 71),(R Z2910 u128 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z3912,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1681 65),Z2341⟩,⟨⟨(R u91 Z516 91),(R u64 Z3283 64),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u121 Z1252 121),Z3978,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1828,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z704 7),Z3522,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u91 Z1411 91),Z4046,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u71 Z1997 71),Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2803,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z933 91),Z3813,(R u91 Z933 91),(R u91 Z933 91)⟩,⟨Z1562,(R Z4141 u112 112),Z1562,Z1562⟩,(R Z2222 u123 123)⟩,⟨⟨(R u1 Z377 1),Z3098,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1102 70),Z3928,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1722,(R Z2381 u112 112)⟩,⟨⟨Z562,Z3339,Z562,Z562⟩,⟨(R Z1295 u58 58),Z3996,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1860,Z2570⟩,⟨⟨Z749,Z3602,Z749,Z749⟩,⟨Z1442,Z4077,Z1442,Z1442⟩,(R Z2059 u112 112),Z2689⟩⟩,⟨⟨⟨Z189,Z2836,Z189,Z189⟩,⟨Z978,Z3861,Z978,Z978⟩,⟨Z1587,Z4157,Z1587,Z1587⟩,Z2276⟩,⟨⟨Z425,Z3158,Z425,Z425⟩,⟨(R u71 Z1150 71),Z3944,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1752,Z2422⟩,⟨⟨(R Z602 u5 5),Z3412,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u91 Z1353 91),Z4012,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R Z1903 u69 69),Z2601⟩,⟨⟨(R u1 Z806 1),Z3656,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1476 u125 125),Z4093,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2102 121),Z2716⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2856,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3888,Z1004,Z1004⟩,(R Z1636 u128 128),(R Z2323 u125 125)⟩,⟨⟨Z468,Z3257,Z468,Z468⟩,⟨Z1200,Z3962,Z1200,Z1200⟩,Z1789,Z2488⟩,⟨⟨(R u70 Z664 70),Z3462,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1389,Z4029,Z1389,Z1389⟩,(R u70 Z1947 70),Z2639⟩,⟨⟨Z856,Z3715,Z856,Z856⟩,⟨Z1500,(R Z4109 u56 56),Z1500,Z1500⟩,Z2147,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3782,Z898,Z898⟩,⟨Z1530,Z4129,Z1530,Z1530⟩,Z2197⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2925 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),Z3916,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1687,Z2348⟩,⟨⟨Z533,Z3319,Z533,Z533⟩,⟨(R u121 Z1260 121),Z3982,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1835,Z2541⟩,⟨⟨(R u71 Z720 71),Z3550,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1415,Z4051,Z1415,Z1415⟩,(R u71 Z2003 71),Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2817,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z942 91),Z3824,(R u91 Z942 91),(R u91 Z942 91)⟩,⟨(R u91 Z1566 91),(R Z4145 u112 112),(R u91 Z1566 91),(R u91 Z1566 91)⟩,Z2257⟩,⟨⟨(R u65 Z396 65),(R (R Z3102 u122 122) u123 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),(R Z3932 u56 56),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1731,Z2385⟩,⟨⟨Z569,Z3373,Z569,Z569⟩,⟨Z1303,(R Z4000 u112 112),Z1303,Z1303⟩,(R Z1875 u5 5),Z2579⟩,⟨⟨Z760,Z3619,Z760,Z760⟩,⟨Z1451,Z4081,Z1451,Z1451⟩,(R u57 Z2070 57),Z2693⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2840,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z986,Z3868,Z986,Z986⟩,⟨Z1601,Z4161,Z1601,Z1601⟩,Z2297⟩,⟨⟨Z437,Z3178,Z437,Z437⟩,⟨(R u71 Z1156 71),Z3948,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1768,(R Z2429 u112 112)⟩,⟨⟨Z616,Z3425,Z616,Z616⟩,⟨(R u91 Z1360 91),Z4016,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u6 Z1912 6),Z2617⟩,⟨⟨(R u65 Z826 65),Z3663,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1480 u125 125),Z4097,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2109 121),Z2725⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2888,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1025 u5 5),Z3898,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1640,(R Z2327 u125 125)⟩,⟨⟨Z473,(R (R Z3261 u125 125) u128 128),Z473,Z473⟩,⟨Z1210,Z3966,Z1210,Z1210⟩,Z1797,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z673 70),Z3488,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1393,Z4034,Z1393,Z1393⟩,Z1952,(R Z2645 u123 123)⟩,⟨⟨Z866,Z3721,Z866,Z866⟩,⟨Z1510,Z4113,Z1510,Z1510⟩,Z2156,Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2792,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z919 u27 27),Z3787,(R Z919 u27 27),(R Z919 u27 27)⟩,⟨Z1534,Z4133,Z1534,Z1534⟩,Z2203⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z3920,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,Z2363⟩,⟨⟨(R Z553 u44 44),Z3323,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1272,Z3988,Z1272,Z1272⟩,Z1840,Z2557⟩,⟨⟨(R u71 Z727 71),Z3568,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1419,(R Z4055 u112 112),Z1419,Z1419⟩,Z2016,Z2681⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2821,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z3837,Z958,Z958⟩,⟨(R u91 Z1571 91),(R Z4149 u56 56),(R u91 Z1571 91),(R u91 Z1571 91)⟩,Z2264⟩,⟨⟨(R u65 Z405 65),(R u57 Z3111 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),Z3936,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1742,Z2389⟩,⟨⟨Z577,Z3380,Z577,Z577⟩,⟨(R Z1317 u122 122),Z4004,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1884,(R Z2588 u122 122)⟩,⟨⟨Z777,Z3635,Z777,Z777⟩,⟨Z1457,Z4085,Z1457,Z1457⟩,(R u57 Z2078 57),Z2697⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2845,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z994,Z3876,Z994,Z994⟩,⟨Z1614,Z4165,Z1614,Z1614⟩,Z2302⟩,⟨⟨Z451,(R (R (R Z3206 u122 122) u125 125) u128 128),Z451,Z451⟩,⟨Z1174,Z3954,Z1174,Z1174⟩,Z1774,(R Z2433 u112 112)⟩,⟨⟨Z625,Z3434,Z625,Z625⟩,⟨(R (R u91 Z1371 91) u123 123),Z4021,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u6 Z1921 6),Z2621⟩,⟨⟨(R u65 Z834 65),Z3689,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1486,Z4101,Z1486,Z1486⟩,Z2126,Z2733⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2897,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z3902,Z1035,Z1035⟩,(R u1 Z1650 1),Z2332⟩,⟨⟨(R Z495 u27 27),(R u64 Z3267 64),(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u57 Z1223 57),Z3970,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1815,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z679 70),Z3503,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u91 Z1403 91),Z4038,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u7 Z1971 7),Z2650⟩,⟨⟨Z876,Z3735,Z876,Z876⟩,⟨Z1514,Z4117,Z1514,Z1514⟩,(R Z2166 u122 122),Z2762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z886,Z3760,Z886,Z886⟩,⟨Z1520,Z4122,Z1520,Z1520⟩,Z2183⟩,⟨⟨(R u71 Z309 71),(R Z2907 u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z3907,Z1045,Z1045⟩,(R u65 Z1675 65),Z2337⟩,⟨⟨Z507,(R u64 Z3276 64),Z507,Z507⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3975,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R Z1825 u44 44),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z700 7),Z3515,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u91 Z1408 91),Z4043,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u71 Z1991 71),Z2661⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2800,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z3803,Z928,Z928⟩,⟨Z1549,Z4138,Z1549,Z1549⟩,(R Z2219 u123 123)⟩,⟨⟨(R u1 Z370 1),Z3052,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z3925,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1716,(R Z2377 u112 112)⟩,⟨⟨Z558,Z3333,Z558,Z558⟩,⟨(R Z1292 u58 58),Z3993,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1850,(R Z2566 u58 58)⟩,⟨⟨Z739,Z3593,Z739,Z739⟩,⟨Z1431,Z4060,Z1431,Z1431⟩,Z2040,Z2686⟩⟩,⟨⟨⟨Z164,Z2833,Z164,Z164⟩,⟨Z975,Z3858,Z975,Z975⟩,⟨(R u91 Z1578 91),(R Z4154 u56 56),(R u91 Z1578 91),(R u91 Z1578 91)⟩,(R Z2272 u112 112)⟩,⟨⟨Z417,(R u57 Z3122 57),Z417,Z417⟩,⟨(R u71 Z1144 71),Z3941,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1748,Z2419⟩,⟨⟨Z596,Z3388,Z596,Z596⟩,⟨(R u91 Z1349 91),Z4009,(R u91 Z1349 91),(R u91 Z1349 91)⟩,Z1895,Z2594⟩,⟨⟨(R u1 Z795 1),Z3651,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1466,Z4090,Z1466,Z1466⟩,(R u121 Z2096 121),Z2704⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2853,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,Z3883,Z1001,Z1001⟩,Z1627,Z2309⟩,⟨⟨Z460,Z3211,Z460,Z460⟩,⟨Z1194,Z3959,Z1194,Z1194⟩,Z1783,(R u64 Z2451 64)⟩,⟨⟨(R u6 Z635 6),Z3443,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1386,Z4026,Z1386,Z1386⟩,(R u70 Z1941 70),Z2630⟩,⟨⟨Z847,Z3710,Z847,Z847⟩,⟨Z1492,Z4106,Z1492,Z1492⟩,(R (R Z2143 u44 44) u58 58),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z3776,Z895,Z895⟩,⟨Z1526,Z4126,Z1526,Z1526⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 Z313 71),(R Z2911 u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),Z3913,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1682 65),Z2342⟩,⟨⟨(R u91 Z519 91),(R u64 (R Z3286 u56 56) 64),(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z3979,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1830,(R u121 Z2531 121)⟩,⟨⟨Z709,Z3534,Z709,Z709⟩,⟨Z1412,Z4047,Z1412,Z1412⟩,(R u71 Z1999 71),Z2674⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2804,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z935 91),Z3817,(R u91 Z935 91),(R u91 Z935 91)⟩,⟨Z1563,(R Z4142 u112 112),Z1563,Z1563⟩,Z2251⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z3929,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1725,Z2382⟩,⟨⟨Z563,Z3341,Z563,Z563⟩,⟨Z1296,Z3997,Z1296,Z1296⟩,Z1866,Z2571⟩,⟨⟨Z751,Z3613,Z751,Z751⟩,⟨Z1445,Z4078,Z1445,Z1445⟩,(R Z2061 u112 112),Z2690⟩⟩,⟨⟨⟨Z190,Z2837,Z190,Z190⟩,⟨Z980,Z3862,Z980,Z980⟩,⟨Z1595,(R Z4158 u56 56),Z1595,Z1595⟩,Z2281⟩,⟨⟨Z431,(R u64 Z3160 64),Z431,Z431⟩,⟨(R u71 Z1152 71),Z3945,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1754,Z2424⟩,⟨⟨Z609,Z3417,Z609,Z609⟩,⟨(R u91 Z1354 91),Z4013,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R Z1904 u69 69),Z2604⟩,⟨⟨Z814,Z3658,Z814,Z814⟩,⟨(R Z1477 u125 125),(R Z4094 u112 112),(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2104 121),Z2719⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2857,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,Z3895,Z1013,Z1013⟩,(R Z1637 u128 128),Z2324⟩,⟨⟨Z469,(R (R (R Z3258 u123 123) u125 125) u128 128),Z469,Z469⟩,⟨Z1202,(R Z3963 u112 112),Z1202,Z1202⟩,Z1794,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z667 70),Z3469,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1390,Z4030,Z1390,Z1390⟩,(R u70 Z1949 70),(R Z2641 u123 123)⟩,⟨⟨Z858,Z3716,Z858,Z858⟩,⟨Z1505,Z4110,Z1505,Z1505⟩,Z2148,(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2788,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,Z3783,Z899,Z899⟩,⟨Z1531,Z4130,Z1531,Z1531⟩,Z2198⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z3917,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,Z2360⟩,⟨⟨(R Z550 u44 44),Z3320,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1261 121),Z3983,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1836,Z2547⟩,⟨⟨(R u71 Z721 71),Z3563,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1416,Z4052,Z1416,Z1416⟩,(R u71 Z2004 71),Z2678⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2818,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z3830,Z947,Z947⟩,⟨(R u91 Z1567 91),(R Z4146 u112 112),(R u91 Z1567 91),(R u91 Z1567 91)⟩,Z2258⟩,⟨⟨(R u65 Z399 65),(R (R Z3104 u122 122) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z3933,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1733,Z2386⟩,⟨⟨Z574,Z3375,Z574,Z574⟩,⟨Z1306,Z4001,Z1306,Z1306⟩,Z1880,Z2580⟩,⟨⟨Z763,Z3620,Z763,Z763⟩,⟨Z1453,(R Z4082 u112 112),Z1453,Z1453⟩,(R u57 Z2072 57),Z2694⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2841,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z987,Z3873,Z987,Z987⟩,⟨(R u64 Z1603 64),(R Z4162 u56 56),(R u64 Z1603 64),(R u64 Z1603 64)⟩,Z2299⟩,⟨⟨Z440,(R Z3183 u58 58),Z440,Z440⟩,⟨Z1158,Z3951,Z1158,Z1158⟩,Z1769,(R Z2430 u112 112)⟩,⟨⟨Z618,Z3427,Z618,Z618⟩,⟨(R u91 Z1362 91),Z4018,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u6 Z1915 6),(R Z2618 u59 59)⟩,⟨⟨(R u65 Z828 65),Z3665,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1481,(R Z4098 u56 56),Z1481,Z1481⟩,Z2112,Z2726⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2889,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1027 u5 5),Z3899,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1644 1),(R Z2328 u125 125)⟩,⟨⟨Z474,(R (R Z3262 u123 123) u128 128),Z474,Z474⟩,⟨Z1212,Z3967,Z1212,Z1212⟩,Z1798,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z674 70),Z3498,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1394,Z4035,Z1394,Z1394⟩,Z1958,(R Z2646 u123 123)⟩,⟨⟨Z872,Z3722,Z872,Z872⟩,⟨Z1511,Z4114,Z1511,Z1511⟩,Z2158,Z2759⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2793,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z922 u27 27),Z3789,(R Z922 u27 27),(R Z922 u27 27)⟩,⟨Z1536,Z4134,Z1536,Z1536⟩,Z2205⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z2942 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z3921,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1704,Z2365⟩,⟨⟨Z554,Z3324,Z554,Z554⟩,⟨Z1274,Z3989,Z1274,Z1274⟩,Z1846,Z2560⟩,⟨⟨(R u71 Z729 71),Z3569,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1420,Z4056,Z1420,Z1420⟩,Z2022,Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z963,Z3839,Z963,Z963⟩,⟨(R u91 Z1572 91),Z4150,(R u91 Z1572 91),(R u91 Z1572 91)⟩,Z2265⟩,⟨⟨(R u65 Z408 65),(R u57 Z3112 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1129 7),Z3937,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1743,Z2393⟩,⟨⟨Z578,Z3382,Z578,Z578⟩,⟨(R Z1318 u122 122),Z4005,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1886,(R Z2589 u122 122)⟩,⟨⟨(R Z787 u112 112),Z3642,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1459,(R Z4086 u56 56),Z1459,Z1459⟩,(R u57 Z2080 57),Z2698⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2846,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z995,Z3877,Z995,Z995⟩,⟨Z1615,Z4166,Z1615,Z1615⟩,Z2303⟩,⟨⟨Z453,(R (R (R Z3207 u122 122) u125 125) u128 128),Z453,Z453⟩,⟨(R Z1186 u56 56),Z3955,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1775,(R u64 Z2443 64)⟩,⟨⟨(R Z627 u69 69),Z3436,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4022,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u6 Z1925 6),Z2623⟩,⟨⟨(R u65 Z835 65),Z3690,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1487,Z4102,Z1487,Z1487⟩,(R (R Z2138 u44 44) u58 58),Z2736⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2898,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z3903,Z1037,Z1037⟩,(R u1 Z1653 1),Z2333⟩,⟨⟨(R Z500 u27 27),(R u64 Z3268 64),(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u57 Z1225 57),(R Z3971 u56 56),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1820 u44 44),(R u57 Z2506 57)⟩,⟨⟨Z682,Z3508,Z682,Z682⟩,⟨(R u91 Z1404 91),Z4039,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u7 Z1974 7),Z2651⟩,⟨⟨Z878,Z3737,Z878,Z878⟩,⟨Z1516,Z4118,Z1516,Z1516⟩,(R Z2167 u122 122),Z2770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2781,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z889,Z3762,Z889,Z889⟩,⟨Z1522,Z4123,Z1522,Z1522⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 Z310 71),Z2908,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z3908,Z1048,Z1048⟩,(R u65 Z1676 65),Z2339⟩,⟨⟨(R u91 Z510 91),(R u64 Z3277 64),(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u121 Z1249 121),Z3976,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1826,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z701 7),Z3517,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u91 Z1409 91),(R Z4044 u56 56),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u71 Z1993 71),Z2662⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2801,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z929 91),Z3805,(R u91 Z929 91),(R u91 Z929 91)⟩,⟨Z1550,Z4139,Z1550,Z1550⟩,(R Z2220 u123 123)⟩,⟨⟨(R u1 Z373 1),(R u64 Z3070 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z3926,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1720,(R Z2378 u112 112)⟩,⟨⟨Z560,Z3335,Z560,Z560⟩,⟨(R Z1293 u58 58),Z3994,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1851,(R Z2567 u58 58)⟩,⟨⟨Z745,Z3596,Z745,Z745⟩,⟨Z1434,Z4061,Z1434,Z1434⟩,Z2043,Z2687⟩⟩,⟨⟨⟨Z187,Z2834,Z187,Z187⟩,⟨Z976,Z3859,Z976,Z976⟩,⟨(R u91 Z1579 91),Z4155,(R u91 Z1579 91),(R u91 Z1579 91)⟩,(R Z2274 u112 112)⟩,⟨⟨Z421,(R u57 Z3123 57),Z421,Z421⟩,⟨(R u71 Z1146 71),Z3942,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1749,Z2420⟩,⟨⟨Z599,Z3390,Z599,Z599⟩,⟨(R u91 Z1350 91),Z4010,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R Z1900 u69 69),Z2598⟩,⟨⟨(R u1 Z798 1),Z3652,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1468,Z4091,Z1468,Z1468⟩,(R u121 Z2098 121),Z2707⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2854,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,Z3884,Z1002,Z1002⟩,Z1634,Z2315⟩,⟨⟨Z463,(R u64 Z3219 64),Z463,Z463⟩,⟨Z1196,Z3960,Z1196,Z1196⟩,Z1784,(R u64 Z2455 64)⟩,⟨⟨(R u6 Z638 6),Z3445,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1387,Z4027,Z1387,Z1387⟩,(R u70 Z1944 70),Z2632⟩,⟨⟨Z849,Z3712,Z849,Z849⟩,⟨Z1493,Z4107,Z1493,Z1493⟩,Z2144,(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2785,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z3778,Z896,Z896⟩,⟨Z1528,Z4127,Z1528,Z1528⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2923 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1056 u69 69),Z3914,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1684 65),Z2345⟩,⟨⟨Z522,Z3317,Z522,Z522⟩,⟨(R u121 (R u91 Z1257 91) 121),Z3980,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1832,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z714 71),Z3545,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1413,Z4049,Z1413,Z1413⟩,(R u71 Z2000 71),Z2675⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2805,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,Z3818,Z937,Z937⟩,⟨Z1564,(R (R Z4143 u56 56) u112 112),Z1564,Z1564⟩,Z2252⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1105,Z3930,Z1105,Z1105⟩,Z1727,Z2383⟩,⟨⟨Z566,Z3352,Z566,Z566⟩,⟨Z1297,Z3998,Z1297,Z1297⟩,Z1869,Z2573⟩,⟨⟨Z752,Z3615,Z752,Z752⟩,⟨Z1448,Z4079,Z1448,Z1448⟩,Z2064,Z2691⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2838,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z981,Z3863,Z981,Z981⟩,⟨(R u64 Z1596 64),Z4159,(R u64 Z1596 64),(R u64 Z1596 64)⟩,Z2283⟩,⟨⟨Z433,(R u64 Z3172 64),Z433,Z433⟩,⟨(R u71 Z1153 71),Z3946,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1760,Z2425⟩,⟨⟨Z610,Z3422,Z610,Z610⟩,⟨(R u91 Z1356 91),Z4014,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z1905,(R Z2615 u59 59)⟩,⟨⟨(R u65 Z821 65),Z3660,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1478 u125 125),Z4095,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2106 121),Z2721⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2858,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1019,Z3896,Z1019,Z1019⟩,(R Z1638 u128 128),(R Z2325 u125 125)⟩,⟨⟨Z471,(R (R (R Z3259 u123 123) u125 125) u128 128),Z471,Z471⟩,⟨Z1204,(R Z3964 u112 112),Z1204,Z1204⟩,Z1795,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z668 70),Z3479,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1391,Z4031,Z1391,Z1391⟩,(R u70 Z1950 70),(R Z2642 u123 123)⟩,⟨⟨Z860,Z3718,Z860,Z860⟩,⟨Z1508,Z4111,Z1508,Z1508⟩,Z2150,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2790,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z3784,Z902,Z902⟩,⟨Z1532,Z4131,Z1532,Z1532⟩,Z2200⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2927 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),Z3918,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1695,Z2361⟩,⟨⟨(R Z551 u44 44),Z3321,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1269,Z3984,Z1269,Z1269⟩,Z1837,Z2548⟩,⟨⟨(R u71 Z723 71),Z3564,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1417,Z4053,Z1417,Z1417⟩,Z2005,Z2679⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2819,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3833,Z951,Z951⟩,⟨Z1569,Z4147,Z1569,Z1569⟩,Z2259⟩,⟨⟨(R u65 Z402 65),(R u57 Z3106 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1122 7),Z3934,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,Z2387⟩,⟨⟨Z575,Z3376,Z575,Z575⟩,⟨Z1307,Z4002,Z1307,Z1307⟩,Z1881,Z2583⟩,⟨⟨Z768,Z3632,Z768,Z768⟩,⟨Z1454,Z4083,Z1454,Z1454⟩,(R u57 Z2074 57),Z2695⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2843,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z988,Z3874,Z988,Z988⟩,⟨(R u64 Z1607 64),(R Z4163 u56 56),(R u64 Z1607 64),(R u64 Z1607 64)⟩,Z2300⟩,⟨⟨Z442,Z3204,Z442,Z442⟩,⟨Z1163,Z3952,Z1163,Z1163⟩,Z1772,(R Z2431 u112 112)⟩,⟨⟨Z619,Z3432,Z619,Z619⟩,⟨(R u91 Z1365 91),Z4019,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u6 Z1918 6),(R Z2619 u59 59)⟩,⟨⟨(R u65 Z830 65),Z3666,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1482,Z4099,Z1482,Z1482⟩,Z2117,Z2729⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2891,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z3900,Z1032,Z1032⟩,(R u1 Z1647 1),Z2329⟩,⟨⟨Z478,(R (R Z3263 u123 123) u125 125),Z478,Z478⟩,⟨Z1213,Z3968,Z1213,Z1213⟩,Z1799,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z676 70),Z3500,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1395,Z4036,Z1395,Z1395⟩,(R u7 Z1962 7),Z2647⟩,⟨⟨Z873,Z3724,Z873,Z873⟩,⟨Z1512,(R Z4115 u112 112),Z1512,Z1512⟩,Z2161,Z2760⟩⟩⟩,⟨⟨⟨⟨Z35,Z2794,Z35,Z35⟩,⟨(R Z924 u27 27),Z3791,(R Z924 u27 27),(R Z924 u27 27)⟩,⟨Z1537,Z4135,Z1537,Z1537⟩,Z2209⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z2943 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z3922,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1705,Z2372⟩,⟨⟨Z555,Z3327,Z555,Z555⟩,⟨Z1283,Z3990,Z1283,Z1283⟩,Z1847,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3570,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1421,Z4057,Z1421,Z1421⟩,(R Z2034 u56 56),Z2683⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2824,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z3840,Z972,Z972⟩,⟨(R u91 Z1573 91),Z4151,(R u91 Z1573 91),(R u91 Z1573 91)⟩,Z2269⟩,⟨⟨(R u65 Z409 65),(R u57 Z3116 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1130 7),Z3938,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1744,Z2394⟩,⟨⟨Z579,Z3384,Z579,Z579⟩,⟨(R Z1319 u122 122),Z4006,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1889,(R Z2591 u122 122)⟩,⟨⟨(R Z789 u112 112),Z3644,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1460,Z4087,Z1460,Z1460⟩,(R u57 Z2081 57),Z2699⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2847,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z3880,Z998,Z998⟩,⟨Z1616,Z4167,Z1616,Z1616⟩,Z2304⟩,⟨⟨Z454,(R (R Z3208 u125 125) u128 128),Z454,Z454⟩,⟨(R Z1187 u56 56),Z3956,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1777,(R u64 Z2445 64)⟩,⟨⟨(R Z628 u69 69),Z3437,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4023,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u70 Z1935 70),Z2624⟩,⟨⟨(R u65 Z837 65),Z3696,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1488,Z4103,Z1488,Z1488⟩,(R (R Z2140 u44 44) u58 58),Z2738⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2901,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z3904,Z1039,Z1039⟩,(R u1 Z1659 1),Z2334⟩,⟨⟨(R u91 Z503 91),(R u64 Z3270 64),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u57 Z1226 57),(R Z3972 u56 56),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1821 u44 44),(R u121 Z2516 121)⟩,⟨⟨Z686,Z3509,Z686,Z686⟩,⟨(R u91 Z1405 91),(R Z4040 u112 112),(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u7 Z1977 7),Z2655⟩,⟨⟨Z880,Z3739,Z880,Z880⟩,⟨Z1517,(R Z4119 u56 56),Z1517,Z1517⟩,(R Z2168 u122 122),Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2782,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z3763,Z892,Z892⟩,⟨Z1523,(R Z4124 u112 112),Z1523,Z1523⟩,(R Z2192 u44 44)⟩,⟨⟨(R u71 Z311 71),(R Z2909 u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z3911,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),Z2340⟩,⟨⟨(R u91 Z512 91),(R u64 Z3280 64),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u121 Z1251 121),Z3977,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1827,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z703 7),Z3519,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u91 Z1410 91),Z4045,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u71 Z1994 71),Z2663⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2802,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z3806,Z931,Z931⟩,⟨(R u91 Z1561 91),(R Z4140 u112 112),(R u91 Z1561 91),(R u91 Z1561 91)⟩,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),Z3927,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1721,(R Z2379 u112 112)⟩,⟨⟨Z561,Z3337,Z561,Z561⟩,⟨(R Z1294 u58 58),Z3995,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1852,Z2568⟩,⟨⟨Z746,Z3598,Z746,Z746⟩,⟨Z1436,Z4062,Z1436,Z1436⟩,Z2049,Z2688⟩⟩,⟨⟨⟨Z188,Z2835,Z188,Z188⟩,⟨Z977,Z3860,Z977,Z977⟩,⟨Z1584,Z4156,Z1584,Z1584⟩,(R Z2275 u112 112)⟩,⟨⟨Z424,(R u57 Z3124 57),Z424,Z424⟩,⟨(R u71 Z1148 71),Z3943,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1751,Z2421⟩,⟨⟨(R Z601 u5 5),Z3408,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 Z1351 91),Z4011,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R Z1901 u69 69),Z2600⟩,⟨⟨(R u1 Z804 1),Z3653,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1471,Z4092,Z1471,Z1471⟩,(R u121 Z2100 121),Z2710⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2855,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z3885,Z1003,Z1003⟩,(R Z1635 u128 128),Z2317⟩,⟨⟨Z466,(R Z3237 u59 59),Z466,Z466⟩,⟨Z1198,Z3961,Z1198,Z1198⟩,Z1786,(R Z2457 u44 44)⟩,⟨⟨(R u70 Z661 70),Z3446,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1388,(R Z4028 u56 56),Z1388,Z1388⟩,(R u70 Z1946 70),Z2633⟩,⟨⟨Z854,Z3713,Z854,Z854⟩,⟨Z1494,Z4108,Z1494,Z1494⟩,Z2145,(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z3780,Z897,Z897⟩,⟨Z1529,(R Z4128 u56 56),Z1529,Z1529⟩,(R Z2196 u59 59)⟩,⟨⟨Z315,(R u57 Z2924 57),Z315,Z315⟩,⟨Z1057,Z3915,Z1057,Z1057⟩,(R u65 Z1685 65),Z2346⟩,⟨⟨Z527,Z3318,Z527,Z527⟩,⟨(R u121 (R u91 Z1258 91) 121),Z3981,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1833,Z2537⟩,⟨⟨(R u71 Z717 71),Z3546,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1414,Z4050,Z1414,Z1414⟩,(R u71 Z2002 71),Z2676⟩⟩,⟨⟨⟨Z88,Z2806,Z88,Z88⟩,⟨(R u91 Z939 91),Z3823,(R u91 Z939 91),(R u91 Z939 91)⟩,⟨(R u91 Z1565 91),(R Z4144 u112 112),(R u91 Z1565 91),(R u91 Z1565 91)⟩,Z2253⟩,⟨⟨Z391,(R (R (R Z3101 u122 122) u123 123) u128 128),Z391,Z391⟩,⟨Z1110,(R Z3931 u56 56),Z1110,Z1110⟩,Z1730,Z2384⟩,⟨⟨Z567,Z3372,Z567,Z567⟩,⟨Z1301,(R Z3999 u112 112),Z1301,Z1301⟩,(R Z1874 u5 5),Z2577⟩,⟨⟨Z758,Z3617,Z758,Z758⟩,⟨Z1450,Z4080,Z1450,Z1450⟩,(R u57 Z2067 57),Z2692⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2839,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z984,Z3866,Z984,Z984⟩,⟨(R u64 Z1597 64),Z4160,(R u64 Z1597 64),(R u64 Z1597 64)⟩,Z2285⟩,⟨⟨Z434,(R u64 Z3173 64),Z434,Z434⟩,⟨(R u71 Z1155 71),Z3947,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1763,Z2427⟩,⟨⟨Z612,Z3424,Z612,Z612⟩,⟨(R u91 Z1359 91),Z4015,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u6 Z1909 6),(R Z2616 u59 59)⟩,⟨⟨(R u65 Z824 65),Z3661,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1479 u125 125),Z4096,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2107 121),Z2722⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2886,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1022,Z3897,Z1022,Z1022⟩,(R Z1639 u128 128),(R Z2326 u125 125)⟩,⟨⟨Z472,(R (R (R Z3260 u123 123) u125 125) u128 128),Z472,Z472⟩,⟨Z1207,Z3965,Z1207,Z1207⟩,Z1796,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z670 70),Z3486,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1392,Z4032,Z1392,Z1392⟩,(R u70 Z1951 70),(R Z2644 u123 123)⟩,⟨⟨Z863,Z3719,Z863,Z863⟩,⟨Z1509,Z4112,Z1509,Z1509⟩,Z2154,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2791,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z3786,Z905,Z905⟩,⟨Z1533,(R Z4132 u112 112),Z1533,Z1533⟩,Z2201⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2928 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1079,Z3919,Z1079,Z1079⟩,Z1696,Z2362⟩,⟨⟨(R Z552 u44 44),Z3322,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1271,Z3987,Z1271,Z1271⟩,Z1839,Z2553⟩,⟨⟨(R u71 Z726 71),Z3566,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1418,Z4054,Z1418,Z1418⟩,Z2011,Z2680⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2820,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,Z3835,Z954,Z954⟩,⟨Z1570,Z4148,Z1570,Z1570⟩,Z2263⟩,⟨⟨(R u65 Z403 65),(R u57 Z3110 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1124 7),Z3935,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1741,Z2388⟩,⟨⟨Z576,Z3378,Z576,Z576⟩,⟨Z1312,Z4003,Z1312,Z1312⟩,Z1883,Z2586⟩,⟨⟨Z771,Z3633,Z771,Z771⟩,⟨Z1456,Z4084,Z1456,Z1456⟩,(R u57 Z2076 57),Z2696⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2844,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z990,Z3875,Z990,Z990⟩,⟨Z1608,(R Z4164 u56 56),Z1608,Z1608⟩,Z2301⟩,⟨⟨Z450,(R (R (R Z3205 u122 122) u125 125) u128 128),Z450,Z450⟩,⟨Z1168,Z3953,Z1168,Z1168⟩,Z1773,(R Z2432 u112 112)⟩,⟨⟨Z622,Z3433,Z622,Z622⟩,⟨(R (R u91 Z1370 91) u123 123),Z4020,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u6 Z1920 6),(R Z2620 u59 59)⟩,⟨⟨(R u65 Z832 65),Z3670,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1485,Z4100,Z1485,Z1485⟩,Z2122,Z2730⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2892,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z3901,Z1034,Z1034⟩,(R u1 Z1649 1),Z2330⟩,⟨⟨Z481,(R u64 Z3265 64),Z481,Z481⟩,⟨Z1216,Z3969,Z1216,Z1216⟩,Z1800,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z677 70),Z3501,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u91 Z1402 91),Z4037,(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u7 Z1965 7),Z2649⟩,⟨⟨Z875,Z3733,Z875,Z875⟩,⟨Z1513,Z4116,Z1513,Z1513⟩,(R Z2164 u122 122),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2796,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3792,Z925,Z925⟩,⟨Z1538,(R Z4136 u56 56),Z1538,Z1538⟩,Z2214⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z2944 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),(R Z3923 u112 112),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1707,Z2374⟩,⟨⟨Z556,Z3328,Z556,Z556⟩,⟨Z1290,Z3991,Z1290,Z1290⟩,Z1848,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z732 71),Z3589,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1427,Z4058,Z1427,Z1427⟩,(R Z2035 u56 56),Z2684⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2830 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,Z3841,Z973,Z973⟩,⟨Z1575,Z4152,Z1575,Z1575⟩,(R Z2270 u112 112)⟩,⟨⟨(R u65 Z411 65),(R u57 Z3117 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1139 71),Z3939,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1745,Z2395⟩,⟨⟨Z580,Z3385,Z580,Z580⟩,⟨(R Z1320 u122 122),(R Z4007 u56 56),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1890,(R Z2592 u122 122)⟩,⟨⟨(R Z790 u112 112),Z3645,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨Z1462,Z4088,Z1462,Z1462⟩,(R u57 Z2083 57),Z2700⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2849,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,Z3881,Z999,Z999⟩,Z1618,Z2306⟩,⟨⟨Z457,(R (R Z3209 u122 122) u125 125),Z457,Z457⟩,⟨Z1190,Z3957,Z1190,Z1190⟩,Z1778,(R u64 Z2449 64)⟩,⟨⟨(R Z631 u69 69),Z3439,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R u91 Z1374 91) u123 123),(R Z4024 u112 112),(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u70 Z1938 70),Z2626⟩,⟨⟨Z840,Z3707,Z840,Z840⟩,⟨Z1490,Z4104,Z1490,Z1490⟩,(R (R Z2141 u44 44) u58 58),Z2739⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2904,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z3905,Z1041,Z1041⟩,(R u65 Z1670 65),Z2335⟩,⟨⟨Z504,(R u64 Z3271 64),Z504,Z504⟩,⟨(R u57 Z1234 57),Z3973,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1823 u44 44),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z691 7),Z3512,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u91 Z1406 91),Z4041,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u7 Z1978 7),Z2656⟩,⟨⟨Z882,Z3756,Z882,Z882⟩,⟨Z1518,Z4120,Z1518,Z1518⟩,(R Z2169 u122 122),(R Z2776 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
