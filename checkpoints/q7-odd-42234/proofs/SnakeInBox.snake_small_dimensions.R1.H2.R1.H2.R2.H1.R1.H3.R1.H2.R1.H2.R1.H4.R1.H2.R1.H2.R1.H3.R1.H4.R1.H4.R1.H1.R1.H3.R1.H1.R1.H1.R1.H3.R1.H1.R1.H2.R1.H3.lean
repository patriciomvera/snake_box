import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 104465886920854) (lf 1013430876934635680) (lf 10201653272)) (node (lf 10403094675) (lf 5570617411) (lf 132507057823917) (lf 119858042454056)) (node (lf 14966595743) (lf 5436448837) (lf 3416479) (lf 125358687682646)) (node (lf 129204227498147) (lf 136903762043033) (lf 3440987) (lf 129204227498147))) (node (node (lf 1220741) (lf 136901614297241) (lf 130857454854342) (lf 1966215)) (node (lf 47832447049751) (lf 8412670172895966150788) (lf 140203907735727) (lf 126455917625396)) (node (lf 11476983971) (lf 14966989007) (lf 3277083) (lf 1966304)) (node (lf 12684992683) (lf 121510733373595) (lf 3391851) (lf 12684992683))) (node (node (lf 7379382255801213173892) (lf 104466155389082) (lf 136904835915945) (lf 1835025)) (node (lf 101715631349897) (lf 127008023109831) (lf 1085498367919390896) (lf 17047142454)) (node (lf 56628003282983) (lf 8855378520966094717072) (lf 3359031) (lf 2081008)) (node (lf 16040452263) (lf 123709890928845) (lf 3391869) (lf 16040452263))) (node (node (lf 1302663) (lf 34638576148527) (lf 130857723322538) (lf 109961363914776)) (node (lf 981871590655615122) (lf 8560262142083443769480) (lf 136904768684216) (lf 126457259802696)) (node (lf 89464347826474012186542088) (lf 1540282755446358086) (lf 3490121) (lf 89464347826474012186542088)) (node (lf 3959840787) (lf 123710025162911) (lf 14362001413) (lf 3959840787)))) (node (node (node (lf 1204359) (lf 31339772813337) (lf 6778806307) (lf 12483354682)) (node (lf 29138736029715) (lf 13624713411) (lf 1080994217999302828) (lf 128654135607336)) (node (lf 12819095703) (lf 14832738507) (lf 3547567) (lf 16644751446)) (node (lf 129205167055019) (lf 119311307448473) (lf 3391845) (lf 129205167055019))) (node (node (lf 73735) (lf 136901614182553) (lf 130857387475110) (lf 2080903)) (node (lf 118208171548823) (lf 56629748359235) (lf 140203773485263) (lf 17047126068)) (node (lf 55528894275619) (lf 14966972615) (lf 3375401) (lf 128658162139236)) (node (lf 12684992677) (lf 120960977551514) (lf 3482023) (lf 12684992677))) (node (node (lf 1417361) (lf 499771) (lf 132506789388457) (lf 15435874321)) (node (lf 7969822190145161560200) (lf 8486466157489704943750) (lf 811059) (lf 119859250413626)) (node (lf 100616656707747) (lf 5839151171) (lf 3506487) (lf 100616656707747)) (node (lf 3288703017) (lf 995415378645057692) (lf 3383707) (lf 3288703017))) (node (node (lf 1695903) (lf 140200551866551) (lf 1941613) (lf 15033630744)) (node (lf 14832345243) (lf 58829979639883) (lf 140203773386943) (lf 17047289928)) (node (lf 101716705222793) (lf 122609976533143) (lf 3391829) (lf 101716705222793)) (node (lf 11363446580124630417428) (lf 122610245099679) (lf 15301640197) (lf 11363446580124630417428)))) (node (node (node (lf 1597587) (lf 3825639465) (lf 13134568226422340206628) (lf 14630838362)) (node (lf 46732801155093) (lf 55530236715075) (lf 132507192090855) (lf 100067638165556)) (node (lf 10625473221738958618640) (lf 14832738501) (lf 3195149) (lf 126458467762266)) (node (lf 1053944579064430763) (lf 136903761928345) (lf 3539301) (lf 1053944579064430763))) (node (node (lf 1122439) (lf 11584834534455804051482) (lf 57731273269289) (lf 12080783412)) (node (lf 6715326495144419672198) (lf 56630687948871) (lf 8855513644349823500462) (lf 117659958689846)) (node (lf 88253503491431971867082756) (lf 1513254010252525584) (lf 3162411) (lf 128658296356966)) (node (lf 7449468967) (lf 51133398294557) (lf 3473779) (lf 7449468967))) (node (node (lf 1417373) (lf 499757) (lf 136904835670185) (lf 2031633)) (node (lf 50031738707987) (lf 12101532530700077023240) (lf 2040021) (lf 128655343566906)) (node (lf 127005875314855) (lf 1531274456545771588) (lf 3440955) (lf 127005875314855)) (node (lf 1080961229026295952) (lf 52232909938719) (lf 1187973) (lf 1080961229026295952))) (node (node (lf 270353) (lf 140200551833759) (lf 7315742797) (lf 16107372568)) (node (lf 14832345237) (lf 120410282221763) (lf 140203706269886) (lf 125358553464916)) (node (lf 8560118009301034107016) (lf 999917878962077846) (lf 3359063) (lf 8560118009301034107016)) (node (lf 11437260579666835947558) (lf 140202699579551) (lf 15704342533) (lf 11437260579666835947558)))) (node (node (node (lf 73733) (lf 101717107974313) (lf 61029808136231) (lf 15301927012)) (node (lf 1237015) (lf 55531042054213) (lf 140203907735783) (lf 117659824472116)) (node (lf 725166411895472272) (lf 6376005711) (lf 3244303) (lf 17047437402)) (node (lf 7315234859) (lf 50033349713947) (lf 3457383) (lf 7315234859))) (node (node (lf 40134926082057) (lf 104466222637226) (lf 136905372803303) (lf 14228267092)) (node (lf 10330428900450345598996) (lf 127008023060679) (lf 132507192074449) (lf 126456051843126)) (node (lf 8412526040113556504708) (lf 132506252353743) (lf 3424565) (lf 16108044394)) (node (lf 11745452199) (lf 123709890977997) (lf 3449251) (lf 11745452199))) (node (node (lf 9961593105864873607174) (lf 1564735) (lf 13355938164705535475786) (lf 92369177608216)) (node (lf 120407194820755) (lf 128107668906181) (lf 1745077) (lf 116561655005256)) (node (lf 6715398561535624495238) (lf 14832836821) (lf 3457347) (lf 6715398561535624495238)) (node (lf 3959873587) (lf 140202833862875) (lf 12214902838) (lf 3959873587))) (node (node (lf 1319057) (lf 516153) (lf 132507057873125) (lf 102265856147496)) (node (lf 6375596055) (lf 129207314768067) (lf 3195139) (lf 16644735060)) (node (lf 58827831861283) (lf 123709622509769) (lf 3490135) (lf 58827831861283)) (node (lf 11437260579116744491030) (lf 1013431976714764496) (lf 2031749) (lf 11437260579116744491030))))) (node (node (node (node (lf 1204357) (lf 1515577) (lf 6913040483) (lf 11275395112)) (node (lf 10403111059) (lf 6644392003) (lf 1080994218402152652) (lf 15033761832)) (node (lf 10671579287) (lf 6241755205) (lf 3449251) (lf 126458199326806)) (node (lf 129205167038635) (lf 123709622493385) (lf 3342687) (lf 129205167038635))) (node (node (lf 1351813) (lf 101716973658265) (lf 130857454854310) (lf 2031623)) (node (lf 100615582834835) (lf 8412670172896167501956) (lf 140203773485287) (lf 128654940913716)) (node (lf 93469629776035) (lf 16040730831) (lf 3178785) (lf 2031840)) (node (lf 11879686309) (lf 122060556427466) (lf 3441003) (lf 11879686309))) (node (node (lf 7379454313395251101828) (lf 1548349) (lf 128108608430249) (lf 1835153)) (node (lf 7969714099905612644488) (lf 7896134315035445444742) (lf 1085498367650955440) (lf 109963645616186)) (node (lf 56628540153895) (lf 5839167571) (lf 3408183) (lf 2081016)) (node (lf 16040583343) (lf 123709890928797) (lf 3416479) (lf 16040583343))) (node (node (lf 1433735) (lf 34638576148511) (lf 1071986469458493610) (lf 116558433779736)) (node (lf 10805813403) (lf 8560262142083443753096) (lf 893021) (lf 128656283091016)) (node (lf 89464347826477860678582280) (lf 1540282755446358038) (lf 3244363) (lf 89464347826477860678582280)) (node (lf 1482805) (lf 140202833862863) (lf 14362386518) (lf 1482805)))) (node (node (node (lf 1335431) (lf 3825655849) (lf 7181492323) (lf 13422878792)) (node (lf 29139004465171) (lf 13624729795) (lf 1957999) (lf 16107503656)) (node (lf 14966579351) (lf 15906480331) (lf 3383707) (lf 17047404630)) (node (lf 129205167022243) (lf 136904298930377) (lf 3424613) (lf 129205167022243))) (node (node (lf 188423) (lf 833265998702641304) (lf 1908841) (lf 10201735192)) (node (lf 118209782161559) (lf 56630151028807) (lf 140203773485231) (lf 102266795671606)) (node (lf 55528357437477) (lf 16040714439) (lf 3408169) (lf 16107995236)) (node (lf 15906218149) (lf 122060489179290) (lf 3359091) (lf 15906218149))) (node (node (lf 1679505) (lf 33539064504349) (lf 136905372803273) (lf 15436226662)) (node (lf 1269787) (lf 1646665) (lf 679987) (lf 15033909306)) (node (lf 127004935774371) (lf 6107586627) (lf 3522871) (lf 127004935774371)) (node (lf 132503030849705) (lf 1008927826794610844) (lf 1105925) (lf 132503030849705))) (node (node (lf 1695919) (lf 140200551866543) (lf 7315742821) (lf 125354526933016)) (node (lf 10805813397) (lf 58829979607107) (lf 17114710238) (lf 117661971955796)) (node (lf 8560081976655523119240) (lf 122060287959238) (lf 3424597) (lf 8560081976655523119240)) (node (lf 11363464594523139899412) (lf 140202699612367) (lf 15301910628) (lf 11363464594523139899412)))) (node (node (node (lf 1597603) (lf 3825639449) (lf 13134550210374361710628) (lf 1835015)) (node (lf 46732801187861) (lf 55531042021443) (lf 140203907735787) (lf 102266661453876)) (node (lf 123705863954589) (lf 15906480325) (lf 3244301) (lf 128657491050586)) (node (lf 1417261) (lf 1794139) (lf 3359079) (lf 1417261))) (node (node (lf 1237127) (lf 11584825526706189451290) (lf 57731139051561) (lf 12215001142)) (node (lf 7895918115861830975622) (lf 118210990497987) (lf 9372026984762365821102) (lf 119858981978166)) (node (lf 88255274378863047984037892) (lf 114912858317001) (lf 3457325) (lf 16108011622)) (node (lf 11879702695) (lf 6241869853) (lf 3506547) (lf 11879702695))) (node (node (lf 1679517) (lf 499741) (lf 9150634525732254580904) (lf 2031761)) (node (lf 10404368998033204142098) (lf 12101532530700077006856) (lf 2039989) (lf 16107651130)) (node (lf 100617059360931) (lf 1531274456545771540) (lf 3522875) (lf 100617059360931)) (node (lf 3691421747) (lf 1576312102422429726) (lf 10201636888) (lf 3691421747))) (node (node (lf 401425) (lf 860289795624386718) (lf 7315742765) (lf 16644243480)) (node (lf 14832607389) (lf 129207314784459) (lf 140203706269886) (lf 126458065109076)) (node (lf 1400875) (lf 122060220711062) (lf 3408215) (lf 1400875)) (node (lf 11437260579666835947542) (lf 8265145767599913156766) (lf 15704563818) (lf 11437260579666835947542)))) (node (node (node (lf 303109) (lf 136901614297269) (lf 13208364209916567371846) (lf 15435874311)) (node (lf 47830836387863) (lf 55531042086981) (lf 132507192058063) (lf 119858847760436)) (node (lf 2885984291) (lf 7449862223) (lf 3326223) (lf 15302656100)) (node (lf 7315234853) (lf 12765570287955625001034) (lf 3506535) (lf 7315234853))) (node (node (lf 79790579942186610048679940) (lf 104466222637210) (lf 132506789404873) (lf 14362001425)) (node (lf 10330428900450345598984) (lf 118211393151171) (lf 1085498367919587536) (lf 128655075131446)) (node (lf 8412526040113757855876) (lf 123709085556937) (lf 3473717) (lf 16644915306)) (node (lf 12819226795) (lf 123709890977949) (lf 3187075) (lf 12819226795))) (node (node (lf 1302673) (lf 4228341815) (lf 13355938164705535475754) (lf 98966247473176)) (node (lf 120409073901723) (lf 128107668971721) (lf 136354744402100) (lf 117661166649416)) (node (lf 8486285992611741450374) (lf 14832804037) (lf 3375433) (lf 8486285992611741450374)) (node (lf 3691405347) (lf 123710025195679) (lf 12483338298) (lf 3691405347))) (node (node (lf 1450129) (lf 4228259873) (lf 132507057873101) (lf 109962437656616)) (node (lf 10805829787) (lf 981897982156300482) (lf 3219847) (lf 17047388244)) (node (lf 10994736874783114616866) (lf 136904298930391) (lf 3539287) (lf 10994736874783114616866)) (node (lf 104465954168998) (lf 1013431976714764448) (lf 2080773) (lf 104465954168998))))) (node (node (node (node (lf 1335429) (lf 3825655861) (lf 7181475939) (lf 12080701492)) (node (lf 84672462880915) (lf 97322144410151951708749891) (lf 1080994218402152620) (lf 125355600674856)) (node (lf 12819095707) (lf 7315497029) (lf 3482023) (lf 128657222615126)) (node (lf 102816082649251) (lf 136904298930389) (lf 3514795) (lf 102816082649251))) (node (node (lf 1613957) (lf 136901614280873) (lf 1071984270166769830) (lf 2031751)) (node (lf 118207768879251) (lf 1630279) (lf 131407411994831) (lf 16107601972)) (node (lf 1351717) (lf 13893198023) (lf 3227941) (lf 2080992)) (node (lf 12685025453) (lf 999920078253801626) (lf 3457387) (lf 12685025453))) (node (node (lf 9887797121271134814212) (lf 4094124085) (lf 136905372803301) (lf 15301640209)) (node (lf 7969822186296669536392) (lf 8486430125394151096454) (lf 1085497268139327664) (lf 116560715481146)) (node (lf 56628540137507) (lf 6107603027) (lf 3424567) (lf 56628540137507)) (node (lf 1450033) (lf 8265136760400524181660) (lf 3441021) (lf 1450033))) (node (node (lf 1695879) (lf 105015911309487) (lf 129758144315562) (lf 117657945423896)) (node (lf 10537361557) (lf 1663051) (lf 761917) (lf 16107765832)) (node (lf 89464347826477860678565896) (lf 1540278906820018198) (lf 3342673) (lf 89464347826477860678565896)) (node (lf 11363464596172608782372) (lf 140202833862815) (lf 14630821978) (lf 11363464596172608782372)))) (node (node (node (lf 1597575) (lf 3825655833) (lf 1876069) (lf 14228185172)) (node (lf 46732801122323) (lf 111063963566275) (lf 61030076833871) (lf 16644374568)) (node (lf 14966841503) (lf 14832771277) (lf 3227913) (lf 15034171482)) (node (lf 837765199746654370) (lf 123709622395033) (lf 3457381) (lf 837765199746654370))) (node (node (lf 319495) (lf 1531963) (lf 57731273498697) (lf 11274616849)) (node (lf 118209782145171) (lf 56630687899719) (lf 140203773452495) (lf 109963377180726)) (node (lf 55528894308389) (lf 16040845519) (lf 3457321) (lf 16644866148)) (node (lf 15906349229) (lf 1810525) (lf 3391859) (lf 15906349229))) (node (node (lf 1286277) (lf 4094124085) (lf 136905372803241) (lf 15704342545)) (node (lf 50031738724379) (lf 12101532530700077023300) (lf 203416228479026) (lf 125356808634426)) (node (lf 100617059377319) (lf 6107586579) (lf 3359035) (lf 100617059377319)) (node (lf 132503030833321) (lf 1826911) (lf 1089543) (lf 132503030833321))) (node (node (lf 927837191354318982) (lf 140200551866527) (lf 59930565189709) (lf 126454038577176)) (node (lf 14832378013) (lf 12175328513094859710530) (lf 17114710206) (lf 119860995244116)) (node (lf 8560118005452542083208) (lf 122060287959190) (lf 3473749) (lf 8560118005452542083208)) (node (lf 11363464596172608667668) (lf 140202699612319) (lf 15435874309) (lf 11363464596172608667668)))) (node (node (node (lf 873787397950718084) (lf 31339638497305) (lf 13134568226422339960868) (lf 1835143)) (node (lf 117108257235091) (lf 46734412161093) (lf 132507192090831) (lf 109963242962996)) (node (lf 123705863954585) (lf 15906611405) (lf 3162383) (lf 16107913306)) (node (lf 3288703019) (lf 51133398212635) (lf 3408231) (lf 3288703019))) (node (node (lf 1368199) (lf 105016045559963) (lf 132506789404901) (lf 13422362641)) (node (lf 7896026205551422750854) (lf 118211393167559) (lf 9372022478413690945710) (lf 15033876534)) (node (lf 99517413531813) (lf 123709085573321) (lf 3375413) (lf 16644882534)) (node (lf 12819243183) (lf 6241820749) (lf 3539315) (lf 12819243183))) (node (node (lf 1679533) (lf 4094074909) (lf 1925227) (lf 2080785)) (node (lf 120407194837147) (lf 128107668906183) (lf 1876181) (lf 16644522042)) (node (lf 127005338427555) (lf 1531270608053633044) (lf 3408193) (lf 127005338427555)) (node (lf 3959857203) (lf 123710025195735) (lf 11275378728) (lf 3959857203))) (node (node (lf 663569) (lf 1144019320927797406) (lf 7315693645) (lf 17046896664)) (node (lf 6375612447) (lf 120410416439491) (lf 3162371) (lf 128657088397396)) (node (lf 58827831877675) (lf 123709622509781) (lf 3424599) (lf 58827831877675)) (node (lf 11437233557518980268054) (lf 9371954918370892693662) (lf 1966213) (lf 11437233557518980268054)))) (node (node (node (lf 565253) (lf 101717107875993) (lf 13208364209916567371814) (lf 15436144742)) (node (lf 47832447000599) (lf 117111478853827) (lf 132507192058031) (lf 15033860148)) (node (lf 3422855203) (lf 14027448523) (lf 3490073) (lf 15436873830)) (node (lf 90673421238059478307651620) (lf 12765570287955625000986) (lf 3539303) (lf 90673421238059478307651620))) (node (node (lf 110512261243017) (lf 855787295844155546) (lf 132506789404841) (lf 14362484822)) (node (lf 101715094462601) (lf 127007486173379) (lf 1085498367919587504) (lf 16107618358)) (node (lf 1368103) (lf 132506252353741) (lf 3506485) (lf 17047568490)) (node (lf 16040452267) (lf 121510733455565) (lf 3219847) (lf 16040452267))) (node (node (lf 1433745) (lf 4228341791) (lf 13355929156955920744490) (lf 100065759117336)) (node (lf 120409073868947) (lf 8560262142083443769540) (lf 16712016089) (lf 15034024008)) (node (lf 1384489) (lf 990910679573102740) (lf 3408201) (lf 1384489)) (node (lf 3691405331) (lf 123710025162959) (lf 13422862408) (lf 3691405331))) (node (node (lf 1712273) (lf 516145) (lf 132507057873069) (lf 116559507521576)) (node (lf 10805829783) (lf 1053955576194228418) (lf 3227907) (lf 119861129461846)) (node (lf 102816082665643) (lf 123709622509721) (lf 3359067) (lf 102816082665643)) (node (lf 104465954168982) (lf 1013431976714698912) (lf 2080901) (lf 104465954168982))))) (node (node (node (node (lf 1597573) (lf 31339772813353) (lf 6778806339) (lf 12214919222)) (node (lf 1220629) (lf 13356277955) (lf 1067481769849749676) (lf 126455112319016)) (node (lf 14966579355) (lf 13758980293) (lf 3514795) (lf 16107880534)) (node (lf 129204361715875) (lf 123709622493337) (lf 3375461) (lf 129204361715875))) (node (node (lf 1105927) (lf 136901614280857) (lf 127558852591782) (lf 2080775)) (node (lf 100615985504407) (lf 47833655337027) (lf 131407411994799) (lf 16644472884)) (node (lf 55528088969251) (lf 16040714443) (lf 3260709) (lf 126459138850916)) (node (lf 15906250925) (lf 122060556427418) (lf 3285391) (lf 15906250925))) (node (node (lf 1286289) (lf 4094124077) (lf 132506789388489) (lf 15302008932)) (node (lf 7969822190145161576584) (lf 8486466157489772093574) (lf 811091) (lf 117660227125306)) (node (lf 56628540203047) (lf 6107619411) (lf 3473719) (lf 56628540203047)) (node (lf 3288719401) (lf 1008927827197264028) (lf 3473789) (lf 3288719401))) (node (node (lf 1433759) (lf 105015911309471) (lf 130857655943338) (lf 119856968712216)) (node (lf 12684861595) (lf 58829979623499) (lf 208914457788476) (lf 16644636744)) (node (lf 101716705222821) (lf 122610110881991) (lf 3375445) (lf 101716705222821)) (node (lf 11363464596172608782356) (lf 140202699612375) (lf 1835141) (lf 11363464596172608782356)))) (node (node (node (lf 1335443) (lf 31339772715033) (lf 13134568226422340206660) (lf 14362402902)) (node (lf 29139004497941) (lf 1613893) (lf 61030076833839) (lf 17047027752)) (node (lf 1318945) (lf 15906513101) (lf 3178765) (lf 125358956118106)) (node (lf 1053937981860438178) (lf 136904298930329) (lf 3506533) (lf 1053937981860438178))) (node (node (lf 581639) (lf 11584834534455804051498) (lf 57731273498665) (lf 12080021521)) (node (lf 118209782210711) (lf 56630687883331) (lf 140203773452463) (lf 116560447045686)) (node (lf 55528894341157) (lf 1712209) (lf 3522857) (lf 17047519332)) (node (lf 8707709976289488486564) (lf 6241869909) (lf 3424627) (lf 8707709976289488486564))) (node (node (lf 1417349) (lf 499765) (lf 132506789159081) (lf 1966225)) (node (lf 50031738740763) (lf 12101532526851584983048) (lf 2040037) (lf 126456320278586)) (node (lf 127005338443943) (lf 1744981) (lf 3391803) (lf 127005338443943)) (node (lf 797232803100295312) (lf 52232909938767) (lf 1106053) (lf 797232803100295312))) (node (node (lf 139273) (lf 140200551833775) (lf 59930565189677) (lf 128653061865496)) (node (lf 12684861589) (lf 120410416455883) (lf 17114579134) (lf 15034122324)) (node (lf 8560118009301034123400) (lf 118761685827734) (lf 3490133) (lf 8560118009301034123400)) (node (lf 1499191) (lf 140202699579599) (lf 15436128358) (lf 1499191)))) (node (node (node (lf 1089541) (lf 3825541145) (lf 1892455) (lf 15301640199)) (node (lf 7822230220957683957892) (lf 55530505183301) (lf 132507192090799) (lf 116560312827956)) (node (lf 123705863938201) (lf 1695823) (lf 3211535) (lf 16644784218)) (node (lf 3020251173) (lf 52232909905995) (lf 3424615) (lf 3020251173))) (node (node (lf 1630343) (lf 105015911211163) (lf 136904835916005) (lf 13422960712)) (node (lf 1253401) (lf 127007486189767) (lf 132507192107217) (lf 125356540198966)) (node (lf 8412526037914533249156) (lf 132505178595529) (lf 3391797) (lf 17047535718)) (node (lf 16040468655) (lf 123709890978005) (lf 3252619) (lf 16040468655))) (node (node (lf 918828892453732484) (lf 103915929829532) (lf 61030076604459) (lf 2080913)) (node (lf 120409073885339) (lf 128107132035269) (lf 1876149) (lf 17047175226)) (node (lf 127005875298467) (lf 1531274456545656852) (lf 3547567) (lf 127005875298467)) (node (lf 3557187603) (lf 123710025195727) (lf 12080685108) (lf 3557187603))) (node (node (lf 1187977) (lf 516157) (lf 7315693613) (lf 98967321215016)) (node (lf 2080595991) (lf 129207314800843) (lf 3187075) (lf 16107864148)) (node (lf 58827831894059) (lf 136903762043093) (lf 3473751) (lf 58827831894059)) (node (lf 11437260579666835849238) (lf 9371950412022486253726) (lf 2031621) (lf 11437260579666835849238)))) (node (node (node (lf 1122437) (lf 136901614297257) (lf 13208337187768711561254) (lf 15704580202)) (node (lf 47832446984211) (lf 117111747322053) (lf 140203907735759) (lf 125356405981236)) (node (lf 6644129827) (lf 14027448519) (lf 3522841) (lf 15705309290)) (node (lf 11879686315) (lf 122610379350171) (lf 3359083) (lf 11879686315))) (node (node (lf 6198790635083801870468) (lf 103366643761306) (lf 136904835915977) (lf 14630920282)) (node (lf 101715094446217) (lf 127008023044291) (lf 8892402629997261095088) (lf 16644489270)) (node (lf 56627600613411) (lf 132506252353737) (lf 3522869) (lf 2031856)) (node (lf 12819226791) (lf 121510733455517) (lf 3375485) (lf 12819226791))) (node (node (lf 1695889) (lf 4228309039) (lf 130857723322570) (lf 102264782405656)) (node (lf 837756402579759250) (lf 8560262138234951729288) (lf 16711884985) (lf 125357748158536)) (node (lf 89464347826477860678582308) (lf 1761367) (lf 3457353) (lf 89464347826477860678582308)) (node (lf 3959840803) (lf 140202833862871) (lf 14228168788) (lf 3959840803))) (node (node (lf 1812127763) (lf 11806195463340117327904) (lf 132507057823949) (lf 117659019165736)) (node (lf 12819112095) (lf 7315497035) (lf 3350935) (lf 15034138710)) (node (lf 102815948431523) (lf 136903762043081) (lf 3391835) (lf 102815948431523)) (node (lf 101167352037526) (lf 1013431976446263456) (lf 1187975) (lf 101167352037526))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15e62c28578850b16a4142419d8b520672266c5b5099915662d984cc8a6716bc26645138b56133227ec5b109990a162ac8284833b14cc0ce40458a260112000c4fd00011dae202876a8f7710cc3fb44f7880613da3b0c42d0f8904ce0168760826300dc407411184522052038c0710221006e00d81308077006c0994019803200ea198c075066114a601287ba859300dc16442c3806e0b0a163c037058d0b1601b82c4808700c4021434180fa0d0204bc021012d073e03d81ce83a301ec0e8411980f2046201fc031007d0106018804082b300dc29440b1806602c2059c033016504ee01a8158816b00cc05a4023804604ea0adc03502b50a8601282a0854700941514139804604e209bc023026d0a260128288904f0dec1b5482581e60f2c3bcc05504ad16b62e185ad0ef1208e25e83230989129617b84a508bd20861048758903f133c37845a58b52169229cc5b90a7116862e185a0903b041c11d451588f611f402b40598a2a016240dc3d909dd20661e684ee900f0ab44034817898e103a187c4bd061e130a27cc4f90001205622886ed87221382288c121047107d6213813d03e912161a386ec89030cfc26140e7848208e4073851088ff120423f448389060154242481382a207ea408c1570401203e161831f065612fa3e2c4030f89203610587ff83b2096c0f847f58b5a13323cdc0350f351fb625087e384d613b23eec1cb0942130a3ecc12d05320d623dbc27109dd1e9e0ea81d30d551dae14c876b081e1d6c2d8477f84e20fc42774593825a164c3ff45ff8806101439845158b7614522c9c77f03c913de20d87a7081d0d661a8858d0825012e13482008093171427340478f6e012432587f3008e012c1d684d10796133c323840309a618c4268863900fa01ec03c83ff09ba0e3c1c5862b0c6e0244156842d0fc6159c2e485930836122c3f64049808e012c3ee87f300fa01e4024863707160ffa024c7b709ee0d643ec835f00fa01ec02485ff00be012c16587f5101915ae2dc856a901b108416182f908be133c26184889017128c27544f789ee1fcc03e8079008e012c405458b8b72162a405c3ff0fb91ede32987f30f6d1f7626883ca8a97155c2a547818022020c3ee456f855a0d8420d83c78b3215da1acc3590fe601f403c804700960ffc1e345198ade1e040f343598ca6012c0238359070a0f221e2c51900b10d66023804b06b20f12404c01101ba1f723f9c65309a21fca403c40b083520160e981e4900709642764801891613b23ffc12d0ed91ff621c84c28ff702440f447f982861072280c143099a107428085ac8a8b16e42a245978b72165a3fbc12d03ca1dfc3b747f58922193a3f9c6570096011c1e583d907911fc62bc85850a911fbe1a182ad05320d8428b83508fdb130c32747eb813a0d8a3f3c7e703cd1fa61a183508fcf15c429a47e5891613aa3f1c34306a51f860ab84288fbf0bf41d147dd85fa0eaa3edc2fd07511f6621c864e8faf0ab420f4297852e103a3eac46b09cd1f4e04e85bd84b607ca236c40508da0a6c20744f98b7a13e227dc4fb00b11f4604e83648f9f074c0f9452d812214b2287c50f00891f361e683fc8f970d0c3dac09106a513de03d865309ba133c3da44f589ee13d23e4c2ad06c11f1e04881e68f6b1ed432747c58532103c2c68350860f1dfc208428985120c1c15047c382a205ba3e0c49d02aa108a3d5c2c10f551efe38d837b0e011ef63de86dd06f61b6a3dec37f07161bfa3ddc31105411ee624e84c28f6f01e403e863d0c860dec1ff47b58092012c03e848709891ece37484330e5d1ec639586e508661a2a2cfc50b0dc210cc343450b885a10bc33d431d864e0c74261439789ce16fc285859f0b5611641cb84cc866f127c19b84c28f5f0e341ff42b7856e10823d6c4c5036e12ea2afc5a90abd1eae24d84208be317c423585e88f53124c27545758b7215d22b8c5c90ae11e9e3b885868a370ab420d44ff80b213fc28d47a5849a08c22adc5930b92156a297c0dd048111fe23f80568a13142429745038a0614e23d1c403083d1e860a884228f3f12b4275479d857210823cdc1bf00d914de2e185368f330f541b645898b86162228ec5850a391e5e1ef84ee8a5b0d0c1aa45058a0a14b23cac4cd0a6a17242d54793893213b22e0c5c30b811e462a085348a0314042ca478f86ea0f7c1b6478d843e07fa3c5c2f907551e261db83a68a7f142429f478786aa141e283856e8f0b0d542c6c58d0b5215b23c1c56f0f03161429e45698b8615a23bfc75b0a751df61f383728ef70aac20d454d8a1615322b0c5070ac10c6e15883610636106a3bcc40b09991dde1a383cf05620d823bac21b03fd1dce0ea824d03c91dc62e485928edf0a64209476d880610423b5c345099914a619585288ed3101423584588ecf17242cf4529838601b20afc15f0b26172429447658cd2024434e47638a8e16662d485988ec305140a387498e9200023afc26d07e213ca3aec0dd074d1d6e282858c8eb302740f945178a2e15c23abc5010a6e079a3aac49309d9145e28585668a23118423381ad0616015a27dc517008a13ec28844f589ea00023a9c2f908c91d46000804509ea16ec28745418b9215023a7c2b906d51d3614c86dc8e970bd4146474980b213e42de85168e8f145c02c45038a0617123a2c0ab06dd) (ReplayFast.packedGroup 6 0x2ca3c2c43d0f4107a621982990f0a07a2434c2c506e51e4604d83d10f2120f621782ad053220f212ac33f056107b612a808f03d9215e06f83a683d304b40f484c90edd1f361488407082501b6010826909da07ec27781c100d917be15683c68bb30bdc24a845e8baf110442b45bb800e001400184cf0b7515ee08c83fe8abf06fc0ad42d383e61fc41b24021800e001400180210b75038601c85430a8e15242b4855f0a3a15e43f482d301761e441d6832f0193043c3e6406d87c601b2010c02109a6175a010c0210bcd030e21e8422809b096c43440218af6174c0038005000601342e685fd07be00842fa886f09d500861be8021003e045405480c2809f070c13a404d8bfa078c027804d04ae03242ec804d000e0014001825904b6169c277823b07b20382064c24f10fe17f40038005000615ec2e9835f071e032411485a910da177c1a185d903a608142fa8577099e17ac09681e50a6a150428981f1080621cc09e84230bdd220e0c7823e91030f8c275487f800e001400185ba90db001c002800309a216ea064c021003e000c06280c901fa02d22f1c293000115ee0018007000a15ec2dd4585881615622bdc57b0bcd146604885190f9515ee2ec85850bc602740e98205099e13442f585df049e024443c857b03ce0f3429e85070a3a1f2c05c83ad021e0fea2c2c0b7000e0014001837b09a2177c43f83ad075e21b42c2487f849e17640e982050122079c29e850710fe001c002800306ae16d42fa887b889621ea43fc4cf0bd507a6096843303d121f609d842890f7009400f833f06f20b8a43cc007000a000c1bd838f0716178c2d885dd05320d5243bc4d10b95012629980488fcf1f9c2a44783868a1e0a43ac2ad0fa11e0e048878290e7001c0028003080a100c2db84a30bdd21c60c4846080db0f94036486f8942127c036484f8842109c24e813a83d30a643b781e9098e213a42fc14310bd21b61ea83a701621e622bbc4450aee17aa435c5590fcf15e43e8457b868602443f387ea8aef001c00280030872113422585af0b5220542ee429b85360a4c3a8455b8a2616fa28bc7eb0a2e1ed228fc05300a2121a1e3c365078e107a282c2ad086200e420f855b05a109ee0a1809d055a10c401c87d10aee15ec282851f0a96058c05d827b03ed0ac622582e2855f0abc158874890d321840f943558686024428c835490cf0cfc1704865850e0b22431c33f080121862bf85428eaf1d5c2a141a184760684120485f8ee2107242ec24f042204b42c58539082213240f24101820204620b0c161081d216e321800b0012170a42cc3a7075603cc18480568f0709341d7834983ce1e0c1a940b1820602c2153c349054e0d9242bc151043e05b20ebc08903ae079a42ac00b001a00ca1cec491084505ee1a2839c8237046c0cb817a90a7134437b48518a0e15623e3c2130f8d213e3c1835482c31d6c27e4029805200b430b812d02c101ce039812d0c891fce427807900fa1fcc200484f80f201f41ff402b805e00ac1b2484d86f21d3a425c1430c3921261a28350908f08543e34845825a210e267872a90830dfc3a7483b90760e8a41fc73b080a1cb241ec039059d20ee08383a89073054c0fd483782e611822e7c4770b9d18c63188009001a002c2d9483589a21bba069c0f700fe034a419c403085e104a418c00b0b5120be00585ba903f134440f482d899e1cba415c3810c4120a62cc84fc902b100c3dd480f880a1a8a0c6c12103191fde1a1870a8feb096c36047c58a26161c208407380de01cc0b2435785320d5a0c0c18108c11e461a183628ee70d0c299424b83aa092c04981e68c7f0034004803485a700e41694415825a1052314c491084118963c885d08c4302ac1b64247815607f20e4c2ad0dc9067619582c2825704ac12381c902ea067230fc0d10ea111be31f800d0012002c2c2419d88de06722b1c1d5099a14fc2e842ed85da00042b145d1848a174230ec1d903e10c86190832905c1186635d846b0d6d038608380e08c2b055421446118a2a117a307c73d08d61cba306c5ff0c1711ac2074609880a103a03bc73908d61caa021c0770085181e333809d0d65181605681fc8c0700dc01a84288c0304b43b945e58d6e088433545d183aa084409681e48b9f04ac3b64593885e164a00ac5f5002917362f186028b97177c30045c98bb2172a2e1c5e70b9116ee2fc85c28b7317f42dd45b78be616e22dac5dd0b6d16ce2eb85b48b63174c2d945af8bde16c22d5c5eb0b5d16a62ea85aa8b4f176c2d445858bca169a036c5d100d900c600f8030804f17340134017802e1612021c01f008500fe00f803e8083007c020401980de00a400c406d8b9e01b2006c00d00d9002e005806c8013002403640158c420052301c60f0029180630680148b97181c00a45c98c2a00522e1c625002916ee31480148b73187c00a45b78c1600522dac605002916ce30080148b63187400a45af8c3200522d5c603002916a630480148b4f184400a406380c60052030c061002900de01b8014806b00d400a403180620052013c027002916162e5801480cb019400a403380660052293c5a70a4d00062db80008a4b16dc292450d8b6e1432298c5bb0a6114ce2dc85328aff170c3fa457d8b8615fa2a7c5c30a9d144e2e485128aaf17242be45538aae154a28fc5570a3d)) (q (ReplayFast.packedGroup 6 0x1eba44dc1b908cd187e066861e884b0ae4212437d801200521b8c0ab06fa0dc43cb84eb04e2056244cc26f04e20032061c4990185225e15f8036912b003400a48938c22109a2dcc009001a16e2448c4c30976069c0e7488f8a4a0112446c2bf0582002401b45cd801a002400585cc91170024221c00b00291096221842491131fb4276849f01cd221e1d383a301ae0bcc00348858442087c01f437786ee0daa080c40102020fe243fc5d108061e520cec423033a109a0c3c1870015174e25784ec89f70b9c27d4047808e174a001c047000502e602380b88017011c0054009808e0022006c0470019015e0238056803f011c00f403f808e00fa020c047008105660238158800f011c003487b872a1a9c26b872c877f011c0648009001a002c01b8424877b011c1df83bd000d0176202805c905f011c006882e90f313b4308820086830fec1ff830d068120c6023800d106118ae02381ff084e18ac2114877864e0eac3be83a310e703a43ab481d821a20721e0c04707820f0c0034871808e002c004800d0b4d21be0a18431083d21b6192828b05f513ce25784f28eaf040c3ab4865886a108a425c3950d4d1a6e24f84ea8d2b17142b587e88c170424042456d88d20cbc25d407d80fa13960238169007d132621c8432872b134c26483950d39132626986a889030a64425439589a618cc1ca8698886704342118421065217ca1d4c4d30d490e56269839507521a544328433065a18c435484a10d4910ce26986a907c613b431881b50d4a112c24043a9872a0f3426884d30d2e0d0c1af84cf0d3e0b2c14c84330ada15bc350860b054a0ca41618361051615cc2b4854f09c60d442648405075a13941d786a30d36119c1ed83a902e618c4065823303121a4a305c4d3084210e4352456f85320d0c20187c909c615ca2b6c299079a0d0c245856d0d42100c2b7456d865a21b431883db0d360ebc35287e9092215b4351875b080a182a436c49d0d4921961f286a888670e5426984cf0d3e10b435086a508661264354443389a6133c34f86a5085a1a8421986770b7610ac268869705320f341a18421054a0ca41b086310ae60f6c2b4869b075e0d421cac4d3072a1aa2271c5890ad2103c271835090b311ac27b4855850e14a2425c42d09ed20861a18760902f112c40b439589a2134c34b834309de13ac1ca86a4902f0e2c16e43958386122c12c84d3099e1a7c3d48499093e17fc351863108d609b408282710d261a440ec824909fa144c29985a50b7e15443b484e704620b941ca83ab0d35201634981d90d211ff618482fc8b7b08142de47f387560e8c07480de8f370dac32b836c8f0701441e547578106037a32bc04709de18ac2754653885a1b92073c0470012039a327c6ef075e1c32325c28907560e8c07483110795191e0a681fa8043011c0c4802081df03bc12b415b843e0904090815a8c7b09bc31e464387de18fe25484ea8c7b12ac2764639838612c215ac3ef056a0daa002c1d30686027404882090eb2150c2a485690a3a15e41a983ad000918de3ab87588c671e5c023837b07be0db4275836b0c5704240ac461183820322306c0af06d9032602380c88c0711ac38284930e0d0abe22a860c84f7082c13d402f805e0aba2fec1d50f05173e21785ce8b7712742dd431f894610a20c6c1b9031901e619280788163020c05842df85be0c7c17145af808e002c004800d0b5d0ade15b85f48167020c05945f989321cfa2fac04700120034005806c8be7011c3cd40c9801603222f5c24f0bbb0814402458384d207ea1dac0910412079a023c0470c850b162b48589102e0d4214ac1d3104101f6158886505c101ee011812280f30a2c1624047808e18e43f983850ca5016e1da829506a1011e32987f30bba01f403c804707160ff431b8657079a016c327807b0c961fbc267864680f701f403d84990ff90f4e27f858307a5177631e85dd0ca5179e17c83a280bf037411f405d88d6104202dc05d00b6017c1d7864307b211ba2efc2070b2517761bd87f28bb715fc2a187588bab0b8443282e2860f10cc09683070ba1157e0ff855f03f9174e18a80f3000d172619f838307f116ee21e85b3829e108a14bc475052d16c6319800b001200342e445a98c56002c00680090b6114560e9820503e107ce23f81f103e6050c04e866c88ff1c0c42586c68007000c42c40e780062152064c0030c7d018e00180628173000c308406180060182019c003006501960018064806b000c01a4037800600da036c0030c05015e001847e8043000c073401f80061452003c00300ad00161b180c90171000e2fc85e700060e141c585df00421772001c0050006001c2fc801f0bba21dc010c007000a000c01085f900da087c2d4821b0b6608842d882030be616ec2f585778686009604881e8803f179c2fc85f5004a007c12a406d8006001400385e70bf217d426985b300da084c10885d30baa0e3c437406d800a000c00385f909a616cc2f385fd00da176c0ea824f09a2177c2fa85bb0bd615dc43c84e08be7001c00280030b9a179c00380050006005401085bb0bd6001c00280030bf217f4268837b10f60f7c2ef84d30bba1ea42d985f3049e101443785a904221eec43681d50122169c2e9822100d921be010821f089a1382436c5bb0bd607a426587ba8f43129c43840b38206) (ReplayFast.packedGroup 6 0x1eea25cc1d910d5114e2bc8558859b075409685130b0e1dba093c4d3005d039609380e50e49049e01784d101ca1cdc017844501ca1134225842b058a1ba439786fb0e7a1c2c14c82af0b1e158408182ad059a0cbc09344498d8a1bd435786f10cfa1a5c23585de858b0dec3cc836b00f221ca0fcc1d50729049e1a18299024e138c34783ad0aba0fe441e838f0ce9049e307882081cb00bc26881f9005e13ac25084ef1146242c2268445089610ac093827101ca226400485c2824f122c37f80750206049c07d86ca83f300bc268802f09d6128424588a3121613bc222844b085607e413880e5113216bc2e680090b6a16ac2db85cb055a0a6442c41f9888a12e4250848b02061134225842b123609cc1d680ff07fe0e3c0fc8075024e132c07d86790d8622d435540fb81f6076435b86ad0c320a6427b407582061b3c03a873083f3122c36d86eb0e0222a43018299058a1652093c127068603ec452412789fa13342cc854b0a3623aa07dc6d90d5e248c33e402f8e7e00bc3d48742810313ac07d84ee80eb1c9c37987030dc21ae4235829903b21e9a017c73b0e7e01d401784d508a60204391402f80ea1a343a1890b0e121cd420586d508561be41a184490e5a00bc245849f12421afc0ec8500805f11ac20586510bee249427886bf04b207640a185ad09fa150c2ca875b03f222843d1876d0142027c093802e88931d0c48587090e6a1b5422386e7055a228c49086bf03b220a443740758e86242c384873508161b54215844f08921b9c396846b0c721be403a87228c730ab41a182990902058424581d9124a1afa07dc0fb0c7121ce1d1887307551dce3b9870891670c9c17e48778d7a2034345478180d222ca258c32b064e0a3403242db80d2019c25842d7917a0e8a07dc32b10ed020e041878107560c241d34081876e1e2416b82db01f60202445c89904e2222a494c8a70c6a1af2493c00d111502061db8789070602041ae4925922613b248ac9150e69248e156891e924324842778271105d248613784ee923f20343b1886e923b09b41de8060923712e425083fd01fe09ca48cc30907550e7e1cf81a08bbf076412685de8bb3007c2ec40758fca01d248bc4a109d9245640686be922709c413788a3105d18d60ec857e80df19240378634922309a44448878921f002c00685aa92170f9c485890105aa228c27784a1117d243636786c70d8622943e4490b87ce240445184ef0942240c3c149098942241e13784ec92070f9c084810512060eaa482c685101a1ada481c2d510d124061f384ea91ff09b4456800d0012172a3fdc4cb0ff523f606e806486770ee419d83f891f7075428945a18ace1f2a03ac6e7076e1cb439a8403074601d4172870908b2168440341f18a8607c242dc00d10b5233e36581d50d3901d61db83d506ea233a037c07500de18ec15682d080b70a5c263805a919f233c03c836a8c170ef430580089063035c1d54565801220c2071c0fb01c6046227fc1d30afd03de34287f90d6d01fe0ec80eb0b7a03dc03f813286630f6c1d340a3814600ca16ac37305aa0db2167c4ff0aca0b3a07ac0f901e90c0612681d5045d03d607a80ba859f0b3c1688301066123e626c86f885e30e9c1d180d705e2001a1dec0dd0eba068411d83ab077a22f40798309079523de06d80038342000c11d42db87fa0b6c1fd482f801220ba47ac887117b0ee445e48f391560082434c07906e5008624b80208f070034073886885eb0bd400642bb80aa1e0a0d4c1a904ad05fe1d580dd02fe05f401b82bb11e3003406d83aa91df093c35348a98cfe1c0c38286b1028622a2476c4030a3523ae361867b0dc2203435648e987b21d0a42ec85d0b89239e12d86cc91cb1a5c096867c91c7093c3dd48e186861f2246fc17d0471237606d8240830b06140aa800a91b7074c35e48d980c6019403088b691af062c1204185830a002a46ac3d907f1234e39386870ba21a82406c14310192346124824f0d25233e1ea83a28feb1fd436b47f78fee1bea0c3c1870245233638187eb0cd9072638386710d7a07243e8488f8d5a1f2435c401b911e006a465c25b0d5d23260ec86be918f17d430a806c900b0d0c3f547a7868605820c0c0d501b2001c0c0806085b31e9c40242d785b20b5c1fc48c5876e14a21adc31106b60a82461c1bb036a06ba441c265110511960c1846491830f9c460815909d523061f3836a917f042407348bd8776001a45dc34306b1117e0e1845e91730dcc1b58381016122de25985f488ff1ac423f867e916b09ec32f48b380d609ca27bc2ad09ed15de108857690fb110443e437d801a0df206fc2050d7d020604080de8f4b1e942a984cc9163093c34f42078e5e1aa4360868f0e6e183c0e98207049e164a1b3c367058522be268873e830b061409148ad84d609b400548ab838606ec23043a5821a04141d240e584e209bc00540df81ca037a075c1d50f49025e06280c701d6025a454c40b0839229e37b83430e0d229636383430d89104e20982af0d4604b434448a387d61a6a1b0c3610393072439941038bfe1ca420587268173001c17980b8816b040c04180b48e8f0ebc3884263855a0d0c16685610ab1098613082630e8d16862d0859491430504247841c913f0f841ee85b9801616e224ac495092e039a44ec7e906a20d1437e47af867e))) (q (q (ReplayFast.packedGroup 6 0xe3c11384e0841f08a427041f3840a083432d407f867e01fc27041278686100c414407d87161384140807c81c30dec1b68657104d01d6070876300ea18cc3a040fb83b20934104835481c301d439580750da601d439980e100ea194c03a874109a6190c27540e180ea1ccc3b1838b01f603843b1838b00ea00bc2708229044e0b52070c07501c21cca07ec1d9041a1f4a070c7630716038407dc075005e1384269821f0ac5038603a870701f6080c20180e100ea03f411282cc81fb0d0c12482d90a2614d41ca81e7012219c207dc763071600bc27040e18dee01d61698763005e01d41bd836d058a0cfc03fc28107fe0fe407680fd023101d63b182d3078e00bc03a821b043e088403f86cd114a1a4c33c865f004a1b0c1c5856d00f901fe1698075110a088410f821b0ec60f1c124807f0e4e1c0c35086870cda0d0c0ea802503e61b84147838b04a901fe16980750436092410f81ef0ec60f1c03f85e50e021a7c342834303aa211c29a82630a2501fe169807504421d8c1e38203072a15b43f940758ec60b4c1e38203005e01d436786cd114a1aac201807f071e089c11482810d260b6433c88e30d8501fe36386cf005e197c03f86c307160cfc03e83ff103613ac45180ff094221c203fc299055a09ec3e886790ae608942b4852d0d2501d63b182d3078e080c017807f0e4e1ae4381824904b607641a180e101f61d6433682290502167c39b87a900e903ee2a1857f041e17fa070c70304060e2c1c786e10cda0a641aa86a1044a167c070868680ff1d8c16983c7040600bc03f86b70e02096c0ec834301f6049c11482810d0a1b7c156891f04c7040c3d4872e824f080c380834301f619ac04e87590a8615242bf857902060d943d482ad00fa1b7a07dc38b071e1b7c33582ad0fce1d6203fc76305a60f1c017840301f6049c124807f044e08a414084e30db501fe01782630db601fc3854263867e01f41ff881b09d6228c07f84a10b99049e20183c7005e0d0c093822704520b642bf85430b2a0a0413188ea85030cfc3d783f901820ac417082871189049e2018203005e049c25c807d867e0ffc1fc80ed117a0464034806700fa1314261847d0969049e40d84eb0942134c1ca827304920b6407f83fb07fe0eb419f85190b3103ee201876305a60f1c017838b071e03ec3de84b900ff1ac412d81d9085a0a6431d85e10806080c3d484eb0e0a122c30182af024e12040b08587044a0a0415587710a82153434c807f083903ee1c5838f0b32100c25c84030406206c3d484eb04b2122c22482d9044a142c07d44498686100c2bf85430b2a1d6413186ac878f0f1c31986fa878f0f1c2b686fa878f1bcc362854708920f1c19f83ff07f203b436c4449844e08a422487a90df51b6608c80ff10361bea2a3c2490de21bcc101838b06f60e3c1e3821b043e1a5c33e81d50b261bec23587a90de90f1e37985470de10b4e3b1802f09c20dec16986cf0d8a1b3445284e107161b0c1bd86c7071e197c02083c70d5615b436b43c7885a0ab4201809d0fa209ec1e385730cf204f42c487e502d9009610a80248c4b134c16c441988320d922ccc65d03b220f2169c763005e13841c7837b0716214416986f30e4e19b435c87030dc209240ec820d05320d541ca42d389c20e3c1c585990de21efc35b866b0dbe0d0c04e81d911ce083415682d28b3313841c7837b0716100c2a3859909731fdc374870b0cea1b0415684b88b33100c270838f06f60e2c40d87a909d6122c25084d3072a189413982d90492041441e83a7075a139c10985190c05151e33188cb0d5e1b64375820d03b210b437d87590f5213ac2a386f5091616644034851805e13841c7837b07160e542b6872f0e6e075437d87f3042620f620186610cca0d0c414c82904c51fce0ea87f28adb206c3d484eb114609bc138856c8fe7092420186750122079c29a87f70a251f96092876e8ec71d8c39047d583b2218440647a786fe1e0c082810910d20eaa312c2d904e6189408282e507551d8e39284eb0942122c3d48103114613bc26983950ada0414084827107560e9c16c82e5075a0c24459828b0efa1894127871b0faa1c7a312c5c50b8e14cc2d2862506861c043b487048c4b1bc43b486f48adb002400687f31166014c184885684c70d0c20184fd0eb60a6421688ed04c6103c245856c8bbf100c14c80e48b1f10c4342447f8b1e1cca16ac68b0da61ccc39586a50c4a21da056c0ad0abd0396428835081031aa4374868f0fee1f62017c0e50e6600bc2678080824f22a43b1847e810300bc268808080ff096c03f408181ca00bc2ef812701020b541bf86398cae0daa093c12701ca18e4395802f08a2158a31cc0e50e56177c09380e508561f9431c456388061b4c453868b0ac61a92321c6430e551db600485aa8c87122c31cc4030da61c1c45386e50d4a23b40ea88288bbf03943a045c38b7e139a2c7c7070dee1cac41086e489130c5424445018df61c2c28c8674810313bc04084eb1206190c0e1878289ef0a6437444458012243a166c68b0d7a24a42a1880c81cb0b34072820f8f521cda0f9c21506a9038636781d90e0619b4107809d01c207ca166c02f09a200bc22280e50f521cbc20186d708961ba4226868f08561bec27b82c50fee134c16686a889ef03943d4872489c719fc34c821103aa) (ReplayFast.packedGroup 6 0x217c35e407f8042133c16283d909d601d440d80e10bea12a419380770bfd01f6136826b04b218c42f2804b0b9a167c2d4407984d622b41be4021858a0e54010839307aa01d2010c2c500420f541bd836d099e01e43a0844b00fd01e601082c507aa209c1bd836d099e134c3498079077622f41d5817f01b601f405887410fd6095c103407d858a00841ea882700f20eac06d837b0d2622f40bf83bb06da133c1ca882b02321d0412b83ff06721e0c03e82650472090c37d81030dd21cbc34786750422132c3dd4021899e134c162874100420f5c1ed816b01660e2c225833f09c217540278169045603042cc839f117905a6225804f092e05a20b5c2c500420f5c3a080b30716112c19f84e1110a1752059c021079a133c39b86fb0e161ba42a3872e80fb191c11f4021899e134c01080b3040e02cc16284cf0e8201f401084d30fd601040e787eb089a133c269800301b6035c071816b0b720ce429383ff117a137c0e681710356208a0b5c1cb02d612f418781a9090d02ce3a082c5099e01f405983390592163c010810309a6149c1d6879a82a70a6445d407d889601f2059c4cf058a06842dc8265077a000c3a082c7063a0a2407180b309be0ffc1fd8201067a0e840a982a3051a00d218ec2c9099e163c01082c5034216e41328103044220e42af81fb013204f439b870b0fee17bc37442c9858a06843a084cf089a191c3f5807d047e0ce416480dd01c602cc1fe878d077222f40a482a3039a12c426142c9874e0eac45e81cd06390a2600180b303f908fe073875e80431d0426784d3058a08fc24a802111ea060c23e84650ea623cc14482c9096a1f9c2bb87eb889a098a3f3c23f0b720cc40e7c2590fc9008626784d3058a00840d0800d01ce032416482a10ebe07fc25a8221039d191e10f8646892b01541dc888688c700f4114809684af125400f846282d3112c0b485b9098613140de81b58a3e095a027c04f036a09d224bc44b02d216e424b84c28fcb1bec38586c10d5219d42cfc24f04f5163e2cf86df0b1e1c9a3e7c0b304811e6e37d80810e5d15de39b86fb0dd21cbc36086a90d1e093c3b181d31029149e3cd838f07f1073e2d48565088a17342a485270aee18c20cfc1cf033e069411c47a7917a0bc20d4c1ad11bd05ae033806b037a1844120823902d6035c0d441b5836a130a3cdc3fd01c60e9a3afc21f0f1a17cc0fe46038a6a17721dac1d3076917fe1d185d9875a11fa198c33101b60ef446b80608663019c03485fe8343036c13381a1117a0cc2162c5d90e4a0f9c03a84d30c061f4c16288c109dd180e1f3879b0c062404277826b04d205643e787a68c0701a43af826d0c060b6a3e9c06903151f3e19387ac838307042334373806e00cc1b9468781560884343414d839605340b746878d0e091a157c2af0d95008613280208f7b131425d81b7039d132e26580248d4711ac35147ad91720eaa058c36b06da01e4058476d87561ff41d3464784ca191a3b1c205041619da36cc2050f9d02c605883aa8d4306ac011469386d601e41d14257847206b60d682568d0f17cc0ff4653806600d40ff45e38ad614cc1a881dd03b6178a025c0c901ce012c2d846438342063a31dc3ed0c6f09b4277460381b6235c301460b84d622b4136800d0ed9180e03383ed123a17fe17c88f08beb09ac13689268bcb09ac47f45d98bb21c822f0c8db0a65122615d848881df20740d080ef0109056e0fe815b040117662f08724847f0bdc41885d88317019c06d83a707560c2441282bb079608fc078850103160bf4009818e83170be40c580608bc317843f688a30bca0fb442d45e58fda13bc136885a8bc31c8c06983948b7b165443745b58fd615be3f880fc81a70e4c06988e90e460e4e06983930ade0f6439b83d9080620b22b7c0d307260f642b78736841f1134107456f81a60e4c1ec856f0dad16661c588628adf034c1c983d9079a1bec385882d0ade0d0c0ea85470a2614d437485d102221a3a2b7c34303aa093428985350f8e19d22b6c44b067e1eb22b1c7c70cd50e4e1c9871d0806133c38d439387261c72293c009001a149a2a4c009001a002c2da45278016172a1c9c39301a5148623c88aa889309140ea87c70ba219621c9c6cb079a133c0ea86ef0dfe0d0c289857f0a6a0e4c2b988e10e361b742e881110d050e4e12481d50a6a0a020f5c5a509f9034e03a873501a6102c39d8743032f1ea439f40eb8a1e011427a8525011a079c0f582110075034e03a86d508921c2401786f903aa0d0c26685530a96144c29a82450e6a0e4c3a1873f0a92158c35f80df122a096c2ee84b90a2a051418080eb032e00ec293824b0a42034a2b1c91309dd152637c81d5048a1f1c339840d0ba2049c34686e7007a0cfc1c6854905c22154171425d84ba03aa2a4c33f071a23522a3c42d0add09ee0e9827a815b003c056450b885a23b2251c4a309d60f641f184ed021a17cc21485f50376119c455830b10d9140606e860a89c7102c45044b983a616f21b8c3df06e112d619f881681c30f54070436786520d9a240c3df113d011e0d68046889301d4391441d820615fa1e3c8cd0d710b56375866301fa1aba169c5010d510b360f388fb0a6901d62678074858b13ac27788a309421e9a157c6b5101a1a0a140c7c70cd109ee04882090c6d098e1c7820e84ab)) (q (ReplayFast.packedGroup 6 0x1b540c586bf03b2035437c870906861cec0d587350b5a150c069806d07b200bc07e8673022a1ebc373812710f506ae03683d90bf213aa0d4c47108e601120d3c26909dd06960068009001616da075c245049603aa0d0c06d07b21cfc0cfc4a109d5063e25784ea80db0354391802101b6063c03683ed026e1c820c7c5d3095e1c8426484ea83170fb43db40b9888202e2036c06d124d062639588a70e7210140f58458830b15e41b24109827a030a082c2af0e39038e084810501c61df20c1c8e70d6d012e0a5804a83031b9c14c872c82ff1bbc3a6871a81af110406b40e381c60eaa0bec21d007a0532039c62f00e618b20b8c9050d9905ae06f86a681c70c94145876c81ab038c457849302d613aa00fc5e707460e9c17980d5003e06020abc13d0f45038e0b58157076e0e8c3c484d10e7e038c19e833905fa13ac25082f5020a13ba071c789076e23541fe838701c50176216805d0a1604a4247848d0e9104d60e6813502e105ae1ec815789a21c8a06cc0d90ed9055639d846b0e5904ee43982fd0eda014c3ab4137893213aa090c26f0ba503be108865881bb234c36740db87d61e7a036c43900d9035e25385b28173054410f80b18c56204a03cc4a708cd00d6001863b0006008401a84390fda228c036c499077d00d60018021006a0f9c1f5806d087e02c403c805f001102c6009800b058612bc30a4047808e1a7a036c003006a0fac01080b100f20024135806c8163002c45684af016101e6001803507d6008444a805f895e1f8a01ac0790006008405c805f006a035c3cf800a81af008421b807900be008400180b9112a00840b5806480bf008400180b9001e03743ae800907560bdc177805e817309ac2794035806a002c010879f000500d60018021006a02e40ac84f3001902e625682bd084101e6001802107b2206c3cf8078816b1f0400540678fee0092001c00300421d0421c815300ce004c3e0800b07b6036c086881d11ae134c41281210fb5019e01080030e8210e40a984d300ce124431480b50172035c09b83db01dd04de0ac8137077d019e01080030e820554033813a82ab10e4269815302b2055401a800900db01b429741558872054c0ac800d093a01b407884cf036a12f20a9c329065a1082077c10d01de00d417c883b104a08ea077c10b021a03ba09dc0db021a190c1204137894e0624233852f05f200da098c009006903c60db81b3084501b60dc81bd0845000e036802100061d0421c849b067201d426184bb034e0b5a03dc2c1104d011e37881690ac5000e03680210e8210e4078800300261f0400580db0ed9000e03680210e8210e4078807b006a1e9c001813111e20a2c02341318872019c0be81590471011e00180210e8210e403680f100f602cc269842100fa109c24e80db026208ea001c0210e8210e403680f100f6055401a87a70166134c0d28047097a127400688f101b60a2c001842702630964133813b0fd61f92078c49111ea02d60c1847d08c102ce44b882680f7037405a875c80db008403d843900da03c43e080b300d2012c0ab82748243014c3bc40f1804201ec21c80b3093601d421083ab057a23f2059c07b00da008421c819e80bf0aec1e5818f01e6017a03dc0f1016601ac034806d004209d40ab81210096110421b84d307460eac15d823700f5048619383250fc103c6010806d0166134c035806904ea133c078817f01ba1d7415d8825110503c625282f709120e8a05ac919101102ce01081a1086e110405980f10026008426980b5030a008c02a82bb0fbd03c601081a1086e1104059802109a602d400581850d421e8205ac4d3031502ce01081a1087e10dc078848300da04c422084d3026e02d406d80dd046a22dc2f988d9118610a41788897075a02ca05ac02109a601b40d080f102620eac1d383090576209417e88830516048405a40f1804210fc21b806d01e2036c06e823702a6179c244875281e3008421f843700da0eac1d3830905f212241e588ab01e21404030815386e6054a0d0c06d0042067e0ac84d30fa5056603e85f302b2108a098c1c3096504860df842880db0084390843902421eac03641218e420ef4010843900da01a4035849b00960adc21082bd00ca052c09085110482035c21c819f0262134c0d6406d804210e403687c111ee002a036c3bd004210e4036803502aa068414588f10756127406b8423079606cc18a830d097d00d601a8037084d05561d183a701b601f4145803680db0ef40aa8491003e01b406b878a83430aec0108439084e108424e8611031e036c2698825047905fe01088d902d7192c15e874a82d31a7c0e986b6804b1bec37486a90d1e19d4012872e82ab0ef419887a1001a002c01b8893118d054e16188c7094e110a05ac4b310f902ce37b86a50f621c1c345872b0e721b94096840502a502c62118155024223741df407d884e18442104075864e0c94210404b88460cac2134021858a008407083d9103601d4135826d072a134c267807f11461ea412788ad0096003422280090b5e01f42db81d3040a1fac23585930ac901fe01084cf09a60b141ec8075103609b42758159091609a413580e100fe0e2c19d85f5066a12a419383f907fe120c1d588bd01ba08dc05a823501c6118c0e881af024a04dc00982a105ba10ac03b81030e5610442c387330d16) (ReplayFast.packedGroup 6 0x134403f87150dee0ebc1a280b90dca0d4414c8842808702ac1108043015a134c04b41238156068207dc40b0b5a16f205cc1110d1602e435e874101f6133c39580830e6610bc201825904fa134c27686a5091604c207dc68b01061ccc05c86bd0286134c352824f0a2a150c29b88450bb902e605c82210e421d0406cc58304d213bc27683e507c6184205cc3950d161b4c3a084cf0e5600bc38a80830e6600341a288528107020c3a040b583a604b428986028167074c09687c48107020c383802f0e2a0d1c0598721099e128c39584d30e7201dc3528405049e17842e284e7075e214a059c02f0e2a134426786f7075e02cc03b8221099e1cac390838f09c20e5405c842b049e1a2c42e84e68167128c39040838e8218cc390407b84420e0431087450106181403d408387021d141608621021a1a1a03dc89706d22042031c10d02b1012e134824680231344010400f83e61974109869080071344001802f05861fac39240038586008400880630006210421283e90331000e010801101720b0c220804b0396003c02580d902ce0b0c0e5802f000607340c880630245012e020806300420044161844102de01ec009804b016a0fa4017800309be04ec1b6407b804203ec1bd83d50f3202cc03d808281f700bc39240638042004405c82c30882052c0a7800f804200bc00787ab112e01d403140d9805e0084008844109c201d61bd87248023134c0108441005e000c008804100ea087c0a885d70f8606740d1813880eb1bec35486d70cea035438580fb0d8100460108441005e03841c58724801f003c0088017111a054c03a401187d2004203ac0750f590046008806901b10b0e0178740831f13bc3cf818f057b09b400b42bb87be13aa10bc0ff068103be10b80ef0cb5085e10982170ced0ade1f7869a855f0ba427d42ab879a1ea2154c1d50ab10a8e12d823c83fb069c110826903fa042c444428d8e1e0d1437842898d521cbc36b868f001a1cda141c7010d8e1a6433f800d0e0509ee37886c50cfa1bcc006869684eb19e40ea8676810b02140304047833e011c202866f0f8e1bd20cfc80f0d3d065e00b8197033d039e34f86cd03aa039a0c0c6d703aa1aa206ec1810df5032616c853901920372133c32d00c50996344846b0d0902a6054866284af1dfc00b424b87c60f9400b40b18162087c3a14185830a1562058c151087a02c20cec013033908fe1d78714847b0764430861c84771184233830b05f508de34e86ff0a2e19a211ac26d04d6005a115c6a50d7a1ccc39c81d30b0908963b087be80fb0afc032c36b07ba018e1b7807d06d50186030806500c6005a10ac3af1139083623d833d0975081e37d868f0cea1aa401282150ff5080637c83af0e2d066624e849b002d047e2a885810b8a08c4117839b09ce047c14182ff0332187a0f8c405080619bc251866c83d70cfc3ee40af83561e3c1ef83c3015e15ea00ac38d007a00520e8c0990f1d06961f883ef002d05c600b83e30c7d0476138801681cf06bc289853503c609140f280e708922392087c6810ba21c3a073c5630de103262a28533080605c205dc78109da0cb427740a98532198201bc6c30db619842da86ac806300e41674017801220ba00ac33f089e0b82006c1d510fd002e28e857901760d8c08783cd068100260058009001a0054005800d001200dc01880170a9203cc42d401789a2005a013c7d103a6114a00bc0e70b6200340058009002e009c2e584cf0b560a64054842b087211342d780210aca100c23783450b720ebc3b0835906a2177c2358475023a159c0ee81a50ee2155c3d4886f079a0aac15482ed073502a6005800d0012172c26785ab0532039c2d880c908de0d1405485af0806134c31881d302bf0ebc07240c98016003400480370192109c01040e789a2002c00680090b96039c2dc40f3871603ca073c0e701921dd4318815f0b52084c006800b001200bc488846f0bfa169a0afc00d001600241108652826304b40af40f38896219a054c00b001a04c2052c0f3079100ce05480a5016a00ca03ec369021601f20e7c5d500d20c8408cc3f907fe03b408c41c185d2123422c41bf82ee08ba0dcc287109d06de37f83430ddd06be3fb802f031706bc0c586ea836b1c3c23587128367181c37e41af831612120d6c0f10f7106ae1ef83f8834318840ff81fd07c20f742f9418d831a07020cbc3f3005e0fd20c5c34506861bf20c4c323065a0ffa0afc20b0286057c3fc4181868a1c62070c4e1043e038400187f5044a1aa436086fb045219d436b824504f6060438540e1844a1aa437d821f0d82074c114867504061c641a2824f075e1f1c169853501c2144a0c0c6a90d82074c33a86fb00061b5c12287c70a6a150425c80990f321c92070c4d30d52087c36081d30df608a433a8091099e1cbc20184050e6e1cf412783af01ae1c943e384810a7a213428383570dd1036e109824f075e146206ac6fb09ee1cba036c1810df100be06a806d07b200bc010881b026e063c06d888b005e133c06a806d07b200bc010813701c2229c40d8035031e09cc25186d309d6122c03b87390d7a1cac12481d9080a062429982e50b8a0e94093c3ad09cd00be03683d9032e00ba071c20d0ce500be01788a30e7d034e2d681f0805f068403683d9105e00bc0718796805f1cfc0d0882f0c76)))) (q (q (q (ReplayFast.packedGroup 6 0xab40ec80fb0fa200620aac14b035e00bc37086f30d7201fc14c81d901ca0554081857302c71ea41e680b8818b0dec002814b070a06bc1c5838f01890556379856900fe2272073c573000a052c1bd8385035e18d2062c7330d7a072420181d908a5001604b826d04d6005c12584eb093e0c8c1348259071e0e141bd87070dee19c435e80050751025e1bd838507160e3c04b80c501ce017c27680f509de0b6c12583e3037a053c26984ef079a06bc05c85790455053e3e7887882870ebc0a1414d8dc619bc43a86ba827f13340c2854b054a07d2073c0e7027e03ac3994143853211ac44e858d0c1104fe1c5802f0e2a0e1437b809706f6105c2678077075e11fa073c0c5012e0e2c1c2802f0f26039c39887130dc61bd41d784cf0e5200c441040e78f26052c062838f070a00bc0738711027e0e52069c72701a60a6434a84e6827f075409cc6f301b619b2073c0c508160dec1c2838f071604fc0738138828300c41d7882081cf05740a5837b070a06bc1c784d3099e0e5400680e68273052c062838b071e01041bd8385035e00bc0a08139089a05340a741398cfa196409c839511f616820a0c21b043e19dc13a86810cfa036c32c413f881606bc31284170ab215e440c80b8818b025c1bd8385035e0e2c01786db0dfa1bac0758703075e133c062410182860a8a07ac7ed029d03ae2e9814e8053017c0a5837b070a1bac01786fd07161b6c1d784cf00521efc14c889d0ad61714273824d09a61a62062c0290449017e0c7805f049502ae15e84ee8063183c0aa8031038203140d0839101d602ac03b844b020600bc26881b5041e13840e58395068a0994110824f016a1862062c60f016e00c40e0807702aa112c075846903da0cfc1c58633098a138427281ce813718e43c7407387c21832029c41f0362106a018c02902a900263f682b7001100b6029833d06220402014c02903ae07b4319860e805300a40da80eb002100a6014861901a60ab40758103068e00c4132886f005a1652018c1ed068e00a430c80d3055a03ac08180770fd606843e88573005b134c27f81be80530e540f68029043e01dc3f58003034206d42688213039617f40a580d90c1d00a606982cb01d6040c03b82650372163c014802d028204fc01881a1007201cc32281ed0c1e00bc0da8347013615fc0ea814b0fda092c0d340738072093c06982ad01d6040c2f8807708d211ac096864d02ce14ac2ae859502ca0b4428d81c5065e122c260403181d60d7c05584d101d60b2c2c782650206072c010818b0fb20ebc0da402981d60b2c2c781e301a60ab4081841f0b2a162406280290342134405581cb0532104a014c0eb0596163c0dc826501a60ab4081841f0b3a142401481e300e6166c2b0851d0072141407a81630632071c01840c581a60ab407582cb0b1e040c20f859b0af223840f7406180c203120ffc3c10b91034e07580d281e3074c3ca83b481d701dc075860f03da01dc0aa843908d212f407881fa83fb1fb40fdc24b09d507ce1948325074503de29483f881d7126430740d38e4e11ac39840ab80ee03ac055820f01a502ae307822101d601dc10780aa81a709940dc81550e4e1ca403b861901ee050c11381690c1e00bc268828d01a60964277891704961c6a0f7c4d1039503ae1c781ec815702ac21586ed0b1d02ae3938265037207cc09e813f03de160c0a5807709a2008414687270206072c394847108e619142f4861709a613840df844b03fe075447d81c1013202ac2d6853503ae15cc15380ea83e701dc2688021051a1c9c081872903de134c27081bf089607f40e0814b03aa1c6c2d686330b2a1f5c0eb40f782aa1344010828d0e4e040c13281b90e5218640a1860f01ee07be1c7871a81ef134c2708169085616b4069859504b2200407b4033857e0b0401941ed8e3611ac38f41d78e0a11ac38041cb8dea11ac37841c18dc611ac36f41b984ca08440dc41bf8d461a7a0dcc39502a90686337846b0cd5067612584f082b318ac0fd404588ee01120a9c79d0572099c3a7414b8da6052c0a986d68297056421c814a80870e040214199815a025a0acc4cf09a205620c8c3df0f1e195c1bb4167885e100c2c482970f9a059a04dc2ad068e15742b983650eee026c16741678b1214dc2e781ed03ae1d420acc6d702ce0564369844b0295059e36986cd00421b2436283af0d860a641a286cf0ec20d44234846b0ace1b442b885570f52124c1e684ed07362434172845f02cd05c622787dc82cf0fbc1f8887082a71b2c0a986aa82b31b2c35586d70da6054e484824b09de13ac138849f10e1053e12584ee829707bc36b802f0d921b2c31986c7068e134c26784d1072a0b6446886cd0d8a036c32f82630cf202d420184050d9e128c36840ef83b2000427c83c504c206fa075c1d501d5039e07780e6808701ec02140b986be02e2009c013037104ee20581c0812b00bc0704061812a018209cc681075e19f2098c04b0ce100260d28637001102e61e3888f06c61f2404e8660815b18f41388170812f13bc27684ab0495020e11f86f680ff1d1c379404b8106134437b80b90dca1ccc04b85730b2a012c38388e1079a1d0426784eb0e56122c285404b89a61a9404184d100fe1c5437b83af068a02e43728733099e1cac2ef81d303aa1af4369822100961d0204bc5690106) (ReplayFast.packedGroup 6 0xbec44d8480805b1a3c3a0802300520e54267872f025a10e42708203002603543d984d30df61ba432a85fb0c4e06bc03381e90442023404986c103a6093c2f587bb0a7614f420384090eb6141c000841500b60112014c6fb00261cdc0108719075e134c014882d0dd21a3c21886fb08060202014c4d30d52008406e87370046004c34784cf0e5e0354012812d080620cc2c380290442048a014c0290d81008e009838f06f6134c267806680271d04225833f0046004c02a83130f79004e01184d1005a0e2c22584e1067e004c2cc83f90182045408b832101e6005c143856d00ae0a82009c02309a20e2c22584e1005a088412a833f000a133c1ad8013050e008407980a5017a03041b783ff008e01ac0c4889080471344016838b0896138419f84b50562030420083ff0652133c01f8023035a224400b849107b60f24028851f0f79008e225833f0716138401682b10182100401f84cf096a0ffc19480bd017e13441108255000a008443680a50792014407487bd0046147c02382b307c2021400b804f11ae06340c3404783160fdc40e8288807f015418a87bc805b0cfc225838b007e03cc1718287005a133c26882a08053074c289401989da10cc275400f8e7e1d040028720801b0f3c1e883c48017092c0554005899e134c006800b000a003c24c84af095a03ac1258049002d003e005802f09a20e54023824b09d212ac25081bd020600c400780290b8a0062014c633035e14cc0ea814b00521782023c63309a206bc006800b000a13bc0e180470092005c2548323006217641fc404980d2085a023c00b0386001424f87a9002e040c01880ff04e209b41fd82d911a20eb4024400d8016003412584ab095e040c0de84a109d20f34319802f09a20e540d78077001e00642e285bf0a66155c0ea81d3029600a412086b30d5e032c1d7817a8033020c273400f8486093411c814a801b002c00284ef038600341368017066a127c023400d801613bc0e18005001a003c24c84ad087e005c27080ff04e2080c1fd83ad00ee0e540a584d109a623440ea8633035e006427385c50a7214cc0258601080a0444344400f801a0e540a581d50c6613440d784d3001613bc0e18005020600c446885130b7e139c1d683fb07f203fc19a833f124d00361ca814b03aa18cc26881af09a6002c27781c3003200140cc84a3092609cc07f88d107f60eb40068111001e1ccc201805f0dee1464098404b83aa18cc0d780190a72151429981e705aa02440f840478096046201cc1c3117d002e269800a806f0d1c2ed400b808e052c00c802f001600e401584d1072a18cc27684eb035e093412c83cd049600dc03184030c3617b4324871100fe1c0c08f813902220322031c02f029609340d785330afe144c2c085c50a8614d4031827b021e0ebc1cd84e705ca11a422f803080c70934228811105aa1f1c0f5813080bf1ac4375828301e204443324037805e052c12681af0032001402f84030afe150c01b80630d621bac14180f10262083c332403791d600dc3f5804a80c7052c20182a90af21f2202fc61b0bda192438886e10de601fc381829901ca1fa42b5811e801b1a2c00687328073011c01c82d8808f13b4275826b049500e601481f9029500ae27589070495002e02f814b03f2002c27684eb049610cc09084390d79002e00584a3003200bc26884ed09d610cc2158439087e110403b867d0cf61a243b58680801713b4005863309d61324383400b82ba1d8c1ca84ed09d60f8c219842b087210fc01780190946017c0a58715000a0d1c098809d00ee02cc20286010dc614f401c800a80330064015826f049613ac00c802b04de09c400b849f0e5500ae00c84ef04962424395402984d203640d384ed0f2e08841f2824b07c606f40a740198e56006407a81fd093e182a00cc72b09a605a4017870f0d3e0014319881f003202ec38083af01b619ac107802908721e4c031813680531a140c1814b11621a7c35b820502d217a430b8645005e1c3c39380c90202040c155811e803300bc387828d068e0644380400589a6006404b800504de09c4125879f002d001600c84a3000a052c04b838b071e0e141bd82d9099e0e5426e806f005200ac33581f1008d00ae104802a80530064251802880df06bc01786af0d5a1acc35d86b7053210140af404786f60e140d7838b071e00bc33386630cd602a40af402b85b209640d7809d0eb204fc2a1819f0a6e09140234019800a052c1bd8385035e0e2c1c780190db61bac332870309a61a64048802b099e1efa015c40305321e1c1544019812e00641378271002e092c0cc800506f60e141c58317029606bc267869b00de15cc015836080df052c0fc841c805700bc2ae85730b2a092401586e10de601fc069402b8dca06bc0158103055a0d9407c872b085a1bdc037805302820f4a00cc4cf06f600140a58385035e0e2c1c780190dbe1c9c35b866b055a15bc3e8401986f600140a5809704b20e140d7838b071e00bc0628155080600642b480b901ce1abc35982990429039e1bd8385071e0e2c04b8259000a052c06281550032100c0d781d901ce058c20e40b98c6a1ab200cc1af005e150c2ae85730b2a02e41e687a9029a006433086ad052a0e5200cc02b0172100c156842d06ca014c037831b036603e41e282cf0a1a00640a186ae8033)) (q (ReplayFast.packedGroup 6 0x3f4339844f007a0e342ea401b85761154001802f0066021405b801b005217dc02087090dce1b543968347085a0924201823d009a15fc2898533028e0514050809f0aaa161c2a88297045e08c406680550a46013c038819504fd0156298805502361f3200dc0030d7e000c06f816b005e00cc2fb80410e121b9c36a872d068e0ab421682490416100c2bf85130a6616542c385510f460a5c1188145019a006c47c4085810a023600180e30d7d021604680850051023600183470e110216001872d0006100c02087090bb619ca041c4931101020600187090dce1be4410872c80ff01f424987550a4207ea03ec0030e4501ee001873f0013000c0058722800f00f4227821d005e0cfc1c6824b00120ffc1fc82e301da0c4400383c8809b07640264077805e00ca033c45b00ce1162001c07b000620d203ac129007d01a60a586d48027004c3a1403f85d60b9c01f4061867e0de408c4035867e00d2021c33f088e12ea019c0770e2d001e1c4844f000d00a635f84d100061aba011c5f70d4e093427385c50b7e14cc2a6834b069a08c418080cf02f201a2010c4e70e8600bc1004007800e05f400b400380f6000a004c115014e031a002c7ed056e069405540038e42000c002837f08960d3c267839502a61c6c010871d080601dc1a280090cd2008c35a824f01e1008e001800500260dfc15a890904ad0026225837f02a61c74267871b072a002435a822109c100261278403016a083c34140058006112c1a78033036e0024010871d0c9e1c9426984cf072a1c6c20180050722044427086830442093c05a86b4800b1c7420186ff069e06dc33480230f961ad428380050552052a004c00308960064392400389a61a7439080030cd21d940098213049e0d3c01780770c9e0d142fe83490296074c35a81a704d21e4c03a4003899e0d3c269869d0e42004c001802f0c9e1b7438d802900c21c72001c0610702083c021800902960414001854280531bfc01987ee800b001403a802880c310e400c402989de00a42754033879a1c8c00787250f5200cc38f814b0492018438e840b0e3e00bc38683cd09a2134c26784eb0c9e233c018848b072d01863928137001d001e01e821d00fa001c16f829d00fe0524051806080ff05b40d1816e80fb0a7c19982e2806b10ec24c8035112101ee002801280ef004c002870c80eb09a4276832d12122444085810702b5019e0bb817500cd01be137811c80d70dd405740498082144a01fc055009d006e14c876f081e066c00d401f803e0122006c03f003e0032034c03f003e03ba033c01f007e0aba032c03f003e0a6a00dc01f0035018e00f81a880bb007c01f805c80bf00fc2f1405b803e00fc1304059807e007c30f4057807e13e2000c03f0001015601f84f480a3007c01f8058809f007c287404b803e04ca022c0450e69011e249863d015a0672022c6d50d1a1f5435f404191921b5201fc623002600143094035887606b2019c00509de13ac007802984da127c0cb400b83fa1fb424f800a804f0544061401f8066194200cc4990031004e00984d10e4a0e2c0144013899e004c01384d101aa1bec39287410fd6134c00f80b10cea1aa41bd86c103a60824385824f06a9009e2688725004e1c2c1bd8028803f007c009402789a2008406e87190e5e1cdc20186e9085a035437d872500260ab43a087eb089a134c33a80410d520ebc013852d06b2159c092877102ae05b2013c0130452087c33a80270d8100460088743002200d439f403987be0dd404d4035807e00bc00885c1049a00e423484e7075a00d40228717068e1c2415d8375096e06aa022c5c1049a00e423484e7005e0044100403580720754008803f0b82093423484e7008a00bc15d8035008e0f9427540358e6a00d439d857f08f2100c3964047807e011c1f1879e808f004400b85bb0d1a00640088537086a17443964045875a124c24c849f094212dc125801707fa044c02b841c807300fc017801103aa011402384990e6a00d42d6802f0e2e127c1a286f90f1e00e43cb4035806a1c5a024c6230bee1d22023c045007e00440ea822d057600ac01787170e120d1c2d6857f0e6a10143c9872d09d602ec08685f310c90116008824d03aa1cec249854f08c205cc401822e807f004439140358e121cd41a385ac80231344001c011000600a60098741003f113407040038006133c2a785c1049a001432784e708d200c4390849309da096441b83008023000c2678569002200143778569099e000c008824d000a14dc0ea801f07020a0200fc4cf0ad2000c00880050c9e007c0bf889c803f00142b4839106fe06bc1a980910cd1004638c86fb01ba0ebc3da83510cea0e4406a4003899e14dc126802f0026004422084d1012a1bec3a0802f0026000c06b8441005202c424886290d8207cc1da85b90cea20ec00f839105f20d9a019c655000a1902016c3050606139a014c02f0e8200bc01486c100260eb422684d109a60254016838f0e4900b601786a9006a1b5c12681810026113404a8675041201d41694029805e004c16180b10021009620481df0a25008e11b86ee80271c94268874100261ba434786fb004600a421c84cf09a61cbc3d98395025a00b4012876f0b2214fc103807b0bd61b02012c0650f5601f439784c7080a009439e803309220e74106879906da) (ReplayFast.packedGroup 5 0x15c0bc82330732117200fc84b00d202c402540178066212c03e80130036026c0188017001601a40088543003e020c01a8042803f002c0348027005204243ff40178122004c00d8031013601e4425805100fa01dc019807f00e2011403a8083003e10ac2168055067e0e0c0b8824b07f20ffc0ff83ad0326073426183370916005c02c8115008d007e009807d003e00b60058068803f0244009801b0062026c425805100ee00cc03e80710022150c00f80290972096c04c878f009a00dc1a3804700de058405083870b7e0a3c043812706b9007e42580110b2a00cc009807d0036026c018804500ea020c048807900a201dc038806500aa028c01c804d068e0ab40378161014213343e280530b7e00b41488553025e04a4027801e80cb006c0188077089e0cfc1c187dd00ca092c02683f9068e0eb403785c280eb014403b812d0b2610bc3e2824d068e01a4002804c80b3139c02c85c50b8e022404785390b4a079403a876880df026c028851280b3079c28184e680a307540574001852600740008059076200340bd404f819e0972021c30700a900ee1a680d10f49007e03f8051003e022c0274009801e002403e803b008601ba01dc031015a004c1a78097012601340228077075e00ea04bc07d001201be009802b89de00ac24f806e812700c421a80190025018e24c801280870f7c009403b80f2102c0258343079a01f403f846900f6092c0188069094211cc2388043015201542b987c8804301dc00940098026003c004800f014e027c42580690156012c03c8031002601dc1a280110a8611cc20682450052096c03f8515027a008402280970816051447d80a10a6a024c2f5803b0a4a018a058c5fd008d02be03d8068815702ac26a8032815b13540254085909602141088785010502ae2068030815315f405482eb073502a62be857f02f6077c02c40a5814a212c053c4d70061029600d800e8147102c246877a81430754166406b88760562032c37100d5007600e8064804312644324007889e05f4003400380060082011c0030045027e001816a8093000c02440418006010200fc003003d026e001883e80db000c03640978006245204ac0030ee5024600188ee810b000c06f408380061a3203fc0030bed01e6001873a80e3000c26d405580061b9a026c0030e11012e00186f8808f000c339404580061cd2019c0030e59006e001801b0e4500be025825f03ed006e24984ed0016000c00d8493008e1e0439a802f1016043412585f303760c7c03c828b0475006e001825909260aec023807f005e00cc20b8083046a006c19f86bf00821c2436a872d068e100c2bf80450a86))) (q (q (ReplayFast.packedGroup 4 0x1d9c2a085710ed210640fb40238096013404a80370b8a09dc001401f802601f400b800500360024022807700960ebc040804d00660004227833f0fba092c015400180ee012c02280790012020c057807f085e0ebc1a3840b0492139c2e285c70b7e162c2cb85330256155c012860908da138c0f08000800b0064009807d000a01a412483df008a006c03c840b001201dc01980170096000c1a283af0b7e01241b8801f00961d8402a401180220292003c00702a208640354015800e088c19f844f071a005401e817105c60a1c09a824b03fe03da00fc06106f201ca00cc4d7000d005e26c80068023078c003c00f002e001c0318084800f005c04f801300ee006c425807b00fa0114108809100fe014403c800900d2020c109840b0022011c2ca800706e2015402682ad068e23ec29984fd0b0e16fc2a885a30006139c027827909aa0ecc01d83010066019c02e845705220a1200bc013002e007c21a8018803f0244009801b001201e4425805100ee005c022840b003e01341a385130b7e1354001401f802601dc011807d0016009c00f40238026024400d800900f2212c028807700fa002c1b880690052008c008825b075e150c36c81d10095009e01c80128047139c2df854d0b8e1694034802900fe0114205813b0092008c1a6834b00b6) (ReplayFast.packedGroup 2 0x60008007002600d403e40058022004a000c01900fe004c03b8005009a0d1c03e8045003601e420580090066005c02583af0102000400a8047003e00a4046809d004607740ed801d0b8a15ac2a2857500be0d4440287910eee0034149802e803b01fc02583af068e000c128825304ee00fc00e88490ace)) (q (ReplayFast.packedGroup 1 0x5c0258021068a000403e80130036002c004809b00d20104124855b0005000600b804b00420ebc002800100da01f4424856b0b8a000c124802d0025) (ReplayFast.packedGroup 0 0xf0032)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h56 h58 h59 h61 h62 h64 h96 h122 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1374 u89 89) u123 123),(R Z2487 u128 128),Z3944⟩,⟨(R u65 Z399 65),(R u1 Z1655 1),Z2792,Z4039⟩,⟨(R u71 Z721 71),(R u6 Z1918 6),Z3331,Z4125⟩,⟨Z1037,Z2259,Z3737,Z1037⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1411,(R (R Z2641 u113 113) u123 123),(R Z3972 u56 56)⟩,⟨Z493,Z1744,Z2841,Z4057⟩,⟨(R u65 Z830 65),(R u71 Z1993 71),Z3446,(R (R Z4143 u48 48) u56 56)⟩,⟨(R u70 Z1091 70),Z2311,Z3803,(R u70 Z1091 70)⟩⟩,⟨⟨Z189,(R (R Z1480 u89 89) u125 125),Z2682,(R Z3999 u48 48)⟩,⟨Z570,Z1789,(R Z2909 u128 128),(R Z4076 u63 63)⟩,⟨Z905,Z2060,Z3572,(R (R Z4164 u56 56) u63 63)⟩,⟨(R u71 Z1155 71),Z2366,Z3874,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z308 71),Z1545,(R (R Z2748 u113 113) u125 125),Z4020⟩,⟨(R Z628 u69 69),Z1850,(R (R Z3103 u123 123) u128 128),Z4107⟩,⟨Z975,(R (R Z2191 u44 44) u59 59),Z3658,Z975⟩,⟨(R u57 Z1235 57),Z2415,Z3919,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1378,(R u57 Z2497 57),Z3952⟩,⟨Z424,(R u65 Z1673 65),(R Z2805 u126 126),Z4043⟩,⟨(R u71 Z729 71),(R u70 Z1940 70),Z3339,(R Z4129 u60 60)⟩,⟨Z1045,Z2264,Z3776,Z1045⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1421,(R (R Z2646 u113 113) u123 123),(R Z3978 u63 63)⟩,⟨Z507,Z1749,Z2846,(R Z4062 u63 63)⟩,⟨Z854,(R u71 Z2002 71),Z3508,Z4148⟩,⟨(R u70 Z1100 70),(R (R Z2327 u105 105) u125 125),Z3830,(R u70 Z1100 70)⟩⟩,⟨⟨(R u70 Z272 70),(R u62 (R u32 Z1485 32) 62),Z2686,Z4003⟩,⟨Z579,Z1798,(R u57 Z2927 57),Z4081⟩,⟨Z926,(R u57 Z2078 57),Z3578,Z926⟩,⟨(R u32 Z1174 32),(R Z2380 u126 126),Z3881,(R u32 Z1174 32)⟩⟩,⟨⟨(R u71 Z312 71),Z1573,Z2753,(R Z4024 u48 48)⟩,⟨(R u70 Z668 70),Z1866,Z3257,(R Z4112 u63 63)⟩,⟨Z994,Z2214,Z3708,Z994⟩,⟨(R Z1293 u58 58),Z2421,Z3925,(R Z1293 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1386 32),(R Z2563 u58 58),Z3962⟩,⟨Z437,Z1696,Z2833,Z4048⟩,⟨(R Z761 u48 48),(R u70 Z1949 70),Z3373,Z4134⟩,⟨(R Z1054 u69 69),Z2269,Z3783,(R Z1054 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1451 u61 61),Z2657,Z3984⟩,⟨Z521,Z1763,Z2855,Z4067⟩,⟨Z866,(R (R Z2035 u48 48) u56 56),Z3517,Z4153⟩,⟨(R u7 Z1129 7),Z2336,Z3839,(R u7 Z1129 7)⟩⟩,⟨⟨(R u70 Z277 70),(R u62 (R u32 Z1496 32) 62),Z2693,(R Z4009 u60 60)⟩,⟨Z599,(R Z1824 u44 44),(R u122 (R u121 Z2975 121) 122),Z4085⟩,⟨Z933,(R (R Z2138 u44 44) u58 58),Z3593,Z933⟩,⟨(R Z1214 u96 96),Z2395,Z3902,(R Z1214 u96 96)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1579,(R u62 Z2761 62),(R Z4028 u56 56)⟩,⟨(R u70 Z677 70),Z1883,(R (R Z3261 u125 125) u128 128),Z4116⟩,⟨Z1003,(R Z2221 u123 123),Z3716,Z1003⟩,⟨(R Z1344 u59 59),Z2427,Z3929,(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1403,Z2613,Z3966⟩,⟨Z474,Z1707,Z2837,Z4053⟩,⟨(R Z786 u96 96),(R u7 Z1967 7),Z3385,(R Z4139 u63 63)⟩,⟨(R u6 Z1067 6),Z2294,Z3789,(R u6 Z1067 6)⟩⟩,⟨⟨Z161,(R (R Z1476 u89 89) u125 125),Z2678,Z3994⟩,⟨(R Z550 u44 44),Z1780,Z2891,Z4071⟩,⟨Z896,Z2045,Z3566,(R Z4158 u56 56)⟩,⟨(R u71 Z1148 71),Z2357,Z3861,(R u71 Z1148 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1534,(R Z2721 u61 61),Z4015⟩,⟨Z619,Z1839,(R u122 (R u121 Z2982 121) 122),Z4102⟩,⟨Z945,(R u122 Z2155 122),Z3627,Z945⟩,⟨(R u57 Z1229 57),Z2411,Z3910,(R u57 Z1229 57)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u64 (R u32 Z1594 32) 64),Z2780,Z4034⟩,⟨(R u7 Z704 7),Z1895,Z3319,(R Z4120 u60 60)⟩,⟨Z1022,Z2254,Z3722,Z1022⟩,⟨(R Z1348 u59 59),(R Z2482 u128 128),(R Z3934 u60 60),(R Z1348 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1375,(R u57 Z2490 57),Z3946⟩,⟨(R u65 Z405 65),(R u1 Z1659 1),(R Z2800 u126 126),(R Z4040 u48 48)⟩,⟨(R u71 Z723 71),(R u6 Z1923 6),Z3333,Z4126⟩,⟨Z1039,Z2260,Z3757,Z1039⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1415,(R (R Z2642 u113 113) u123 123),(R Z3973 u60 60)⟩,⟨Z503,Z1745,Z2843,Z4058⟩,⟨(R (R Z840 u89 89) u113 113),(R u71 Z1994 71),Z3469,(R (R Z4144 u48 48) u60 60)⟩,⟨(R u70 Z1095 70),(R (R Z2323 u105 105) u125 125),Z3805,(R u70 Z1095 70)⟩⟩,⟨⟨Z190,Z1481,Z2683,(R Z4000 u48 48)⟩,⟨Z575,Z1794,(R Z2910 u128 128),Z4078⟩,⟨Z907,(R u57 Z2067 57),Z3574,(R (R Z4166 u60 60) u63 63)⟩,⟨(R u71 Z1156 71),Z2368,Z3875,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z309 71),Z1546,(R Z2750 u125 125),Z4021⟩,⟨(R u70 Z661 70),Z1851,(R u64 (R u62 Z3172 62) 64),Z4108⟩,⟨Z976,(R (R Z2193 u44 44) u59 59),Z3665,Z976⟩,⟨Z1269,Z2416,Z3920,Z1269⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1380 32),(R u57 Z2499 57),Z3956⟩,⟨Z427,(R u65 Z1679 65),Z2806,(R Z4044 u56 56)⟩,⟨(R u71 Z730 71),(R u70 Z1941 70),Z3341,(R Z4131 u63 63)⟩,⟨Z1048,Z2266,Z3778,Z1048⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1422 u96 96),Z2647,Z3980⟩,⟨Z510,Z1752,Z2847,Z4063⟩,⟨Z858,(R u71 Z2003 71),Z3509,(R Z4149 u56 56)⟩,⟨(R u70 Z1102 70),(R (R Z2328 u105 105) u125 125),Z3833,(R u70 Z1102 70)⟩⟩,⟨⟨(R u70 Z273 70),Z1487,Z2690,Z4004⟩,⟨Z580,Z1799,(R u57 Z2928 57),(R Z4082 u48 48)⟩,⟨Z928,(R u57 Z2081 57),Z3579,Z928⟩,⟨Z1196,(R Z2381 u126 126),Z3896,Z1196⟩⟩,⟨⟨(R u71 Z313 71),Z1575,(R u62 Z2758 62),Z4025⟩,⟨(R u70 Z670 70),Z1869,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4113⟩,⟨Z1000,(R (R Z2217 u105 105) u123 123),Z3710,Z1000⟩,⟨(R Z1294 u58 58),Z2422,Z3926,(R Z1294 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u32 Z1387 32),(R Z2565 u58 58),(R Z3963 u48 48)⟩,⟨Z440,Z1701,Z2834,Z4049⟩,⟨Z769,(R u70 Z1950 70),Z3375,Z4135⟩,⟨Z1057,Z2276,Z3784,Z1057⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1453 u61 61),Z2663,Z3986⟩,⟨Z522,Z1774,Z2856,Z4068⟩,⟨Z868,Z2038,Z3531,(R Z4154 u56 56)⟩,⟨(R u71 Z1142 71),(R u62 Z2339 62),Z3840,(R u71 Z1142 71)⟩⟩,⟨⟨(R u70 Z278 70),(R u62 (R u32 Z1497 32) 62),Z2697,(R Z4010 u60 60)⟩,⟨(R Z602 u5 5),(R Z1825 u44 44),(R u122 (R u121 Z2976 121) 122),(R Z4086 u56 56)⟩,⟨Z935,(R (R Z2140 u44 44) u58 58),Z3596,Z935⟩,⟨(R u57 Z1220 57),(R (R Z2406 u48 48) u63 63),Z3904,(R u57 Z1220 57)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1581 u96 96),(R u62 Z2762 62),(R Z4029 u60 60)⟩,⟨(R u70 Z679 70),Z1886,(R (R Z3263 u123 123) u125 125),Z4117⟩,⟨Z1004,(R (R Z2222 u105 105) u123 123),Z3718,Z1004⟩,⟨(R Z1345 u59 59),Z2430,Z3930,(R Z1345 u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1405,(R Z2615 u59 59),Z3967⟩,⟨Z481,Z1710,Z2838,Z4054⟩,⟨(R u1 Z798 1),(R u7 Z1978 7),Z3390,(R Z4140 u48 48)⟩,⟨(R u6 Z1076 6),(R Z2297 u61 61),Z3791,(R u6 Z1076 6)⟩⟩,⟨⟨Z162,(R (R Z1477 u89 89) u125 125),Z2679,Z3995⟩,⟨(R Z552 u44 44),Z1783,(R Z2906 u128 128),Z4072⟩,⟨Z897,Z2048,Z3568,(R Z4159 u60 60)⟩,⟨(R u71 Z1150 71),Z2359,Z3866,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z301 71),(R u32 Z1535 32),(R Z2722 u61 61),Z4016⟩,⟨Z622,Z1842,(R (R u122 Z2998 122) u126 126),Z4103⟩,⟨Z947,(R u122 Z2160 122),Z3652,Z947⟩,⟨(R u57 Z1231 57),Z2412,Z3912,(R u57 Z1231 57)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u32 Z1595 32),Z2782,Z4036⟩,⟨(R u71 Z714 71),(R Z1900 u69 69),Z3320,(R Z4122 u63 63)⟩,⟨(R Z1027 u5 5),Z2255,Z3724,(R Z1027 u5 5)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z2484 u128 128),(R Z3937 u63 63),(R (R Z1370 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 Z1376 32),(R u57 Z2493 57),Z3948⟩,⟨(R (R Z417 u89 89) u105 105),Z1661,(R Z2801 u126 126),Z4041⟩,⟨(R u71 Z726 71),(R u6 Z1924 6),Z3335,Z4127⟩,⟨Z1041,Z2261,Z3763,Z1041⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1416,(R Z2643 u113 113),(R Z3974 u60 60)⟩,⟨Z504,Z1746,Z2844,(R Z4059 u56 56)⟩,⟨Z845,(R u71 Z1997 71),Z3491,(R (R Z4146 u48 48) u63 63)⟩,⟨(R u70 Z1097 70),(R Z2324 u105 105),Z3806,(R u70 Z1097 70)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u32 Z1482 32),Z2684,Z4001⟩,⟨Z577,Z1795,(R Z2911 u128 128),Z4079⟩,⟨Z913,(R u57 Z2070 57),Z3575,Z913⟩,⟨Z1163,Z2377,Z3876,Z1163⟩⟩,⟨⟨(R u71 Z310 71),Z1571,(R (R Z2751 u113 113) u125 125),Z4022⟩,⟨(R u70 Z664 70),Z1852,(R u64 (R u62 Z3174 62) 64),(R Z4109 u56 56)⟩,⟨Z977,(R (R Z2194 u44 44) u59 59),Z3696,Z977⟩,⟨(R Z1291 u58 58),Z2418,Z3922,(R Z1291 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1381 32),Z2541,Z3958⟩,⟨Z431,(R (R Z1687 u105 105) u113 113),Z2818,(R Z4045 u60 60)⟩,⟨(R u71 Z732 71),(R u70 Z1946 70),Z3353,(R Z4132 u48 48)⟩,⟨(R Z1051 u69 69),Z2267,Z3780,(R Z1051 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1428,Z2650,Z3981⟩,⟨Z516,Z1754,Z2849,Z4065⟩,⟨Z860,(R u71 Z2004 71),Z3512,(R Z4150 u60 60)⟩,⟨(R u70 Z1103 70),Z2329,Z3835,(R u70 Z1103 70)⟩⟩,⟨⟨(R u70 Z274 70),(R u62 Z1488 62),Z2691,Z4005⟩,⟨Z590,(R Z1820 u44 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4083⟩,⟨Z929,(R u57 Z2083 57),Z3589,Z929⟩,⟨Z1202,Z2382,Z3897,Z1202⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1576,Z2759,Z4026⟩,⟨(R u70 Z674 70),(R Z1875 u5 5),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4114⟩,⟨Z1001,(R (R Z2219 u105 105) u123 123),Z3712,Z1001⟩,⟨(R Z1295 u58 58),Z2424,Z3927,(R Z1295 u58 58)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1389,(R Z2567 u58 58),(R Z3964 u48 48)⟩,⟨Z451,Z1704,Z2835,Z4051⟩,⟨Z772,(R u70 Z1951 70),Z3382,(R Z4136 u56 56)⟩,⟨(R u6 Z1060 6),Z2285,Z3786,(R u6 Z1060 6)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1457,Z2674,Z3991⟩,⟨Z526,Z1777,Z2858,(R Z4069 u48 48)⟩,⟨Z882,Z2042,Z3563,(R Z4155 u60 60)⟩,⟨(R u71 Z1144 71),(R u62 Z2346 62),Z3841,(R u71 Z1144 71)⟩⟩,⟨⟨(R u70 Z279 70),(R u62 Z1500 62),Z2700,(R Z4013 u63 63)⟩,⟨Z610,Z1833,(R u122 (R u121 Z2980 121) 122),(R Z4087 u60 60)⟩,⟨Z937,(R (R Z2141 u44 44) u58 58),Z3615,Z937⟩,⟨(R u57 Z1223 57),Z2409,Z3906,(R u57 Z1223 57)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1585 u96 96),(R u62 Z2770 62),(R Z4031 u63 63)⟩,⟨(R u7 Z695 7),Z1889,Z3317,Z4118⟩,⟨Z1013,Z2250,Z3719,Z1013⟩,⟨(R Z1346 u59 59),Z2433,(R Z3932 u56 56),(R Z1346 u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1409,(R Z2616 u59 59),Z3968⟩,⟨Z484,Z1721,Z2839,(R Z4055 u48 48)⟩,⟨(R u1 Z800 1),(R u71 Z1988 71),Z3437,(R Z4141 u48 48)⟩,⟨Z1079,(R Z2299 u61 61),Z3792,Z1079⟩⟩,⟨⟨Z187,(R Z1478 u125 125),Z2680,Z3996⟩,⟨Z561,Z1784,(R Z2907 u128 128),(R Z4073 u56 56)⟩,⟨Z898,Z2051,Z3569,(R Z4161 u63 63)⟩,⟨(R u71 Z1152 71),Z2360,Z3868,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z302 71),(R u32 Z1537 32),(R Z2725 u61 61),Z4017⟩,⟨Z625,Z1846,(R u122 Z3092 122),(R Z4105 u48 48)⟩,⟨Z951,(R Z2165 u105 105),Z3653,Z951⟩,⟨(R u57 Z1232 57),Z2413,Z3916,(R u57 Z1232 57)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u64 (R u32 Z1596 32) 64),Z2783,Z4037⟩,⟨(R u71 Z717 71),(R Z1901 u69 69),Z3321,Z4123⟩,⟨Z1032,Z2256,Z3733,Z1032⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z2485 u128 128),(R Z3938 u63 63),(R (R Z1371 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1377,(R u57 Z2496 57),Z3950⟩,⟨Z421,(R u65 Z1670 65),(R Z2804 u126 126),Z4042⟩,⟨(R u71 Z727 71),(R u70 Z1938 70),Z3337,(R Z4128 u56 56)⟩,⟨Z1043,Z2262,Z3775,Z1043⟩⟩,⟨⟨Z88,Z1417,(R (R Z2644 u113 113) u123 123),(R Z3977 u63 63)⟩,⟨Z506,Z1748,Z2845,(R Z4060 u60 60)⟩,⟨Z849,(R u71 Z2000 71),Z3493,Z4147⟩,⟨(R u70 Z1099 70),(R (R Z2325 u105 105) u125 125),Z3823,(R u70 Z1099 70)⟩⟩,⟨⟨(R u70 Z271 70),(R u32 Z1483 32),Z2685,Z4002⟩,⟨Z578,Z1797,(R u57 Z2926 57),Z4080⟩,⟨Z916,(R u57 Z2076 57),Z3577,Z916⟩,⟨(R u32 Z1168 32),(R Z2379 u126 126),Z3877,(R u32 Z1168 32)⟩⟩,⟨⟨(R u71 Z311 71),Z1572,(R (R Z2752 u113 113) u125 125),Z4023⟩,⟨(R u70 Z667 70),Z1860,(R u62 (R (R Z3183 u58 58) u61 61) 62),(R Z4110 u60 60)⟩,⟨Z988,Z2201,Z3707,Z988⟩,⟨(R Z1292 u58 58),Z2420,(R Z3924 u48 48),(R Z1292 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1383,(R Z2562 u58 58),Z3960⟩,⟨Z433,Z1693,Z2819,(R Z4047 u63 63)⟩,⟨Z739,(R u70 Z1947 70),Z3372,Z4133⟩,⟨(R Z1053 u69 69),Z2268,Z3782,(R Z1053 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1450 u61 61),Z2651,Z3983⟩,⟨Z519,Z1760,Z2850,Z4066⟩,⟨Z863,Z2011,Z3515,(R Z4152 u63 63)⟩,⟨Z1105,(R u62 Z2335 62),Z3837,Z1105⟩⟩,⟨⟨(R u70 Z275 70),(R u62 (R u32 Z1494 32) 62),Z2692,(R Z4008 u56 56)⟩,⟨Z596,(R Z1823 u44 44),(R u122 (R u121 Z2974 121) 122),Z4084⟩,⟨Z931,Z2117,Z3591,Z931⟩,⟨(R Z1210 u96 96),Z2393,Z3898,(R Z1210 u96 96)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1578,Z2760,Z4027⟩,⟨(R u70 Z676 70),Z1880,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4115 u48 48)⟩,⟨Z1002,(R (R Z2220 u105 105) u123 123),Z3713,Z1002⟩,⟨Z1322,Z2425,Z3928,Z1322⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1392 32),Z2594,Z3965⟩,⟨Z472,Z1705,Z2836,Z4052⟩,⟨Z778,Z1958,Z3384,(R Z4137 u60 60)⟩,⟨(R u6 Z1063 6),Z2287,Z3787,(R u6 Z1063 6)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1468,Z2675,Z3992⟩,⟨Z527,Z1778,Z2888,Z4070⟩,⟨Z895,Z2043,Z3564,(R Z4157 u63 63)⟩,⟨(R u71 Z1146 71),Z2356,Z3854,(R u71 Z1146 71)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z1533 u96 96) u126 126),Z2716,(R Z4014 u63 63)⟩,⟨Z616,Z1837,(R u122 (R u121 Z2981 121) 122),(R Z4089 u63 63)⟩,⟨Z939,(R (R Z2143 u44 44) u58 58),Z3620,Z939⟩,⟨(R u57 Z1226 57),Z2410,Z3908,(R u57 Z1226 57)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u64 (R u32 Z1591 32) 64),(R u62 Z2771 62),Z4032⟩,⟨(R u7 Z697 7),Z1892,Z3318,(R Z4119 u56 56)⟩,⟨Z1019,Z2252,Z3721,Z1019⟩,⟨(R Z1347 u59 59),Z2434,(R Z3933 u60 60),(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1410,(R Z2618 u59 59),Z3970⟩,⟨Z490,Z1730,Z2840,Z4056⟩,⟨(R u1 Z811 1),(R u71 Z1991 71),Z3439,(R Z4142 u48 48)⟩,⟨(R u70 Z1086 70),Z2306,Z3801,(R u70 Z1086 70)⟩⟩,⟨⟨Z188,(R (R Z1479 u89 89) u125 125),Z2681,Z3998⟩,⟨Z567,Z1786,Z2908,(R Z4074 u60 60)⟩,⟨Z902,Z2054,Z3570,(R (R Z4162 u56 56) u60 60)⟩,⟨(R u71 Z1153 71),Z2362,Z3873,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z303 71),(R u32 Z1539 32),(R (R Z2747 u113 113) u125 125),Z4018⟩,⟨(R Z627 u69 69),Z1849,(R u122 Z3094 122),Z4106⟩,⟨Z973,Z2170,Z3656,Z973⟩,⟨(R u57 Z1234 57),Z2414,Z3918,(R u57 Z1234 57)⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1608 32),Z2791,Z4038⟩,⟨(R u71 Z720 71),(R u6 Z1915 6),Z3328,(R Z4124 u48 48)⟩,⟨Z1035,Z2257,Z3735,Z1035⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z2486 u128 128),Z3942,(R (R Z1372 u89 89) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
