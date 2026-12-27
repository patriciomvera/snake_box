import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 15436824678) (lf 1351717) (lf 1351717)) (lf 34088887386144) (lf 53332690001999)) (node (node (lf 1302663) (lf 3178833) (lf 1302663) (lf 1302663)) (lf 1400875) (lf 127008023109831) (lf 6913024067)) (node (node (lf 84023517438318590189256710) (lf 14228185172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 91882494582086001678942224) (lf 6375989319) (lf 1071985919098699946)) (node (node (lf 10805813403) (lf 102265856147496) (lf 10805813403) (lf 10805813403)) (lf 279256166205636634) (lf 47834259308566) (lf 8855513644349823500462))) (node (node (node (lf 303109) (lf 3162383) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 128658296356966) (lf 125906229436579) (lf 125906229436579)) (lf 15235342531) (lf 140202833862863)) (node (node (lf 1204243) (lf 1106053) (lf 1204243) (lf 1204243)) (lf 1053937981860438178) (lf 119310502125765) (lf 59380406698020)) (node (node (lf 17593863946248) (lf 2031751) (lf 17593863946248) (lf 17593863946248)) (lf 3959840803) (lf 53331750412361) (lf 132507057873101)) (node (node (lf 6375596055) (lf 14631206964) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 123709622509721) (lf 141303419347153))) (node (node (node (lf 40134926082057) (lf 3178785) (lf 40134926082057) (lf 40134926082057)) (lf 6912532515) (lf 117111478853827) (lf 53332690051153)) (node (node (lf 29138736029715) (lf 14362001413) (lf 29138736029715) (lf 29138736029715)) (lf 15906218149) (lf 113813212455107) (lf 60480052543558)) (node (node (lf 7969714099905612644488) (lf 14362484822) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973740197) (lf 8855446076609906966672) (lf 69826572574823)) (node (node (lf 53328528793625) (lf 131953878499386) (lf 53328528793625) (lf 53328528793625)) (lf 4094074925) (lf 9150593986187843141784) (lf 17181909176))) (node (node (node (lf 1679505) (lf 3309867) (lf 1679505) (lf 1679505)) (lf 26391030824968) (lf 47834058006599) (lf 123709890961569)) (node (node (lf 117110136283283) (lf 17046683653) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 13758980293) (lf 495455339820105802)) (node (node (lf 120407194820755) (lf 17046839422) (lf 120407194820755) (lf 120407194820755)) (lf 4161159206) (lf 121510599237829) (lf 132507192090831)) (node (node (lf 2885984291) (lf 125358553464916) (lf 2885984291) (lf 2885984291)) (lf 8523341871) (lf 6510321693) (lf 140754603065566)))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 17047437438) (lf 55528894275619) (lf 55528894275619)) (lf 4161142816) (lf 69825498701855)) (node (node (lf 1695903) (lf 3342675) (lf 1695903) (lf 1695903)) (lf 10994520702001000833058) (lf 8486466157489772093574) (lf 15504023779)) (node (node (lf 118208171532435) (lf 1785991) (lf 118208171532435) (lf 118208171532435)) (lf 132503030833321) (lf 14027448519) (lf 7315742821)) (node (node (lf 10805813397) (lf 14631108648) (lf 10805813397) (lf 10805813397)) (lf 105016045559987) (lf 122609976533143) (lf 1974385))) (node (node (node (lf 1351813) (lf 3293455) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 131957099724906) (lf 125906229502117) (lf 125906229502117)) (lf 42336097181763) (lf 122610245099679)) (node (node (lf 5570207763) (lf 10200743941) (lf 5570207763) (lf 5570207763)) (lf 3288703013) (lf 119310502125705) (lf 130307497681093)) (node (node (lf 101715631349911) (lf 10201735192) (lf 101715631349911) (lf 101715631349911)) (lf 12148170899) (lf 62128917192781) (lf 132507057823949)) (node (node (lf 12819112095) (lf 128654940913716) (lf 12819112095) (lf 12819112095)) (lf 4094124085) (lf 123709622493385) (lf 1085498367919390896))) (node (node (node (lf 110512261243017) (lf 3178789) (lf 110512261243017) (lf 110512261243017)) (lf 127004935774371) (lf 125908377182403) (lf 436900847076114464)) (node (node (lf 29139004497941) (lf 15033171973) (lf 29139004497941) (lf 29139004497941)) (lf 3288719403) (lf 129207314784459) (lf 495452590436827174)) (node (node (lf 7969822190145161560200) (lf 15033573472) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 99517816152213) (lf 5704933443) (lf 69826572574767)) (node (node (lf 6509830173) (lf 117661166649416) (lf 6509830173) (lf 6509830173)) (lf 103916332548268) (lf 121510733373595) (lf 7315628093))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (lf 101716705222823) (lf 98530627489893313900199942) (lf 9445746397716005191888)) (node (node (lf 117110136348821) (lf 1187975) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 14832771277) (lf 131407546245323)) (node (node (lf 981871590655615122) (lf 109961363914776) (lf 981871590655615122) (lf 981871590655615122)) (lf 34088216215574) (lf 120960776315076) (lf 132507192058031)) (node (node (lf 6644097059) (lf 16644735060) (lf 6644097059) (lf 6644097059)) (lf 8523341883) (lf 123709890977997) (lf 140203706269886)))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 131956428636256) (lf 55528894341157) (lf 55528894341157)) (lf 5033730115) (lf 12913288357932668928030)) (node (node (lf 139273) (lf 3342687) (lf 139273) (lf 139273)) (lf 102815948431523) (lf 44535120453641) (lf 15772475619)) (node (node (lf 963857191810515078) (lf 15301927012) (lf 963857191810515078) (lf 963857191810515078)) (lf 1466419) (lf 14966972619) (lf 7315742765)) (node (node (lf 14832607389) (lf 128654135607336) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 118761685827734) (lf 62129789599792))) (node (node (node (lf 188423) (lf 3227925) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 139654083887216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55530505150531) (lf 140202699579551)) (node (node (lf 10134659219) (lf 12080021509) (lf 10134659219) (lf 10134659219)) (lf 11879686315) (lf 972891882211819716) (lf 129757741858980)) (node (node (lf 88520954912905) (lf 12080783412) (lf 88520954912905) (lf 88520954912905)) (lf 1482805) (lf 123709085573321) (lf 1080994218401956012)) (node (node (lf 14966579355) (lf 109963645616186) (lf 14966579355) (lf 14966579355)) (lf 4094124085) (lf 119311307448473) (lf 811091))) (node (node (node (lf 237585) (lf 3162407) (lf 237585) (lf 237585)) (lf 1035923583082487942) (lf 125908377247941) (lf 141302345490653)) (node (node (lf 83417800140907063963435012) (lf 15435874309) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228243499) (lf 981897982156300482) (lf 130857387704518)) (node (node (lf 1270046982769180699) (lf 15436226662) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 103915996881045) (lf 12470386349580669698066) (lf 69826438324303)) (node (node (lf 123705863954585) (lf 126457259802696) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 999920078253801626) (lf 8523726910))) (node (node (node (lf 253969) (lf 3342661) (lf 253969) (lf 253969)) (lf 101716168319113) (lf 118210990497987) (lf 9445746397715736690848)) (node (node (lf 7822230220957683957892) (lf 11275395112) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1450033) (lf 15906611405) (lf 131407411962059)) (node (node (lf 4093878299) (lf 123155503644696) (lf 4093878299) (lf 4093878299)) (lf 136901614182553) (lf 120960574849172) (lf 131407411994831)) (node (node (lf 12013838499) (lf 125358687682646) (lf 12013838499) (lf 12013838499)) (lf 8523341855) (lf 123709890928845) (lf 141303956250849)))) (node (node (node (node (lf 873787397950718084) (lf 3244301) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 128658162139236) (lf 99517145063587) (lf 99517145063587)) (lf 13356277955) (lf 123710025195679)) (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (lf 129204361715875) (lf 40136872591368) (lf 15772442787)) (node (node (lf 18143619768329) (lf 15704580202) (lf 18143619768329) (lf 18143619768329)) (lf 3557187603) (lf 16040845519) (lf 7584194605)) (node (node (lf 4228128799) (lf 102266661453876) (lf 4228128799) (lf 4228128799)) (lf 102816351084699) (lf 136903762043093) (lf 132507192107185))) (node (node (node (lf 1237127) (lf 3162395) (lf 1237127) (lf 1237127)) (lf 3154452519) (lf 55531042054213) (lf 9371954918371161129118)) (node (node (lf 12013723795) (lf 13422362629) (lf 12013723795) (lf 12013723795)) (lf 11879686309) (lf 972891882211819656) (lf 1892455)) (node (node (lf 119309428007061) (lf 13422960712) (lf 119309428007061) (lf 119309428007061)) (lf 29140413874196) (lf 132506252353741) (lf 62129856929895)) (node (node (lf 8191210140627843104918) (lf 123157785346106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074909) (lf 136904298930329) (lf 1859763))) (node (node (node (lf 630829) (lf 3162411) (lf 630829) (lf 630829)) (lf 26940786663433) (lf 8412670172895966150788) (lf 141302345490641)) (node (node (lf 99516071190675) (lf 16107044869) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 5436448837) (lf 1071983720075411622)) (node (node (lf 102814874558611) (lf 16107315312) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 50583239802948) (lf 110620845065368920025317422)) (node (node (lf 1008894837821472912) (lf 139651399532616) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8523341883) (lf 53332555767885) (lf 141304358887647))) (node (node (node (lf 9961593105864873607174) (lf 3195211) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 792726454291169416) (lf 127008023060679) (lf 7181475939)) (node (node (lf 2080579607) (lf 12483354682) (lf 2080579607) (lf 2080579607)) (lf 3288703017) (lf 5436465223) (lf 1071986469458690250)) (node (node (lf 4093878293) (lf 131951596797976) (lf 4093878293) (lf 4093878293)) (lf 136351858360472) (lf 52232641470487) (lf 140203773452495)) (node (node (lf 15235080355) (lf 16644751446) (lf 15235080355) (lf 15235080355)) (lf 139650796044462) (lf 1008927827197264028) (lf 141303889133792))))) (node (node (node (node (node (lf 548883) (lf 3227907) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 15705260138) (lf 29139809902627) (lf 29139809902627)) (lf 4161241136) (lf 69825498701911)) (node (node (lf 1433735) (lf 3211601) (lf 1433735) (lf 1433735)) (lf 58827026571307) (lf 7896134315035445444742) (lf 6913024035)) (node (node (lf 87421443301523) (lf 14362001415) (lf 87421443301523) (lf 87421443301523)) (lf 97318524526761) (lf 7449731143) (lf 1941613)) (node (node (lf 10537361557) (lf 109962437656616) (lf 10537361557) (lf 10537361557)) (lf 279256166205571098) (lf 51682885550102) (lf 9372026984762365821102))) (node (node (node (lf 565253) (lf 3211535) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 131956831289446) (lf 99517413531813) (lf 99517413531813)) (lf 15235375299) (lf 140202833862815)) (node (node (lf 1543675923) (lf 1187845) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 110514274869385) (lf 55531914428452)) (node (node (lf 17593863929864) (lf 17046683655) (lf 17593863929864) (lf 17593863929864)) (lf 3959840787) (lf 62128917192783) (lf 132507057873069)) (node (node (lf 6375858207) (lf 123157382692916) (lf 6375858207) (lf 6375858207)) (lf 846779546229620890) (lf 136903762043081) (lf 141303419347121))) (node (node (node (lf 79790579942186610048679940) (lf 3211553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 6912598055) (lf 125907571876035) (lf 53332689952801)) (node (node (lf 46730922074131) (lf 14362386518) (lf 46730922074131) (lf 46730922074131)) (lf 15906349229) (lf 120410416455883) (lf 60480052543526)) (node (node (lf 7969822190145161576596) (lf 1785873) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973740181) (lf 8855446076609906933904) (lf 62129856897103)) (node (node (lf 6509830175) (lf 16644522042) (lf 6509830175) (lf 6509830175)) (lf 4094074909) (lf 9150593986187708924056) (lf 140754200232120))) (node (node (node (lf 1286277) (lf 3178801) (lf 1286277) (lf 1286277)) (lf 97318121824421) (lf 56630687899719) (lf 141302345474257)) (node (node (lf 99516339658901) (lf 17046741118) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 14832738507) (lf 495455339820105770)) (node (node (lf 120409073901723) (lf 92369177608216) (lf 120409073901723) (lf 120409073901723)) (lf 4161159190) (lf 121510599237781) (lf 132507192090799)) (node (node (lf 6644080675) (lf 126458065109076) (lf 6644080675) (lf 6644080675)) (lf 8523341855) (lf 6241820749) (lf 140754603065534)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 125359358771296) (lf 29140078370853) (lf 29140078370853)) (lf 4026925088) (lf 69825364418639)) (node (node (lf 1695919) (lf 3211615) (lf 1695919) (lf 1695919)) (lf 10994736874783114616866) (lf 8486466157489704943750) (lf 15772459235)) (node (node (lf 711652314142883974) (lf 15033171975) (lf 711652314142883974) (lf 711652314142883974)) (lf 797232803100295312) (lf 14966989007) (lf 59930565189709)) (node (node (lf 14832378013) (lf 123156577386536) (lf 14832378013) (lf 14832378013)) (lf 105016045559979) (lf 122060287959238) (lf 62129789829200))) (node (node (node (lf 1613957) (lf 3326223) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 16644915306) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734143692867) (lf 140202699612367)) (node (node (lf 1812127763) (lf 10201636888) (lf 1812127763) (lf 1812127763)) (lf 4094042157) (lf 119311039013061) (lf 125909316706469)) (node (node (lf 101715094462601) (lf 11274616849) (lf 101715094462601) (lf 101715094462601)) (lf 12550824099) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 14966595743) (lf 131953475846196) (lf 14966595743) (lf 14966595743)) (lf 499771) (lf 136904298930389) (lf 9445818464107209818288))) (node (node (node (lf 6198790635083801870468) (lf 3195173) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005338443943) (lf 117111747322053) (lf 53332622835744)) (node (node (lf 46731190542357) (lf 15033475168) (lf 46731190542357) (lf 46731190542357)) (lf 3288719399) (lf 120410416439491) (lf 131407143526599)) (node (node (lf 1269787) (lf 15301640209) (lf 1269787) (lf 1269787)) (lf 103916265447589) (lf 5704933395) (lf 69826438324327)) (node (node (lf 6509830169) (lf 14631370824) (lf 6509830169) (lf 6509830169)) (lf 103916332548252) (lf 122610245001371) (lf 2089087))) (node (node (node (lf 1679517) (lf 3178821) (lf 1679517) (lf 1679517)) (lf 101716168335497) (lf 98531217785703672605851654) (lf 8302034753247350751392)) (node (node (lf 6641530511650192507012) (lf 10200743943) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 15906513101) (lf 131407546245291)) (node (node (lf 1286173) (lf 116558433779736) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 990910679573102740) (lf 140203907735759)) (node (node (lf 6644129827) (lf 139652204838996) (lf 6644129827) (lf 6644129827)) (lf 69823216705583) (lf 123709890977949) (lf 141304358969585)))) (node (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 16644833376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5570601027) (lf 123710025195735)) (node (node (lf 270353) (lf 3285391) (lf 270353) (lf 270353)) (lf 129204227498147) (lf 44535120437257) (lf 15504007363)) (node (node (lf 1253401) (lf 15435874311) (lf 1253401) (lf 1253401)) (lf 434227) (lf 16040714443) (lf 7584194661)) (node (node (lf 8117414157133615939732) (lf 131952670539816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276715) (lf 122060220711062) (lf 62129655382064))) (node (node (node (lf 319495) (lf 3277077) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 17047683198) (lf 1368103) (lf 1368103)) (lf 55531042021443) (lf 9371954918371161194702)) (node (node (lf 10403094675) (lf 12080685108) (lf 10403094675) (lf 10403094675)) (lf 11611234469) (lf 7969930299079227113608) (lf 125909249589412)) (node (node (lf 119307817394325) (lf 12482723857) (lf 119307817394325) (lf 119307817394325)) (lf 29140480991253) (lf 132505178595529) (lf 1067481769849749676)) (node (node (lf 12819095703) (lf 116560715481146) (lf 12819095703) (lf 12819095703)) (lf 4094124077) (lf 136903762026649) (lf 811059))) (node (node (node (lf 368657) (lf 3211559) (lf 368657) (lf 368657)) (lf 1035923583015338118) (lf 7822338331541218279556) (lf 123710025179345)) (node (node (lf 83418980732527781374738436) (lf 15436128358) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449468971) (lf 1053955576194228418) (lf 130857387704486)) (node (node (lf 1270046982769172498) (lf 15704342545) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 846777897163571364) (lf 1744981) (lf 69826438324271)) (node (node (lf 123705863938201) (lf 128656283091016) (lf 123705863938201) (lf 123705863938201)) (lf 516155) (lf 120960977551514) (lf 8523595838))) (node (node (node (lf 385041) (lf 3162439) (lf 385041) (lf 385041)) (lf 101716705222793) (lf 127007083520195) (lf 9445746396616225063072)) (node (node (lf 7822230220957885309060) (lf 12080021511) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3288719401) (lf 8707854109071898132676) (lf 131407411962027)) (node (node (lf 2214830101) (lf 125354526933016) (lf 2214830101) (lf 2214830101)) (lf 101716906541208) (lf 990910679573102740) (lf 131407411994799)) (node (node (lf 15235063971) (lf 126458199326806) (lf 15235063971) (lf 15235063971)) (lf 140200551866543) (lf 123709890928797) (lf 141304291852528)))) (node (node (node (node (lf 1089541) (lf 3260685) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 131956697071716) (lf 125905424130211) (lf 125905424130211)) (lf 13624713411) (lf 123710025162959)) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (lf 129205167055019) (lf 43985364631560) (lf 8634112179769926238370)) (node (node (lf 18143619751945) (lf 16107044871) (lf 18143619751945) (lf 18143619751945)) (lf 483379) (lf 8781650092566125297862) (lf 7315693645)) (node (node (lf 6375612447) (lf 109963242962996) (lf 6375612447) (lf 6375612447)) (lf 7010609527555859234970) (lf 119311441764505) (lf 141303419363537))) (node (node (node (lf 1368199) (lf 3195163) (lf 1368199) (lf 1368199)) (lf 56628003282983) (lf 55531042086981) (lf 9371954918370892693662)) (node (node (lf 12013756563) (lf 13422862408) (lf 12013756563) (lf 12013756563)) (lf 12685025453) (lf 972891882211803272) (lf 61029808365639)) (node (node (lf 101715631349897) (lf 14227767313) (lf 101715631349897) (lf 101715631349897)) (lf 270245118056103956) (lf 132506252353737) (lf 69826572574827)) (node (node (lf 1318945) (lf 125356808634426) (lf 1318945) (lf 1318945)) (lf 499765) (lf 136903761928345) (lf 1851570))) (node (node (node (lf 9887797121271134814212) (lf 3195179) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 26940786647049) (lf 8412670172896167501956) (lf 141302345490593)) (node (node (lf 117108257235091) (lf 16107217008) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 6241787981) (lf 1925227)) (node (node (lf 120407060603027) (lf 2031633) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 50583239802900) (lf 110621361578709332567638062)) (node (node (lf 1008894837687255184) (lf 117661971955796) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 516143) (lf 6510321749) (lf 141304358887615))) (node (node (node (lf 1302673) (lf 3244363) (lf 1302673) (lf 1302673)) (lf 828755251310133384) (lf 118211393151171) (lf 6778806339)) (node (node (lf 5838675991) (lf 13422362631) (lf 5838675991) (lf 5838675991)) (lf 62125695672361) (lf 6376005711) (lf 1071986469458690218)) (node (node (lf 6241361941) (lf 16644243480) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 47834326425623) (lf 140203773452463)) (node (node (lf 12013887651) (lf 139652339056726) (lf 12013887651) (lf 12013887651)) (lf 139650796044446) (lf 995415378645057692) (lf 3162371))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260675) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 16107913328) (lf 55528088969251) (lf 55528088969251)) (lf 4161241120) (lf 53332690001951)) (node (node (lf 1695879) (lf 3342673) (lf 1695879) (lf 1695879)) (lf 58827831894059) (lf 8486430125394151096454) (lf 7181459523)) (node (node (lf 118207768879251) (lf 14362402902) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849709) (lf 7449862223) (lf 62129722712165)) (node (node (lf 12684861595) (lf 116559507521576) (lf 12684861595) (lf 12684861595)) (lf 270248416591036442) (lf 122610110881991) (lf 9372026984762097385646))) (node (node (node (lf 1122437) (lf 3244303) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 16644882534) (lf 125905692598437) (lf 125905692598437)) (lf 1017924579749298371) (lf 122610245099727)) (node (node (lf 1812111379) (lf 1089553) (lf 1812111379) (lf 1812111379)) (lf 3288703019) (lf 119311039013063) (lf 486444291670442020)) (node (node (lf 84122774184073) (lf 17046757502) (lf 84122774184073) (lf 84122774184073)) (lf 12550840499) (lf 53331750395977) (lf 130307900350669)) (node (node (lf 10805829787) (lf 125356405981236) (lf 10805829787) (lf 10805829787)) (lf 855786745484361882) (lf 119311441666201) (lf 1153054011731837136))) (node (node (node (lf 79791760533807327459983364) (lf 3277089) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 88859811084653856798556166) (lf 117111747289283) (lf 53332622934096)) (node (node (lf 46731190509587) (lf 1785861) (lf 46731190509587) (lf 46731190509587)) (lf 8707709976289488486564) (lf 120410282221763) (lf 56631426072614)) (node (node (lf 7969822186296669536392) (lf 1786001) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996995749) (lf 8855446076609772716176) (lf 62129856897071)) (node (node (lf 2214830105) (lf 139650460008506) (lf 2214830105) (lf 2214830105)) (lf 103916399665325) (lf 122610379350219) (lf 16711876792))) (node (node (node (lf 1417349) (lf 3211569) (lf 1417349) (lf 1417349)) (lf 101716168335525) (lf 56630687883331) (lf 141302345474209)) (node (node (lf 117108525703317) (lf 1187847) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 15906480331) (lf 486447590205374506)) (node (node (lf 120409073868947) (lf 98966247473176) (lf 120409073868947) (lf 120409073868947)) (lf 3355754518) (lf 119311307415701) (lf 140203907735783)) (node (node (lf 2886000675) (lf 128657088397396) (lf 2886000675) (lf 2886000675)) (lf 4228341807) (lf 6241820701) (lf 140754602934462)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 126458870415456) (lf 55528357437477) (lf 55528357437477)) (lf 1597507) (lf 69825364418591)) (node (node (lf 927837191354318982) (lf 3277151) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082665643) (lf 1646665) (lf 15369789635)) (node (node (lf 963853893275631750) (lf 15033491552) (lf 963853893275631750) (lf 963853893275631750)) (lf 1080961229026328720) (lf 16040730831) (lf 59930565189677)) (node (node (lf 12684861589) (lf 125355600674856) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 999917878962077846) (lf 62129789829168))) (node (node (node (lf 1105927) (lf 3178773) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 139653681234026) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530236715075) (lf 140202699612319)) (node (node (lf 5570224147) (lf 11274616837) (lf 5570224147) (lf 5570224147)) (lf 7315267629) (lf 114912455598217) (lf 130307497435301)) (node (node (lf 119307280507017) (lf 11275477032) (lf 119307280507017) (lf 119307280507017)) (lf 12550824083) (lf 101553310987325458780586000) (lf 1080994218402152652)) (node (node (lf 10671579287) (lf 16644472884) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 123709622493337) (lf 1153054011731607728))) (node (node (node (lf 7379382255801213173892) (lf 3309861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005338427555) (lf 125907840344261) (lf 53332488618016)) (node (node (lf 46732801155093) (lf 15301640197) (lf 46732801155093) (lf 46732801155093)) (lf 4228259887) (lf 129207314800843) (lf 127008828350631)) (node (node (lf 32437539397651) (lf 15302008932) (lf 32437539397651) (lf 32437539397651)) (lf 103916265447573) (lf 5839151171) (lf 61030076833871)) (node (node (lf 87046200935750735069642768) (lf 123158724870216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916332482716) (lf 122060556427466) (lf 69826438225983))) (node (node (node (lf 1679533) (lf 3195205) (lf 1679533) (lf 1679533)) (lf 101716705222821) (lf 98531217821735768159698950) (lf 9445746397716005191840)) (node (node (lf 7822122132367603810436) (lf 10201653272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 14832738501) (lf 130307900334283)) (node (node (lf 2214830107) (lf 117657945423896) (lf 2214830107) (lf 2214830107)) (lf 136901614280873) (lf 120960776315028) (lf 140203907735727)) (node (node (lf 11208532131) (lf 14631485526) (lf 11208532131) (lf 11208532131)) (lf 69823216705567) (lf 121510733455565) (lf 141304358969569)))) (node (node (node (node (lf 1597587) (lf 3178765) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 139653010145376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6644342851) (lf 123710025195727)) (node (node (lf 401425) (lf 3342703) (lf 401425) (lf 401425)) (lf 129205167038635) (lf 43985364631620) (lf 15504007331)) (node (node (lf 18143619768341) (lf 15436144742) (lf 18143619768341) (lf 18143619768341)) (lf 3959857203) (lf 14966972615) (lf 62129722662957)) (node (node (lf 1302559) (lf 16644374568) (lf 1302559) (lf 1302559)) (lf 105015911276699) (lf 123709622509781) (lf 141303419363565))) (node (node (node (lf 581639) (lf 3211543) (lf 581639) (lf 581639)) (lf 2751782947) (lf 46734412161093) (lf 8265145767599913156766)) (node (node (lf 12013707411) (lf 12482723845) (lf 12013707411) (lf 12013707411)) (lf 12684992683) (lf 936859236700815496) (lf 1062975421309026468)) (node (node (lf 101715094446217) (lf 12483436602) (lf 101715094446217) (lf 101715094446217)) (lf 32988906012708) (lf 132506252353743) (lf 1080994217999302828)) (node (node (lf 14966579351) (lf 117660227125306) (lf 14966579351) (lf 14966579351)) (lf 4094124061) (lf 136904298930377) (lf 679987))) (node (node (node (lf 630801) (lf 3227943) (lf 630801) (lf 630801)) (lf 1384489) (lf 8412634141899923931268) (lf 141302345490649)) (node (node (lf 83418980840616371454885892) (lf 15704342533) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228243495) (lf 1679437) (lf 127008761233574)) (node (node (lf 102815008792731) (lf 15704662122) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571348) (lf 46734814781461) (lf 69826438291535)) (node (node (lf 725166411895472272) (lf 131954818023496) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341807) (lf 122060489179290) (lf 69826371108926))) (node (node (node (lf 647185) (lf 3342663) (lf 647185) (lf 647185)) (lf 6789194545579406164104) (lf 118211393167559) (lf 1859683)) (node (node (lf 1237015) (lf 12080701492) (lf 1237015) (lf 1237015)) (lf 62125695688745) (lf 1695823) (lf 131407411765419)) (node (node (lf 4093911069) (lf 126454038577176) (lf 4093911069) (lf 4093911069)) (lf 136351858458792) (lf 1761367) (lf 140203773485263)) (node (node (lf 11476983971) (lf 128657222615126) (lf 11476983971) (lf 11476983971)) (lf 140200551866527) (lf 1008927827197329612) (lf 141304291852512)))) (node (node (node (node (lf 73733) (lf 3293453) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 16644866148) (lf 99517413499043) (lf 99517413499043)) (lf 15235326147) (lf 140202833862871)) (node (node (lf 1450129) (lf 1105925) (lf 1450129) (lf 1450129)) (lf 129205167022243) (lf 43985364615176) (lf 1876069)) (node (node (lf 17593863946260) (lf 16107233392) (lf 17593863946260) (lf 17593863946260)) (lf 417827) (lf 1712209) (lf 7315693613)) (node (node (lf 2080595991) (lf 116560312827956) (lf 2080595991) (lf 2080595991)) (lf 855787295844221098) (lf 123709622509769) (lf 141303419363505))) (node (node (node (lf 1630343) (lf 3244315) (lf 1630343) (lf 1630343)) (lf 6912548903) (lf 97926090784102505085681668) (lf 9371950412022486253726)) (node (node (lf 801725406134829203) (lf 14227767301) (lf 801725406134829203) (lf 801725406134829203)) (lf 15906250925) (lf 1663051) (lf 61029808365607)) (node (node (lf 119307817394313) (lf 14228267092) (lf 119307817394313) (lf 119307817394313)) (lf 32988905898004) (lf 8265082710607389065360) (lf 62129856929871)) (node (node (lf 2214846493) (lf 126456320278586) (lf 2214846493) (lf 2214846493)) (lf 499757) (lf 9150593986187843240136) (lf 141303956054201))) (node (node (node (lf 1286289) (lf 3244331) (lf 1286289) (lf 1286289)) (lf 26391030841380) (lf 1630279) (lf 123709890961617)) (node (node (lf 99516339626131) (lf 2031621) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 7315497029) (lf 61030211084387)) (node (node (lf 120409073885339) (lf 2031761) (lf 120409073885339) (lf 120409073885339)) (lf 4228177943) (lf 46734747664404) (lf 132507192090855)) (node (node (lf 1335331) (lf 14631469140) (lf 1335331) (lf 1335331)) (lf 516127) (lf 53332555767837) (lf 141304358756543))) (node (node (node (lf 1433745) (lf 3293515) (lf 1433745) (lf 1433745)) (lf 828759099802173576) (lf 127007486173379) (lf 6778806307)) (node (node (lf 5838659603) (lf 13422878792) (lf 5838659603) (lf 5838659603)) (lf 7583703085) (lf 7449747535) (lf 1071986469458493610)) (node (node (lf 6241624093) (lf 139648178307096) (lf 6241624093) (lf 6241624093)) (lf 34638576050203) (lf 51682885648454) (lf 9372026984762366017742)) (node (node (lf 15235113123) (lf 15034171488) (lf 15235113123) (lf 15235113123)) (lf 139650795946142) (lf 1008927826794610844) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 2031834) (lf 55528357404707) (lf 55528357404707)) (lf 34088887386144) (lf 69825498701903)) (node (node (lf 1433759) (lf 3227987) (lf 1433759) (lf 1433759)) (lf 58827831861283) (lf 8486466154191170060422) (lf 7181459491)) (node (node (lf 118208171548823) (lf 1785863) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849705) (lf 14027448523) (lf 7584194667)) (node (node (lf 14832345243) (lf 117659019165736) (lf 14832345243) (lf 14832345243)) (lf 279255615845777434) (lf 122610110881943) (lf 9372022478413690945710))) (node (node (node (lf 1220741) (lf 3260687) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 139653412798566) (lf 125906229469349) (lf 125906229469349)) (lf 1613893) (lf 140202699612375)) (node (node (lf 3422724115) (lf 1187973) (lf 3422724115) (lf 3422724115)) (lf 3020251173) (lf 114912455614601) (lf 59380406452260)) (node (node (lf 101715094462613) (lf 10200743953) (lf 101715094462613) (lf 101715094462613)) (lf 12148170915) (lf 62127843418185) (lf 130307900350637)) (node (node (lf 10805829783) (lf 126455917625396) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 136903762043033) (lf 1153054011731837104))) (node (node (node (lf 79791760605864921497911300) (lf 3293473) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 96218610196643) (lf 125907840311491) (lf 53332622934048)) (node (node (lf 46732801122323) (lf 1785989) (lf 46732801122323) (lf 46732801122323)) (lf 1433647) (lf 129206375243971) (lf 60480052314150)) (node (node (lf 7969822190145161576584) (lf 15033171985) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996995733) (lf 5839167571) (lf 69826572574799)) (node (node (lf 53328528777241) (lf 116561655005256) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665309) (lf 122610379350171) (lf 140754200232120))) (node (node (node (lf 1679493) (lf 3309873) (lf 1679493) (lf 1679493)) (lf 92919941079177) (lf 56630687948871) (lf 141302345375905)) (node (node (lf 117110136316053) (lf 1105937) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 14027432133) (lf 131407546245347)) (node (node (lf 837756402579759250) (lf 102264782405656) (lf 837756402579759250) (lf 837756402579759250)) (lf 4161060886) (lf 121510330671253) (lf 132507192058063)) (node (node (lf 3422871587) (lf 131955623329876) (lf 3422871587) (lf 3422871587)) (lf 4228341791) (lf 123709890978005) (lf 1153061708313116862)))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 128657893703776) (lf 55528894308389) (lf 55528894308389)) (lf 4765294659) (lf 12913153249393488019486)) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (lf 129204361732267) (lf 44535120453701) (lf 15369789603)) (node (node (lf 963857191877664902) (lf 15301640199) (lf 963857191877664902) (lf 963857191877664902)) (lf 1080961229026295952) (lf 13893198023) (lf 7315742797)) (node (node (lf 14832345237) (lf 126455112319016) (lf 14832345237) (lf 14832345237)) (lf 103916399648923) (lf 122060287959190) (lf 508967238280806448))) (node (node (node (lf 73735) (lf 3195157) (lf 73735) (lf 73735)) (node (lf 8412526037914533249156) (lf 16644964464) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 46734412128323) (lf 140202699579599)) (node (node (lf 3025491222364862709779) (lf 11275378728) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4094009381) (lf 119310502109321) (lf 129757741859012)) (node (node (lf 119309428007063) (lf 12080021521) (lf 119309428007063) (lf 119309428007063)) (lf 837768498751226002) (lf 101553901283135817486237712) (lf 1080994218402152620)) (node (node (lf 12819095707) (lf 139650057355316) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 136903762026697) (lf 1153054011597390000))) (node (node (node (lf 7379454313395251101828) (lf 3326245) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 783718705347707014) (lf 125908377215173) (lf 123710025212121)) (node (node (lf 46732801187861) (lf 15301910628) (lf 46732801187861) (lf 46732801187861)) (lf 7449485359) (lf 129207314768067) (lf 131407143297191)) (node (node (lf 1270031589472165906) (lf 15435874321) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 101716973625493) (lf 5839151123) (lf 61030076833839)) (node (node (lf 123705863954589) (lf 125357748158536) (lf 123705863954589) (lf 123705863954589)) (lf 103915929829532) (lf 122060556427418) (lf 8523726942))) (node (node (node (lf 918828892453732484) (lf 3227973) (lf 918828892453732484) (lf 918828892453732484)) (lf 97318121808009) (lf 113812943986883) (lf 9445746397716005126304)) (node (node (lf 7822230218758660702340) (lf 11274616839) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8781505959783715651750) (lf 15906480325) (lf 130307900137643)) (node (node (lf 1946378261) (lf 14630977560) (lf 1946378261) (lf 1946378261)) (lf 136901614280857) (lf 118761551593620) (lf 140203773485287)) (node (node (lf 11476967587) (lf 123159664394326) (lf 11476967587) (lf 11476967587)) (lf 8523341871) (lf 121510733455517) (lf 141304358904033)))) (node (node (node (node (lf 1597603) (lf 3195149) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 126459138850916) (lf 95119098552483) (lf 95119098552483)) (lf 6644359235) (lf 140202833862875)) (node (node (lf 663569) (lf 3252619) (lf 663569) (lf 663569)) (lf 102816082649251) (lf 360328107062231048) (lf 15772442819)) (node (node (lf 13745439023113) (lf 15704342535) (lf 13745439023113) (lf 13745439023113)) (lf 3557187619) (lf 16040714439) (lf 7584194637)) (node (node (lf 2214846491) (lf 139649252048936) (lf 2214846491) (lf 2214846491)) (lf 105015911211163) (lf 119311441764553) (lf 132507192107217))) (node (node (node (lf 1122439) (lf 3227927) (lf 1122439) (lf 1122439)) (lf 56627600613411) (lf 55530505183301) (lf 9371954918371161194654)) (node (node (lf 10403111059) (lf 12483338298) (lf 10403111059) (lf 10403111059)) (lf 15906218155) (lf 972888033719779464) (lf 129757741613220)) (node (node (lf 119307280490633) (lf 13422362641) (lf 119307280490633) (lf 119307280490633)) (lf 32988906012692) (lf 132505178579145) (lf 1957999)) (node (node (lf 14966841503) (lf 14631256122) (lf 14966841503) (lf 14966841503)) (lf 4094074925) (lf 123709622395033) (lf 6577340466))) (node (node (node (lf 368669) (lf 3309863) (lf 368669) (lf 368669)) (lf 26940786663461) (lf 8412670170696942895236) (lf 123710025179297)) (node (node (lf 86321931657363) (lf 15704563818) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 5167996997) (lf 130857387475110)) (node (node (lf 120407194837147) (lf 16107044881) (lf 120407194837147) (lf 120407194837147)) (lf 828761849185206420) (lf 51132995510293) (lf 69826438291503)) (node (node (lf 1008894837821505680) (lf 16644636744) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228341791) (lf 1810525) (lf 69826371108926))) (node (node (node (lf 647215) (lf 3162443) (lf 647215) (lf 647215)) (lf 828759099802173604) (lf 127007486189767) (lf 6913040483)) (node (node (lf 1677910035) (lf 12482723847) (lf 1677910035) (lf 1677910035)) (lf 7583703087) (lf 5436465227) (lf 129207851638955)) (node (node (lf 6241394717) (lf 128653061865496) (lf 6241394717) (lf 6241394717)) (lf 136351858458776) (lf 52232641470535) (lf 140203773485231)) (node (node (lf 12013854883) (lf 131955757547606) (lf 12013854883) (lf 12013854883)) (lf 105015844126878) (lf 1008927827197329564) (lf 141304291786976)))) (node (node (node (node (lf 172037) (lf 3326221) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 139653278580836) (lf 125905692565667) (lf 125905692565667)) (lf 13624729795) (lf 123710025162911)) (node (node (lf 1712273) (lf 1089543) (lf 1712273) (lf 1712273)) (lf 837765199746654370) (lf 114912455614661) (lf 59380406698052)) (node (node (lf 13745371906056) (lf 2031623) (lf 13745371906056) (lf 13745371906056)) (lf 417811) (lf 53331750412365) (lf 132507057873125)) (node (node (lf 6375596059) (lf 117659824472116) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 136904298930391) (lf 132507191877809))) (node (node (node (lf 1122313) (lf 3277083) (lf 1122313) (lf 1122313)) (lf 56628003266595) (lf 97926681079912863791333380) (lf 1843297)) (node (node (lf 1220629) (lf 14228168788) (lf 1220629) (lf 1220629)) (lf 12684992677) (lf 1486230763086635074) (lf 61029808136231)) (node (node (lf 6789122479188201341064) (lf 14362001425) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447603) (lf 8855378520966094717072) (lf 62129856929839)) (node (node (lf 2214846489) (lf 128655343566906) (lf 2214846489) (lf 2214846489)) (lf 499741) (lf 8265118743802991411352) (lf 17181909208))) (node (node (node (lf 1417361) (lf 3260715) (lf 1417361) (lf 1417361)) (lf 26391030841352) (lf 47833655337027) (lf 141302345474265)) (node (node (lf 117108525670547) (lf 2031749) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 14027432139) (lf 61030076801067)) (node (node (lf 102815008776339) (lf 17046683665) (lf 102815008776339) (lf 102815008776339)) (lf 34088216215574) (lf 50583239688212) (lf 140203907735787)) (node (node (lf 2617548835) (lf 123159530176596) (lf 2617548835) (lf 2617548835)) (lf 1040447) (lf 6510321741) (lf 140203773386943))) (node (node (node (lf 1695889) (lf 3342667) (lf 1695889) (lf 1695889)) (lf 828759099802157192) (lf 127008023044291) (lf 7181492323)) (node (node (lf 5838725143) (lf 14227767303) (lf 5838725143) (lf 5838725143)) (lf 7583703081) (lf 6375989323) (lf 1062978719843958954)) (node (node (lf 3394471143134332141588) (lf 98967321215016) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 279256166205636650) (lf 51682885648406) (lf 9372026984762366017710)) (node (node (lf 8338730055520019054755) (lf 15302606948) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228259873) (lf 1826911) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24e42a38bfd887215725f2c92d126a100405f8b7b12822f5607d8c0496f7167c2d185a7129224e449481cb16f51006100809b01320d5c1ad8311074e0f4c1b1836101ea095c09f84011252072c5f289490b3e25025cbc95d12aa2ff4498836f12520db449687bd172e1a7404e8bff128203ec6018b7f084e25645ea82ff12722fd421c89490b5624f2602c11f023a01040e589390b6a2522601c955172e300633c869e97ff25745fe893106de24a41b6892d0f7a1a7404e859f0b462f444a48939008212742958b7f12b12ff63de8201013a0264107892d06e209e4494823306260d941b080fb07a20f7c4a08961174a1f925fdc0fb06360d8a5fcc23d0d852fde04e809904fd2fd6295879297e7118c3624bf18e961b0a5f7c5d70ae12fb612b840297d710dc34f4be9885a117c24c4be78a9a1fea5f2c31117c703ec5f0c3d306c52f7e0e58b7097bb08f43624bdb8a92152c52b4bd9864e0ca400c470b8cf21c2c21d869e97af1c2434f4b97813e02743818705172d2f562d7893d0a8e027c04c8bbf09692f4e18d87b697a3168c2cc8939087224f25e7c3df06c12f361ef8366979719e4382869e97930714064811c8fff226c3ff4a698396102a400c801086629a25e3cb330fd1298e5318078978b175c5e1c5ff0c8d0abe1578bc18552100a5dfc45d0b012ef607d858097770abc154840a977303ec1b24bb78a561e2a5dac3dd01fe2ece189836297631d2c5ac4baf83860f742044bad86da09fa5d5c0c9066d2bc60668af097530ea42024ba78ac60d625d2c6271289205640a805a9747258439d895897432e4c49c47fd8bfe1ff25cfc7a912b12e762a38b9b819a156a3fec5cd12891fee3fe87fa9733118c2be4b978f5e25625cac0cd066d2e4e21c869e8797106c270845887930f2c03483c8964b14e45924b918172042a5c7c4eb09ce1aba5c6c769171709343694b6989022da25c4c4ed08a52e1e00b847f0da21b543b4824e970b2e144e6859f13912e162d185b513dd2e0e276845897031da43d64b7f80be018404f87330f5d2df634486b296f701040914b7993f616644f54b778b6e19c25bac4770da12dce451889d0ef61de40464b7187a610125b7c5ff16912db63d78b6b85c21e925b4c7670da12d9e38186ae96cb117436c4b63889e15ca5b0c6d307a62d7e119836096bb0fa458d4b5b88ba08cc36b4b5987be1f425abc44f0add2d561b787c296a70dbc3e04b518b4e1f125a7c75f15292d361dd84029697180c5a4c3df0fa52d1e15f835684c30bfc1304b45844e1ac25a1c67f1683118c3604b3f8d161bea59ec68b0f752cee070816501792c361138ae98d162b4638f86b0911b13ec586482b95a22372406c023003e2ba2403c079101a20aa307c827100e22343074ad181f62b4259cc3b107012cde295864a966b1ed42ae4b3188321212568c8c1003e0074568859f16622322568c8c101ea2b42599c5ff0c952b465998ad111912cce00f801d1663072c0914b2f82ca0e92596c72900dd2cae3aa87ce9653008c0108aca964f113c3574b258e521eba591c741164319dc3604b1f8cee1b1258ec6770e821b0a58dc6030fa52c663178b178ef21f8258ac4790da12c4e00f801d02452c46174808c961f11743604b0d89fa1f3a585c6130b1d2c263a087d0960f18743f24b058e961b22581c44b0ad120e644c8838960306dc1fe4aff8fa614143e84afd864a0e7a41dc89b10752bee3898aae95f315f428187ce95ef1d1c3e74af58046007c5784af388a201ba578c5470ab92bbe3128aed899a1752575c4450ad12ba62ed855e95cf1d943f14ae58b321f12571c5a30f7d2b8631385ce95bf17fc2c74add8c52164a56dc4cf0ba92b662f385ce95af167c55d4ad588ba1642569c36d0f892b462c7861311892b3e3dc8352959b189c2c94acb8cee1a8a42ac89710a92b26010801f06712b1e23c8abc9583113c25d482380f22b044114ac58b5e1efa561c4670afa14143604ac1900220ec0a74abf88c6126255ec5970b212aee3f887be957311e42d18590956f20fc42fc89310bd2ad618a83b106692ace1898338956310e43514aaf8cee1a82556c7ed0b721f0a555c5990b1d2aa61648288954f104426b84bf087e21de43b889910d52a9635986b109de1cac0374aa38d661ac42778452952f145c54b4aa18ef6145c0464a9f853a1c0254ec6790e0a1b8a54dc75d0e012a6633c87090dc12a5e176808c952b1fac3f04a938d2a0062545c68d15152a4639c8a0c951f13942e94a8d871e173a545c68f00312a2614683a0950f1a543dd4a858d1e1eea541c0ff01fa29fa540c971019a268a53fc2410486290e521800494fb02fc2ad4a7b87ea18c43f44a79817e0ce253bc191073d29d60b285ce94e703ec1b14a71847a0d82537c4f10df129b634887ba94d720040638a698ffe001252ac00504222952533c32b065a0062532c6fb0e020b0c272806e94c7208c40bc05b1002205a530c7390d851fee3fd800494bf1a5c26786fe94bb1a5c34c801894b7031c52cc0cf14af001452ac05b0ff6226440a4a53904222644404a51899a293e31585cc949b0fa43e84a4b88f2162a524c4391399291e2378a4589961092521c0790ffe226c4114a41904601e251fc41d08361be251ec45d0d8928ee12486d4947308641ab4a3781ce15ba51ac2270d65) (q (ReplayFast.packedGroup 6 0x1b5266ac5610d5e304c4a64cd380c2017c398807d00ba01fc3c186d119aa17f42b08cd299ab1bcc2ba88e900fe16d4241841919a71abc5cf4ccb813e02743d687370eca2d644b04cc98d6632f61a087ba973f30244a64a5d841e2aca379c6f312ba250402e80610b32167c2fe46f3928217ec2c780f5199624c452e86f3126a299e1e98bb28de725142fd89410b1e03d42c588a711d2299c20f85d5072a1bcc4b08a8b87be2eca52ec94512ba17ec4a0858f197a332c2f389490b16027c04e807d00f6017c02e88a711d201fc0308cd3020a1eec6648a9314ba10840b3848515821ccc66a878715162e7a66ac95d18321efa664ccc90f75334e2c7809d013201f403d805f114e23a403f80610216163c00987bb19821a2c348823104a609e4668c3730f89332e4a28cbd0bce25244ae85fb1282163c03e807b11d201fc0308c831252042c5c880b7199625843dd8cc10baa1bc4667c7e90fc2333660c83f69997163c05b807f00c233341e883e9199624d2666c58f016e1f2c03e807b00fe01841fe81cb199624d41d58404999731b41d287bb0def1bdc2ea4cbd8bf625044ae858f01ea162c04f809b00ba01842fe86710fe21fb44b083df176624c43e889590e8232f44a8847f17b1332652e84211815331e2cb8a4a998b1cdc5ac4cc38cfe1d2c5fc4cc1802a02dc6054cbf8dee0e9265ec7410e76254434889548de717ec37987e4997701ec02e8cb98176059a65bc01508fe042c2c94cb587760cda659c67719631c4c5c94caf8872157a5ecc8a711d22f643dd4cad87a21f42655c52b1953072c3264ca7813e0264474807f097212ec220848a994b0cbc3dd4ca3880a100c0e582ff12520dc44964ca1813e027438187090f521d744aa4c9f84921b4a560c09f01322b0264ec52b0929326e19487ba99331a2451a4c9788c62c82609c7650ede304a64ac7b306c131c61b18a8306c120964128078981f1cdc3b28c71181d324e07d84630b01324639b87aa9833251463f86f307a217ec474806100ba229c4a485fd19221eec1888a67064a0e5449885d50776106c2028337039602fc4948c190add324637987db07a217ec6488a9512b932463dc805d00c217f44a485fb11d2017c45389590ff22a2c52e81650baa1bdc1d183a7079e320c4948c8f83961012545c5fb00fe01845458c6d802a05946054a8b8cea23a44538a9312a231b4545894c98db255439c8707013e02643608c090f161a7c22e852b084e2e9625989388de717ec030805f00ba31b44ae87eb0fda25643f485f90bfa1bcc3988c8f0f722e941cf4c8f92aa1c1c47488a70f760c44533832512620eec19b8335017e32044a68679080215bc646c4270d3d1bce2fd88e900c2017c45386f3073a0c443dc8a67064a321449887350776112419a8c8b84021aca379c8e9114e1bcc37587bb190a299a644c0bf066d321e5418580974b05945d287ba990b133c52f83990ba9320622486ae98db017c02e8c6d064a0f3a636cc6d18ff1fb44ae4c758e261a7a636c5fb00fe018402e85f912ba1fac3f487bb174a00540b285d5074a1bd42694ba580fe01f447488a7152629743c045fb8bf625746368959174a25042ff85d718ea19444a48c8118fd320e04d809906de16cc6314c818136026432286470a56072c49c89290b5e0dbc6314c7f813e026c04c893107760c4c3228647066e14ac0e580bf127224a42d784b90282117407a858298fb08043504c7b8e26253263cc325167931de19287ba98db31b463a87eb12b931d62eb85fb0bfe25743df85b30b5624a4618894898e708f433b8bf298e31d943af89510cfe2552637c5e7128931b65d285fb00fe01ec31d85e70c7931ae33b8bdc98d31d043e74c6580f623a409380b102152e965d285ff18c9319e3c286f898cb2d244b04c6381ce0522630c7370f9d317e39c867f0d812b5607a8ad498bb0c4c19a4c5b817e315262cc0e106b1315e1ba80e706f13156213856e98a7083c5574c518de60e92627c5a716a9313604f8099189711e42d184b89893168c3e24c47819a0ce2622c67717f1310e2958644985f083c19a45fb985e018402e85fd0c2617ea617c07f00f6310c617863a9887018402e85fd0c2e17ea620c05f114e07c41154139827204bc05e4c3f8026005434d4c3d8a8e2e6261cc09f013201fc4748061114e122c22c84b4952723a44538693152530be327895d00c2017461786510bf930be3e18c2f128224f42ff85d70136026461c8929028202fc49e8c15128130ee1078338987330e45ce89309597083c5654c398a8e0dbc61bcc1b125130d611e8c3385fe097a618c1cb0c8d30be49e85ff01ea2504616c5470afd2f562008bd498570bfc3c64c298c2e19ba613c5470ab130960f987ba98471cdc3604c218e761f3a60fc679183b1c143504c1392b225543828c12983703ec2bf4c198b662572604cc091825305e1b687c0982b151c2ad4c1392aa304633c84010d41303e5a08950966f072c59b4c0d8cf21a82605c4d30ba930263848954980f004c00a869b0f75301626985d298071d2c3604bf78e762e5a5f2c67917ab1c243504b978c061f3a5bdc5470bb6156a200c20112ba2e5c5fb892d041e24c4200832506ae02fc5bd894118062f54494440184022fdc496820f126224d420080bf16f625045f28929180716cc2dd893d17ff) (ReplayFast.packedGroup 6 0xdc469c4b8d8d2a2e32550c03d15410406018810095371a4454d4301812a0c020e6c0930399034e00f80d281ab007c06a42138042084a10ac02104290916019824488d300d4234446d806a11b2235c03508d510fe011843e954f008c553443d804610f2296c0970a5935d634a8a3a808b00740224043803a010a297c0970a5d011e00e804681a3007c0684d3d856634f2681c09d1ae92e4604f8d02966300f45984b8980562e225c1c02b17052aa601c8b908a87027c2a1448b807a122a241c03d0905121e01e8486891300f42444485807a121222bc02b08ad013e01b804e8a8b027c2a2453d813e14f22a0c09f0a8114fe04f853e81d7009c07540ef804e03ba076c02701d903c601380f086170274185430f813a0c3a0eac09b03a9076604d81d8809700dc02541db8136076a026c03700990a961528aa8952f00f454b410b8072042a087c039021d043601c810c84a300ec128424f8076093a088c0390221114e015845281e7009c079430d813a0c320ebc09b03ad094e01d825288b300ac22c44558056115222dc02b08b508c60148230845b00a4116422f805208ba115c029045534fe0138d3e99cb138467243cb80560f2a6bbc36706c608cc3da8bbf0dad35d6158830c9ae706442fe8d7180da0f3a6b7c4cd0df135b63d3850d0f5d35ae5af86d49ad3133434887710df1359e02484b89acb133428d4d6388321b526b0c26709690fbe1f787d09abf01240a44d5d8466117436a4d5b844a1ac26acc7250df213843574d5783620e7a6aac7210e4601ba410c82100f1354e15b82a09aa3118c68b4d4f85b20b5c1b04d4d87e2352e30487d2878703241e183368c1f183c03c481d80b6223c40e4d498f4e13ac3d64d47884e12526a2c3131771350e07a83648fff1ffc002486f912e21ba436c89b10d935062dd87c69a7f02cc0c180f09a7b07bc1184d3b83ee07d41ce4d39809216ec0a34d3781f625aa69ac5bb0f8934ce3b787e89a631cdc3f44d2f87420cac1504d2d84821a0c3614d2b89ca1cc2694c74b0f9d294e2978a5300f1349e14e839c9a4b11c42c84d2384020cd2690c5ff0b15347e238858a9a3b189c3f44d1b85e208cc13a4d179a2e1b0268cc7130f19345e3d885809a2b11343574b2d874a0e740c28a648e5f1cac596472d8e5a01b43974d1380f220844314873913221ca688c6a10d4e19ec21e4d0f86360fa41c043fb836606dc55543f987f6021c1fc4d0d87e218343e94d0b8906142428b87a884e309c425d4d098a561ce4383878a9a0f0d5c1a9818d01d92a8e5518d0580561aca681c4eb0a79340633b8b9299ff0c6c67ec3d306c133ee247864499f3086c3584b1180762c4267bc76d19eb0fcc3f14cf3804e00ac2b74cf192120232677c5990ad933b6490808c99d706cc2c94ce9802a005c6524ce78cee19e4510482191322082672c41b09a5336e50385af13953336013802b0ae1332e3fc87e099470d744ae4c0f862a0cd2591c39502cd2b061008aae86bb2b044ac894506ba179c4a486f30bf6175c59185b30b5e24a449c8ccb181e2a52591cac112b22c8c4b08c118fd61efa591cac112b217ec4a286f318220d742f389491646254404f809d19461ea4653c737172d328e38f8955191b1d2c5cb4b238aea25344a88677194e24e423186c10e6e2a546514ac1982225442fd807d00f62b0439b8741199a2c8a643c2330d89304e2958703174b0bfc3c94ac1982225443798ba51272118c2eb835d128a179c4a48c1315812e963798c1112a20d746098ce1129a19dc3898c87191a2e92643cc1116422542560c8e5011e228c36386c10f621a0433b894d158224e46438c42974b027c04c845d08c62e92643c601190d333e17f8790982725141ae85e712921bcc60889510bf616cc2d78929127214ac2318ccf0f62304c59186c09827027404c87bd09361b1402082331825333e608895106ba16bc49c86f308c625142f389490a5616cc49485d7199d33366668960999f126c2c081190c990d763798c1112a217ec04f809b00ba018449e85fd0a8e0d7433885b90b6a24a4649893896471cdc3a087e112c10d763798c1112a215d404f809911d201fc32f87ed0fe225844ac835d1272333c4a686770e262c8c22e8c8d0965333e25d84b90886122a1aecc1112a225844ac87410de6151c23185810d8e0d743e84c1199b625243798ca3182217ec03e807b0ede333a666cccd0fd1338e3018c4299c316bc5604cdb928a1bcc04f80990bae179c49e854719b624e42da84bb19bf109c2ac4cdb8de617ec608894519b625842ba807d00be23a403f848d198a1a443688483002e133c38085d5053e33761cc87ba99b71fb460c4cd98a8e335e21c855899ab1cdc3c54c198ede1f82608cc110de61efc60c87f112921fac651cb4b12c130664aa8c1112b21bcc4a28cd5127a179c4a487c519ae306449a83ab07a6328a66bc94912b22fdc4b04cd592aa2564030805d0aa617f43f6896119a71cec5ac4c1198221a244a689550e12100433a86a0982709f44964c118de6017403085d71826197c4a485fd0b6624a460887eb199725843018c30982301740308c130cbe17f42b0895500be256439887070d5e30444a64c138bf6017c03087c119961cc466987e100be0174453806119aa17f42da8c13129a1abc3588453197a005c20c822b04ca))) (q (q (ReplayFast.packedGroup 6 0x21645204e9f8cfa19ec3ff4e9d8c0630b274dc6890d1628343a58a0e9d33284439d8a0e9c7f38fc5cd8e978a92152c3ff4e95884e1aca749c68b0d613a463448e0708fe2a8a747c8211482209440188151c7e10ba746c1f5053d3a2e2d38adf86c61f4c07a8ade9d130ea46474e8799d22a8a742c54713f53a0e41e883f1006202c2ec842e9d03169423c8590885f152421785589cff37dc05583809bef0d8c6a78df7020139f644686449cf71a141454e7988721a9a73bc14f156e0a2a73aca1b0e762862739c19d06c539c62dd87be9cdf168c25d46858a921a143db4e6d8d320a4c37d4e6b8752070c2024e6981f6258a732c5dd1cc9399e2a387b69ccb07243234e63862a0ebc730c0cf066d397e008800d0075397619b816f0701388e35986af03da388a72dc85114812b463448ad09cb31a2c39386b49caf149472ac0410939394e34486b09ca314a43c54e4f82de393616988229c1f02947074e4b8a223392724c99b188626aa723c75d0da1391639d8a4c9c8728343a08a109c83169c3df4e3f8bba176440b43ad862a0eb271ec7411499333e2958cce9c77175c6214e398a92152c3fd4e379886260a71ac5ff01ea2aaa236c40f08d938ce295873b0f1538c62cc87be9c5f253c4898a629c5b1d2c5264e2b8a3a1912714c5250c89389e6638ac7162a14640da86389c4b1acc3578e23858208aa710cb8f0a790eb61d68e1f84160cd270ec2ff14d1386e514852b13a53866213820116f9385e1278e15802e07b45514e138a42298a708c2ff0805383e0a780d31c1b20c441e4e0b87d20d8a704c5170905381e34486d09c0b0bfc5fa4e0388921092700c6890d5d37fe284853c85eb0bd43c84dfd81a637ee40288329bf314ac24d4cf1812e024c32549458cee19e44de876f137d21ce4a28cf088d710fc0028870882f105c27c855b0ab2031c24784d9087e21ac43987fb0d0611aa6fbc837104937d633e867b0cee00d42ac8c150872031c2358df3800a21d26f8c5d91bdf10ec2ac4ded900621ea6f5ca41105e03426f4ca0913fa180c4f64de786360d826f2c28f0df9378e2b784190b21378631786310021377e2858515097137761e983ab0805376e14e8b2c9bb314a42918a629baf12ac3d44dd581f6160a6e9c1b102d1374617382eb03fd373e12686d89b9b0a746aa86fa9b97355437c4dc9811614446e3c70112020a7a6e2c5150a2210926e1c03d007216426e0c97912ea34244b44dbf836a043a6decda912cd36ee0e586489b7325e45d289629b6f14542454bf18cfe2fc26d6cdad1b6b28b43848a1e9b6728b45188a271b631ce43704daf8362059a6d6ca2d1802287a6d5cce717ad363e6c78a290e12286a682c0291a0936a61f487d29b4f287c4cb8c6b144d369628c87851b47021c31d4da18d3218de19387ba8c6718dc04486329b3f0214040863a9b3b1a5c3dd4d9b889612ca6ccc4410965365e0da81109b2b1a4c3684a919522283a6c9c3270f7607cc1a94d9186aa0d6c193822c809f02640274d8f8e0e1c4c50c4d8d81f625ba6c5c01703f613443804d898d2e1a6400c4d879b0a17e42b44d858ade063c2b449218bf617b44904d8385621bea6c0c0e7028535fe20d84451a0524760098329123935f6014802706b534f601e803b0db115ee2bd83649a071be4480873491f307bc47c4bdf86de2f7c4bc4b878d161bec35881fb11f124961078ab4924317142f7890100dd2476070891986ae0d5415f822c922b133c26485c508aa15a2488c3d30805243634584491213133c21249058b5e1f12480c6f9056e1c0247cc2b3045523d618d83d314e123c61068aae91db1a4c5c3401991b60062474c8c311f1239e45f88f491af232c47848c791be23b2457c8e311d1229e46b88e6913b22ec44e489b9166226a44cc8ab1131225e46988969127233c449488f915e223a444c8b71111221e4638886811b229c046487d914e21f243cc8a510f100de0128036805b227c0164869803621a247ec0291a79228616d8d02809f0094027404b804a012a026c0250099011604880448087024402140478122011a022c02f0089010e0178042808f00bc023408d91420232008c0110119003e007808c801b00340464019923a006247cc905003123d6480801891e3243400c48ed92420062474c9250031239e48c8018913b23f400c489b91ea006244cc8ed0031225e48a80189127244400c488f91e20062444c8f90031221e484801890fb23a400c487991ce0062041c083003102060408018807b00f400c403b8076006201bc037003100b6016801890d3227400c4085810a006201cc0390031016e434805a800b21a4002484f90d2213a03cc88f00f12026447880890b7223c43e4847911e211a40dc8931035202e449880a900b224c402481f912e207a401c897100520de44b88369063225c4184813912e204a42cc89b10f1214644d885a9097226c425482f913620ba414c89910b1209e44c88508aa322242a8481f910e154203cc82900f1206e413807880b7207c02d48199032016a405c81b00b500164058004901320240024805900a0012401c80300092a7e34c8a9e9af71c4c3504b8780222e1a541c031150529fe0198a7e9a1700f46854c078176301a65bc011196d35663458d5896ff02745bf4d798e722d0a582c67f160935061b88d409a73) (ReplayFast.packedGroup 6 0x15f2714c52b188638a432585e11e253c8e2138c269d5f30547578c2c80031fd40004ecb8396102275dc23d1bcd08de34182370d853ade2b48e838836138422a486d90da205c1068d109223173c1ffcef50ae1096e02b899704b6249450f425b9466285412d89eb0bb60c541d88b9512fa2ad410083ff0bfe3cb418a8ebb0ab10ffe4708997156a080c2ed8e6312be0eb449183b1062a0cdc0638e830c8e070c48883ff1d6d096e765899714660ec418a8337017e3cc44ec855312be248c4708a1504b616cc5bc897d0c0a18040e58f230bbe14943264f239e3629041ea8e8884b72ad41d88315066e02fc79889d9132e28542b784271222096c24e864316e13b2e4cb8a3307620c5419b80bf1e6227642a983ad12be248c4708a151e6a16cc5bc897d078603040e586470bbe3c8c7654f35817e0ec44cb895f1246238450a8f330c8a14942908ef70c8e244440b81c305e62902799c5d70ad93cc62d78b569e5f118c24a4f2d8a8e27ec2d3858f1e5703d45f04f2985fe2442793c8131031137629484dd0f153c8e22f8f249def07240bd86469dbb165c2b44eb981460402758c677144d29e61008a7890473bdc0e6405780ae208a756c3b11cbb0c545ca4e0f833e3ae202bc3150762015c49588ef1c1e26142ed83e907020dfc3e98aff0fa2067c16985ff148220ec4c4814b130a173c2ea84e30bfa05ac75a814e9c1f015c756831507d21f4c58d85ff130e2aac07a8362975714ac4c1405787623ab418a8e0f07d23b741c087d315fe1f440cf8bab00ae02544884057862a0dfc16983811e4601e440d8a4110c220fc02b854b1d2e053c1018eb09c1f0ec418a85531b5218241f48ee51cba0cdc70783809e4b15342be4f23803e008419d4791812a1e426ecc0971bb13c8622e8f1f8a8e15f278ec2331bcd292e2d18a4a9e370ebc1d688169e330f6478bc3a91c213c5633a8b0e9e2707045314f118a121502787cdaf0ba53c362ff85ce9e1716bc7664f0999de3bd42e74ef99df21732783c71f0d5d3b8641880d29d5b284c1d883151dc20fa44f4837f0fa23ab43e94ee194263b844ca4ead85a63ab2770c3e91cba154c1f48ee09e0b23e437f4f03945619e450e4f018d321eea5b2c23316c93bfe02084989dfb06c405e4efb9dea174a77cc1b10ba53bde40d88449deb060c05980ea88db010424d846d09393bc601a802f1bf223ea726c315066e0e041bf80c7033e3932775c3e91d112eae018803306d10ebe18a83af17553b9e101842e85eb1d2417a4001800226bc7758ee7133a268c7788da89de71c744784ef18bfe180c4cf8aab1ddf03d4705c31b1c153bb61ec8ee49dd700044d64ee989be14f2773c9a30bb624bc47988b112fe26b41f48b1b0fa21f4c57f899f0c123b8c4b2831b06c6379c56f8d4f01ee08d42d18a41104a3a5c401899b08561562772c3ab191d3b8e2d38edf86362b7a763c931001a0044007889a970f2e1c3dd4eaf822a191a739c5db13b9395e0c5814880033abc0008997142a0f4c72b419d833a02ac0a74e57946639744af88e1062a0ec46078337124a287c1c08edf1cae39cc7634edf814a034c416883906c606740a74ebf8082048272bc0bf040227ac72b8b790b5e276402085251d7e109c24e4ebf8936118c5be8a269caf15bc213844f1cae276242fc1a30c022902000c00110470fa44a3890b062a0ec419b83810fa21f4c57f816f014a3afc0cf882280033abc1f4800110bd3b6e007888e90bf1f4c72e88ef12560c541d886090c0e0cdc1c0837f0fa20294726481f801e231a000cedf062a0ec472e8ee1181e0eb419b838106fe2c6c3e887d3040602941698609029e20f441f883110be034c14586df0f6e207c0008edb1c6224fa72ec31507623972770c3150762303c1d6833707020dfc58d87d10fa6080c05282d30c12053c41e883f1062217c069828b0dbe1edc40f800112b63b6a76fc9e91dbb0c541d88e5d0fa623fc49d83150c063b6c4ed8e8b12d53b6e3038609062a0ec419b838106fe1f440608e4c9c53177c7144ed98146153c2bf4ed78e96289276ac5210c953b4e2cc85b312d920ae00f801d1056047a768c44f0d6d3b3e24e89369d9b113c2b44ecb981e0eb41018a569d9311242b44ec7862a0eb419b880b014a3b0e41f814e9d5f3abc50a8ec3132d3b160cc86469d87176c18a83b1181e0cdc4928a330402033450f897d1c8227ec2a38ec1984e3aee3db84270cea1aca757c3e91d5e3aec3e983150762067c1c04ebb9d761f4475fc31507623af6169837e9d77242c4a38eba80af0c543db838106fe07ac36f828b00ae082c0a780c706753aee57f8eb98762206c41f8eb7862a3adc1c04eaf862a0ec41bf87d10fa60b4c75685db0fa6181c30487d107620c541bf82d30702203475a8eaf125623bc40d8a41107e053c067833b0ab6078474b4eb1819e0cea757ceb50fa618243e882d316360c546078e63075a0cdc10180cd1d5e3a2c7584ead8c123ab44ca4eb7862a398c19b80c7029d3ad62a580c70ab53ab62ed880d062a0ec46078e63075a0cdc48f895b0406031c7564af98c162be2759c60b16553ac6481893f1d593abe49388eb1d5b10bc73ec6071cf910be410842f14813aae33c89a89d5326ac3a089a69d4f26a439d89aa9d4b08f44d34ea381460d8a217c815085e1ffa750c4bf10b3)) (q (ReplayFast.packedGroup 6 0x19fc3db44db87a20fb62ff87e887af0f5c735417d87da352a0bac40902ea100a0bcc4d909b6309a0bbc179080a05dc0b98c1482f305f40bc8c149fb316942c74fd785ee353c3c64af78c162bda41cc6170fc9054641c81509fab031c19b4fd385361bea7e5cb4915fe183a7d5c233179d019e0058009000e019c4634d7d836e06c41d04d058eda1dac04640679f5622cc0338d7d064a019403183cc916f38e4424821280cf3eac4598325116e019c0058009000e0dbc1b68899111e0f4c7e5859f11963f240338fcb0b4622ec7ce88bf0f7234144678439001600240038fab11660db4447836f1132010419288b707a63aec4698fd308ba12627e9c7b91fa31b447e7c6d50ed2093a7e6c2ff1bb93f2e7d588b3064a22dc1e9806706221efc7e587ed1f993f2e03387bf1f5622cc19288b707a6002c004800706da223c1b7889906223f2c3f58fcd95be238a7e5c8cb001600240038fc980323f1e17f8eca9f8b018c01380251f8705240a2810703ad3f0613d827f05ba0c327dfc5a71f7b0dc43e14fbb847a09727dcc71318a53ede554808909093ed617f87410f193ebe1dd83349f571ee468288cf00ce3e7445f8311001600240038fab019a22ac2d387c506e2223c7d6c3bb185d3eae1888cb480cf0024003800b1f56226c0338faf117e3eb444c80cd06220cdc003800b00123eac1dd889a9f5b019c2dc8fad0f7d3ece17f840a9f5b0024003800b1f56226c7d683bb06e2223c03387b90fe2006468288cf1f631c4c7b74fad80ce16e40038027004a05240a281d102213eae7d68fab11553ebe2d58cf29f5b0c4446180fb064a2f8445b4fa98a8e306a666c36f11552c8e0a48145034e075a033cccd0bae232c46180630016002403380070bf217f467985af0b6622ec44c8b230bfe180c4718fa9195600627d4c7eb1f512c8e46188cb199a175c03180670bf217f467985af0016001c00485b3113222ec5918897194f118c6ea4b2391862c8c4718ca711861ee4031800b0012001c36986d10466120c04485150a1e17540b383251a8a226a591c8bb0f72018c00580071f5a1b4424180890c56143c3f48b230ba93eb60058009000e1d9462180189f53002c0338a95169e1f943b6876b09a602340d785d49f3f1c4c00c4ccd999a22fc00380090016232c46187b9005600a47d48f9f11563eac44d83bb1f5a1acc4674fad8622002c00480070f820dc4617888e9f570194031832506de0f346be4f9f81f6072c7cf4fa99196001c004800b1186333445f854706221ee4032806716961edc47187eb1f52233c39a86770cf2234c453876f0da61be437d86d105c6143c046829f09a20fd431687e89f531ee46824fa78376191a7d2c7711b8d3e8e28885d29f4306bc1fb4f9f8622002c0048007023a0d8c06683d311660c944444f9d8b3233ca7cdc627110d3e660d581d69f2f16542b64c0d842230327cac7270e4a01ba7c9c23d0d020d9407e88029f23039c1aa4f8f80d601a43994f8d88ca119c5214f8b82ba174a7c4c53b09713e1e20c848a9f0b3d045044f838c0237527c0c0fb12f93dfe0c383a29efb0f4c4e24f7b874a0ad41e74f79862632d27bbc39f056a0e927bac8f5132d3dce57e83a305ca354a7b8c3bb1edf083c7b5486d8a5a21b444141c5877e07142054f6d86c63d641ee88209ed71a847b4c7b306693d9e7a085e71dea173c48a85d29ecb19a433981ab03a93d7626b843c9c8f2524007800d11ad2c7633e83170f6d29561048a5490eb1a4472344698cee1d0423486c0891f00d47ae44698e821f3c280848f006a1f4458e81a30cee1c4c3c8878b1042201c44088750d3e140420784d908d2180c2964f638b32162a7aec8171eb9123e3a086770e261e2c247869e963b0b5458e4f61835a042a7afc6930d2a229a7aec5011eb7068c5204f5986c60b541b24f578a9a117c2c04f5581820c6419b46a387760cf419a80c901821ecc18b86a10d461c6c38e842d14ad2bce2b6856f03222bca7a9c049096d298633f8a609b8f1ee46e34f51801e004401c4f4f8eba1b4a7a6c027005615ca7a5c5910a2a2cc27a3c4510d5d3b3e04b80911d9d39ee05880ea875b0eb44c983e911de24ac1d883150fa63cec3e88aff0e760dfc1c0819f00f2218455a842983c20a9c14543ad800210a478c83ac9c1f031c40143ad9b52246c46c895707d2383c2d583ad13cd383e4ab88d91236383c1d6c3b1062a2ad419b83ad06fe0e043e88aff0406031c0cf82d3104a01e440188611cf5383e4f383b1062a3d1a214c0011b5228bc7a583d912b6247c1d883151c1e2ad419b83811e762bfc4f48203033e10a45204f4b87d228bc4ad891f07620c545038e0f066e27a405f8f409c1f0ec418a83811e762bfc7074a6b8d0a1a1c5354f1b8e261e2a214c82512b6247c46e85a90b5a275c4bd80c11e36200c29384291ca93d2641c819c9e8f0cdc05f8f4114093d162a3898496132c245004f43883211527a0c5e70ad93cfe20f850f0905307e1078c1e9e7b187c30d8e5e8f23025c3c84f3b87d61d243e84f3988722f2a2fdcf390136027c2fd86729e73026c04f86709e6f00d40188580910b1cec3e840459042203c022405b80b6221279ac68916293b8e264853e84b716a42f38ecc8003096c4d789a300020f646d48603133e3bb477189649e5b118c789c6c10f62) (ReplayFast.packedGroup 6 0x3e7639b87411a7a225a7cdc35506b20db41164dd38d221b620f2c1e504893416301864494ab10ec2198a5491e3075433745018b0214042bf48e3955e23c44714c3b841a238e1028a568673082418b833891a703ec08e489f819a227a467c6910ee63f4a465c76f0fc5230e3cb866e917f16d43df43b7876e084419e48bb8c52163a459c4850b2509660908259081122ae32f85ce914b11a400c489f841e30ec3d98ab083cf1d2c3e8419b839604720ccc5db1fda1ed45cd40678b561fb43e140658bb6309a015c5cd0053146437c40278eea18ac3f440258332066c3e9401b85be0c32004c2d50011002e0f381df066900261658402800f002c0048007118e00944598067004e002c004800700520d5c1ac836d06de0e9c44788990036006417f802b1ba629a4465402b8016002400380251166019c013802906ae0db4447801b00320bfc1ac83a70805006e03288e307be002c0038009004a22cc033802700520d5c1b7889906b20e9c4558f9b16920f7c0058007001200944598067004e00a41ab836f11320db444788ab114a227c015801b01f6180c305860d119616ac2da88bf1176151c0208c9311a62df4467836706c608d411c831f104a2fa440140659156019c0138029004a22cc1ab87bd00ca002c004800711860f441e988890fc633dc3f28d050ebe0a840d883a49187002c0038009004a22cc033802700520d5c1b7889906b20e9c45588c31f3723a42cf8ff691bf151c64948c38016001c00488c3112e00944598067004e00a41ab836d111e08f41b7889901f60d9a461c8ab00ce009c014802511660d5c3b288df1186002c003800906de226407d87bd1aee33361e88ae691bf002c0038009004a22cc033802700520d5c1b7889906b20e9c45587bd0b3e232c0e58ae711b70f4420248ab804a22cc03380270052236c47183df1156232c1ab8359074e101446f81cb19993d360b185ce91b7236c2eb8f4d117e176c7cd48db91b63e6e46588ab91be374c45548db800e002c00480251166019c013802911be0d5c1ac836d06de0e9c447889914d2072c17f84050c8e236c1e885ff0fd61f926e9c3df11c61fb47fa48ab804a22cc033802700160024003802906ae0d641b683a7111e100c17f8abb11b500967cd88c3004a238c6e98b4b119507a633a87b6811b0f7c031c31316bd00961988dd3000e002c00481e9111240247fc8f9d1156019c01380252002050409f87bd06e2223c03183bb200a1f8c3f2839f073a14640d8808ca00b0c4c01580292009018e198806500c60f3a802c3d106c208f44698b7d185e233a800cf9b11860cc40328063079e40027fcc06700ca018c0eb81a91ff1387e1db8e1e97830edc5e083349ff306947fc4cf38fca1fa43b287f883d33e74455800b0012001c0f488e719e616cc4634cf3800e002c00481e919e6239a0f4c3d31f3a22ac013802503d22ecc07a9005175107a67ce88ab1f36230c6e988cb11be16ec45d83d30626379c1b180fd0a8e0ea4452889f0036176c3db8177184e303c0f4837f086a10ac153c2a714ad3e6e7ce88ab00160024003900d1f35400e3af87f89f373e744558dd31f36041c0318025004e05047cc858e9f8b166c2b74f9b9f36238c1ef8dd300c6075c8018bb29f37002c00480071f363f12793cf270085404628086c0a0073e744558027004a002c004800701ea40340a04fc59ba6018c0eb8f9d11560cc4032800b0012001c1e790031f8a40362d388c69f8b374c7ce88ab004e00940058009000e3f140a080f5118e0eec7ce88ab001600240038371111e2fb6189833517da0d7a6e9c06500c60cc41e7900d11c6001c00580091ba623a430e8f9d11564064808900380ce01940058009000e0f441e98889073a400c3f450198b42009c01281d1020e0502806c0070012002c1dd8f9d1156374c47485a10626009c01283df06c603d4806501790aa091280ac29b0e01404e17683fc9feb019c031800b0012001c1e883d30fca1f8c44486210c46185c7fa408d85ce0232807c29b07e60e926e9d009201e238c3f6833100ca018c1e7901100ce018c0058009000e0f441e988890fca0e7c30b8dd2a0230eec8048f9d115616e40138025080a06ec0a080f51765403e7ce88ab201216e4198806500c60f3c7ce88ab07be0eec0138025200240360a081bb0809402e19a836104ae2d32804c00b0012001c4634e6187723982803c60b08c215f2802c1bb02812ea61e98ba8a0070b9c0468775054140062ba831300ce002c004800701ea04440d6836303660f4c1cf88889fff069c0884ffb8866200a7cec0070012002c7ce88c69ff30f3c1cf4f9d8626002c00480071fda3e744734fed87762e527cecff907ba0f6c1dd8fed119633cc7ce85af11863fec45d4ffd8c023b527fdc0fb0626229444f801b1eaa0cd41b28f5703be1ffc42f8a4108c237527fcc3bb1fda3fde64788ca9feb374c04682e707493fb618983bb1fda16ac7fb4fed800e00240058ff51186009c7fc85d7173a3fb44734ff987760c4c01580270ae63fde5ca88be9feb167c6798ff1117d3fce1ef8ade9fe30eec7f7c31317293fb67a088869fd708f46a24fe9849e1b4a7f3c75110413f961f8836303421f4a7f1c3f101f20d8a7f0c6770f6d3f7e20884be9d8b18147624fdd81fe15fa7edc681150539ae2e688869a97)))) (q (q (q (ReplayFast.packedGroup 6 0x2a4a5b3c42716cd32ee05d8cbb211f0cac43e508d877a100a845c4fb0a0a1e2a844c3df14e5421e26785cca10b0a7c380484190820732549ca930cd5420e18d8be0966b033459a50818382191a83fc4210909418605b85ce9e2b10842454c3986260cda200c40112b930a60b283a29847134c8304a938c2621ca3fec5690ae2036c2e0405b80b614ba200c09f013201fc1ae8a9308022534344868d0ffa24e478585a30b6a24f44a0848b1292151c25a8c09884e2e862ed85588ffb1ff44ac8ba1129210044a6868912a21a2c6848954974310044a6868912a21a2c030807f0d1a134c549835d00fa01ec2d5893d1812195483047fd88022534345868906ba027c04e807d00f601fc3fe89490fe21eb461487868ffb10044a686890d1a01fc246848515261ff44a085990b4e24f449485db174225843f581cb0332191c49885ff182e164c4968bd581ea3afa5d0c06100fe10044a6868b0d1a134c4aa868912a20d743a58f148ffb10044a686890d1625544a8809f013a1ff43d687eb191a25823fec401129a1a244a884630cea308a376c0e10ae110065498675080225645ea89510ffa16642d789411272118c61c807f00fa01ec3fe806106ba2a4c34e8ba1173e1a6434b887d01661bb261cc09f013a308c3d447fd97aa1a74549809f0132018449e907d0ffa24e42d18c3898130d7404f809b0b3e19bc4a085ff18791ff65ea895108022564549809f013a1ff44a08c090a8e118c83f875f0dce15f44b087af0c061fc44a4507f813e02743d487031a011ff62008959152619d404f809d0b3e169c4a4892920fe1ff43d4870317251ff61ae86f10ffa176c618507f8cea25543848b9297ab2a4c33a869117aa255278ac7fd0f9d34863de827c88031a74549835d00c234844988f15080241fc83a9081127a15c45cf80e10d321a5c43e50819e2a1004389907f210224e283fc69d1526027c04c80610b5e41f461ccc39084212d2200ca930cea100278aca930cea3c544a884018d22100278acf1515253486549867508021a4469089511e2b168c2cc8939196624f260ec7bd04fd10064aa8401183934864a0895106621a7433a805f0d321a5c1188d211272118c3898c53125a321c7ca4d218d3a2a4c2d78c38974316bc83a857095270d745d0893d0ad234844a68a9312b2109c33a8c7495270d745d0893d0ad21efc04f809d00fa01fc3f58a93129a1a2434586a920fd2a4e3df87f112921fac4b0835d174224f42b690831e2a2a4a841c06106ba2e8449e8569083a1a743df87f112921fac4b0856d013e027403e805f00fe3c5443e86990e6641fe3c387a89e2b01f403d807f01b603844948ec7039631ee1dd83df08092e863df835d0cea027c04c807f00c2154c690894d20fa2e844ac87eb0fe212ec4b089491272176c78a8c7b12a230f45c989410e12255434c869710fa12142c88105186224a263dc09f013a017c03086910e6631843d44ba19a42253433a8c7b20fe2e82840c675172541fe03085531a4241f404f8099097541f620e84589e2b01f403d807f00c217fc83389410b16163c3fe842110e6134c2e78699016e21f263dcc7b1a431a2c4aa868912a21a343df809f013a026403e807f1e2a25643f587f112c21e1c3d489490e961aa425d8485172e1f3c69089409e2b1a2c4aa87bf06ba027c04d8f15129219ac3f685ff1842258283dc1650ba53c5634589550d12254439c809f0132342449c8f15097141e639c90778e0e30aa83ac41d08a941ce20e901aa0e30d74614506f9a76093a836c6890f7541ae04d809900f6419211ac31d046a2f3a834c4270d5d419e04f809b0bfe180c3358948a0cb051c0a480b10221418e297864aa0c31734439505f81ce15b282ec24904f1416e25c8f87097541662458421083e1be282bc725088e1be428b8424a0ab1c14370457b8f6a15ea661c9c5198626fa829c01501d9414614e86fea0930d5c1a9818d2091413e1928353209b0f141e3806ea0970c9c347835706a61ac4359818d09de4126161806ea08f0a6c1ce82ed0df541161b6836f0095410e2df804b0969410631481610b9d40fe2cc8568a07b13c40c8806ea07711e45638b150dae36540828695007540e629d85a90cd140de12586d297d71c6c5f55035998e2b1c0da810aa0670c9c1949000a0630ca434883271a7a0c946e3841f0da140be01180210d4d3e8e7d185cea05b24a40078011001a2262815c3131fc140a61898360a04f063407550258e7226a2811d01f06c20d8c11e80fb12e940864bf89a711ea266280fc9f31d7626d2376c6ed0ba621ca7cac09d013209e279ec2fd14c53c962078f24800f001c79e4f51800e3d4272fc0071f292bce0038af29c7f001c72f4dcd800e37326edc0071bb5020e00380829b3f001c6cf4dcb800e372a490c0071241020600380808073001c01c4085800e021201dc0070075370e0038dc2807b001c01e4d3d800e34f2397c0070e5d2cb60038b2c9aab001c6aa4d07800e341a552c007154901be003806e94cb001c53243b791ca023c4518339819a072c19c83b7024638fc4088046985321cc04f809b185140760c881870741406e2778454a03316c4075500d8b620502800c0072001402627084d0a00b0aec18650018b32370a7fcc18502cd3fde159829e9f3b001c7ce4ff58e7a20927adc4fb1eb5) (ReplayFast.packedGroup 6 0x2aaa49cc3df2051048e091895c8c7b07dc127457b8af6306a091c63d04b22524496809f129a338449c89290082072c1ae8123024202fc07d8cef128118f61ae807d00f601fc64185b31d8e0eec2b683130c790ede2ed8cd8813f427c6268ca30692308c4968325126a0edc4b0895d013e24a45ff8b550fd625667e6895897ff313465180bf013e24a44ae8c83127a169c2dd8bff1281328e04f892912ba31341b783290136026403d813f029232862d38110989b01fc03e807b1d8e0c4434e805f0776313449a832b0462308c617892c9847257404f8929013a02646114c4d87760c444ae809f1252027404c8925066a24b41008c2386e209fa60ec1f704a52f460f7822c977f0a7437d4b9f8b6215b25bfc36b0b62039c6af4b7187a63b924aac4671f050fb61e883ed0c8d254612c894903960c9449a83ab16e124c6202840b059a0c0204fc93112b20edc4b0895d0fd60edc4b0869d013e02743d6875f16fd24c64aa89510cee1c4c34f842715f6080412c87890802027c04c8b9f0ff20d743dd8931125a2efc2b4893d172612ec49c4bbf813a026460e4931841e24c419288f512692e7e4ae895512a21c4c57d820100fa01ec03f8bbf1d8e314c5cf892c977f25544a886770e261a7c213809f0132305c496823d215e24e45df8a3d09652efe213809f01322f442d78941096a24f407d8bbe973f3e544aa840100fa094c570c1f70f7525564ae89550622427a4aac955127231344a08c2317712a4e189836492ab308c34e8ca3076e258412c89490802017c030848d15262564295895d215e24b4650873515c2255433c8cb1127a42445cf8cd50da12e7e03f848308322e7c2b44ae1880201f402f807f00c21dbc37d86f90da61b4420f82491d1a120c43e84d102ca2b82857c04118652a4e1db896115262572856c32514d92a4e3f58a92984708cc2008c230da542ae33e81df0d41308e1db8961184624e412c89490e6e1d943b7895912aa42a629587050f15308e61180fb128231344ae4c238466308c4ae893d080231344a086d5177f151c5df4c2388020edc4b08ca3013e026403e807b00fe01844ae85af0f7e12ec36987d908821dbc61150a78eca1b4a16ac7570fa20b5483550a5862629ca851c01501d542862d987c485570aac1804ed58c0e3b52835c6770d8532863898ca112b140c60f6822c876f0f7c04f809d20620edc389895914f32f643d443b7a0620edc49683df14f2255483089590fa2027c04e87370f51418639d8c2aa0631a7402f80610e6629e64ae83b7125a31fc49883df17b201ec03e807f14f221ca63fc20f188f0c4c7d74bd98e6e1f4253cca7906ba100402e8015099e173438085d319ba36ba53cc40117b10ede34e8401013e027404c807d00be01841db895916b21cdc4ae87a90e6629e4498836d04fa311c12990310f7529e61ef8a78988f027404c827f03da09f261bc41f090929e61ae809d01320c4c8148c37188e08cc49e894104f229e46774c47813a0264189902914e608cc494837104f930de04e8099062640a4119827904fa08041b88c4712510ede4ae878904b21f2c34e8c7f186e0edc49483710b4e42743fb8b54876f30dc34e8c7f127a01f403d807f169217fc43982591292044c1ae807b076e14ac21c849508ba164c830810a876f09644a4825512720edc2d18ad3126130de34e8c7f127a09644a489410c06151c61b869d18fe24f44a0854707be0dc483585bb127209644a4860308021f545cc857d0e6e254422e86d098ff09644a48c7f2122424e5a58940a1230d74030903f0b3233bc22a84190b2231943e24c7f86ba0f7c200807d00f6017403f85af15a63b1c3e2831306e224a4539894119de31be0758ba3816a1eea12cc25912b918f605f833701ce24c22fdc5ff1b51096631e89350bf61fb44b083d9013631bc04f8259127a16ac33585ff0fa518f631e896118fe17ea31ec09b18de027c12c893d12ba16ac33585ff0f9e17ec31e895512ba1fb43f88ba28c7b18f484985fa8c7b17ec31e9090a13f10043dd463d8e6e17ec6378259127a100404f809b00f601fc3e587f30b5619ac84f863d1e8215a43dd80b51afe423a84fc09b18de027c33584010c261eec6378259127a100403f80611b160cb42b4887d1aff11246bf50678f0a1bea2fdc259127a17ec2d5895c98df0964637893c886b178c21a855884b3257404d82590b72419c4b0835d013e2dbc335509d8136026402e8149028e02c4078506798fe419a79ec2f71e79426e38c82fd0f1941c653f86c4a0cf09642fd85b912b92a4e04f809d0eca1eb212cc95d1526258412c807d00f601fc8384a9392ba2a4c12c809f01360d74337892900fe01ec03e90672133123c76350678bfe419c6d48934a0cf100463b42599526151c494840120ce17942f1895d0fda1fc44b08959091e24c412c83ab18ee24d212cc3df01f60d9c2018c1b0b0214043e8800905fa1d0412c448f8626422212cc08f11ca228c40a8f6d063a207442b8817091e29041b381bf04b2091284bc74907dd42561108358a0cf419c4ac90938fe22572833d067212331fc4b05067a12224e45498547013e02644ae835d0b6a419c25c845d0af9424654985471252100466b894d0ab22e7421389310d66089c100892d04c301041304a93813e026c03e807b00fe2504379895d0b3e)) (q (ReplayFast.packedGroup 6 0x207a676c05d0c5618b4676512d8e123402895c4ef09e215c2894c05d044e2d1435984ef2091449e1ef8a30a24b16246df5123847a2832890c3df06c5447e336867109d214fa826c05d209944767c8835722370afc88cc19107993bde16182c106b5016e3228ef700b5445e0e186050c8d44563498695111d444e02e84b5096216ec02551118b16164c2d2810a91871e544614edb80ba004476d510f8a2644362ea8acd0b9a442e0c39056a213163c883c0b1021544161f9839d05ce1fa26abc1b71aad440e3dc86d51b2a4406175824ea1ff15b42b885a908a943f602e85f10be601ba87dc5ed0ba543e637f86f905ce0a7a87ac05d001e00340088888906b1be487a86fc905f20bc41a50f780ba1d7c6e586fd0fc643d634c90f385ca0a7a878c18f06a943be02e844f1d9a1abc3598d8509e20b0403750ed8c0631a277ec7b9036a3bf2875c50f083e13420a6c05d099201bc2f581570b9d031640b87ff018a053405750e9865a0cac44d50e78ef61fa282bc1ad20ad439633687a10cd5438e0c481d49bf706dc6fd50e182ba0e8a86fc4750b1543763a589a89bf706bc2e748499bf60342413c8271091436e11e8241042543661de82fd0805435e3b587e0a1ab042404050d3836602f2868c7030a3a1e92867d05b04e70174139804aa19b141c77450cb82060202864c53f0cd1431e0008998a18b11a44d550c38c5a3b1a860c7a7217f0ac418550bd8a8e267c31389a0a177168c4a450b9949a266285bc24904f542d62cf858a9d432a7454c87090cf231d4385878b0f1a10cc29182c91d4142ce6d48998a1631d2c62250af8636266284fc4e309a542764dd820f1301424e0d983f6a12317542e6818702cd423e03485fca0e7270438989baa0bb033402f5057816e059a701c05d0fca380c3f0505592ca2dc44cc4c9d88723272828c9ab133a269c659899a9ea301740068f50a04b19dc34f4ff7934e28340cc89749f2b26ac81289a69f1b39cc4fe4f61840208cc178827694b315241048a589ebf137c2ea85cd030e13a42fe44df8a0e137c2a04f5d879617542e6818709da17f27adc1070b1d066e066819a9e8f075c0ec818900920512791c18d079d3c363178e918eea1f82746c2ed0f01116625b84b909ce116271fcd09143138be16f827c9c0706cc54b4df59fda258a6e9c9f113ee3ee44c34dcf85d6147a6e4cfed12d9147e02e851e9b573dc44c74c3b9fda25d220bc7b1082d30362a38df4875b1f2c1d644c18d2e13023bfc6db1b551c363868c0c8efb01740c1806e8bef1df4045877e8beb17d403585f690db025c4364021804230ea52ac02114a9362e01a8f8c875b0cc41d644c18982415a6bfcf351d21335620e8d7e99431ee46c54c6f91a238ba620c67920a930de3948f46980714646e44bed8cfe300a5d6c769206d2dd604b8f5a96231a546e749618d3241424aec76f1ba525662088f5c92a31a34701494d85c63a324a4c50f186d1aa63549072928307bc7fb493d816e3d8249ac6911ebd24b621384b092530174007800d0022225a472cb75114701740068011001e34f243ec05d1621147e0078e3e881b1ac4200c20118b90d76300857c8693113c2b8425987d2379a091d069184d027e00982211a0d02766b1845281370cac3dd409999ca1732047cb530b7d0186030857080ff1ecc5e7407d802603aa03dc7390f1501861a487ba80bb427c02e895c80bf0ec419b405d8622048c49e807d00f601fc02e8013002a02d419680b9065224d476383b100be2e54494405f813e2534200809b0132017c09f814106e216ec1158aa280bb01741928935013a24b44ac8259129225444948b5306de1f143f585a72126258202ec05d1252048c49e807f00fa01ec76383111fd90176091805d01e20274620807f00fa01ec763892d062224f412c89490bb601842fe809f129a100404d809906ba0eec70f8e61066a0cdc10180c7011e05042d389411e461aca047c25912922394047807b114603d4097811117da0f6c1ee83d3126a0cac43e840d0ffe1fec52088150a3e191403e807b00fe17fc2c588730de7107c2e6435d80ba03c404d809900f60d7204ec07f00fa01ec5d68ec70622048c49e83bb013a0dc47f68928813b0c4404e80991a4609fa1aed09d194204fa091c09f129a25741ae8c6f02461bcc2b8844900fe01f403d8bad1d8e100404e80990f76335443e8253065a09e449a8ce184022ad266ac09f129a027404c821b03ee09e2637c95d0246320c5d6840100ba31ba5d6c09f129a027404c8bac9947181c5954c4d81ce2ffe1b583568de7048c04f894d189a1bcc00a844912ba0d7481f8ca28de72ffc6268123013e2534200807d00f6017c03f80610de6120c368876f0eca1cc45a286b11d8e32ee1008c468de7048c65d887d080215d4379895d174633ba65dc09f129a027404c821b20b928ee2418a3a97ff258484f81231976313466a8bff12b9335600a84010f9e1cdc368847f1946257265dccbb19aa24d4196908e99ab09644a4807d00f601fc1f4887316361f4c3798f0c975b089c5d64ca3813e253403f835d194615c4224887d090635d2651c09f129a017465185b30aca32640754ca380ba1f14569837101d5320e2d98c6586e21f12626c09f129a33844ae4c23865a1eea5ffc35d04b225242ff8603128233bc2cc87c518ca) (ReplayFast.packedGroup 6 0x4a32958c5eb00dd4abe4e489ef13ea27cc68489f6a55b0c9c1948dc2a557020c67652a993ca27ac0f389e2a54f063c0c88358a54b0d8c951c9b501f6259a906d20d13554a8617687e0a53f32e42ea529d936627ac1d6899ca53714640085299943a289433b9290a52f326c6d08080a52b02f4040528f89da3a0c9478454a52702240d78ce50ba94a4650e8c75145d4a3e00a928d8baa061c0d78166a51741341ac5289a3de28c2943cb49146548c650e8a3324622892942c8a70032223c83c8896a5070034288907aa50329d492b85cca4ff002c4134c5986523162934c9d3132228844fa926912ed49f651689d91462289c6848a14a4f726fc8fe8d4b137949e62c9858b0b4e24f2935d26b1455330e4de8cc3130149de3c188a29d4f3a9c4d7527589c2106c2295273938628cc1d689aca03f407c4c35271942228345079079131549be4da83ad133d49b64ec89fb187a289a935c9d7142628946848a2ea4d3118c77f482b905622a2933ca2d0e0e28c2932d1fd136a26c44de8c9312cd498e4f289db138e278c6bc89e6a4c30eac1c0525f9a1226e292ec9ab134e496e4cd89a31a1226a292cc00113892f5e33c8bd6a4af339420d8084a4ab460c2c85253a13a2662928d2470ba1437686e89a6a49f287c4fd89d9249b325c513524b9d061732924c9c100be26aa923d2130ad949166d48a1ea48710642415241939e286450b8d7913e148fe4dd8f71130148f64d683131672270a91dc36b06a948e650f89eb145a276479c8a30a42702cc9095237863648d62a38d4aa3bf27a44fc854723bd48ce50f89eb13b2289c6da8d00a46311a4517522f80d601b41e6522d87762692915ca1f135e265c5138db518a548a647a8990a44f30ac4c04feb9446264c4bc8feb13ed48962c28482a41f483c51752238fee1f0a910c32b05d2487e14b81fea43b0fcc1fa800ea4371f4c3e891eb0e8247c290cc2ed05ca1bea90bc1b7035e174290ac9c5137626f423489c0a427060c0b34bf393f6289c5f989d8a4230c5459c520f944a275c5158d7913f148364d3899f135235e44cd520b811602241fb5209931e26f478b89a6a40f05140a3818901e1481633f86c2a40728344de89a71d1225d2900c9c1135628447448978a3ff279c2a389f6a247448c4c551fd936a151c4d951d3a3a627828fdca2d0efe287a5f6c46317d947e68fb87d09daf3b5c51551f794321d2c50b51f58fde19a28a8c36d22a147ce1b68352a3ab47544f851f1941a180c4f951ef932e287c51391ed9f7226ba8f5ca3113ee180c50851e9944e28344f98bf71441479e6e08976a3cb288c23189d499cf339c50c867f142d478e23489a4a3c327ec50a806513d5477e4f48ba1142547764fc86031425476e04591d981120ff28ebcfed12e547563018a0aa3a7176c50551d186a60d641b580eca39f1a3c04d51cd935a25ec85289f8a397139c2294f9d9f3a1d0439d8935112d47261928ef4a38f05740c683a2a1c7438c33551c594fe0d82452c8a51125470e03784c91b95470619286fb0e423554870d04d21c146fe0d981ad074946f617483fca37706b405b8110a37317bc67743e78ffe0f9a8dbc32d07490f9e1f283e7148146d634485910b1e145483f51b384761d3c36151b18c3e186c8bec00f22f929665588eb50abe29642ac51af9f4646b667285d2a3571d843b18f50a353309c4f650b7843242da5bbc53b16ed469e2d4918aa34b0c8c3db51a38f760c9c194803ca3431ee41ab519f8d12467610d8aa296cf1e2c5b38494a337166c82f4f278392072c793519981ce3f128cbc6890da5465623c86d6a327460c3685191879612d28c7c1050179463634488e4a3171a2487750df8b2e437a8c4c56f1b0a03aa8c3c6550ca215a28b2c01108f6459289fc779227d461626786f8a30711fc01e5181877610128bfcdcf0da945f60068011115d45ee3d687a5057a0c2a8bcc4cf21f145de23f8481001a00f28bac011001a003c474480f901e011a8b9c27d04f60ae4186517180de11442b4516f80d6062429f866aa2db1a543498038a2d7142424151698b5a43f42b65167809e16f40a251659bc2164a0a6c6190299458e3b19161860e1ea28afc1f703e209e28aec329064e22ba8adc0fb03353f9e3a98fe6a2b333bc81f818d09de01ba8abc5cf0b9a0574264806e904f0eec0048403066a2f0412b8245104e085235ec3df0d7a1f428aac7b70d0231c21d9c5af18210e0e1c3838306420c8c1da83b314ad454e10d86b2a2a308641a94e098da6382436a514f8532003a8a6c9871c3a25b28a5c6350fd145263bd87e298af0d4c62b8358a28f19e438486e2a28b0e5c87951438ec21d8c006503d81b62e7a02ec05d2079411602e9044a0930174824504f80ba413a821c05d2085412e02e904a800f01740034e5f80ba397a579c05d15e5373602e8dcc9bb701746ed4dcb80ba372a007c05d001d003602e800c802301740084de180ba3782397c05d0e5d2cb602e8b2c9aab01746aa4aa180ba2a82552c05d1549012e02e804a809b01740264a9780ba2a5a037c05d00dd299602e8a64a28315242a58a7ea27f11dc36b513d80ba147c0068011001e00f436b513b80ba17bc2f6806ea273039c89bc18b0ad94476073911ca26b0afc11851338d2a1a4c46351318d1a1a3c463512f85820d6240fc05d0022))) (q (q (ReplayFast.packedGroup 6 0x4b02a30ce8527fd517e826832527215176a0693dea8b708f44c25459a40a1b1c23189d2a8534a2c19282b32851515e4c78a2707be408aa2ac2472641514e01e80390b1951469b49286a89f1754a1d8f77065a495a15ac2b50dfd51364fb89ef18862722a25c9b1136630f44de54499b1e1a7aa23c9b1130623d44e854459b5226e2a21c2e705c61b62a20c62b0c5a4524008543f945626b450e8995287b1c247b8543b86560a441d2543982ce484c7fc80691f3549861e99260a86f18943148010a5a3166496854358a321e0aa19c6150c320042a18cb4924714fae9f58a0ea4db2d249364f0f80d63c3a8eec9c323ba36a297dcff925f550be5dc896aa85b0f4c4dd4e338e0a38caa15c99d041e2612a14d04d0739509e77c802b26560042a12c9ab13ee279c9fa8b9d12f1508e3f58cf6a84327d47d48976a83f07f43dd541d87321bfa66eccdd0dfd506e4b085cb27e532fe3dc85cb197d349e1958d26a0cf020c8335419831a02f29f9c32b27e5505e316832d02ca403c9415415931e1d2c4c85413a5b61f3aa08c15d079d503e2e685cf09c20574037540da5b62d62a05c163074950265a4917ca80f1a5404d540586561a5490f824d001d500e14881fea8030cac9fb51e9a3d2288a9ffca2727fb27644fd8c9312f94fee38386e2a7f300644478c1f114d4fde0418085010249da9fad39313cd3ece5148fb313214fce14e83a4a4d31dfc93451f987be47e2920d24114354fc6228928aa7df370c6cf53ed99ce363c34f93e8a7d7176c4f253e99b1e285c50d93e7931a0e4c50c53e593c6261485889e4a7c7058c30c85d0a7c3278c9968558a7bf289c9eeca31132e499e51692670725487e90f800ea3eb185c8fa53db8ebe470a9ecc961010a4f5e37c932b0f09368e0458da2a7ab4bdc2b653d38106021404088a4a7a311a44dd53cf875a26929e6ce8325ed47b68f68996a4db49b44f553cb93824f263a08b58a78f26044de823d0d8d4f165fc897ea7874bdc8d78ce50112484a9e0c53f0112142c9285229a4522882633d32b0056319a9dfc9c51eea289a9dec1f10f754eee4dd9253137a2bec4e053b9942e263c49289a6a76f264c49289aaa76b288c9d9cfcd131d4ec647a898ca75f26ec4de907320494eb64e689ef275735e45074feb9fd626aa9d4c9d320f2260a9d3ca23274b23d44c953a3936226f44da8d79137d4e86006800f065d4e7e47a8986a73b279c4c28fb913394e6e4dc89b300ca26d29ccc8f513094e5e99689e2a72b23d44c553938bb628429c8c35906a60dbc076538f8ba63be465c48398fda20e29c6d2c11a3a145c242538b87560eec4cc538986362f8a9c3c3df191d4e1607d8e0aa707283471689b8a70326fc5078eed12ed4dfe1ec89b0a6fb16b482f537b8a2a12129bcca4d13854dde30985cca6eb27041d689aaa6e726fc1d689a8a6e302dc01c536f800226e29b6c9b90bb626ca9b5c3d913794d6e4df89b1137a4d6c4e05365836a4d929b4d1dd14654d9e0d68592a6cb06b42e84e859d0a27aa96ad2d50f9d4ae652692b913714d8e2cd893d0b254d860729168805713340154029899a00a29afc18519714d7626686150b994d6e6bc89b4a6b3173c2e9862b19c94d5e5068b4113994d56026837704e94d4e4f98c1b12e94d464b58e1d13094d3e4ef89ef13462bc44b8534d9f66263a9a5c38507020b441455349a63a01ba9a3c46317b94d164da934387a6407a9a0c9e313b62e644e3533f9386265499ec8f514494cee4f785db13b54ce665c87baa66f0bfc4c6533591462c4469e5333848603f46c55331816200e2997c37912314cb62ed8a0ca62b4c544f0532b8df20b9c37f5329949a26ea96ad2d50e8236a44e052d59b5226f2452c00d11493ac650f8eb125a92296494800f114a45f214fc6fd01160a7a993c42725314c963bb8de4a6474c0c0415321842e07fa98fc1d720194c763bb828f0df54c6e0b08080a6331fa498885cca62f184c2c5531593ce11a44f15313864e2a1a988c51319c94c3e15a8358a61b186430a800ea6171dec984c7f90fc54c1e1d88384a60b16440588dc2a6071a648a786faa603003c46352fd82ae058497e806ea5ff00044e152f78b9a4bdc2e952fd9cda020297dd21306b142be18990aea5f327d450792e716354bde0d89212a5eb17fc979ca331b52270a7ffc149123a3ffc0a252f1938628744ca892513594bbe2e8866b034a4942976c59516154bae1ec89baa5d33a0c22a84ed0b994b9e1ec89bea5cb0de41aa52e3801a059a970c5e717054b7e515877f14394b7682a89a2a5b74b6c3a0873b14414b6e511874b14514b467b192d10b214a6e17282df058928fe20e841b0dfe486451f83970baa06dc94d5291943a28ac33c9290a5b30fcc3158010a5af0a5437f52d5943e31d451852d393ea180c50752d18c4a3d42949c1b725254b3e3dd92cd865a0cac6e152cb927a163294ac7b90d324a52964c62725822a5c3f051cd87a24732963c62b0eea3592962c00d118d0e261f9830f07114b0e852897aa583189c2c5528b864a4a2a95fd219052a1bec37f84cd0f094af6006881e87130e243dd43938e7230aa1c4c39307120b12601c017251a300c0db8010a4df49bc4fd52bb8b8a1be428c8784a5732e5c4da52b7865e32e4576800ca56b4a5c1fb52b3a54e17f2946c015099e) (ReplayFast.packedGroup 6 0x55de3459496a1ef1d7c38f90f72aee1e92adec1a503024b8aaddc2292276524aac2c3ab2b0956e6261806eab6f138c2ea55b59366516c6f34ea59d4a25faad9c9e328b650baad8c75f0e3e56b2ad7c5cf0ae206bc90955ad8d16486437d89410d694616676876d07e64614a0b95ab865a5232ad4c571017e569aa36c4cd2b4251b452855a7ab0225eaaa7c4cd2a9d56966298994ab47153c3028a7eab433554a4b559f8bae173aaced58313f1469633b85db29ca10e45588d010ab2157c38e87b50a920e041bf816f03c24692acdc94f2a4e24daaccc00f0022224aac8d591139d52362e3948caa531d34a945597802a134aacaca752b27423ca425591942e278461e89f0ab1f271c4e4899b2b1b151ca9c558b937a26d44d891fd173156264f189db192e271aac3c015002e108c6524c0ba5c60044605558586360e02ac1c54717a556060e588d2aaff0fcc6ed8082aaf755ec2e7557d81be15c2abdd2130ae155e614a9570aaef55dc315853ca1ef01ac03690f6aaef1d7c3f054278d2e133ca135575956a4b72ab9c7bb0def059437b8c28aae31bec3dc83a4aadf1fbc3f054ad80d252b2ab6c6270fc143de87b806eaad70fd490e8011001a239aab4c9ef1dca26d2ab3c105007143de26490f6a28b1f748a285d4973f03945cf42cb8e8a41ac165878caacb031c52a5563a5ee15c2ab0c677155e295434f555f9dea15b2aaecef5235d556e14a8c28aab3059404255578b6215a2aaac4cf0105554e15f82bb04e955460728f409abf16dc1b580e303a6357a259c5410965553e48094fc916f059419688b6aa9b11a450852ad80ba455a68fcd1f255947468e891c706b1552e23489e6aa9311a44fb55478152034a774c7ab1dd21bf2a9fc6250c5254faaa2c5b120bd469640a8e39234a1feaa8ac7212a29550e11681f303de5442a01c32b280555066aa9518aa7f54648be88af053630a2a9ec32b074554ee172839eaa730c543db5537851a0e72723c0111c8d54d66aa87631bc954ce61f8c229d9f24ec21c8eceaa6326e418a89a2aa5f272430189ccaa5b251c307552b812e024c32651859bb6461446387231aaa133c89d8f8aaa532a0c3625527812e024449f8463093554961b5897aaa4708249a5518f97d61ec421a4ec387a22ce245bc0db231d077e21c867729ca176c680871d1562077c2ac43838e6e29320efc8b70a92077c0f0906b0f9a14141c1819f1d85296621c867729ca176c680871d14b12f6e2af8559019e2f6aa84c7232a1154861e28223064a0d4aa8fc9a9076226faa8ed4a5114d546e04284d29d871ed42a588b703be078483587cd0eae0e1c1bf881b02e23b0aa8cc699292e54640075179802e1a5c8bc55198ec64c0aa8bc697099e2402a8ac4c912c1544e264818f00dd528e47385db11ad434e19694a321a60032a88d0e109921bfaa87c697099e525c7e99474aa1b43c4037550b82ba1752870c32521c201baa75c53929d554261e28309052a088c162452f910614baa83c3130f6d46166ed88c70d2e4612a82c165065a528c57783a50c520a6c0064ddb8d320cac6ed5503865a528aa80c75508ce1b02a7fc3d10fa514be520852f03861922a7ed13b22ad52ae34b84cf295553ee39084c90a6e112c2f684f2a9f3024c04a8408a9ef003476d54f589f21b02a79d04d064a53b61cf839d02ba53b2a78d4e5102d242634b8908847708ec3ab906aa9df0254048823d04bd53b614a806ea9d71c8426494e98bd213caa73c03500661b12846c4c909e50be617c908ca92b16a4a4a4bd185662f42a72c43b0e361a7aa71c15d0b9d538627f8fdea9bf0ee420254dd834a536e0c081d4a073179c81c54d981ea0482a6bcd8b0d8153565148a0f1c361e2aa69ca4d1381534630c85cea99f1a2c26794b1210e53362ea81871cbd28de2d88a36a9971a043604551800a15421ffd4c122760ffaa56c0e92959532664d8888a98f0ec418a837e9f271a0c7c954c58bfe455a5f8d2db0fa10fc633f87390f9e1edc2a4854b17e2422c3e883f114fd530e1ef8a32a98344ec2e754b587ea0fcc00694b4a97f134c83d54bd938e176c4e65283a50629d2a5dd4a10749522ea458a4ea97308f481454b78c56435aa5ac3f307ea207a969c7d323e2079c96954b386560e941778163001d30a61968c28a963133c21286f90a2e4f5aa57c961053a07fc26686fb05d61e12a56d13b0ae152161928165290a29d2a55c471084952a6998856ea94f089489d54a58b9e17340ae84c500dd528e0b28a751eee0e7c2ea913b2562064427185fca9430574a3d50198ae240642b44a47948e0212a4fd2b122ad3f4e3b18fd2a56317a4958549d9ae60e82a4dc9490b2552660088f511165525e26687610df152562f38568a92715a42b880e70b815246192801302ca29d407094850bda08a4945548f8bda4a2aa46cf772275522e2658084a913132c008508f80da423aa43d477007a164aa42c5d509c64134a41cafd0746520617282a0a8ff200c42e547d8b161684085547b857e0f3aa3cc5d502ca0a44146803d08f651d2a3bc68d0d1e00e2a3ac01102c617528eed1dd14652b2e5128995143a2b2c4d654738eda1f9aa38c3bb135951be30189daa8db061c2ea546b8c022a0aa34c3e91ef9519e4c389f313ea08f49025379a6f228caa32c9df0a56271aa31cb070cbe)) (q (ReplayFast.packedGroup 6 0x36a43018ee512d95b5eb6a96d72db3287c7428cd713b15b5eb6696d507d23d14b1a84390ab20eac2a388c1127e240c8d256d593d65b4e5ae89daada35b2c4da56cf941628544c590b1141d5b364de8a2723e236a2b24d64913dd5b2e5a589c4ad935914b63ca1f1d0a19dc5e9564596ba5912b62cf7d13b25b0e1d591a4ad8313c427487aead7f00044d956bd936a27bc744896cad77118c64e56b9934e26744d28d01133559beb378a22a74f4e9c4e056b7937626044cc8c1f137d5ad660396b0ad6730ac4bf56b1802a57ec2ea56afa24e4802b56c9bb134a287c5058eeb12e55aae7448968ad5300044de56a78e0a41829e0c3b11e514bbe9e092eead4b278c9cb8cd8ad474ecc4de56a19856263a72cc5690ade44ec05a8e59043e0cbab3cc9832cf2261ab4fce3d135d5a762bc91548aa308242a8569b991215ba5f0c0f5215e2f849dd5699933a314c4c25697ad2a151c38986770f1a1edc57d86c3062a095c4bf4f17801a224a1f2cf1707ae0f92b4acdd3133d4ede9db89c0ab1f563c466890f13c226ec4e789a5141627c48e9854708c60c5461e86050f6e30542c086812c11563eb288d1b2c9e1c4cac78d011361563e33b8cb32b1d5a4eb49967f16415a4e51892db16414f3e2e785cd129249e28f6d69327a24f3c8f68a1ead274dd4518566f93ce59bc50d5667acce287a9e7c469279d59c66c79671143638fe4e78e3f14155a461748252ad1f5974b2f568d94361d0450f568b8b72050c33287c2853f1a64885859320fe145c14f5051a0a22692b44c4f10e695a1e4ec8cd913f55a164f38993143625e44d5820f15670334559568393d627ec5ce897cac1b5834a3356818d1e18daaa9c081010a020c6054d93864e364c3dd81f92aa559a6b3487e4896700f404284b2acff4b6c39c8a2cacfb179c2d58568acf7061c65c53a9a75259e66bc8990a9a72794a6989c6acef23d44c152b581064ad2b39d3a51381534e6bc89da87e34f7c96d83f1216a1174a698c5f24bf48a44df43f1a5b6534c92f88b9126e271c4d889d30e0e0c6c1f8525fa5b6534cb39925f2ceb4b6c5265673949a26faa67c68b2c3a533c94b87bb0b4e468c5548592813f0c9c04f5671a4fa11a4aa5966f9a022752b36c43913b1077e1f481df0fa559ae15c82bb06b159a63f0920b1d19599e4f589d9087236b2b32c463177a25ca994ca1b143e1d0499456638e2632cc45c88fb126e2724062966185fa3462b2fc9f723fe47945de8978acbb11a44f58cb313b1596e2f485ccacb32fe44c05657985626129e8d3d1138959569df84692749594e4fb89e716f6284208bc36d2ca6273c50d89e11416474c4f884630a8e14ac2ad849b0b02193405f803f01ea045c0dd813f12e556660069598aca70db433b96512b06346ab28c9f7139232cc4ed564f93aa4fd466c4d1b93be279c4e3852b0e26118c57d849b163e2fd4100803f1a350816102964d8cee31d47338433063e0b2c3ff8ac3175e2902b25d399268a592633b9582a7a34f444e04bf7943628645058bf713e14ee69dc89bcac8f2d2c4dc564593de590e776896c9fff039c1b785b31ffd59062a3963fa15e1edab1ec987133e0c54617563b936a26049a389b096ab16e45aa563986a60804558563783da00eab1ad1d51b513d16a978da89b230eac1ec8b1b118224fc48191a513b52b3e7a28986879b36846c889490baa17340c3908f1aaa0f341168acf21f15876b0e858e9b2336847ae859324f2242488585cf2662132484785fd03223642b19c98d11ea26eab18d2f90e964ae2b0dcaab2c363d8ab17c43918013aee1f48ebaac5b180c61e562b93d6583c5cb56299366589e4f5960f149958969cc89b2ac470054085562187d226cab0fc59f161658762c5961b9292442ab0cc46317ba2642b0bc9fb0e9627d2b0acce71681584e86e89aeac23274c3a589d8a3ef47dc50f560f93ca1d2c4f5560d9682511a062c31b0cee151c34f843b08661b043618d2d08ce090c54180c51481582e3f087e5221e3a32885c5cd22161752b04c0a30a8e0c5406787b70d06200c41e814f24c155962ad884f819e5592109c87f109e084ab03d20b1a3958162e796038296498618d9260ac03399c4fc55ff85ee1d1468c5227a44e2702afec985131625fc0cd8962abf7144c26955f993ea29cc4bb55f7941e072c4bb4ca5802e1a3465255f593e61ce44fb5581937226d4ac08966abe7362c62f55f18112005426581670ba957be15f818500dd3eee4de89c113020bfc7dd55ed89921732af5c0a51ced57a60848f509cef100c20282c9032e39da55bcab7029d579e4d28677134d579628b8513084a0212af1c089010e1e02af0c2c306b1210e42181ccabb7397c37485eb2bb5577e39395dc9adf1dd46b755dda56205342e655db82ae1742aecc67f2a71443e28b910eabaf11c48884cc1816e33042ea84e30b9d57563dd929703e202041158161211e173aae9d0872ba3423ca6643e587ca57327ddcfbb1301573e1598a5ea99b133c84394cd22f1573634086830ffe362c42f857cab974fd4a5e933b272e35e49f54db18cfe36c2ae4c5ef2276397c72c82b30df524062668900ab8f13346814147835206cc0a355c58b9e19ac82b81d312793e7e006800f1f3e224a537c4c914dd570e27885ccab830fd4a818080ab7f1cac397815d2981) (ReplayFast.packedGroup 6 0xeac61287b7066e155463a5695937a285c4d39659124a0dc44c743e5ad7e5a541f28a0aad2b5afc2ed969513e226945ce897306e258cab4ad6bf0cee5b0c1b890af1cce5a52b61c6772d8659044cf56c383325b5c4b356bf936627844ef899d273a0dc41e9885f9d1225aa1ebc3d7189258742d3885f2cb326f44f189a71d5a25d242fc3d703be3124b0e85a710be5964b54c9b92a62268c82e8970acb356d4b14c9bb134a3ab44b955b5a0a206644bc8cb312d1217e1eb857503be26cc45e88ff13c226744f383ab0e2619dc18a8b5112d61edc7aa8afb0d3e1546209855087af0f5c50589df141a0f96a9889ef0cee399a1ebc3d7137a278c50b89a713e60c547f696a512ea34d44e843d783be0f5c2ed885f0f621ecc33b95e7119a243c50d894b137627c47f689731d6a56d41f2898cab6b34d4ac7485f83be0f5c2ed95b50f6a217c4e089bb13322bec199855a90bf1ed42ed831506420c8c4d589a5116223cc4979051133e1f142dd80652bfe2b0c4b2843303961ffc323860514810f5e4d988bd127623fc4f089db133a279c9ce83ab0cee0c54aff958f1a6a1edc4b58afb0a9a153c64783af0396084410487ff07ae376442f864aab6b1edc2a389f1133e594469a964883bf077c3f587e5296e2a543b68c1129361f041e88737169e58a41b68ce72b6a26f44f1958313e556d667393452b6a151c3db831b2cb158a60ef87eb0fca52dc54a876d1822526c39b8b4f19ce58a2a4dc5a3293206bc0d9949b0ba958a685783f72c5206bc25e85d4ac531edc7ba85472a9b27c454c89f49eeb278454c89e483bf077caa68f7514b25b327bad36b27a23dd48f68371215e5abcb5684692c513dd61b6836f1ee955360ef87f70f814dae5058a0d2a9a28527a2ccb10f62335a02fc31500bd309685789ab20ba25e259cd54b13c1077e6128f4514b2077c4ef89b907562ce44d1953100022e541b8897096730db49ca4a59944e4dacb6f85a706de42bc56f41df9e8a30940ef96a9167229644d7925903320dc44be4a5994b2163c07a96e51c16266259ccb3913d55aa61b793cf0b9e168c49e858e9eeb3dd477688f512c53d1661296cd1e8a282c4ef89b9142a27bc33b85472d5254c43db56a986de5aa27a2d6bf1e8a176cb6180012dc6431ab61c3712db55afe1b796da984b077c61289b9142a0eac2e7814b1a1d5aa69c28970ac5327acaf7d6e7135d29662d185a7101a5ab452c88f3125e26644cd83d92d852ce64d9899d062a0f642e7814b16713d167a296d313653d164e28a1f1d0a26bc18a8fe0984b077c6128a2726d62c6c7a289f2984b077c7a28c24a1a30f341aa8357245e57ba7fbc2bf00dd3d163e285a3279d2ca6594933a984b077c2e7814b184a3d147cdcb4b13693d161d58d0e984b5b1c4e24b298bb62ade5a589ea94fb19dc21c8c971e5e1a7c39b90d0879b02cc0c180ec83bf0a7c0ef890b128e282c4ef89b9142a511433b83ab07b22934282875706360ab61c087b7033e151c307429fad9a278c14f96a91fee0aa62d38c64853f0a7c3e2836f2dbd0a7e2d396de83bf3d140ef858f0b161f1407a845d053e26ec15496e513310aa61b68c6b13010a7e7a281df0f8a163c07a829f00025afcb728371135e579c55b429f9e8a077c3e2858b211e4464822961d1a3e11c45c184bb09d217f40c792a7184a3e6a0efcf45211e2ca488c87bd0b46169c0ef89b3137626c48968d01137e1c0c14f8a5913310a7e8bc8da111120ca41aa87bb2662526c14f41df9e8a169c2d182a92d5a29647758001133626bc45888f3125e09540ef42a99e8a168c15496c51e8a169c1f482ad1dca25ca156cb29211e44647a287bd0b460fa415485d7075629343a5880d055a0e040a583cd1b4217544a484cf0b264cc401c83291f350f36b08891712a64692156c3110f6a29f41aa42a99e8a169c2d18b290f7a1e2449d88ff13c227acb14896b075636a41ec8a4d079a072c28286090eae0954410840710c60c0415682a9155d5b8eb7188b5126626d44e291fd1376180c3e78b1b0eae0f8c58e8eb52dd7362c2be4f459e8a5b6eb6896db2d8d3d167a296d10f8a0dbc1b880009e8b3d14b6856e9add225f475689aeadd358d4b6bc3152c9158d65ae899e9e8b175cb6b4d919e8a3644b1a56e79fda25f2b72d6bf2dca0eec0cc896706e242bc84e8334adcb5afc00083712d5a19dc55b8f7d17655afe4d996bf06e23baab71d6d51365296652c89b32dc306644b34a599dd60c544068fed11d625a44938a58ac931edc2a38dc89653175c3e096490f7e169c59496df937a289c506936b25673b944ba4b298bae1f04b248ae30f7e169c2ba908f165226cc4dd89b112ce44b468089bf0e0645e4959836d215e3fb44cc52b39376423c4c08373188a368439b822d11121e9419484e925652ca6594890b142a51144b88a4d063614143ab8fe32a592ca6594836d2d5a19dc7758ab71efa5b264be8e89135d2ade1f490af07561edc2a581e702fa1f441bf838120aa55d43ab84291cc62ada775c9eb12d63bac4ce4b29ad922ca4b62c8e11246257cb628a1e96534ec41f4867707562ca4a2394e729f24692b64c3d32b695926b6e96cd2c924e54000836f2d915b5eb6696c72dae16ecb6d56dd936a591eb2389c4ac935b34b6e8a0b2c92277ab6ed6cd2d8e5b5c6a096db87d2))))) (q (q (q (ReplayFast.packedGroup 6 0x173a76dc0470276590476d964513de4e1450a5645ad8a1a2cae987bb2c8a4572b62c31b2d755b0e15389b2ac8304ecb6e80012d861fdc6a08ec31db642bcb2085db2dd21ec45cd92dcad8704ec02380012a963baab5fd0af2d7758c47428d4b14595a5eb6a89de9dd73b0c76d8eeb2a625902775c5db1dd65ba4345871f0f62337c357564187562e544d14eebadd219fc97c8a2c9db725c44b68b5d12f93b0e77589de8277332409d8ec31db653261b78d349db7011cb408edb0d16574ca644edb808e3d7cb3496630f7a41147c34ec3827626644d98cc913823d7c8578fed12ce34d42dd83711f0e260401f8c348277332402395751db61f147af8f87208a59041b8813502763b0ab32cab50ab23a561008e94abab176c9ca4ec3a0423d7cb32868b0f76574c85783c92baa5a5c0a58cb902b6061c1978a51001e1ddc76187e8ad2f173c2ea85d7099a122c25884272d1d5756ae9868b2baa1ac43598e5f084e055c0c985d72d1f309c9a25665a15e48a491a93449f0f12e425d8f870a2e47b690587e89db7011c664957523da16ec3de96412d023d7cb31868b2ba64ee43dd91a306524b1c01b803b010645cc47a8edaacc75a04b2f966521a21ee41948cb900d601a40c387312cc61732b32c5cf0baa423c27185fd22321cc40c783550f720ca4b31d2570d5d597e04495e30fd206bc94985cf0baa423c271873109a61a34357564187a65902b2ac1f10d61590685783ab24020e040a59640ac9b4e244b85641a15e0eac2e785d50bae138c2fe816b06fe0e0496e96bd1d6a151c3db867f0d06436473b5575a7320a9caa5c3711a690a9e1e982a6a3db332402387e50fc239c4b3482ed07ee06bc8f693b98d16574c94b51ed8d16175437486b1040255d2664c7eb0fca011c54a876b0eda2d3c1fb81af14fa32963f587e50f822a543b58b4f035e4a4c2e785d509c6134c3468cc894fb173c2ea84e309a65ac465242a793be3b944b54047808e0a9c53e90b50b3e163c8f693b8a653167c2c7932921694ee64de93d126531fb470151ed854e011c2cf858f01ea420a5c2c36f0f890a9e02393b9054e285c4f8854716ee285c53e8047170a1fb49944b85942e1f1c4dd9633063650b41b88b84854f29f402382a7137a4f444da87ed0fc21cdc64b89b10b6a26f4ac493d0854f4ee453e954b23da2344489894f144627cc4e887130a8e10e466c85e50bc639e434f855d0f6619ec33e83ab07a649841bf80a5054d47b6aa58a7d008e47b43f6968f2caa4ff62dc8c64a3db552c9dc8a7d008e4ff42dc91eca7fb597c23493fd10721f8439b82ed2cc606541fb554b94fa011cb20954b144616d47e6898f06e201243e3964b25c3198c970564b8b9a173c1e591bb0b6a012469c8667097547b63e3837106de4e9c8f687e10e6e5a5ab20d54b13e658f69c48974aa97011c2da8a7d2a9655244fd95898fda1efaaa5c677008e16d49dc8a7d0f7e1fb4b208ad32ca94ee653e804713c627844f3954b0cee1c4c4f587ed0fc21cdcac485b50d3e1b043c58427219f117428e84b094fb011c3f88a7d17c3167c3df4a7d808e2f8453e89bb23fa433c1b78371133242bc7d68980a19f26d44de87f112ce324c4d885b50a76433c3388839152a52dc0d4876d21e929f65f08a7d13e60f4c18d8a7312ea0dbc1b893b894fb2f8453e83d3063658f41b893b0ac7b27c45c2ca7312e52dde2da85b92cca273a53ec04717c259345c28a7d07562ddc1b783712c792dde18d83ab12da2ddc4e496bf2c9627ea5bbc7f10a76433c3388839152a52dc0d4876d22e929f6b2687f12d760dc45bb8a7d288d2dde3f8853b16ee19a409d92e1897612e420c92e0ad771fc460890cf2d7648ba867c7f10a7619c4334818b256207540448087219e593e3d787ad0e461e1a5c2c04717c259343f8863f0b6a16e4917964f170a0eac18d96bf27fa592eb258b9506da267ab5fc439169e1dfc4fa564f8fe216d42dc922f2c9e5aee9c293fcac9f20e41e88bfaac9b26cc3f887bf0b3e16e408b564b9d76261a9fece8527f948be4b48a7d12d92f861eb804697bf4e144cf43d78fe21f0208bc96b07a62fec4ed404787ae045c1b6836f17be011cb194bdf937a5934506404787ae045c1b6804703bf4e544dc40478cee077c1eb811706da2f841b79045008e3d747af8e6f17be26c48398d0097bf0dbc5ef8cb116e225a25efc3ab17bd011e5f0964b008e259a5f0d62513c5045e1eb81df0f8a2f8450b89bb245e169c2dd81172c6548be50589bb19672dc44b94be187ae1f140ef8be113be2834508867719662bec4e68b85040216ec2a387b7062243441a983571a0e48bc06e85fd0b9d2f863e281df17c2169c2dd96bf0bb6593c4f98cd913a1593e33b96512c9e5aecac189b0ad7f1f142dd85a703be278c4ed8d1b2c492f865f09695937a59365b8897497c32f840ef969520e6259c68089b11892011a878c5d5211e138c88c90f10bf9011e8fe89b5138241cc47b8933116a03ec0e58d010cee31d47338433063e0c743ff964d0242204417f8046ad2b19dc5f081df2d2a31245b88979196225a2b4ac31b17c219dc3db85472c532dc44b64be1936615565b8896a87af077c1eb96952d7e0f945f096292d2a5afc2aa96a897c3077c1eb85a706e22f842c74555a0aa42bc2aa8c259fda259a2aad0af0cee) (q (ReplayFast.packedGroup 6 0x2e4a2981f10d621ba43f4969f87a20d8a9cdccc119ca134ca3b939aacc7023c2d1858b08e2011c3df87eb218e57662c7868b0e3e1eec35880b903e2514a863cc25011e163c07a95d906e2496454590c6abb34e0484189b2a99f57644f54d2b8d5e34ac21253a5aba64f3c5c494ce984b011c0478c49184a4e943e087f721f2598c50a9383a706283ab31c047011e31243e08c25274a1fdc87c96632d1f26fc4e28bb11379598e04787c50b4e4e94b6f8047011e1f142d38c490f8230949d287f721f2598cb39c04d2c5a38b491456659c5a25dab31c08f0f8a169c9d2963196e225f29dcce2d13c94e96612808f008e1f142d387c10fd6598c34593b92ba61eec55491a3159922ce05d80b915de22ca612c08f008e1f043e285a718924e9461287f71e4e4e06b2c96a92bb24e043a590b9149a5b82aecc9af138a3ab44be53b59fda25e2612c08f008e1f043f593a50f8a169c62490af27964ed4612925ca76b42bc1d592dd276a2e544b853cb8d16574c3dd8aa303e20cbc05d80b915de121456653b5866e03348f353a59366023c3e285a7054d4e6e27286ae97cf153c5f3504b8442412a496cf1300ca11744965265844e44a4359844322b9407e27686ae9e4f4e6c7824e1b8b723ef2047c047011e3c9c80f92651c3626f49e589c4992b08f464a8bf89c37011c0478f27203e4994aec8e1b277e4ed452687412749386e70d96278b6a2b4aaecd6272bb247fc71e8e84abb3589cb3a958b945a515e18d8d4aa4cb407c3f8915521f22d54932804d2c5a51849a2958b0a8e576418d9456ac5b089c1b6904b04fe09ec1838252abb35b1c91487b30e965832ac5c9e324f7305c9cc501f90721fb43f082ed203e32941fb433d819a2bc474a833c9e4f3c9cac5808f008e42bc93d95d9137a47f44e289990d7b0f7c35e55d9ac5a5764b39562d87561a2c85789e3134e289c75683ad12ea420c2dc837101ea317419b8201017e1ac40a181d31cbd5766aec969f1355576685795d90a8e589682e962507b21af63db86bd205158969df93fd12f957664f58e3d13cd49ee857927b1e4e562cb1395d913f6585c52655d9ac5a589cb1285472bb158b64d78f951499589eb3a8a26abb3589cb3f8a4d2bb228b2b13ca31224e079c5145625ac4e278aac5cf27011e407c02354db8cde536c2e8507792f225dc83b8962a03f1fb43df85b510721f84176966907ee1a2caed86af0d6249d4b694f27811e3c9c0234f058d161c7c35786b124ea3c12793cf2722aa1fc4857901f2b1626f44f189a707562e544ba96098b721efa80fd0af13b626d44cf83ab07a62e544b685b91f7a407aac5c7f10f821efc2dc8373273642bcac589c5133257562478966ab17562c2a393891a9625daac5d38912d545563f888be9e4f1fc441c8b4f152a52dc3b696e69c371a2cb724cc99d2a309a09dcc27085631c2047c047011e26f44f1939713e6151c61384271992288c09d831b1f9a1edc4c78675146904ee4de89a7062a27cc2a3813b0f6d33260478cc92d9904ee33a9664811f04ec0478e1b136626e44da89c52c5a26c270dce1b011e562c3fb8f27182e4e52793c0470276023c70d958b2d2e4554793558b9c36023c09d804721f2562cb1889c4ab17011c09d8e1b011e43e4b4b90692c1143e6345871f0d5e1ac493a8229044243e2834d15520d25b1438f88f5168a261a8aac68b2d8941a6b62871f20d2019270dc08f2baa04ecac58047215e5a5c70d868b2ba62a8c10096251192242c4a389ef142a28442a383d915ee4552b12c3ab2c4a59ce4fb8e3d13f558965a58c5d135d575609d808f2baa011aac5c9b9136a2714301958aac1358c450a55d5adba0004b5f939b8d161c7c35786b124ea089410d90f8a1e3118c2a385590856305473bcc3d0b020684b04408f8276011c73b90f1137226c404789c11a1214ac4df939b0d16109c35986af044e1c0c5d28980811f30443f5808ea1e339dcb12813b008e3324aea836f21e227bc4e68a11272a118c1138c5f141e1a2cb7150f19e4e1ee4345965f21e25ba4909822717fd3c9eb398f2711ea5b944c34f278a8e176c4068065084e1acc35782270e06511c9d284630a5610d424d8ba50f261934acd82fd1e4d59ce95796e9044e1acc2138064abab39dc664813b008e16fc56996e9272a1a2c09d96251cee33242df8ad32baa011cb4784270d5e59cc3819447268a118c2958547177a36e2b74d673272a48a468494469cef011c8578e7723fa26641dd95cb0d164e6c21384010d65572e6a589be9cef589409d80472dd2386c3458e7713de268c2a396650bae421cb4e4e778db60eac2ed95cb133e0f4c75a8c5d1cc60abc6f39211298e090473b55cb8bb620342a38065084e1acc1008f37215e2ad44d5892f1336310c1e9860122a9386e85792af241a151c3db8af51e6e572c33f8a0f12a6386c1e99644add32d3c54a87eb0eda1dac3f296e787ee06bc53e56c78f6e19fc91456258276011cb1296c6ac8308845515625ac821a2cb1296e5844e5b8e5a28aa30e4e5332b63c13b2d8e011ab6dd2752dab4cacb69c9410dfd5b1e4ce89db13be23fc49d88bd13660f4cb208b4f13ce5194b2285d7210e1a2cb4ecce11545591618a864517661804b4e564193660a9ca6989e72c4a1fac76dc3710f8104ee09d96dd2c82532476d50f1a1e2) (ReplayFast.packedGroup 6 0x4d0e00788e69bfb317419b82091bf93eee3458ee78e3e48626acc2bb0f5521762dd8c1087cb21741f289b523fa0c4cae596dd125b26cc9b689b90bfe39949a1944b173a259c2dd862b0c5a43d41638e711a6a1f641b889811ab208f42a0902907ba27044c08313182a031c49988b511ee24b43a18fbb1c3e3b9a9a1c93311ee41cc4dd8eb52ac10f962ff83e51cee563456743e590ba17fc1f296d72b1a27dc99d89ef1886272469a837126850f96315885d06623f5415383e50d1655d43dd83312d3a416600a8017065d0f964f383e513c24e74389958f0d3e16ec6a08049084e1f6425b84bb20b243c627585409fab279caba94d290bb21744da91fd13664db4b6e85ff173a259c315862d0fd643d43b687e305be0c4cae58fd5112226ea7eacc3d136235043d389810e06314a42ec5ff062a21745678e671cef36a44fd4acf8bfe222e6d489ea90bb2174315862d0662222c3f5875f0fc65b5c44896d707a20eaca9c8547127e230448189ef13e246944e489251a822b3a445c7eb0ebe1f8c15383f705be222c448ce7121ed222e4f087a70f5a1c0c5c88d412d31217618a96bb0fd61f0418a885d2b1a59241b8934490bb1f041538371273120f62a687b6800b0014b3246119faa200a2bfc83d10ba06749a54005808e289433f8a2b0d061a0433b86751386001431f89f913d2151c48f895b11ba43c451796a907ab1a0c340867f0a8e15fc38c82fd1cee16042be84fb1c7a0f5227dc50509f61e3a1eac1a10c22222c448883b100e06741ea92109cef1aec84d405980b2151c2ad8eb50ab21fec435843f08c639da2bfc3a9062a15fc2f195ac8aff0ea418a85471d6a200c41e885d269606740a7819f0afd43c60238a1d138600144fc89e90a8e289448f895b11ba43c45198eb32cfe5a0cb54c0cf0bca156ab41c3a9062a56b42f18a4d1d6a36a43ab860d085d59fe38f8047138600144f48ead12f64f1c18a83310546387c8bc899509163c9c6b3c5b70a76359aad6c8151faa1fea878c71f0fde1d7c3f387a50df256b429d9274800b011c5128a131386247c46e89f913d20cc400289d70bb643c2b3ac0cf0bba156ab39c71504222abab32c0472cb327e44f485472a72270aae6c7b12b99016e00f805aa63f012498f521b8f96486aa00c32d28014a5634b9294ab8b1e24ae2515980ba4562b05c76f2ada1a444658b190fc218c4b05561f8ede1fb43f086170d2218843f181b72c1721f436c88a305ca1c0490c84e521d547161b180ff01fa4712726c5051c99190e049864280b733c402d48e3a05e238a436d02f10d934ae3468d2aaa7f189ca9f50d382ca434a20bc035082d34468178d10abb71ae490644b3806e12ca970c65f25c154b6485952ca8031ee4a005483864a520a452c011114945be0c7916e9ee70c947b94f9f80223e7aae9c6192bb5572634595c8a8db18aca36542980da50a29e1c5672785300e34b8c02a43f0cac90f519f802e467a8d9c67f2365440e00b9102a21b189c88655518b5a55425cfc5ef173d54d60349534aaff1ddcabf55c58d7259faa0bd41714e94c1e18a9306aaef165498b528da51a421a96cc1b725b145461939150a2b30b0c8ac54e189e21cc26e6c6991b9951a61bd9468a937184c99444d789ae5382912c515244946c630e91b09fbf135c7ef4c378d1230da9afc38f26bd43a619290e8a013106c804405d8586017211fc817102a290411f87faa797137421f53b9812602542054005891a0012438c0cf0bba3052321c1c30c865baa11fc745047e1b0a402c7431481001602389c3008e4ee436d88dd123e28944f48a1313f226b4a388547062a176c2ac9601082a3ad42ad86770d0620244028005019e218441f8871087e016426c934b0c9a065c0a753b993d24ee44d647d587c21d5c3ea52058e9e090c90244078602101a9e3c71f2aed4ee618a8a2513f248d4515537fa6fe2734b55899aa74b5b6c358539b942e4e0e5068a23144242a44e850bb8b1e42ec2c953819346259469bc0fb1d3930964fd8a59938a4e244be48b3ad0626ba42fc7af1ada14f21f8d6bd133d0a7e4ef885f1339023e69b89da808f011c047829f216a167c994845d0f7e1f143f883f106da22cc345961f1a3e1eea459d3bf25b629349e343f1811e0a7c2cf858f01ea011c3df87f10f8a4ca485a83f10d16587c3dd80b9065e07c435986b1093e1c9c95895c487e30fc41b888b3277d0fc685783f1116759d4545899887e327ac4d789c520ba25f214fcc25011e011c459904507e21ef42c7858b053e3d7cb0e910b1cde347c23a8b3d19c90a7e023808f184a0fc43de93810fd622cc1b78a59053d4e06ae995d894b329644e28bb1137d296686393831dda59921f8c8b3011e1efc2d1938127364e94612836d07e229629d2c08f274a011a9cdc7e12c161f94786877729354e0602388b3184a023c3df85a321f2598cb47836f14b259cc863ca1512fa3df477248b3984a023c9cd88b30f7a5872459d0c7011e011c3df85a727364e0434595d30f762a8c459820103e2222455a889aa18f023c02390c727364f2cb0550c7a73630940238f2727721ef43f590c6a773011c9cd8f27011e1efc2d396632703533cb2c9381277226cab31c7e10fca52dc3b6949aa737023c02385a30f7e163c2c580f508ea11c4b3187f722164e6c34587bb0622))) (q (q (ReplayFast.packedGroup 6 0x1c4c9dc9560a17b255c834c84f18b93c9e1ed95cc9e0f423cb444e778c5a3032732c313176a1edc2a6854f1b16200c36087431049364626687611b3a2a7c0424a35865a355c7bb8f23017914be51a852f1a37267c4d18b4b135d2be65da902906c64ccc2be452f946a346c6c8852f127e240c4f989ef13e219dc0cc80ad86260f7ca838d4d06c61f4457f80ad1bed14be6c88a351a36151c2978a0b23aa474c5cd897300ca56442be8645084e16ec867452f8a8e1e247328a0d272e2c7457c80651d6a2c6c21c83e10a5d39962a3902a9b931cdc6ed46438c06176c2a38b1d101a3ad43ea86450c86191a6c8ca35159d346e5138a1f0cee200251ac05b28461faca5b8a350bfe18b47638929268645d41898c3d2aea21749a54a358fd6508c3f283f5146a3b1a678c4cd2a165682400ce852a0d14be30185db0a8e37c40328af51e6e33c4400852e99f7276c4f1960f2c2a271a634ce47169645d2606c08702c6173c2ea84e31ae6423c2fe83a3031e434c59c84d3002e0a8259cc4cf053a0202567c9db156f2adc4ef4a358fd6508c3f28b4f07ea339c9a191750626399a445d54913e1216659c89ea8aff011c30b857f137a26644e288590bfe31a242cc0470c2e216430a8a3521f25a3a42cc0470c2e26cc30a85ff137a26d49e88a351b2115fe02386170bfe21644458c0d008e17fc6d4857e946b1fc42da853b0f8e411482d457f808e185c4f58e8513f617fc2bf492d8b6a1f122bfd58b277e1a2c1b692650afd222e44580470c2e17ec513488b808e185c2ff8e77008e185c2ff888b0cee4912445d583008e185c5674859808e185c2fd89ae882f089c825870a80b7016c00289ad13f2105c5128677143a19d450989c313d2019499e8427146a2652385c27f04f60b7412946118e0a1ce416588590c21105e02d89e92b3a270a191c68b1e0d016e023800506461ec420b89e313e6269c02d8a232d9a17fc315862d12520b1c506894f12264cb460a8c2d1cca445c32286470146148c0e58dea80b727cc4f18a0d137a011c2ff8789265a5b343f58c27182e263c1e98c150afa191417c8cfb02f213e402d441786461ec40028417136a1c2c4cc44178646001420b80470bfe24b473b90bd1e4d105e68d80470bfe18ac3169069008e18b431585ff082e27bc4fb933b11ea261c6218b7106da1f144e485bb12d9105e6e4888b217a105cb2650bd8d061a0433b87b10bb6019457a8c15187a3cdc6168645014605e42354dc98cee27844a588cd141637241639598a0d322c4497899f133a268c76382c71b931a0c3d885db182a30b42be91170146362a68dc0470bfe346c6e4892d0cee49148348f279b52285268dc67f008e17fc315862d1a363b9e3f58c170cfe19d479390bd13ea3b9c8ba50bd8fd62d4c3d88675217a3b9c8ebcc1b12ed42f660d902c9e4f19dc9d84d1b8cea579c4d48ee71d8d0c8e0028323137a27cc4f18a0d008e17fc1904323800a0c8c4cc91fd136a1c2e02385ff2896306ca64896686470014191870a950730b45418a608647011c68d85ff1e4d0c862ed85470f6e2bd40328c151e6e3c9419183211cca191c3fd81cb105a03427ead1171b153c9e793958313de4cec4e48c4313ed3c9e7939583273d3c9eac1899f13de2b4c2dd96289a37011c68d85ff2b0639da6e4c9af2c6a268a68dc0471a361fac60b8bd30a8e4d1268dd0bd2c7d1c2e002899d0e1624b64f585fb008d1c2e385892d13c2222e7ea868b13ce276c9cc888b044e271ca3286b308c6351a496c9db054e4e64445836b1a35222e15393990b762b4a385c7eb24f51846620870b097d001602c80050c22185c97a461180b22894308867713d227e400285ff07ab0f545094611acb2016600285ff00b2186430a8617125a222c4de90f50cee19fc4dd89bf138a0cc463486111b913bae7d4897c9117185c2ff888b181937266e48eeb1e4e4b9c3e94eeba5d61f4a6e4ca1f1e4e28b2445c5ff0c2e222c3d987b12c49184638f8610981b36a4513492d925a47f46064d91987a26c2634cc6913813036198963e96db0dcc3e3457f987a15fa496c00500b2185c2ff888b2b1a39da448cb9512f918463f8853b16d915fe6d489d887cb0c1c3d34059800a0f9402c89f313c617fc9968a0d11a21ec432283d50afa13e460642af8e8225e202cc0592dba01642ff8e7700b215fc15785ff0c2228446348a148c2319dc1ea457f80b219dc3d98331000215fc0d586111e4e5aea308ca1f1b22282a2bfc3311dd65ab2157d6971365016644893410c5a18ac33f85ff00b226d449689be80b31a0c340867f0f660164460890313de0ea462e8a6717520f4c15781c90c2215fa02cc0590cee0f5420bd39506e234d461e89cc87ab1ec42ed85590c8a008c20b857c80b31eccaba82c71b9201644858a111192251c4b883d50bca2e7202cc6830d0219dc3d993b50bb62e74323864511d622a40e181c900b23762448d3410c5a18ac2ff87eb0cfe19dc3d9867523ae22443b6939d05be39c4a10c7ad17232e443d348918fd60034008800f114e224444951d7aaea508477391d6aaeb3fb481653418f6217fc4d9957526813b9e773939c87cb0f944f989bd2b1a278aac7cc5313254d0e006801126854e763f5876d0fc50f961f28004835716ec0248ddf0c7606d40d58d38a6970034008800f1139) (ReplayFast.packedGroup 6 0x2d2c4d783bb0626019462e842703d308040f486b2846f2a7c8a2870082a33ddc150413b8776387209cc3db05ee1022057c04500ee04e409d80af135e1e240a8897f278a01fe11e807e82a3151c4d186031732266c2be845d1d3a03d49c08371009216ec69c8f5309723d1c22680890a8102be09d80af035628544a388c91d663e52057c1ab008a04e409d807700b60dec57a8151015e118c61e8d512a4e51ac36341ab88ca532a057c5471e6e2bd4b3a869d06262ed469686c90bb202bc2ae80c7035608dc11e8bcf12bd06ae1898997125606aa0a8c04515ea05442318c3d16823544a9386c70c023f6a0a8c077008a04e409d805b04ba0dec2a38f3715ea59d434e8313176a34b436485d70bb202bc2ae80bf02a2566c4ec81ab8c060f7c57c415186e201240d585bb0b9e46ec0a240af9a5a151c20a8557087e11ac43580fd02a202ba364cd2d0a8e3cdc57a869d0ab23ad420a880c84bb456c57a854712fa249c301927a827704e402280770276268c03284270d9225fc17f897f278a08f433a8c8b04b920363fd886b27951b264d18065082a109c2ed8c150f121b24aa5899b2bb614ac34586af0e061e2a364c255116223cc4b281cb018603ec6a886c19a5a03ec3fd880f024104ee09c805b00ee011409d86c30d8230ac4c546c38e061c1c507868b201e35bc52a8e468d83251c46483bb0f12151c36083712a9627342318d511af21b1c5078233201e45cc01f80fd0d86109c24c46c1921623241dd869d12e24d3c5ce833d172a3d5420a85e30cea0c5c5a0846a8277176c75a85471e6e0194406884d082a1b04231952702751b0634e8d2d08d5105623284150d811b0e5da8c5d04021acc33a86c10d862b0c2328a7e885725e4a1187eb296e2d9c816413b8a8e15f4300858103423ad479b8af5062629fc09d8f270d9104e609c93b1027201142a39399008a04e42158af50bb63ad41dd93b9172e08dc4cb413980b6345c02d807708560114728813914222174782912328b104e640685db00ca3ad4213813912ae264c11bc237047a2ed4363902907b6362a09ccc110fd62174a5b87c11cee19d43dc868d0d1e2d0444e8165027139de35986af1c4a23e4397921d065605741d24e5180b601dc215804515ea3944508897128461fac1dd94b7172a391c1888e769ca3176c0cc80651d6a25e44938963084e508c3f58237064652dc4bb902d0cfe46cc0ca94d6885710ac72893b193462e5c4d7534198622592728c42b00ee01142a38e5126824e6650a86bd86261af29a0c065084e552c9a08323172e28c29a0cb9713b22d0c5164e51808a10ac7288a15091e25c2728c199172e25f2215c04500ee016c2158d179356508c3f594b71d8e2d9e31686bf87ea1f92215c5470d7e552c76d959b0fd62bd4508939323ca27540328eb51a2e1b1c2be842b0342180453f46bf87761afc7f789708d7f151c0cc806512f2109c19189770cfe541a0a9c3dd1e79011602d807713c64d044ce815300b6278c3a089eb27321d0c3a286bf130a0bfc4ef89e316ce01145fa89c6808b044c4c288ff12761234a2d8bb5008a097a5b3c3bb26a11afe02d89e30e8227ac39c89e5201e1a2c3c486bf06e2552c4e3946508c6126c24a803f084e45cc35981ed04a51afe39b896b0d7e0c4c26d8a728d7f25ac1898dd50d7e50ba10ad47f0511054e03b805b13c6054c4f58b9713bd054e9a0899d06f64e640a9821482ff17842ef8f3c82a7277c302860111fe24ec45e815312d6595caa594d3138e5194345846316cd054e72883bb03963d543c682f71e7a29042f080c91076054c0bf539f8a52177c3224215a7320854b2b53998e061c1c9cc421593be426c10a81c90bc2191a9ccc9e50d16403c6b792e71e2e4d0a10ac3bb042a213638b8e50842b095449d88bd0d3a20744268c5d1a5a08529a0c99d13ce4c541dd93412c1e1a2c206c71f08194d064ef89e7262a2e5c4f55315a8461faca5b92e7268618b43f2527b8afa119c2328f94a17b00fc0904f9586260f7c8e24ea1974a1e2c39c89908a5f0bdc3c640778a5e016c03b89a7133e26744d189a5135611a44d78ea1201e4bac52a8ec69d4326ac2ed88f3125e26a47ca8643a22e3a8203bc52f00ee190a52ac3f51e2d01de297805b24f629544f88a0b23a6151c834855900ee2dea834d2eb1db101de88b80769db33b6478b9599201f4c541968165201d3c5e0b193f321f13b661f9921d07ea004478b4077942e252c4668ce7248a1edc03b8601062e3b6252ac52f24f62954489894f13e628349cb83bb00ca41a460a4a5594aa42f287cc0870c5a4cccae04a558e2619dc34f8afb21f227bc48589470a8e1edc427831914aa179460a50f98e26314c0cc90f92ca2261caa5896ca1f3176c2a396751d6a3cdc87c50bd93ee28448ff939321794cce2679474a17b0eec48d8065217a156a93dc9e313c249ec4f353158eee0a6cabf869725eb133c38052eb8c56009c2668775149e17548479689072e1bf2973c3f32ad53b662be8ed91b1549ee33b89db11fe24ec45e9265abfe2bec758c2091cc9190e9b587f71d624c543218a1723aa5a343e746438bb6190c4f98a23173a1c4cb52897513a235046d546438c865522758d36b144e27ac491895f1d0a287c51885db1d62559457d5245943628646c78d09154f2a9c6d850f98776)) (q (ReplayFast.packedGroup 6 0x114014805b064a2be41028b391b4600a402d8045064a2be455b8205197e450c59c816507fa00349418f77073e142c02e830b0f5132fe59c81b71dfa32fc05f8f4720f52ce60b286f71b6e175255bc0450052016c1929509040a059455b8da30536175426490e0956f016c022832500522be4102816506da3e541fe92832a060e7c2eb85ff156e2ce46e24f9580b601141928029040a05941b687c52a120224081838b1e0a16fc385904f017e14dc2578721099242342ea85d70bfe30545a489ea9e8f175c60a8ab69e4f05941fe800d25060e7c02e949687170594192808902063c141a88c291aae0e2a782c165017a36fc869410381b2040c05e4c698ec60a6c8e042059b3a36444578083010231a2014c2af00b601141928029201e367483492eb1d6643e457c800d0a3e391c7cf9343125219d46c4803710f221a4016854704093ace807800f243a3c5a102ce9d111e0bfc10286a09d3b0db48b94029855e016c022832500521a5c34c936b0fee4f4c42c8165182e2d4c63385db1b8a3a7437b8afd1b46355c1fe4e9d82ca0c94826834d099202f46df85d49b8b46846d2c0bf1829319e5e8822d057e30a2014c2af00b601141928029053a319ca5781ff1b4a094417482eb1659369602d832523e60f141e3805d14ca36948ab485990b2278a633c05b008a0abc014936b053a080410c821d2a86438438184e5153e1cdc5cb8a27155e287a014c05b008a0c946e2802906a60d641b783cd07462bf414a829b07fa319c04480811bf61e1406e8e9b94de01ba014d04d078a132463393d302ca2a3c2ea802927ad371602d83251b8a08b45e882c1057e4afc1ce4dc580b60c941b6822318ce4f4c0b28a8f2a220e2c014863b27ae355c6dbc4c920992a3e39a9689151d0e2e0b2832522ae540c2ea838b09925432633c4cf09d61cd4b4484ef210e3be46e2863a89d7133c63394b126564aec7ae42af80b6011415784eb0f124c54a1187eb296e2d4c60b842b18ee1a343478e77001a36da73bc62d2b8136de347868d0fd6225c44780fb1f5208f42ff87e51a2b0f441b34c2d8e523452275c2af00b6011463c8af909d6016c0228c79044e30b44f189e713ca41e44c244eb8d1e1a3402d80451cee3a6c275836f1c1e01b4847907b14ea144426944eb8d1e1a3402d832523420d4c82787c501b20f142df9485089a36dc35b84eb20853a6e0b2832523e60db43e083c5290a18ac31687dd001a0e9416d82e304ed39de347868d006e00ec728836d04f530b657c868f00b6011463c8227185a3946347868d250930b6114805b064a0594a4294830bfe2ce61a880bd01ea30b257cc05b18ee01123adc06b0eb521c635886b309de517c3adc0690e610abe02d8045064a0abc3ad8b3910e22be43478e5102ca383c7bb872b0452423c1e28dfb25364a0a728c68f0d1a22bc44c88d70c063ea44734e0f864a52140b28dbf29060d3405e4af9864a35bc57c801704422a9403592a7078e05748708afd052e0ff404484d3242d2be66b78af9191535be03482291549322e826806f02ba520a438cb39008a0abc3ad805b209635bc0368af90d1a1f142df8871089a14dc11390431b6e521401e4af98e521abc57c8c8a9adf0c94826904f06aa08a41e6948295f31ca457c4b398eb6016c022843f0e520dbc82582af1672289c516867f19161adc11394c9132e4d1c4ec4c8b89c2111c276907b115d2ce63ad805b008a10fc394836f20962be45a58e9b16b12be635784e1088e13b483d8b4b11ad21c6827880d8e52113435b475b855e1aee02287f7182e47a49ee8b4b07be1aea364d2db172d0abe02d8045064a1a2c15793c706461c7c7e986b1044208a436494f3209a01bc51f83fd1aae020406e90d28d93132422384ed20f6235c5a588ae855f011402d83250d1602bc16b94f307a210fc35d82af13ce26147e3896a8d77486c50a42af8a8e0abc51389750c06306a157c5470d76180c5cb8c1b055d1aee518897d1f8e265a21fc36f00ed0b5e345872509924cac9eb8c67257613042ea816527b102be1b6912880ef0c94826904f06aa08a4071806e808b016c03b804513b6267c05783131fda25b411b82d7081b508c3f594b716ce45d216bc9f513e627dc95790792a96261a11bc68b201e07a41fa91750c5635bc26687750fc21c9c11b41e9a01e009c78b9174815f01144cf89f300ee27ec1dd8b592c2e1d04345840d13ed01160578077008a269c50683bb00ca109c2a3831303d2317212ec68b201e09041fa89290c561dd448084cd046e1f82120d00f004e3c5c49440af808a01dc02d80af0e6e09044d1825d142a0b5c50894230fd62a54a5b862d1c8d0b5e1dd8947121623243a287430a8e0c4c5da87b7066e209434086831c1d097639b87410e963a6c5088a0f0e3e4f1c3588fd30df21bec72382b302c62ce48e1832d181a355c0da94188483016c03b80af0e6e01142a3825d0f96090468b831305ae10fc2ff86010c0a2a544ab891b100e22546a5875a85af0b6416b9028887f0c4c2a3857d0d761eda120c05b0e6e1a7439c824113521a2c807843f0c56430a21fd00f0fd21f841fa8ec71202133411b42418e861d1439b83bb2772151c79b8bb500ca176c60a80c7003e21c4412886f087e17fc3f483d12052090486c842e887f30f4792939f087d097602280770a8e) (ReplayFast.packedGroup 6 0x107422c4c69941e28a44e98b3712ed2cce511898f0e0a30aa561c3df0b1e03d45d98ea506cd2a3e11286b6947f235c00c80850106020444c889d2932072c2958b3291c70634079485d865a0cac45388af1762225a321c58b0b1e107c275c93d0ba912fe01484bf064a368459e87bb1b3a4f4ca82816516722bbc314800d20260a6c614904d078a132454786fc897f12fc42c84bf10ba13ac34b869927a64a245b786f71ae629d2275c4bf0052190c2d188e309d6026c9e948e3865a238a321c4bf0052190c2d38ac28c8712fc42e802909d628fc3218f0718d132fe2c589490b9931a69448b6f279d13ae42e84bf09d63c1c8438b6f251121763fb802915c62172471d50502ca2bbc634862911c60032634c16515de163c53a8c0d1ae63c1c8238f5090bb1fdc25f936b005221743dc86970d324f4c0b28aef20fe31a42d38cbf0c52161c00680bd0536471c0794cbf80524f3c6b986f698d33ef42c585ff1692289cada8a1e90bb12fc014885d15872b0c04d8c6898fb0b8413e4c6998464f4a561c4cf09d63c1c84385d30bfe50dc0ae829b0e020bb4560839d06222d24af74ac185860f3a51fd3d32a0a059457784850b1616443148f5111c70a6c90c8c2905862a3a42ec7f71f7e00a2321c29d12c21bec26689490f0a0bb4a0d858a897f12fc4f189e7279227aa25fc7f700522cf418884bf1c8257bc42e89a70c8625fa42ecdf51876190e11e8bce897f1fdc59e83111db657bc25f85579876269a25fc4bf09ab3aa45ac44bfa7924ed221dc6772c71084e7dc8984811f057472f40458b9a17540ae85fc8053016c02283310052276c4f989ef011e10344fb843b13e219dc26a89f51b1e57d43c58c750a52148c2198afb1856426c6d88a9d097e078410944d5881a403c9758eb321f245d221dc02900b6023c022823713ea27bc99d89f3064a27dc9578707299225b40e58db10c8e12f42ff96810f761754346816511d1023e01489fb011e27d45d889f28717089c8f9408f805227ec99d808f0715101e1ef8d4d1482205c0e483bf08090e2e1ef89f313e219dc4ed89ef120624fc4608b490c12181c3e88757104a0abc3da9141179d0abe3db8559063e0c747fd420587be1f4457f8d4d0eae290403c881710ce07241df8406811f00a44fd805b008a0c9434583df24364f1c191871f156e31a46b786b122ea058c04788e90716040c1a78f04811f111c51f94f28053016c1578029011e135410289e1262a4f944f5420589aa023c157802919ce016c10294230fd652dc5b3800d001e24a400894f71c8e229c43c8869047a176c321420589aa0abc022802900b60c942ab854719ce5b3c102836f10ba176c21d8e6700ca37c460a8f370866029c5a5895f132e25f406588e290bb287c8ea8fa912e51356022808f0052184426a89e32c56277a308c7eb182d135626a8557944e47c45a444d5808a00a41b682af00b60c941028a151762283a102cce7040a10ec2ed8c15017e31f41ab443b969636d2102ca0b143e47dc5cb408f855e00a4673808f040a278c4f389e515862612102c08f00520abc02d80451b1e339c2a38cbf0876077410288d11226253c5068a171442263c9cb93e10866399c18f88031856445c39f8ff4840b32fc67384d5197e21746c78ce7064a08141b786110aad081642e8205017e2b041ab4cbf99ce288c50893f512ae23645148993047a190e733831f063a46cc7ea86c48877151c0478029055e01146c78ce70c860dbc2ab8cbf11a2244c4a78a1727c20ef41df843b08662054733831f063a1fea65fcce710ba1354308c5471e6e2bd42ed8cbf0e7215643c58433012e148c3084cbf8a8e3cdc4bb895313220ef41df8c1b17f21804302874529e22902561c73917f121764c690791431155e2ab8a0d131e38744ba45579b1e1aec1028ce727da155c21984d50a8e3cdc561885d0e721e44308d1170c212176afb8fb28d774f9c50b4643811e00a4157805b008a0c9448c80bf040b339c1028b7b09ab2a445fc898a840b2dec506408f808a023c26a820522a1023e022836d00520abc6c789e313be279c4f292630e722b4c2dd896b14c21e340e5823305e209f404790bc89ab151c022836d00520abc02d8ce7064a08148f983550446322ca41806b02c646ec1e681d71a720a941aa80bf0ab658e4a5e42a58d76286a102c54700520abc02d80451b1e339c1bd885d040a23244858a111522283c3db8c75228e1e3418f831d086651fc152420580b6011401482af19ce08146c783a7209a135442e8cbf0a8e190c511895711b259bc56985bb1cce10ac18f831d01f6072c88b8581081610141668d8a8c87151c32188d11226253c9f084390866399c4e8831f063a2b4c2dd9353222e200c4ba8601104a072c09c46438a8e0db479b864315a616ec69687370e7225dcafb8c1b0bfe236c3f44dc594ea5472696cafb20d63d843c646439a0224dc4e987390c8532fe2a3932d27264fac39c8af51e6e176c4a3878d0bca1dfc17e84330f6e20646968af9863e200a42ec5471b1e285c5058a1b14321aec2ed855915a616ec4b98db1248a13fc60d46bb9c7e285a102c6bb0053016c022832500521e2455b8205201e4c543f58b4f1b3a151ca5b85ff0c5a00344948c3d1836227442e842a956f0c9434c829d18d247043b0800f02c60e8ca8a904c840b)))) (q (q (q (ReplayFast.packedGroup 6 0x189c1548fd3009a042c56690bb22ca145c2ea80ad0fc234741ca87bd0f7607e413e4ffb8052011431380471a4a4f3c25f949907e6403c68e8ce70e6e0b9c9cd901d0bfa138c58791449a4b022453d83f51e2e578a690c089181912fe01480450c4e011c8e793cf211e34847fd84bf20d243e4a4c44bf805201143138047279e423c7fd94e1054212fc7288d2520ef35cc6145069967a009c1ca8aee9ff7189c1f9900f2a06538472884be9a4300a40228627008e473c1548fd3009a3fec690808b04a645cc3de956d0a26145c8a24d218c4e52641f98d1d0fca373c1708d209ff7473c04490f92cbd3d864d389af218a26927a3c0cd06753c9e46a891712a6298a52ec8cd121e252c53144bfa39e1eec192822b0d6102b601e80390b25011602280470bfe00a405690431692042686389c4815b00a402280470bfe3fec1548b4924b1011625f81090052168c3e28045064a41141b787bb015a107423a847101ae3bf4a99869b0bfe18a400781f3101a413429b8e6f084e2d248fd480d864a4e440ae8d9081af0c943dd8205007a059459c8629224a003405e834d1b2102b61b783250b461a2cb40868d1dfa4fbc312862902ca00346c8904d06962032022c109097e00a42d187c5015a0dcc52e80d724562dbc2d187c51eba163c2c5812b08ea11c4737853709a6011206bc5a319ba189431480d7239e370c34684431c49035e1968165020a003405e80d70e5e36446b9947b20f6339435b4d91aa760e8a66ec58f0b16041423894770136370a52ec0290212168c25f87c5015a0dcc84f8205158617fc66e8dc3065a059408280bd017e2d244cb89af14ba287a66ec697099e50dc3b1901495873d742c794ab2acd042608483250f762b0c66e8d9113d628544be92330bb6072c5e18d249b2312fc66e8ac3015a042419287bb1b222dbc0149533064a1eec9e78fd3211e36dc34d81f303fa341c87087bd09e213a46fac7af0f4a0b841854db7884610848a243398672273a6c8cb6f1a4b1a3c34680291e8e521a66ec02902120c9425f8cdd040a36746c885ff0c4a18a45a48a2713d627644578a1f22fa34048a1829b0e0630a4617cdb70df92b0e014904302110ce64e89611188a260a084c4bf015a00a408489eb142a265c4d785db0776289c4af892311c227ac11e8313185e287c66e8a2d0cfe0cdc06380cf18ba387c81491b317f2080c1ee874d085d0426084833920ee3d841ef8ac32c261f42561c19912ea2ec44bb46a39e02268a19ccb6f015a00a42d38ac2821302b425f802919ba042419c88bd127623fc4f0896b138e2674a1586a2867300a466e8b490bfe4f3c6b991411a4a269c4cd83391a021c0ca874d2586260eec6178df4821312fc1028b6f0052169c9e7858b0b1e423c4a48105020e46ac01c85d50d2e05748e140ad805202b408489eb0b462b4c8744109821200a405685a30552430a321c7091351042601484bf015a168c56982a9040a04242ff86290b0e53fca8245879b86042c69241098c86514c53a8d730b1e190ca2981092a0a0cb437b8f2705ca30a2056d069097e00a40568a2713d648cc50f89d91a021c0c8e0832515a60db46d082a91b2236742c3804d115e54fc385816506a202f28e0c0ad13d600a4874c2a91c8102b625f9069005202b4192836d05521eec87495331a0e086434d842308422dbc8a2d2790ba943a65b78d91864a36746d087bb16723644041808129314236183827c815b41a405684be9e030c4c7f940ad80520aa48468029055241dc05688bd127623fc4f0896b138e267433b83df15fe1f44351875704222fac20340ad80520aa412a90770f1200a42ba80ac867308148749573113508161958f00815b450433b80ad06723404a72871d033224bc47988b1040902b64b2892711d602b28a0c9731fe2269219cc8fb126e22e44cd8339139d44b64b48977225a25ca834c4bf00520aa483489eb1c822b4cb1685a30099390672089aea0d300a425f82a920d2168c84f90c396de3bf62c5858f0c8611d477e509f8b460c8c59e8443259941a601484bf05520134b169069211b278c4ba8ff1134d41a601484bf05520134b1684bf005233748344fd38b16163c4a484ea99bb1a2c191871f24ea3f4c66e85d50ba650dc5c4507793be41ae4b88ff1134541a61ef92a90fa2079cb098ff112ed413e39786ae9fb712e425b84e70a8112fe7ed84bf209e4efa821c36f16a13f6e25f80470bfe00a47ed85a315a60aa496a94ce9fb712fc02385ff1fea01348218fdb209f12fc5b78046a0873f547fdcb49299d3fd63fb8eda9fb7289c518965d143d3f561b684169f7f4dfc4d84fb3941628444e68f39141d3e7e1ef8bb313453e565d9899c9a73147c8b94d2f8846174a51fc9b1166e259a25fc029097e38fc2d385a324fa34e451f8d2f064a5a043dd8e5116de3d1e0149593279d34be7a38d2f1ec3278c5d889e49e8f448c49c89a29a5f4b6c92e819920ed28fe25f80291c7e168c93e8b6f0fee00a425f8e3f0b4634e43e0836d0b4e4f3c8478d73147e004ca819481185128fe9e78d2f217617540ae806f09e213b435b86af04361a3451f4d2f927a51dc08587bb010e06cc6974f0585420e8277ec93d1d4b175484f85ce9c830c4caf74e3f8fee1efa69cd239054a59c496d93829a5b53642c94b3396422ccc510441d896e) (ReplayFast.packedGroup 6 0x230e192917b0a7241341d190c1056e230a544c02901e61fc47758b55064a0f942bf9503183a3dd454488df0a6a35b43b08b891f1e4ac407694289eeb0c946a487a7209a53cc3998f8f05824e42775c3e501e600a43f890c72185307618582b105760e725b5d4f72b3231144944a89811230ec3c343e581e600a43f88e1b009a0f942ff86150c3250241838a8906da1f1c13e865305d61eb2544c0f300521fc470d83e50bfe185430c9409060e01342bf8a8920262c963d686530f7d2a2618386190c2a1fc43df86530f5a1ebc6e788f104f20cac21dc2c104610f9601480f30fe2386c026843b010e0c1c1f2836d04fa09fc8de82470446540c0418557a56252921f2c0f308760c1c04380290fe2386c026857f0aae404c8de83e51a9209e416088c3a562455c399455781e610ec1838087011600a43f88e1b009a15fc3df8a8902ba53742ab8d5515822c946e788c304f20b049584b258f5a147432e912d073a0bbc18882330b9a12f45b589e313ca583c5924b6b979e289c4fd89d9143e10e47974557860e00a43f88e1b009a0f943d787370ec623c432e83110b9a12f4927954d0aae3dd2592ca9913c1155e2a383df0aad2a2659285cf256201745444b25860e1fc41f287af05ce23c432e8a8d074123c6043808b05ce373c1d2839d294209e221dc02901e61fc470d857f164a0c941b687c716d60ff4a818d070446086495894a51126239c44e889711e210ea5b5c08902c6173c958865d0612593a592c02901e61fc470d804d164a0ff47a68535171217ac95883091ada0adc1608ac104f230741ce4b2581e600a43f8808902c62c940d48b6b0f0e2aec775866f0f4a1eb415e92b09dd71974a684b77856e2b041d14b6b805203cc5b587232bb92dae01480f30fe21efc5b583092bb92dae01481630fe21ebc32e85ce8aaf155c3f88b7714e648ba592c1630fe2386ca81810d03721efc33094d08aff00a407987f10afe185430c8eeb218e237c8628b6b20260b7c1728b250f4e1cac8704b6ba28205741e6872f285201bc29c8b6b164945061928afd074a413416d8b24a24b0b7c3d650c7805242ec0795069802e3892775c0f3005215fc2ff87f11c3620365a486f793d63bac4fd457f81e600a43f8857f101a022c29a83fd2a0641a485d8b890bd217ac95886f7218541a629a87f11c362e242f592b10e5e0c246b64b898cde53742e7480d805203cc2bf8b8920d242ec86388df101a17a42f592b118da1bda406c7f114ea23c4406822104524492896ca75052e0a34892d4a5010523c682683c70a7223c246fd17526964d0c49488df2059431e85d90c58fe2430e1b987c0a1771fc4b04506980521fc470d804d1faa3d341838b2520d217aca715069860e1cbc03783e5044a373c13c4f4da2ea45f484c902c97131fc4191871f24ea543c5c484530a7219a42dc94da8aff00a43f88089010e1efc2bf8f4d0f0e17ac32e872f0f4915fe19184bf187649d45c4921681e700a4079805980b215fa833c68b052a397c37f40f381e617fc9365051839e1abc272806e9117222c4f94bed92ea25e42348972811f421c53a868b27b2023c2e846f78452517a152c4cf210e4ac402e92d681e700a40799069040a2fb419681652a061eec1e886f716720e9c15280bf017a03d45d9905097db4f4c34b84cf210e17a422d8d031212579424440f3805242ec2f4906701e62fb41fe808b18da0f4495891cf21861a343dd83950baa49d40e74bed805242ec95885d720ce540c8e78bed0d1a073c213940d13d63a142ac50c3914e225c0f388aea177419c8e7928114ea2fb434681cf29492fb6453889d112e23a45f688aea0cf00a434590670bd64ac472f92d7052a4afc8e784cd0b92133cab8950301061e12833d0670051427e0128404a0cf421c53a868b26ba173c8ab91cf167a0e643939066839f1acc16086ae81e7073c0799069a81a599a771c16329a103ce0e78089010e00a425f8ee31e9a17a42f592b1040a0a549e98c2921a641340794ee3805230ec25f81cf0112021c2dc8ee32562081414a93d31852434c06c83a7017e0a92771c1a90112485c771866a854b30e482841cf80520a940e79069213e0f445f89460a13f058ca81810d037219842e75069897e08140408ffb865a2cf261dc4bf02c6540c9f98080897f021c0449332839f00a415281cf28c24b6c656821288f708a41ac421382c6540c08681b90b9e19943df41cf8112021c3c2816305ae084c0e781a91cbe55e403742a5811200a42dc81d10426319402782a5028e06cc1b7814122de03c453a85e918d90a9601485b918ca058ca818e510b7231942ea87bb239e49d41928e2484270224043878502c61a2c16b853f0cd617ac9588e5f052a4afcab840298052011431380470426168c960858f08ba11d42388e030fd634947a883f3201e3474a818737015a473c6c7810b05524fa459096a11445084e01480450c4e084c3f596630f7d084e01480450c4e011c25f8d251ff64baca998213064a410c3dd810b1b6e2b3485d80ad0a2e17540f98d1d071a0f341ac42138052011431380471a4a3fec9e7908f01160c3425f92eb2a6641a41528d8f08f649742d38313042630ec4f1421386265a141098fed225911ee31392c10b1e117423d80f5271a0f447ca909f1766269a84fcd0113aa317c4e950698116)) (q (ReplayFast.packedGroup 6 0x526cac485b90dde1e1e28986f78baa05941ca90050f751bbe1fa83f307a217de7639175214a40b219cc3f507e60f447638929297253da0fed61113a1051e3f88e1a81e7143c258408f80da17a48ab40598052016430980470b3e163c85a8ad7011e0c943dd842101e611d4569814728ba0c943dd8da116724f4a0a3c7bb167a330472840f38052184c0238325216a167c65f89490bd217ac95885d5209a05949c8821d0079023e01480590c26011c2cf858f216a023c7b080f308ea11c419c85f72a6600f419587bb03fa07e48df845b07a2042c154814688b70caca59839d074a0aeca08433981ea08149e9950505af0c4cb4f40f380b200a43098047216a117404780f3281a289cb498a1e81e700a402c8613008e42d44a485d502ca167c65f92b128f2023c22e820527a636dc380873716b2289c5908a1e811f184c85a859f239e023c66e84711dfa3fec01e408fa39e184c85a859f0b1e32fc4a492b10baa0594a2994770832073a02cc02900b200a407985b51576023a152d013224a0ff2128c2b71851023e04782a5067209449ef83d117e1094601482d704a2116c826873500d2556c860445b8bd213249f1907b20260ff454f82e527a61a5c380425185ae0c9412886990d2e4f4c0b28b390c2a1864452901305ca30bc6c842d78d160b5c12887272562438414d86ef27c60ff219cc2a5011e0c94014833908b641341e2945d0bd2132483d86f7144e287c4cb867717f21cdc6ed8d9d115d1bde1ef8b490bfe52949e98dc90fa10ce6152808f01e60ce437b46e38cfe1b8a37bc3250052532449686f7002605947bb8e0e8def0c9472887ba86730b5ca7942a5811e00a4b1380f284a3486495f83fd256218648ab4213898a13ca0a3cbf12511023e01480f3011e09440a3821307a22164944888b0a8e1f44754831307761edc62e83390cee083c4c742518426023c1e882510ccd084e04783d100520a9437b821317e11bde51389af2972265a109c68b07a2084c90c8727256253143e942138d16084a152c02901e6023c1e88147054a2fc4333c9fb08df26bc852897c854b00a404783d101e6051c34582a524321c9c72f92b102ba173c2ff87d30ded0e466c88c290656020a152c68b0052023c109c3fd0c32577c95f92b11dc5051e2da804906e2051c1fe808b0549023e047821310b23904128c88b17da0f7c85289ab23c6269a109c251010e022c04780f300520a9494483df169217fc1098bf08673285c35e89a484270a6ca8182131a4e0e749e987b9099e2f643804213aa060a6c19c805d14be084a19cd503210e2a340418eeb0d3237446ed42a58b6a012470d837120b6199c8324251811e0944673940d1d0a541c4d74251805209440478787114a18542669503054a4f4c69393f311862582152c0290c2a023c34b9087054a175c2f494ed062222cc445908917d9094604780f300520ce4128928907be2fc43c388a50c2a540c1c8832b1a4e0a7434c8eeb03fd0e46298861527a611bc5ec8d64867300a40248e1b06e24b848b9964b261a094a109c2050105023e01480f30b6a0e44471804b16da023c0458087165a416c331865914ea33ea047c8e3072200a4079808f04a2084c7a686152a060ce2047c391011e00a2471c391005203cc5448087021e419c1968165017a238c6c85067a0ce4316346868f0105419e043808b20ce020c123821b243d419e22181cf256252942ff880c9a772cbc0414a8981e600a41c8808f04263d3430a9503200a2174544821b0eb6291c3598d3b089a500c03750058d1a1a3c0424a8999f22172523c75b1581217652384430109084e2da86190425023e3c38f4d0c2a023a3c3c61918750e4601480f30f0e2a2442e808b165a33ec00a832d02ca36447bb83a5079e01ac95884d3072133ee7288cfb06560a5c1ce83a51dd6057456086b0965b022c345829b165a0bac8028cfb165f0cb45975005a00a349a67dce250886020a596c29b0d162cb41968cfaa00b0cac775921e99f70a6c3458ddb0e02389420d808290bb09445448cfb0c2a540c19c808f899a023c2f5906725610ce672890c510ba0ce4221844d0d5a401404243398d66389447c833890bb1abc358844311f221741ce50c5a18a1acc357875b28f54316221844d10ba021477586b1200b500c3984eeb91f252ea67dc011001e45f4494800d27920062544c61902c630eca818ee31ca24ac4a2781ce8f0f00a42da80491c360dc43c3808720ca196ca818111240d1e1e8b98253043634ec802827e81e700a407980588aff0a0417743918722174a1f2c9f1139e285c9a3898c86730cac1ce40f381e600a43f8857f0f0e3bac19283390ec60b9c176839d209a14e42f48cfb15110ce601480f30fe215fc1f28eeb0f0e0ce416f82e5218933ee2ff8cfaa18b35243d3904d21c230a403490c099f72d2491943398052116c82685390fe22d5419c445b864a2bf41ce815d02ca2f449c84339a8c2022c24480290fe21eb43d282db08b60ce467d91f9087249a2592c7f11649116e3908d5508b605748db8ddb1212020a461c15d15811e1e01488c30f0d4306160945e9eeb287c4d78b8998fe265a544cb890b7219a2461c5ff0c2a18648ba934b268630f4494478787ca15fc07980290fe23bac54483fd0112058c4618787097e2adc22b8dfb010253ac958904d2ab5) (ReplayFast.packedGroup 6 0x31dc045808911be238c2e685d502ca34fc04280f108fa109412784270bae08cc08887bb225a0c446ba8c27179e27ea6bad42f13b5155e5188c2b132d0cce35283330f6d023e04d8047011e35d42ab8017171a003c32ec1631d49155e04d8047011e35d442c8ffb0aae35a432e9475083e451232ec7f1060a19745c05145808e023c04d8d7510b235a407887f10da2217436a876902c608cc3dd83110c7a1efc0a38661021a06e48a1c3d106c1197632e87be9aeb1d74a4f8d21852a1c8c37d408f9186023a078d1832169023e047809b008e3a6463b8859230600f46b48419083e17ac95894750baa03c46ba81cf01361cb402386d305c21cdc958828d0bae31dc69082c5045e46ec8968b59116544b61b8968a9a43021c6904d75851a021c63b82dd04963894396822f058a34869af87ba98db275439d89d2984739d450f408f9186023a606cd3d099e340a047c09b008e023ca4f8c0d218e540c6ba8ffb0e4e133c00887731a05303625f8c230101026e023809b0d2a1a44606816514ea21642ea908f0116130c6904c0d9d52318242cc16518da29d204dc04710b2026c6068b8d23b2011c606832b225a026a6b8cd730b9d33c60358d70981b011c42c8c0d0ece238c36885d508fa5562606c8590136011c86381b302c633c41e88c77181a4a4c2ea832d0102107c36891030daa2b7439b8d650fa220064d78a2d143e19e44004d6596fa1abc13287950f8133c667880471aca431a8a0d08f1a4317f415081911851230e1958a87008d216604d91db008e348434888c310b20594636d5b718d9348604d8d210656011c896cc0d218d44967088996981b31dc6064d218136011c8638d651d32058c0238c771a42175420f94009acb058c6b250c790ba21f454b86d29acb011c63b85cf0baa35cc27184cf0bfa3fec0c7832d1a0f364486946f385da1e0a04dc0470de6540c04d8ea916d2501c6b2409b8de6540c0238c611a0e1d9c368847d01360212860c9db1696277a630c6930d2a22bc46b803b11d200f43018c610dad341ea8180471aca005c1958b8d001e058c7bb839f074a07bc0fa86d50906341c837c1910b9d341e1e78d0706de419e08681db0371341e69a8d069acb540c0238d651ff635a4522841f28ea17543b4815d0da617f416e84f109d21ea27fdc03b007a1b526b4c5cd0b9e058c42e841f00793596a818d750eba355469e815d15b5291684780470daa1b443b48dcf0542058c63b949c919f11f452248c3808e1a4c34a86891ac921c65078b9713e9216653a80470d261a543488689155a21c2379c04710b21bcc46195031e0e3d7475488cf1ad23fea467c0470de6540c75488591eba230c78388cf1ff7026c84793f72306109427185fd203a510c15048cfaa0630ec4678f4d8022003c05648c394ea173c4618ea98d261a5405648c38f760cac8c192788de7011c37988c30d261a54a81808491871bcc42c80471d523d34a8188c308fa00f4a008a86918721640238f4d0116022446194891eba10927a6cf071ad13aa637980471d52230c045808929121732775c3131349227e4f589d9135e265c4be889f143d3aa653a8771210e376c04246f390b2011ca8186f30d261a546b2c8711eba3d7c01e803709691bce42c80470de63c1c6b28ea91aeb540c61d88cf0022003c01e8d749acb21643798f070bae359491c8bf7169247aca978f45159d37263d88c749acb540c42c80471876233c0088d648de7011c6e486f31d533a6423988c29d331b5436882eb0f051bce74c86f309053a666e480471d321eec2e781630022440c12586d49d33230c0234dc9aa06011c61d90871aea00f46ed8773001d35d68bf93349acb120c99a877326864d2c7239175076e566267dc4732205330639d89e4985f3a6450a4b6b8da609340fa940b22792cb64d1898b183e282a556ca750b9a4a0401e803709be12d2546c7c5095209f2438c6950d2624d4457801911ae224c719889c90bb1b546e786d080b3120c6ba805890b3011c3448859239e1eec19680ad23061b5436891452206092c28984cf0f05216602386890fee540c3e088590112022c46f88e3151a11dc738885d11ca35d40f6877110e20dca546c7c10f7e16fc2e6836f1db635cc8374859808e1fdc3e095030d121e1c738885918ee0dca42cc7f7008e540c3c38e710d12305c42c908f1ae62a34a7086b10d5e086c22193f6951b540c61d8d271e9a020c544c4730886242242cd503008e1a242e781631e9a092c8e785cd0daa107c0414787808e1f043df86890b7e0dbc76d8787002e38943dd844710b11e1e34484830f0e2a8a471c5130a1e1b4246fc6d30a2e1b52461d4010f752166229924322051e1eb1b86d480b3120c01d86d4808f016401487ed117e011a1f2c3f507e62daa023c02900b2185c02387ed0fc21cdc41c83f507e6526c3c383e5296e10349a59599192e24a21f2c02900b2185c02387870fda1f8439b883907ea526cb04885911861dd4289850d19ce363ca6d85e90bd64ac4b5a945f0402088c35083e491870fd41f9934b2b3224a464b917490b3185c3f083f50dde1dd4289850d1b1e1cb4a6d92b12d720eec2ea83d1072e0e34200c40305e21004162478790b201640148617008e20e41fa83f30fda1f84a4d88a50f0e237a452c36f1559216601480590c2e011c41c87ed0fc2))) (q (q (ReplayFast.packedGroup 6 0x11240e78d2a9fd7305c8f14d2f9faa457c19749518a860c941958feb0106254422485cb0b8a15c4478d0270741150e9ad91d9274e48a4383867f2d4109d656280870e6e0bb46e782e105ce30fc3f286270f72150c0268275182e0b8417688f084eb431402687b9010e478c1b6827503e6088c0419439227634ba8f1c627215e478a2a1cf150096150c2d78fda8a87150c3dc86750bfe4764728948d073a0e943968feb248241342e584f3084e1dfc6344c3f8fca189c5978c3f0f76326c1888ac523c74d6c1d5920d175230e41e98bb32bf204546e08970987f1f943138c3f158a01348f182791faa4d6c1008ab52419478e56286750fca189c8ecd35b274e471e91487072c1a5a828e1c62b162d47068e0878b0a5649c28e0c7072c3227d2576c62b15d946fe9a384630f622ef27f5cfeb19ce49048df9679131d46fe5fc8a21183e269a8dbc09b11c6175281bc773206d46ae3b895c6a29b120c42e514595463894115806d08a5450639d89f519b2274a783c8e3083e2172782c4cf212135d63e286550f8135ce3b987009ae300f401d80831ff61b5c34887829acb379c4e04d578baa17340c395f0883b011c152841d0c5a0fd46998839280e2c460b183f50c5a021c0a883250b9e35c48478f04883b0a94023841d0fd6508ca5b8a8d8eca44f2377c6930da5130e00b800f09061dec588441d854a130c31586270dde011c5b5841d002a0cb40b2800d1b221dec1f9900f074e2cbc14082db05c644b460286d70cea1a242418a8d299235cc6c78165065a043c05e80bf2ca6355c4fa93eb1829355e37284bd20f6175c60a914d13dd2a361b68a8c96d71a54195800f243a1dec5b5441d854a130c3158047083a1a247fd885d18ee004455084190da6092c7124cd187e6452220ec6ef054a130c313841d022218ac0238d750ef60fcc0418d950fc61a4c20f86d3225a31dc125804f1aca355c6684d65a93a174a6abc15d1a7e355c7cc8d649aeb0044723913d2b324d2c00c8ffb0e6e42a449a441d854a130c31586270bfe011c20e88c38ef6020c2398d94883b45d400893431f523fec01e8037205a16ec20e44c38dde230c02382a51a76004c0b28a75001a175426684c3228134ee1f990e69187230c69d4d7393be4d444f34d658f7a04fa6abc15d1a7e075c0a04cd18b7e334269dc6ef054a011c56786930d221a2449a801911ae00f401d803701060214acc86d70e6e42a444e8aad170612d42748540959f3fec37990c721ce0042379c77908fa1b42377c2a5008e1fb430b8839162e0fcc90e8011001a00641528839008e185c3f68b1707e64874008961f001a229c38387e10e6e526c3e087bf0b721bbc1b69144854b011c04787870d261a5434882a502c606dc51a46cb80ba1ea2152c2a50d96011c3c386910d2a1a4c3dc808f0bfe1bcc0b28a4501161da46d18d91180a34ec36b887d159d34ee2c48585017a0d343e24c0599e235cca5f412b8d1211e42d1841d0b221f14095804a8de71a5434986f2854b011c04786cb0ca61fc430a82a5180a003459782db17013016023808f0f0e1a5434985ff0de72d2445746cb811e1b2c37985150c76161471f4b258e0a3dba379c0470f0e1a4434a86930f72023c379808b010a0594522c3fd02a11b2e02387870d221a54349808f0c26185436584830de7291443e86f30dad2916522913d0dae020c567c2e3165d2916a1a82e71a751b2e023808f0f0e194c32786150d121a4434a86930f7216d43e28a450d9600f489e816520f6364472584d3097641146784a45897212c401b83cb20f528d60438081065a0542406cb8d001d1e1e04780470f0e026c406801706562e34007861902c606dc6ab93f318ee35cc6788c04901b011c0478787013617fc406875d10ea117451a8629169227ec742857c946b431c8db913c901b011c3c38c77011e2034043861902c628d47fd8a45083e3be48478d73054235f2522c047011e1e1c406808702c606dc3148c770c32026c2ff86d10daa291439b824f0ba6392c6b287cf1001203604d90c7101a3fec006912d165d203604d801500223c1c3b4916f16491e1e02394071aea023c023880d0fee2b3c3dd832d1ff63c1c314878708e6110c4848e989e0f18ec8c1885c959f20346ba808f008e46ac567863b10ba431ca829182959f46ac406804718ee023c0b18a351ff6133c77c8f070df21cdc02384cf1df2175c31485ff159e46fc22e84731e3e513251ac1b5036e28d28dfc6290bfe242421387cf23c146ae4068d75011e011c74c91ab010e368c89690c7165e460a8d5c04718ee35d404785ff24ee18a48bfcb49100105460a883a4901b011c63b8d75011e184c30c885d218e46ac8db912d22fe2cbc01e84191c4a17fc8df85b9101946fe632880ca36f1dcc14d8701165e133c01e51ab8c3250cc0068ffaa2ff011c6ba808f0c32431c42e9277225a2cbc01e8473011e17fca18516f85c20b7436946538ca619643df512d85c60b9c369464f8c9e19443df4d75811e011c04dc5150a321b42047c0470136023c89687f10f7e16d42cf86910d2a1a4c6ba8859090600ec4578cc50dad44b6023808f0d221a54349912d10b2020c04087832279451661594f6a25b011c04786950d2635d6044808b010a0ff4a814cc193e242944b9408f9186023a078ccc113cd023e04d8047011e) (ReplayFast.packedGroup 6 0x248462186990d2e41d444e8ca781b615ba41eca57215e044c2a98a23123623644fb89ab143619dc815883d0a9e2eee1d5833724c205bc6fe48a991524e8c18d83ab0226154c52b920d24c20cdc052816f01a6299c7a4882c94af16cc5c248a98b6631949d345f79886175c9ea43e581321fb431391f301321fb43f586270bfe18ac31687d907ca17dc34589211e16329c04c87ed0fd6189c19c85ff0c5618b43ec83e50bee1a2c4908f0b0f760c441d588a90e061bec14083d306fd22a65b8897512da249c454896907a614ac231878b0e86471479284948bef0ce465991f30bee150c45a88f7126626d44de89671376072c33b8db913324e7c2068d2f019203045dd82090d3e3c9452b4db98b5e2b4c4c0823d0af715ec6ea45438b5e47cc5b8897512e623d433b89630dea150a659c33920e61c4c6598a0a8bef47cc2fb8ca707562dc44ba896d124e22a4475902d12e6259416386771d623daa2fbcda1091217dc653c9b5137a26c465389668bef2dc44b4902d24c2052c71d85f71d06174a360c3392d4658cc33b87132c764e54b3b852b268a4e246dc43e58c56189c04c87eb0fda1b041f28be38b5e3c2c22790ef0bda3c542a084b087cb02643f687eb0c4e18ac1f291e28d8302643f687eb0c4e18ac1f291e3091a16bc0ec82551b1e47cc67390af06721b044ba89f317c626f28f9c9ef23d359344dc46c1a15e150c45a88f7136a26fc4b389990e72072c1dd8337107a03043604543881a02fc2b784270d3e32ca1f2c3e50a861bd40268fd48a87012c8f4935b274e150c91487392d4547a62d78f0b20b617b42a043e583b21bd41f28339275a283237ac5af15a50f969ad8b7123cd0ce64bc8a1116e227020eccce7274e497cb5181df0e722fe44c08b7112c502660ec8ac501322d9c80783390fca1f8c01382410bfe189c39b934b1e5a45d219cc099040a403c5b383391dce2b141e883e50fc253f43ba8d17001a40b400894991d8e429447443e58bfe189c3158929205a45d4653934a83b30ce4773809907ca07643f287e107a21ddc3df83f70b5606bc2ea94c10dd21bd41e4840105e20b141008d2fa15e3ebc96e4401969a4b720ecc3391dce0264315862d0c2e07643f1877721ea40b45b88e4683b3185c19c8ee70c5a07641f283c9158a013404c87df07ee100417282df0d161eec49086fb0e0234bc72f85cb016a064a200cac501321f7c31683f71c6236fc19c920b10fa0b9416f804d08020f9430b91e923e6481a90bc979271227da772c6a11dc9481e02683e50672026413c8231058201b452f845523f73f242b851f38b8e24842b187b90d2e02f404151e9922a1bf413a856f1f9302fc206d0af196a4b72200c69922be1eea1f2cc17067302642068b67201e0ce43f287e3004e09042ff86270e6e07a45628f2d26950ce61f28099081a10043f0877506711006315833887cb02642068205201e2d9c20083250f76367459e867516a60f943f1802704821cdc5fc94f687cb403c5b383e50fc2185c7e443e58e6e1dd41f24fc987a218ac816800d1c8e3f24a7b51d98b561efa206c40d21ef1efc3e08ee98b660dca206ce31013210343f287e3004e18b43bb89291a5753dc47a90f4881b2b1490580991b421224206868b121a326c95a440d81321efc20687e1251a1ddc97483f7212656bc94b81af0ac64a52206cda10c5a1f7c1fb82e5081a17dc652ce8304ea1bf22fbc9090dda020a206d13b0b8a24842b186fd0f720b04af04401813252dc1d98e310ebe2d3c3f1862d0c2e0f442008611182250842d983070bed100604c875f0fc60f445a7862d1c620ecca5b8401284610349a5892929ee08f461f90291d8d30fea7b83250f7619d49a3440181322d3c30b83b321ee1d7c3f183d11c6252dc8ec82e505be3ba438187231aaa44ec13a94ad0ad215c405f85b31a563b9461f896318a6259213ace830d521c0204cc0990112022c31594b70fca1f841e88a970e6e143428992d10b9a175489d82750dee0e541c683970e5a1eec6528d1708013b9e2d98fbc88031efc2d7920d0776100268bc36d2a413296396830f058a08040f9822f0d362d4c0258ca50b5e3662652cca50857339c2159466994b339c5118d7b142d10ae5a08bf9130509d604c862b296e59a204cc27501321e043f0956d0c5a0044006800f22ea229c4948011001a003c00c8d79158a227204cce31013216cc608409987661e2413a809916ce1034215892900220034007934b01f6229c231867f268e53dc3088d1706260d8c1e887e50bfe160a04cc27523b2026430890af15221f94316902d22ea2f8c87a4a9187ee1f7c0d785d52b0e3a9204cc27523b20ecc04c87c106e62a443f285ff0c5a24a487a8ee723d12a461fb87df1949026613a91d90e6e0ecc04c8ce71522519a8f4c929269645d49a394f6a3b32a543f1862d07ed09d604c827507663fae3b6939d05be5082772c97313764e244f84d2b92ea27cc9c489bc987f560477281de95235834b4a93568133179cb3e8617013109d613a87e10fc655b44a883f307a22b147f5935b0a864e9c54892290e724aca13ac27512a316cc3df4275958a09d4043873705da373c17082e7187e1f9431384890f761f9431389511fd60c9419580831a5649046c78ce7009a09e41008231226a01a41d080eb0b8e15c421386a49a57)) (q (ReplayFast.packedGroup 6 0x48341dd883d1442090450b483d8b66295c90682d70b6631946c78dd327d2314c9d442d78776286c514824186261dfc0f4cc5b066d076605580990fd61fb402681d904aa0b5c807820504a63a7441e824103d22324485894713de282c4d1867724c907a680781e912d227244cd80fb06260d8c1e880271e2e4d2a0f4d00f0a5607a449388eb12da25cc231867716821d0c3a288130c9a175c52890f92059204e29581c3104a204c021849a83d314ac80781cb116207a41fa864d22ea175c52848b181f622c43898ed91dd65a7c01348b181f6072c295900f11620c4c3268b1306c6175c1e88a51282e3c5c008802d10f205fa458c1cb11e622c4497817e909b403c73b889b1d8e0594576483da01e25e44fb89ab01f60c4c1b183d1004e3c5c006801100310b5e04c87eb0fda363c16b88d11226253c4ba8a23141a27cc4e88543839605fe2958ffd0c9619345fa860502fd0b5e04c87eb1b1e1fb416b920d07760c4c2a193ad06260eec36088b911f624dc4b489c913a6273c07d873906c60cdc4268d190f160f7406485231e791b06295807b12ee27d41898d79176e03ec634873709b60d8a2a1cce712ae246c46c897913ee275450d8a290e1a1dfc19b843701923dac3db842b902a0e361048be685af02643f687eb03b202ac16b838d27590f969d589cc871b0db43f58d8f009a0e344e9873914c21e3411982f104f90e363f58d8f071a34244fa438d9a2e44ec3f587ed1af22edc39b8c690bfe3714a6087e9071a454216bc95711b225e450889f713aa479450d80fb0b02160c7ab8f832b462c7a0ecc0ab01321fac0ec842b07ca150c120c97513e6269c12080fb05ad150e04c87ed0a86282c4d18fb91315150e2a186c112c6261c4c6898312fe03ec389831306c62edc1e88d308d830bfc36086bb13363ee44e746c192ca3ee44b946bb847a010412f4543a01e18ac3168ed922ea4d2c63994f687cb026421587eb03b21fb49068ce71b1e1aec6d583e518a61ce48e08982885702ac19287bb0856403c1028d9d1cee1b042a189288d8318ac59c80848a8745d461f934a885702643f581d90fda363c215898f141a38144e8442b8cea07641f2873908550f964fa961913a5076651189f713aa286c6398992815702643f5855307ca076408985b314ae1f141b890210a862aacb0d81271f8a113c055454383b20f942d987c506e202643f585530226295c81080ab0a861b044da89bd13622604231823d20520f443f487370d8d1b060ec85b30f8a0dc404c87ed0fd6295c810883d0aa6044c0558543274e1b0434587bb1cb2109c9d996770a5623d479789868d83497ca238fcd1a12263a0ecc3e501321fac3f681d90b322aacb0d893d22163bf4a6082a30d8222a634590ee8d832aac07a86c1210626e2360c6db0b321b0437a840d1a5e02fc2b78427275e4b741e9888987764604a63921103920784af546c189be1f1402583731cde347c21387bb0cea4e9c3608c75142d1b0663a963283b31b040ec85438b5e0f9404c87eb0fda3c2c2278be321de17b42b7808924161a2c80292132d621fa20ecc0990fda1fac1f286c10b5e32cc0ec86f5111201b42a183d10fd222a4603802709161504258842707a626f481289ba921b0f4c87a48a9911201b4af196b521224c448c445438a8642bc9524889a98244ecaaf41d98b5e0f9404c87eb0fda012c0ec8f8709be17342f685412416009a360c0990fda47cc02683e501321fac3608889115224343f489152bc61a2c3dd8ac90baa53043748d5a922b0f9404c804d0d8222a448687e911121fac48a868b004e1ddc9d087ba922b013490683bb122a022c28985cd212244ec009822504a609e41788a6923cd245648a8dcf0f0229f43de82e1242609e4a53856c921b482c48681af298208945c3868b0e4e1ac25c3c1af25263a9434681ce921b482c1fb887d0bee0b7c3de8279044a530489d92469153222404c87ed0fd60ce41f296a3204222a41b9868b0f8a1eec48687770eea34ac56485cf29822b862b081ce95931a2c0ab81611cbe5954197490d8d161fa41e88b87215e1c9c1b194c102964844951488981321fb43f58339009a3f54b4096a311521a2c64d8ac9004e1224486888f11ea2222564c68b19365a049058489121a4ad2454c3392d46497c33f8739238e58ea360c0990fda1fac19c804d07ca32cc36088a90fd21cdc63e8ac9010e578c60392e915c22edc4d84ae1a15e0eac96e8337156a02fc100856f0f7a45cc38581f915c1301e00a8017065e3672564c0990fd60f940268c7d0fd2301c3de8ac90fd21fb46e7804d081a34bc05f82010ade09e497482e1002131f63f4836d180e021caf191731b42094a603c7e9122a2b2601385130baa301c84849159a72373c63e48a999660ce41e888a9215e4b7490183bb191e0cd45648cc1277225b447582090cee22b61658e6491530db42fb8087035e45cca608d9304a517de90583f710fa38ba1f2c0990fd61fb4313862b0c5a1f641f28a570b66044c2a9883d0bee31948108be3015742bc9d393bb07a64824b1988f50cee1c4c45688ef24c20d8c05587b71776104c34f483d8b6628344dc8c65272917de52b85b3115217dc34587bb124215b406d80e5065e397c98145f78b6617fc48a883d138217dc4d8483d8b6620f448a85ff24c2052c2e990fb0bae) (ReplayFast.packedGroup 6 0x1b42426c099112e55ec2f785ed1099225e3bc91ec909b302c3bd90e705d21b5c86384938d26120a1ffc7eb0f8109068f9824105fe2fd47e689b0845f0264850804d0c5618b442684c30bfe0e24033822f295a24746d783e50106026416386931e0e174c2eb913b05460ce48f9882b1de2191c32281c303923762117c0990c5618b4261822f07fe0054006848301321dec1e4872d0dae0b8c16e82c5227647ea1ffc3e5065e020c34987ba87130264a0383890d121f143dd8c77039e1f042d9832d1c4a44ec1ff87eb0fb201348cb948b0c5a092c69c438981320e24315862d0926508c5464493a1420e2404c804d0c5618b4426940700ce124c63b891d0d26020c1f244939b7e18b43158493065a059400680bd1b220fcc06f8f7a89270264a03862d0bfe0f943bd80830d263c1c369823309263bec2b844939b1e175c6348493142230c44bc4493912e30041208ba505fe307c12f84931335225e5058c43139d0f96316862b0bfe02ac8168e4707ca4d2a426c7c50f821fac3ec8d3904961b4c38bc6d70d2648921c4c09907121b063b28a948713428402687c50e2e0264a038067071231dc48e8693126a445446b8019113a224c17f852b0e0a1e4a1c4c099280e0ffc426883d0e5a01a469d822f0d820fd43ed8389227a1a4c04246c19b1e34ec3f487370ef21b0400882d70031213604c8d3b23862d9c3f2921d10b2566400894f71d8e229c60f80188e2f026469d80670f821fac8b98249107a00ec38b86930de617bc6b4483d802a0cb40b295c1021e29d42b180bc8e2f00ec3498acf0d870fd4360c16320cd1aee458906487cb2cdc00c42d7a9aa1e2c3c696b3266e307c5d5898a848338dc4c541d98ad215bc2f6892101b61a5c259411d80be48fa055c62b0c5a004204cc0ab01321fac08e86270b322aac7b18d2508ba09040ec8efd21be33746328f5127d20fcc68e873716650766055811d0c4e2aac04c87eb1a4a09042cc87ed1fa6295c45b81d9239e370c2248fc5024e1f1212ecf79135507667b18599046e3f1405f81d88483403c102894f1ea107660ec82411ef2269a120cf7924b508de20c92e883b30b5c4d5411d815602643f587ed023a07642d7844f21de2f8c315900502ca175426f80f283b302ac08e91cf01321fac3f681d9201e2cf412e8237107a253c129832d064a391c9a58915002221342318019077614ac1208c8322e61ef46a391888483473c41e900f0fda253c3f58b3d065a004400c8325109a2454088831129ee0bfc35d88990b6622c4644814083b302ac08e91cf01321fac3f681d9241a0eec1208a23141a28844e887070a560c4c19b80bf066a08041f28c83009a25d438581cb0f7a3ccc32643e594462e944c7424181321fac3f6811d03b2483405583130482320c44b83e50d861c1c38c871713ea25dc07d8c6906c6180430283db17923c9a1f2c3e513de1b044e443e587ca233446a895313a625dc409c4631025233618983bb0cfe1ce46bc833727f622e449b896901821edc07d8335176a3d642a681e10843362c210489792ae236450889f713aa47944098978901f03ec407481381f60c4c1b183dd07760cdc060880f9eae108607d8f83072729fc549424181321fac3f6811d03b24834189824107261c1c46a891712a627d44e9899108c608f481483db07ba2f74a2c87431f2620921c9d67905fe0e4c5078bf513a509064fb91e51452264c33f8bdc83b302ac8e780990fd60c9452b87bb009a1a347ea8e771ca2043c59d411d83b216bc05580990fd61fb408e900f040a20f44a7800d002224540f4c03d1fb504762d78d8f023a295c63293e903d236ac4d341e999ce09040f489911f7226a20f4c73917f225fc81283bb062607a2120ca1b2b1e26aa08ed5331b1e339c2d7848d023a462421384410f8a0dcc12a824111a2244c4ba8a0d13e6285c4d38897039603ec1dd831303ba0cdc199812117ce203a120cd8f2312109c2108ce7204a282c466894b143225cc4f8922d134a3bac449873901f60cdc0ee93fb06c6030416883dd0f6e362c12083648843339c511895711b225e450889f7143626ac00c80fb07760c4c0ee8363066e0f6c1ee80c10666362c54982418a9a3e0c53f411d9b1e0c9437a87bb04820474468891312ea28344c781cb05fe4d3409c8baf038a1e4c1de8dd8823b012c67385af023a1a6c2108d990a3a3a8208ec04b03ba07cc409898b12c6261c4c881cb01f6047462f8ea1017e117428e8d9b2515204e11e8bf90e8a1ce446a895312ee27d407d836506ce1ed418f83dd1b161602120cce71446255c46c897913ee28a44c980fb047a0d941b391b30d8a0c7c1ee831d1b15076605580990fd61fb40ec85b30482403c102883d1162204c1b89065122a253e3158775099a553c2ea86972ab1204e04c80ab03b2295c3f58241040a21341dd894f0226204c50b8fb1131d204e102883d201e1fac3f68dd314c21c4c4098c531305204e2318c6b1026262a530ced9131a009c11e83d12051204e29584630e2631ac5db88ef125653dc3a1874514a2204c2eb864c909b20f4807884d1d8e1a5c31587752a9d253e04c87ed0b6602ac102883d1162403c3f58a2313ee479450d8c6b13260dc483289150c561dd4266954f0baa05946c44915801a004401b48b183ae062489b483d811243e2120ca570b66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c12783090f520b0c12846f38d261bca117c059045e34ec01185e715b2173453a816310f24af244dc689239e1abc0e787bb29c25294444c32d1ff521e64718695291508be02c822e909b363c4eb8a13176e28ba117c02319961de469d87f916ce4af202cc0230c5618b430b8b6b00b21d94426913d0fba08bc38b48698a7a1ea238bd4930ae215a405f85c101b6020c34987bb0ddf0c441f246cb94561c2450e43e5935a51c419b422fa27617b42e3828d060a14f436583a083d3185c316862b00461a240e786b305ae2174add822b01562a8404cc24b232d0166011862b0c5a2dac30b87f9109a1dec05592c48047026401180590c4e331a02cc0230b5e02643df87ed00b207a436d86910ede29b436886d308e611dc0fb803b016a326c05c856f0ada128c89d8921054634cc1e8887d0352050420691f31a5e4b741dd8c8f1112259a0f4c05901320f9444b83e5004602642d7918b0f7e0ecc02c87ed120a08bc213844127863a9411b814b03d2058405d800d11621eec3bd90e70cea0f4443e86d70946050419c958518ea26ea0f4c5af120a462c11793c30ada44ec2208ea5046e339439681e921221a5454381fb03e207dc0d283270daa0f2425182c502820bc48f992dd08020eec20581cb07a6259a1f2c023013216bc3df83b300b21fb4482862b0c5a1f6489e822f08820f940418695150e07dc36943e58b5e241411793c30ada171c45885af084e462c6c7890507ca19d43dc80bd01ea36fca648c65215e0d8c1e9942d24a61a921f2d13d0f7621743698c9b0172128c125900d06e508be2d785690ade17b405f85410976411409a840c80b3008c2d780990f7e1fb41d98905280e01641178d3b07ca02243bc8477227e23946ca824f0f722ab40428c6504d6059408784b70ace02f21f2c85903d30f94220803703d10f962b485ed0966150413ac473096108be02c8099280e008c2d787bf0c5618b43ee87d9227a230c1968165291a46bc2b440238132008c3138aab1ec6120423f822f046e1a4469983fb218d08de88584d31d4a01ac82b422f8132189c7b1847f09021664a03805910b2370a011c09900461a443b78059046e18ac316822f1146490ca218e0704ea1bea11bc76f0d2234cc44b928d116d08be0118059013229b43b786910c5618b449084c3114615c497b80b52aa9016604c802d94da1dbc3488205201e0cb44a78d3d01564cca011c099045e008c34487bb005a08dc22482d7112e3a94921914d01761b5404380590c790b5e315862d229908de0e786b322760d040f88571023b02d4197402d81321a243dd940718ee0cb47fd8449039e1acc3578e25227609946418571214e1d6c0754023823a008c1178099005a08dc9748015002e1a4c3dd910306da0cba016c22f0046047474180990c5618b4921885d03c241d48d793d500d61ef4971877b005904760118e830132047469d92e904831a4c3799474823b008c08e8099280e3a0c315862d2486078483d87bf10ba1f64349803b0dad07862f6907510b9047604c940700463a0c11785b30f7a16ac2b091c316ce41ec940884d0ef61d941f240238132008c08e87eb0eca00b4608411d804608bc04c81e10ad215bc6c7872d227602fc1208a5706e2036c1e4811d150e07ec0f882c5061e022c04384c2823b0cbc3dd8693023a226a120c1e10ad217b42b78d85004608bc04c8241112e0b5c8c48ef5002a3a9216bc34301c21eec54386932aa509060f085690bae008cb3e822f013217fc315862d04820db43df91890fb20054006848304bb092c36b42418672363c12041e1804659f411780990b661ef46c7833914c200b68e187e10fc618b41fb82e90e2e431a011c09900461faca5b876516ce2132011c099280e59f41178a3f1a7629f42b78d8f017e008c52b837101b6093c12e82d71ef21cdc377889a804759f451f8a7d0ad244ec151856f017e363c1178099005a0db48c48ef5065a540c2ea87bb07a212f412e886910f207840118f79134507867bc89a4804714ac3c5873f0cea0dec63a8d7b004610dca7c86e5050207841448c2910c20e9c40e88998392101243ccf79135121a67bc899a805b501c1b98c7701c21a4c44c801910f221a401688d7113a150c4744a7d813234eca03822f0b661ef48e18b670fc2216400891751c8e4d2c8168d8f16e6006443c802d0a8528fe04c94072cfa08bc51f85690ade02fc53e8a5706e2036c5468ac92882224c9fc889a95934b647bc889a951b171c2eb862d0c5617fc04c87dd0fb2523489e87b9062244b41d083a7066e39244d14a7d8ad2171c89d856f0132501cb3e8a7d06da1efc8c487dd2b5529f61b9834301c20f146c883e4947f18b43158099280e59f42d987bd109a1dec00683e4909b33d489e4389864a4a2c1e282b3074508be04c822f07121a243e284490f7615848d780bb1ff607dc46f92430da90e2611780671d061f142d98561235e052c1c485cd07fe17fc19c91f324c228fa1c4c22f1d0602641ff87c50ac216cc03394072502293c9218099280e3a0c2b0907b07ca1dec6ca8082845f02641ff8389045e1a240e786af227615c439884e525ed08be1c4809907fe019c850822f112e21346c7833912a6298639b91f3176e25a45b889b092a71fa40d78ea50baa252e20f8d9491b30f4c7e348cd8f1630ac5d548b78906) (q (ReplayFast.packedGroup 6 0x13acb0e89c30b3615465b8897a89d714842ba8023005a28ac05b855309d6212c89d85ed18d228742a883250f7641d45f2919904023f4c2b1928a8aa3289433f891f11ba26b4a38831318720cd43db877f01521542425c02d0b9a173c65f894926c514860168023241e27e4606852114fa17bc89d82a310961cbc6b782290d6e1ee49e18357190f270c63ed33d271254944ca484b8bae0cc44eb8a2513f228ac509895b123e212c50e4a7d816e008c2e6949314fa33940448c6b87ee4c62290c023181a270c01689f91456289433f89d7135a0c5463585d70f6e15344e189ad062a284c4ad891f11ba0f4cb228521238931ae0118c0d138602dcb024c0d804600b490789f9144a284c51589d712b6247c05b8c0d0bae17bc89d85ed054631ac198884b143a35bca4891309097118c5f28c97163e445c3a7874d21b6212c5204c6b945619fc4ad88dd135a51c41898c390f6e02a42a68c5d176a08046358a1d2b7e2a94629913098d7118c64b8b1f0e9a29fa606c37b004600b490789f91456289433f89d712b6247c05b85cd0b9e29d425e815d02c630345b59493143a1b2c4d68aed257a1c3427a948b03ba2d04372874f05122ed472d449188ba12446964c69ab7e473c62980ad0d1a11240e744eb80461fe46658d250fca3a3454b92c90a26164c2cd84ea98b70c24111827e98a7059442c96b10baa141c3d482b1057630a261fd20b263130367419281281e1cbc603c68f043e1ac25c3d29307ed2bb63b683f30fd121a61828868816f185c3158aed0bda14f489d80b7004600b4313862d257a275c4fc8a2b144a1db418284630cfe50843d487dd056e321c1774aed970e02dc30b86270bfe00b401189c315da2dacb0191ae970f189c2ff802d00462bb431680230c564af405b86170c4e473c5b58e4b089241ec0414b6b8ae215a42e080e501b61cbc89886ae95db27e44eb8a25143a118c515867f12b6237496f842d1e2654a42c144c38c5605740c685d31b2202ac2694251861209fc16087a8845f0cac0078297243a0e720f4c36b225102de011802d0c4e483a016c02d0c4e02dc69981e9251a0944261822f2b621584aec44c3805a02dcb0582510d2251b43f786271a6607a4946876f25d2130c2f7913b0bda355429e86fb151b0ac43d444c3ab5e34ca128c02d016e189c11785e7109908be699869114a2173c0d790c683d31dbc34886271a76553c53d913c816f00b431381e90d1202dc3b28d1d16d22dac86340b783d21a24016862709861de43bd80b7045e44ec5f181cf221615842c7422f8d121eec2e685cf26222a3405d957b23064d9a05bc6890f7602dc31391cf065a08bc05641e9805a189c0f4876516d600b4313825103d21d9468e8aed251e17b489d80b70046301c89e887d0a7a2e1c16f86931d521ea475280b305820b0c7e28c5926aa4bc2603c627112d2e1e68e887d0bde189c36c847f26723a92576c1e904a200b43b28d1d0c4e173474195ae84a307a401687650c4e34ec53d913d0902164c2c5859b196e24f408594c10026094244ec1611d49130e01680b705b907a601680b703d10b763138b38816f189c9768ad92aee02dc0d6848108fe2a8401e8237243a34720f4c023005a189c44e402d85ba00b42f3861715b229448438d33035e120c43e895c805b0b743b78691098607a401685ef2b922134ad092430da100b616e802d03d234cc946876f0d22294445b44c385ba1dbc348802d098634cc946884d28da22da426c76f1671130e16e876f0d2200b4011862d14c224842618bad15da0b5a261c62b0c5a130c16e86910ede2484016885d090600542678f0f18190b7601682dd109a2e1c60385e717c617325c3c765170d301e42686890f760b7401680230e2e2f8c2e685d50bde44ec05d8cb9039e02242249243147618f436a4be38d12238c67286af0eb64142426c2dd005a008c4268ad91793052c5d5d261138521365d587370eca008c4264bab85ba00b45c3cb6b16e71fa444b8b730d26431a5b9c7e907ee225c17484830dad2dae044895296731f8401187f8966728bc6bd8a1c94772c4c51d808096271a4c34a8080951b005c0f895fb09ca1ad253ec5cd0116021c672957a8e2f1dec66542dd83d229f43b280230c2e18b431585ff227a0b742eb913b05462a3216eca7d0c5a18ac3b2913d0046185c56784c3005a2bb424186d705ba1c5c22a901b09ce1ea2576c04f002a1a4c7838d9525ee174c20c856b02ce46eca4983750b82060409f4a8d858e237448f895b13ae27e45158a13143a19e45f586470c8a445c0e48e1294fb008c30b85ff14fa2a32567c77b1593092c369849389261b5a0f4c62b0c5a130c34481e908920b5a546c0230c2e18ac3168a8d0d26120c02c877b0dae21f49844aad9e52260a546c62d0c5600b416b885d1e0e1064ab14a7d8bae275c5098c43145d01660118cec805b00b402c4a618c5618b44514a3f81c20e22467c693119e0042458c3f32b56020a117c023045d22766658737109922263bc92bc845f00443fc8b6683c30fcc985405980b209040f0822e84831a2422491cf11121eea117cd3b25d23a0c12041e180b2008c315862d1c962dac921885d0d261a240f0907b2555016602c8d3b045e1d943f483f5227a1bcc44e88798b9a29d443c489da27a44eca038251810a05942ea85070a1e) (ReplayFast.packedGroup 6 0x28ac0e38a2e882b00b42278325227617b411483c5016e148c20a928b045e00442b184b28a470fcca9b42a3808600b401181c1089e0a8c89d83b5145628bc51287070cfe1ce437084bd0baa073c0b2913089bb0044259443d805a165c2d8801310791056016844f200a073a1dac02d089e226a0e0c043005a12340118553145628bc5098a1d0e0a070451287390f16148c1c6c67918ea21dc54c42a38b9e29d40ae90188383008c69d8ccb0e6e1de495e81630baa12f454c40b787ea058c7bb4043805a008c2ff8043089e284c05b81c1146e25ec15185d718610a8e016844f004628ac517857125ee2f8c25e81c78e0e36c451241c1804602dc4e18ced058e284c517891f11ba010c2ff802d135a0c540e385d722760a8c1d8838d038225ea1c6c44f0b625a6a0e3c02d00463b342d8843d12f502de011862713f2284c0168043089e02dc51b838d2b5102de0118ced07e6010c05b948d065a071a1c6c5c70bda44ec0168325071228fc1e28d910ac60b9e316862b0156003c25941c7a27600b422790c5039d02de021802d089e15c476685b11dea174c0e380230ff202da0e3c62d0c5600b4055800d076a134a05bc02d089e0fcc05b82e70fc502de59787fc8087008c5158a2f143a19e405b8043004633b41638a13145e247c46e85ff005a28dc4bd838d0bae44ec15181c18c8a191c0e381c11bb10e36021802d146e008c4bd862713f21bb41c68415004610f64e18627271227e220ac023145628bc51287390dda52b450e870519da0fcc192872d0f16147420a83a5073a172c279904c882b0a3414b806f0426231a1c6d1330f760c949c489c28087008c5158a1d145e19e402180b7884e31d2021c023143a26b45158679142633b4313802d091a154c05b913b0e5a010c4e183b1071a4c2c1e48c5d04024a6a021c5c5004633b41f98043291a21a439b877b0f7210945878a24816f008c50e89ad145628bc5098ced0c4e00b42468553016e270c60f8995071a1dec4ac438d943a28bc382867913f2247c46e8a250efe1a8439c84dd082a10f41c6886a92b3008c31389f919da17fc016854504960b7436b897b08ba375205bc02314562874517870519da00b41f98959016e0b9c3fe40b7804602dc67649598cf22cbc83d8281097a1b924a7c52310ef256443b8fde9203413411748f1864a5232434c5c7227650ec45847fd8ad215c42d88ef511e115ae1c28b8a871b19e41c695388a8b092c46186950da510de2398424885b19d43dd442b809612d21dac06b089640621c2c6930d2a020a16ec0db0b6215aa05bc3f32611010e1f98023261100b616e80b7005a1d7c021956e85bb02dc016875f16720b74345871f278e388437d86b10f520b6c4a042dd804602dc021802d0ebe2ce44e18a1d05ba02244088a7d0bde44ec2f689ad1aaa14f43d48309124a265216ec023016e010c016875f1672270c16e85ef227617b46aa8385099a253c37e89ad0502009c1e894c6870b21a495e42dd816e010c59c87fc805b008c016804315b2052c59c8baa805b008c59c89c3008602dc16e802d0d160e142f7913b1cbe1ac41008229156a26b21c2d0870b9a173c264815702c201bc72f8c07118d00b616e81950046275c5178a130a5600b45128b391386256c48f88dd016e1b6c50e86770856175c89d82a30e2631d4599878b086e1d0c3a28a4110a2205c326831b08520ed40b683848857008c50e82dd13ae28bc509842b0e6e1c4c5db442b8086008c2e781af0ff21f9a16ec0b708561a2c16e8a510eea240489d42dd816e10ac345802313ae28bc509852b005a289495e82dd13f2118c21685ef2276397c98e442d80862ce401189d71a8e55ea215cb39085a022c2a2842a885b00b40118a25143a19dc4eb8a2f14262ce44e1804312b6237405b92bd05ba27e423187fd0bae31d45a08c43063610b43a186050f6e153c8384b39816e2b2e011900f151b122453fca55257929f604488110bde44ec2f68d551cda14f43d482b105760ae452f8c590101253e736808b099a355c04286fd1b8e03844a0930e9023421c2e685cf0992055c6aa92fc8ffb421c974957a8a8b02dc021802d004652643fc8f0c89d71a2c0e744898eea133454f894e890f421c2e78485035a2b32215c043016e00b452884cd1aae17b42438545258d0b7605b877705b90d8e3bb8b388087008c05b862b0c2e010c3af802d19da28948c287fd0c4e18b42159493084e13aca139519118e0d8c3458c9a86c73a0c22a86fd09ce0d8a215ca2513ae27e423189c3091226b42158427144a275c27584950a3a1ea48b182db167e2b2a275c7030e3e409450e442b862a275c4fc895b123e23744848b6b143a19dc3db84eb17d61c0c6aa816b0d42084421547fd8bde44ec2f685c51aaa14f4290ca8d0df913aea8c87fd01050d8e16d87a88087008c3138617005a17fc05b89d719da284c51289f9145e403c231852b1386126c99f825506360f4c4ad88dd0c8a177c2f090d9102e20441b180fb008502de05b802d09d6179c2e689492aee02dc2758ad9029600b401189d7145628944fc8d79145e14845d546c588c603ec5de8f571aa21ec43da854f0e861b14539884b87ba29fa290cad902c6179c2e687ef0a4214e429a84d329120fcca3945218fde2b642f391f50cde16b4a6e44eb8a42008c50980b7005a))) (q (q (ReplayFast.packedGroup 6 0x134a03dc02319da00b414b844b088201ec316862b0c4e010c011876d01060c9c48093c3052617bc89d830505ce1ea47cc8d97095a40340e042938c5618b4016844b0882020c48093c3064e008c8d795451ff20a4c97d429780b201ec0168a370c4e008c14b839303810f9628e864514250e4e1f988f0852f01ec2b8802d146e189c011822f817e049650995a713f101ee0118ced005a01ec22080230c4e020c09285ef2276171c2b3822f1f320a5c0e0422f87e650ea092c07b235e052c01684410106008c0928bab235e3bd4021876d005a18b4315822f02ba2b041e78305071b375c2b6412580f646bc01684410106392c2d8812527a90a5e2d88d97048f050c806804906e9049601685b100861db4316862b0c4e008c1f9822f02ba0a5c56083cf1f32116c18282470f520dd4256906480f7008c6768043005a01ec8628b27185a073c397913b0ae202fc0118125059742bc1f24125817e008c37784c280f700b4021807b0b8a049467380230c4e154c16588dd123e26b44e18a1d13f20c543db854d0a9e0c549c48bba86c74c7c1ba8142824b0e1409242cb808601ec89d83050b8a171c3b6802d00460fcc146948d10d20e843dc8311084a0e9c02e87a9094a15bc05f83371359049621b90a7049a020a03dc627005a008c2b490190ae216c48138183038215c405f80230dde3642021c1250c2e00b456c85a9008602cc7a040438086049430b8ad9005a096c2f38a51210e0b2c011807b084e4c046fd8d33024a00b4011825b253101ee03d81248597021c3bb85cb01061a6431b429386aa08641bc41d985860b0462c4125804604940ec8293084e00b4227929883b30494213802d089e010c0ec8023253218ac316800d0eee00b43488a6d124202d42b684a10da10766011802d024a113c0ec93270527213402141d98046010c0928427005a113c22081d90c5a18ac676877701064c0c3818a1d204a28920ecc6910ede29842b58d3c824b010c016802303b2049451b829301c20b2c25942e780ba44ba165d00f0912434a149c12503b2010c01682930b2e52ac6d09452852700b40928a37008607641c6884d0bda44ec01182cb107a13ac2a082e7257a0d8c39b83930962158c149439388ba21aa149c909096a10ac04082230d320c9c149835704d607fa1b1d13b0bde545c040848b0d320c9c10e8293096229945d342e7810e3c14245871708550b2e5658042824b07641c68363008644ec016812509d60b2c86f85972bd2163a165c02d008607641c6884d024a005426e82e707260b2a173c5631dea175426684df05cd0e4e011804303b22134016812509ba0d8c05087370eea21ac006819511ba256c4d68a2513f225ec232846701f60e4a165c023008607641c6884d005a049426e83630ffa02842f790af10ee065446e895b145e284c4d689c3143a28944fc897b076219dc38987b705963dac2a68209084121de02187fd0026008c08792b7017a052c3f483d124791ff62448a55001913762d88ca6824b010c1c6913b09d6010c0ec8125231200b42cb84dd107a008c4268363257a1ff439b886b006a1174484808103ba23744ad8a2f135a287451289f90cee1c4c456486b943a2c8451247fd80460e340ec836309ba010c41e92bd109a17b42a0913b005a545c2458081085639b410b82bd0efe08cc4d689f91a8a25ea26ec023008607641b18a8c824b07641c68363008621342f6802d004616c426e88a9107a15043fe8f5b024920f604484cd21211ff62a0905b00924bc226ec043005a12247598a5509b90d8e1b180428eff0ddc13b4125805a16c42b784b10976036c0928f050b1e122a1c6c1d9008600b40118a510b9e0e34aa294ad0dda3b742e581c10046058c95e45cb810e403c0b3438d83b20ed2173c48b09610766016862b0c5a172c89d85ed0a82076451b82e70156003c006803d0efd0b9e0168a370086171489d862b0c4e1ddc992892100ba0b0434886971e2a31643bf41d98b96076401185cb0b8e0e34313804319da1ddc49087b90d2e1a640418dbf1f9202f20ecc5ed008600b42d8856f01b60b9c3bb89210d3207623bfc043005a008c2158ced0e2f020c1478699064e515231bc06b00d2340c39a84cf2645172e313838d005a15a42d884f7804607021c6c0430046403c67641c1938627e4098d38912f5010e01680430bce185c2d48ad90b9a070467280890a62143c33584b9030207540988f408383010c03dd4950059010e01680230086070403d8a2f09ee109c227838d143a339c63a44f780460704016807b146e12ce4bd89c316e2284a1c6c023005a1c5c220838d0bde12cc44b8ce4896717542598161162618dc04044b38baa225c971438d970e4c62142cc9b1ff501ee016802300f6109c227929080f70704021802d004601ec0e385d70bde44ec2f6837d039e19d4347868d2aa6028451288dd12b628ac5178a1313861ce438393fb050a0a1c37084bd0baa052c059923d0ade165c4fc8ec52be50df634481ce80f700b424680230aa6363c5158a2f143a0df451287391b6201ec27b838c86fb008c0168043198e27e450e89ad1456070433c89c31b1e2eac0a585d5082a12f426f84b10dca16c41be92c2882b143c20f8ea4876b071c01642a380d613140408166838f555c48841c18086008c15181c129220ed420a85cd097a) (ReplayFast.packedGroup 6 0x284c316862b0bfe1a2411785bd13ae14ac3dd8c1b12f62b3c027828f0376192a147c329022205041a1906483c3008c31381e104a3270c5158a1d0cf256744f4424799fe26e2117c68910ba11cc8d140f381e607665158a2f144a008c4f485ff0c4e27e40e0c5470afa1194233895b11ba2a0a0b3c2f10afd03ce01186270ef6078451589ad138627a418a80f3143a04c68cb823307a640a2079c9f900f7151c33c87b680b32cb45074043a8ca279a01dca0d13be273461e89ee805b3ecc4ef4023805a010c01186170fde40e2011c0f32276010c01d875f0bde3554736951700b200b4a7d802302ce020497e832901c202f40d987e8804703cc89d804300761d7c2f78d551cda545c03d8059004600b4098816701021fa41e881a921260a5c2d880db048d059e01d8023005a010c03d80f30ebe44ec2f78d55257a14cc26685208263010c3af8023091252d43f440f38076294403d805900861d7c4088023257901ee02c8023005a010c01d94fb0ebe021c807812500f617bc89d8d5501e6545ca9a828f060a54643dc85c90f52020c0b3813101c202f4087911d138631f44fc413187920b14100813082cf165c2c5858f093e52a2098c9ad156a270a03dc059008600ec3af900f010e00b4a7d90870b9e484c098957b0ada01ec0ad8da1010504c602c85cf029600ec80783e4824b021c0458d330d22431a03dcd5500de0c146eb40598076010c02c807b22761714a9a40f39aaa4d2205bc7a305b61bea03dc07b016e18b4313803b0046270c4fc802d008611040798023026103ce81e8b9f2a82020a05bc023008600ec05b913b0b8a54d467640b7816e01ec31384f6816f555c016407b8046010c8c2803b80f600ec07985ef227617b401681250882159c05b8023038201ec01d80f30bde44ec2f6802d024a11042b380b70046010c2b081670eca4c443b6876b0baa442cade8d81201a2dfc251910d190e4d120b3c07b007603cc2f7913b0bda00b409284410ace02dc8f6807b007603cc2f7913b0bda00b409284410ace02dc021816725261fa20b3c441046e3a942b385ed227617bc0eb8cb9181640341738305095a1ea205bc02d00460c94826928b071202dc1aa8223043a05940eb8379006e00e4806412580460494016803b146e0942092c02d007628dc07985ed227601ec0118043064a413405b852307264af43b58325209a148c95e8533045e4a2c17382b90f5103ce03d85cd01e63394044808b18d6008c01d802d2a8a01ec2e680f319ca437c22583252502503c826821d045e0d62079c03b0ae202fc0168edd2a8a008c092403b805a00ec227807b0086008c07993c302ce1d94988876d0ed6175488595bd03b20a4c024900c82cf03cc149803b02ce17bc07993c3005a110403d80230fd24a4c905823706c5059e03d803b0b9a339461f80f3805a00ec220807b0086008c07993110eda1dac2ea885902c64c02079c02d0076112c011807b01e617bc89d8567076a059c1b18393239a1fa20b3c043005a059c1f98f5121be46ec088832d16ee314a0b3d5031a3a0442079c07b005a00ec01185cd0b9e33940b1815d21be46ec0798ef5239a503c94082910656010c016839d05860aec1c640f381e60d8a01dc16700760a4a14bca13135a270c744897a8527008c128c07b03830e4c0e04167805a16c40b341c7882a17520b3c0230ade03ce05f8296807701ec01d8023008600b4adf81c70d6e2c9c89d85ed043e1a3462988c68077059c03d802300860b7414985ef072603cc01d876b0d86207a01dc023005a010c03d829301e60b740b383b5007503ce021802d087a03ca01dc377227617bc40f853304a200ec8c44251809612d423b81d8807714cc18482510f5212a456082c1056e146c13b85c9291254f401d42dd80f600b402185b101e60b740b183f5076a17543f284150f3612c2079c85902ca03cc2ea42dd80f6010c016802302ce16c416e85ef06e90ed61fa87e886eb16c40eb881f0a6612ec024829721be0dd405f811102850b762e685cf14ea058ca4480f3001e134c01e89150a6e366a079c53301e5059e011807b01160b740b3801517923a921c9c02d0b2e3bf21b1c1d70b620d8a0b3c2dd052617b42f78087011601ec84884d308464144011802d00861db404582930bda021c03d82dd2122134c2f78167082a36540ec839302162b340e043938b623d4a16ec04300f62bb214bcf7913590a4e03d83b483b31b2c210407b804600b4021807b0c5618b400682970eda392c14981d90726189c16e81c083b3112c8d7907b27aa056c037830503b2375a16ec07b052603841948023008600b4315862d001a1db42ff95450bae44ec18282e705b90a4e011807b0c5618b4006829300260054458862709160702259c2b70f51122e14985ef1f32010c03d80130c5618b40068015116244ec14b85670ac200b4227876d0046122c34d836301721eea245d2f1060a092c24586d70582127c3d4448b8496116e0248278884326b450e95a514490a4e315862d00f6003414b91af02960a4c1f2c023135a270c1e9921085bb0f943d4429780f6189c016829706521bb40708a370b8e36fc05e42978c5618b403d800d052e004c00a88b10c4e00b401184dd03810a5e315807b0c5a003414980230c4e00b403d82dd03810a4e00a816520f60cb41f9839f19e2)) (q (ReplayFast.packedGroup 6 0x206414186e480171ae401189f913d228ac2a389ad0016270c149c3152a7233f41e986790d0e209a005c02313d2284c2ed89ad1d6a27e42a3967528e2018c88b895b123e23741ea87650fd20f44189902905262f0400580090c023a3a21ec695123110b6347959488430574adc44159622058c1f8c0171d490f963448c7687ab1fe403187e100f62d9c44443b58bb22052159c2b305410e4e233839282f31e4457a878d0f1605e479e43a990421fec07e85008727180478f41d983b226fa1c6c2890dc90dde00680f286c71a5412488de85af275c21c8a1c846f277c5248a0a81e7391c008800f2696566445390a9003101ee031802300f6011c092807b00c60d8c01180471496021c3bd841d21ce0ba407987e1152a0f4404582371d4a2b342c7814b242611742d387bd218e01343dc86890d2a17dc48c920106ea0b5c908905486c7018c011807b008e0494045802300f6011c3bd806321ce0ba4043841d01e63a940a58363218e1b5c33a845d24c247f44da87b7215e53245de896686eb49844dc4363810e1dec5b9407b804627a4509806300f60d8c1f989c307560bb466589f90fc20f444ad891f11ba021c18d838116e2052c4bd85cf06ea4a340928fbb1706289499e8a1d132a46944eb85a500922b0c25d87a12a310dd62ea83f313860ba4176808701163a9420a80f3159a162c99e812d025e17dc4ca43638fca1fa43b687f886bb0054aeb42d7936626e44dd8c9d13610a461e989b880f70b1c03180230aea0a44512805b201e0fcc16b807a8643088464542dd945619fc2a385db12b6247c46e8a1d1cce0c7c18e82af052e20946c5835c80f728ac509895b123e15d4517807b23be1c1c3008605100e21fc7ef8db085af1db43f442a7954a089403742978c0a3f72148c02300c6439c69d877b05d2465c09289e9138628ac1488a1c8383137c8c840f3802a1a4c36c80ab883e4242031c0230bfe189c315862d00c64d0c0559175001a391c00780370a8e00f40e08047045e5664a518cd90ab24d2c21380f2845f1a2442e41c180c633b2079ce2b0969018e117806301e6008c02381e103824e74348900f0c5a18ac31385ff054e0a5c4fb8fcd130d0a5e01185ff0c4e18ac3168063201e03cc0238691045e0a9c01180470eee0a5a153c9b51e42217214fcc43136108be01180f3008e018c0e0939d13ce07844c2900f1f9a26ca0f0c691206d070601180470d2218b431590c681e7008c3138063201e016c011862700c6403c2ff89f913d2270c2a389f90afa0f4c22e8f1d12b901ee51589e913f2070451740638c56008c031876d00f6011c9ce87eb05d20b7c3df86d7284212945c0407b8c4e008c03d805b01e61234313807b00c6008c3c482c70bfe247c4ad8a2b142627e451289e90cfe176c2a381e1135a08bc50e8df11e3e191488b846714a5078651289f912b6247c46e960103c23c7a117c2a70c5a18ac8628c2d1ade240464541e188ca119c18c83171b161fec88b81c31102176483140f380f6189c2ff80f313f2289461e89d681e7008c4f4407b8046189c031862d0c5617fc03d869d171a03cc11788c303c242bc4f489f9135a0f5473340f38c4e018c03d8689004618ac316885d175a17fc921829f0f762df4192834101e65b0c4fc8fa912f50a7e31586270c5a018c03d868910ba490c5c68bad1c4901ee011862700c617fc03d829f171a230c1538a1d13d20cc45158a1313f2270c33c8320854f1db41f98165165e2bf416d904d0a6e1ea402e84e520f50a7e0118a1d13d204c64eb86cb08723004515407b80c618ac313802302622e3446181e113d242bc50e89f900f628aa0f0c015004605941968c051b2104c6313862b159e50fa079c04f0c4e008c2de862d0c5641940eb8181031201ac0c591670ba6565c6cb406381e604c4011841d0c4e018c8ff8a291436270433c8bd28263008c023877b0c56189c3448e0703c21b4c125824d1c4a490c25184a10f76230c22687c5017202ec05a837326b205040c585fc80c704c401180f3083a189c2ff8063141e27d450c8547053e0a9ca6491d6854f26fc4d4892513223ab4aa58976853f189c01180470c56274c567899105fe363c5fa406381e6008c02386270c56107409880630bfe0a7ca6482a705ae0b744f7898711b225b216ec77b052d0b5e4da8fa912cd0a9e31380f30046011ca64877b083a2b4c1b6854504960974254827b065208046c7842d1dc90a7e3bd81d9052e27c479c89c8852f0f4c18d82938a8e1edc1b08f1f0cea2d92148c6792b050a3e6ec8ba483b307644d840638ef60a3c1488293215e018c4cf89f1130e0ea4592406387a6151c3db86750cf21b4c03189a485271dec12586d32a9642bc33a83d31cce0fc2148c9b9133226ec33c8705052242743504291936a456caa58966851f2b3c147899b139e307c4c1428f83b20a3c33c8290851f07641478291934a4f044c6428f8e0a2e4a0eccf39137504c601180f3083a011c315862713ca26cc09881d903c3008c023877b083a18b431586270d1208bc70382d724863c1c35781cf0f761d6ca70938e83b3278438289df03b2271ca6482a683b312342958acf174a2612098c77b133a04c44ce89e10e0a07644e3899d07520f4c7b7829f2a9626120ecc48d124a2b3c4c240f383b203cc51781e1004627a431389f90a8e) (ReplayFast.packedGroup 6 0x27a44fc85470086270c03d9457144901ee02189c3001628ac3f7802313d227e42a38617063649843db814b0cf20da450e4043804627a44fc8547072e016c95e83f502c6002c0118a2b13d2185c03d8042872f002c02d92bd0fde28bc515861707ea058c3f48737072e287433c8a9d0f6e0a0418883a488eb3ce44eb446792ce3fbc4cc44658bd64ac4210c22515490fc6005861707e1105654b851325922b342ea85a112790fc695885cd0842173a1eac48104a10e5e00586170fde0da65f185d480b7002c30b805b06ba0ddc011836913d228ac4fc8a25246e270a1bbd2a1160d0da6005861700b60fcc3f2435d8ef61f8202dc05b0642052c5d5805b00161fbc5178a2b0e0e185c1f98d3b1a3a289439b867f0dc212f49bb946308ba317a190c00b0c2e173c0e3865f0b150a8e34491a284a3002c30b947d1599016e02d802313d228ac4fc8a250a8e19fc128828397a6270a128c05b144a28ac00587ef145e1ce4383867f004627a430b807b220a580418986e1135a12f4b2d904c80f7289433f83112c01016e011800b0c2e34ec3bd90e705d2465c128404387e20542005c00b0046011c021876f0d221b4c03d805b0c7a29b2031c5592d85016e011800b008e010c3b7841d00c634cc946807b07ee1a44369823307a209240408c9b215e0d82021c0630016008c02386c1083a010c3448be30f7617342ea805b2cf502b64d989e71f9a261202dc0230016011c0218be30d12018c2e685d5211e53840ab901f00dd010e011800b008e018c02d804305061d94525873701121074190926107a60c6c0a58ea5038e36dc56680f50daa08cc1b440438016008c02380ad00b6018c02187e50fc21d940d7808925263d7c75281c7096a1a4c88986d504d61f02056c05b00c6010c3f281af2b3e008c005841d00b6018c02187e5035e173c84791190baa12f40448ea5002e011c3f087651b1e1cdc03d8a91015a305c116404380161fac03180231ebe3d74151804300b6022420e8047072e3a940a5816101022a1c188832706ee552c1ae92612d6d0ddeb61926106ed0e5e39b84730d26109425884bd0b761eecb61831123e60ddc5b88977153225ca1bbc9b513762514733435d8672286ca6493b68263107c24140438016008c20e80630086175cb02936c8087008c00587eb1b1e0a8c39b87db00b6022420e804700c6010c09892610296071c2ea85cf1d4a1314211831b07a617f436a818b046606e407a83688087279c021878a8547002c02d8063050702240118953008d016e02d800b0046107403d83f6838300347529091001a0a8c2694131a3fa26ec66b89b080b7002c011841d008e01ec03187e50fd21fac39b877915420ddc006800f122a016a056c0ad026207042df87be83830dbc1ad80bf0ab6151c8ff8bb7139104c64f78237184d02b64f289e71882278202dc1c12121002e0058063015a01ec02d835d257a04c456681b305050d7601180270eea13345778a51107a056c84785fd2b8620d2098c07b257a04c40568a1300b6270c005806306ba0e5c3af88110506300c24283a90aa10e5e098845d00c6332c39b886a86bb016c4e1831b00f64af409880ad004627a40058063082a1a2c4bd83d508e2468c82e89ac826302b4509802313d2176c02d89c3001601ec0318d330ede1a44b05848108f20f4445187f9032a06cc1d588110b1e0c6c84785c327b6044c1c0837f02d60a0437d871f05ae1b4c2af8233014a40a40a78e0d01a102b602d800b00c610b4005807b257a284c02d89c3015a2b340838550815b016c4e1831b00c60eac1e983810296071a02dc07b00c604c402d848914fd016e098800b00b602b43b584871a39016e00580631996016c04487790a26145c93585d502ca444202dc063199601ec02d87808263002c03d8023026229fc3ba84cd15de009c9758a9f02ba05941cb8467118d04c650e802313d2002c03186cb015a022423a8131144a34044eb835d2222004c232413180c601ec005802313d22874056847501123d744678465002644440984475943a11d4098448b8e561ea2244c775278e332a243c0630dee473c265846488cf355452f446580f6018c011808514ea423c150948520ed10b68879606882b2954011810707522b3424395d109090f5601185c32c390ea60838fd883bf077c506427786d609da1c9c1b3035e071c5664321937226fc4e089bb215226c2143c00d1e9902b6005807b00c6008c42c84151e99016e005806300f6216467983f5243a0044056400b80160a1c011805b0ede1a444e1831b16c10b760fa824e850f002c03d8063004629fc3ba84cd153e293c2ea908f02ba059403788c70d2e29ba141c7e920061f920bbc31b137d03f640c881510060ea407e8f588017008c00589e900c6284c4fc8a25072628ac33f805b0bb605dc4d682830d3a309c2138287145e0b746b786af0d661ca419042dd804610b489842879a121c1c5534283945619fc2a385db123e237450e82dd0e9e0abc613887b1fbe2a620bbc3132c01002e0318023142627e451589e90bb633cc1e8800b066205dc4e183ab182a27e448f88dd27120c6c1c0837f0d0a05bc0528287109105de005806319e60f4401189f9142627a42ed807b222e0fd495e84f507ca28ac2a385db12b6247c46e8a1d0d9619e4157887b104a309c0bb8df11fbe)))) (q (q (q (ReplayFast.packedGroup 6 0x381a316c08b061518ae7038767045d0a16344828487370f1c1cd46278c3e167c2c74617982e1e545a245fd84661a244f78017083211cc23e8c990d5e3884127872922de2e043f58a1507be0d9c12380fb087e25c22fbc0bf023d17763df87f1182228541ef8bd90f7e1fc43e28c1106de25c44f780fb142a0f7c6bb45d98afe2cc4044910683af3ddc791839e834b06940eb45bd969217fc55580f50b7902c62cc80b10ada15bc2768455002a10646f1810b01d706d42c540b18b3217642ff8f63155602c48c480eb083201ac22a45d9817e2d242e5cf79135d1726035806d01d6004c11845c38ad6441a2ded0af224116168938bb3135515fe2cc8f4b155515ae04481b516623d8a2a8c56f231202c400a8aab26f61642291ca330a4642822a2c5b3194d148e50f837117110ed6519848d004627ac50f8523142a151410782090422265c5d089eb12be248c4708e851c720d8c2d3897d019a32bc2ee83b48a8b287c4f5848d0046148c50a8ab10f622e82291c523091a008c4f58a1f12be248c4708a31231e1c4c34f86a70f6219f433d821114b61572291c3bb091a008c4f58a1f0a46051c4cb820f1ed22ac2291c97d166a2242290c047141114061198a9289ef08a403744f593d62e5418a84df85ae271226ec5530b663e045bc44c3896e12ec284854109d23c2a255d2611369122620f848791c6134a23ac473088612d2212c7b9084910b631a80050c7510562a389ec87ab222c4fd4397802a04421c5c0e91e6203a403489d907aa25f42168397082a0d641c58221132e01042b690fd030e28540e58d85089222bca6c80bc882b0e5c074806915e50e5e50483d512fa154c5bc80fb0b5628540e589d9072e0db475f8996872f10b4a5685ab142a154c5bc83d512fa03a41ab86ad082a0e5a216d15d089210b21cbc47500d20f541cb44758b5e115e2278d84872f289c4ec8397009a19d47ea9347132d105634484150d5e1ac42248221193622ba20ac4150d5a10b6a568a08882b03a4035928b07e32dc44e243d59906013c0a4439793b2118c3578b45084e11444cb804f00de05241c9ceff12f90526074836f0b6644e40a4436986ee1abc04582e106d21e921bbc6af1ada1ebc1b4c4ab1c410d8e3e2832194120db41b8830f935e0c4c4be89eb054a41744e242978f6a0c7c18e8581052e362a16bc41d14110b1650482a501c231dca038693115d0a4e02389b6850f1874994427787763842128c3bb07be402a10ac005136d05b60fb87b911be1b4c3b986e902873be400741258fb21f6c0dc4103800a1c040fd8dc721e6022c043914a818b162c2c8862f0c6202e401c8f510eee328202dd5cf22f1010e00286250b0a3a62011c9eb2cda287a005c2d713d100160058023000a107430b80472c3e20e43f6835d1f421f848e18ea5038e005c34986d5049e305c5484027985626444c68f3913050016021802700b6002c30b8043183205b44fc802313d21f843f287770ebe4af41fa89c3000a26b4062933e80b708544e180430636040c02d800b0fde0854081933f0c2e049495e89c3004627a402189f9000a26b406287e91f42424c0d49389190e25ec2e789f90bae197c6d28142818b0654517873704a22874b3080c484a3574c3458b44818b2894517895b123e237450e87130189040e092800b042a010c30b8d331f42424c08188ab1615040e005821513861fbc517804307a61dbc7e68995024a185c6998fa1251a1a4495e89f9271225ec3698233049240a469e89ad0652040a092c00b042a270c18d80230fde28bc0218617010e1ddc3f4887d05be3f344ca812504a2016e795805a84a328944e189e913f200149c489ad12f6321c13b85f7044e00fc02482d7157e275a092c00b0086185c09242158086403c53f41ab8e46360c3d3416d8016185c5838377050e06cc0d78b0b159a17542ce8948804f022c0b6808907ee009a0b6c4cd0eea002c30b8a9f293e1754a8b955880b7002c30b8b0b159a167432f90870909010e02d804302da52dc517416d8086016c044800b0c2e05b458384150fc105b601189e913f2151c021805b238628ac512867f0506237401189e91456010c02d91c313f2289491a831d063e0dec48f81aa80b7016c1908a2b00161fbc51780430112185c216816504a20f5422e8c5f1449016e00587ef145e28ac02d8a2502da41e44ca416d91ba008c4f48a2b0086002c3f78a2f13f2016c5129235062626b418d89c3063a0c7c18887390e0e13d448f8db10dc60a040b68a1d044e08541e283f0842b008c61491d083571c1c39c86e30356481484d821482db40940d58ded1fbd01ee0cb816d1045016e005861700861de43f487ef0112016c011920b0de601ec34a83630da2239436988e3061e142411981ed03ea0a4c18989ad07ca1cb422b94e921c2413416242938016185c021877922861fa203dc0430de6002c30b87790fd2482c01187ef145e28ac4f488c707e221e40b2806d0cbe198c0e391b71c0e41f450e84b108e9010e02d800b0c2e4af4021807b07262c1a03dc05b257a010c5b389c30636008c4f489f90a8e28ac03d8d4b144901ee01189e913f2151c02d92bd00862d9c4e1831b1456002c30b86b90fc21f943b28a2f07561edc33c82931e5228744d6899525263262021c05b257a010c190814b02c62eaa021ca2b0046) (ReplayFast.packedGroup 6 0x17fc2e790d124f20ca48c1443d80c22b4c21e85b300c6023c8e98f8d083a4db418d861108da285412386a90e2e139a354d36d1f1a175c6d485ff210e139e3db867927d511b6030861115a610f42d9808f165110f604780610c2210f423684e70d5210747c646a986da1bd468b804d216e1aa42eb89ed0d87529453a88e88d53175c5a58641858a2824a07857089cf023c0308611087a07d4308808f09ce18ce1f8897c89cf139c30bcb4b12d9139e7cd8b5d2ad111b66df808f00c218441b6843d16de25f42ed89eb0dea013485b83f10c660c943dd86931676367a21eca1516de25c44f785d706a328544fe9389211226e41888a751a2e529454388d680c3023c3618061000a0ffc3f58c1106de38c44fe800519b625bc4c489ed067f010407bc1cb01f60482030c5d70d86018419f80f7011e0d442b6856926260384207871727de4a049e1440f8d261db21a8ca09068b2d2c4f6433f8bae1b0c03088ed206633bc0708a871b8503de3e2836f011e018c50a85dd07be23b4677903f01c2370c81a8b8d2036115403684e7061629e2030c08f0d8616cc2cc833f00c203dc50a897113de185c62c87bb150e1a4c46b40f78b5e16cc07b899712fa276426e81cb1d7d03de35c85af0b320f7c5a589031182261c76989c90fa6190430380410396048411a849b1caa11b407b840f1be5018636185990b5e023c2eb8063068a005c3498fd1083201821a3cde90ded0d162eb83450d221a54116806d08aa15c40708d9f2a3639aa1a2ce09206207b415c82c11a163f4219fc6c30b5e1664031833f0f7a0d1c1a88345057e246421e9031002e38221a3c6c300c60cfc3de891d0b32023c63085d70d860cfc3de8063123a1aa41a387ba8def28241ef86f68d530d5c8d083270ae23f4420c8ffa867f1b0c2d7808f00c61f041a6833f0e5a1c1480d86a9002e1db620c8fd08e0b1c14036966b10bd1cb65f786c28e0b37d4273885f20ea45bc18546f78fa62822361c08f014600147c64491800a27f2051c0a30d861bdc504904312de410c0478f8d00c6012c4ee81cb169227fc4c4864d0bfe072c28e8c4b1396010421c849109311bde36180630146410c20e81f50dde1bdc4dd88b5138a23dc499898112ce08d4382471790ea1a446d08c9b00791c160e58d4d15fe3b2c20282f905e60efc2038e8f0a9637c237bd6310aea07d41d58eed149a0c6c70588eb124e36a40d08aff1cfd1bbe4b589eb1dda26ca2aac5db0aa91b0e04780a3208615d450a89710d8610744dc86e5863636a452685051fc6353ca9646c3811e27f2342c9df046e1562051c08f014610746f4868516922852342c0a3083a023c6f48685169227ea342c6851696018c4f5897d2992008c0324685814610740478f8d1bd230c404780a301ff10744fe40a3811e03fc05194c90d861a144be896716ba25b2361c08f01fe028ca6491f28d0b07d43428b1b07e103fe0fa863523fa091c77680fe848f27bc2a389de81ff18d486091fd0c6a1ed42a3854b127e240c5268da90c0e18246fb40a3811e018c09f869b0d86262c4e689df141608dc4dc831b128e242c46487b70aba091c11a8e0b200e19ec0518239100603fc41246c383ea2c6a34dc9f12676276c66b89c88d0f25b4342c9fb1dda26d209fc02323c1023e3f88c17011e005c3498fd1083e04fc3ae86d3049e44b4380413f8fe2305c04780170d261a143df85ab0b6a018c09f96668d0b1fc43b286d3049e0ba431b86530fcd18d674280050829185e1889088827f018c3f88b5515ae305c3df85ab011e005c34987cb027e00545ac87370da608cc127916f1a921e9c7c7945f0bfb07d40aa443f977a25ba09fc08f0fe21a4c65e87c0811f1fc460b8ad70f7e16d409f808e87370e8c1ce81af20250a161e8839d03e904fe241916b011604fa047c7f10f7e16ac2da806310ea0a1420e808e850b1fc41428765152a1f8c36b862305d20fda142c06315ae1fc43df85b50b5621d45aa81f502aa08cc36b86d50e6e19d45ac8023143e36d434f41f587be3df20aacde725460d9a047c08f015f27fc3848a02815736344f6408f93fe2774501962f1395018e344808f002e088472980ab1c0e1e543df80630b6a16ac55140638156381c3b2808f20961a2400b82211ca61e540aa8737154a0dbc35980af16b2018a0aace3115c62a8a057cb59071502ae22e80af0fe202aa057c689011e08843598327015e2e3400b87bf09422a8c718916b090604fe3b3917a8157023c1108e5320960dbc3448aa5064e4a9c5c680170fd61ef43ca9197046607d40558d7f01d233ba055d2a7015603a42b640ab8d121acc551918d00c61a143c381551bd253fc1cd4063884e28544f58e8505ae176c031408f850a04fc23f8285027e106464c869b0d121abc3ca9197049e08cc3f5845d0d861fc405587c506de368c343808f0d0904fe3448e070c2e18d2055c69b0fe20a1437286c30b7e1ef43f580150d1232643578635009e1cbc394879501c610fc8cb824f010e368c088813f037602ac7c68de90c8e17f220ac41513b91b962218473193218d2361c69b0fe21fac14286891ade30dc224806f1b0a52b41c585990d4f37a45a4469b850a1a2460b87c10c6a106465e8b7c8d0f27b44ee896f082a2ef2342c67d12ce26d48fe8bbc8cfb51a46f34637a2de2e0231ac6891f9e)) (q (ReplayFast.packedGroup 6 0x3ce0028a0080ff003495e403781f20d9a00cc6890da900461588278801b1c5c8be800f001a004401b801907be3e743e8403d801e00340088037003200f48ba8887000a45f43018f9d0f9d00f60078011001a4004382807f0b3e168c006800f002200dc01e851f1ae208bc36b876f0e6e03ca03fc011001a003c6e140378022003c00680372002070201bc00f0022003401e803700fe4d2c3968e4722ea04fc1d98b4b22f904fe8ba800f0022003401e803700fe4d2c3968e4711ce11642dd813f205911660078011001a00f401b807f26961db422c41c180fe4d2c0078011001a00f401b872d1ea22ae42d180470b1a304431c413f9a6e1c5c8be407f8022003c0068037038240043bc902d0b6601fc44781470d7501fe0e0800d001e00448009175007a04fcacc862b1252118c38b917d00fe2f723bcc00f0022003401e813f2b3218ac49481c1200245d43bd91bf29ed04fe006800f0022070480091750ef240b43bd94f718e624a407d871722fa04fc5458ec68ef71c5c8be81c11696391c3f885ab0f8e0db484c47798e2e45f40e08011001e00342d98dc322ea1de43f88b4b1c8d1aee1b886ba8ef325440e0c873001e0044006803d0a3e001402382a522fa1b5c43a890d0e6e07042ff87d68edb18ac382472d8b6a3e2238bc00510e51c1602388728def0db407f46ef864622a42bf46ed8ade13b467746e58bb627aa2aad4210aaa45ea01cc107020a203401c46378c6e45bc3b48b908b1316240da885c8d8727642a9863f1f7e0a944e546a9800a272a075c3271552460c07546a58b320dbc0a480e71f851a6e4ee84391f1a372466b46718d12381c334d1010da9075682d80891bbe19a4338818b03a90ad602e81910d2e13b420d82b500dd1a1e224857100ba1ad2342c943000a257a320ccef0ade11442fc46338b3240fc2b6857f0bb2441c314858a8bbb1c4c7b845259c0e11fc79a86891afe07b41329144897b16ac7a042c5811e04fc162849114290b1609f80ff06de0db40478063097a17fc36085250aea37a46128325058a31dc54386910d2622bc633948500da4a2a2aac53d00da0c2a292c555097a17fc09f80ff06da028c4cb89fb0396331c5558bd513b112f609f80ff06de12f4292455581fe0dbc09f852592fa139e002896e897b018461843519b6a0d1e00280ae827f03fc1b680630f96028c09f834716920dbc1b685ff0c06331c4f6896d1dda26d41928c77150e1a4434988e906a20f14707443d80d217e21a3c0ff06da1f2c051813f0b5e17745b78cc6827f03fc1b687cb0146023c031813f068e27f403180ff06da1f2c051813f068e0dbc047896f0f96272c4c481cb00822d242ff8de929b22aaa1a8cc6718b10d1e63b8325150e0f7c34987d30fa217fc39b92e908da0384633948f0dd904fe07f836d0f96028c1b78061011e07d409f834712ce26c449988f7116a26040e58ecb05f2193476a87d1059e149420343478f9607d458d831b068e25b47698ade868f1f2c0fa9569055b166456f413f937225c48f486e481ff018c04780610f8a0ffc1a380ff06a20ab409f90430c66018c1a3806106a204fc1ff808f0f8a03fc15690430b461bbc21e8967136226ec0e58caf017e2d6439b87cd080a0e9c1aa87b9064e0ca48c9443d86a2018c04780610f8a0ffc1a380ff055a181c304813f2086168c37783d9075654ac21e88eb12e625a421c85590abe29343da854b0702393c1bf443d80c60d1c03083ff06a2023c3e280ff16e20ab209fc063011e01843e283ff068e03fc1a882ad027e51bc4f5413f87fe0d4404780ff00c601843e28347055a0cc421e8113299204fc8ea86090c0e180ca97893f120626d434d843907b20eac3da854b149a0e041bf855f02de0b4c6f5443d887a023c3e2834707fe03fc031806106a21a1c156443d80c6023c03087c507fe0d1c07f8351055a180c52c42ad942a277c4dc83ab055a27bc6138237299247a2156c3d913be251c48585a30d0a1ec43da8a4d15fe0dfc16982ac86a303fc1a383ff0f8a01840478063064a10746f485a3215a02bc4ee89cb13fe280c65784390cf202fc352820106ad03fe1ff808f06a22854a22808f068e03fa1a8c06107fe0d445a489fb208610f21f8cda913690d461a894c90aea018c1a383ff011e04fc04783ff068e2d2c50a8da901fe26e21a8c34707fe2d244be8fa913d50d1e3e283ff011e42844828599009a0d1c62d83f1142a2d244f789710bfe37a489d835087e34284482804d068e42dc62d87c50b320ffc04784bd0bfe37a489d83f113f63b4c77686c313690fc62ff860312fa19041f844bda1420ffc0308b49087b30c44be4347811e1f141ff8599068e1f142cc90a107fe023c031843d097a1cdc27386930f760c4419281f50fa207d44fd8a7312f9139e48e859909ce1a5445788e9172e235a273c91d09cd12f648e84bd08da139e9898ffa897b166400b86931b2a1b4c20c847d295a12f421687bb064a4a7a25ec087049d10f6031891d0f8a1664482843d129611b447188b688db1a545898385010a44f221ec0630f8a42841ff808f0e6e10f425e891d08d910f62cc843d184911b61928a8718ee19d434989350dc21c24449443d8b324ae2030c08f00c20db43088ad3087a0aa42cc85a31f1a013420e90b726da11b46d48555142911b67c6841d0bae) (ReplayFast.packedGroup 6 0x19542da865f009a42dc04085cd17030014262838496ff0db45698c17000a0a941948b7f0caa197c86885ce96ff00145bbc04716e71bdc5b6c7f7182d2c1e1938b0696d727244f889ef13ea38cc4fb4b6196c226ca0bbc177063626e44e089bb1c6626c25b3c88525f12d964e089f7270a25e25b0c9eb01e2293251cd16f04f1252e3498695010111b61b68a38870b0e144a5846d090d1e0e23f8d94870b144c3c195fb010e0e147834b5d93b22cfe6bc8a26962f47ac5a4435d8fca2c5c1ae8b3b87ea01fa59cc9d919ae287a59ac6b909aa26ba599c31307be0d8411e8988965f0f7c13b425186260942596cb9b12f918ae5cd85590c5625ca594cbed12f92c961d68966964318bc86b4b1993ce2c4e4b58cab138d2c463ba877700fd216e4d5885b13491b0e36189c68b0f005c00a85a308e2162c2c881b50b0d2c3e347919c92430aa47ea836d12412c1e19491830cd12bd63f8859f011e2db2576d62113d52b665ee8988959f28244c489b71d762802566c6931e0d2b2e5058b1b13e102f605e808088cf119c4d94ac39d5626921bbc9c5062a26ba1b4c37706d21ac255fc5a308f2292c28c88ae90b7266c79c899c89af0a24430885b09ad2ae688f806b03164322553c00513112a864c88709131918ae315896a8cd319a43684a9f933e26843018005135d2a5e00289a0952b0134541c68906da089c5a2827f057a2a0a548c7c50f82167c3fb4a8d81c6395a541c2271f8104fe09f858a8a1b168c62584791e6a14347ed4a7f802e1a3cb204a7d995626c253cc44700dd29d60db842c94c3099400c4a5b8d1e08aa1b4c36905720c2a52cc3270652020206ec0dd0101295624f91ca872318841c84a538d1238943e083731ce219c48a2847d248529461b7864b8b721f122bbc7e50fc6578c24ec519085912563fb800513b9105e20b87c50d6612bc02643918c4601fa0fdc3911b2207ec196c32d010111be2ba863528d21bdc641846e88bf15a467285d087cf005c34a8e0883c716ac55d411b93b228c4295897d138a0ec418a833112be248c4708ab5066e3d5405f8571084e127424a811b08be118432585770f6e199c0f183e6949f271418a87bf149e1c7c39383b1191215b487e87f6949f27141d8868b0d6208046074a498fe209845184a3f8b5e22a251bca1f0d16081459e832d010211243578e5f141217bc2678f8a910f1a2c1028b3d1c4a0cb422480809047090471247ff8b5e2dc44e28a091a2e44ec41147d791be1b54704924320d11d863b0876300fd1d0e3a194f50f151aee3c48557132e13f45d245239b1a2a2a218c7ff0862205a22cc32507450bb629183b485830dc413c804d095212bc212422d8fae199a06bc32501ae29b435d40d7864a022c14d8d91073a0bb449e845906b20d5410287bb01ae08b416086970b3201b46f2841d09a1035e0458325040a1eec2c8822d05821a5c06b806d09a2379222cc3251b220a6c1ce893d07e6021c0598183079a11642cc8d9d1556184c10293ee8d770c9435d835306aa2f441ce83a3035e28dc03f46bb864a29245e8829d06b21eec34b8081266202cc1cf8a3f00fe06dc35d8886947f022451f83fc94930e741d1891d035e24f403f8a3f8c5e3c343de858e946f02cc0c183cd02d21664312910893071f843f18cf7036e01fa1a6d04d069a15b44aec4ed0add05162d9836f01ce05124acc48101363d8a4a9ccd52a2e44ec81f49458f6228144e58cb113fd24d634d89fe9253310c4cd954b26812486624804c923b0e8c1ce81af07f924564d189ef173a25c2488c90d134118c658c87e5229218c403f490d973625ba484ca15195628c2480c5ef008d23c62d588ad0ada3b24474c0df0101239e8438a750101235e22486b2918f0a74a9e4217889e454a008c21700224c82461c473088212c2460c07f049a453c3b982ee916f1a541268dd10da522c6349847f0c37162c30d88af8b2216242c548ada1fa45c2173c56d05ce5382455c6b10d5e08a4228806e914f03a42f9856c81d71a248368c9b01d5228e4be873b12ed226e344888885830b04116488981362172075c0eb1111225e348876f0fce2572449c69101161dc4842487b8d221394875887a911f460c36895e51d31222e36988df0f0522261939254910f06dc675487f8d2201fc7838fa4810b1ee4193832927ed020e39d8a2e81030204042808300fd21ee37486d090f3055c2e9487791fa09e243ac5a70f8d21ae3b4876700fd15e64cc90af0af21eda434c6911e9d21364fd8849800a27b241ed63d137920e60028a04906b0014503477f8c5e18c423c825d00fd116e22d877e80573a0c2e68ef9085a00ac27791aa904f4bdc8e485d2904715a42b6844b01d201ba40fc5a91d9915e66d485791c151ff600a91888ff344ecaa247ef832217e23f3c94d0e011f6e1b58049044e07a4825841716fa0ca42218ffa8f9b00143e686fb0df243cc03690ea8f9b0014392872721d643cc38047a38c6218bc03f47a1a276558a3c0c03100662a4a3bdc7cf05b21f4a3bcc07f0c423a423b6c61f02151cb66198d5d09311c5e482844f158a411425d86631e15027635886af04ca1584276809c8e0b482c3f185190fc91aee2c785a320fd18ae21c89688b1b13bc2b4451f8ad215b4277877c88b30c940b48d9107fa2bf20e0c59908f2331c09fcddf1fb5))) (q (q (ReplayFast.packedGroup 6 0x16ccb0b8b4b12fa07f400286850d72339c19c804683fb1ae4023800506ea16bc2cc961703fa2d2c2d9897d11c21a1423196130776199c1ee8f55101d0dd600286b904aa47dcae287c506e20db4b0983750d0a28b4491897d0e9e1d340e5831307763ebc647840b04220f74689830086eb1ae4b09874b2bee31ea19cc0fb145a1d343a788e10d721ffc14b81fd0f6e29cc1b28f570a9e212a0bbc25d008616ac3f887c700860dc41b68176861b097407680430e960c3450685ab097a1fc405f87c706da3de486e430d81da1d2c0218b4b13e616641818f0121b90c0e2cc8ad284bb010c181837106da05dc076800506060db47b083711652010c6c7855326d609ac1ea80fb04b90c0e02180ed06060014135830d0b5e488a186c00507aa4dac3648a2d16ba28c212eca8b04b90c0e021827d8b561f1213dc5e70b56184c1548ad31e1109ae3fb8e3084bb339c0028a2d1462289c6d98a1f0e723424812894f0f1503b6021800501da16ac5b982138086320c07685af009a16ac2cc800504d60f9c12e87bd04f609f413c82f1042625f44d78a15077629a2109c27b009a09e418383e706120a84109428590d61b5a109c04d04f20c2489d821300de0a143698e090daa21ac20f8ef8850b252c83a957c8427013413c83092276084c272912b1dea43ea109ccf1000a084c3dc8693050a1f4439b86d722d61e92109c6d31c121e7c222821284fb09b421d823100da217a13dc00507ce013413d8279040223f489a83030f7209f448e90af1f5e12a2181c0050da61cdc5ac82ef945a2f9450f427d800a022c3dc8693050a120c3338bd90dad09ee13d830d01160b84249916e84f7228400283030576222c3dc891d050a0ce45b3866684bb1f0412e87f684d703b402182330b5616640028d1b000a0c4c5498bcf09b9097613e827b07ce0c24118424787be26ba116c99f02c32d2c4d140ed8086320c0028ad30f7e0584076822d02ee1fda116c7690ece0bba076c1610e6e010c3df8ad31906001412387f70ece21ac116847d01da1b541ba8e0881db001411980ed0bfe1f3c4be857b13f503b6124825d01da175492b918884bb058c438422d82c21efc00287c5048e1fdc3cd822d04d61b3c25c422d808605843df8005048e1fdc3cd88c3157e1e744358c8315a61b5411687bb01da02048c484a322bd08b602181610f7e00143fb879b118621ac641873715a617fc0db81b1045a501c51a422d83ea08b2123c16100862b4c64184bd2cfa179c77a93110ba5058602187c515a61efc6418005048e09741c2807f05de100436986d10466092413484730102058420685e70c32117a206c081000a1efc3fb840d093e1ea47c78ac11aa630a42fe440d81022e8c2b7438588ee1b5c13584b90a6214cc3fb42ef92962b4c641807f09560e14237425d848e010c3df8ad319060014045824b04ba465436987b9129612ac3fb8da3060e21641fc840d05de128c43b44ab897a59f42f38ef52359091e021847d048e022c564447d95a6320c00280b0848f010c3df87c515a6320c00281770fee091c3dc8693129611bc1fe840d1d0611542f6907b27a910362b780bf1dea075c206446f92961a543dc8675000a1efc3fb8ad302c203b42ff81b702a242bc5a487b7138a11bc4fd42478da61b441248269048e02242418375a4861ff2123c00500fe46f404d847d0102342ca81901b215e15bc05f8cb5135e2b0c2bc899e82ef12f4b3e85e72ab9010e02183711a6a010c02386c302ee022c12586d30dae1a4c154848282ef12ac0218371008e001403f93fd02ee1bdc12385ff0c4a45fa123c005054a011c021837127fa05dc37b86c305520dd40a581c70dae08cc12344ab80860dc43258005008e010c43a8371054a05dc37b880116de21c2123c801215e07d497c8acb169219e43db824720522a7a1bac80103ea0dd458d84aa90e30224076894b19d228ea361c043008e001439b86c30dee21ac43888758b4e041c45d487196b22002361c04306e2192c0bbc005054a1fdc43a817688032afc58a4177a4722fdc0bb867914524fac4f2914110e105de0bb8b611cce2daa021c6c3008e223c5af804314964654314886a808700141528043111e07d43618b7f05e22b5c2004b7f809a2d7c00282a50086223c361827904022b5c6974b5f800a0a9402181f5215e2d7a447c043000a0a9444790af16fe2e044f54b7f96fe26bc4cc8bdf12c92dfe5bf897d00462bc657889fa96ff42bc5bf8b8193b642244b54b7fa15e3fb44bb896912e625b465a86790e1210e42a38332911f010c18786c3000a0a948aa888e913b1b4c13487ac911f5ab497c8679111e227476189b2913b22747f8899e913b151c3db95310332180c859488f92d6259c4b2958d12d90c3e002830e8d87010c00282a50d862d848578fed09511b0e4bc897d114629344b344a99d4e42e44d7446d9b1e001415287f72d5e533c571802d0d8614ac3c580f11d4e3fc445143858c5203b600a8089113902161008fae8087011c00286f715a60db45bf894b170e021404d80431d3216fc2548473216e0202042cb7f010a11b42ea4085808e1bdc0028385170201ac076808488db2dfc02386f7000a0f340428b81000a011c5bf83cd010a005c5c3894b15a61bdc7ae8437111e16fa042c6f7010a11b40404b8786da011c5698c170dee) (ReplayFast.packedGroup 6 0x1c9c260803d02361a943458c9b01be001438f814d0fee13743df85bf15120ca208dc11b007a1c7c0a684c10e4e1a2c3528c9b2d020204a6685ff02b628bc50989e913ae176c621415b888652aa0abc6e51429046e08d871f029a00145128a2f0d8628ca08dc005007a0534260872723ba037e3458673099e533423f9437288635ca01ec1570d16046c01e87270982199489d814d000a397c78587bb0c6605b4197815b01be53042b691b90d9e18ea0abc03d098200140a68e5f02ae05142cd91dc82af1c9c01e913b0236055c0b6906c82af1c9c260803d0cca44ec08d814d1cbe1a2c2bd808102b6037ca6085710ada113c2e092252082217201ec4c1053e00f44e189ad13d23ab44bd403d8d161c7c00284c1029a0a7c01e94cf00024a74336936d133203342af8e95156500f6260814d000a1c7c08d829f05921a2c39386331cbe078401e81571c7e0fc42df919f0f7618a418894cd0baa173c04086e9031602e436981b90466450a1f8c71f000a053471f84c1053e0b242d1874d04660fc437288b287e30fc42ed933b0c06196a1f8c3f10c0626d41f4815487e3196c1f88eaf1b791d36002811b0d161c9c2608633029a0a7c16481e1007a397c0ab91970e6e1ba477c85d50bae17fc3e788b2859326e44d189711d5a277a14fc0050e3e053426082c90e9a0a7c9b7474d800a1d343a7c7f71ce11d360029272853f0b24002871f098249cc164811b0e3e053426087270d160a7c31990c7007a44b48b78d731182133c8a24633899a1dc43f388de853f0a94002887524b249bc301800126da0a7a164c11b0e3e053416486328d9f397c0ab88790b9e1ba49128e068af7133444942c9800a1c7c0a682c91fea28ca164c005029a1c7c1648ff514250b26002814d0e3e0b247fa89e885931c0c260814d0e3e397c0b5868b0d9e28bc48f895b13860b244eb8da9000a17fc9b483a907d740dc2bd42c98bb614ac6218eb50c12181c3a6874907d61e3c16494c68e9b290441d83d9029e4842367c005029a1c7c7fa4633935626b44d1899d0552552c2ed8a9f1886266a08dc0050e3e0534260811b146228bc022826b23d64b5208dc005029a130472f811b0c6600140a285b30b3628cc51286c3942643b44fc411b823600142608633808e1b0a08dc0050e3e0534260872722761b0c7858633000a5b3478580050d9e28544fd811b135d1b3e0028e3d0d9327144dc90ed13691b0e51989c31c7a2892352c6650ce71a2c64d8329ad0202020a6c71f000a1304077800f145e28cc4e18a250e8200145268a328287056c040400f8e3e001407784c10652050c26686e9029a003cb40809924e519b65928964829b050c393814c82870ca438f800501de1c9c95884c11cbe1a2c33686730e0225340a186150ba2060436c85090fe619ba339c3290ee2574c007466d853235ca332c4cf08921e82194c0ef0e4e4ac41948081210e17fc260800525e50ca639392b126ba397c0ad80ef0ba61ba438f84c10d16056c95885cf0c320ca232dc9eb15da1f4a1f8c3f113f50ca603f80050f760264194927281df1c9c95884c11cbe1a2c0778013002a056c2e7935d11e2184c30c8047193645343dd88bf016a196c1e4819281df1c9c958868b01de020484384cf286623c4023912d1ae503be33280ef064e2cf2332c72725621c94345877d097a011c0b687ba81df1c9c9588e5f0ba6173c9ae814d0dd217fc03f8665008e554407784bc8ccb09348cb40ef817e130400280ef0b5618847bc90b28c43293c4d744c18982188420e44c1898217fc00292868c43397c0ae87272276174c26785fd865a2cf2260ce5f02ba130483788c68983397c0ae8adb065a1c9c47384c1010201740c78d068983239c26685d5030e059403784c1010111ee2b3847b22750cb6195832c84eb110c13a457b80fe1dc4472440d8c7e20e48f542a5854a10342d982a51446295c4d58a050a9e001489387f720521f1c11e83711325151633686730c4214fa0a2c0e50bde15b2088c0e706de16cc027814918c605140d38545093e04447ff832908a23e447fb8356893f127c6274545828a0dbc2d98c63034e15148cc81108af33a0c66a901b0df1124e41c8a30854b0a944d58a51092620e43fb42a5854a279c24988390fee28142d9854f9e82139605f8f78854b154c1988493107228c43fb8a050b720a9463293748927124c26e8a1b0a9e0dc41b784e51355153e2498839146227dc3e385b916962842272c3131f5a264a26ec7bf1db61a2473885b316a6294c70a87d6892720e424944ab9d021004254c10522d9127e1b785a720be1a943328c628927410c5a889ab06260dc44c984930d12127a249c3710b4e124a24fcfad1435124e5188a0526ea11f63c38959259e11fc457446f802e11fc338445f88f235aa21dc1b7218d10360238a04870b28c431f8b1686eb44ec2b4856d235e112c3be433981ce2c8a0fec00513b228b4513867f008e154c52b804d06720dd4569817716f207f45a04375800a2764513804714ae25f4516867f0aa6265c9ef91bf16f21f0c3f881fd17f10ce6002804714ae25f42a98339144d07f60238a57009a00144be89d90aa6289c0fe83399faa1f144cb91bf16f107f60028a1513b2011c52b897d0396154c51381fd132e46fc5bc89fb1fa62f1431941fd8d72001402383750b32)) (q (ReplayFast.packedGroup 6 0x1afc4c0876d1332271432589bd047a05542d78905089e411419184b7137e1bbe22e8b0482ab1afc4c0876d133207d44de823d0c9604440aa859919861bbc07a83668ef346fc4b3476d937a1afc4c0823d0d9307d481446bf8d7e26d42cc876d13823044364476d937a1d3610a874c8d7f1afc1b6899906e21db2319cb4b0c651db64b3848f0c651afe3e08ae5136a1afc3f587f12c8d1afe57289b50f8226f44e086bf13721fb43a6d3c913891afe10a857513821afc4de47438d1a0202325c2150c951c567018f628e0315fc2b7464b8e0226e432582930b5626dc382cf412cfa179c9e6464ba42a1c044dc87f1052627143258b488e031c04b684297852e0d922dec5990b791c0614989bb138a26f43648981047a2c7c22e8b6f1ec51b961b386cf9c6a2d22364c599138a16f656985bc8d875b5435846bf8c7e1b22341c4e5097919be52b804688cf1fb46a08ac508cd084e4d8866f04262704295878b0e6e1b4c11990af179e18ca109c9c30d3a26dc0028213138a21a48578faa8cdf270c34e869101da26da336c505059e2082106c715041a39e2332c5a315a6012c5718c4b08f204fc32c90b48cb702fc05e464b936e17fc81c463b8c124202319c2151389188e42b82448c3b3a7c350869f041210c22fac6930d2a4cc22e0ce5f115515162ca8b0b0c26179c9b29250892b165c877446b8b5a15b476480da881f0984655898a847f539c11f43f79cc63932194c6770e850b8600b887e85172d2c50441eb802e103a0efc017161d065e0028362816f0b8405b416982be28d20b2c3270651028e37b80a281c33214196408181c202020acc1590101057e0af808081b7036c04040d981b2020208bc165010102ee05d8080816b02d404040b981720202059c0b3010102860508080802b00540b4410d802a0432009c01302d1042e009810a818b03942f98b628077011438f80df072e00ec06282a505322822062c1df141100ee381871f1cbe05ac02280df0236031436d8397007618fc20a9589059215ec2da85b907a242bc9c587b71056119c08b838106fe53e42028403140a07ac0cb82f705fa0a2c4308847103a073421a8b95133500ee4ee8a051f1a105401d83f72a96156c00f89ed13fa54ac3028601120e272c21a8f3d17e90fde20a855b1502243454f403b9f1a00ec1fb82a5284900ee01d954b12290fde7c6869d18860fdcaa5854512510fde7c689c9092a266c45c89d111f64e7c1898e671d6a3c94341846a872f01141cb811b0552037c1fb89a10a8b41ac0cc896e87ef011406289dc872f037c08d859f05520e5c2c385fd215e0314143871f15220c841d4c1f515bd0e5e08d80c5008a0aa406f87250d160e5c359820113422cf41888fae872f167c2298015083242d43b68590818b046c06f80451cbe1c9438f868b147e0e5c15485990aa211242bf80c504d617cc7cb85d9220e187c7b140c58f763edc06243978236320c51f80450e3e28144f688c5128628044e586c512dd077e0ef89ec865f28dc310429987be2c220efc523134106a6152897880cf01140338a08825b0114504411b808a019c06f871f020b28245008b331669019e06f868b02360e5c857902127160cd41008e87072e04b438f80df0f8a0dcc03390212716011408d8f8d015a077c34590af066a08043598427184e4d1465a80bf079217d472f8725088606a4045877709a21c043dd829905ca031419787e9094604142ff8fa7028106a63d183a90fd20fdc7d081a903250ea63ba83a900190e5e34583970f75136e1008417988e26821cbc0df025a0114033811b1f1a1a2c195832d1c4a10642138443072e05e420b44959f1a105e8d489dc82f337842c5412d808a019c08d8f8d01be1c7c3458179025a169c3dd8a010b820e5c319832d082e2aa48b244178d161eec1cb87a3008a3e34195832d14f6389420c8737084e164c07a85592bfa1ec45fc4397808a1c94345808b0eee32848a28e2520b2106c80a41a18f461afc006412d82f2046c03380450e3e1c0c096418f8e6e136a0bcc7cb0236168c31a85bb008a019c7c680df0e3e0dcc3e08911092904b62df82a513fa2624092ce051395046e02280df110e262450088f5136d040e07285b30281019e06f8e5f0e4a1c7c3f6810300ce17cc2d58ac506e6074c2a241038af60b243f680451cbe1c9438f868b0e0a040c0e985b91ce2013c55c85450c3a0e4431187df031e0b943808141072e1342081c0df0af642bc3f68e5f02d61c7c38187bf0b3e049206fc7271cbe1c7c381868b01be2cf41888325064e040c08d88a5050e04b409ec5f311e104b60b59589024b1f2c31a87ed0b6a4d1441e93a7288e3cdcad98463173216042ff908b03421f8439b817882072cf419280df008a1c9c72f868b0c760db47ea8227082e1f14aa58c17124204f4096813706b6320c359818524ea040c3bb8775024a21ca31dc045167a0c9438f8633940a262417f8ddd136d170658c89de8af71fb416483f507e61de2260caad13610fc65d28988865308840ff42c98fda1f943f1877707210a7e64d8d9d0101062e33587bd0cdd037e63c80de82b70c94345829d0442349c910891c81bf011438f87030d16056c3fb8c1701bd056e06f811b86da089c325841681bf4efc5008a051f6a2622022c727000a13040a6803d0236037c352804481bf) (ReplayFast.packedGroup 6 0x1450143518ae60d1e6c783470eca33146da4347815e363c3658351076e1fc41d483471b6a17dc5a583330b321f140768643858a0dca312c117017917de36583511b1e0edc3f883a9068e36d41ef8c8321420dbc000802116961f4c19980af0bfe1e0c7b194070953045c0e343518d96363c1db87f106a10ede6c786cb076e12a44a883508953363c36585f70d960cc405780ed21850ede36583b70042363c0f184a8876f363c36583471b6a0fa41db83a90c4a42ec0d646258d96363c04781d9214a2b5c19943b79b1e1b2c1db85f7858a0762285c7eb06ba142c4c1450f8a2a143c2e645bd8c52189403f43b7815e0edc198863f000a00022b9ca170e1228821dbc37b068e36d41db8333015e16f402143b78c7e0edc6d4435189fa02ba106c35106e208321a8caa10d96285c2b9823d06de076449c83508ae71b2c106d0a1041913f60028047014610740218001004112a620e80ae88cf16442c581070952222201cc47f090200e222fc86b0f510ea61d48a0a876f15d430191d507531c24507433393ea1c244f8428f93ca1c244f0421593a61c244e742138aa6083602380ae83b3190c4d241ad92ee1c244b9415582aa06b40094155a6e206b400a40eb96561d5480840658a2229d2010c065076e076401082151522055434489c501d62d6439b86d31afe32f4292402192ce0edc4e080eb136600840aa89bb1fe226643328f451361076610a8065136a4a8c4e281f504190196032899916a60dbc3e285b9076e08543fb412b8256117a032c31306620edc4e080eb136600840aa86b9116a24cc47b828f137641cc9c585dd1ef20cd44c080c7109e08240ec89b523fa019466c8333137226c474f84671fae214c12286c883b30edc4dd83130662270407589b302aa169c255821303b226e4b0f83a913890a3e0aa868906260cc407589b300424e2c19a82010d661ac42138703051e169c61389b4851f03ac1db8331271626cc7bc80cf06260cd44e088b511ee31944c0820b09fa0bfc13b89b9175e0f6c14743b782aa0edc2fb8063157626646088573138a259c6328251130117de0aa85f7058a26622fbc5f712ce26ec1db8c7f18ca26022fbc3b7157615ca1dbc3b70b76259c2da8572876f05544d885f70b72169c4dc89b5076e26ec26e87eb2d950ede4dc80eb076e26ca2fbc0eb136600840aa89670bee023c2cf8999173a26d22fbc9670ae726e407589b302aa0b140cc899881d715cc4b380eb133217dc2d59589138a123c5a48a8b1c6a26d22fbc0eb271615cc4b389b90bee323a2b9cc83130203ac4cc857318fe3de44dd8633817e3cc22b9c9b102aa320c4c080eb133242bc2d98573137231fc9c58251066a26ec4e282010d1230443588c13138115ce64189810b6603ac4cc84fd84a256244e240eb94ae03aa135d4c9022103ae0aa826b011e27042d580eb06da260482284fd0d1256244e285450e0615cc3939061137d15ce075904506da09ac0aa808f09fa1a242a285730d66114439886a5136d15ce2d5834f04521ab487e85728a8b1ac44558229044204f227ec98113820bfc31f89670aa622d449988f7137641cc9138ba5038a13f42a285f705f218cc43688170082290411c8c328c6714740aa852709b226c463a8c4b0f664a922fbc21503e915161ee81bf081109ae075904502aa09ac16289c084d7259c4dc802102aa1e2431989b5038229f2075c155120a26c407f89c104fa26e4295802101d626045698599136a085468289c481d709f44b3821502aa03fc4e089b903ea3f1a010c26b004226cc07589991ef202fc25e89b681d709ac0aa8021136616ac2eb85f720be03ac0aa8021136609ac2d585f70bae417c35f903f1d0615144db46bf8b562aec33245f7804226cc13585ab15a6260435f87ed138a2aec4e085d70bee1c5c4dd96a7137e2d242ff89b7210e3d043a6cda1010117de1358021136616ac5698981136204444b392a3008226dc2fb8f408d7f00844d991d904d700844d9815504d6270403089b7000a1d342cc86be8e9b09ac4e080211366055403089990bae1cb6272856c8d7f26d44e289990b665752149c5b3214509ae10a826b13890a1e2d78e3e84d700844d989b90f961e241358f9a8043176c0aa89b9050e0084a6485b52b1207d44e289b70c9626d4951820d82aa2d6439b8d76804326c40aa89b9050e023c4e080210b3e2b4c4c08293041a26ea149c021136210e40aa82871372167c04789c1116229645e58a6d137d00860aa89b9050e023c2eb802115a6305c2dc8655152a26dc12e8691210e097e52c87ba804326c42a9815513720a1c04789c113020bfc010868914a2259c020826104be08041198aa31ac61aca106ca5112ce05ee02086890e5a38641304021930226d40aa89b9050e023c4e088b5126623dc4dd80210fda27142f285e320e62bdc1069227102e1d246868a40804326ec4c08287136a154c8fe843902aa26e45aa89670526023c4e0893311ee15740bd804104c22fa472a852700410a4e061855c850f26644dc8293136a167c14389b7161603d40fa8bb28527151c4cc8155136e00144e281f50d92541c11982928c9711e498b42938cea2f64369415582aa0a4a2a0c44f21e2150459386b700da296a0aac9bd02aa1d344e041558d7e26044de81550fd60ecc6088e31136216cc3bc89b482ab))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29340ab40bb8b3e16642d180bb1f1a107401080290d060002030c5990b3e3e3401480610b46186c05dcf8d083a008401481570bae02ec0b680ed0d12077c5b48e21070605b40768689175a2da403f85bd232e1e0c6bf931b04c617443d48729090d05b634881e10eba2da42de881100fd02ee7c68b77083a00840ab83e927ea02ec44293ea81773e3420e802107d200a42eb869103c21eec2de85cf0b9a416426684c9017601fc0b68bd925f91a0e348864f960e1eea2c2c75d0df50e1620e8683083a001451883311422161436783848a7f3bd40eb45279072008418a8331035232d42c281151751054e2cc852702a63b24998856c8a4f16642c78527089e1124228857f236a1efc29f856d016a41b229fc64f0bf21fdc034875b0f461f6435880990455149e2cc858f0ad236143e2864f0bf201b427884e90d5e1adc8da82710455054e0a9856f1b0a428c9984153889211449b880b9089e03d42eb853f0bf205ac0c88a0509f21eec836867502a513e64bb8a0f1956274a0a9c77d0e0e1ce43c389471192242c4e689a30f161e3462f8bb309f2149c0a947878efa1ce49fd82811a1237045b883a313611df650689751956274229fc449089e03cc87e864f0a7e3d8a3bcc68704522bcc2b7835508922962343c3570d0e0d6a2a0c44f0b5e12ec25b85090a811db6a798ab709921c842f685d3284e045a3b5ce250d661abc0f687950da51d0e196906c8d0f1ee43438a588e131a3c3a146cb88f21a24354c6d50cd207dc54246279d021694083889b0b1517ce2d38abb020917c64d6839186e617cc1c8899f152e26bc12385f10e6e26843138ea70d221eec3548021083a254c19646a98f760c444d780010b3e2b7a313c3730f8a2bd42cc861b80021074010439192ca0e444ce8a97135e2d2c13e89a2872303ec2a989a1083a0e422f9c5f3008e26822f9c373120a25fc1b989a712ca266c8df8ae5133d17c63e585c9848e1f42008c21f0d1e0134085808916621f143588373057a457c12480108a7f117402690d5017214fc2e48a31144e2cf462f8a2c8b932cf4a06453f8d121f148bb916f06e6092c03ec22504f1006e1f9859f0a7e38c400d86510be217cc5558f631cf63d0c2b7401b8a7e0fcc02680f3207e3e5c05f8ef50c36106422a806b00da1724678807d26622aac2bf86270bfe45dc354824b04f2006c45083a1004236a402f89ae8d5340fc30d84191f2e0fcc29f845500d601f499886a88d9317644d746a995560dcc6ba461b87e63e5c2cf90b50b22187c88345d9943e083e1078a308a7f14fc718457ba20e588c22a856e8a7f167c1f9853f216a164430f8651220e3e5a29fc59f07e603cc569853f0af617c42ec861b209a035a30dc0f30b3e2b4ca2e45d9804207d476f93be8af740fc2ec8f968a7f167c4588a590af614fc7cb457b8b3e22c452c85f108aa15bc29fca87010110461778a3087e7410c09443b3932e499c51343a988d22802177cfcd132d083e2ee8996825303cc2cf8105054a0aa409483b307e626bc4cb91ef041e0ea417743f388d23c044d3897f07525a9c4d443b3943e3bac7f943a991620cce34892ce82530a9485781f527162b7c8924105854a167c63287bf020a1a2430d88b109020b2419981290ca243f42c780f5020e559c10f94050723420c01041298b3e1f1434488b10c3612046328cef025202fc07280db0c3e22b403f8c07043e093438188b70da60c4439b8cb52d650cce2cf8c65020a1a244589145277a2a8a094c59f0b1e04a40c541058b3e03cc0828613197e179c02343038e8a2012166ca05051f3f344c440f3ab12167c07983d1051e0084166800517f627b2166c5b909cd0b265c7853e851f03cc1fa83f300fe1fb41c887e10ed615ec14783d10b6a16e42cf82c913ee288c4bc89d5237e42944c98c1724190b262da828f0b3e03cc1f987ed07221f842bd8737000a0b3416489c8859b16d4147859f0af600142d585b90f9618d420882cd07522882166cd7914010b2650089ed1686280a079c5b505920b34199828f060600140798a050766280a117c7d70d52022c043824d229a08bc20c8e248d53385c3eb44118b6a1aa21d9cd7913950ea64e98c9312ed0e3660b8a7f0cd10cce16685b906650d1e4b780cd13b90cce0028021271225ba181c7ed28460e443f242cd8b3e2122147c7ed06ba33441c842739f9a25fa10ac7cb0001084e3b58b3b0fc908362ff8f6283b30eec33c81cb0e1a3dac34f8f550412323c498840b10c6219416688290ff6187420883af071907563f885ab0f8d06b6365834703aa06b41068303042a084c0ec8c7f2a962a82109c6cb03aa06b418194c9042907563658303042a084c147811303aa09cc05785ff0b5e3bf2139c303042a1b2c6c783b3169236d20eac6cb1b1e084c14781d50fe20ea41818215076636d45a5833283ab1b2c6c78303042a0ecc6da8113068e1c0c71881d506662d2c1d441d58a7616d43d787c704e60752109c6cb068e084a35fc40b05e21eaa352c36b067117de27690748ae70f8c84f43038d960c0c05743518fd6508c59081a086070d1c02380050ae60ccc24680b1000a36d41ef83510ae60ccc1a380470b32339c550823d17ba2b541b340b186060aa40584573891a02bc0028db507be00146da8347008e2d2c3e983a90bfe59f42f3924a876f) (ReplayFast.packedGroup 6 0x1cdc4828f8d2a960fc2056c0f103ae00441ab800501aa0a8c1a181bf299216ec08c8737076e27fc05686891c0e465c71191bb1a7e128c0a08181034902b61ab80051f1a06fc00883430e6e27fc3448e07232e388c23b8473084e309c05692e70706473c1968150876f1774a6489a0854704640df8343054653244ff85dd134103561ab8005037e046407883b70aa624141b983310822103c501873f0e7a0352208c49106ad03562f085df0d0a2314483896f01aa0ef470e440f86861244002873707e325bc1f6c0fb03960fb46bb43b786ae00441a180f1000a18d439b83b70bfe1fa405583d11aed0ede60d896e8707022c043842d1a750d5e0df801101e21fdc56287bf0b760b5c61242a38b5e462a0dfc011054600144f68125054600144e5811906860a8c00283b7037e0e0c7c6835713ba156466b842713fe2df464c84da837f0464151800501e20fc44e540d581f6206440a883110423db40df831f01aa234a1f8c0050d0a27f44628907140625bc3838542876f1cdc08c834300220a8c00280f10c6a27b44fe89cb0a560e0c4b780ab039635dc1e88bc68707280c38389fd139614ac64183f086bf336c59b896e86af272c501898905fe0cfe3838bf4854703c44ec82a3132e0d5c19f897d0b6638fa19fcc2f002203c419f89fa85470d5c0788343190601344be8a0904ba0a8c54189ae86af00441a180f1247238fc3fb84dd0b7d0b9e12e8a0885931a245a242a381e200444fd83430e6e282412e919703ef08cc6a241d7954e265a0c5cbb913f504962488c2e805b0cb43dd401186861cdc3c18011005a1f043e2859f0fee1d0c0108ae5000a3e3434486d31afe07b41008b511e6a013408c84f90e0e062c8a28a590249062e5418d2e824b1a2469783ab2252062c26089711c0a258a016c01115ca04945a887c50b3e168c0eb8005023207dc1518675005a0b244f28a191962274a164cf8d16261ee44a2855b017e0d5c10082c917ca273a164cf45195625ca151c85b140507de7c682a283af00443e285a315ca03c491c4125802204943e241a78da212042c787e90366431a092c5a70b3e0044572812508da1eec18889a1068e32d2092c3430e6e1e0c12f4011834e0d0c39b812500221a2429286d28023049400880f3000a069c7c68411076e0d0c08c873703ae07dc42d82a3805a0a8c4a2862a854725aca328ca883ef1dfc52541d78022001409283b70d9e0462092c3430e6e04943c182a31c0d04961b681a7002203cc002841102320d0c33281250059069e00880f308220d0c39b87831c62069c3dc86890d2a07dc36b8479049a02fc059933101022aac3ee81d70042017c96e424d8b3233bc2fb856e83ef1a54344859901e61b342c593050f4633bc2b7824b09da012c0e08454834f004420883430e6e1e0c36981a715561e8c3dd824b14b20dca0d3c59906861cdc3c192cf00421b4c11980f507a60c6c1af418b8756103c260401188220d0c39b878301e225f4249859f070638c4255801b0d12381c369895905920934555818b1e823e5c87e801102a602e41738544802315bc0fb8c0705ce00420c5d331220e07b40d38b7d0ace062a126c65123623e5c125824d01020dca255cb15158e331c2fa86511f2d0e0e1a187370f060e0c3448e070da60a8c292438381e20e0c50444938fee2b8c71880bb82ae02ea208c5a706de0dc41a184ab01e210444d785d90be638fa208c119000a0dbc1b8849327161044708898889270edc08c800506de0dc439b83430f060cb44c4906d0c3d10461e98020876f03c41db4343823203c42e880051402046407885d1000a104208cc49301e30d0c07881190f96149c753879f03520c4c06692488a4f0d0c08c92db0e6e149c34486d304661e7c3e591271ac9149e08c852706861e7c1528b648a4f1f2c611834301e2046415292db0cca31b421c8a290cf251221c2d43d13250d0e3be87cb25b6149c3df87f70f8a0e1475384bd06861c663c587ba8a4f1f2c08c85990b561ce44fb43858232149c1c2877c82331f2c39d81190e3203c464185b30f7e26443d787f70bba1eac73a47198e76154c3ce87a113ea046438c87af06621e7c9b947af8f962e1475347ab82324b6c3e587370d122944369808d1d4d1e8639d879d132204643e59043165e3a9a3cec1190552046439d89f518ca1c662a981190e761f2c2dd85b918da30bc9f58ce282331cec96d8719141e1e7408c899115a616d454a825d0ef9046608c8fcd00421e7e20e877c8f3b0464078873b0f96228c7538a03083a0084a8f8e5c82331f2c45181191d4e1e6e1ef8f79176604548c04119a5b61cec38c8a0f0b561f2c08c86750d121a4c34a8c230102315463a4119a5b61cec38c8a0f0b561f141b6899105fe0f7c3e588a30e6e1b4c1198c3306ce0464204478f8f7612f43c5c6930d2a02023c3c3e3037e460238cc7cb0f0e228a17dc2fb0e322fd23c3c73b0f0e26441ef8fc68f0f1f2c31f87f70e76305c7538ff101e238c45a589f48efb281439d8a028e732d2c617472997ea0bec71446cf9312187e4ff8c1f134104964c48d8f02490ce665589ca82930dbc2d9814906711746ae28a2688231ce450143b7876e28b21c1c00504ba1074208802082db167c85a85910c3e588a05dc90913b101862cc859f00c24fd405d93eb02ae1cec7c6841d0042)) (q (ReplayFast.packedGroup 6 0xc4c2d98a1f07760a8c10f86750d12289c11e8bf285471cbc0a28a08843f348c358420f843e01ba0dfc0d5026a04444d785b3041e0cba09ac067001e04d4290863513d6055c3fb84dd167104d629080a3135e019c4ec800f076a478434484271c461f5a05dc0e70ef1019e0278067017627ac24f800f24b204d40278067017627ac24f89af0b4e2764176868908fa282209ac04f00ce02ec4f5849f132e289c11e89af06263de405f81351f8902ee2a982d70175056e7bc83bb06260cd4067820304161edc21a86812b5902ee0338553017600849df868908de410c5518ce1135d02ee2a985210aa6008c6d689d90d0602e61da89ae80cf019c00780b913d639040518520817302ec4be40678b3225f44ec80670172117415181bf0ade36142a88709209e265c020800f02b62852151c0670b32003c3df87f70f8a018c1b941bf817211744cb84270726276205cc0670b3216447b181b5220e15bc2288cef0216588c05c800f0f8a0dcc084838b209a11ec32040678b3206fc0338f630b2206d488386ec837f019c0dec5991ec616440da857a80cf265c4be89d90082003c50a845d00ce056e6fc8a3080cf1174033837315c9019e1628da6801f019c00781e31461019e0078a310fe21efc290815b0b7225f42cf863513d6003c51880a3135e227c06686890fae388c213855c801f056c3c480d5037a287c34581bf00ce16ac32a865f001e1abc93a85cd1411019e3c480d5037a287c345815b132e0a8c00b834306ae0e6c38180670e4a114c7118c2b0e6e1b4a1cdc35706860a8c00b878901aa06f450f868b02b60e6c20e832b053a258437d82e724ea144c6788e01208e1e121cdc3570f1203540de8a1f0d16056c1cd93a51c010e6e29083578f1203540de8343065f0cbc50f434385461e2406a81bd143e1a2c00782210d610a8e3c480d5037a287c34582a3001e1514504841d0d62016c12f400f8f1203540de8a1f00ce003c50442a3932e0bfc3c480d5037a287c345815b05461c0c0338e5f0e4e04f48a28e250f1a1064177c7371b290a8e4cb82ff0f12035415182ef1412107425e841d0bce509c06d42ef935e0eec177433d81b615b2177c1f508050a8e3c480d5037a287c0df89970d16056c4ec897d05461ad41008a48854725f43c480d5037a287c15182d7089217f2151c9af07760ddc1518b9513d50a8e3c480d5037a188450f41bfa3b22f840ad89d92c1225f40de8a1f132e18d40bd93fe837b06f41778020837b06f416b967d141106f621387890e261a740df80d50d2231dc364418b8d3a276414d8ca50e6e1dcc926415b82b6289c15188bf0fe2265c31f848d143e28c438986771de61a7c4cb8a3105fe1c4c513895f11c2248c0c587930d761d1426c852d1102220c4108817037a0efc20541af835e004a174c3250d320d340408358853f0c9414f829d14ca231a151c8bf02b61fc417480d482b7056c15191550bb10a8e8aa8a3101aa1a444d782ef18ee00820adc99722aa28c417f80d50d2216d419e89af0e2e0d0c3928ddd00424134192815b05461bac8968fe8868753244be86b1044219c422e847913f618d45de433d932e455451882ff067a3774010433da2aa03542ec869d146e0b5a174c0670d162c9c29042e78df61bfc28984d085470e741cd891d05d21b4a140c5bb157616ec6088281299226ba140cc110f7e0eec1408d2315d10a061dd8a2d04f60cd410087b70cea19fc35886b3144e1e542138f3523c109ee3198f7883af10740d2ca4d0041054e7e68020824b0354082c0ad16b103560c089af145a28c40568707034a04144fd812513d603541da8d79144e1a242ab83bb06421f142dc833d12f903564ec8125020a27ec0d2863f030226bc5168a31077613d40a9899705fe102c2e58313176a05cc06a884282a704940d281298b6a0d8a092c1a5030226bc1dd8313066e02fc0924105834a28b45188707030202b408281d7003604a402682810aae1a2413d81530492086c51c888a8503060408281a5145a075c09489af015a006c026859f14621c1c51385510dc615fc3c683b3050203d4178827b02a61a3c10d915f0a0207fa0ebca310b3e1c1c56285cb017e33bc2b78f310ca2109c50f8cc7037f40945134105834a060450489eb0b3e26bc023841d0c9600841bb89d907620ed40828890834b28b45188707015a06fc0d289d8837f06044d7828713d628543fb81991ce225f20c0c0ad145a06044cb8a310e0e062a0d2ca31176e28520c5cc2b146106061738ad3182e28b43fb8a310b6a16e42cf8a9513b22cfc4fd41359a8615fa08cc44f15ca04d47e240ad815a03cc078818b13d604641a18011145a1cfc39e8181135e06944cb8ad30b7216d44ec8a951e72308a0d2c0ad01e603c40c581191f9a137a0c5c0f1068602b408c801101e628b439f873d030226bc0c5831b0349062e07880ad01e61cdc08c8343002228b439f873d0302062c4d741a580420c94079878f1411062e07985ab0f8a0dbc4be818b04661b4c34a8693010204920c0c0f313f6257c49183bb06260cdc05f8bb514820354092c4bd1411035647089230c6a27ac53587b6815b0044078884d037e03c405680d50fee2b146a08c171c8227aa06ac343037e02b406a836d06e20494002873712de0fb42eb8e730b5e1cb44d040d5868606fc0568005024a) (ReplayFast.packedGroup 6 0x179c04e85ab1d26060655d80d4813b086c11288f0801b00acb3e85e70b56003c34e81771d064d749ea8ef926ee00340c589fa80cf37a4033402b813a00ac0abc363001d027650480f7005615b4007802b017e2b4c2e5402b942a003c0ab85530b662de44be818103fa26bc015809d051603b40fb8868805707f44d78a1502ae16cc4be81810b5e166400780d50d22282407b87bb013a2dc401589c50ae200b4267882683fb003c5b9818182ae16cc0c0832f135d06060ab85b312fa289c2d789d90aa62de4470895f03021b145184181801e055c2d785b3009a0db462d8a1512fa282407b859903fa2dc44e291570eda368c5804157801e27ac0c085a30b7618d40ab8b2d135e1484170c0a316d906060c089d9001e0bb41da4181935e282400780f7008e107405181810d2240dc3dd8a59099e3be4170432f944e25f450a88e112be154c2d78b791026276204ec2ed0b6625f42a98b79142a1a745b889c5013a28dc06a409d92fa0a2c04e8b71138a0eec19885cb18ba02fc100857115d211248d7815d022e1a3c552430f8d12090404286b285db27ac0ab831305da27ec1dd8521066a1a2466442ed93d60cc487442eb8e5e1cac9b042e78ec21bea166c91f11ba290a15fcb7112dd09fe04d843a83e73a4c50141978d2216120a6c005120d03de002800f029a320c002897d01ee28c40a685e7142a175c3fb81cb158a2764295864c829b0534002800f032e10744e289eb01ee027450f85d703ea07cc2da859f2d0d07ce0078a1516da5b220a6c005001e065c04e89eb0bae0aa42dd96d881ef0014007809d029a27ac02380a3032e0c3c2dc85bb0b4e03da0a6c0050bce28542f7800f029a16bc482837106da25f44d781cb077609fc0f989fb057e07d420242bf87760cb446d81f9a27652347bb893d155507ce2f7814d0b5e0014007913b0bce24141b8836d04fe28544be81cb061215d407d8b710cce27141e8832d0f763ddc08b81f303f242f413c427f8882428c2b741d994ae013462d414d800a179c007809d016227ec50a913b0f120954342827f06e20db44be89af16e203ec5d989c507a207643918205052a297c196814c83b3287c4708923145a36d40ec427f800a003c18490a1009a316c13f8cbb135d0a8e08b83a2829b045c7bb409d813a00140a6868f0d160afc0078901008e0354397913b0bda179c641822506121adc227804d04f2094c04582eb0a7a122a0a6c14d000a027415182bf008e035489d80451ab50afe0028a32854700140078a32829b001404e8a33000a003c1738046813b00145198689000a003c04e92b108ca089406a814d0d610276002800f0d120afc4d783bb0626027416682e713d6065c72083350b760a8c1008aa30f2a2df420c8d9485cf44ec2f78420859b001415f800f0d121efc76d8e4113d62b8489d409d800a0afc00786890fee035471f87c11db6011404e8e410b5e27aa15fc005001e0afc60b80630fed0afe3448005256217ac11486b1008a1cbc06a8a32854700144f586b1040226bc357841d084e00841bb83b123c23d1c154897c852f4a0472585d28217331c56381b502150a0677c842d0b9909ee34580450d6109ce0c8818d10f2133c05e425f8bce3b8a127c0db0add06fe15f818d00dd016e02d80051c7d016e2cc81bf0d162c9c35896d5099a016c24185b300421324002824f04e630941d685f10452088412f42738436089412fc06f02865302127c68b0d625b54266805b000a368c21689410df61e143e086d5252e09941b941bf800a1fda08dc11b026a003c0df8a6d01e1087e1ef80ab1aed06fe5ac800e8237011c5028109001e011c1d489fe8213046c084800f07220eb4010841d023604241b9800f125a06fa08dc00f023604120dfc7f715c61a9a08dc11b025b04d459e411b8d16046c35886af045208840df844d00de110c8ed812d209a056457e41bf808e40249eb412d8042011c1664109a992049434581090e9e04b4298809b11c611dc3b8851a825b0424092868b054a04b43698e23001e06fc01083ad04e506fe345841d239e402480a824e825b0424092812d08e61cdc2fe81a5001d04b634586a882130494345811b008e1ac435788f9089a110c1734067984e109c32290cf1e3d003e0848067037e0354345812d0d6208043578443089a003c143821f135e23e455a8021083a0b9a10fc067021206fc06a868b025a1abc221825e825b04240df812d01a906fe0338109037e26bc10f85af089e24141c590450e5e12ec35b853709ed087e08481bf135e018c29041bf8212019c1dd827b09ea25f418982810c6a2824365804682133dd408481bf058a06020dfc06714da04d667d8a588213042419293be8213019c00781bf021214840338a27132e08f409a81bf0096168c3e2821f051b0d3406b421f8b46287c33b8dad084e28f425b413580ce04d40dfca0906de011c3fc80e7168e3e4209ac9fb132e289c11e8a1f00ce003c50a895f11c2012c4be80fb1412011c2d78c25026a28c40df85370a66413468a94ed073a0e7c1ba828d02c601fa0dfc0470b5e12ec82d84b90896022c8ed850f0a2e413460e891d096644ea09ac0fb047a57fc14b40f78c6a055c59c4067826a25f44ec800f00ce27ec4cb804101ee285209ac9d9026a04444d781bf0d3a0bb20dfc135022226bc4cb8067037e))) (q (q (ReplayFast.packedGroup 6 0x97c0d9800d07f6081405e8161817e10ac7bc816084e705a419681b7036a52341398ef882d30cb4044865d036e058c1d2941f02d1020e0418a2a84e7058c1cf8f7709924fcc139806e8543058c04391cf08da44eca608ef9036e11bc2b8847b098a133c03782a1031a35f223dd1cf0bfa05a2237c4490bfa46ba236c16308da112419685fd25263dda236c16308da3ddc3dc81ce88db06dc04481cf09d61a3432e44658e8a14ba22bc1170ba5115655b904d052a045c22c4453a1aa02f2226c83526d1059603f887d05ca0592221c28b13f90ee61dc889886870d0c0f0443b891e268221ac5e308630c440f041d586da0752217cc73139510ae7bc899e812f263c234898c8023004404b405180a2204a166c0510599108600880511f95056e008805102b5104600880510e510c0e00880510605103e02880110c39101e02880110cd90fde028801108610fc602886c480f70044028807a81fb004402880fc82ff0144008817e87db00445f3423f80a208fa1f5c01100a2101a157c011055d0ede00880511e790ed6008805118e10ece02880110c1d0ea6028801117b50e6e00880511fcd0e5e0088b74872701446c5438b80220144714438780223a5a1bbc05100220fda1b8c01100a210ba1b4c0111bb10d8e00880511bed0d5e0088808869b0044401434380221fea197c01100a22902190c01100a22092188c05100222082176c01100a2201a16dc01100a2206a03cc01100a201e216bc051101509b6028881883d3014440b41e180a220520d3d36b16960f520cec5b70855062e87e8f9682e30c6c4e141578d220faa0aac6930d2a43520a6c7b115b103360aa8590806b0dfc1c38171033900ce52c85b101ce0332008c011123d00c623c85a508cd0046018890b002200d44814031806600c40798bcd124500d601880350b06180c0f0402f86de1f145a98a5100c61a240f48a8319320b241138325026e49d42778ef701221fdc44b8730802300bc01a8011121e053457188fb02ae23fc21c849882af38c40a6c157122600c40a6891b0fd60b140d38922829b1e240c5814d0fed062e07987f10b3e248c48d826d031623ba136c03115a6069e54588f2831700cc0178c328023241c0ab8913000a248c0d38b590e6e1e0c03186730021055e0ab8903123e062c35c8033006a539c33a867f0cee245c48783970d8e1cdc14089230e82246c5748ad70f4e1f043df826d06d10a063f187e124321e8a0c5c18b123d096e2cb8b56843f113c384856e8317062c4878033006a2c7a0f0c14d1245062e0c588ef006600bc0f089230fd630cc48d41e1806600c45e6418b82ae240c35c8781124223ca0abc907123e1ae40ab80470bce062c9be81a78f0223ca0c5c047097a02fc0178031023e23aa0abc0051246242c3018031006a160a06ac68f0d1a093a04bc31d15f102560a180bc81272a7c4d14075810e2472039c21f13d901c634886d12b8e04c4681405580aa1a443b786d304920784038405580e61dbc0f086910da6092402a8c8300e902463598419154501d600289ed0f9618d4348876f0da211742be85ff1a660fd403f86f3005901ce27380f30ede1a44369823303c2092402a800513fa27b45b880211a8a31dc4d040718d221dbc36986d1000a1eec6e3887b21d61bec036894c80ab1a443b786d1000a1e0c3d191771a66069c53d83fb0b4e00843dd929706220eac4d08347066d014e2f18dee803b014400e802f14c50146029805100aa01c4039807512b6024c63789430d0a011c0ab8091126e096c04a80d48123250c4ad8093008e055cb3e8427031624fc038807300a601d4028805518de024404b8463092d055e342818b127e2d2c4a3409592b60254495815703a9062e04a892b12b6062c0abc36d02ad062e4ad8ae50126062c4ad40d594ba11a44ab40938d0a1f2c04a892b12b6024c4978c170dee1fdc4ad80951256024c49786f715a601d4039807100aa014402985b90b6a2a5406a8a5c83fb11e431341f78b2e115a0d5c4f119221f420cbc0e7189a088c8b4418b808e250a04ac07100e6014c03a805100aa0254a778c6e830311042b4412d88fe05b204ac15712b6025409682c512ad04b63c480ad0f2102564ad8157012a01d4039807100aa014404b8053058a255c0c081570d2204b449d85c100d64ee4a7c83ab07a2250ca798932825b09540ab818b025a24dc1628957128e176c655892716a61fdc3e58684831703cc4af83df29f1060652e87130f25055e4978093812a024c1dd840a827b1c7c0cb41298df61e9c0d582db0615035649b85ab1d9d0336220856e81730a541d1402b8d1601145934023a2760a02007c06f21fa2c0a006c00d001e008c094802a804700ac0068023077616d41898337017e3e12011c00f001a00ac2da8ad3135d0036015800f004602e43f880d50d1600344d78b4501be294454a400d8056003400780cd12fa16e41b140cd801a27ac06682d700be271205cc7c1001e00ac70d897d001a27ac1b68ff1135d008e006800f0642003c006802313d600ac05c8a310fe2051c60b815712fa26bc2cf8af08173003405c804d001e04f43c480d503c245cc11982d70cfa271205cc00f001a276401585b915a602e209ec00d0a4103be35786b108a2086c112813d00dd0036504802b0b56003450f818b01de06020c5c00f0056) (ReplayFast.packedGroup 6 0xec0ad800d07760cc43f58a0501e600fc4b7800313da169c632898905fe03f47bc8fcd081602fc01081bb015103f601d815b001a1fac502803f12de000c4f685a718ca262417f8313077603cc4fe88c513ba3e3419a8f7904ee0804101820b019e031c1ed83dd06e20da432284fb0e061c1c0f940a98b4e319408c8fc50c82473c02784492ace040a001c003077631741008575062602a44ee84151d8102a601d815b001a3de405f803f12de1fac50280f313fa320c7988989139609dc667818f1885000e01f896f0626056c00680f313fa23142ef8f8d0bb6178464189891c3e0b5c419831307763de462e8bb501a6080c00180a901f900fe089817b0156056c00680f313fa072c189803b07761fac502812118ba0d9409d840b007e0804119898905e209e20bdc15b001a03cc4fe803b06263fb44ee87eb140a16647bc80bf0ada3cc42eb833882b7066c50283df02b6018c4d090290fa208cc39b919682b705ec0ad898914020ab4821835e855b00ec0cd8a050fe20d1a0cdcb5900761f2c3c487f702f61cdc05687410d16280452886d3011a26820bdc03b03361fc4502829902b6262401d819b0fe228144b787cb055a04240bd89ca855b066c2d587c50d12056c01d87f107be0dcc15688a70b810ab650288851405066e3e5803b0fee0ab415f80630336268215fc2ad02b6262450082bf06bf26841a0c3df29710afe50087cb07be110c4f6859915ca0afc3dc8a590682235a15fc15b131208f41b380f5167a16443778a02855b00ec3e587f712de27f44ee8ff11342028c5008ff113423bb4010832507be0d7a0adc7cb02b60ab40ef82bf13420db4113843b009a124c051870a8927089c1b68a830e1510ee15f89a115a60ab40ad89cb0f960aa401785b913da10545008de917310afe15f8c65055216e41a3c9ed169627f215fc2ad05730d1c7bc42ad82b6320c026819b057226820cdc96f07be0c4c24782ad13d9056eaa5815b13423de405f8f31068d056eaa5896f0f960db437a892d189227f47c68de9186100ee0cd8a0102b625bc01d800d057e28143e0834b13420db44c4843b13da110c8df9155139510ee01d800d02b60d2c4d087bf033628044b783df0b3e27f47768021064a0d7e0f38b3d14050d2e4b7848f1ef227b47188346857f00ec00682990337056c4b7803b001a1f040cd89ed169627f445f89cb08760b141b68a05050305ec4c4419b8f7e167c4fe8e3113ba2b8c4e5815b12de3e347f889a1058a32ac502415b82b60a04500415b9db6262401d800d07be08f48148b53134100ee01d819b042603cc4fe815b057d084e010942304261f820adc03b1822231476d8e7116a616cc2d38989139626844ee841509ba056c500428186961efa01dc03b0f7e0a041a5c5a709b90a060cd87e506ba00843e0868907a203cc4fe896f17f627b474489a106da193a0cdc2810d1209fc5738a0505021efc3e0868904fe17fc07989fd0fc618c424e89ed09ba06c46c6896f0696305c4d0819b06be27721a5c96f0d1226241b988d900422bf41a5904d16fa13bc3584281940217fc079803b05022b8c3d1862f1fd50a0607989fd182223144f684c1139601944c486111db62684028896e80cb27b48df8b9912de16cc20a403b8076280407980ad00ca15dc1e88281192a2622140c06513da281401d8a0301e627f476d8c170f7e25bc05589a1033635e40d0ccdb13b9019601d8a05140603cc4fe8ae31a12272a01dc4bf0076280407989fd0d1601941408ae31e1a1ddc3af89cb0f460684502849300423e3465584d0897f1a2c25f8c1880cb03cc4fe8a0100ca1f843f2877507ce0fd40108b7109a323d44b78edb1311019601d8a0113da03cc34585ff00ca1cdc2608f2d139513064f68ac51ce227747d4896e80cb1f8c03286f8897f09fc4654425884a0cb20a0c1d12196050225ecb15198e2b1c3b385888967170c2bf44ab9b5238d4705400792b20924125800700fe435455544a3889e12dc25d85091e2a43ba24cc56b0afd02ee2d9836f0175052669a804f0291125e6be863889271c54555443d80da10f2248c0450d85122e040856c8907022c3dd863d11bd12064b68b37139111b65a5899e884725c44f780fb1f3d0f9e216807f25421f9208cc1190a810bbe073836b044e1a1a15ecdf510be18b429e42b9838e3f52138c44f09e213a41388ed080fb0af403e429784920f9a139c06909160ae4552425f8d121daa0e3c22715a60db464c85650d0d06d60da8aa8834f179c0d384d30a0e022487141a78bce4bba0b4c117052d020e056808282c31a3434780d882a32384468874b11a904368268d90810f021c0b18169002e09cc086832502a206dc2ea84230f7504360868005034e17fc215410d810e058c13981a705420014006825f02d202242e785d5038e17bc672810d02c216cc0ed81b907a21f4417792d282c3001400681610add10ae5a4800c821b04342d9812f0f890a862de81c71ec5069e1398163010e069c2de81c7000a2b7407a89ad29862eca139c169097e133c34b8ef922760a5496b82c31af9069e002825f28a104be09781270add05a60b182730b9e097c19694c11eee001421587f502d20a5403a82bb00ba06cc2ea82a1040a1eec05e86910de2158c3d3858f034e28ca215c16304e65304002832d1eee05a414a8075078a)) (q (ReplayFast.packedGroup 6 0x27740278003140a0b1450080611406007402885af120a0dbc146834480a300340278a05058a280403080511405018600e8989000642c44ff4051864a000c006803b13ba36740168da101022d2c12689ec809f00ec4ee863f003a262400189ff0f121fdc2ee8ac51342272c295801d009e003400189ff0e2600ec4ee863f1312231402889ed1bd22e5c17a8747022210444b74051800627fc389801d1312231424f805112dd01563a3832e80a30104295849b176e0bec17a845d0a0608341c5403b801a154c00189ff003a26244628251134200ec0518a010cee3bcc11d8c4529ca1d541f5403b8aa618fc7c6801d000627fc502811b1e8a272a00ec00313fe01545028713003a00ec7c680f300a2280400689dd0bca178c4628067134201dc569806113da343457b83b70f1a1cdc0394067803a00ec7c693fd003a0ae202ac05114021bdc4d0801d00763e340a387f101e60d2c0064051803a00ec7c680f3001a277400189ff08d228143f88147182e25bc7f889a0803b0074641896e803b007460b89a1003a2b144e580551402027c089803b0bae032c4f688c500a1015600e8ac51396027c0898c17134238c44f680ab1696003402a8067199a2eca033c00313fe280c50280ad2151007600e89a10dea044c01d85d700ce030c4f680cba07e12cc67740c3803a26841b680cb00ce280404f88c5051618441f88a0480cf00744d0836d0196027c57289ed000627fc37b8a05118a1c4c033401d803a280406189ed013e0c4c00189ff007623145a5800d00aa280c2ef85e11f5e19e410882090f6e0fb40f0401d813e030c01d800313fe03e450285df0bc2072c4f6811301562ecc1ed83dd2ce604844aa801c81f3030c4f687eb091e0032061c03b0bae1394677409f822627f407985ab001a47643f88a0515a626841ef8523151603e484b8420807700ec4ee809f158a272c0618a051dce25bc3df85ab195627f2061c03b13ba027c773896f1c621efc4f685ab088627f40e58b711786084a04fc09f134200ec4ee80c30fd61fc400689fd0776320c9c3896e8187027c4d0803b13ba320c4b780c313fa037e079879b0019030e31f803b13ba027c4d0800301862804641896f140a27fc46283bb03961fdc647840b00aa0bdc17e8a03015a105c33c93fb15320c4c5b883dd04120a241e1836910c236ec27f80788187281400189ff0e26027c4d0803b13ba2314234800d01e627f41dd967315f640942328209084e030c66d8c6512de3de47aa8c8f01920fdc1ee8329065d030e502800313fe11a400680f313fa1c4c4628d09176e32ac0618a030e6e25bc76989ed207e02a421e968909c61be434c8697049d032e66d87c4818719dc389817f17d6325c0e181c903d20c0a054c599207e36142fc409f807627741b68ae5182e00ec4ee89ed013e07543f58442813f0db401d89dd04fa27b4502800313fe1c4c01d89dd190625bc4fe86f513962314033c1cb02fd00ee00189ff007625bc0338d41139610e47de85a72351019e04f89fd007625bc0548a050fd6030c50080cb139616ec0188066819702a450287eb001a030c50086f7134200ec4b7800313fe10e48d485a71e01030e0548a050fd6027c01d896f000627fc46286770186272c680871d0e36032c4d0904313da37a461e40cb88722ac410483a8818700ecaa5896e80cf019c4f640a9807625bc054954b139502a604f8553000624d204fc03b27fa25ba03bc5b915a500ee7f889a10aa6000c4ff803b13962b4c2da85a313fa27b420a80770c22281404f8a011f52180430286770e26044c4629025155e539460a84330186032c11f843f040e57fc1c9409f9fe2268401d89cb15a616d44fe80770396184450285530b4610544f6800313fe231402a8a030cf2306c15786050c0204e419040779fe2268401d89cb15a6168c2da8de9186227f201dcff11342000c4ff88c50076281460b86110dee1fc40068a0113fa340438e867729ca072c21c863b1daa157c06581e1062200fe1f087570fa100ee00189ff0076154c34d800313fe167c66c89ec80773fc456989a0800700ec0ad800d01e61fac00189a1007e272ca6480770096027c66d844f0985027e01d815b001a1fac03b89890006268401f89cb2992012c079809f0f7a037c21380a90cea1a243458a01015a2fe206fc03b02b6003407987eb0006268401f89cb299201dc7c689dd013e1ef402591a90ab2143409f8a0108ba0532054c1cf0d5e12ec0548b8f0e6102a635784bb096e1c94788409f807e272c62489ed02b6003407989fd00062684a64896f00763e3403b89890fd6281417f81cb118a38740e2864d222e0ef409c836880ef000c4d0803f139653240ad800d01e627f401d87eb15a60db411386f50b46027c4ee89ed092612bc35991a1017e2dea01fc0031342123401f80bb009a01dc7ea803b02b600343f58a0500ee280400189a1007e02ec4b78989008230d203bc15b001a000c4d0803f017625bc246804d00761fac5028a83050100fe01d815b001a1fac50280f313fa3e3401f8cab12dd00fe01d815b001a1fac502800313421234017898905fe03cc7c689fd067e280c34589dd208627b4091836f0d16037c393872510f61dbc36980770fcd00be0ef836d044e2b4c249804d026e00bc5ff91a106b629645a286b30586111c06f87308007) (ReplayFast.packedGroup 6 0x143fb8b53071a25c4048820104c104862a9801300ce154c11b8a0b001a028c1708a111796000c507841d0d06008408cc05b1b5104462a98012820706240ed40fd883a000a07cc7f715c5033e06781cc81c3070466386531895033e16d88448027019c0238012805300a43448400818f0b8c16e40a98152093434b869901b502a6054857909322c42054c0f3000a02a481f806d09c65a2437c932b0eea1e8c03f81071555030e1939094813f501c344882281270854010407790a20cba02dc05b000500be1138ad315062df40e384af005d01ce06380cf0685016e02d80050fee0034039802100ee030c162809312722934119873710d2465c186809e8187001403b8073004200340238c830186108c0579628818701dc02d80050fee011c6418073004217fc1b686f503b2013489d8fd50186368484394c125d24c6cabd40c3800a003404f830d149901de0398021000a003402d87f700ee000416280fc80e7016c00287f7001a107403980c323e20b14049831301c20c3c07640e18126016c3fb800d00ee0384120825e81c331fc8ea40c3800a00341ef805b0fee107403981e7013d01ce04385ff29fa1d84102806d0e46545c0708455022e024c7bb83d117663de407a865a80b717fc02d80c3013e2d3c6f480f9004210743df85af00e503e602d85ff0186027c5a7800d07b237a418d810300ee305c04980f9008e47c47058cff1fca2bfc77382430642108c7bc8837015e2dc475c410380b617fc061809f169e003407c80fd91ea47c207cc86901af08cc12c40c38006016c002800d07be030c04982c503ce47c2061c0c3066243dc002861a8187000c002800d018600841ec805b0db6035c01484fd0d121efc3e08edb0b7e1f4439b8e07094a227206bc003000a0034061802107b2016c36d8ac50f821f440f38737061a47c461b8e070d1237fc44e40c380060014006805b0db617fc20e8087158a0f7c061808b01ae1f440f3830d23e2090470391cf119e12a206bc6db0ece4b4a061c3df00fe0c1c5ec942080b7019c02d4077931602bc4c3405b801a016c36d80ad00ee0692055c3570c45016e2ff809f00b602ac60c8de88157027c05580af081a01dc0108005001a0f641d58eed1c2225b476d898680b7027c05580af00ee019c6f483d500b6011a055c0ab00ee00843e58de9149a390c06b80451c02394c3df80c30f81035e2ff80770f9637a44f78021149a1cdc721869101aa01c473891e881ab29bcaf6405b808a016a03bc0770bfe000c002841d001a47ac3df85af0b6654bc06a809f29fa081403688e70ac213ac8ea846923e21a440388c770e6e2edc21140d5800600140068cd323d5027e50780af13e901de2ff8703013e28443838713141e282c34587c10f7e1ac4357807701871a2c061800500b65b5401492750212128453040c38bfe035204fc7030bfe10343838713015e27d44f8809f0d161ac435780c301ab37a43f096d50eea4022061c0210d16001402d800d2daa49d43a79642815f180c055c0670019027e2ff89f513e201de03b8de90fca1f841fa877507cd01de0708b3c80e7021ca7e82050ec21c8c14a951701c21bf415190cd1ab1019e002800280cb331c23c86291111018622780d5164d014629b84ba809f01241b58a8d0d49007623b8533097100565038003802a281400e898905fe000c4ff8713002603cc4fe88c5009e3e346158ba50a520184028896e80c330c453481c51d960ef40f482d9072d014600980f3002a281400189ff009e00744c485dd13420dbc4ee8f8d1e8a34d44e5404f803a262400189ff002a28142ee89a114ae00744c4800313fe005450285dd13420bfc009804f0e2603cc4fe88c512de30ac39b8ba517ea14a466d8a69075600841928d9d0aa60e9c1de83bf04da21bc688820106a60d6417480e901020a7c0d78d26809f0054502800313fe1c4c00e80731311005600e8989002a26840018c7f13fd00561628a0100261fac07989fd003a26245a987bf12de2dc4010821306a217fc4f680651f520682009c013004200744c4800313fe005449289a0802b0054502804f13fa023c00e8013159d0056009801d051e0082009c05100c2000c4ff800d003a2624462801306de0f7c00a89dd00ee035c4f68067140a046c6868e1113960ef41df8aff212e10d466c4077801a004c001801d009e27f403083df06de27fc4c483a7078a0f1c8268e11140a1fc404780671aaa14e4500859f1eca31140d584e30e6e0c2c14d86fc802b004c1b78003003a013c4fe80610b560a3400a806793da013c4fe801d1312000c4ff808f22aa10bc500401580c2003450290ad0531004e001804f13fa01844ff800d002616ac3e187f1140a11a48568a008027000c00e8061064a004c6d089188027000c00e8061009e27f400983c7001a26244ff80bf002a25bc829802d0d2228042348a050fe245543e189cb0b3e46fc4f6401593ba000c4ff804f13fa00745aa87f102360fcc4e5841517f9004e192835506a62f4422c8075079a060c009801501b1018603389a10006280c057804f13fa003400e898900c228040478a0500e702b461540678006280c00e8989287a27fa027c63f003a013c01080010076277431f801d00ce25bc1b7814880cf00340278eed0041013e02780519342000c4ff801d18fe2622027c00d0076)))) (q (q (q (ReplayFast.packedGroup 6 0x66c0d08014834b13c42c641a185360a5404394fd227601fc2888fa308ae0e646ce419b807a376c00a81910f724bd419641919b3a045c1d2418f9b3a02cc1d2403d807a0e541028d9d0307045c00a403d807a00520bdc181021e16cc4ae817a83031664376403d800a021c1fe803d05ca116482684c921f500f61028087000a0f448ed83fd202606042e785d3099e17f4016817b0d2200f4065c5ab00062aec7b0403d810e001421680cb0b3200f20c0c005001a08142f3913b2a2e00b40fd869100ba37942e287d300b61664555858b2ace252401ec03d06e624120bfc191079d05ee2d9833c82cf354c52383a080b30164508416183860f8c202415b8042270a0a6c00d1465052634c8bbe814f029c75141478e121aac9f8413f81ce48ea01ac1e5006904ee0c0848a82731e9c32c87a8826b0c6c1d58cff1bba0dfc119816682570eec814831324fd048e38d81e8823b2bac245404f8b62013caa24109844e04243ed4099a02e0c82015d0ab063a0d82011d0ab048900663448b27089e12548d390ef0b62048c64c81210032397c04c88e90692008c1e881350ede1d0c3e686d0804702643448b270246006472f844f193243bc2d891a7092a008c01540998d122c9c00c871f089e10dc3748138805704844748349026a17f40fa40238d122c9c00c871f0056048c0908a6d0ede21ec04c918d027211ec6e3401980321d0c08e4019889e048c0118b7d08e604ac1338018823b048c2278c9902421a24593837d004653841a4811d0f7504e6091844f16fa11cc09582670dad04d62f78de902631f4c33340238d1243bc2d7844f186e469c24a837d026211dc2448023140d04c6091844f16fa1a245938e0700321e5c6b041238d1243bc2d885af234e113c5be8b27024630dc3978131044207bc0f681f1214e4bfc09a857100ba3dfa09acef5037e0e8a098c689164e048c39790ef0b6216bc2278e25026a04c2092c86b232d048e34490ef0b6216bc2278b27024604d409285c1026303a42b8805d25c904ae8d3844f0d122c9c23a84370a0e43c2092c44f16fa08841be8689164e53843ad857120a210dc04041238d12113c5be8e2503e241b2090c68f042d046e3ae87a88223012c48285af089e128c25b837308e2087c8d140618b620182084c161234104163bb87a281e308ac76840d7889e16a429d80d50976089402540d58b5243f476640a3956e239a049c00d000610ac2ff805b0b1e03d4545406380b62d22023c2251da100f62c3832d0f7e1fdc51f8205007a5a448ed83fb00fe1d84183829b008e44d48ac82790f52129c25693050add011e1518d91092e4dc42c7403d8a7e15b42b781f909da17e40c38a768007004c2d5854f000500ee2d585e72cfa11bc76491cf022d00a64718130804f00a401d80470222000c348806302ee03cc006803d01e206b433a80930d3e10e401389d4808f154c01480470b3e000c20e8b0b004203d401480f31c160032049c1ad004e286a047c98707563842023c003005203cc01e8553001a107401080930aa6107401480f303ea011c031803d0076003404787370fa617fc038c0d500e1023e014807b81e6019e5ac800c80c700a4079803b0aa600f40068123000500f601e8553005201160478012807b00f401480f30aa600340018047083a1a4401090af03ea0d84526873704661b4a021c5c9001900f601480f3001a041401490bb007a154c01480f3001a000c20e8043004217c41b983d7075900f600180290076154c023803d083a0084079800d008a2b5c1f983ad07210116344822e807b00a42a98047007603cc006803d0fe21f046628689232e381c1328090807b154c014803b008a03cc092403b8aa600a4079800d0b6a00ec3e28abb0212018c001804716b21a2439b80f1232e00f413286b0807700a48aa8553005203cc2da80630076008400680671ec2293439b80f10d22035c369406780760084033802901e6003431f8ead07b23cec9308aff00f64602033c2a51d5a25e2031cad3023500a60338028805f018c017403b8aa603f2014c553024200ec20e8021008e003401480a300022d249c583e900b61f44154837720a9024e0568a4c8053048400685530052024c01d8123808a02b40eb4045808e1a2402240938052048400685530076107401081f51636048c04989f106362dc47458972824710740fa8021001a272418d8b711d1625a2049c1210bb6003401d8553083a07d401084391cfa2d640be85590abe1ed42a583ab07020dfc0b782d3029e20ec19740298aa6004c2a9800d0052048c08d80fd0125048e01485530146000407e80208233046400640298052154c0068003008e107407686910042100408c4029824200342a9954b0256048c0018029008e018c23641238aa6048c01480028247003409181208257552c00681210fee2b8c60b846d02473fc430b41218006048c090800501f200140068553083a016ca2241238242048c2d18c110aa604ac4d180a3002504ae09081230b46304400683df0aa60cc47bc831320522a04aa5812b2245048e001855300b6001420e81370019011620e8045092249d470041218aa604844d1813912e2000c20e81228273019c00681390b4e048435141398aa6016c001841d026f36a401041239d5a0082090c9cd0aa604840888063005e1a24508898b0006) (ReplayFast.packedGroup 6 0xc8410180c1022a3d5c1a640458006009c4c2800700420eac079800d07b2019c001804480cf38444f34063800e008418d90231c1639a49a240038b562aec03185ab15a6018c0338003002a320c2d58f410bce05dc77a8f6729a2055a033c063002a16ac0038f410bce59f404e827b2785018e2d580f3001a001c0108067075a018c9ba8e4513521a2c00a8f410bce09ec76487bb03e202d2031c063000e0084079800d07b2019c03480770352001c5fd802080d302ec079800d000e01a4010406380ce018c00a806b130e27dc03bc00702a501ae2d5967d08a2179c7648f41000e0fcc3098f090ce6069a033c015000e018c2d5870480c716ac3e28067000e0084031831b01e607d41b785ab001a2b7c00392170041019e079800700c607d41b78021001a019c035808e80cf001c0108063208a019c079800d01c23f3404b406b9f9a01a69c28962800703cc0018f6080cf16ac079800d0e2e006400184d480c7001c01080f3001a0eb49c5897f13560bfc1ec8402807b0c6c01e4043801a001c2558020807b0fa456f403b83de0aca012c0770511001e003801b819a0532003c3df004e1f2c003801b007a2fc49548b4903c6016a00dc007007a006c0218351001a47e401d803d00860d44006800700c650540338a210ea21d4c1ef801b02a203f42cc81ad19ce2b7c11a82f916920c7c2ff8aab01ea0d9c350869f04ae10240ba802500d1019e01d803d00860d44006800700c6505407e823d07be1b92031c04306a2019a021c0cd007a001ca06800c8077006c01e803b00c6001c07e803d0b322b4c1a896130085018e07e8599000e018c1a8809280c7006c01e803b84ba005200dc0fd0036005c3468449007602ec6418e248077166400d84490ade36143468c772145006e8e7859900764cc42b6801b00b317bc00a401b80764cc40c0806f002a00ecab3933104b601342cc856d0ade060400d832d000e00f43e281f905421eec1c4969105be1aac13c83728077006c1968599000e00f45558591017a145404088e901b612145628905089e461c01d800506ea0a1c088872b008d00ee766843d0bf209c40d280f08037166400391cf01664dc412d8700800f001c381801b0d1203f470084490059006e003803d0359001e01d801b000e027c07e403b80b201ac01d800701fa00f400a8087280e01f40318ae5085a01ec08b8ea480f703f402c806b002a021c01d806315ca016c850886b00361a4c369823300f5018e0038059007601ac006809b11da018a04dc00700360dcc07e90f70f7a021c01e806b280e01f403f886b065a045c0fd8ea5049e1eec6788da3207641d203ec08b09061ee434981171489016606680590076016c01e80ad0f9e003202cc015000a00ec01e80f9003602b40038059119a53544d58385143500ee00a80fd03c603cc01e85e72cfa501c94081690c2a1a4c20c8e98803703f4192801b0b56005438c8f408037001c07e826b064a033416287f7002a021c3dd94071c621e2c349810f0c49001e07e803d000e071c04d400781fa320c01e803b1c6203340038401021600646638ac70b0e1ee40aa80ed0bea4dc40bd8a4519de364432887ee800f03f42cc8c83007a013405881e3003604b4344800701de069403e8730816303f471885990fee02c43448c3708fa09046c3403b807a00ec04dc0ed002900ee07e803b0f7e16ac04d806b001a08b4035800d01fa0c4c5e78233232e049c435409b81fa00ec3df85ab00b62b1414b842b0d1203f43df85ab007a0e0c1ae824104fe026c2168e010362059a01dc0cb002a03f401e803b01d9032e07e803d002a001404380ed0fee09043448bad0f76233c196407b801a04c45e78313048d01ae3b286c10fd6508c4c1850b22f60ffc3d6851504d21b5a01ec03d01f901a61fb832e80bb26747ca83b9014e323c069882f020100f6102803d0306017201ec03d040a01aa01ec05d1b3a0e64034819b0e6e00f4065901d09e201ec02d85f90f9e03da065c0cb1aaa041c3df8205020a03cc006801516de239a093c0870029041e1028069033616ac00a8087093a239a082c7f7019b001400a40cb83361ba4054cf8b00290176102819b007a049c6ce832501521bac37483a1058601740658445089201bc39a8231031a2a6c3b187950f3215b412987c105823ba2065c5710ad2063414940a9840a00f40cd812700d700540d08a5e80d3066c01e82050152032c0348159024d01a62cc8d8500d201ac34b84410892106c20c81bd265616442c5814501ca45a40bc81070a3218e2065c0a9040a066c01e80cb00de06040668105024f0cb4628802c820b081405480cb00de060406684c721f60052066c0b31b3a1a5c263941c819702a41028599007a0a54065856919de063c3dc832d08364b5a065c03d0b3202a4066829500da032c7bb87b9065a4b5c52f82b5083e17e42c8858b02da04bc32887c2819700f42cc80a9019a0f1414a806d040a066c1c78d9d167a0644199815f0bf22c4406540cd852a0e741d087b9065a4b5c52f841f019902a62cc819b007a1b9c0d286eb0dd245643dd8c77005a0e840d5806f1aaa397c0828127084a15bc238847f017e3bd40548f791ec1049e2cc84410832006c2c585c7087904162cc856919de110420c8ef5003616442c58127020a488a0d5c069203a147a0cdc03d1bb6)) (q (ReplayFast.packedGroup 6 0x52602e805f0166151c3db86dd0f9d015e02b80858e0604c40a98029000e0b2402d8689010a1ac206dc6890ed2092c18386d70f52036c3574145816634a2064c68f19f10096168802481431a3464040618262001c3e5802900d61c0c06a806701421f24064806100b503263e5806b066a08040a240a180d61c3c38880d50262001c2a9802900e21c0c06480430292016c049825100f62ec40178689186e394c15386af0402086c0b5844906760284770826c82931f2c03382ef029201ec017809514e10326035870f0e2203540988007005201dc38180c90f96019c030c0610293006416481508193072c038805b0126191c20283370c12181c1f080c9086100a60988007027e057401480cd00d61c0c03380d5029200bc00c81519ca630dc0a8415f9fe2016a0aec131000e017403b87b50e06055c3448c090d5d055e066814d02a701ac5d8802e828b394c030c145005d00a601480430f6a04c400380770e06018402e8ff10bb6016c1138cdf0d6d018609880070e0602b409f8227168a051c35b40298052017409880070e0602b4189805b05de039c06a8061019a053403381532332050a0a9c4512516054611482bc828701dc5a5805e826b060c1d24029819a053401487b5026201dc03580710e060354388870f0bb6050c18b83192cea353409a8e7d07c20dc20a1c067029a001c02d8143029f00040a5c0950fa105260a68145812a079a0a1c2c90d1235bc5b48df503fa388209fc31300b500ee22c8d91007504de02d813580e21f4457f81350ea6035ca6f81e0826b35341cd87d082631a740d6412f9872016a06bc1c9038610c206ac06b0e0e01a2062c0d5018a1cbc03040d581ae03543958ed0824b21f4092412d84960a12093c1d301ee19aa08cc0f301a500ce2cb8032802b174c00a41178b9e005208ad31b002904460a18014821f132c00a41098bda0052083c15d002904160b180148203131400a40ff8c32005207ec615002903e6309801481ef17ac00a40f58bd20052079c5e7002903c6266801481df133c00a408b8992005200bc693002e11fc3344073a05e103a022c08b0c6d00ce019804480cb0194713400f8b52003a00fc01f00e503b60ce84b080db01b41c440e18d1e0592062c5b10189037e347915281bb0dac08440db88322952069c5cd0029032e2de80148177175400a40b58d221b42000c0011dad02ce000844c8163000414140af80024cba056c00102e1029600082cc81470004781409f80024de204ec00108b5026e00082ca80170004005409780024cf204ac0012985024e0009470811f0004918408780024cfa040c00118ad01f6000837880f700044ca40778002284a038c00111b901ae0008a2a80d30004517406780021fd2031c00113ad017e00089f880bb00044f4405b800226b2021c00112f500be0008a24800f000450e4005800203340a6802f0bfe005400287370ec24de46568c3a800b00040668a1313d200a4017814d002a182430385ff0bb6237400289c326f20f641d5800700b6052c2ea85cf0086132484781dd00de05ac02e832f05a605c41bf405d90760e1c0a780a50ab5016e00089c302e20e02021c001029a270c1ec8aef0baa2b6c2e784c914b2423c03780dd012a435403f83f90269001e00089c3075603340a683d906ee26b2002c04300b6239c0038005211e05fc56d832d073d016e34c81491b9a0a741958d2102ba4ab41d1400591ce001c847817f15b60cb40024043864a028c55b908f000e175426494f3209a0012003c15d000e045a002caef1b222b6c002807e805f03345a4814c805300040669450804f35343bd8310804300a4368401380024b7a006c2ed1129001e34b95171d3500160db81b30baa544c05e4003a33213b409f8c4d209a446a000c01b000e00846d480010006016a000c0cd001a001c0fa802f0aea00148578001004e4e2c4ce8cb51fca0172002c0050086004a022ca591a3e11c40da8abc80870114066804315ca019a021c00d000e00141b6804303ea018a022c0050cde0052002c0050002000c013804500be276c02d8a57058a12044fb405fa0860b1406680270002000c0038021001a1fdc7188eed12d50116a648045058a1992022c027000a000c4ed8ac5058a0412002c015000a00340038001015e04da000c01b000e008418d800300be000402280690466293439b80ad0d221b4a034c003000e008418d829106c101168918bce8003017c033804300be000402281130c850006001802713be0004506805f1316011448289cd008646fc4f7400180be000c003802100d203fc1ff800080d3000c02f898b1422001c01083ab0522384202fc00300ce017c572802713bd017e001800700420db44d180451752017c08a8a6680cf0334001800702320082022c00312e2009c4ef804504d6262c01389df0b66001c0108fcd142230440004045800625c40138c8313bd010e0138007004200bc4c288f513c500be06680428007009c079800d000e0084001804500ce26741b68013058a00bc5698d750b3e16d4526873701062774348807080cf0114013800301be4ff44b54045800e0084079800d004e000c4c28045133a3c644f38067217625aa033c0270006001c0108985008a2674079800d1e32279c8aa89c707b20eac20182f3080a0c5445e878715ae276c57f8faf196a) (ReplayFast.packedGroup 6 0x1ca016c0f300761a2c38f876102e200b2046c0f3018a16547cb80f9013602340478c07012d026e079859501f2066a04cc0f30d161c7c19180c90142114415388e9022202642b6408f8e5e0624872408d81e6165407c846b033501ce38f868b00f6031403180f300863bfc21385710d6a3bd447c8185022d009e0a6805b004e1ae400980538d3a02da023c75d025100ae09e88f915a1009e013814d000a053a013c01300b605340178027068201ea013c02f00ee0534013815b0056017c0298c8d00d500ae033814d008e053c38f832301421144015402787b22c6c013406580b201ba029c71f167a0284196402b865a1a2c38f8155054e03243b0815911d2114a012c059021201ba009c0cd0013053402d8007012600240348713033a014c04a812f014e46040b980728013024c0a6805b000e01c400986b9012a31fc18989391ef23ebc10480a7011a00a4051869f2a0e104c004401f80be123c0214013829a016c0038071005e19dc009805f012a0c4c35e854d2a020ed2009c05b0026007c2ca80f30e59008e7f2802a802703340038013011e007c0a6809300b601a40a1814d0e263dac104819d212e01dc0b085dd08d215d4013802500d601940318bb70e8e0c8442a80231271004e09f807700ce004c0a6805b000e007c046806b01461c345a485ff198e018c5f58095026d02360468868804f353418a8a4d07b236a42828e89196a029c1b140138126053402d8007003e154c017809b06f6009c014806b0002004c7b5870d1532451c10482d509ae34a2013c09300b61e240a68ca31a9a009c63f8f6b04220b541888863060202545a640278f120534038871d0e36009c2ff815f02ea045c05d805901de01bc1968f7707a20b5463f818a804f1c6c38e870319461f543e7802701ae1cdc0f0816b0a3a1afa04dc15b1c5a026a060c39b07de0c4204dc67700b601c40ad8315076203ac16a817d064201e4197883110c20304091809b1ed610a43db930702de551a091c3b1062a1c740918337066a05bca9140c180b6056c1d88071075e048c04d8f6b0182084403941238e3a048a0bdc4ff0765057e084872102f505563d290cd0df104ae079815e816f0f7c09540558d221d7437d853b00aa1ea405b90be8133064c32b811680570fa412c8aff00560262096c4bd198e11e45638155025a032a02ac53b0f49007e066801e80a7425c2b98054803f001c02e801f00d20534389805b00e20c4c7f290971cc201540ce81e900e6152c0294055865e01544468f1a803f033400f8005029a053c00f807700b601740cc8043000a01ac0148007031a04fe0a1814c803f007c02e802f000e04fc02d81a10cee539402d8e6100e2024c7f0854b0a9209b41a682090669068638e819d878208447b54175820e35540ba418181f2167429d815f830219aa00fc15f003e00e62d08038803f017402f854700b6001c1898cb52a0e3ebc58e867b0422014c00f403988ce00e40a9415f8086057c02e40f1819603c201ace3d04b2382c18d83e9006903c60788117020a01fa0cdc0d3022e252496540658d2201920c8c75d232d062e3038609031502ae43180aa831f08cc8cb418d806258bc031418b80f2035c43380aa830b03fc1734181a9ba045a0bfc59d08f203e42c540ab88120aac202400d801a1d62012cc21110a1cec84581a30049002600480aa82f7022c00a817582ea04143b0417984921b5a0bbc5711d0600520abc0f91d6e034a08ec18d030a043c2b84025804a2a72087c0151c96045a06fc78b0979035608780d4810b047403740518c16055a023c5971d9a113c12d808503ee037c24a872f0d1a3b44023933100de163c29b80510bfe09bcb6087a90e6e1f643e7814c81e303c40694175820e05c46e6818282e303bc34b86f882db1a5464f40859152021202ac74900a905ae2f0864882d33cfc28a80d282cf1be4690808b00dd055e2308582828b17fc09341218d122da2070c0f101ab03f40694097915a03940c54085803202140668097103e05340358145005d025e00c8085019a0534079806b00d202cc61040858b2e048412d84950d1a4cc42c785ff2826006a03ac183022d018607a80f700dd015e93a90508077041407f8116805302140668095029a00a438181ad007603d407b806f0452018201dc03b0e06025c0d680cd012a05348268057019a02540a684e1088e00540c1822100c3394c00087d080af01ac700805680771c0c014809701aa06b419280cd00c200ec1ce80750746476c0708107030601bc0808539088e13ca01dc0610e06025c0d6832502ae394c70081ef007605960838a790305058e03580570299018638180cd035a0254035814d045201820aec2b1060a247204bc09700b6056c1e9806b035a1a74066814d03ce04aa04bc1ad02b61c0c04b8e53019a0526035802f07a6079c0a6409781aa089c03d815b012e052452c906c82a703e42c741498e060522098c09700f5021603581ad00b6006c189870307be3ebc10080619ca6015e0f3802e8053006c030813100d6054c014805b00ae056c00380850e0629640a48e4500d1052634481eb0d5d0186098815320da001a02bc1310052001c0a983e500b500a606a8153026201ac0148061010a015c0a4815a82a302ec08b84e3090d04d6196807f101a44b409a4149800e1a240a488ed0059))) (q (q (ReplayFast.packedGroup 6 0x2540a580c10ea602aa013c001000a01ac0038003006200860058bd68033000c3ae869101f2164c36c893d018e045c01386fa802b02fc3dd4001819a000c0008c37009201bc04b80590ae2112400a8033023a030a00ac0030002003e023805a800303340008021029a005402180070006013c04a805f01f6003c031804d003201ec020811f06ce08d45f480511a1a029c11c80a48033000c00780f3007621ac0158019011605e40b49404803302540a6801903060262015c00301e6035403f8307049600ac13c8285012610642b8401981421f4c2ff808500e90006010814d000601dc5a5805f00320002010c14d002a010c0ad8021015a00bc9c4805e805f0f642ca8ade804301dc0ad814d00420056066807d005e000c00a8000805f05340ad83d90fa602cc2cd803c800703340a6803f000600bc0a74003800601b401fc15b0292056c00180d1026100be01680048007000c0a6802f029a050c01f8003012a058c0328004807f000c0a6802f812a00bc01681e700d5000e029805d005e001c33b800300be151c0584003800618fc0ad83ab005e05342ba803f1692027c3aa83b3033e343a043c3cb1706034a029c15b0292000c0a68da90bfe014a027c0f30b2a023a001c15b02920014001808680433bb4021400380ee000c0218b7102b5000e0ad814d00ee0f640018b1b00bd000e027815b029a035c05480031d06027c6d487b90e6e17fc010409d8e6e2d6a04dcd0d0735026604c8d91013a2c0408b40978136031439780bc808f1a24068871f005a019c023408582120404069406d81b2033c062806d0ae100b60428097013205d405c8084804b03e4016803b159a21ac0b680748003026406c800101921a4c0c18024811f06040ab40658132057c0ba80a11b2202dc078829500c901b60848059015e023c037402580da00940bb40d981321eea000c7190001035e8cd80008007000c00040d1961a0002067c1470001032e856800081934c4c00040c381860002027c04f000103163848000817f296400040bd9156000205dca7f000102de22c8000816b0b24000406d80da0002057d28b000102a68cc800081434134000409d95fa000204dc0e9000102661928000801300240684097878a0002049c34f0001023e1148000811b088c000408b84320002009c08b00c238040098165021d022e000871f0e5e0f1c08380e301863dca044cc79000102063448049010202160308012810300046168d6f209a01bc08380e30186520a03ec00101e64df2009c001064a004a039c70300aa06b2009c1750025005600080e70b6255142b7805902121104037928b043a060c0364013802a004c045810c805b03e4069401d8002357c00e8d550059008605d80d3030e372a007c021001d006600c800080b7012409e894d0321015e000875d0d2202d43c18bad02da45dc52c80cb21aa04542c781b9017a045c09986610205012600086891add00ce088810e805b000429d85b701ba0dac0248c5b097613bc399401d800214ec2db836b0092359c85b801d08e600cc06c8140801f000429d85a91186296407988a7005a4df42b4800f043a01f4095844b0102412407f82bb08bd00ce435916100fd0086000853b0b52230c52c819701e604ac2b688a7005a03fc3c58021001e092443581ff06120adc09c40198032037c0188033021604b40574053800203cc08c80ef01161d3487f402d800216a409d402781ee3552010c0010446086487e80848037141416783b280130cc4000c01b0f96016c00086b900a60022000c0cd0001007e017801f02990006000814d00d200bc00fc7410295004e01d80e100fd000606680270026000402d814d005a005c010801e805b056c0a6802d0086009c02b938500bd015e02d815b00ae1654756805c80af3bbc0a9402d8026009c000805b00ae06540ad8315029a18fc089802d00ba39841ec8b4d1b5201cc526405780ae056a039d181080e210202bc00110d60534009818f04b100ae125908c80431a24016802101fe0414015803b017603dc02b402b83a2041407f80890a7616dc13a81270cd60cb439780f500c2023408d84d301750086016886b0056023c03f802101ee018439783050f4e198c3d4402190d61a2403f801700e6024c01080a881271a24397916f0271023e344853501fa01cc1398060811b0aec0ae40738d12045c069810700ad00ae435802d0d1214ec2db827500e630b4139802b00c201bc09380a901fa134a039c5b70a76359c0248477097601fc12580db060e1ab404e40178d1203e45b48073002e0234082803b02a203dc3ae871f02cd02363448125026901ce039868916d203e40bf8bad00fe041401d80bb01ee018493a872f151d01ce0798595048215a2016cc3701e616b4175856d1ca611ac072820e800300b402d814d005e0174000805f0a8e1af2000c093005e053403980270c7e004c2ba808d00d600a4000867f0ae61f443e786e107c205ea046c71f02ea1a2c07c8117017603dc03080ef02ce0a541968737195a0e92039c14d005a009c31f805b005e01740ad83b1062a398475683d9149a15cc2028aff0eae033a016c027002603140a6802f00c601cc046802d00be01ac0008b4280e7024c00980c500c600bc02d80f30c7e056c1e4831507b232d405f8b4d0ae629342b682cf084200042d684630132) (ReplayFast.packedGroup 4 0x1140908e21232e381c3d6855504c60242008c003000a04fc0a68689162a002639b814a800b001402f8009008603ec0668001000601742a3800b812a05341b38581013a052a002c00100060024002800700ba05fc031800b002201ac014962e8023000c348801908fe0052005c009019a0254002800302fe01342ba80430c7e0534005806b001a056c01280610fa20234184875304f210841198036801b03340a692611bba36a4526819f0035002e0668003005a0fe402b4009800a03340a6800100061ae43c481130042017c008800b012a003404a805d0a8e053403580a3006217943db855d063e00bc4168008801b1b6c016815b015a0eac9308da9149a067c3058ebd00190046000805d0042017c2a380cd000a05340038003003a01cc04a8027014600ac008803180e2028c035805d0a8e001c3e88b490ea61d4430682af0641004629d80030002017402f8547019a175c34f803b084e10cc076847700fe0b1c0388095029a2bfc686832100221eda017c14d0136052a015c0a30161009e001801d0b6e14ec066814d005a01540ad8d55028a36a2010c0050072000a002c00700020014035802100ee000c00080cd000a01742ed813f004e010c0e5864d0a3a053461886070bfe18ec03584790056012c4768087096900ae0a6878904aa)) (q (ReplayFast.packedGroup 3 0x224001815b029a095452692611b521d243a3819f05b601e441f88570069001e00280cb029a000c00480ad02b6001c0058255149a1d24011400b800600143818713016a001a004c6b9000b033400f800380d20006066800100ba003402f8547001200140018049002202ec00780130015003e007806b012a000402e800d00be151c0a6815b015a0eac52687b70dbe0dfa007c003001e0012008c00300020174006805f0a8e0044005c04301f6002a008c005000601243448c2d00de002429d814d0b6e020409385fb02b500362ba80090c7e000c0028017001a056a004c0cd029a0024001800500ce000409f86890022) (ReplayFast.packedGroup 1 0x19a000c000814d0106052a001c0050196000c0ad80071f9a01ea003c0cd000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h27 h28 h32 h44 h45 h52 h58 h59 h61 h62 h64 h91 h105 h116 h122 h123 h125 h190
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := posOk (f:=f) (i:=190) ((endpointIff z 61 (by decide)).mpr h190)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u209 := (R u210 Z3333 210)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3320,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,(R Z4134 u45 45),Z845,Z845⟩,(R (R u32 (R Z1608 u28 28) 32) u160 160),Z2387⟩,⟨⟨(R u71 Z308 71),Z3689,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1004,Z1789,(R u57 Z2502 57)⟩,⟨⟨Z496,Z3958,Z496,Z496⟩,Z1186,(R u7 Z1976 7),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z661 70),Z4034,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2855⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3382,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z4153,Z880,Z880⟩,(R u65 Z1682 65),Z2416⟩,⟨⟨Z368,Z3898,Z368,Z368⟩,(R Z1053 u69 69),Z1827,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R Z3974 u60 60),(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R u57 Z1234 57),Z2016,Z2782⟩,⟨⟨(R u7 Z704 7),(R Z4054 u45 45),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),Z2256,Z2899⟩⟩,⟨⟨⟨Z161,Z3469,Z161,Z161⟩,(R u27 Z913 27),Z1721,Z2437⟩,⟨⟨Z424,Z3919,Z424,Z424⟩,(R u70 Z1102 70),Z1879,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z575,Z3996,Z575,Z575⟩,Z1297,Z2061,Z2811⟩,⟨⟨Z746,Z4086,Z746,Z746⟩,(R u62 Z1499 62),Z2274,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3524,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R (R Z977 u28 28) u52 52) u148 148),Z1751,Z2474⟩,⟨⟨Z457,Z3937,Z457,Z457⟩,(R u71 Z1146 71),(R u70 Z1938 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z619,Z4014,Z619,Z619⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),Z2154,Z2835⟩,⟨⟨(R u1 Z798 1),Z4116,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1543 32),(R u62 Z2345 62),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,(R Z4139 u45 45),Z854,Z854⟩,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2392⟩,⟨⟨(R u71 Z312 71),Z3706,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1025 u5 5),Z1797,(R u121 Z2516 121)⟩,⟨⟨Z513,(R Z3962 u45 45),Z513,Z513⟩,Z1202,(R u71 Z1991 71),(R u62 Z2758 62)⟩,⟨⟨(R u70 Z670 70),(R Z4039 u45 45),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1455,Z2214,Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3388,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z4158,Z889,Z889⟩,Z1694,Z2421⟩,⟨⟨(R u1 Z377 1),Z3903,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1069 6),Z1834,Z2573⟩,⟨⟨Z559,Z3980,Z559,Z559⟩,(R u121 Z1252 121),Z2025,Z2791⟩,⟨⟨(R u71 Z720 71),Z4058,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1482 32),Z2260,(R Z2908 u116 116)⟩⟩,⟨⟨⟨Z187,Z3488,Z187,Z187⟩,Z928,Z1727,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z433,Z3923,Z433,Z433⟩,(R u7 Z1113 7),Z1886,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z579,Z4000,Z579,Z579⟩,Z1303,(R u57 Z2072 57),Z2815⟩,⟨⟨(R u32 Z755 32),Z4103,(R u32 Z755 32),(R u32 Z755 32)⟩,(R (R Z1529 u96 96) u126 126),Z2311,(R u62 Z3178 62)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3613,(R u70 Z277 70),(R u70 Z277 70)⟩,Z982,Z1768,Z2482⟩,⟨⟨Z466,Z3942,Z466,Z466⟩,(R u71 Z1153 71),(R u70 Z1946 70),Z2729⟩,⟨⟨(R Z628 u69 69),Z4020,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R (R Z2164 u105 105) u122 122),Z2839⟩,⟨⟨(R u1 Z808 1),(R Z4120 u60 60),(R u1 Z808 1),(R u1 Z808 1)⟩,(R u27 Z1547 27),Z2357,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z4143,Z863,Z863⟩,(R u1 Z1647 1),(R Z2406 u45 45)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3757,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1035,Z1806,(R u121 Z2525 121)⟩,⟨⟨(R Z526 u91 91),Z3966,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1216,(R u71 Z1999 71),(R u62 Z2762 62)⟩,⟨⟨(R u70 Z679 70),Z4043,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,(R (R Z2220 u105 105) u123 123),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3415,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z896,Z4164,Z896,Z896⟩,Z1699,Z2427⟩,⟨⟨(R u65 Z396 65),Z3907,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1086 70),(R Z1846 u116 116),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z564,Z3984,Z564,Z564⟩,Z1269,Z2042,(R Z2803 u126 126)⟩,⟨⟨(R u71 Z727 71),Z4078,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u62 Z1488 62),Z2264,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3498,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z949 u91 91),Z1736,Z2464⟩,⟨⟨Z442,Z3927,Z442,Z442⟩,(R u7 Z1124 7),(R Z1900 u69 69),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z4004,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,Z1312,(R Z2086 u45 45),Z2820⟩,⟨⟨Z772,Z4107,Z772,Z772⟩,Z1534,(R Z2326 u125 125),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3641,(R u7 Z285 7),(R u7 Z285 7)⟩,Z991,Z1774,Z2486⟩,⟨⟨Z472,Z3946,Z472,Z472⟩,Z1163,(R u70 Z1951 70),Z2738⟩,⟨⟨(R u6 Z641 6),Z4024,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1421,(R (R Z2168 u105 105) u122 122),Z2844⟩,⟨⟨(R u65 Z826 65),Z4125,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1553 27),Z2366,Z3307⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3375,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z4148,Z873,Z873⟩,(R u65 Z1670 65),Z2412⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3866,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1043,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u121 Z2532 121)⟩,⟨⟨Z532,Z3970,Z532,Z532⟩,(R u57 Z1226 57),(R u71 Z2004 71),(R u62 Z2768 62)⟩,⟨⟨(R u7 Z694 7),Z4049,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1471,Z2252,Z2889⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3441,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u27 Z903 27),Z1707,Z2432⟩,⟨⟨(R u65 Z408 65),Z3915,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1095 70),(R Z1850 u116 116),Z2594⟩,⟨⟨Z569,Z3992,Z569,Z569⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),Z2051,Z2807⟩,⟨⟨Z735,Z4082,Z735,Z735⟩,(R u32 Z1493 32),Z2268,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3517,(R u6 Z263 6),(R u6 Z263 6)⟩,Z957,Z1744,Z2469⟩,⟨⟨Z450,Z3931,Z450,Z450⟩,(R u7 Z1130 7),(R u6 Z1918 6),(R Z2646 u123 123)⟩,⟨⟨Z612,Z4008,Z612,Z612⟩,(R Z1320 u122 122),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2829⟩,⟨⟨(R Z790 u96 96),Z4112,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1538 32),Z2340,Z3245⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3663,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1000 u116 116),Z1780,(R u57 Z2493 57)⟩,⟨⟨(R u27 Z480 27),Z3952,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u32 Z1174 32),(R u7 Z1965 7),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z650 6),Z4028,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1426 u91 91) u96 96),Z2183,Z2849⟩,⟨⟨(R u65 Z834 65),(R Z4129 u60 60),(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R Z1582 u91 91) u96 96),(R Z2379 u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3321,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,(R Z4135 u45 45),Z847,Z847⟩,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2388⟩,⟨⟨(R u71 Z309 71),Z3690,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1008,Z1794,(R u57 Z2503 57)⟩,⟨⟨Z501,Z3959,Z501,Z501⟩,Z1190,(R u7 Z1977 7),Z2753⟩,⟨⟨(R u70 Z664 70),Z4036,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2856⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3384,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z4154,Z882,Z882⟩,(R u65 Z1685 65),Z2418⟩,⟨⟨(R u1 Z370 1),Z3900,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1057,Z1829,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3977,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,(R u57 Z1235 57),Z2019,Z2783⟩,⟨⟨(R u7 Z706 7),Z4055,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1479 u125 125),Z2257,Z2900⟩⟩,⟨⟨⟨Z162,Z3470,Z162,Z162⟩,(R u27 Z916 27),Z1722,Z2444⟩,⟨⟨Z425,Z3920,Z425,Z425⟩,(R u70 Z1103 70),Z1880,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z576,(R Z3997 u45 45),Z576,Z576⟩,Z1298,Z2062,Z2812⟩,⟨⟨(R u32 Z749 32),(R Z4087 u60 60),(R u32 Z749 32),(R u32 Z749 32)⟩,(R u62 Z1500 62),Z2275,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3545,(R u70 Z274 70),(R u70 Z274 70)⟩,Z978,Z1754,Z2475⟩,⟨⟨Z459,Z3938,Z459,Z459⟩,(R u71 Z1148 71),(R u70 Z1940 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z622,Z4015,Z622,Z622⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),Z2156,Z2836⟩,⟨⟨(R u1 Z802 1),Z4117,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1544 32),(R u62 Z2346 62),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z4140,Z856,Z856⟩,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2399⟩,⟨⟨(R u71 Z313 71),Z3752,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1027 u5 5),Z1798,(R u121 Z2519 121)⟩,⟨⟨(R Z521 u91 91),Z3963,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1210 u96 96),(R u71 Z1993 71),Z2759⟩,⟨⟨(R u70 Z674 70),Z4040,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1456,(R (R Z2217 u105 105) u123 123),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3390,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,(R Z4159 u60 60),Z892,Z892⟩,Z1695,Z2422⟩,⟨⟨(R u1 Z379 1),Z3904,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1071 6),Z1836,Z2577⟩,⟨⟨Z561,Z3981,Z561,Z561⟩,(R u121 Z1260 121),Z2028,Z2792⟩,⟨⟨(R u71 Z721 71),Z4059,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u62 (R u32 Z1485 32) 62),Z2261,Z2909⟩⟩,⟨⟨⟨Z188,Z3489,Z188,Z188⟩,Z931,Z1730,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z434,Z3924,Z434,Z434⟩,(R u7 Z1116 7),Z1889,Z2632⟩,⟨⟨Z580,Z4001,Z580,Z580⟩,Z1306,(R u57 Z2074 57),Z2817⟩,⟨⟨(R u32 Z758 32),(R Z4104 u45 45),(R u32 Z758 32),(R u32 Z758 32)⟩,(R (R Z1530 u96 96) u126 126),Z2317,Z3211⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3632,(R u70 Z278 70),(R u70 Z278 70)⟩,Z985,Z1769,Z2483⟩,⟨⟨Z468,Z3943,Z468,Z468⟩,(R u71 Z1155 71),(R u70 Z1947 70),Z2730⟩,⟨⟨Z633,Z4021,Z633,Z633⟩,Z1415,(R Z2165 u105 105),Z2840⟩,⟨⟨(R u1 Z811 1),Z4122,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1549,Z2359,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,(R Z4144 u60 60),Z866,Z866⟩,(R u1 Z1649 1),Z2409⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3823,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1037,Z1812,(R u121 Z2528 121)⟩,⟨⟨Z527,Z3967,Z527,Z527⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2000 71),(R u62 Z2764 62)⟩,⟨⟨Z682,Z4044,Z682,Z682⟩,Z1465,(R (R Z2222 u105 105) u123 123),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3417,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,(R Z4166 u60 60),Z898,Z898⟩,Z1701,Z2429⟩,⟨⟨(R u65 Z399 65),Z3908,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1089 70),Z1847,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z566,Z3987,Z566,Z566⟩,Z1277,Z2043,(R Z2804 u126 126)⟩,⟨⟨(R u71 Z729 71),Z4079,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u62 Z1490 62),Z2265,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3500,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z950 u91 91),Z1741,Z2466⟩,⟨⟨Z443,Z3928,Z443,Z443⟩,(R u7 Z1126 7),(R Z1901 u69 69),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z4005,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,(R Z1317 u122 122),Z2117,Z2821⟩,⟨⟨Z778,Z4108,Z778,Z778⟩,(R u32 (R u27 Z1535 27) 32),(R (R Z2327 u105 105) u125 125),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3642,(R u7 Z286 7),(R u7 Z286 7)⟩,Z994,Z1775,Z2487⟩,⟨⟨Z473,Z3947,Z473,Z473⟩,(R u32 Z1168 32),Z1952,Z2739⟩,⟨⟨(R u6 Z644 6),Z4025,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1422 u91 91) u96 96),(R Z2169 u122 122),Z2845⟩,⟨⟨(R u65 Z828 65),Z4126,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1575,Z2368,(R (R Z3312 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3376,Z35,Z35⟩,⟨Z875,Z4149,Z875,Z875⟩,(R u65 Z1673 65),Z2413⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3868,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1045,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2537⟩,⟨⟨Z538,Z3971,Z538,Z538⟩,(R u57 (R u27 Z1229 27) 57),Z2005,(R u62 Z2770 62)⟩,⟨⟨(R u7 Z695 7),Z4051,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1475,Z2253,Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3443,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z905,Z1710,Z2433⟩,⟨⟨(R u65 Z411 65),Z3916,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1097 70),(R Z1851 u116 116),Z2606⟩,⟨⟨Z570,Z3993,Z570,Z570⟩,(R (R Z1294 u58 58) u154 154),Z2054,Z2808⟩,⟨⟨Z739,Z4083,Z739,Z739⟩,(R u62 (R u32 Z1494 32) 62),Z2269,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3519,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z963,Z1745,Z2471⟩,⟨⟨Z451,Z3932,Z451,Z451⟩,(R u71 Z1139 71),(R u6 Z1920 6),Z2700⟩,⟨⟨Z613,(R Z4009 u60 60),Z613,Z613⟩,(R Z1321 u122 122),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2830⟩,⟨⟨(R Z791 u96 96),Z4113,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 (R u27 Z1539 27) 32),(R u62 Z2341 62),Z3246⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3665,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1001 u116 116),Z1783,(R u57 Z2496 57)⟩,⟨⟨(R u27 Z484 27),Z3955,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1176,(R u7 Z1967 7),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z651 6),(R Z4029 u60 60),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,Z2185,Z2850⟩,⟨⟨(R u65 Z835 65),Z4131,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R Z1583 u91 91) u96 96),(R Z2380 u126 126),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3323,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,(R Z4136 u45 45),Z849,Z849⟩,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2389⟩,⟨⟨(R u71 Z310 71),Z3696,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1019,Z1795,(R u57 Z2505 57)⟩,⟨⟨Z504,Z3960,Z504,Z504⟩,Z1193,(R u7 Z1978 7),Z2754⟩,⟨⟨(R u70 Z667 70),Z4037,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1453 u61 61) u157 157),Z2201,Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3385,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,(R Z4155 u60 60),Z884,Z884⟩,(R Z1687 u105 105),Z2419⟩,⟨⟨(R u1 Z373 1),Z3901,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1060 6),Z1830,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z555,Z3978,Z555,Z555⟩,(R u121 Z1249 121),Z2022,Z2785⟩,⟨⟨(R u71 Z714 71),Z4056,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1480 u125 125),Z2258,(R Z2906 u116 116)⟩⟩,⟨⟨⟨Z163,Z3472,Z163,Z163⟩,Z921,Z1724,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z428,(R Z3921 u45 45),Z428,Z428⟩,Z1105,Z1883,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z577,(R Z3998 u45 45),Z577,Z577⟩,Z1300,Z2063,Z2813⟩,⟨⟨(R u32 Z751 32),Z4089,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1512,Z2304,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3546,(R u70 Z275 70),(R u70 Z275 70)⟩,Z979,Z1760,Z2477⟩,⟨⟨Z460,Z3940,Z460,Z460⟩,(R u71 Z1150 71),(R u70 Z1941 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z625,Z4016,Z625,Z625⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),Z2158,Z2837⟩,⟨⟨(R u1 Z804 1),Z4118,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1545 27),(R u62 Z2348 62),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z4141,Z858,Z858⟩,Z1640,Z2401⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3754,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1032,Z1799,(R u121 Z2522 121)⟩,⟨⟨(R Z524 u91 91),Z3964,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1213 u96 96),(R u71 Z1994 71),Z2760⟩,⟨⟨(R u70 Z676 70),Z4041,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,(R Z2218 u105 105),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z88,Z3412,Z88,Z88⟩,⟨Z894,Z4161,Z894,Z894⟩,Z1696,Z2424⟩,⟨⟨(R u1 Z383 1),Z3905,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1073 6),Z1838,Z2586⟩,⟨⟨Z562,Z3982,Z562,Z562⟩,(R u121 Z1261 121),Z2033,(R Z2800 u126 126)⟩,⟨⟨(R u71 Z723 71),(R Z4060 u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2262,(R Z2910 u116 116)⟩⟩,⟨⟨⟨Z189,Z3495,Z189,Z189⟩,Z937,Z1731,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z437,Z3925,Z437,Z437⟩,(R u7 Z1118 7),Z1892,Z2636⟩,⟨⟨Z586,Z4002,Z586,Z586⟩,Z1307,(R u57 Z2078 57),Z2818⟩,⟨⟨Z761,Z4105,Z761,Z761⟩,(R (R Z1531 u96 96) u126 126),(R (R Z2323 u105 105) u125 125),Z3231⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3633,(R u70 Z279 70),(R u70 Z279 70)⟩,Z988,Z1772,Z2484⟩,⟨⟨Z469,Z3944,Z469,Z469⟩,(R u71 Z1156 71),(R u70 Z1949 70),Z2732⟩,⟨⟨(R u6 Z635 6),Z4022,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1416,(R (R Z2166 u105 105) u122 122),Z2841⟩,⟨⟨(R u65 Z821 65),(R Z4123 u45 45),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1550,Z2360,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z4146,Z868,Z868⟩,(R u1 Z1650 1),Z2410⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3825,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1039,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u121 Z2529 121)⟩,⟨⟨Z528,Z3968,Z528,Z528⟩,(R u57 Z1223 57),(R u71 Z2002 71),Z2766⟩,⟨⟨Z686,(R Z4045 u60 60),Z686,Z686⟩,Z1466,Z2250,Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3424,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u27 Z900 27),Z1704,Z2430⟩,⟨⟨(R u65 Z402 65),Z3911,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1091 70),(R Z1848 u116 116),(R Z2592 u122 122)⟩,⟨⟨Z567,Z3988,Z567,Z567⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),Z2045,(R Z2805 u126 126)⟩,⟨⟨(R u71 Z730 71),Z4080,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u62 Z1491 62),Z2266,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3501,(R u6 Z257 6),(R u6 Z257 6)⟩,Z951,Z1742,Z2467⟩,⟨⟨Z446,Z3929,Z446,Z446⟩,(R u7 Z1127 7),Z1905,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z609,Z4006,Z609,Z609⟩,(R Z1318 u122 122),Z2126,Z2823⟩,⟨⟨(R Z786 u96 96),Z4109,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1536 32),(R (R Z2328 u105 105) u125 125),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3651,(R u7 Z287 7),(R u7 Z287 7)⟩,Z998,Z1777,Z2488⟩,⟨⟨Z474,Z3948,Z474,Z474⟩,Z1170,Z1958,Z2742⟩,⟨⟨(R u6 Z647 6),Z4026,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1423 u91 91) u96 96),Z2170,Z2846⟩,⟨⟨(R u65 Z830 65),Z4127,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1576,(R Z2376 u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3378,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,(R Z4150 u60 60),Z876,Z876⟩,(R u65 Z1676 65),Z2414⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3896,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1048,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2541⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3972,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,(R u57 (R u27 Z1231 27) 57),Z2011,(R u62 Z2771 62)⟩,⟨⟨(R u7 Z697 7),Z4052,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1476 u125 125),Z2254,Z2894⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3445,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u27 Z907 27),Z1715,Z2434⟩,⟨⟨(R Z417 u105 105),Z3917,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u70 Z1099 70),Z1852,Z2607⟩,⟨⟨Z571,Z3994,Z571,Z571⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),Z2059,Z2809⟩,⟨⟨(R u32 Z742 32),Z4084,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u62 (R u32 Z1496 32) 62),Z2270,Z3097⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3521,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R (R Z973 u28 28) u52 52) u148 148),Z1746,Z2472⟩,⟨⟨Z453,(R Z3933 u60 60),Z453,Z453⟩,(R u71 Z1142 71),(R u6 Z1924 6),Z2701⟩,⟨⟨Z616,(R Z4010 u60 60),Z616,Z616⟩,(R u27 Z1339 27),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2833⟩,⟨⟨Z792,(R Z4114 u45 45),Z792,Z792⟩,(R u32 (R u27 Z1540 27) 32),Z2342,Z3247⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3668,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1002 u116 116),Z1784,(R u57 Z2497 57)⟩,⟨⟨(R u27 Z490 27),Z3956,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u32 Z1178 32),(R u7 Z1968 7),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z653 6),Z4031,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1442,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2853⟩,⟨⟨(R u65 Z837 65),(R Z4132 u45 45),(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1585 u91 91) u96 96),(R Z2381 u126 126),Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z852,(R (R Z4137 u45 45) u60 60),Z852,Z852⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2390⟩,⟨⟨(R u71 Z311 71),Z3701,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1022,Z1796,(R u57 Z2506 57)⟩,⟨⟨Z507,(R Z3961 u45 45),Z507,Z507⟩,Z1196,(R u71 Z1988 71),(R u62 Z2755 62)⟩,⟨⟨(R u70 Z668 70),Z4038,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1454 u61 61) u157 157),Z2203,Z2858⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3386,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z4157,Z886,Z886⟩,Z1693,Z2420⟩,⟨⟨(R u1 Z376 1),Z3902,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1063 6),Z1832,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z556,Z3979,Z556,Z556⟩,(R u121 Z1251 121),Z2023,Z2786⟩,⟨⟨(R u71 Z717 71),Z4057,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,Z2259,(R Z2907 u116 116)⟩⟩,⟨⟨⟨Z164,Z3473,Z164,Z164⟩,Z925,Z1725,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z431,(R Z3922 u45 45),Z431,Z431⟩,Z1110,Z1884,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z578,Z3999,Z578,Z578⟩,Z1301,(R u57 Z2067 57),Z2814⟩,⟨⟨Z752,Z4102,Z752,Z752⟩,Z1513,Z2306,(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3550,(R u70 Z276 70),(R u70 Z276 70)⟩,Z980,Z1763,Z2481⟩,⟨⟨Z463,Z3941,Z463,Z463⟩,(R u71 Z1152 71),(R u70 Z1944 70),Z2727⟩,⟨⟨(R Z627 u69 69),Z4018,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),Z2161,Z2838⟩,⟨⟨(R u1 Z806 1),Z4119,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u27 Z1546 27),Z2356,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z4142,Z860,Z860⟩,(R u1 Z1644 1),(R Z2404 u45 45)⟩,⟨⟨Z315,Z3756,Z315,Z315⟩,Z1034,Z1800,(R u121 Z2523 121)⟩,⟨⟨(R Z525 u91 91),Z3965,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1214 u96 96),(R u71 Z1997 71),(R u62 Z2761 62)⟩,⟨⟨(R u70 Z677 70),Z4042,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1460,(R (R Z2219 u105 105) u123 123),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3413,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,(R Z4162 u60 60),Z895,Z895⟩,Z1698,Z2425⟩,⟨⟨(R Z391 u137 137),Z3906,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1074 6),Z1840,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z563,Z3983,Z563,Z563⟩,(R Z1263 u91 91),Z2034,(R Z2801 u126 126)⟩,⟨⟨(R u71 Z726 71),Z4062,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2263,(R Z2911 u116 116)⟩⟩,⟨⟨⟨Z190,Z3496,Z190,Z190⟩,(R Z945 u91 91),Z1733,Z2462⟩,⟨⟨Z440,Z3926,Z440,Z440⟩,(R u7 Z1120 7),Z1895,Z2639⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4003,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1309,(R u57 Z2080 57),Z2819⟩,⟨⟨Z769,Z4106,Z769,Z769⟩,(R (R Z1533 u96 96) u126 126),(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3635,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z989,Z1773,Z2485⟩,⟨⟨Z471,Z3945,Z471,Z471⟩,Z1158,(R u70 Z1950 70),Z2736⟩,⟨⟨(R u6 Z638 6),(R Z4023 u45 45),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1417,(R (R Z2167 u105 105) u122 122),Z2843⟩,⟨⟨(R u65 Z824 65),Z4124,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1552 27),Z2362,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3373,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z4147,Z872,Z872⟩,(R u1 Z1656 1),Z2411⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3854,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1041,(R (R Z1821 u44 44) u164 164),(R u121 Z2531 121)⟩,⟨⟨Z529,Z3969,Z529,Z529⟩,(R u57 Z1225 57),(R u71 Z2003 71),(R u62 Z2767 62)⟩,⟨⟨(R u7 Z688 7),Z4047,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1468,Z2251,Z2888⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3425,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z902,Z1705,Z2431⟩,⟨⟨(R u65 Z405 65),Z3912,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1093 70),(R Z1849 u116 116),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z568,Z3991,Z568,Z568⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),Z2049,Z2806⟩,⟨⟨(R u71 Z732 71),(R Z4081 u45 45),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1492 32),Z2267,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3505,(R u6 Z261 6),(R u6 Z261 6)⟩,Z952,Z1743,Z2468⟩,⟨⟨Z448,Z3930,Z448,Z448⟩,(R u7 Z1129 7),(R u6 Z1912 6),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z610,Z4007,Z610,Z610⟩,(R Z1319 u122 122),Z2135,Z2824⟩,⟨⟨(R Z789 u96 96),(R Z4110 u60 60),(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1537 32),Z2329,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3661,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z999 u116 116),Z1778,(R u57 Z2490 57)⟩,⟨⟨(R u27 Z477 27),Z3951,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u32 Z1172 32),(R u7 Z1962 7),Z2745⟩,⟨⟨(R u6 Z648 6),Z4027,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1424 u91 91) u96 96),Z2181,Z2847⟩,⟨⟨(R u65 Z832 65),Z4128,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1581 u91 91) u96 96),(R Z2378 u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3380,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z4152,Z878,Z878⟩,(R u65 Z1679 65),Z2415⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3897,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1051 u69 69),Z1826,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),(R Z3973 u60 60),(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R u57 (R u27 Z1232 27) 57),Z2013,Z2780⟩,⟨⟨(R u7 Z701 7),Z4053,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),Z2255,Z2895⟩⟩,⟨⟨⟨Z141,Z3446,Z141,Z141⟩,Z911,Z1716,Z2435⟩,⟨⟨Z421,Z3918,Z421,Z421⟩,(R u70 Z1100 70),(R (R Z1874 u5 5) u45 45),Z2613⟩,⟨⟨Z574,Z3995,Z574,Z574⟩,Z1296,Z2060,Z2810⟩,⟨⟨(R u32 Z745 32),Z4085,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u62 (R u32 Z1497 32) 62),Z2271,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3522,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R (R Z976 u28 28) u52 52) u148 148),Z1748,Z2473⟩,⟨⟨Z454,(R Z3934 u60 60),Z454,Z454⟩,(R u71 Z1144 71),(R u70 Z1935 70),Z2713⟩,⟨⟨Z618,Z4013,Z618,Z618⟩,(R (R (R u27 Z1343 27) u28 28) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2834⟩,⟨⟨(R u1 Z795 1),Z4115,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 (R u27 Z1541 27) 32),(R u62 Z2343 62),Z3257⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3670,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1003 u116 116),Z1786,(R u57 Z2499 57)⟩,⟨⟨(R u27 Z493 27),Z3957,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u32 Z1181 32),(R u7 Z1973 7),(R Z2751 u125 125)⟩,⟨⟨(R Z656 u142 142),Z4032,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2854⟩,⟨⟨Z840,(R Z4133 u45 45),Z840,Z840⟩,(R u32 Z1595 32),Z2382,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
