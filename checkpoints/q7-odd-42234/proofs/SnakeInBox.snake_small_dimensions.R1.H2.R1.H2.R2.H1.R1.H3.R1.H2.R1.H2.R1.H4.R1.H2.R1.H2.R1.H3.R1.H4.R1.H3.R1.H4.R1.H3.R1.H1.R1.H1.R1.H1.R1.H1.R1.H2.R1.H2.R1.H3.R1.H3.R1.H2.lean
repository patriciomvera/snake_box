import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2464240 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129789599792) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 16644104312) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 46734143692867) (lf 121510733439179)) (node (node (lf 385041) (lf 69826438225983) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 116561655005256) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107668906181) (lf 140202699612367)) (node (node (lf 118207768879251) (lf 3195163) (lf 118207768879251) (lf 118207768879251)) (lf 1080961228892078224) (lf 6375989319) (lf 7382777926)) (node (node (lf 10805813403) (lf 3211631) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 121510599237829) (lf 68726792429613))) (node (node (node (lf 873787397950718084) (lf 9445818464107209818288) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154436131) (lf 14362484822) (lf 3154436131) (lf 3154436131)) (lf 125907840311491) (lf 51133398294557)) (node (node (lf 1187857) (lf 1153061708850118846) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 139652204838996) (lf 11611234469) (lf 11611234469)) (lf 12175328513094859710530) (lf 17248788641)) (node (node (lf 252219172996694024) (lf 3162411) (lf 252219172996694024) (lf 252219172996694024)) (lf 12416508055) (lf 62127843434569) (lf 1117024664621449416)) (node (node (lf 4228112411) (lf 11274616837) (lf 4228112411) (lf 4228112411)) (lf 1135011022429847708) (lf 47834259308566) (lf 132507057823917))) (node (node (node (lf 1237127) (lf 2023639) (lf 1237127) (lf 1237127)) (node (lf 252227970163589128) (lf 102264782405656) (lf 252227970163589128) (lf 252227970163589128)) (lf 5839069255) (lf 139103053766813)) (node (node (lf 3422773267) (lf 3187075) (lf 3422773267) (lf 3422773267)) (node (lf 4228243499) (lf 136354743648356) (lf 4228243499) (lf 4228243499)) (lf 1053962173263995074) (lf 7181459491)) (node (node (lf 50031738724379) (lf 3309887) (lf 50031738724379) (lf 50031738724379)) (lf 1515689) (lf 6107603027) (lf 495454789460115498)) (node (node (lf 8191210140627843104918) (lf 16107044869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17114325151) (lf 119311441764553) (lf 7584211023))) (node (node (node (lf 368645) (lf 68726792364093) (lf 368645) (lf 368645)) (node (lf 58827831894059) (lf 125355600674856) (lf 58827831894059) (lf 58827831894059)) (lf 44535120453641) (lf 69825364418591)) (node (node (lf 117108257235091) (lf 3293453) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 14832738507) (lf 130307766132963)) (node (node (lf 120409073901723) (lf 3211601) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115739) (lf 14698569875) (lf 1941613)) (node (node (lf 3422871587) (lf 12483354682) (lf 3422871587) (lf 3422871587)) (lf 5570601027) (lf 14564270233) (lf 140203907735727)))) (node (node (node (node (lf 548883) (lf 141303419363561) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 17046757502) (lf 125905424130211) (lf 125905424130211)) (lf 55531042021443) (lf 122610245066907)) (node (node (lf 647215) (lf 69826371108926) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 128656283091016) (lf 3288703019) (lf 3288703019)) (lf 8560262142083443769540) (lf 9371950412022486253726)) (node (node (lf 14429642899) (lf 3244321) (lf 14429642899) (lf 14429642899)) (lf 12685090981) (lf 14027448523) (lf 7382548518)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (lf 68723570860077) (lf 990910679573217476) (lf 110016824881924623227781164))) (node (node (node (lf 303109) (lf 811059) (lf 303109) (lf 303109)) (node (lf 11745435815) (lf 15302008932) (lf 11745435815) (lf 11745435815)) (lf 125908377215173) (lf 68725718556701)) (node (node (lf 663569) (lf 141304359002361) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 131955757547606) (lf 12685025453) (lf 12685025453)) (lf 120410416455883) (lf 1153043565163249824)) (node (node (lf 101715631349911) (lf 3178801) (lf 101715631349911) (lf 101715631349911)) (lf 16577454247) (lf 114912858317001) (lf 1117024664621220008)) (node (node (lf 6375858207) (lf 13422362629) (lf 6375858207) (lf 6375858207)) (lf 8523341883) (lf 119311441748119) (lf 139104127590573))) (node (node (node (lf 40134926082057) (lf 136905775456473) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289445) (lf 119856968712216) (lf 128104984289445) (lf 128104984289445)) (lf 98530627489893313900199942) (lf 16980353229)) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 136355146301546) (lf 7449600047) (lf 7449600047)) (lf 5167996997) (lf 15772442819)) (node (node (lf 10404224882845128286226) (lf 3227973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622825) (lf 5839151171) (lf 130307900334283)) (node (node (lf 2214830105) (lf 16912449541) (lf 2214830105) (lf 2214830105)) (lf 4228358177) (lf 16711885015) (lf 8523735147))) (node (node (node (lf 630829) (lf 68726725247036) (lf 630829) (lf 630829)) (node (lf 10994736881380318609451) (lf 138549740404776) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 40136872591368) (lf 14967070935)) (node (node (lf 10537345173) (lf 3244303) (lf 10537345173) (lf 10537345173)) (lf 3288703017) (lf 14832738501) (lf 125909316706469)) (node (node (lf 981886983952629915) (lf 3195229) (lf 981886983952629915) (lf 981886983952629915)) (lf 279256166205636634) (lf 51132995624981) (lf 62129722712109)) (node (node (lf 3615787041520735256611) (lf 14228185172) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 3615931174303144902723) (lf 1794139) (lf 1144046262788374702)))) (node (node (node (node (lf 1335429) (lf 132507057856721) (lf 1335429) (lf 1335429)) (node (lf 11611218085) (lf 11275477032) (lf 11611218085) (lf 11611218085)) (lf 55531042086981) (lf 8191345281055680184474)) (node (node (lf 1695889) (lf 141304358887647) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 139651399532616) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443769480) (lf 14967054545)) (node (node (lf 18143619768341) (lf 3195173) (lf 18143619768341) (lf 18143619768341)) (lf 12617973924) (lf 13893198023) (lf 132506789388457)) (node (node (lf 14832345237) (lf 1089543) (lf 14832345237) (lf 14832345237)) (lf 11658900734477227884572) (lf 990909030104334484) (lf 132507057873069))) (node (node (node (lf 1351813) (lf 2023635) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 16107315312) (lf 26940786663461) (lf 26940786663461)) (lf 8412670170696942895236) (lf 14832853205)) (node (node (lf 1712273) (lf 17249067257) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 125358956118106) (lf 15906349229) (lf 15906349229)) (lf 129207314784459) (lf 1859683)) (node (node (lf 119307280490633) (lf 3195187) (lf 119307280490633) (lf 119307280490633)) (lf 135252279607446) (lf 16174948559) (lf 61030211084331)) (node (node (lf 12819112095) (lf 14362001413) (lf 12819112095) (lf 12819112095)) (lf 69823216705567) (lf 122609976533143) (lf 9298240007368015970476))) (node (node (node (lf 110512261243017) (lf 141303956054201) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 136349643374616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393151171) (lf 9298154428528259072156)) (node (node (lf 945840594210685075) (lf 3350935) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16040468655) (lf 138554572243056) (lf 16040468655) (lf 16040468655)) (lf 6241787981) (lf 59930162520133)) (node (node (lf 87421711769747) (lf 3227975) (lf 87421711769747) (lf 87421711769747)) (lf 16711622809) (lf 14430150867) (lf 131407411962027)) (node (node (lf 10805813401) (lf 1187847) (lf 10805813401) (lf 10805813401)) (lf 34088887451696) (lf 136903762043033) (lf 69826438324271))) (node (node (node (lf 1679505) (lf 141304224522429) (lf 1679505) (lf 1679505)) (node (lf 102815948431523) (lf 117660227125306) (lf 102815948431523) (lf 102815948431523)) (lf 128106595147973) (lf 14967038159)) (node (node (lf 7822122132367603810436) (lf 3195157) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91882494582086001678942224) (lf 1695823) (lf 130307497435301)) (node (node (lf 6241361947) (lf 3277151) (lf 6241361947) (lf 6241361947)) (lf 105016045559979) (lf 46734747664404) (lf 68726792478797)) (node (node (lf 11476983971) (lf 14630838362) (lf 11476983971) (lf 11476983971)) (lf 15235326147) (lf 51133398278171) (lf 1974385)))) (node (node (node (node (lf 1597575) (lf 141303419314353) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 13422960712) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 112713432342723) (lf 999919527894007962)) (node (node (lf 1433759) (lf 140204310388927) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 128657088397396) (lf 7315234853) (lf 7315234853)) (lf 50033081278531) (lf 17248805025)) (node (node (lf 31338296188951) (lf 3211559) (lf 31338296188951) (lf 31338296188951)) (lf 103366442385556) (lf 16040714439) (lf 136905372803273)) (node (node (lf 2214846487) (lf 1089553) (lf 2214846487) (lf 2214846487)) (lf 139100906021037) (lf 52232641470487) (lf 139104127639757))) (node (node (node (lf 188423) (lf 16712130775) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 16912621692) (lf 26940786647049) (lf 26940786647049)) (lf 47833655337027) (lf 121510733455565)) (node (node (lf 3422724115) (lf 17249050865) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 138553095848026) (lf 3288719399) (lf 3288719399)) (lf 129207314768067) (lf 6778806307)) (node (node (lf 7969822186296669536392) (lf 3326259) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8120639529) (lf 16174948553) (lf 495455339820105802)) (node (node (lf 14966579355) (lf 15301640197) (lf 14966579355) (lf 14966579355)) (lf 17114325179) (lf 9076770979996205891734) (lf 69826572574827))) (node (node (node (lf 237585) (lf 1153058410315055288) (lf 237585) (lf 237585)) (node (lf 8560118009301034123400) (lf 109962437656616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 963883583311200390) (lf 52232909938719)) (node (node (lf 46731190542357) (lf 3178765) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 139654889193596) (lf 12819226791) (lf 12819226791)) (lf 7315628109) (lf 59380406698052)) (node (node (lf 120407060603027) (lf 3195211) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399019) (lf 14698602707) (lf 1071986469458690218)) (node (node (lf 2885984291) (lf 10201653272) (lf 2885984291) (lf 2885984291)) (lf 32989107322912) (lf 136903762026697) (lf 140203907735787))) (node (node (node (lf 1679517) (lf 140754468700348) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 131953878499386) (lf 129204361715875) (lf 129204361715875)) (lf 128107668906183) (lf 17114587295)) (node (node (lf 47830836371475) (lf 3211543) (lf 47830836371475) (lf 47830836371475)) (lf 132503030833321) (lf 7449747535) (lf 1062975421309026468)) (node (node (lf 4093878293) (lf 3195245) (lf 4093878293) (lf 4093878293)) (lf 104466222637226) (lf 119311307530437) (lf 62129722662957)) (node (node (lf 1351717) (lf 15704580202) (lf 1351717) (lf 1351717)) (lf 14161633475) (lf 423388398255423514) (lf 62129722499121))))) (node (node (node (node (node (lf 286725) (lf 62129655382064) (lf 286725) (lf 286725)) (node (lf 10773348923201055662084) (lf 16912449543) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 55530236715075) (lf 121510733439131)) (node (node (lf 647185) (lf 8523726942) (lf 647185) (lf 647185)) (node (lf 1053944579064430763) (lf 117661166649416) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119310502109321) (lf 140202699612319)) (node (node (lf 10671562903) (lf 3277083) (lf 10671562903) (lf 10671562903)) (lf 3959840803) (lf 7449731143) (lf 7382777894)) (node (node (lf 10537361557) (lf 3285391) (lf 10537361557) (lf 10537361557)) (lf 4094124077) (lf 121510599237781) (lf 110016382146554406048989228))) (node (node (node (lf 1089541) (lf 9445818464106941382832) (lf 1089541) (lf 1089541)) (node (lf 10846892702916925472774) (lf 14630469649) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 125908377182403) (lf 68725718605901)) (node (node (lf 139273) (lf 1153061708849987774) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 119861129461846) (lf 12684992683) (lf 12684992683)) (lf 12175328519692063703115) (lf 17248755921)) (node (node (lf 252219172996677640) (lf 3195179) (lf 252219172996677640) (lf 252219172996677640)) (lf 16577405095) (lf 62127843418185) (lf 1117024664621449384)) (node (node (lf 6375596059) (lf 11275378728) (lf 6375596059) (lf 6375596059)) (lf 1564735) (lf 51682885550102) (lf 139104396091597))) (node (node (node (lf 1368199) (lf 2039929) (lf 1368199) (lf 1368199)) (node (lf 252227970163572744) (lf 109961363914776) (lf 252227970163572744) (lf 252227970163572744)) (lf 5302181955) (lf 14832804045)) (node (node (lf 3025491222364862709779) (lf 3195139) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7449468971) (lf 138553766936676) (lf 7449468971) (lf 7449468971)) (lf 1053962173398212802) (lf 15772459235)) (node (node (lf 32437673615379) (lf 3350935) (lf 32437673615379) (lf 32437673615379)) (lf 1515673) (lf 5704933443) (lf 131407546245347)) (node (node (lf 1318945) (lf 16107217008) (lf 1318945) (lf 1318945)) (lf 1144019321196232862) (lf 136903762043093) (lf 7584210991))) (node (node (node (lf 630789) (lf 8389492828) (lf 630789) (lf 630789)) (node (lf 58827831861283) (lf 128654135607336) (lf 58827831861283) (lf 58827831861283)) (lf 44535120437257) (lf 12913148743045081579550)) (node (node (lf 10537312403) (lf 3326221) (lf 10537312403) (lf 10537312403)) (lf 3288719401) (lf 15906480331) (lf 128108474425541)) (node (node (lf 120409073868947) (lf 3244369) (lf 120409073868947) (lf 120409073868947)) (lf 34638576050203) (lf 8043744303020015894674) (lf 62129722712165)) (node (node (lf 6644097059) (lf 13422362631) (lf 6644097059) (lf 6644097059)) (lf 6644342851) (lf 16711884953) (lf 140203773485263)))) (node (node (node (node (lf 548899) (lf 132507192074449) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 10200743953) (lf 11611185315) (lf 11611185315)) (lf 46734412161093) (lf 122610245001371)) (node (node (lf 9961593105864873607174) (lf 69826371108926) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 131954818023496) (lf 3020251173) (lf 3020251173)) (lf 7969930299079227113608) (lf 14967087321)) (node (node (lf 14429708439) (lf 3277089) (lf 14429708439) (lf 14429708439)) (lf 12685090965) (lf 14027448519) (lf 60479716769830)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (lf 68723570860061) (lf 8117540287063797563540) (lf 132507057873125))) (node (node (node (lf 565253) (lf 679987) (lf 565253) (lf 565253)) (node (lf 11745419427) (lf 15704342545) (lf 11745419427) (lf 11745419427)) (lf 125908377247941) (lf 12839352759550854397980)) (node (node (lf 1187977) (lf 141304359002353) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 136353804124246) (lf 15906250925) (lf 15906250925)) (lf 129206509478091) (lf 1153043565163184288)) (node (node (lf 119309428007063) (lf 3211569) (lf 119309428007063) (lf 119309428007063)) (lf 104465954029718) (lf 14027448525) (lf 1925227)) (node (node (lf 3468267126628559306774) (lf 13422862408) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 8523341871) (lf 122610110881943) (lf 9298240007368016167116))) (node (node (node (lf 79790579942186610048679940) (lf 136905775456441) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160357) (lf 125354526933016) (lf 128105521160357) (lf 128105521160357)) (lf 113812943986883) (lf 16980353181)) (node (node (lf 10403111059) (lf 3260675) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 138554169589866) (lf 11879702699) (lf 11879702699)) (lf 6241755211) (lf 15772442787)) (node (node (lf 10404368998033204142098) (lf 3342661) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622809) (lf 5839151123) (lf 130307900334251)) (node (node (lf 10625473221738958618640) (lf 16912523388) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228259873) (lf 14564384921) (lf 7449960527))) (node (node (node (lf 9887797121271134814212) (lf 68726725247036) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218878664867) (lf 139649252048936) (lf 96218878664867) (lf 96218878664867)) (lf 43985364631560) (lf 14967070927)) (node (node (lf 117108525703317) (lf 3260687) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672361) (lf 15906480325) (lf 130307766132933)) (node (node (lf 1286173) (lf 3277149) (lf 1286173) (lf 1286173)) (lf 279256166205571098) (lf 51132995510293) (lf 68726792478821)) (node (node (lf 11208532131) (lf 14362001415) (lf 11208532131) (lf 11208532131)) (lf 13356277955) (lf 52233044189267) (lf 1080995317913600174)))) (node (node (node (node (lf 1597573) (lf 141303419347153) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 12482723857) (lf 125905692598437) (lf 125905692598437)) (lf 97926090784102505085681668) (lf 999920078253867162)) (node (node (lf 1302663) (lf 141304358887615) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 117661971955796) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443753096) (lf 17248805081)) (node (node (lf 13745439023113) (lf 3227941) (lf 13745439023113) (lf 13745439023113)) (lf 12617973908) (lf 14966972619) (lf 136904835899593)) (node (node (lf 14832607389) (lf 1106053) (lf 14832607389) (lf 14832607389)) (lf 12685107373) (lf 990910679573102740) (lf 139104127639781))) (node (node (node (lf 1613957) (lf 1859795) (lf 1613957) (lf 1613957)) (node (lf 31338833174565) (lf 16643981329) (lf 31338833174565) (lf 31338833174565)) (lf 8412670172895966150788) (lf 14832853197)) (node (node (lf 1204243) (lf 17249067249) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 128657491050586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416439491) (lf 827491)) (node (node (lf 6789122479188201341064) (lf 3227955) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 135252682260630) (lf 14027432137) (lf 59930565173323)) (node (node (lf 14966595743) (lf 14362386518) (lf 14966595743) (lf 14966595743)) (lf 11732696719070832476190) (lf 9076798002144061571270) (lf 9298240007367613317292))) (node (node (node (lf 6198790635083801870468) (lf 136904835801273) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123428) (lf 138548666662936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 927851487757353094) (lf 1826911)) (node (node (lf 1220629) (lf 3178761) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 139654083887216) (lf 11745452199) (lf 11745452199)) (lf 7315529805) (lf 59930162520101)) (node (node (lf 102815008792731) (lf 3293511) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 14698586323) (lf 131407411765419)) (node (node (lf 725166411895472272) (lf 1105937) (lf 725166411895472272) (lf 725166411895472272)) (lf 34088887451680) (lf 14564368585) (lf 8523735119))) (node (node (node (lf 1286277) (lf 139104127525053) (lf 1286277) (lf 1286277)) (node (lf 129204227498147) (lf 119859250413626) (lf 129204227498147) (lf 129204227498147)) (lf 110514274869385) (lf 17114587351)) (node (node (lf 1237015) (lf 3227925) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 5436465227) (lf 1062977070778040516)) (node (node (lf 2214830101) (lf 3318163) (lf 2214830101) (lf 2214830101)) (lf 105016045559963) (lf 414377900465750036) (lf 68726792478765)) (node (node (lf 15235080355) (lf 15301640199) (lf 15235080355) (lf 15235080355)) (lf 13624729795) (lf 423388948615282762) (lf 62129856946257)))) (node (node (node (node (lf 1335443) (lf 9445818464107210014928) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 14227767313) (lf 1368103) (lf 1368103)) (lf 117111478853827) (lf 1810525)) (node (node (lf 1695903) (lf 140204310257855) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 131955623329876) (lf 7315365933) (lf 7315365933)) (lf 58829979639883) (lf 14832836817)) (node (node (lf 18143619751945) (lf 3227943) (lf 18143619751945) (lf 18143619751945)) (lf 12819308711) (lf 16040845519) (lf 136905372803241)) (node (node (lf 4228128799) (lf 1187973) (lf 4228128799) (lf 4228128799)) (lf 139100906021021) (lf 52232641372183) (lf 139104127639725))) (node (node (node (lf 319495) (lf 2040055) (lf 319495) (lf 319495)) (node (lf 2066251531580122365960) (lf 17046683665) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 4899528771) (lf 139103053766869)) (node (node (lf 1812127763) (lf 17249018097) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 139652607492186) (lf 4228259887) (lf 4228259887)) (lf 981897982156300482) (lf 876643)) (node (node (lf 7969822190145161576584) (lf 3178809) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120639513) (lf 8855378520966094717072) (lf 495455339820105770)) (node (node (lf 12819095703) (lf 15301910628) (lf 12819095703) (lf 12819095703)) (lf 140200551866543) (lf 9076798002144061472918) (lf 62129856929871))) (node (node (node (lf 368657) (lf 1121531562716496056) (lf 368657) (lf 368657)) (node (lf 8560118009301034107016) (lf 116559507521576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1646665) (lf 69825364451407)) (node (node (lf 10182728842672787832836) (lf 3195149) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040452263) (lf 3984911095072614334532) (lf 59380406698020)) (node (node (lf 120409073885339) (lf 3244363) (lf 120409073885339) (lf 120409073885339)) (lf 33539064487979) (lf 14430134467) (lf 1071986469458493610)) (node (node (lf 3422855203) (lf 11274616839) (lf 3422855203) (lf 3422855203)) (lf 1597507) (lf 119311307448473) (lf 132507192090831))) (node (node (node (lf 1679533) (lf 139104060407996) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 136351925076026) (lf 129205167055019) (lf 129205167055019)) (lf 119311039013061) (lf 122610245099727)) (node (node (lf 10256524826167014998022) (lf 3227927) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 797232803100295312) (lf 5302214727) (lf 1062977070777794724)) (node (node (lf 6241361941) (lf 3309933) (lf 6241361941) (lf 6241361941)) (lf 104466222637210) (lf 119311307530389) (lf 68727060930637)) (node (node (lf 55528088969251) (lf 16107044871) (lf 55528088969251) (lf 55528088969251)) (lf 15235375299) (lf 122610379350227) (lf 62129789829200))))) (node (node (node (node (node (lf 548869) (lf 132507192107241) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 16912539772) (lf 95119098552483) (lf 95119098552483)) (lf 46734412128323) (lf 121510733373595)) (node (node (lf 385055) (lf 8523726910) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 119860189937736) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128106595131529) (lf 140202699579599)) (node (node (lf 14429659287) (lf 3178785) (lf 14429659287) (lf 14429659287)) (lf 3959840787) (lf 7449862223) (lf 60479716769830)) (node (node (lf 12684861595) (lf 3309935) (lf 12684861595) (lf 12684861595)) (lf 4094124061) (lf 119311307415701) (lf 110016824881924623630434348))) (node (node (node (lf 73733) (lf 9445818463007429755056) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 14630920282) (lf 96218610196643) (lf 96218610196643)) (lf 117111747322053) (lf 68725718605853)) (node (node (lf 270353) (lf 1153061708313116862) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 125358687682646) (lf 15906218155) (lf 15906218155)) (lf 12175328519692063694914) (lf 1153043565163249872)) (node (node (lf 88520954929301) (lf 3260715) (lf 88520954929301) (lf 88520954929301)) (lf 16577405079) (lf 12396576851988690042896) (lf 1080992018976014504)) (node (node (lf 4228112407) (lf 12482723845) (lf 4228112407) (lf 4228112407)) (lf 4228341807) (lf 423386199232135190) (lf 139104396091565))) (node (node (node (lf 1630343) (lf 141303956300009) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 116558433779736) (lf 128104447402149) (lf 128104447402149)) (lf 5839052867) (lf 16980353237)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (lf 1679437) (lf 15369789635)) (node (node (lf 50031738740763) (lf 3178821) (lf 50031738740763) (lf 50031738740763)) (lf 2039993) (lf 5704933395) (lf 131407546245323)) (node (node (lf 2214846493) (lf 16643981317) (lf 2214846493) (lf 2214846493)) (lf 4228358201) (lf 119311441764505) (lf 69826572574799))) (node (node (node (lf 368669) (lf 8389492796) (lf 368669) (lf 368669)) (node (lf 10994520702001000833058) (lf 131952670539816) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 43985364631620) (lf 12913288357382577569822)) (node (node (lf 117108525670547) (lf 3162383) (lf 117108525670547) (lf 117108525670547)) (lf 62125695688745) (lf 14027432133) (lf 128108474425509)) (node (node (lf 837756402579759250) (lf 3342673) (lf 837756402579759250) (lf 837756402579759250)) (lf 32439015923739) (lf 1744981) (lf 68727060930667)) (node (node (lf 3422904355) (lf 13422878792) (lf 3422904355) (lf 3422904355)) (lf 5033746499) (lf 136903761928345) (lf 140203773485231)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192074417) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 10201735192) (lf 125905692565667) (lf 125905692565667)) (lf 55530505183301) (lf 120410684874907)) (node (node (lf 1302673) (lf 141304358953199) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 136352864600136) (lf 4094009387) (lf 4094009387)) (lf 8560226109437932765320) (lf 14967087313)) (node (node (lf 7895918115861830975622) (lf 3326241) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416491669) (lf 14966989007) (lf 136905372803301)) (node (node (lf 14832378013) (lf 57349) (lf 14832378013) (lf 14832378013)) (lf 8389107757) (lf 990910679573217428) (lf 139104396091627))) (node (node (node (lf 1122437) (lf 6577340466) (lf 1122437) (lf 1122437)) (node (lf 783718705347707014) (lf 15704662122) (lf 783718705347707014) (lf 783718705347707014)) (lf 7822338331541218279556) (lf 12839492372788973043740)) (node (node (lf 1319057) (lf 17249067261) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 138552827412566) (lf 12684992677) (lf 12684992677)) (lf 120410282221763) (lf 1153043564894748832)) (node (node (lf 88520954912905) (lf 3309873) (lf 88520954912905) (lf 88520954912905)) (lf 135252682408102) (lf 14027448521) (lf 61030211084387)) (node (node (lf 10805829787) (lf 14227767301) (lf 10805829787) (lf 10805829787)) (lf 8523341855) (lf 122609976631447) (lf 9298240007368016167084))) (node (node (node (lf 79791760533807327459983364) (lf 141303956185305) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222793) (lf 128653061865496) (lf 101716705222793) (lf 101716705222793)) (lf 118210990497987) (lf 139103053717709)) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 139653681234026) (lf 11879702695) (lf 11879702695)) (lf 7315497035) (lf 1053967672365564066)) (node (node (lf 10404369013426501156891) (lf 3162439) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12416524441) (lf 6107586627) (lf 130307900137643)) (node (node (lf 10805829789) (lf 17046683653) (lf 10805829789) (lf 10805829789)) (lf 4094107697) (lf 136903762043081) (lf 7449960495))) (node (node (node (lf 1286289) (lf 141304224653533) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 109963645616186) (lf 102816082665643) (lf 102816082665643)) (lf 43985364615176) (lf 17114587355)) (node (node (lf 14295441557) (lf 3293455) (lf 14295441557) (lf 14295441557)) (lf 7583703085) (lf 15906611405) (lf 130307766132901)) (node (node (lf 1946378261) (lf 3342685) (lf 1946378261) (lf 1946378261)) (lf 270248416591036442) (lf 50583239802948) (lf 59930565189709)) (node (node (lf 11476967587) (lf 14362402902) (lf 11476967587) (lf 11476967587)) (lf 13624713411) (lf 52233044189259) (lf 1144046262788145326)))) (node (node (node (node (lf 1204359) (lf 141303419347121) (lf 1204359) (lf 1204359)) (node (lf 15369314469) (lf 12483436602) (lf 15369314469) (lf 15369314469)) (lf 97926681079912863791333380) (lf 999920078253801626)) (node (node (lf 1433735) (lf 141304358756543) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 119860995244116) (lf 7315267629) (lf 7315267629)) (lf 1663051) (lf 14967054497)) (node (node (lf 31337759301653) (lf 3309861) (lf 31337759301653) (lf 31337759301653)) (lf 12349374612) (lf 16040714443) (lf 136904835899561)) (node (node (lf 8117414157133615939732) (lf 139269) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685107357) (lf 1761367) (lf 130307900350669))) (node (node (node (lf 1105927) (lf 16510632146) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 16644186232) (lf 22542605918217) (lf 22542605918217)) (lf 8412670172896167501956) (lf 16980353243)) (node (node (lf 1543675923) (lf 141304224751857) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 131956025983066) (lf 1433647) (lf 1433647)) (lf 129206509461699) (lf 7181475939)) (node (node (lf 7969714099905612644488) (lf 3277107) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 132505178579145) (lf 59930565173291)) (node (node (lf 10671579287) (lf 14630469637) (lf 10671579287) (lf 10671579287)) (lf 12819325103) (lf 8191327264458147414166) (lf 1957999))) (node (node (node (lf 7379382255801213173892) (lf 1153058410315186392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560081976655523119240) (lf 139648178307096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 963880284776317062) (lf 52232909938767)) (node (node (lf 46730922074131) (lf 3211529) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 138555109113976) (lf 12819226795) (lf 12819226795)) (lf 6241755205) (lf 55531981545509)) (node (node (lf 120407194837147) (lf 3342663) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 14295916739) (lf 129207851638955)) (node (node (lf 1335331) (lf 1187975) (lf 1335331) (lf 1335331)) (lf 34088887386144) (lf 16711885013) (lf 8523735087))) (node (node (node (lf 1417349) (lf 140754468831452) (lf 1417349) (lf 1417349)) (node (lf 129205167038635) (lf 125356808634426) (lf 129205167038635) (lf 129205167038635)) (lf 128107132035271) (lf 14967038111)) (node (node (lf 47830433718291) (lf 3277077) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849709) (lf 5436465223) (lf 1062977070778040484)) (node (node (lf 4093911069) (lf 3342687) (lf 4093911069) (lf 4093911069)) (lf 103916399583387) (lf 50583239688212) (lf 68727060930661)) (node (node (lf 15235113123) (lf 15301927012) (lf 15235113123) (lf 15235113123)) (lf 14161600707) (lf 423388948615282714) (lf 62129856946225)))) (node (node (node (node (lf 1597587) (lf 9445818464107210014896) (lf 1597587) (lf 1597587)) (node (lf 2751782947) (lf 14228267092) (lf 2751782947) (lf 2751782947)) (lf 125907571876035) (lf 51133398294605)) (node (node (lf 1695919) (lf 140203773386943) (lf 1695919) (lf 1695919)) (node (lf 3984766962290204688420) (lf 136353669906516) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 58829979607107) (lf 17248788697)) (node (node (lf 252219172996694036) (lf 3309863) (lf 252219172996694036) (lf 252219172996694036)) (lf 12819308695) (lf 8781650092566125297862) (lf 132506789159081)) (node (node (lf 6375612447) (lf 10200743941) (lf 6375612447) (lf 6375612447)) (lf 16980091053) (lf 51682885648454) (lf 139104396091621))) (node (node (node (lf 581639) (lf 17114783959) (lf 581639) (lf 581639)) (node (lf 252227970163589156) (lf 17046839422) (lf 252227970163589156) (lf 252227970163589156)) (lf 47834058006599) (lf 121510733455517)) (node (node (lf 3422740499) (lf 1157564759124410608) (lf 3422740499) (lf 3422740499)) (node (lf 7449485359) (lf 128658162139236) (lf 7449485359) (lf 7449485359)) (lf 1053955576194228418) (lf 811075)) (node (node (lf 7969822190145161560200) (lf 3309885) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279021593) (lf 1728595) (lf 495455339819909162)) (node (node (lf 14966579351) (lf 15704342533) (lf 14966579351) (lf 14966579351)) (lf 140200551866527) (lf 9076798001593970114710) (lf 62129856929839))) (node (node (node (lf 630801) (lf 1153058409375531192) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 117659019165736) (lf 1400875) (lf 1400875)) (lf 44535120453701) (lf 69825364451359)) (node (node (lf 10182981046450943836164) (lf 3244301) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16040583343) (lf 14027432139) (lf 55531914428452)) (node (node (lf 102815008776339) (lf 3342667) (lf 102815008776339) (lf 102815008776339)) (lf 33539064487963) (lf 14430134419) (lf 1062978719843958954)) (node (node (lf 6644080675) (lf 11275395112) (lf 6644080675) (lf 6644080675)) (lf 4765294659) (lf 136903762026649) (lf 132507192090799))) (node (node (node (lf 918828892453732484) (lf 1153060608667254972) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 138550948364346) (lf 129205167022243) (lf 129205167022243)) (lf 128107132035269) (lf 140202699612375)) (node (node (lf 10256777031044682629126) (lf 3277079) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1080961229026328720) (lf 6375989323) (lf 7449894983)) (node (node (lf 6241624093) (lf 3342701) (lf 6241624093) (lf 6241624093)) (lf 103366643761306) (lf 121510330785941) (lf 68727060930605)) (node (node (lf 55528357437477) (lf 16107233392) (lf 55528357437477) (lf 55528357437477)) (lf 8338874188302428700867) (lf 122610379350219) (lf 62129789829168))))) (node (node (node (node (node (lf 286739) (lf 141303419363565) (lf 286739) (lf 286739)) (node (lf 11342749859) (lf 17046683655) (lf 11342749859) (lf 11342749859)) (lf 55530505150531) (lf 122610245066955)) (node (node (lf 647199) (lf 8523595838) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 125357748158536) (lf 1417261) (lf 1417261)) (lf 128107668971721) (lf 140202699579551)) (node (node (lf 10671546515) (lf 3211553) (lf 10671546515) (lf 10671546515)) (lf 1378133375235407890) (lf 4058707078566841499718) (lf 6577242150)) (node (node (lf 14832345243) (lf 3252619) (lf 14832345243) (lf 14832345243)) (lf 8389107771) (lf 121510330671253) (lf 110016824868412175078228012))) (node (node (node (lf 172037) (lf 811091) (lf 172037) (lf 172037)) (node (lf 11342766243) (lf 15301640209) (lf 11342766243) (lf 11342766243)) (lf 125907840344261) (lf 68725718556749)) (node (node (lf 401425) (lf 1148553160883421374) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 128657222615126) (lf 11879686309) (lf 11879686309)) (lf 113813212455107) (lf 999920078052524192)) (node (node (lf 119307280507029) (lf 3309867) (lf 119307280507029) (lf 119307280507029)) (lf 12819161239) (lf 12396716465226540220432) (lf 1117020815994978472)) (node (node (lf 6375596055) (lf 12483338298) (lf 6375596055) (lf 6375596055)) (lf 4228341791) (lf 119311441748167) (lf 139104127590605))) (node (node (node (lf 1122313) (lf 141303956299961) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 117657945423896) (lf 128105521160359) (lf 128105521160359)) (lf 5839118407) (lf 14832803997)) (node (node (lf 10403094675) (lf 3227907) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 131957099724906) (lf 7449468967) (lf 7449468967)) (lf 5436448843) (lf 15369789603)) (node (node (lf 50031738707987) (lf 3195205) (lf 50031738707987) (lf 50031738707987)) (lf 12416524441) (lf 6107619411) (lf 131407546245291)) (node (node (lf 2214846489) (lf 16644087928) (lf 2214846489) (lf 2214846489)) (lf 4228358193) (lf 14564384969) (lf 69826572574767))) (node (node (node (lf 630813) (lf 8389361724) (lf 630813) (lf 630813)) (node (lf 10994736874783114616866) (lf 136350717116456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 360328107062231048) (lf 12913288357382309134366)) (node (node (lf 14295408787) (lf 3211535) (lf 14295408787) (lf 14295408787)) (lf 7583703087) (lf 15906513101) (lf 130307497681093)) (node (node (lf 981871590655615122) (lf 3178845) (lf 981871590655615122) (lf 981871590655615122)) (lf 279256166205636650) (lf 51132995625029) (lf 62129722712141)) (node (node (lf 6644129827) (lf 14227767303) (lf 6644129827) (lf 6644129827)) (lf 5570617411) (lf 9150562459341049888920) (lf 1144046262788374734)))) (node (node (node (node (lf 1204357) (lf 141303419347177) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 11274616849) (lf 15369281699) (lf 15369281699)) (lf 55531042054213) (lf 999920078253867210)) (node (node (lf 1433745) (lf 141304358953151) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 138551887888456) (lf 7315234859) (lf 7315234859)) (lf 8560262138234951729288) (lf 17248805085)) (node (node (lf 1253401) (lf 3178789) (lf 1253401) (lf 1253401)) (lf 12684927125) (lf 16040730831) (lf 132506789388489)) (node (node (lf 12684861589) (lf 1105925) (lf 12684861589) (lf 12684861589)) (lf 8389107741) (lf 972894631594852500) (lf 132507057873101))) (node (node (node (lf 1220741) (lf 2023651) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 16107044881) (lf 1384489) (lf 1384489)) (lf 8412634141899923931268) (lf 12839492372788972978204)) (node (node (lf 1450129) (lf 141304358969585) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 139652339056726) (lf 15906218149) (lf 15906218149)) (lf 129206375243971) (lf 1153042465383121056)) (node (node (lf 119307817394325) (lf 3162419) (lf 119307817394325) (lf 119307817394325)) (lf 135252682408086) (lf 132505178595529) (lf 61030211084363)) (node (node (lf 10805829783) (lf 14228168788) (lf 10805829783) (lf 10805829783)) (lf 69823216705583) (lf 135804653068487) (lf 8855504637150434525356))) (node (node (node (lf 79791760605864921497911300) (lf 141303956185273) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521225897) (lf 131951596797976) (lf 128105521225897) (lf 128105521225897)) (lf 118211393167559) (lf 139103053717661)) (node (node (lf 14161240211) (lf 3326211) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 136355548954736) (lf 12819243183) (lf 12819243183)) (lf 5436448837) (lf 1876069)) (node (node (lf 10404369013426366930962) (lf 3211591) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16711622825) (lf 6107586579) (lf 131407411962059)) (node (node (lf 10805829785) (lf 17046741118) (lf 10805829785) (lf 10805829785)) (lf 4094042145) (lf 119311441666201) (lf 69826438324303))) (node (node (node (lf 1417361) (lf 141304224653501) (lf 1417361) (lf 1417361)) (node (lf 129204361732267) (lf 116560715481146) (lf 129204361732267) (lf 129204361732267)) (lf 114912455614661) (lf 14967070879)) (node (node (lf 14295474325) (lf 3326223) (lf 14295474325) (lf 14295474325)) (lf 7583703081) (lf 8707854109071898132676) (lf 128108474179749)) (node (node (lf 4093878299) (lf 3162463) (lf 4093878299) (lf 4093878299)) (lf 279255615845777434) (lf 50583239802900) (lf 59930565189677)) (node (node (lf 15235063971) (lf 14630469639) (lf 15235063971) (lf 15235063971)) (lf 14161584323) (lf 51133398278219) (lf 1144045712696787118)))) (node (node (node (node (lf 1335431) (lf 141303419314385) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 13422362641) (lf 15369347237) (lf 15369347237)) (lf 97926681115943859833552900) (lf 990912328639266970)) (node (node (lf 1695879) (lf 140204310388959) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 125358553464916) (lf 4094009381) (lf 4094009381)) (lf 58829979623499) (lf 17248805073)) (node (node (lf 18143619768329) (lf 3162407) (lf 18143619768329) (lf 18143619768329)) (lf 12617810068) (lf 14966972615) (lf 128108474212521)) (node (node (lf 1302559) (lf 1187845) (lf 1302559) (lf 1302559)) (lf 16980091067) (lf 52232641470535) (lf 130307900350637))) (node (node (node (lf 73735) (lf 17114800375) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 16912449553) (lf 26940786663433) (lf 26940786663433)) (lf 1630279) (lf 14832853149)) (node (node (lf 1812111379) (lf 17249050873) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 136354072559706) (lf 3288719403) (lf 3288719403)) (lf 129207314800843) (lf 6778806339)) (node (node (lf 7969822190145161576596) (lf 3309875) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825541145) (lf 16174948557) (lf 61030076801099)) (node (node (lf 12819095707) (lf 14630821978) (lf 12819095707) (lf 12819095707)) (lf 12819325087) (lf 9076798002144061571222) (lf 7584211051))) (node (node (node (lf 7379454313395251101828) (lf 1153058410315186360) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118005452542083208) (lf 102265856147496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 963883583378350214) (lf 69825364451415)) (node (node (lf 46731190509587) (lf 3227913) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452267) (lf 139654620758136) (lf 16040452267) (lf 16040452267)) (lf 7315497029) (lf 59930162274341)) (node (node (lf 102814874558611) (lf 3162443) (lf 102814874558611) (lf 102814874558611)) (lf 34638710399027) (lf 14295916691) (lf 1071986469458690250)) (node (node (lf 2617548835) (lf 10200743943) (lf 2617548835) (lf 2617548835)) (lf 34088618950688) (lf 14564368537) (lf 110621361578709332567638062))) (node (node (node (lf 1417373) (lf 140754468831420) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 128655343566906) (lf 102816082649251) (lf 102816082649251)) (lf 114912455614601) (lf 17114587343)) (node (node (lf 47830836387863) (lf 3162391) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849705) (lf 6376005711) (lf 1044961022799544484)) (node (node (lf 6241394717) (lf 3178861) (lf 6241394717) (lf 6241394717)) (lf 105015911211163) (lf 121510599237843) (lf 62129722662989)) (node (node (lf 1017906985415508131) (lf 15704342535) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 15235342531) (lf 414381199000682522) (lf 62129856716849)))) (node (node (node (node (lf 1597603) (lf 8892402629997261095088) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 14362001425) (lf 3154452519) (lf 3154452519)) (lf 117111747289283) (lf 68725718605909)) (node (node (lf 927837191354318982) (lf 1153061708850118878) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 138552693194836) (lf 11879686315) (lf 11879686315)) (lf 12175256455500821782594) (lf 17248788689)) (node (node (lf 252215324504653832) (lf 3326247) (lf 252215324504653832) (lf 252215324504653832)) (lf 16577454265) (lf 1712209) (lf 136904835670185)) (node (node (lf 2080595991) (lf 10201636888) (lf 2080595991) (lf 2080595991)) (lf 16980091037) (lf 51682885648406) (lf 132507057823949))) (node (node (node (lf 1122439) (lf 2089207) (lf 1122439) (lf 1122439)) (node (lf 252224121671548936) (lf 92369177608216) (lf 252224121671548936) (lf 252224121671548936)) (lf 5302198343) (lf 139103053766861)) (node (node (lf 5570224147) (lf 3162371) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 131956697071716) (lf 3154468903) (lf 3154468903)) (lf 1053962173398221003) (lf 811043)) (node (node (lf 1269787) (lf 3162431) (lf 1269787) (lf 1269787)) (lf 1405189058262794264) (lf 5839167571) (lf 486447590205374506)) (node (node (lf 14966841503) (lf 15704563818) (lf 14966841503) (lf 14966841503)) (lf 17114325167) (lf 14564384981) (lf 8523751535))) (node (node (node (lf 237573) (lf 2072701) (lf 237573) (lf 237573)) (node (lf 58827831877675) (lf 119858042454056) (lf 58827831877675) (lf 58827831877675)) (lf 40136939708425) (lf 69825364418639)) (node (node (lf 10268876947) (lf 3260685) (lf 10268876947) (lf 10268876947)) (lf 8781505959783715651750) (lf 13758980293) (lf 59380406452260)) (node (node (lf 120407194820755) (lf 3178833) (lf 120407194820755) (lf 120407194820755)) (lf 34638576115755) (lf 14698569923) (lf 1071985919098699946)) (node (node (lf 2886000675) (lf 12482723847) (lf 2886000675) (lf 2886000675)) (lf 5033730115) (lf 16711885001) (lf 140203907735759))) (node (node (node (lf 253969) (lf 2089087) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 139650460008506) (lf 837765199746654370) (lf 837765199746654370)) (lf 114912455598217) (lf 122610245099679)) (node (node (lf 10268893331) (lf 3162395) (lf 10268893331) (lf 10268893331)) (lf 1080961229026295952) (lf 7449731147) (lf 7449665575)) (node (node (lf 3394471143134332141588) (lf 3162479) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 104466155389082) (lf 117112149942421) (lf 68726792429645)) (node (node (lf 10773096719422698307588) (lf 16643981319) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1613893) (lf 122610379350171) (lf 508967238280806448))))))
set_option maxRecDepth 524288 in
private def p2464240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f262208bc78d661c1a5e2c335107600ac01283371342215c38f89a9088211a25e1c6b30f7e1c0a5e0c3b906f5017e08c805f16e30cec5dd48f987462e5202fc9c500be067c000898d01fa23e44628901029226c408c80f316e22ee25dfc2d9013d2ee64208bb896e32eec1aa833713422dc45dec8b113992dc643f8b709777009c0128122977317245dbc34510b12ed627c88829767194c4414bb18ae22d2c29e89b5175f19a42db4bad886e11a25d5c7a500f92ea641c8b36974f1c6442a470b8f921c2a5d2c643174710942c448ff931223fa5d0c71f16cd2dde4c5890096d31dd459f49958f7e220a1b1c59d0a06220a11dc7c5110504665b483630232067c0798b7707960f2411d4967872e0dea11dc3a3027e018c02f899500520094000898d172e08ec4d08341065e20fc4e683a9075626940a4837b11fe24041cb88c1118a27244b388e710ce022c5ab862a973f1f1c4424b9991622e1c4e64b978056009c5cb4b91907600ac013834510b217545cb89ac96ef2e441b18119132e263c5bb89cd077220fc1df83c1134a027c5cf89c9070e21941e8876105c22e644e088b30fbe14c44104b998ec200ac012876517321fe43ba89bd134211b44dc86c31352085438b86f4973f19dc456889f0f6a1f8c4de8b9d8d761c0a5cdc42b00f92e66014802505de08ea5c8c0f3027e04645c88b7713992e5e29f8570972b20ec1a2832e96ef2da409f802b004e221c2cc86570ae226d44d6855316ed2e4e1c3886696f321e443a839d073e2de25c8cb9117252e161a08b84972720fc4cb898f1146228433b8679013e0b6c1994b91907e22cc45689c113922e444d2832f06f60e041e882ef068226825c8c38707a20bbc5c489a0971f107c2c44b8d8f5201f25c5c83d16d92da65b489b106c6046407983a3005200941e5823b134221045c4c341065d2d2e015802716952e1e45d88850f7e27025b8c5c9069220e44c78023169e0cbc114822707862b9c33a85b696d30d8c08c819f01e6017c000898d01fa23e4462890116d2052a5b6c5510b7e19cc2db4b6993622e14420898f00462dc41138b6d15ce209c2a089ad0e0e16fc5b44b85934200a4012823e970726544c68887110a14145b94b6d8056009c2b889ad0aa216fc2db86530ce62db25bcc7a700f90d8e079836316f12dd62a98b74970312e430c4b7996f226845bfc21b16fb0e8c5bdc34106552de64d0821b16e12dde44386530cae26d45bac6310c252dce3ea808a96e3265c0118b6113720d045b58215062a20bc41f8311139a063c5b189c10e222cca5b7c84116d52db644389cc96d70d041984b69886e16e25b3c34f10b52d963e9888496c71efc4424b618d662d7e01580290db92d7633e85bc96b710fc3804b498d661b72492c98712350d8e08c8029004a090c49281c3033e04fc0798997131e017c4ca8001131a0ae41b189a50292240446288e711f2022c2788b57169226d44de8b5b06fe09ec04f866f03812d6e4cb898f076e0ed404f4363857224941b1810f131e265c011822f00a6067c031805f132a00ac0148027004a00044c68b5d0116239447388c1118a257c480814b0a8e0f2c1e782ef06ce2704293882908da15c436e89a9135a26e429c85d316b52d761e583cf06ce20a441588cc924b0d8c08c819f00be00044c680fd11f223ec46288c9120223a40a489b1132a00a4012898d043e022c121892513520f2c087898f132e008c1178053005600a401383cf05de0d9c4e088291056171c29c86dd0ae226e44d68b5b8e1e2d462148492968b1e4c43b49518bb22152466c4470b3a14143804365930e25421b1c19f057e2d141b2836300c2017c4ca800300022634466814b16a226c42a38b570116239c462892304ce2d6635d882c96af151c32a8b55888e16725a8c2bf043603cc0308995000600044c68595108203f447c88fb118a232449188e904ce022c27887cb16a12d4e21b870096a3265c4c78333110a27341e083bf013d2d2e2a08570924b00ac0128b4a919b0afc0308995000626344808903118a233447388f9124a022c5a48266969f20ec1a28330969b22ec42a4b4b88d213d42364b498002263407e8b47888e1aec3e58700968b018402f8003000205241328903130624925a1c4e900f92d0620786dc967f1acc36d4b3d906e22c42f1885896771dec3be806a9673039c2c64b1f89c22c7a59bc5510b8616da59ac2b704c92cce37b86f509d61e8403e4b318dee1bd4275842c964f14645934b2f84fa1d7a596c6b50ec61cea595c5710dba034c0fc831696531ad43b58738964f0b7404f4b25897209f40104b238d6a1d02590c4e3054a01f258fc4e310e92c76363883496371f7c455889e9633034c2b74b17907a0ef434388a6962b058c3094b13886e1472588c63f00f92c3e1cd8af2961b1d643af82b109c601f2585c2d903ed2c264738b0780d6231446d4b058f6e1c0a581c8bf00192c0636484b90eb92bfe36486cb00412bf60068afb80d622fc4c488d895f3022c2928af595ea239257bc92115eb26244af4af38f361e6403e4af1896e1a04307444b889612cc1fe4aef801a022c461898b11cd2bb6473808a95d70fc41f6875695d30d1c09d4ae78ab615740104ae5820a16e2571c20706292b86076858e95bf03b418a4add842a1bda56dc02f018e060c0b2808d00f9) (q (ReplayFast.packedGroup 6 0x47c56fc0490ba62862428c1f906222cac5fb8851146a09545088a2d0702303c56f8a390ed621a256fc1f915be283435a8397142a306c2e98a19062a034c220804908d211ac2678afa981f0e0412a8a1117ee2cac4288a35145a1ad430d8c0f072e285460d8c3703f2135418a80d301da2bec5064c1b8a96301a607cc2514592bee19e81fb03fa27444cb80a10ba628640248403024600340e48afa9657214451a8bf704aa28440fc8a2d00da266c50e853f185a2cac61583150622103c0698381143215bc2f08a0d01e20cf40598c1a965728b412a8a1103fa07ec5fb8a1d185a1ad429f81f913a2265c050809100e201b44cd8343141a303c30d8c31062e2cac0788409003a02cc06480c7001a12f445f88c111b201ac31086171449303e6168c0f0ade102460e4c31945a07e412a8a1103fa07ec5fb86b5143a14fc6168335186228e41cb8a15105a0c141c08343141a186c60d8c3798321b645188c358ec230ce45c8874983707ec0fe89d1132e0284204856b001a22fc46088d900d6072460d4c31943a30b429f86b513a2265c050806d13361dac36c8bf1081228642f08a0d183a15bc314806b11b2230445f800d016603c418b83811845301e182882c97ef288451686b5180e28745fb8a390ed62fc42e38a1890fb22e443e4bf790a209545108c07143a28b435a86cf0b8e28645f88763146222e43938bf6985f1d8443d4c2d8d6a1db420886d898370f6411c8122981f1ad436c85750ada1db4617485184aa28440fd81fd03f228b435a8c0f10a230b451085d10b86283450e86d90ec21dac3b68763147228c460d861b0aea15b4617c543183930b66158a1d145a1ad436c87610ed61d8c51c8a311836160c18a4c2b8a7e15c4614c0d30629214651686b510a2214c36c8bf7816202bc3b0876317ed309e22085a0984b28e4611c76b10c9303e6078c218bbe286260fc345062930764e889970142035406c8afc983722d443a4c198d6a305e3b186d8981b0e8c19948c39316230a584cb090115095651686b504aa28c43db81f9015e02ac6064c158436304e1a08250981f103c48dc5d5143909560fc8c0f04a9232604588e91192246c1114c118e821cec266849e981f28b41a086b5015e02ac128821b0e061f244598a3c84ab07e451686b5016202bc05582550ec220843da8c0d8682302e1288c0984361c0a12aca2d0d6a1b6451686b503f20ffc12a8a19081e287405780ab0682094410d87070882301e2df8a208e0b21042de4255816202bc055871d1046095424687b5043610dc3824c058ec22cfa601c7ef1041300646c806a97ff0e044334bfd910a0e8c1bc4b0391822c0a5fdc4410b392fe63b5886297ef20945184bf58d6a1dac5f84bf38eca218a5f8c40f0db12fbe2de85b70b8e114a5f6c83507f22f84300887497d726244ab4be987da137c2194be78aa6184a5f2c87910ee193c47c4be38ab215443284be1963e12ea5efc4e908592f762e48aa497b713a42194bd98092048a5ebc5590c32183c2de80cb0c820592588c64116212f4e41282d110352ef65cb89ac975b089c1984b8584220c525c1c4290b252de64de876b13712db61a88858966f0d4442b48d184360cc207ec2ef0485000659b89c506762cdc07e80f711a20002477c21b0e11234641f89cd132e009c0128023172e048c4d68b6113722db446889c90c8a2de2468c8ef0386219c432861b11a227043df8b6311060f2c32988010a3e1aaa5b6c9c516c226e40128027107e27340918b83139222e45b689c113422d8c1a0821507520c441cb89a497072734477885f10ca234445e48ef805200941e483cf175a2ef2468c7f116c226e40318061005200943b085991342090c1e5888517061f24477878311a225f22ccc82f00bf085438886f4800303f402f80f3000227340138025172e048c4d681c3170a265c4c783c107720efc4d2809f0cee166444f850f0d56186c3228b9313912d7e35d88c588821c022ccc3a3115a22cc44989c913820e1c432877506d61d843b289b904ba26f43618758800303f45cb89ad01ee03cc5e988e7118a24c40008b850746221c2cc8657105a26d435880038aa620d2000c003000220a41838b5f075226e444388850cae1f244da89bd0aa62f563618834975b22145b087bf0f9226e44e089bd1723085438886c30f161bd25b6c33b0052009412182ef1172270207ec9b1108203cc07e89cd16da26b4339802b004e00945c885710b8e14f45d689a881fb2cdc4e2833b136221040798027004a00044c68123033203f447d88c911d22f4a5dac4f717692f4e5c183a3170b0ccc197821b170925be4c4896e95cf2b9c41a4bad975a16f25d8c9751733022c46888ee972320f45b68bb113592cde0798b3717322e425dbc83b176d2e665ca83a317312f460b18618975f15645d74bcb96c226e259bc9b10b9226c459b8839176d2ef612189a0966f2cdc1d180f317292cde4d885c9177a26c40798b37135a20e45d84bc5868a216a5d8c02b004e2ec259bc9b1107203cc5d58b3697770fac2294bab8ca6221a5b8c79f00f904663e9888280bf046402f8b7113892e1e21486f291f31e8c5d5405f81e623e402f811901e62eec5c389cd11620cd441d833713422d3c5e58856970f046402f8bbb170e2f125e7c7bf179b1acc3804bcb84361c7c38a89a91372) (ReplayFast.packedGroup 6 0x177c50e8a190aee28a460dc40f0ad9255e2208bcc8aef044451a807100da175432885e3143a1a742bb8595011e023430d883b068a215c62480d318be0c541cb86e5106a0f0c62d8b948aef1a74038806d022228d42ea865118d620dc4518a1d0aee0ee450a48e98f261faa439c01b003e158a2bbc61b06aa31246358837113e023c037809101a60d14189831510ae21cc107870d0dca2fb413f875d0fd5044651285470d3a31ac03680710c36044432b86550cb228f42bb8a1d0ca220fc44f88a307460ee4474833506760ce45068a110bc22864624856d01a6103c657831491d328543da89d10142265c624856d07fe255c51486b3081e1044204882d18361c0c50c83030bc2003450688c7183a261c1c188e907a20ae40454957811e02446188a310fd61e4c36188770df20e041e8821512ad30c605880af02de1e7450c870f10492cee516876304aa30c245fc8e9011515de51281110cae28f434e8c6b0c3615dc2e986451472286405880af117e05bc65648bf8e6e22fc480c83f113d22fe5188899192d1cde41f88a282df1ed465388c4822328942a3869d13a202844cb861b022228f42f985f51106221c2ce859f0592140c0d283e50176022c473898b1202236c4ac8737143a191451c8c9f10c6219c518816f16751cde624856d02da13240a484a106c21cdc4164111944a151c0368071022222fc32885d70676283245fc335015a02ac30d8645143a0cec5068c490b3e034c0798132822328942a3869d18d6186c2ce88bf0c8a2874624856d07fe04442f08c668223034c2cf859d086e210c2ca80b1015628342f38111091a20fc44f88a307460f4c1eb838110ee0c5c62f8805049628c44abc2ef142122fe51285470b3e16744e880a1132e186c51c886310ce17cc2fa84cd070205bc14d84fb07ca04fc05d806b11b22f044c48a15117e255c1ae800d094232f6360882c99771c445084ca18772328265cc01d02c6300a65bc751106932864598ca0996b20fc4534cb1907e20d2650c83f196a31ac047808d00de01b4453837906f632c40b38c5d0036328441a4cb18c06058c6588834996b21c41c08c8d147132ce3ba86d89963024404789d513362bfc3f54caf842a28a2654c5d5176d32863a882809927218c3ba8a28991b186c4334c6b991a28e46498a31194231ac30d8091011a01c40368b93142a218c43387610eea1d941c08a29145a1b0c6548caf0eae12ec00e855502ce20d444d837a995f225c44e883518ba0dea654c5530bfa20d444b875699271a3c6468ca11926288430d8a39016202bc65787b50fb2329c5168ca9194a2092657c0b1015e32b6652882099531c044318441195132ae51687d9104132a63b58a190e1e28a2653c7d90d7628b2652c76110c5328e38786b3145132866498c6b012202343188688993f02c4057888310c61ed43b08820993b1dd44314c9b81da04f2649cc93146219cc6468a39147a194c30d80b1015e220c43187b50ec21a3c4104c99870e285264bc8630eea1d945148c9597aa28b2649c67318f9324605680ab020a323e1a5813a991b19146354c8b8f6e1aec3804b2f8d962cba644c3810ec221da626c4371899321e1d187fd0f6a2282642c0ad01560cd419d8a0d020a171409d4c7198de20d2635cc6b0ce631c2641c5d116d932061bd8a1498ff1ed44414c7d947a194c4ca4c7b8ec21b6263cc5f3105a220c24a86b10e6e1ed463bc757145931ce3df8a3098e331ac3348a25143a31c430d8a3d0ca631ca63ac0d30ae531ce2a085f5110e04fc1d188870752259c50a4c7198d601c403686690ca131be00d801d0d9931b629f8bfa97ef02c4055809113aa01c44cd8bf698d72874510853f0ca6186c05880ab0d1616742b6843707fe31a62458c6788822862632c3a3110d318e177824098c314fc2cf4c5f81a60c4a62ec08d00da033c0b34c5b811a2754066810c98b302c405787d90f1a208262bc2ef0ff9246e12a8a2d0d6a177c48d4c558ed61b6a629c61b0c3e2894628c66d0d55246e50c8b411235313e29f856c989b1ed43804c378f72220a2c1ca2d04aa160c50685d7143a1ad42f08b411431160e12a8583186d312e1a78856989314fc2b74c478a7e20b2622c63510f1310e3e4888298831ebc43d4583945a1dac3b18a39146222e42c14c03897a18622c1c5830ec228b43b58a390ec628c462080b1015e02440478c02988322ac43b4583821e034c51686b5016202bc036899b18721d843b58763147228c41cb8a15187e28f44558c3b1042186c2c187b5143a03c42b780c9018a1c0429f8541086e28845128b5d907a2d7261fc0b1015e0ea444287b5187b22e44104c3b915621d261cc255186f28b4618c6b50db5303e366883497ef10cc22c848c96571f243804adf868a0c42460c4410e0d21463e4870284ab28b412a8a1117ee2cac4288adf068628341c0833503f607f435a8c2314720e5c50a8c1b1182303a615c54717f5230635a89d1132e02840e485d3143201244604c0f87a60f641d183a905de08c451e8a31107e22ac4508afb8f6a1c0a56fc85115be0d0c5064adf83f20c5c5fb82551422214419a8b2b03f607f451686b513a2265c05080d315f603d456f81230392174c50c88c1981e003445f88c111b201ac3b68c25881a1b62607c403087211a256fc25514222b7c5954afb866a))) (q (q (ReplayFast.packedGroup 6 0x251a68ec1f91a3934c60f883789a5f1b0c363828106f134b615083789a571ed44534d2985a60dfa693c5330d4d2bd657a808a9a4b09f41bc4d23906216d2690c83910b5347e20e86f29a3b086c1284d1b8ab220d268cc71510ad345e3ba87fc9a2b2f5454c4d138d762a62688c5471529343e21386f29a1b03cc1954b7186fe0de40c28b0c8f5b1e845b847ab8f5601ec3d64d0b819e31c24a6c9891299342603c80770f5d341e2a9863b10f22f9c682c60f0562061458f807c9a0711042d14d018cc2221a67fc3b7164d33f616b828099f7193c326807c99f31924325807c99ef13d42ce4cf5837e0f0a679c3150622063c0784cf1870e29da598cb3100661bda677c6b317e133b610486f4977f010c5df4ceb8fc20eec4504c4b8e36312a674c2f70fc2208a673c7e119cb0efc4504ce3805e00cc2c74ba7907217345d34ce18b92215266fc5590c2533761dc88a099b71a1c66cc3c11145335e309861507f212f266ac1850c2d23964c488e499a70fb425e4cd1805e063c47c4ccf805e00cc2c8497f931225fa666c08b01f623ac4c188fc99970d1c3914cc987720cca663c1f9167d32de4548cb6990b0d846424cc597f228b2642c1110c623212661c2ef1005330650a8cbf8c362e4a634c0b1015610dc6344ca78d6632ca186c30d0ded321651c88d918d602c4056861b143a14fc64286ad0bc6177c5068a190882329c5188cbf0e021af435f856d0ade218c205877d183932fe3da87bf147a32de41b889e994f14fc60d8a29016202bc386882510461d843c587b5145a1aec2b6856f10d21cec416840b080207941468c1c990b23642ca80b101562754048861b0d3a22c445d8a31190a286464987130926124420e8458990b28f451887bf11b214fc22085a10e122214079821b074620ec1994bd78bb232fa57fc99b13aa042457f4b2585de0f5a46cca2106c228e446c8bd70c36218c3b0884102221564635869d0b6e16cc0848b93142a10dc4208559194228f44cd89d5190a1c043e48a2d15fe1d5c592875899431ac441a4c85811e266c4ea8091190a1fba46cc84117ae28f451c88d9146204442ac80b1015e023c048861b10c6219c3b0838110421fbc3da888507462e4c50a8cb706f12f5e46c8a3102221564635808d012201c441e8ca11156316445188e70f6a329c380843707722f5c41a83fb0979328651c883d02222364518855918d602c4056809100e218c44598a1d0d5a239c2e387b5194e1f6450c8a2d17ea28a438084370b7a300c41a86c51336275458e8020980700740658c0291b3044431888d8992f085437c4c958eaa0dfa46cc1110c6a287446c8a390b8e286408885590c362fcc5168bef14521b0c640c84110692fbe359877517e12366088855918d6266c4ea861b06c228e442085b702122fcc6428a2c90db0e8c44243618c6a044663580b1015a01b4038861b144a044446c86510d5a22e45f7887110da28c451e83611901236632288d8990b2bfc41a4c79816202ac4ea80910922124c20d845896e7210451048e98f9228b246ccc6b0162044405686ad144a28e44748a290c3623645108c9d146222cc51e886310ce1d841c0836096a31efc38048d998d604444748a291472186c05880ad0d5a28944e880a1132e327451888b3147a218c43387810efe0e041c7806b11b2262463c88e5110a221c282865d16e523a60888c6b016202b430d88e914721ab4650811111d201b403886511472325c635861b192a186c6358841146a21fc2a880b1015a1ab451c89d5012216cc2db80f3117a321466084530e1e2d42660c55107ee0fac226858f1432034c0768a0d10c6047c3b0804919761bca64ac551016202b435688bb107228c45f98c94992f31ac0588111015a23a43568a390c36325c650ca3d194232be5c98a14992f23a430d8caf192d32fe3898b50995f0e044338a38992f2884512865718d602c408880ad11d2325c3564cad8dca20d264bc87f011e0234037806d012201c4443888307460ea43da8a1506f20dec0b38c5d0036007414084bb0d861d5c41a878b107622f2474c11118d602c40568c9711d228c264fc3ff0ad90d8632b854706c1325e0888c6b016202b45f78c9710da21c40888a2518d6186c51e8645143a15041b08657190328843df888518f30e8c046806d07522854420837b02ce317406585b686c331e42fa8887027e0e8c1b08c80992f04446358c6696a302c40558b5098cf02c405686ac987f10dc2ce4c3185de20025f7c8ad0d592e1e41e85b295cf1c3c5c348e991721ab22bbc5510b6504465128c6b016202bc03689d5012201c430d869d022228842df85c70b9628743288a190a82306c5148577186220f445188e90f3a20942b6856f07fe034c57388330d8a1b945f7831d062923a634e861b0b7e28742e38a190a82306c5148c31011e0244474883d0b7e287404780910ada0ffc57386c30fd530c60478091147a1fb43ce8877072e30fc50a4bed875222122bbcc6b0aee239e41e889e8aef28342a0861b0ade036450c856d08160ffc4208a3d18d6266c4ea80910aee20cc36286c717de0424010457793a202844cb80910aee28b457387610f3a28c43dc8c370ffa221432d81a90576236e04588e713160bb446d806a95cf266c4ea86f9041e2b9a2bbc79317da1d5a088ca250c36151c0888a350baa) (ReplayFast.packedGroup 6 0x20b2202c543080a15b270bc8411bc5385620786de9c272afc3dc8abc9c23103c2ba4e0f84362142706c6cb1c1709cc3ac4e09803200540214e0780920902702c73b099a1d02701c0b7029538064918aec9bff1b0c3cb86f89bfb01242364d078d6a1db439d4d0590f221d4682861299ab18ec43c88750562154c6678d0719aa1e4c3d3807d030a063c30b85911bf7144c6694cd58c7621e443a82b10aa6333c6838cd5031e01f458f8617018e362a66ac2b10aa618ec667858d0b221764275842f00fa0fb466a4df98fa222126fbc3ff0ae1320e41c8c829beb1efc5f64df383da1be26f8c5430a8a2c0a6f7c7c91109153e2a788c69bdb1e146f5c06b12f92b964208ae49bd3170c41c88549bcf1d8c6f2c7b718ad378e08285b69bc310dc42085769bbf15344164ddd843e08745774ddb83f21bd26ecc2ef07a1375e082832e97c31e4c5f08cfb10e92f863d486c310ee0ab415186f90eb21d74211851517c1375641d88549ba71f245534dd18f922aca6e7c6bb157937363e48abc9b970ec41d78b089b9320ec5b6429d83fa0e0c174825f0539371e41d85dd16d937160a38afc9b8723cc46e4a25944a006400a801712d1370620a800d129536fe47b80fa9b7b20dc4514db79b6e052214ec76f053936ee3b789ca9b7310442b6495b918e256a6dbcb7715d936d62a3859e9b6709bc3ad4db18d0a1a1c00c4daf8a1a145c2484dad84fa2dc26d5caa715521edc39d4da98372059a6d3c33d0092090a6d2c7ad00fa368e21586f89b430b5c16d81f69b3f09f46a987589b3b354c3ab4d9b813a144c3af89d504fd366628b851307f9365e02280410b71365628b845890a31aec4284d938752221a6c4cd891b232b343b58ac49b1f2b345698d8d8f6e1ce26c5c1b902c936265668d831589361e2c18a289b0b1acc3b586d89b071ad436c4a0194022b1c3b58abe9b0302643f64d7f806200bc18a4d7d8d9620d26bdc809101e1d5a6bcc5550d9220d26bbc1bd021935d6212848a9413106c2454a05906a07bc18840578156015a500c7650eea2af24fec6c90d9600824fcc58f032216224fac557106927c6084832e93db01e40b249e98eae27543d949e5862a0c4c156821893c312e41fe49dd8bb22766389885a93ab1d5c152875e93a72bac361842b09761d5a4e5c1fd167d26de4588d3c8043270c01049a3936627724cfc9af13b1266e4e589d49327271c4e9498f939e263a4c5c9bf131526264d58988930f267c4c349839376260a4bcc9a312f125ce4d3897292d326dc4b4409f9336027a4acc99b12b1254e4cc8952807f00b401f4035932200d24a1c0231285015e016805680a700b40294055805a0152026c0a30099012e051804a809f028c027404d806e0132025c0370095013e01b804e813f264c04f40198032027a00bc017013d005600a809e804327f401049dd93da00824ecc9e900412756502802093a72804010498f941200824c5c9f9004126264f28020930f2764010498393ea00824bcc9dd004125ce4f0802092d327c4010495993aa00824a9c9d30041025604a80208127024c0104045808a0082021c043004100fe01f8020806b00d40104943931e008204bc097004101060208020860f250c183406b928601aa006c943001924364a1890c923f250c48f408b92e6022a49fc97312a5237e4c188de919f260c46748cb9306232a475c98711d5231e4c388c69227261c48948fb930e23ea479c98711e5235e4c388d6925f262c4974939931625e249bc98b12d124d64c589589247262c491491193162442478c98b11e123b64c488ec9267262449f49219312248248bc989122d23de4c488f6860f24e41834931926a0c1a497c931060d23b6497830691d724cc18348e3926e0c1a045c8ed0115237e475808a80d7238c03548dd91ba01aa467c8df00d50036467800c9197232c00648c7918e003269ec8391a79300e2b08c029973158465c4d738f6e2d7a385c6bb0e1533fe0228cfe85e3029c17841cb814a072a06ec02701b90806014820083ff00a40ff42038052080a07dc03901f5088e01d8222889300f4224441580561052209c02b0825105e01584168a4b02a4292404d804a0132025c0250095149e0548526809f009402740db804e036a648c5d119212eee0228bba98b322ac62c4bdf80662f7a5edc03317b51166022845888ab011422a4457808a115a229c04508a510c6019843080af00fc02b453b816214ea078c02f01e10bee05782fa85ff02bc17f4301815e0c020e9c0ad03a5014e01f805280ab00fc02a4b3585122cd2593c045164d0436020810c885b00cc21642fd815e0bf2116c043045910ce0198432885f00cc2174435806610d210cc0310431334e26f8cd297d300cc5f44d718e2a216a6b7c20704220a026b6c4b70c1d35ae25b87569ad301442484d67896e14726b2c6530d4d358e2e385b29ac3014409e4d5f8cae2a526aec8371141356e20e83fc9ab3109c37d4d5783720dea6aac5471525354e3c7879100f9354657988769a9f09d41bc48e591ca022a6a6c2a50501352e41e867311453526235846d07ba105a470c06b12e623826a3c6571a8b151c2ce4d438ec21be26a0c76510c934fe1ff84649a7b172442c4d3b886e16ca69cc7bf153534de3598a969187230c0064949930e252269ac38106f134ce4b089479316)) (q (ReplayFast.packedGroup 6 0xc527f7c91904453fb616282b907a13fae18283a706d139863618e609fd31acc36c4fe789ea149a7f2c02f00623d0a7f1cf95062d3f863ba8fdc9fbf100457e4fdd881e2fc441385709fb719dc44f4fd9805e00c47ebc397062d3f56305875a9fa726644c880230e0e1c0c2818aed160e10445a486d903f61364713856c9fa3187c4334dc39b86036a7e7c83d10693f362a0861f0add3f2e37f859c9f930a441e84e598b8a39627e3c27b06fd3f1628087009f870b4c3ac4fc184f60eec1bf4fbf8faa222a7dec28106f93eee459889e9f73197c21e859c9ccf26644c88023189e1b7c73386dc9f6f00cc01785bf0aa2162a716c669175e16f42e384371c5a26aa7dac99913223ece4438b6517613ec64618f109f5f18c42c84fad85ae0dfa435c77510d532361c08c8c9f571f3c4724fa989aa218a7d3c0b702913e9620684d108c93e8e019802d0a72171c2494fa18aa61642671c55119c53e7e31388629f3b13fc7cdc3df093d3e66418889e9f2f1a0c3074f95870221927c9c33504a13e463df80209f1f004c008800f0c3618d44b48f8d8a8215ba7c5c7c50cbe22227c4c04913553e1e1eb817507a13e16456889e9f0713dc67b4f81899e13446274f7f9ef60f4c7bec17702e631227bdc17d02f2312211dc65f04753de633688a29eef0e1c4324f75960e069c5764f7384f61d627b8c54710593dbe431882d0da215b27b6c86513353dae33b8b1a9ed3194c6304f678c8a16427b2c7e10fbe027a7b1cdf1121e07fa7b0c34b10b53d7e177823c9ebb0d243924f5b8f7e1ff27acc6ab109a1a9a7abc7f904853d561648b089ea71c1c07b8ddc9ea31dd40104f4f9e2600827a6c41108122bf27a5c5130c2d3d2622985bc8d2b074c34a81b111453b462df8ed09e8f1e5c3ca807c9e8b03b41894f4387020c5a7a0c3f50a16116279fc445088e2bba79ec39d073e01f25a1c87710ea0e741cf8b429e770e8c1bd4f398a72124279bc3eb08b13cd61bd82a306fd3cce0d686a69e630afc0ef82649e5f0dec1be82d51a993cb610a86f49dff1ac44198eff0db13cae1c781c907b13b2e4328863071e0e342688eca9dd7191443a887905623bac03e84e71e531a9435781b303a53bae0c5818f1dd53c9e1a2883b169e0cb406283b702193c961dc83789e4708543cb879506220c540c7807c9e431e044324f138d661efc78987009e3f20ec78dc34506593c5601e8f1a9e271efc44185011e2a00f44428f1303521acc3ba8e890ff623944af86d90a02133c2924f1d91c224540ff4f1b960e3c4278cc5511e2f16fc2c44f158f7e1acc3ba87fb08ba1b62789c2c517853c462808f0f83522bb2786c549087216825cdc58d0b1e064c5cd4b058d762c12785c4251d353c2632986a49e0f005c00c80409e0b196c08c4f018a8e3c02396c72d0f053c0e2dc85178a2e2eea780c65717f53bfe1ff85889c7f02a40518e3e9dfb196c4414efb8cae2a9277cc54116b13bde2a085f49deb22e443c4ef38c8a18c455c428b83b20a2c1334ef18eea1fea777c6290c4e372a776c2e707a13bae45b86450b26163435786a910621434272885508fa14ea774c5090a753b9e23883eb085d3b962a986310b192ec65d886629dc7257c2924ee18cea19c47044e8981523a2276fc0ad016223643554edd875e2e7a5c6c7a717193b6e2078c189db306243574ed78816119276ac6c30f2600c401986f898cf319c05680b118d61aba769c6451da315442c64ecf807a00e42d04ecd8f722212765c5251d9301ac4b24ec791be2bb44b886630a822c1c762c40b1d8718742b64ec18ba618c42a98e3c9d7f1c04413859c9d7b0e2c4334ebb87123ae63be88649d6f0af416382409d6b1dcc4324eb3860a0da2758c5591bc53abe35f821d0e053ab62c48eab87da3aa626f842e9d4f20bc7054ea588821192751c8d711b93a861d283a715dd3a7e2a0856c9d3b10e47464e9b8aa217042c44e998b8a163239ac5530c7616320f3c1e70e693a5e2f289d89d2b14fc61f4e938dea1be4389842c9d231c6442d4e8f8852163a746c5490b393a2e175877d0ff93a2605388009d0f1e045834e858ba23482741c53f0b39323e08285d1191d3a062208aac96a71ac45a94e7f9b16185a73ecb49158539ee2ec8e3c9cdb39b43074e798f161bca73bc2a30eb139d62b088349ce7148c3b387fa9ce31f245654e6f809211a2736c1b90c2d39ae24a87569cd308ac1964e678d721adc26c8afc9ccb1e4c43d4e6387e614442294e618f261be272fc38910ca0a3c1b34e5d87620ebc5764e5b83fa1e0459f4e598aa2163a72bc10510820cba05dc19f0176052a72ac44108d5394e41d88349ca30b1415d82409c9f06940cd81209c9b18ac467896a9c97005c4bc4e49802e264a05fc5a30b3a02fc07d4e47816a152c2cf4e458f922b2239ac73504cd390e01380250002047a720c4290df538fe2368a169c7b10a42c44e3b8a9602ec2cf4e39884616221b1c65f06c538de281859c9c6b197c08c440591ca10145764e3388222c22718c0d9024538be43c88770f522c426f1c8411bc538b620784689bc7173c6f14e2b81b20354202cc01080a230a714c6b90d6e230a713c5430a8a230a712c1f104fd388e2ac88390ba2378a64fc61b193d388629f8aae9c3f1acc5a04e1d8146029c1214e1b857a0b1c11e4e1987c6) (ReplayFast.packedGroup 6 0x38b42a380130022003c4bc86b3119a26644c88023043e377447280d501ea257c6248fcd20361684292861b1336273c37f8c311876270a716c0f71c593a1e0a283a7035538ce06a80d9047e08f40898e331c5b19646304ce3868635fa04fcd7f013e26bc1a18ccf80e626cc29f8075137617a40098011001e25e43598ff9130e23346678e2d0e061ed474380f701ea3d9467181fb167e08fc11e876102260b841778e331892270c314901f104222e44cd4f658f6a1f543e189cf138620fc3368fba9d0f01d44dd8ff90026004400789790bd2261c7168ec900e626cc35987030f6a333c29f88cd18c2194c7438e6703923f4c3ea87c3139e270c41f8fba9d930ba40fe823c9ccf01cc4d980751376004c008800f12f23fe44cc89910046047409080d901aa38cc1eb823d059207ec79f4e3380ea26ec4cc899100460ba417182391c66399a743c1c703523f941e94e2d999e01cc4d9853f00ea26ec0098011001e25e435988cd1ff2087c10e8ce318c238b40e381a9024208dc1eb4e2d843e0874671853f00ea26ec4cc899100462bb479f893701aa31242b889ab023a104411a81c90c5e3a1c59f4ce393322644011902c999f01cc4d9853f00ea26ec0098011001e25e435988cd1332264401185a1178e1c0407b80f5043e3774576840907d224d436c84cd0e5e128a016c075006600b481449ab80ea26ec29f857108121acc4cc89910046047c09180f701ea07246ee823f048207f41718fd288bf11042078e6e813f18c46674073806600bc0098011001e117c2ac80731f5e267a039c0751376004c008800f08be15644208ed5130e25e40398baf1c5a171c7c4407380ea26ec0098011001e35fc7fc845f0ab23d944e7866910823b546718fd913363c4c4e1898712f21acc4cc8073004603cc18e832102163ed40e9809f1356103c5a0804917e237f414c811f0efe406406c8ec8813f210403a89bb0d66004c008800f0b8e3e8c29c85b30d5a10dc22788191656027c16f827b13153ed67fd8559108201d400980111f6a1f6c6074fb580ea004c008809f0fba303a7b2c45f19c621040098011001e25e41dc867d1ff6228c45387b51eca008403a89bb0026004400788ad13363d9e3ba8c5699c7117c2f48595002600440078d7f1ff2269c1a189871ece338c4e74f679fca0ea45f683d30faa071c7da4ce3802600440078d7f12f2117c1a1898700ea26ec67189af0ab22104039867d1ece171c4d580491c5a0c7408588a302ca3e3e34e86129ecf1564420807513761acc33e8b870b6e10dc18e8d2b0e01117e7f280130022003c4bc89691f6e269c7b3876100ea26ec6bf8ff90686117c4c387790f020a5414c89c31336090c67183d907a226bc08d83a91f1e30ec4e7445f80260044007897912d23edc22f89a71ece01d44dd8d7f1ff226644c88033005a008c1a28343130e2d240fd8ce3135e15042b8856d01b2035426c8b0718022c0c80889890b8e408421b90298916123c29c8722a04301d44dd86b3133226445e383e9043e08c424c8aed074e0f42808c0492021117e4d38f6700ea26ec3598ff90026004400786d720420c0c10e882d0a82117c8145021934e01d44dd86b31afe004c008800f0686261c810899f19c716fc6714f6780ea26ec3598b3f13961b640fd8fe500ea26ec0098011001e35fc1a189870d6600cc0178865133640844cf85511ecd408603a89bb133226440118541082210244168305118e2374310814102ff072406c817e9f6f003c009801112d225e47db83a3077240844e784f100ea26ec4cc899100260044011800f1fb2266c44388850cba1f5457688e520661e043bf8c01206f0e3c81ac62510cd40ce03a89bb0d662664011886513961b64431838f09aa2c1a7dbc00f00e63fec0b3800f002600444b48fd913360dec1c088670c36187c7db899e9ff72104008809902163fea818c65d110d40be0858332a053267c8148988a05b03dc815c0f51e7d3f0e7e1822ca05317046714fc385b63f0a813c61f0ad9406e2a3901a88bf2f1c22f823ea04b0b8440f502388061adc36e5021876e0ed404f501f80ea26ec28f85391356103c752501d886e2f1a80dc6570b3d40665da8526a02f0eac78a50158ad220b405c81db11d9404e469804aa02310ec234500f91622162806c6b30e05402e1d68b08a013195c44350079156228a802c8b710e9400e30790018a361d5a7ffc7e30d02229a7fec19b033a221a7f9c2cf05f93db6453880911453b5608285cb175d307e0e986ac95f30b6411649c7916e215203ac075138e00bc0188c1e937f086c1994075802600440078ff312f23fe44218033005e00c403a802105de3b543b086f90df61ac43618729137e116c3db876710021c0438184f5043e3d0c4cc899107b20f440cd8af89dab004c008800f1fe625e403a802105de3f943fe87b713163b547b64075802600440078033005e00c403a86f90ec21e747f1899a80eb1b0c4df88330d62004c008800f1fe626644c88033005e008c0188317070201d44e787c9110a220c5958bed075a0eac280897311ca3f644cd886510ce1dcc3b8861b1802164431489ae80eb20bc7fe807500e60ee41df83c107423dac04f4ffd916620bc00888a111463d943f081bd1ff708b41994ff9866a35fa7fbc61b10c53fd63db87fc9fe700bc0188ff18682)))) (q (q (q (ReplayFast.packedGroup 6 0x2864839848a934f210c8378a391c6a21fc45e86b30b2a274405880ad014202344cb80910d4e194c344888711060e8c1d683ab0f6a1f2446f88e5145a23f44d38a190882340c38380bf1ea603cc10d8b7b1421269e2ca80b1015602444d38f3789223cdc24949a78d66165436789d1016202ac0508997012201c438e880f14220ce472d907120e6122c1ff8aeb0dba1b64219877f0aa6163460080d301da28344d38f2aa0e711641fb83f30ead41c635981fb043a1b745e383ff18d141be35980b1015622e45188bc3179e10dc2208c6914320ffc24886dd03ae1b3c4e880b1015a02841b088b90d4e28c439186530f7e2f0c5e7822f111238ac22383ab119141b63ca84210eae14641fe506b9076312a834c39706f1419e3b187389d532bac75445638ac60cc2832c19117be418e00e80f0a0c309f43ae5059862a0c440c79058a0bf0c4482ec393072a01f282dc6c7062a0c4437a86f7031e13ac82cc2b100f92c2e3658745055e2c2c5b8505784f60de416e8758a0ab0aec5cf505390c6219c3bd838b180141461bd837f03260a8c03e4f539d7e16742d187d3104e15242a58f52a09f0d3c1a88052a0971544825504d8d8e1be2825c5c30b11153e276819300f915362a6854ea09306040b3504783020592822c5f31dee221c27f81a1016e05b416488df117e2bb448188c71c520524821c3031059410681f864b19f223e41cc88769b6f17e42f981a102e236da81fc87910ea0e6c47c503d95e60e7c43c503b8a72174c3524c258efe309281cc6311da140ce4428b651ffa0af4576502d805600a436f502b933a282c470502980d625f43c14f4b8aa63d2c5f35021819a35da4c3ca0d002e006400a8986a03f20c41968331037604327a0c4931e82123a7fdc8a31aee0cca7fcc48117bd3f9618a80c919e531464568c509fb335e44ac4e8d87ba3a325a1c83f1af9003e0078b429e7b003c79e4ee1801e3b82783c00f1e0d2e360078b8c9e8f003c7a34d51801e3542791c00f1e452e6e0078b9a9dd7003c7754d05801e3412717c00f1c5d38260078e089b4b003c6d24be1801e2f826cfc00f1b3d36b60078dac812b003c04a4d9d801e3672049c00f012501060078040812f003c04b4043801e010a6cbc00f1b2d0116007804499f7003c67d47ad801e1eb267cc00f19f12dc60078b709aa7003c6a94cf3801e33ca5f2c00f17c923e600788f89623003c5884b21801e2c82599c00f166501f6007807c961b003c5864af3801e2bca587c00f161d314605880ad18a13f4e275842e9f7710bc2c84fb78d6a20b27dac3ff1fd13ec626f84ba9f5f0aa417e4fa3830a05927c4c2a104fd3d961d18b629e1f195c44147a58f4a21da764c18702cd399e27b8f0e96df2dbc00789590f3633e4007895915e60e7c5fec8ad10f12dbe3c68021131e1efc007898f0ec21e3401080430082315c5fe897916de268a719c00f008601045a74d4d86260c5c1a7821897fb003c4ac8bed12e60e5c5fe87930f362bcc6a688892012194c4b4815b06fa1d3458886149a9b003c1cb804300820e8c4b3818306560c5c1a0821897fb003c04a8d4d17f938ae33083ad111135fe456887499c720a405c8883110a1c0438183dd03c20b147d84ccf90c6219c441888502f20a6c2b684d711c225ec3c18f6f035220a405c83570e021c0c28081e1058a022c47149cf919a11144e1c4a307d126ee2d085010b3d264659f89cb132126ce10f8e1b0e0526be07b859f033a04724d5c1c30d55269e11882390e0e1c0c091811f057a066481540338db607f40fd8033100608e4091811f02ee03d457e4033934e05dc08e812301ea08e446387fd12c600ca4d3c06b11ba2594463852501ea13d42d0499983fa26460fd8afc90ab195c4ca40118e3200422b1caf9065d027e085832e80eb0d2438d885c80e7195c6c9403389f21492018c8ab114100be0248dfd1fce11a2016c1b50219008e0da81668027195c61b40118bbe2152007cd7f068235fc1a280330a7a01cc4d980130022003c6718987004616745fd84370059008e0098011001e00cc03989b3005e00c408783170702027c0e381c9004610dc220802d931200b42e989af199e158a011c0330a7a01d44dd80130022003c4bc86b300e626cc46688311ff226644c88023178e168410d821f01e603d457683331bba0e8c1e882e904622c1c2038b48813f00cc0178031062e0e0403a89bb106214f403989b31ff20f4c1d1809f178e168410d823581e60cca04fc0751376004c008800f1ff200cc0178031062e0e041e981a907b214f44bc86b300e626cc46684370882166c4c48121005a08dc2e987031cce26ba019c0130022003c04f8969046a267c0098011001e00cc0178031062e16441c0861b0c8a219c4cd423580ea26ec03989b30a8e004c008800f12f21acc7fc89991322008c6718987138607f40fd88cd1c5a08d45e38703088a26ac6248fcd0c4218744cd8b0718023f645768b03134e0b241618fe5060a0d9a4d5c9991322008c06a8f3f05c60b24120811b07ad08d603a89bb03f607f44cc89910046087c11a8aed11ca26ac06c8e2b0c3a2c1a4e1c0751376004c008800f12f22d242048411167e1d843598b4119c6261c03989b30a8e3fe44cc89910046233471689c30e063b247198e1b18922bb43108b06938701cc4d980751376) (ReplayFast.packedGroup 6 0x28b43db8701086e1b8436386c512b21d2c51c8833105e21d46558a110e2e28642208a21021216e434985bc996f071c1e94cab8e9628e4370887b07021ac43a18a350d8628b43db870304361c0436386c512b202cc41789d10142265c757821f05de0ce41ec83d103360e8c79f833302122882635c99514791d2e65586c70d8a25643a58c6b022201c404886c319723302655c74b11b2361c50e861b0a7e28a4038856d211a15bc0698cb700de219c43183810dae0c5c65582189b0f1d2c662c6310221246e0b1837c8e971d2c05680b112361a9a65bc6c70d963314514491b8e9620cc047808d012201c448d86c30d8a1b1c25e89590c1e28946c38a2120fe28346e18a1d01c232dc2c84dc38a8e1b14363895901661b0c51680a1132e187c2b78c4f1fa2218c26b8f7b0ee6370a83fc08d011e0244419874b00e2246c36186c5097a183c5128d8714421b1c4ac907f143a32dc0738590996f1b0c51686b1085228642208d730e0228c43da8cb69b0f0234047809110661d2c038891b0d861b1425e860f144a1b1c4ac8d87141a41fc2df8a1ca0ff150430f86c3145a1ac405880af0ade034c2b68fd110c62fcc26b838105361d8451883170dca085440f8a110f6a3abc38083dd1839361e419882f0b9e04047a44c938c46218a48dc91b0d921b2c4ac883300e2324c6c3859120f7174c8404d878d921b2c4ac8a2919261d2c42f808f011a01bc036809100e22874846907b0432361a83dcc930e96217c047808d00de01b40488cab03f2361e18b83810742361c7e88a249b0f20cc58a4cab8d6202c405780ab16d21b6c5a08a310ec2286438e848d189a207a649c74b1066023c046809101a6031c0738613143a3f34512491b94521ac4516825518a91d2e48d8a3d192632ac5148653016202bc7898a311106221c08c87b50f9228b43a58cbb8d2620823a5c3a30d62274405089970ec21d2c43188650db21b6c1c0817d052e13541bc8dcb142932ae51e86531976220a649ccab1462324c50c8743146a246c51e89a71442194c419882f0d62024444187b5196e162450e8cbb1452422c5f84cbb8d8623a265bc0b1015e01c484086e30dce207a655c91b18f9324e6498a2d0e8628d448d8a3d134e28843298833011e02340488669144a32ac71e8a290ed63bfa655ca2d143a1cbe2a0861f10c617cc397888299271d0c51a891b147a269c5108653105e02c4055808f00e21b0c36586c9145225647898a311926423424584930b621c741168c64992720cc59c491b90be246c655907b1236217c6558c9314321d8443190870ba62872655c06f00e21ec436187b2992722cc329808f011a02443368d8720e9246e48d8653011e0234048907e923732dc4198a191236421c50e85d30b11246e65b8c931462246c50c870f145222cc6558862992720cc65d8589143a324c843c08f011a024430f866d144932ee329808f011a024465d8a1920ff19cc510866d1b0f30ac5124c9397e628b43618c929977023c0468091197628a43618a2d0cda174c5128a1d0c3e2fca65dc08f011a02443ba88630cda174c65d8a24996f19cc1f883ff10661ac40388cb7145242342178d871462246c240858d0db21dac8448a2ca0f722cc6334d8787fe1ac46594cb794420ffc329808f011a02443368a250a8e2fec50c8429204e2872610c1631429246e05880af103e22444124743a10e30843a18a290d8601c404886c5097a421c6428833011e02342ea85c9143a288429f891b0882167434988b10c1e41ec51e4bf78c3e218a3a1d0870baa32dc51886cf210e02c40558071143a42343a18a190b9a1c645fb47438e86421c426891b990a02c405685c90d5628843298c6c8e8732dc5189087016202bc48d8d870e8622ec4124d87816202bc45d8822996f1b3c8438c85106601c483f9081196e28742c88d87211f039c36586c912b132de65b8a390eea41fc50c86b117e12fde5fb83f7091941fe2ef9086996f1fc43679087190a01bc038908f10ea1ebc3a19095147a32dc329907ea12b3214847887921270e5c848cdf51429422636580e712b1421e63390872111422e3b58a2d0d961b244ac84532115421e8438a2918ce423e45b88b114723c4c51e508d87e210ca845c1090b71421e6339087211322ec51850878d8628b46338c85016202b435388b10ca630dc51e508582c6185a841ca311e2628a2655c0b1015e1d843b58caaa1030fc4217507f8baa177c83a8a1d18da286283ec3f11fa541ee32b8a24a0f317246335075944219cc76f4d658eca28b265dc61f1439232e465893098cb31941994c79816202b46b249a7816202ac83a89a71976286463c8a1d0a7e167421b84910e1e41de4ca8a309977274405880af0142265c2208bfb0b463afc413854b0a921ed43df87c90fa6221c3838a31145a06943c58ddd1976207a63cc59518f21c3c2148a3118d21efc75f5075811a023c0488657144a02b432980b10d4e18c450e853f0c6a28e430d865f0cc2274405089970ada0ffc634856f10c6219c0bc84d705362c1c57687d50e120b1444249a7934e28a2839c3471421269e4d38c66a0e301bc038887b17ce0e5c56d506f8c1e2892667c0ed0b19269e421906f1472269c789859513a202c405580a1132e024430d811110c618c43b0876b143a28b429f856f0ada333c1ff840f0f6a)) (q (ReplayFast.packedGroup 6 0x2447e88ec6a1171d840198865147141c63b08a21006628e4123808f011a0244431861f1d8f2894655c559190131e62ae80f1062d2cee5068335067a284410a831095b70e341e8425589ee14143fd403384aa22e4456803318f228a21b0c7b917d900ce12a88b9146222dc51a88ad147a02b41b080b118d6194c35380331442172c50685c7143216fc50e833b13a202844cb8adb20e20e041cb8a1507523b745b283d307a206740e482ed1d8d2b6e3b08cee806702b41b080b104aa22b445c8c6b0ca61a9c51e8a31048e023c046806f012201c432b8a2518f228a459d8033143a2f9c2e985530c1e12e42178cab0b221d84437874d15b641a441a831f198e0c42019c255115a22e451e8a310066424c838403384aa22b445c8c7914521acc0198255115a22e463c8a290ec221bc36d907f83f20c4236ac24700da0c4c41a856101e100ce12a88ad117231e45148761167e095445b8a35015a0d8405888ad117231ac32986a7146231e4514876110de41fc2f08a0d0676116c29f89d10142265c0fc90890ae215bc20884090daa00cc1a08a10a113034c18b507f99de2862643c4b90c1d095605880ad06c21aac12a8879147a194c1cb8d93142909561b0825510f1316664383d098a30bbc1ec4255a0fe41d4046808f01220d846288a250a8e1d8405880ad0d56194c63389d10142265c12a8a290f3a1e4c5188a2d0d761edc2ce8bfb1432174c2f08a1d141a0e5c50a882d0e760c1418187fd1c5a0adc79f4255a0ea0234047809106c231445128547016202b4355865318ce09542e98c5884ab41d4046808f01220d846288a250a8e02c405686ab0ca6319c12a85e118b32fec50c42558d6642243679075011a023c048836118a228942a380b1015a1aac339907f0ec2194c63382470156179c36c8b3f0b3a0ffc0fc8255086e316441f848d0e4620d41a08fe4a113319c2ea8a1d0b92288429f85df016202b41b086ab0ca628645fd8a20a0ff0d8443a507186c221ea7ddc6b903fd32ae056836101621a9c03885d30aa641c47dd4c79947a28c463c8a2d0f7232ac3b0886f20f728b44428bed07462854837c3791eeb097476fc6bb0e7532ae51687b906c221ec5f68397142931e651e909106c230be1cb8e6495ff02c405686a70cd2269c510474b872e30ba2c1c27d12b1091e6558a290b06287463c8aff048e1d2c51c83610d62171c50c8bf10ec221d46bf8ede98f32bfc123874b147231e463386731dbf22e46354cc1862a03146794c798e9628e41b080b1015a1a9a61ac7b714612bfe3298247195628a42c18a1d106620bc3588091186a28645a08aff18730fdc2294aff8b7a16cc57f8254986b091c3a58a3906c2171c63c4247995628a42c18a1d0d6227440508997144214fc466824714322d045f8840f08822fec14c8c4f0ae21c0438385a11f4a05ec1638f74848f02443a18cab1452160c50e8a210a7e01c4846874b14720d8441980b10156023c046848d0916091c079859f0ca630d45188b3b0d9630e43648959144a032c3094c398b06287429f859f0ca61d2c51c8361016202b480d8a3d115a1aaa61accab14521d2c51c8361117221d43b0878d18711d0e1fb8458848f32ac5148743146a20bc05680ab048e0cd4198832f03e62be438e8a3116761b244ac833b1dbe2832123ccab1452160c50e8a210e9628e41b086b10142265c1238cc10ec221ec1c0907b1efe0f4414a906f189e1b7426c825511ba01ac395891312fa1e1461a82ef0e06075c0ff506f99821d2c51c83610ec221ec1c08583143a28841cb8a1520f60f4414a8f7f0d6214fc603906ea0f720bc606506f8b0628746558a29081210443a58a3906c21d8443d8397142a288429f86b113a202844cb88dd2086231a76fc0df0265370e14a83d0998332ac514882f0d621b6459f8333195628a412a86cb0d92256405981f90b0628742048411144227440508997074633045088f7f1331330605780ab1825091e3588cab1452160c50e853f119a20bc047821b03e61c0c116871d048a091c518832f16761f0c1d186c912b20c542c18a1d1efe14fc4e880a1132e034c624857109aa037c1888a0d070226bc46d83d0986b1d843fa887b07020f422c1c74b14720d84419858307e233042c690891869361e1998247065d30d6516858307fe361c2c183ff195628a43a58a3906c21ac461a86d89b0f32ac5148c19146133060388cab20f6160e6558a2910661d2c51c83610b121644847858299731e346194cab81221b0c3628a2d0e9628e405880ab1b0e186c6558cc1146232e451084591ae6286424686e71b8621d265cc6c30e9628e42ca8cb919823b7a65cc5951b0e186c3708cb91dbf3b7c5184c6b98d628c26c3c74b14721b0c6558cc11462361c76fc8d914421b1c36289590d8628b43a58a39106620bc0488edf115a28f461b865318f2171c0848f489dbf3b7c83a8c7c9b871d0c51a807101221b0c36284bd145a1d2c51c8833011e02344568a3d186e269c32986570d3a41ba6c3c6c50122165422c874b14721b0c6558cc1146228b405880ab1ae6286424683ff0852313c50e4cc1816202bc04780910f3a207c41288ab0fdd32ae3618a2d0e9628e435880b1015e1b846558a310e1e286465c88d908821c0459587b5147a22ac4104cb98e9630cc51c4cab8e9628e41b086b10d86) (ReplayFast.packedGroup 6 0x1b5451e80331472023c04680910cda421c5128ef71fa204fc1c08bc1195d1b560368c67167614fc5068595006628e42b289d1016202bc05680a1132e1b54518872f0d56194c44388830f6a0b2441088230ec22c942f38ca30e3a1c3c5088a29105a0d8c36d8e5b10c630842cf81fb1dde022c07a88e2964b2cec50685df0e1a1c6c50c8a2908be2842397c56500da319c59d8595190a179c36a8a310a7e00cc51c861b13a202c405780a1132e15bc2b688630ec220944108ca30f6a338c41646d5806628e459d806d0a7e283405880ad0142265c6108eb9132a194c355861b10c6219c3bd838f160e1cba08ac1f106fd04462af883480db00cc51c8115146a22c451e88bb146220ec046808f0122044430f8a25167616542b287bf1e261fb45148b2514220bbc1a287fd1472091c037806d0ec21d9451687590daa20d41d0837118b60cba592c0af01560d2410a871504b50456506833b02291ffe5cc814f92ea199208acb3b006628e4421808d011e0244088861f144a189c314861b0a7e16542b280b1015a02844cb814f10522c944dd836316a203cc51e88b30cda28c43538eb90bce01ac46e894b1d8e1ffc1e883a302291ffe5a888611f061ffa763c45b05de28447ab88650eea3b1a7abc3c7079e20fc1e98387142a0d047aac3b9065d2c9659d803314722834421808d011e0244088861f144a189c314861b0a7e16542b280b1015a02844cb8f55116619b451886a70bce116c75c8b0711aa3d5c07b81c70b3e04840d48b25009d3ae61c68eb89eaf02340478091144a19b40198a3913a202844b08aed0a4a0b9c400883f0f6a0b244538c9987a20ee464c4f559676283429f8a3d18421cbc2b288431676165451e89a70bce116c506853f006628e461088bd029e0444313862913a202c405780a1132e251c583838d10ca422c14a878107a228a41d5870f117e207c3da8ec7905214fc4e889970e021c0c22281e11c6f10544638e11817215c2610c0f70cc2167a477c77d10ca0a4c3fe414f967614fc0a789bb01e60d8c51e88b3107e28c45a884470b3a13dc6188a1111de2daa5a8c5051c6d053e59d8033147214fc41688430222189c31480a1132e053c51e88bd16a20e345838c1d110e19843974b158ac22c5260ec9d101420eac1d68aec96a315944218b3b0b2a269c2f38ca3006628e450681110c4e18a429f824713a202c405780a1132e2194845881f0f6a221471583ab117e2bb4583878114523cb43798a1107fe3abc35e857101aa231a0a7c0331472023404780910222187c5128565048e01bc03688b3107e28c40a78a1507420e1c4328775145220d42b0855f01e225640d5c20f062d053e59d8595022202340478091006628e430f8a250cda22cc41f83b9114e1fac41f8247106a15842af8c5b12b20ccc13e8d3106fe0e04306908b0eb904562ca8247107e229c3da870304360ccc62d88348223044459d853f141a00cc51c80a1132e045451888b3147a15bc06a80d90ada219c4318b9309ae0a6c4678b071206053c0d5872f93a2028471a8aed03c70eac3ea8884835703dc3308ffd075a06aa07ec049066e03f208acb3b0a7e28340198a39048e02844cb856f0ada219c43180d907fe135c14d87610eea01ac514894b0df207e410a8a1103c628f439784410092168423581151ead1cbe20a83e307ba2d420f1c8b1146a0cdc1778da70486105408983dd0b41044659d853f141a00cc51c80a1132e044451e88b3116228c451a8c9d067628a42b780d501b215b47e88863172638b426b829b0ec201ac46781e31296240c20a814907be17da088cb3b0cae14fc0888a2913a202844cb8c20822300cc51c8b3b015a17a408880b10b2a0244046887f0d121a9c32b853f0aca091c60e85e7117a1c3c3978a2d0ada1e2c635c3ff0de5307645d9076967702c40568a2111b22cec51a85c920f21a9c45888bb0ca631aa59dca0d167628a4510803314722744050808f011a265c0488c1d0ca619cc3348a3d144a187c2a08c218ade15b444184092089307684788d9144200cc51c80b1015a023c04680910d4e171c50c840f1d8e28f47aa877f0f0230745a08c21144a187c74f4c21806628e451080ad11b202c435385c71432103c3bf8781183a1dac516877513a202844cb85590c26183c09f84b91fc238442b8862910c220ac2a1854511ba231c0ea81d912b20db46104fe1806628e4050899701b201ac4708965122a40646fe81ff03aa076c4ac882d02c615a46574c1d904e1adc35c8c1d0ae13d562078bf11fba219443186df0d6e1ae4313829718393b1e0198a39116628c43ba8fe117e2219443186b70d720e343138c1c9677283446c8a21006628e44e880b1015a0284047808d132e024459d85c70d4e194c3398669147a289430f85410ade03642b68fd110c63bdc2f98883110e13247aa4b3b967628622c1c4b90b052cee5068ec716760234047809120e228848498a250ab221041238834a12700cc51c81e38a82187c123856f0ada3f4443183ff0816100414d86f9183a07e410a8a11009208fc0f1909183c220b2847c8d9144200cc51c89d1016202b4050808f011a265c0488c670d5641d42e386530cd228f450c8a250c3e15042b780d90ada3f444318ef70be6220c443840b1eab0a6c0d084ff1ea93b1e1c08a21006628e4123808f011a))) (q (q (ReplayFast.packedGroup 6 0x21d2019c033147201b450e80af00de28640388a35116222ec5eb9083147901c60368a1d00de28642e98c53015a02c4353808f0122023451e8aff0d12154471e8a290ca601c421b85b10b5e2f1c10d8c6480e302bc0508a3100da28740378a190ba6314c05680b10d4e023c048808d147a2bfc34485511c7a28a40198a39048e02ac038848b141212441ff84bb1946203c40486d90ed631da050c06d143a01bc50c85d318a602b405886a7011e02440468a3d15fe1a242a88e3d145200cc7898a38811f02b462980b100da28740378a190ba61a9c329808f011a0244634866d144a151c61f80af116628c40568c53016201b450e806f1432174c353866d112200cc12380ab012201c42458a0907fe10a425d8a2913d23064516406f806628e42c18a15070e028451e908b00de2192050c9d1146a23a40198a390b0628541c3806d143a02844cb83a9141a25645104a0d80da28742c18a1518a602c405685bf0d4e274e3298d92934f05dc1e9406f806628e44d38583015e314c0368a1d048e02c405688b314621d943ba8a2d145201bc35389d30df227d41078fd893a7091c2bc883480df02bc0368a1d048e023c0378091112219b43ac89d31be609fa4e8c583142a02bc4588a3d075202b462980b100da28742ea8b24934f269c41d8a34934f2dcc47480331472160c50a883f147a0ea41c3806d143a02844cb8959934e175c1e98865141a07245c9900907a2136414a8e4c8b07160c51e8c7d015e160c51e88b314620ee40198a3900da28742a985570aaa256462e837b06fe0e0413e8d6510c923a60368a1d015a02ac19a833b141a175c64d4583815a314c058806d143a160c51a85d50d4e194c47488828b0723a4629806d143a02c40568583144216fc5d986a68b0702bc43f8033108622f43f88a3911d2314c0368a1d13a20284047808d0122269c2eb8693141a0cec44188851c56197c32b83a3075630744728a25126e24a42a9860f1d8e30d42c1886709b218ac0328f2b02f605dc5ec82f08b0702844cb8381071e0e341bc8b070ee2160c5164c3580da287462980af0d263b1c2a9860f006628e444283a310ca0e0483d858306f123a66398a2d015e23a451e88b3186923a64748c738f6a01b450e8cc5048e31cc5b9883498e731cc3da80af117628d40368a1d116628f44d38693198a314c047808d01223c04512860f1d8e12e475289589d8f058c5f34ea5888200cc51c806d048e02844cb809100e209f4597875909761d84845878b0bd2218c1c7838d14523e947264c7380da28743da8cc518e631f451e4c6980da287451085bf18d1331604880710aa6155c2aa84bb165e256263ec2471961319e00d8164815f31f45188033147202c40568c530d5633143368a3d00da28742f48c670b7e28842e98a190ca602bc050899711061ed4410876110c621941c7838d1c9a134426a8ea498fb02c40568c530d5633143368c7c998b01b450e8c670b7e2884046808f012228942a380b1015a314c35585d3143232663298bfa98a701b46628a1c91b3221c0b7c1a50b3d01b60198a3900da23642e585e11442286429f8a11190a05ba508c38f0c52219a0b7c06d11b2172c510853f02de28f45088c5313a202841b181e311c9314e03688d90bc228642e58a2102de28f46298a35142200cc51c810f0142265c469890512be30040e5838d19220ce4025844110ca11ac3be901899230e34432829507b13216313840b0ad923660b78a3d18a628d40198a3900da023c0468091134e236457f8a250c3e15041a180ad01562c6409e4c5382de28f40368247016202b4055808d012232142f186a706a204f406f883b18a60e8c1d48a1519220cb434488350c12157c1bf81f112b128460b78a3d075a314c51a8a11110d314e056806d0bc605bc51e8c8501622c965d586a6942305bc51e806d011e023404886610cba288446c8a250b962bfa46dc2e711b505be0b78033147201b462988b1146a22cc51880ad164a186c05890870d4e178450c861f0a7e21fc4e8899708822fec2d081a719321c0450886bf0d7a15c423280b509ee00340a74a11888214fc2d080f317de28445144c9993a202845a887c30ffd28461ff883f1d8e2844177833919323bbe1a1832e99330e8c64c4ec7907e0d1c7aa8247142a0e1c4328ce38ec2325a592c06d18a6313c29f8b24995f036c0e5819d1c8d314e51085cb18d12c9603683ff164a314c634c0b1015a288446c8c5b8ce61a9a629c0ad015631a462485a101a603cc09a4b2582de22cc518806d006628e44e880ad015602844cb85cb0bc2288450c8441081610042ce85a10ade03cc0d380b501a604cc59288cd0e0e37748394b2593a202844cb86bf10ce3ae45818f7b180105be0368033147202b40558c6720ea178c2f0853f1432314c0b7856d07fe103c514856f01a611042d080f30266091c65286d58de61be4125872882df1b54629806d18ce178450c9075006628e40b78b2498a700cc51c80b1015a314a592c0af016220843b0853f19de28a4376856f10d21cbe0698f4282df01b463385e1143205bc83a46d5a0ea01b463385e1143202c4057816f104501b60198a3900da1b5451e872f0ca602c405686ab0c362c9259dcf6f08292c9641f8b248e5f1b5451e806d006628e405880ad107e1cbc355861b164b228c1dc8cae8e5f) (ReplayFast.packedGroup 6 0x27ac4d88c2310ca219c55387610f021dfc312875918021ed444288830352196c4484d358aa236ac69a8aad0aa6155c41883b906f20dfc1cd8da9115a228a69acdab0aa2155c2aa89a30aa634d4554877510ca0e047924d359fb61f7c3f08f21002e21941de8d349fb720c44198fdb154e1d643c78b2f0976144c4598f989fb7308c1c0837d06f206dc1dd88b31fb6005a6d5c5510aae15544d1883104ba09dc13e8aa70d6a43f45579101155a1dac39d87b51b5622cc450889f077a19dc00b4dab954e1dac35a8daaa203154487e8aaf0aae15544d1827d154e09c412e8cfb207e2aa48808b2ca07f22ac81f51018aa243f455785510aae15544d1827d154e0ee43da8831114222ac87fc7b7155143f62a885570aaa268c13e8aa70f9215442ab8555134609f455386b504ba2cb439d8aa90ed62ab4820c8b9208143ee19a85510aae15544d1883121f60cc480f80ed21da3f8a87dc2271fc70ce452e402d8aa2155c2aa89a304fa15ec41888331fc6175c806888504360e8c1bf802d06653f8e35987b50f7e1d6455487610f1a2ab436d81f91fc543e622086571509370e14d8dc29f930a5c7e450f782ce01f40db839921eb09c41bc50f38fb61f7400a4b0b96161b24365897896171d5c3ae82d70fb6392a019c0331615153e019854ea09f00cc82750518066414282cc03320b1417e019905ea07b00cc81e50418066410281fc033207d416e019905a801f00cc0074f3d80663cf2770c0331dc13c1e0198f06971b00cc5c64f4780663d1a6a8c0331aa13c8e0198f22973700cc5cd4eeb80663baa682c0331a0938be0198e2e99ab00cc66a4da5806636925f0c03317c1367e0198d9e9b5b00cc6d64d9d8066367200bc033002d00560198014803300cc00c4db1806636c267dc03319f51eb601987ac99ff00cc67f4cf9806633e25b8c03316e1354e0198d5299a300cc6684be580662f9247cc03311f12c460198b10964300cc5904b3380662cca029c03300a501560198054964f00cc593407d806601f2586c03316192bce0198af2961f00cc5874ec986fa0de40db8ec8a1e32ae48048ad8a1df00cc31e863900f943b62aa8557062a081c02050eb83163d1262ac6b518a943a62a8883d171619cc2df81090216229c2d9851920c2432416b837f21cf06140b350e59166352a871c6c50d8e264a870c0331e7a21dc86fc2af062d392601980191c91437645090db9eaa0cca86cc033042a3cb437b84eb20b1435e4178831216d2e9e45d8ba6a0bb00cc82e50d5855a064c1d050d385620abc18c50d1895a183a725c0330032392a867c515219b156430c8a190c1e432e0c39066a1930eec1bc82d7114d355e0df8d56a18f16342c885d3085d431601986430c8e01f25b7c033002a00645b750c38eba1d5c16b827ea18300cc00b8015003225ca85fc7570eb61b2c85ec2d504fd42ee019863f0c823cf46a850b9806640f443a50b7806610a471e86f30dee27e427682af00f942d628883f3097542ce00f84b5050142c601984b100fa18dc0aa8612a15f042419950ad803a0432855c6a90d56171c29d5067836a419a409c6a910261a9a854c1f90565429e0c481d2a13f06fc84f50a5881e1192851c15b06f9428622785b2a13f06dc309509d870e3f4215fc6b30f6e1d8c474900d0ffa1cec4ac82bf05da315c80681ff0446245c487509b871a0bb41e850998a46103423250979e6224846004fa78bee17cc0d18fa6a12b19dc849c7df113d423e38e8824a1170bd4410508784364032841c1bb01a10936019824d00a5411e0da80cb208d41fe0608148a0fb097439d507b886e2caa83cc5c90b6541de3308887034a169283ac7c9179941ce27084bca0e31864307818702c941b653c877514e9419e06581649eaf00cc4518f57113d418601980151e0d4116114832c9fc30d241bf81f104593e961df8fa49fb31a147dac7e3113d3e963f288a09f130b743f54f838066005c00c801513353d5e0dd8b269eab0b6c6514f3f821616da651c03319453c863b58775154e1f645544f118086010419944a78d92129a63cc55118f11fa6019818300f91f9e3f3809d0fd1266601489989dab00f479f4ddd80763772253c4a720d93b4e35a90669b37146c6cd4b2b8d762caa733c0a91ccd3b1e01e8f1093e321044f84ea58d96418274bc8411da938962df8ed283cf0a3c0f34e0985a63892373c6e720f937ce0f68f889acb123c2858492998b032c0164bbf80662efa651c0171c1131f641d834b1d2d31de084856298e70e0462f4c6986260cb41c083a307a1319600d820f19e531761f785510859314e41e8c3f8aa220d261ac049066e090a60ec83f07720cb2602c841020a0d0c1984bd799e6330400d856296e700740b24b5d81da2c961a6831495ff0d041884a398bba0d4c51c4a3d852e0a4c11e4a399076216a51ac5e50e4928c60f68218945b0e5c43d4a29980a21ea510c0ed0b21287613e8758943315645ae4a15844e0cb2506c34510ad28261e983d905760bc24e8c01b03d633ca4cbc38d10c9256635c81d70db523a635a87630db5224647285af8faa2214162900c8b070e2479042479f6a1622058c1f90db502be14a829b07b102b614982f081570eb444340a186960432048c76b0d6a308c047c6db070241fa046c1eb043101c63bc8c0080df1ee462b406d8f1a)) (q (ReplayFast.packedGroup 6 0x36c66d8855b0b7944a622785baa24f0ee445350b18cde42c2892c7dd05ee207a7d5c7d11f553b5e7c08ed6a24714fc2d04d2381d20c4a2ddcd230b75448630f85f6a23f027404d807d02ce12dc88e82ff0f560aca88ec819101e0aca59bcb370c25446e2a98be7166f183c0ad84b100f928d659b8a3516d9353e1cc8d4e97fb19145fe5119915a352a88bc71f0bb22d9a88ac34120b1444e19d8a4ca223407c113804297cb2f9439e910f90ee21d43268f3ca21b07dc188910585460a0a87ec2090ded43ee3df8aa89ff7081c18847a390f221d439ec7a31e790afe10786f8804743ec2a8873d155e0afc556802314e2154c5518a1f13d626c477ac38707522e4c7bb83d307a2188c3128ce79b862c1c819473d8aa20afc55685531546008c53885570aaa268c0ea8a1f13d626c4418838721f61cf44598aa910ca219c75d8d410eea1dec3128aa511ba23844678c01124a249c4858a2907460e941d388e509e21f0422c8ce7045e0bbc61883d90a3e14840e58a83021e174c2148dab80a6122a673ca5d18d3089c62cc341065928a61e882e705de1fd411182670e06224641483668e7b154415f8aad004629c41c3873d0ec2219239ec551004629c415f8aad0aae15544d1873d154e20c44098aa91122228c44f82dd0fbe0f0400b48918cee19e4673801690270e1c6a0473d90621cf43f287e3002e19e466c473d90663e643ac86770cf209e613c80168afb19146bf42bf8aa2008c53882bf155e36ac6fa8aa8857f28a415f855111210afe2a885550aae36ac5548a29134620c463482bf07020e7467d8aa9115a35fc3b08c5905de089c52e42bf8aa236ac5548a290e7a2a9440983170afa21ec57982bf154d31a66348381062e15f45fe4c698aa2155c4188c6907a20bbc52e8341062a03b480f4c6987460cb41a188ad1ff528a62a885570aaa268c1038a5d041633ec0f5873d154a36ac5548831067207e451482ef06120c3c6344dab9b561e8c47c864f1e7a3bd26d5c5510aae15544d18c3319f615f46d4c20b073a0c5a448c33506760c540768a468e7b15442ab85551346083c1b8457b844e1ca21b8c371073a0e7c6d54371862e204c2be802d971a21ea011c5510aa62a8c50f89eb136220cc0168aa50af6008c55790fd07021cf41d18371110a2d9444390410f6a1974556886510ce1d8426c86250eb22a9c3b987d116111cf62a8802d154a15ec0118aaf21fa0e042ab85551346287c4d888330e7a05ac1cd8185155a0dfc432886704fa07b43b084d9154e1bd43b98711160e29743e48851165637bc441821f1d8d1cf62a8802d154a15ec01190fd0702154c2ab8555134620c4882837f2082059c6d48aad036a06b4433861b11221eb44198b330df21cf42bc910b902e1aa2882c833221543f62a88aaf0aae15544d18553106643f48828379221707b41388da4a20b0e8c882910186fa06dc0b350fd8aa22abc2ab8555134601dc88083a3110e194c862910506fa06dc0c0820f21f944261da8016a1fb20cc0fb82d921fa005a882c27d220737bc55351018aa2155c2aa89a306f20dec13b827d03da061c0a98181154e005c87b90fd8a621cf287bc65318851cf641986a70d5615e437c880f0ded008e2bd8551005a2a942ab85551346154c41880230e7a440c03e83b906f20dec13b8153002e1f7c33b88a6902703bc18b473d87720e042a8802d154a15ec01185570aaa268c2a9883110661cf41cd8193030a062c556837f10ca07b43b086f90dea15e445988a110161aba39ec9a30f5a01f487b820d05462a9c0fb837f043636a435d8d2b0e05008e2a885570aaa268c2a98831106601e403d8da503d607b41dc833300460dfa2bdc551005a2a942ab85551346154c418873d10262ab410790fd0ec2219443183810c36440c88280790f2a139c88082770af60dec0b38da90136441e3f588a68af715442ab85551346154c8808277077a005c33b831701da15ec0e986a6a20b1ec413e8f24a20701dc138910186f20df41de8166a1fb154c2ab85510aaa268c0168aa515521cf44098aad041e20cc37c842b0afe43dc5538f431a8143de13e87591d4a1f8c25d50499216072a409c73d0aa200b44098aa49fb721ec69ac39b073201f2409c8ad0c8a21e443a839b17191cf62a88aa9005a2a942ab85551346154c5518aaf10262a9c61b87b9110a34d412e81ed04e21cf47ed8aac8e7b2fcc3b285ed0e793f6e86285510aa62a8c61b865b0cba1ee450f89eb136236ac0b5839b10f61d843fe873d20aa0bb4790c497161136ae419807d1b472e346d14d35874615442a985570aaa268c418883306f20dfc1c0818502ce06d46a08aad171a43dc21586f9112307ac19948138aa22abc2a98aa90aae15544198f65134609f41bc837f1fb62dc2016c3550aa2155c2aa89a303aa154c5518a1f13d61b3c6d58d35155e00b455488131e422a9c44887b5110a0e8c1bf8fdb830a059c6c0c09b1b013c8635a8763186e1ee439d865d0cb61ff415b8aed12462cd2448c833165e1d6458782b109c61eca409c55115522abc7b28378805b154469a8aaf0aa62a8c6d58a1f13d626c42ab883320822ab444883811d920df41bc81b70746059c824888516ca221c0b587b50ca619740168aa70d6a1dac5fc87d10c4617b4472873f051a3002016c8330eb200b44094891943e) (ReplayFast.packedGroup 6 0x31c6658138a4170b3c16e920107fe20841d188951fb548262af85610129305e5618acb182e2b42903ca0110c948167898acea40710c421a801d13d9480623e84e5086947fe2728820a3ef01e403d83a09cff11c41f58430865347dc1948e7f23f244228fec20b056547ee4278845140947de1948e7f23f2005c16a8bbf23ee1b1c37781f6a3f306fc0db8be6a3cf28048f38ac2a3ef47dc36591f2a3ef026473f8553003e006c8c48165111e47ae03c919ba3a610ba73fc329003e39fc8cd86c70dde47ac8fa801702c206fc30a8cd3096209f421687590e1e1fb28fac2d923df09dc0fb51eb87760ef400b519b9cfe0ca45f4919b037e44228f3cacb0ec62b428cdc61502c2442273fc01f0036466c41986e308662fa403c8e7f0c1d466e19491eb08fa12048f786ef23ce334c8f9919b002d47ce16e82d50eb147be19483ff17d247a48f3801705ba1d5c8f291eea3e3221c68bca6b15b22b145668ad305de1edc68b51ef83f20e8c8f651c9a3922b5a8f6cdcf0dba471456251eb803e10c421686c70dde137c8f3d1e723d306fc0db8614a3cf005c5df82d503ed47961e083bf002d473e53f8a751e2629e2447c18302c90ca604d8329013a223c1e148c1955e2304548488f911e154c194809b00361a043078f4b095205940c191cf23a712042c651cf8aa6007c21786c71961223e194809d0136007c1ff91cf0d8e1bbc8e984a9096e1424289842d0902121438b870f111e0f0a8d9c5592365223e35286a71afe223c41a853d064e441618883170686429a193d105031607dc0e98327063604e4069857123c72a6454d8a5b153e478617787b72285477e19c83d2a3bb2a6c29f8aa8a3b715645c351d38652027404d91d307854766538853f14dd475600f842d0af64752308c01f00361564420861102ca01e421691d7890211c42d951d583ee01ec14151d38652026c00f801b0d02467c8e8c16500f20604216848108fa1a9a8e7c329013a026c00f801b08662fa403c81650786467e34086149fb7194c88f4329a33e3d2c2a983771fb61b1c3778328a39b2af45528a87239711045954fdba33e3d2c1b9887b07460ffc1dc8fdb0ca6144c752911f910e471a7edcfdb233e3d2c1b9887b02b60ddc2a9801f0036183c2548509085e01f4240871d0d4a082c88f51c99bde2b228e3cd8915b147166e788850dba37328dbc8b30d49467e3358fdb233e007c387842d09be01e4377801b0c2a0dcc8d0519f8cd6007c7ed8be9238a0ffc21980791d4a373c1d18615233e0dcc3da91c703f222148db51c7803646828e2c6810fbe467a8dbc6dd158946861888317068603c27edcfdb2342154c8db91c38d8e394a8dbc66b236d47061a78ffaa3730d3c188507595a62b1c55f8aa9237641d28dbcfdb2342154c7a5837302b60ddc00f860f095210bc03e871f2372027417f82b2a3433f6c8db87130cd646828dfcaa9237616728decad310a22b1a8ddc441151546de1dc801f08662fa421884e508e219ac8db4dcf8d66373a8dcc1ef1ca50ca60fb8329106946c656c885115953f6e8d886c70dde3f6c7a5842906ee15ec0fb4fdb8cd646c41dc91a1090211c423e8fdb236f3a948dac7e70a3946868da83b9003e10b48d084df1d4a1f9a8dac6c719553f6e7ed86a4a36721042d951b1a3623d2c1b9815b06ee1c84212807d0e460814159824f849e417a8d8c66b07722fa400f8ea50fce467a8d7c66b0c1d46b61888317069a03c28d5c6b50db946a65688acb18322b0a8d3ca971532306454d51a5954a2aa460c8aa6a34718541b9887aa343007c21684df09ca115428e519f8c1e154c219843109ca11c428e4fdb8952007c00d8fdb0c260ddc1b9815b10f622f442287130e3e20d40f7911e9fb7154c21987131fb622f28cec39b00f9466e33781b10d4d11ee23d84e5085946660118e3ca32f1344726519582b6063c1be51938c62174c29c8ee5214e1a9a7a7cf4f1305367603e84b11b3946463ac878f1aa6428e82e90a2a31f06ec0da837e990f157c643518d843e462e3e68702a2a7005c8a947a5873a1e928c4c5531e96334c30b4e2f8c76154c71788750f262e340c2818f1e96185c6698590a30f1f6c3ee9060a30b208440d82cb053e1c4417d51838132026c3f551818e2243628bfc209166145f6011917b8b8a333a8bcc5c51cb203b42c684e919f63cf48bbc211063125064a083b29cb303b472c4dc5828237128bac3391bb145c63439170a2e722ac5f251718d0a328a8b7c3c10cf2229a8b6c1b906fe355c1518280a2d7010c199516981a63b428b3c1050b9616ec6a588e707822c9a018c7e1006142862e090a0a2cb24b4504516384520cca8b0c3bf078200628afc22906554576349868f0b11456e33b8f849b6300642288db0a2b30f040838332a05f0f0481751578d5e19c429d5155859e20828a9c0150032263a8a8c51b037e0b7400b514f9f920ba41214e31839238c28a6c1090aba16f28a5c82310360aac17d51498972430a83ed07d06f1451e0c581d2a28b006400a80171345450e3b287fc9fcf11a47f3846ca283096412b82a705f944fe3f188a6a27b0d04822513b80fa10ac2c45139874201e40c581930a761a9a89bccf301e201dc10c5135867a012408f5133867a012411f51318bae43142c6512f841e0c52896c3bf065944ae10b90590df1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11f438b870f064e18d48d1526b94de47642b651a3a34649a645e86ad0362429c1e182d905aa037c0fb8094a34718dc45e86ad036242340e943278c6a18dc193861b07fe20fc41a853d0ac203c41a183110702219c2b68a9e864f186c1ff883f106a14f42b08601064d42361a18314864f0c9c4cd802117e6262a193c3bf0782479428e88930d5a0c9c18b4ea98a36006244ac89506523aa42fe91a3037e18c42748bdb211a007c6cd80189d530ca43188ea8a4cf06ec0db80d1012549965c98a74912b0ca43188894a2ab0b748aa4f5d9eba2162931c5bb20ce1862930c3ed1019497e637880d901a186292ec09b036e334c30c4895865218d444a525b813a0f0a77fcc4f152d22561948bdb17d20ffc44a91f91dfd49666e7889b182d47e632983a3223d3bfe1948ea997d22f6c00e880d0abe186244dd1e710c5226654f8c4f1559225600e880d0abe18643409160901b061c0db816486530e8c19488951d523bfc37186ef23e6496421191f911322034926809724ad203644c91f3162a446c5f3809704ea0dcc3ac82b3101a1fb244cc5531132226c41a48998aa6446c13a875911322f5292cc8951dfe1b8c8f98ea906520e8c92d925d037e493492c841d24a9496692e81bf1d52225477f86e323e6496c19483a3247e496292ed25b112a3bfc75483290746321c58a91df131e48fc3878b630041492e82e83169dff496c92591f91d523bfc92e924d112a0ca41d1925f0836495292fd1f907463aac92cd2590a36006492b525d876a3aa277fd24b23f2154c754889506520ffc6438b1522362f9c30780951306025c13a83731d5621ec2408f8324b6263c92e87590d623c4c0108eff207549764c783a30f6a221292dc3b91d513bfe77f86dd0eea07e488e8020a4973aa444a832907462fa48f4908523be492c92c889d0a36006492a52598eae1d6c41983770c2d492e16e8aeb0129477e307861510660ddc3ae4ea99d52477c8fc88950dc647cc92583c2a4af005492a524ba3be47e444a8ea90dc60ca4214842b0cda492a0cfc19f1611492e2a991f317ce35b40b28077030242f43ac83c30c1e12dc44987d90a761aaa8efc8951d521b8c8f9832923be366c0df80150032194c1d1866d24a1477e44a8ea90dc647cc1948c87217e120423e8717084e1c4c9158d6d23be3cf47324d6d8ac235b400a522b836e024c2b08612a3bf0e8c4cd897312f2264c35381c3070e477a85fd23f245610b2754cea90652225485f91f907860ca444a90bf23f219b48e9c5530c1e184c75591f123a53aa61948895217e154c16e91a315d63aa404a8481167148165608ad7240a2b5285fcbe923d2468c916920b0c1e366c28d908d00f642fa916cbe913da006430b8433106648ae03d90c2a3470b746d990be912b0ca444a922b245a21ec1b983990736462403e84df084e10848d18653249548b6194889524561b8c1d1922d0846154c8c4924f02c620d444d92559756263a916c329112a48ac371922d0e2a1c4c91f908515f220ec41a855f24a701045a7522d86522254916922aa4a3221c4c7524f962a489c307524d802a144c84252438cd60062916c6e30dde0ee49218653245a4924925848108fa109c387905d117a4414357524b8dc632ac91f9085248949262af8421248f20d418f905ea10b15848425245933e268c6368988a4870ffc58a92270c1e185429e855f06e6267c8448570a4832b345488ad31ae62aba919ca8914c62a9c9198a4ca473477429f9238a47f137c1f6842ca47b1efc53c523b960a2b4291ac835063e0c52915d22d24560f0c04e8cd30652482444a86ef246a0c7c30b91f1062948e63b28aa6a46f2a446368aaea46b48ac19488950dc648b41e19209106948ce2208e6e9c873304198499d9c862672918cacd0eca2b4a917c553196148ae336922aa45b026c66991e8a457225437786e306520f0441f88350ac2489c30a8fdba3e205940c28316912b22542a98fdb065246240b192270c1e47e4914c65307460ed41dc866b110e454a913ccd307da025a912c5bf2435488e5628aaf243f255c548521b908216dc2bb9061021211440224fdb9fb622548fc855306520f0c90d92230baa487a911c5530e42120420d858d01ce0252910c34910b1487e90e858ca43722548fc8fdb07860b74167921b197646248f88ee499771a4465d521da3e2462290dc8950aa6027490cccd30c1d48462408720a3d7032c0864fdb912a154c8c481b723e23f6c34083bf003200548f58164a41f29dc53a8c1914f1466e1a683129fb722548c481b723e2154c30784df07da466a44ac89517d23f6c907832907fe48648d191e90cd6484290ccc331fb5485e00a8020a42b01042b1521393363d3c4c74fdb865222541dc83a31fb5484600c80151316260c60c80209fb70ffc7ed8be907fe2c54307855f1336262c6c28982a41f0ed444a4ccb908a20d244ac329112a2fa48f483c317d248344f68ccaa41b1a04307920b8abe158404b4ccb8cda18524f6c019002a27b42194c3d9f4621ea44acbe906524824665860f112a194c16782dd24020e8c1ff8c3d110e480e5628acd18322b4a44ac89510e9332e5f483292412183c9058ccaa3e3031c4474ccb97d2482430b860f077e026490186530746332c38f91f099972fa430b9203090a120490088bd0d5e06040e9816520ce) (ReplayFast.packedGroup 6 0x19a400d90c3105e47124f6c0c500811cd63aa92491aee0c9c93c866b19a6185c39a843313da01e439190670682457a39ac73521531a4c43a4755a1521d5441985530ac22f6c219843124022fa403c807b09021d5c3ae90c324d24ace337928ca4d3059413c851b0c291d5619487550cde49dc309848108fa3cca3aacd7721524acc1948327256a194c33586690e421c8c7a7848124d220bc3658095257610942c6929701ca1d3c3aa807d05e64aba95dcbe921e6185a95cca97253f4a7c54f52699e9e0ca41ff92b717d23d3c2c6929d0f6a49a294ed2b70962362c3ac826f25394ade3ab82d70eb94ad6194860f23a62fa2959c3290cda49dc3078613090211f45f486a7035a474a934c88324d13d3e00a8f4ea4d32b1435992689e9f3e0c00b8f4f22a54ac611281f6a55f08a416f52ad9b16025292ccf83002e260c6538020840b08140fb522981321fb493d521182be024a854cd7707fe42a42a9856117b610cc218920117d201e4240928d0ca619b495151c5a38a43ce114832d06660d1c8f550a99aee0c9c1ff90f324b242a49089228a557084418852a98cd215da953c8bd0d5606b40e952a58626092c18b50a9a15210cc218920117d201e4240860f0c2e39b4833866b248e08a445e8f29068e0caa951d20325433ef4441529f9e262a6a854c3ff2152496630d9258a1534a7c90890a8a53f2f6c5f4866d0c1d48a691491892516163294ac51519a549768fb8316a1e735dc39150a9a45246242c6868323e135de8548d771066154c5ed843308622fa403d87570eba35ec86187db253609e26cbc5b9018a365a6c5c6cb04f21d626bbc329215235dc92e871d00f201ec26f843124ee185c94b8e6d1b16006c879875b04fe163417b8cbaa4f705540af927b00f94a4e0da815f066607c40494d77a1521c9c2408327252a10942c68d772526202494dc66f24f94a4e33792929aef42a439384811aee0c9c94a858d252e12dc21291d30ca64a6c3ee91531b26430294ec07d04fe039404a529b81de039c03e8e0d131e364c4b9528590824a1494cc83502121b2c02052978c1e4a2c30b529588662fa403c807b0c1e185c0dc8d8b20ce006c87990c30eb620bc70483329aef42a46bb84e91dce10bc23e8d67064e2f6c87787d9107e3db434185fd1b664712949c61323a61fa4063927b9c1a024a916d1f1062d35de19390a9107e3db434187d92526120423891db15e220d43659295245a163466780e71aee45aa916cbe9245a1d6c30b82d324f54a5603c843301de1632949c32721521f64755842f0eae1d6c30b807900f620bc704927ba0ce0cca88fcaad17f62a3a854c3ff215249ec2a9856117b610cc218920117d21204619911ea52320c4199832d0686408288fc079223e4a32947c32f065a01041159060a51b18547998164a4f749ec9248c328e6b462439a928b837247c2944c72706823fc4943c245065549ee854927b24ff0ffc88fd1c70ca649fc88f5285908216e2941c5710a7e2a945568d85154d4a06443927f91061f24939527d890211f4352527b865249e6307922917d147b61d48a74a327333c30791ed232549de755842f09d2183a93ac3a914f949ce1d48a76a1530c9c85488310cda3db2924c63b17b5491e00a8164a453183c8e991ed8136334a854c327107e3db43418681215232c28e2cca3234f418419950a98d9a07d400b81f30fc2228440c82de9ff349944338bf919e13ef63df87c9158d0c9e7fc83f1064e157c7294aeb8cd61472194c4e90c6210ca193cff906521bbc57583269d530b5416782b295d70fc49244377876a3ef2194c3271ff20ca41f883ed0abe1d748f98aeb06ee18640df8ea886530ca431a90a8a34b469c62791a4a1530ca4854861b07fe4962854cff907e20fb4193832923da43bc8fc832923da43bc7fc841b0e4e0be41ff832707da18ec2af924707720e8c91491c70c3247141bb8373215147e613a875ca3db47b431a8328a3db0ca41938ff907da0fac90092730abe00741ff91f90c3218dc1bb8b0106e60e8c8f681f9234147e61938ff907da0fac900927307e20ffc0df91f923e62bac3ed8018a4e70eec1de80190d021f7c28e4ff9865218c47fc5269958a2b4c6598ad8a4bb1c4438e842ea48f06fc92e52358cfa476c59388e69acf1a043f18d66a3b719f48ed4ff986520c9c2748bdb0dc61bbc31b92470ac2366e82e91a0912b47cc13a880d8eb21d7425b87ec8c0306ec8304327865213a444a86e30dde0c9c8f9880d0c023a4c44ec5531ca5203600f880d1b3606fc00c4601913a0c9c44a86e323e60ca42748ff90aa618045ef87570eba1c3c3f6920b04e617ea7fcc3290c620ca42c0889d064e225437191f30dde2f7c23e870f1ff218d493492349ff317f43ab851b0fd916062c08ff8913b0c9c44a86e3065249cc2fe889d0ead49ce19388950dc60ca4274861b07fe203431b863100fa32c429e85610c021d74139856d133d20362af880ca4df15647e7480d803a12e4406468b8d1e1a2c5db45fb8c6e01f2193c3290c620c9c19488950dde1b8c1ff86350bf6186c3348835063e49ba930ca9f0a7e2ab2193c329064e00742af9260a4e32a646f78aa0a4df0c445ff8898a4db06440c98316864f0ca43188326a3472b2c5478aad1ae62b42193c8950dde1b8c19484e917be3fe4749848508e2)) (q (ReplayFast.packedGroup 6 0x1bbc213905d06f6056c8d04f7989be2fa482e86ef06f20dec92581630fd209d413892268343068444e8f7924924012959cda502193de60d092b30baa3b9444e83290aa63de438c92d09ef3068495985d51dca227419485531ef24b467559296a59f27b42b14f7983424acc2ea8ee501ce03bc2a9889d0652333c212847d1ef23ca442291891c0237ac6be80951e9d4ace0d0889d08621204219807917d248045ed832710764acc1978da520ce185430b866b0ac24a3a91bd23715414a363df8708a313154c94b918919a6380e04d91f0913b0684371889d03421c4c38686ef0dc63de41938e9317be380c94652b3909e0d2c794528d89ca1c4c91f8bdf0dc601e4729870d0fce1c4c41885590ac2115457592cf251a4acc96652cf909a214c8d3928ea59b20c49478c5106964082965c74f10694b0e1a28315106a07bc4f24f7983420c9c2c04735862e0c441a880f08b0320dc4588f788343068431a81a10e6a1604387863117bd49ae5c98a7a8b03068439a86ef0b022f7c39485871fe1160630d83ff0852497423885810cd246ca92ec89920732e4c9354ee9a3461a46433886319e21d9417fcb9314f1068617f86910e6a068443a887b0c220c9c45c87291dd21f9c377923f085a139494d845515d63fc41a09297106215847998d8702064442348c73505fe068443d86110dc61a443888e031dd310ac79e469190ea21ec30888b90e51198e6ee87068c23109c79e41a18e6a3ba4388870f0d2206841938663207219a42168079247e21042ac86110c2a419c2de833308a60274116466385fe1cd477481a124ba17a41ff870f0e22154c2b292c3258a38fc9198b2b10a21f246f7803d058a4b2421f88830352237c22089710cc54b261d48a6ca58b175c66752c39476273453f8ad7159a2b645358a91155e11041c38339245e21943b8877310ce11a47268237257f05dc1ec529d8c2a4a740b2525d8e6a3ba4387842d247e0bfc388869103421bbc1ff925ca53b1584307525da4ba034c8f88615253a487295ecca320c20caa94ec65323ee0c441a188830f9248ca90ecaa11af615c281cd21d20714a6e2ac86690c1d49a645e86690c2a1a942e592a69dd31cd43718cab1dd1441685386a89dd30bfc34881a10e6a0c9c882926908563ba2801c85114ed3ba69208fbd0aa6220c32990031dd2183a934d23f085a139403c92411f7a11543f388830ca6185428e906724ae2ecc30752578ac23142914c0cb0081441617f86910e6a1bbc193848108fa22f435286af0cd644140c58f29211a04941a180df0656010c8eac22b19451a460d087350dde026c66986910e1e4754914522f959a1aec46052298136334c216807923ee19bc30a815f23411a460d0809b19a60bfc39a869123ab154c7364da5837a3692710ca7f15b248c47bb4da5836a18526bdce2115411a4604d8cd301321bbc37186910e2e475404985611cd91a4639488bd2535068639a86e31af60bfc0d086ef245e154c80092690eb2362c95e8da517ce1a442c6929d21820ea492b46918d261a449144da5a4f236941379246a57b154c8008d8b0eb2454c4c7929d059609bc2c68cbb1b4a05645f352698f6a1f748608bed22a548be39a8d7b085646bc0d05229a30a1d628d7c66f17ce49ec0d68809217f202c3554d7b8e6a068438786e3247e10b485f87570eba35ec27287db04f2469e3378615035a1aaa801c8bd234e175c3525001896e400a7cbc4b7200106867cb81a10e6a1bbc57f8728a34f22f45f386ab03024a9a7cbc1a105fe1cd4377848108fa22f435786a50cde4412701d23f085a42fc3ab875d256e01e400d926901361fb2700cdeb0cde48a43094deb896e46ba6bbc61301a2194c07988830b3e2aba0d0d1f705fe22f439a86ef034210b439485531fe2161494b818f01da12dc29d8f2883431bbc3718327090211f493e86af0cde19ac0c583a11e520a8c84683430eb204947aa832a82970db41b381a102953146418833319464af402142ff9afe1cd437786e30d9e0c9c1ff85e9234e02640cb86831f2e48bc39592bf0a7a20c42a985590ac2229c04987b503aa35dc240847d0e2e109c35382ff2586070c0e681af039e07dc03e821b050e0acc1978381066a37ac5688c5114d137ae4ce92c51bd6295c6288a789bd73b3c432886709b237ac7448e030e061c24414844706da0da496382c11c014b1e1b683690582099a701c1711c9a30042b888ff1c0537ae5178a9b0f061d546f552c594ba31445544d778e6a1b8c193923f1aee1d72961c75304e618540aa807ca5831b8c41a522f8d06026404d8cd30c1e20c48834f978d06026c1938f6d10623e5c30984df19a61f6493d51a78e6a1b8c91791a6a3a31f6445251a78e6a1bbc37183270cda4afc4188561114e4a4c8e886150a2a3d548d352bf8e6a1b8c65852bd90624aee1158332a56b2e7456552939b42482293cc07702b2025413f4d77a52618523aac57102f615b239ac75524921cd42b0855324022fa42198079086212049598d76a2bf0bbc5304d778eaa1cd42a98be924921584219807902ca18544188d77064e19ac3918f3386824a3a39ac75524921cd47368eab090211f43378f330c251cd63aa92490e6a457c43d887523a61a4c772929709623cf28afc7350eaa49246bb832708662fa403c807b0c1e185c39181650cd6) (ReplayFast.packedGroup 6 0x49c1f6855f05e6183a736ca8914c644cc5264c3d94c22a1c6fe8a4a8863442c35342f3824e0fb42af801d05e610c430b8e6d187947fe26c8864a38b4a0491b511d955e35ec5fd44318cda10c2800c2f7255d10c609382f307da0fc4800927f0dde00741f6855f0c2e39b47d19297062d0bce09383ed0abe185c0ad82f3223a10c420c872120820bca8d8c925044510c609383ed0abe185c0ad843105e54476210843085e719b41794819859a0aca17ac38105650bce17a812707da0fc4800865307fe4a8c09383ed07e2400417a87e70abe185c0ad8e6d064e107421087290cd601f400c82f304da4aba17ac12707da0fc4800855f1cda185c17a88191012056c329832707fe44741ba91c520ba106420f866b0cd200648ea82df2402086c6c291b0a38b108482e511d864e0ffc88e91c706f2194c8e28419083e19a48ff5201950e2a946368a96a38b471403e51ff988647565448a9918da2a9a8e2c26d2485447637784210cd601f400c826d22390bd609383ed0abe185c73683f120020bd40ad8327238a106403e905d06f209b414f91d500314716329832707fe1c9c335801905ee47141bc905d238e139463f8820a3ab143428d8820a38b09b416b91ff00f90bd60ad86ef084201f4335801904da0bd482e82b2a003157c7369001256e0062802d085242532563058c949ef349a496b8d9c9cff3de430581310ca60dfc13a827b00fa063c8028e7f249943d6969860b06f540160108995131d3de630b83750eb939fe0de80d09a5b1f245314bdb844e0cb412581f690a709dc3358016909720fc8e2443180fa0e6443d41a1906639fa098c27d06fd049e0d08327024e04c4274858721de0bf682e8d2d249504c609381310baa3b9407380ef064e16042a992c503420bf451684311d564a6c9598b948863109438c905d00fa43d490942fd8dc61bbc21588351096417a098c327024e154c0d081310902161417e85bf258a3aac84292b325110bf637781fd8856492a098c127034228b419385530b1a04c40738ccf03fa0bf4755872700aa49dc736866b0862025423dc341257910c6103801704ee089417b83790616094217ec5530b1a07f407380ef08fa10948db905d00fa0de413a82711316493c87b898e83fb04c407380ef0aa61c84212905d00fa0de413a8271242619b4927413181ce03bc2a9842b20ba01f41bc827504e2262c92786530cda310c4c7412783420c9c09384e917b62f7c82e837b02c64012093c1fd090210c437781a1064e3de4842812710a6178c6794127864e06847bc929b210a07f42408431085a01e4377807b0dc611ec1ff813105fa47540938b0b9312268c4c591cb131d049e9718b0b024d47be56c8aad1596472c5474b0b8cd61a4c5854127a536179c3078831211a0d0c093832ea3ab19b47b683019062183a17ed2e32536421475292690eba267c04b89a325b614fc32985710c2a034c1ba831682634a6c2f38a2d08aa421439491ad069a2c94069813105fa0c04799c9890042268c6b9898a86034b8c18087e715d639fe00b8da1844a47ba180c3810cda183c29e922685fb3a9495b804305fa09420fec1a1064e3de492284330862480473f807b03fa1c6438f9085145a160497192131d4a1f9c5758f4f04ee0c0411582de981737344414b0b802e47bc6d082cd104107f69228433098a0684516920108620c9c7bc908507fe4a6c9718c0b0e3a46dc0fe8b0b1e6620bc41986cd0c1e07cc335928f06660d0c9594b0b9b9e42140fc86dd16153cce1ff81a1064e3de45169085248a10cc262929b25c6302c218871d240207f403c8e7f236e4b8c94d908516163ccc307866b25b2262c6c2899a9e67421441891a11e663c4280ac5af16113cce94d8f330c1204549484f33a5c618543528375101207dc57591d49617373c4dc8a27152e29845628983154a2af49418dcd03aa220c62386610172463476a8b2a83fb0d547528b0b133e260c4a189531336268c3598c4f0a7e1b74314857103fa40546004c0b83420c9c7bc92e3248a10c4242843300f601e45168e7f240242141ff87231816484c75282070fce2bac966882f1e654b8e0b0866f0c294b368f782251e9d302e842866d0c1e185435388330a7a20c40b088a703a60d349668c0b040e482490687ea9817373c1a687b510664a4c17e8c0aa5074a0c54b52cd9ace4adc7528f07133e04e40698570a48b06841938f790dc61bbc922870d0e263a4c27290850b024b54729929b08aa16043f38aeb210a4b8c33792cca5cb482414052e38b0220c494d84550fce2bac84286150d4a0584427928ea5c32b6496fcad325bb29ac56692311bc947be8f78016a5b71d5c95b92d78f6a49264419152a48b06841938f7924924214377870f085a01e427286e325364b5c329866b0cde491496cc01704ee08ac0fb52d7a536115430786150d4e1a940b081d310122bac846812524ad46de33691b6a4d31f646ce5249834228b437786e3064e3de484283ff200a1ca4216807909ca492493452d59d4a025c9695269917a49a43528f290ca619ac59280d3243a4a84969c757256e1fb2924c1a1064e3de48429005085a01e427283271ef2421439486ef235a0e0451686e307fe19b430786150d4e14f40b0837503a61d7459280d3244f489c9248d410ae22a7a924c5711535489e2b88a98a00b))) (q (q (ReplayFast.packedGroup 6 0x43bc5f3510983161aaa82bd24d1629206640c920c9f2f1a048494e819d022a3a788c7df1149053e0a78635145939fe1db9108981b45d453146078c6a21ea0a7c127029e3c4436190571cfe425c4c78561181a3e5c30391f3037e454a84bc55f212d41de8f981bf07c5415e3618ea504fa41dc25884b70eb2083403e87ed02b647cc0984e7f9e221b0c0a781270df2085c1078e7f212e4bac3298f9725a612c42fe860b20ba415c6ab837b249a43d61d192509cff157c2b092d5004212c430687bf20ba21b41bd46079f2e4b4c25c86070bfa12c473f90f4981b058c8b58b150c3222548f984b1096e01f46068014a12f12e41fe87570a324b4a83bcea504fa07dc25b875905b61fb2788c14f1e222b6483b86c50d8e263c56686bb24622b4c5f98d8f0c361254842507786aa049c37c821514d62b3456987b70d7648c44e68a3b17e635046c7873b1d161c0c0be84cb212d3c460a78f1125ea3ef444283a322d641da788c14f25ea049c37c814f1f7a21b478852f9a1de1642788c20f25f220c42af85611e214be610a8729041e45ac22582170bf6184c307815b02c201f4256809505020de418492bca5ef11341fe52ef8d8e1b14419882f2486025c4c58045012602544c480210b7a4bba97ac65325414bce2af92f18c26183c0ad84ad00f94bbe6b99144a5db2b2c6458ad0a5d3186c92ac4950c1d45ae0b18b151e6a17ea83bc6c70d8a20bc7bcd24322d525e64918ec6890f17ec0ca444b8896025a0cac6ab090e1aa20a7c127029e1b0c6948f73032a454c33786c31a523dcc4bc9152832b06540a786c31ee61c4409386f9042e083c1168f79037e06f46ab830906553de632986c31ee634a400c801524aa0e8c7bc815b072a0dea4bcc6f9042e083c4bc4c0d83764ba21f1c0151c9106560a786c30e1e1c4409386f9042e083c1f1819512f325e42af8561012525e60b08b370c3212c41db9050832b1b0c7b9822d1a521fc400c9061002a45144a98979131200d42208e3525d614f4418855320ee30344cf87b50faa3b5c3ab8d9d173217ec306839512ca40642358049130e07440748194a5d717ec59b52e983220342944c53f184d44763da8e0c981b30344424f738fba3dca2fdc6330bf53d2673185bc9cdb00648308f489a5312dc3ed875687c715641f1414f9cda1c3c548871114d62b5c56689cd1476053c329911d1a522abc91784411a063afc74e8bfb0f96152c6ee819901ee069452a833907a6498e1a183811e8934a633d867f22a6210465583b50d8a1b1c4c781631a5242ba88ec6530cd24472736ce6d029e1c3c388865317a1438e318858897a3220c44381190f9228ac4de8a89154e298c74e84411a062f445fd4e6d8cd2053a5e8c1a5104e152c3314b0b842e492a1f1ccab0d8a1b1c5e88377908245341bb414f829e154c2b2870f0e221fc4093863116ea2c5430785890b22058424a85d70b7e034c0868b0b07c628ec5038acd14d62a445578a550d76110419e804908d611a4380918d023e13e426780f715ea149a585d0e30df2085c10787e9095a264a1f1c70f0e221b3c3f880d3161628ac4fb89bd15122a9c5319233149a38d422080491ea611ac267901912be25844a38417067a047c0d388e507c61f543804b0b8d761f244288def0e82086c1d1825d06560c2c1bc48198966025a2ffc4b300310dde41792430b790c1e1bb837a829f17fc58a870f0e220d5409385e910322c2c7368acd14d648bc5488aaf1af61aec466821d17f62d6461380bd060e069c0a74e6d8e221c3c09391d51cda0e8c938888716ca22146f787d5145627dc4de8acb15122a9c5318a110882198419c8ed711ca498c60051d5a1c620d437c855f041e264a736c7110e1e4a2410d91d5110a49c45b2888710a21f5451589f7137a2b2c5448aa714c6284422086610672448c76b88e501e630041978fc9068639b2944c32d06660d0c2f3810d035e10c2931c38d24bb370c43251d590a22a9c8ea888125112c2e58a882f10621be4307861302b6085c107807d095a2c2a881d243106920662ff85590e1e4a6c7318b15108249742de45ff824e1c44319863700fa17fc30d926320ba085c18b86f901a61b1436389ed10320ccc1d192711892440c5575263824e1c3c319863700fa17fc2ac905d042e20d418b86c50d8e27b42de8bd19cc62f44022525d9956490e36286c7008117fe4178481842e1be2179c55f0032058430c412785e618d409344359072475a193c7e11149049e17984e92486049c219855f0bfe18dc5f4843509023b9c30d83ff064e498c92e4327a4860bcc2748127086618dc03e801d064e41741bc82a12341206640c822c824f0bcc31a8126913b3cf48d0470590ce2262093c127113a0fb42af85ff05e6490c1f586190c360ffc92e818720ce1c12973c6031e694b6e04a87eaa5af41748d652cd9a961a748ed52afa0ba1cd26cdc83920f1049e17984e9064e049c03e815b03260dea093cd9b083a049a6cdd24305e613a403b842d003a1bbc6cd52a3989e2a62944cb9d0e121104544527f907e3db2934c6bb0e0d491602280410b75206616988188bff0bcc31a85fea0731f8484545ff87fe0bcc30d86692486226481c82f309d218dc03e85ff064e3cd2921c63105e5489e2ea8430a403315c534510b90764b0a179c12705e6157c1f88e5285e7) (ReplayFast.packedGroup 6 0x2e34320924111924a6a303c6070df23cf4419863f24824a6c3348e6306ed2d4e0738fa095eb0b040b88ad3159a1edc53582ef16a60b040b88ad30f6e29ac1778b5514fe1ca422d86bb15ae281c51d80030c0e0e0479e84c518624634645917509ea14941d38af496ab0b040b88ad3029e2d4e3b087fc92f31e4c3cec9790df10b06375800305821e4c36186f90f3a25e63c98607055a1e4c361820f1e7a12c486142c18f3a000c37582c10682085418a8aff073e3cf45c6863f0df220bc41986c50d8e4a5c4f684a91b0e2dac84f8bbe858305c47de879d00064a04953865324e61aec1608761171a1bb4320839f062e060c30a88c9892a1ce2160c79d02e24a9c93992810e523ef400186eb0c0e3cf431f853309de1254160435f97da29ba160c6bb0352194c2f487390e822d4c5958851051e0b040ef85012602165c416835f142625e4132479d82e2000c0a78793171a056c1cd8f3b254d05c6001879d0c6a30ca001c6eb02e2232456c8ad3000608541a08aff1e460e046a08acc8007232456c800314fe05c45698a07139a28ec53592e116aa1ed43e187c11aee0cd41a18a55070e0bbc4328f2b07a23ae43bd83a7161135de3618cab155e1bac97e9097259e20343ac8757042e083c6f990bd096202649049305065601f48f580f313da4be41898aa103263da43094b558d8632ac5578a6b14fe2b4c50389cd147617a46bb8335068629541c382ef18ae3cac1e888010ef63abc1d283a71d762e4c6008b071c9a23946f88e6716a935de3618cab0dd64bf484b92cf042e083c861898f0962158403e92f901c605646bd8313032635da984c6290c4e30022dac5590cd2171c2da53078f7e315a1acc3591a81400e2ed8ae09e4708543618f230df12326464800302e2400a982c6c3212e4b3c406820f06564c0e07f8040a603287c4f58bb0a59f1be418a882f0d8a1b1c9675003a45e400c97fcad10f7e49d444250038dd62fb487a8d930f6a194c3df9002a1eb1d847bb50038d86425c37c87590eae085c1078df3096217ec010920925fd2d4e2ac8cab16a60dda464c00302e2400c38b88c921e9400e0018a7d02e21ca452b845b14f21efc50989a50dd617a444288830ca6400c3618cab14e238d498087611d961fea980c6c3212e1be410b820f218617ec4b984b10ac24bfe97d807ca0071efc509900314ee087c35d876516562fcc39c8ec704aa0f942658935093d4bf6376879520b13c3635e870095c3154c570480d9f863c34115880ca4f316f423c85b6919308bc3618a6d14f21efc50989df110a220c0d48cab14e21104462865f0e121afc16288c8a45f3ef45f6417180061bac38781710d861e2c9178a910df2085c10790c3096212e403e898f25f215840ac80e3154203440798cab25122aba917c6eb02e21e2c36186f9042e000c10790c3096201f497c84b90e1e32ac91786c3042e1e2c10790c3096201f425c83a9110a221c3da86530eb237cc93c9209012a184c41a80e3032603441928312a45f29b44b98a6f14e215840ac80e3088248bc06852f98aa603bc97c52fb82b2184a0cfcb9912ca067a21fc1a7087d48be07991229e1b07c47e14663867a012407b85a3087f0674090419f88d211ac267852682e3000c38787110cc628ec4e68a0714fe2b645668a6b152210fc9178aaf043e2d7c3e58f0d070e219c43284d90ee61cc41b3836b105605c40cf8c269e1b2abc10f821b14fe281c4e68a3b07460e1c433886509b21dcc78680f3034a0cac576833506862c1c52a92d382f605dc5ec4f0d888216847868d030a9606a46ee443f8d761c3c548871114d629fc50389cd14761fc436785591082339c41a833506861b143638a55131e0e1c02480b302122194433918d09b21dcc21f87cb25a60f4c0e381c916114b4e42083a3074e42bc5768b990436251c58389650e0e28447f3843b082d10fe35d8b9d0e02086c21f843b066637741d18cb68cc7000c33192d315954bd62a9863125894b4e93a8dee8cc7000c331435987120e2c1ac8e051b95397e3e48bec8cc71c3c388866314c629643e48b2b11062d7c21b86531e662972331c70f0e221fc43314ce78ab221045e8c8350d8a1b1c37292cf0629198e87a86cf0bd24b4c51589f7137a2a246738aa7088238d45e88661070e219c43284d917da1f544408b9912ca25b44be90190f0611940328e5f0c5620a418284010cc5339e4de89f71456156442088350d8a1b1c4c581090ac60cd41a18cf124e62934432886707a20f4c0e484d919cd4b4e2f487c90d762cac4288def231a220c01e84370a020ec43298f3325a62d7c2cb84451352285c5ac83051bb94b4e1d88a1f176143d65368a770f922cac5af8883086e29c43298f338ab221041bb88348dd71bac0934003829e1bb400187951e663d1a429c37d0e9a214a799c15b20ba49b41be81a10e9a194c429d0850c2e157c1be837b04fa43d20d0c6150e9a0df2001c853029e1bb437081a10e2e000c03c84e309da139c97092f524a1000e3d8905d2496417c03b82a50686246c1bc80f1063e000a0d0ccab0fce1ca4920911509c613b427392f5210a185430781610abe156422a851d03423cca953cfbd1109494630a88bd0d4a17849534853829e1bb43c587a10f3e1eb40ad925120ba0c1c6ab885306f94946408880f249649b40c486aaa49b)) (q (ReplayFast.packedGroup 6 0x417498ec37b06f2056c98950bd9b264c64359930b16c214e468390bd153e29bc7d48e5b1106046444387b507460eb45768b0702d6354c03e8e0d1e6a09d40b18b01133d42f629c8d07263a396c98b90bca63b14e4683931ba6321acc9858b610232221c98b93159f52402a119c357197208ca683c78f024e4c42119cd0700060d5c393823314d2296c2d78fa9141e276c4d086530bd242449518f6916ca425c52e51878b5e3ea45089091254623845838b65125a2bb4178819d07ad42463c089969ed314e42e38841175e042c8c390910f22203c7b449e18d922782848c559108246cc2db844f089a04246c592448467000c39385391a0e1acc329835718f64c4498a823326324c5c19c9090a633087c3ea900ca62f0e8c93a905d06f234941bd827504321fa418b50918d664c2c5b090bd21222ab432f8a9f155a22643308f7f1611226654f841111324a0e26c86d8a1232d9498586530bd216542e38e9723662ec452984371ffa1c1c94183d684674244119531586721c1605380a50e0a0f5a848cfa90b5e396c359930b16c217a49518b65212e46447fe833921214c4e13a807ca123396c359930b16c2116c50883d707a62c1c6008387129e42446f8882d11da02e400484490e0e08c436d88610add4c463c784b11e0f18cc2774705814e02941d183a907b2284c1c083791a4a0dec13a81630bf6321c4a942339f5216bc72d8b610d66116c2f4823306722d9450d930b0e0a2a4c3308aed160e269e1c789a710cd1c165b28a1b2616194c2f485950b8e2ec40cb8ffd07a621048d98381070e2ebc227844d14de04240208f07076a3492119ca1b0d664c2c44081a9201a1c042808ec71762251c2ca844508262d2411987049f531dfc7d48fe88e0b286c72d8b611e2a104c1c78b490e0a08c495f530b807a00ec38352a38d6640ac2d78b61110206a48068701007614048c8d0971761341e00183570e4e29846838cb98c6a32e2683cac31a0e1ac40f186bf0d7a209c2f4919126164a8a987c3ab11094c2e71a8cab154946463588653032e3ff40d48661110a2a943da85c706720f4c42091b3070e2ebc227844d14ea0424020827923214a8e54b89f3144e26e422d8bb1117e237c77f8949118e242c0328069082a15c406a81cb06723242683c3390bd2116c4dc8a2713e62a5c68388850faa2d949518adb1dfd4c1625884ee95b70ba456d52a3910a1f545b289f3144e194c2f48aa51762171c7fe83d71d2e46cc52584370e0e4a0e11b843e9dff2a5c4f98a271372425c3138eff2327135c4314d07910206a475787030e02087c2808ec71762251c7138ed5088a20b405c8c49260a15c21abc0030e4e373c1ab8abd1a0e464c63d90e38aa6174c8714c7b87fe31ec093519394c62af46e791931b2629dc4438397074641a44b3815b02c64684518c2a11461464e54c8acb110e220c3ea8119137a27dc5158e5b2056402e508900a9a0f0d5c0018abd1b9e1c9c49e8d06a17b370c4e54d079596194c5318d071d63154c8c94d078b5e396c32989bd13ee28ac54c902b1a0e0cd419e8a4d217a2d9484b8eb1154d42f64de89f714560e8c4408e570e022a9c28090969a0f116c68350978cc22bb45838d778c523dec4334d07953240ac2d78e5b137a27dc51585e91422341c0358b0716ca25545768661154e35dc848c00b043a41f62248706a05710443bf86d89aef2d9450889bd13ee28ac4678b0718022bb46f88ffd034e20b41e983871d2e24c452680b90239341e54c89bd13ee28ac44087011aee3c542088627254524f631a88b90f45165e27e8f9a86af000c39387c925060d5c44185970f922fb48208a5687cf1f248068b2b1bde14041d581a9011622fc48e836504460f9c8484597941e2684534839198aa36145fc8c23165616bc6f7829709aa05f478a43579b9e116c19c87c90bd240344418b2b06ae217c2cb805b00b2029402e80a3014e38741ec8bed03f20e041c88a131fae0c4449e80d30686048c81545979bde06a4280821d043e00ec3e48ec7117e248c1b28bed07ce165c41643579bde2cac3e4900d043a087c441907d212e154c32985e906ae2bd451b43578352140401d8ec7117e248c1b283e7105a0d5c2cbd0bd00d2099468343e78a02165c1f38448a0fb37bc0d4850116c2087410f87c9185a0e8c01d85e926162bb405280a7146e0f645f6876b070241f4509530b8076389c41690bd06af0d541ab8c2324e942f649a89232179425e3e48a9f143636145fc84d5212d4a0e3e480031b9e17a45138a612506302c595918d1bde14041d18ec723da24d4834825d0e8238141f2849ea507000c53087c90e4e17a49859282a61b13ac093530b8aa6220c32991938ba618c48c98588a507116c54b89f3144e26e43e48dcf11062cac8c68eaf1bde140476381a9128e389c45f882d06ca4a0c76a8bb0a5072a5c5618009017211242ca8c4925064c163138414a25706b40c081d2a17b24bc004849f0e721d043b78f30a13f18c481d509791061c044428ec707ba251c2094f698bf61a926bbc8830e0222145aac50103522ec257acbf925d22ca2464c109089a01123cec07b2255181e88a91f715fd0b065f68a7882e30ce419d8a3e829f1f2453b400380061bac0b886c30f26053c3ce4171858205c456980030dd62b343db86bb15ea1c5c10a86070ec2) (ReplayFast.packedGroup 6 0x2fe414b828a87233e4c6e78a8916822fc414c8fe6849307940018dcf04661c7411787f1049227245018a3715962a3c54f91c910a22cac6f78b41081e30b43b78cde84933e4c2f482490c5239743b5902d17e2285c1c84e5da056194c2fd8b150bd228ac4fb89bd151216bc5a08bf105322374951891316ca07fc84b81d5154e262c2ac92f084932fe44338a8907022d040fc82488587373c3f882870586461c4e48a03146e2b2c5478a9f14fa2d042078c2d10a22cac6f78b55858a075c2808f1516aa39728c3c2870bd23f9e6e7822f1ff20a2c7c9ca99143626b41c8428b851640b45f88a1707222a22145c62920561dac4308a2b137a2a2453b8c0111ba4a8c2d78b411242244c14581ff06060d9a66fc2c503ae3c547638b559c4e1d52161c5e90586280c51b8acb23de16544288b2b134737bc1628b5491ab23544b0804b1fcd0b0e03b8653045e17a41c982110492186c58a91ac84932fe451589f7137a2a2454c840f0aea034c18c8335230d07960f28d530f2220444078653000608cc38e82490aa643bc926860f03063aac7d042498ca608162fd86a50d5607440c08cdf0bcd07961248653000608147c981e50586154c87789a324990b0e0f28249040a194c16149a38c1e12c403e815502b234a44c142c38466000c7c98127049e17ec03e89a30586260a4d1c71d040e34a40e681550862184c2ac89a283cb081409382490ca608cc38e822f229207948e48a9f151e1acc5a08299146e272439587f10bd2093c8ef807d09b205ac6f651498aa64476877924d0c1e12c43f48fa083cb081412481e5046534a63658d291f973f2c00b4f93803e1b248a441e5824e194c38e822f049e17ec03e8c871f260794161c56125f5079632985fb190e049c127807d0e3a0794161911d1012202c35286ab232307442f3511d8d9634a4103871d1b16073421889a38bce03a459242c3933e00d44c489531286268c20786b31f5216bc32f86dd1fd20a6484b41e582d617ec643872b0ab24a6c6f58613216204fc1d48f77070e42445f6877f06d60da43da82c303ca099c6c5892712a6250c4704fcb8fba362a7c9c16b0ca617a45368a6f134a277c509840f0d663ea42d786dd1fd20a6495188e116ca245484b81ff14e207542ac92fb12e508161248653000608cc1028ac314ea3e4c6438fcb17da44744c14f938c364992102c2490ca6000c102826f8aa601ec3188b75190e46bc8f890c6840b0924329823304de081453e8c871f962fb488e899a840b09bc11982110ca6321c17c87f10bd23f2c7c986cb04e608127e5c2110ac2184c0638ff09f2708bc01f899f006a254c4a180431f26461a137c61b04dd0ace36484b913a909be2f48233045e1c74124828723be084417c8bff1f960acc364826f1a52464400c51df9392280c51b8a8f153e29f4359840f1682313c2b6882b1ec6075c0ec900d110214143ea836f03462ec27e5c21105f20a1c32985e917fe0acc139826f223615847e58619096e00548c8c19723222e4c5375191a3be1acc98585af16c2218c3bf840f1c7e46449518b64a3bf2e4c536511b972625ca124c653000608cc38e82490ec21e446a9911b02b6477c8e48ac2a3bf1d8443188650c360e040d051c9951e33bc54f510982b617ec88481a0a10745ac8418014a1471b2425c8d291ee60bca83bd0a300f90816706820520171ed484342498ca608cc0938249049f14dc9884249a0160924127448787260be4243500ba0ba121c03e85fb02b6321c58a8b3706fa20c413e85358082010c5b5448784ea08441594233927a08cc2438a7b15aa43d429a48539eee29ea243c233201614d440787911aa61e3c0018727090e056c2fd905d10a5121e329815b0bf6121c0c581a08a6b24f411985352017402c83b4af58f922bd283bcc431591402e5338ac90f922fb453d800315822b54329835520ee402c555507795822b243e48ad51cb61acc51989ff0cbe19848e483ab15da248c83b8eaf04c941de3b5873aa0172b243e4855915e936b63658dac9c930eac80545358006049c39390e30a69264e3e984470e0114d6119800315821c9c53385351326364c53d4d07876e0ed41f149938a72341c82e931f1c9219bc33583e320ee09ec36586c91236264a29ad1df0a6a341a8efcad5153a194c72d8a33138a392453d926b0c52189c58383a90ca628cc4ff8b65110a1f5457686611ed22aaa724d05d263e47f458a8c8723be264c25b86cb04fa3dcc1be81611c9147f62fd82751602246c1be89930c0a3a9288dd0ef2235467613991fc86af1b2425c92f68467000c3938357046646743c8880f1022354c87785d30d5e0624772519da33a08ca93dc04d04854676093800321c61c9a65cc0a5014e0f5a447cbe7190e2d4c7d0927b111d08ce1ab8cb9046542f600a8e4a9fab13d438049a1a63a353c8ce47059e7a21ea119c23300060d5c39387050a72341c6c98a75110e0e8c98f470584661c145348a5b141e276c4d088830fa61f548489315110d3f2e06383169d7b18a475e470586720d5c00187270a72341c11987050cd23f5405180a71436287c120853f1f96220a7eacd9326321acc9858b61217a2a7c5498a6f1f52396c71a8883110e1ed41d183ad15da2c1c0b58d5300fa09d47ea8f34a17b221c98d8e5b262d1c1600183570e4e08cc38290bca63f)))) (q (q (q (ReplayFast.packedGroup 6 0x1440e881cf0d4a01f4296821106220aa466f82509237186c2fd8c49042230a22dac14b03ca22f40018721123611d62e38559032a1a9423a85b5208e184a48dc14b00061c8c0f283410e42186c2fd891b0422043c66083110b6a2ffc21b893d979e2b4248dc61b1d2e17f65208b9314a507960a588bd00061c8439181e5157e2b0c3df888f0bfa2a92447ca970a7e0d8c4778883110a0eac77f45fd8ab2171c1c8826f20ba2bfa0f2c6b30006052c3918721117a31ec94f81e5049e17f4447838120ba0e542999251092a12c48f38fbd240e1ce4565488f962a223c8f392a70db60e8c0fc837b02b646b2447cb15190e484c103827d235a465418b45fd8c3618cc2fd8c4920ba084484441e58ab2171c0f2839104de4a9c82e905f24960e8c1a6916b06f6056c07843918422081c2fd92f1162a484a137c6330a661a92127caa91e262ab20f2c55906ae079458a81950c262cdc6f59213035a0e4c1088f4f0d9647d469241e58c6e18cc2fd905d042209d448d91ac829724f412781e5029619ac337915305ee1c745488669155e11043298003158a1acc2fe8ebf18f62fec3da853d1af64b142c4805519761d841a0888e849f07941278a7f15b2000c393814b158a1acc1c3886710ca1e0463d866921c62abc53f8a07139a28ec2f48aa11af609ba127c0030e4e07940a58ac50d6631ec56c90e30cd619bc8a98669155e29ac3298aa11af631842ce84451322093c82e839093232b14359902b140e273451d8d91142220b405e89908723093c13d837d20ee182c0ad83908bfb19ac33791530c3617f431b85fb07223972603c5db199d23068698126911f1acc36d8d1d11811d3e2438c0084df1acc4168303060a40ac3148c0117d609bc5818d85139d121e6f88c071605052e49e814a84df10242b3882d060a0c0c581414b83ca000c5628ad904de0e046118acd090e47dc0a5886710ca154c30d8761190e183c093888f1f422d4c3da87530e9e0c3c4c7908703ed121e56c838118462b346128c8d101e20441588486991b2b641c08c23159a321c58a898f04fa34a40b083b706fd30966468ad884df079456c8003184a29fc7bb87611b22052c093826f2291052e00181e5158a2b6453f8f770f021dfc6c8838718461acc4e68a3b0bd22a845088c0111ba23fc4898eb10e4e2a441178b4103fe001c18181d902953ac65f58aa10d66281c4e685e91ed22abc6bd8c47119a0c1418184a316061024706c44507d1309600181e51c1a3f9c00181e51cba2b646c8886502fa0e3484b85650006079456286b3139a28ec2f48eb11c9a309454850979cba2b641aa8ac50d66273451d85e91542189c600892117d6428c5668ac50d6629ac8c69096a1472a8456c8d91158a1c745f88a90a12f2b643138acd1b222b1435991c70812159c5ac86db03b6099439d873f0f96127a7f3cb15190e263c13e8d2506fa06dc0ad8d531a51383656c861b1cba2e4c7068a7e9cbb2b646c888629c1b18dc2fd8d531c1a09d43ed87dd22a605841be4e0d84ea428c706891b131d36ce16a837a981714e40ca86a5035a17840e94b7f84ba1d021c8cd530fba36ca119c01b01e1079649e81e4844b2c4431f8f3d0515079600182330e3a07941c88225239a302c72e84411a0603cc5e38b7f110d3e4e0bb8a089cbb310c5534c0b98862a22112c39103ca08cc38e8003044a000c72e4af58f021b6c14b8864844b302c1128e71110508966e78883110e04643e487d5145627dc4de8a89044a2a621c8c00307220794119871d15ea2a1c72e8aa50882340c079888717f60e8c413870716f7086c5bd43918722079457a8233049e220c3da86b318f618c42a985891f4203bc6a9807d111e0be465d4e5d8c624a6c75586310aa63c5a72ac0a90146395450f4cdf8452328a60ac50309f24292609cc25104e32125aac08b02ee459257ac1e507222bd493a888695eb0e440f2800315ea364c53a4225844a2fc257acaf507220794119871d049e304c03e816b0232220c44387d516aa364c5374b558d66103c5a080291f522fc471f930b0f02372c5aa4c13850e046444188870faa364c5aaca6f134a277c509931495eb0e440f282330e3a364c536439183ca221c1d1931f049f1e3c093824e844b1e0498a41e5800608cc38e822515822a340f28ac915ea2a741c88ad495eb2b245608bf515a9268e3da8bec890f44246a942498f22121a112c00304661c7411785e903ca373c1128a2713e637345438249157908960f280031b9e08cc38e822f0bd208945018a3715962a3c738824990a22cac6f782c50a023b1c21d81a9117e24d44928c1103be088a112c24903ca000c112823285870e4c95542259b9e31ec38e8225134643bc97c807d07223e8407682c305c249cc8898cf107a10b0e5a985530ca61c74161820721a2262a4d1c71d18f60be4108839105872a242a992f50c6201542c485bf154e110460a8bc6844b154c3298391058643bc9268b150c1e4bc40ad8161131601f4254801705ee08941038fa101da015460943918aa6194c57a42c387260a2e1088afe8493079400182330e3a17a41248a2713e637345438abd10a22cac5af89a28493000c0f28dcf04661c742f482c304920a2c4e48a03146e2b2c5478a9f14fa47244288b2b1bde2d042078c2d0ede2d52145cf931b9e08bc1c88c551846) (ReplayFast.packedGroup 6 0x2f6a589c003025e1c84296916523ce373c589919b236611e6296809b0a3a467c94e847903021a9a589cad115862b2c3db8ed31916125458951c9a3ce373c8cd860f236712548d7c86519e21ce43db8f7714f1466e30d8ff89ac7156441e844f1ac5465609791650f56049c390809b0b15461e41e90a08b17154c3188b750ba647c42c55165800612dc3f1812f013645948c8918713d1464603c84ed2539461e04d84b710662bc430c85fb23e20ac486f5165896e000c3f1809d01361d5c3ad88330d9637cc13f82a3245a1862893c3c107c504be097866d000504be893812ea2930ef48b58092a24f302c001412f800619b4001812f24fd44260d68181248d32ee0d691f0825f000c0978cbb221144460c283a0a2131bac4ad870f221220fc1e083bf1f2e227c8a28015002e00643da898b16be2622884c7d90f164342869c8330dca48b43094fa197ce3e840db91f0a1a31b0c8f990bf8eb237cc37c50bb8c62363a7cec83f07820efc7cb83e29edb0efc1f14d859caa285a612c4d5052e05f47268567184904be001866d000604bc605c3b924fd2fe65fc8d8518461dac62a802b09aa0e040be829706f2300412e8beb0e763e7439f41a1907e449a097c003197604bc3368635034120165388a6d23b22fea0d0c1a1106234120d0c89f100a30ea097ccbb0342000c336812f1816186c7fc883f1f2e42ea605c5390cda06548db85e11eda20c4309818118153db67cb869500f2060466b412f800632ec4ad866d025e2b0c5478aad12ae1ed4480412fa17e000c65d895b0e4e19b40d08ff90c363db430986151062157c7cc8f97097a202c8fb91b70d56179c097919a9edb000c0d08cbb217e256c7fc861b107e19b47cb889f1eda202c3f081b7236e1aac00a919102c9256e33685591a9620f44ad867d246a3e5c3f085c71cd942fe001866d1976154c3188b75213e183c755859123e206dc0d690bf114942ee41f889f1eda1f84851c3c11f053d267bb8a748cfb19f40dd81b71e92186284bc34d0631422621f804905e13d2641e92791e913e961dd8dad01293da641f8fa49baf474c6c7c5530c2647c42c849e1802a00644f04cbb9166000a655c07725f1278688d899a92b719f447343e78abe27820f2c3bf0029040608080408343000c45987d90cda24020a5c7c3201a0ae43fe400380060684562814b15a6079439087231976375c5668ad3158a0f9c87183ff18310f9e56286b30bd23da453f895b0cd2171c1f38caa92b72a845628ad3159a1d8c3598a07139a2abc6bd920308221024474882d1b1e076c18288cd12b6127a1f3c34d0c6a4a6c1f384e31e793da66848ac515a62b343b183970db607e47b44dd7824e2b343db86350e0a14cc27784951da532ee0f2800302961c840d08dd715e61d8456286b30e4632ec36d4dd78c6a375a843c19903950c0631d855310f221d41cb8f3d09d6138c137d2971f4106860f2800302961c84391826f157e068455e8635160a37bc10d83a323da259c516834102b6310c6f78653074647b4834832d16420c02700c5330915068655f8e01034241de8f68b62961f2bcc3208b0f10f1411e31f8d3510ed400e0b180969dff18fc43a4eb1855a0aa41284cc795e621ea65dc1f91dfd0f9e94d84e325561eba137c1e50c6a32ec001814b0e42116c391822f04de331c6e78fbd07ce3ac41cb888525020d0448d92730ca649547694eb19b9e3ac27f3c1f915fd3da68d6801b02c63cba663c00302961c8c39081e50c6a380403c87050ec2331c77fc39f15fd26863a681f6834318d403c8705073e01dc0ad89a120ee068416a827d0cd619bc5b7426f9ac238046e78eff1e7a4c3479e8533072e01442f0863509163da4277876110de02c41378d950abe4a5c5924f69895212b422c4eff8c6a3ac643d87611cbb02c457f4e018c6a2bcc6ebc1271bae21ea6b0c5e1069a03a40e88d609baf18d485c8f3d10de14cc9824d2990f6466c0748af299770794001814b0e4232ec39143e79f7a28bc4fd8ac707ce220a68ec5591c2e21046028dd70cf619fc5df4cdfa17642e265dccbb0b8e19a48718471236532ee2e386690c6a4a6c5f48e97197632ae6558341236631bc1fb86cd03de33ca65dc5590b8e19a431a861325360d5c2588f3d0e0a1e6c57987e902b20c5c103924488eb0e0457f4391a1a643ba0f2c1e507222b640018ac502962b4c5b486b30eea273451d87210e4608bc45e8475154235ec8158c2590ca2844416838d11ba076c48981fe8723000c0a587210cd207945628ad915a61dd439188bd1eee11d453f8ff7072123062a98c0701da400c46090ee96c31a9c23e90e2932301ac4b6862e9237157c2b09110911f09f40fb45b58d9607da0f2c14b117a000c39081e508eb174c318855325ea3b942c480ef08fa3ca20f2c14b00060794329866908ea2afc5618aa50f7e223a23ac6b3253e093c985899316c21acc44188870f7e1f545178ad115ea4c521c8cb150ab2171c1c8861304de056c96b41e5829622f4001872103ca16d455f8ac314ea1efc5c9888f0c3611d455245b582964a7c35981e5117a000c39087230b6a093c1a0891b032a32344c891f70a660c4492881f90962479c36d4991991a4a7c48d8991184a01f2646c18903160c4a612c0770422074c82c8cf3013606b400e85610c2a380425e49918bc2)) (q (ReplayFast.packedGroup 6 0xc0ca87230f2618d46bf4745855a061403e41958196065437587930d86325a0cac0cb025e000c39088ad0c6a06544ea87e30fca442430a87451afd275631a88ad1f3234123a9ccdf1126156441883410ea6246a425c4d525050a0e58888710515032e097884b01961ca422d828315a227245018a3714fa29a456587b70d760ce41778c310ffa322c8c684d30ed213d4292895f12c2239458383a71f0d1d3e5638c3114c50a0e1ab812f1096000c141874f0ac215642af883123061a4430d89d51f124a3c92b8b13868604324eac5610a2a482c30a820f1fb51d3e8c18cb10d8a1a4488e861b0a2a434c17ad1f709790a0e1ab812f0196212c00182f5106620c42af8561114e0e8c14186eb0e9e204c0108f77041e350a3a7ccf10e9d0bd6001883f00060d5c425812f01961ca417a88a707460a0c375916f19621ac437086e5259e0cd41a186910c36267430990d3027e3f6c1c0836906d602cc43283030e9e1cc43b28261145e2aa4527870107a6071c76a474f981a2b1a17acd6324f2300c881428394f2295c8f08a7683cb0bbc8a140cb800620fc00183570dd604bc42580cb230642ec3da871703ca2b444e48a03146e29f45478acb153e35cc35d8aad0ab2433c7c48e73191610dc21d85bd219a4b3424a861312021d04833876904c605ac3a741e5825e212c065918306ae1bac0f288330ac208541418fdb25261854142c5150fd50796097884b0196460c41a8357025e212c38b92ef0dca032c7f88341018a47c419786190a2a3e22065c3570e2e212c097800303ca2b445478acb019620f467140cb95a22b2c3db86bb151e227c6b98aad0ab21c0421b85bd23b61a7430980cb25de32c20f2c003107e0792141c61b162507961ab871710961bac00188a713aa0a0c0f28285036e20d42af85610126082437c82f523d2138c66b42f58bf618dc15891ac850b000c14183bf177e428a0f2c357109604bc41986c50d8e4bbc0f281b72456186431984bc83cb0794001428386ae1bac425809d050a20d49058209044e1be40fb82a505050a1604e809b06ae212c375812f10661b1c372828515fe3fc48fb8faf23e2063c309807d0c360bd2580ca7914da29c46b98a7693ab18c47d0484b800620fc1ab874d00061b0c09782050e5211e43f2884b1f06055437586f91be62c0441a8561041e266a425c003107e000c3a687e506ae1b0c09782050e5211e4375884b17aa157c2b08093057e05567a387450c6e0552425cf55002a392c00c8015002e0084860906106660e1c1d191748e9b000c1ab86c3025e0814394847913aa1d3441f884a93ab1bac04c89d50f2e35b4418916e8e9b000c41f874c9b1b17ec309474d80060d5c361812f040a1ca423c86eb114e43442c58bbf0ec21bb431b8c87106a15847ed86150e9a07dc7bb897288f31f8c25b88990bf611e26b5c7e31ad535b62fd90b10c1d081600183570d861bac6c685fb190e35b410288310ac2425c3f291a90126082437c8f470e8a05560aa8614a3533d54851d06116d5425e102883100060d5c37588a721a21bb486887952229081600183570d861bac6c687170bf604bc8518d6d24de183c30984b1216247c429d807d040a06040c286a70bce20fc84b87e50e8a3d5444990610daa0caa84bc8a721a21bb484b4d6d8dd6026c04e87e3096e27546b686150dda3f6a851c6eb1d82428c39450cf8a32433a601c0cb1806465630c84e10c25447641986e50c32183c8f8861b1e86219a85fc61b0d210bd61098b1310ce1b8417a50a38aa644746c6c2131bfd338e6b98aac97b7113c8ed4b1399c6218a4eac6c3217d247e107809292031aec6c64899896e27522c5cf4721a10d5e09780030e461c8411783570b162f6c56186b312022c4c44c891e97b7000c097872106ae428c8ca883f11460b748b083c117b5465604d87e30a2a479c431861b032a467c8b2c1812539428e00183571201162e3188b7524fa06540d6858a923f247c62c4b13907a2c4c451491f95861acc3da900d15a217a427887e323ce2b2c8d4814b12b21ce4111891f1f35316641f88a305ba428a5b0c4b713d12c4e16e85590cfa49e459390cf20c10d5e1ab8ac3000604bc5898723107e1acc42587b511261c0c10d8c589097229c8b783bf1f050d5e0018b13025e1c8c1ab91e71b9e46bc34884950c364a6c30786151062157c5b08f890fd602644254b61a2de4594453435780062d84589812f0e421c8c8ca8893111a0d5a3a9d2bd0206361a1abc7e510fe17a41ab87531372289c55f8a75154a2a5c9328ebb0a7e2844313861b00d6321c4ba8bdb032e361c0798da598c231ee4dd86648ea71f943da86b3201a31ec380821b086e0f9c5ed832d1b0e456412580410d9607dc3a982730bf636921abc55923ae0d5c93c810b17b54656001883f232946ce58682a3074146560018b13025e46528cdc1b1037604ea8cac8a71bae186c64383c122cb0efc5ed4f518eea3dda5edd0c117b63dda6ebc86310ce0e1c8364bdb802a005c7a8898296c304bc390863116ea174c5ed81ad16c12f6e3188dd6962704bc391822f0e42000c2f484f122ca373c8f391951ac62c4c3da8bdb15a22b0c56591a9160a2cb40a588991da63e6c0ef8223123f247c4ae4bdb825e1c8c8b28003162614544468893013a026c8cd91c9241a4a7441980770506) (ReplayFast.packedGroup 6 0x346c4268cdf1a0a31bc31f86411622084444e4e6d855e0c4245ac0cb032a22d43928e5f916e2c9a037c76300dd22d645a87a516221e8a39ec73d10f1392e38a834506b220d26d5cdcb1109339e44f87e318b130368868ac496a72b0c5478aad12ae1b8656887bf15b111e655f87bf15890a8e7de87b7159906561518553019620ec1a281950dd61c5465583590f3a43bc03e904b16a616242ee83a10622083c2b18041095a4aca1acc6e50dc24b3a0cac0cb068a20ec151855308f20d640ca883519ce1eac63781271956303436681f303de2d3c78d8315078203b40864c0d907620d460683fb22c20a0c5ca4ce79076154c6be90cb1af21c7c93b8ce7109a163c07389ed00862d3a673c83b221236f21acc359195b1eac5c2c1271353154c31885d50b110d661a2883b0aa635f48658d790e3e49dc9098b5301ce2e1487742f5802e485a151c2f5019620dc151871508f20d141ac88b1167a227c5eb8c651c9632b21acc6eb0d864bf465892cf0ac2157c107921485eb032c151871505ea0d1467342f585ea032c151871308f2468c17a80cb05461c5438986eb08f217a41ac44dd8a12137429d435986b24b7a406c0f30ac50d667de880d1b5626a44f18a1714da2a0c54486bb110a38d41ac4dab901a3ef41a2883b1b56397c5388883110a3b7412a83b12601397e2208bed191629da6d5c7610eca4b3c54c8aa7041e48e451ac44121ea158a406cfbd15522b1c5af8a8a8cfb2d3c10d8b0485eb032c15184790d861c54375883b068a20d497e85610abe1be4406820f24a50a8e23c80cb054620e42ac819505ea2b645688ac30f7e2f3421b907885eb0a8c0ca8479239e28d455f8ac50f7e06545f68ac4832b1564065883908f20bd438f8979109a36f40ca88e70cfa3f6416e8e6c85eb1564065883908f21c942e69279170e0a0c227844d1eae20d44278cbb0d960bd48fd4cbb93da279251ac4790196473c51a871f197636345638e5f15a532ee51a8cbb0545345e2078a909977032c41c85591afa1c7c23c88350d92484c8a681091cc6114c5a78619013609148f88ff0946b0a8c65d85592196032a151c0cb05462b0c5568a35106e22c444f87b512ae2c9c5474a3588f24bfc56c42a388f20a8c3d58127146a473c68b8ac50ea62fb2593c5df176d28d606588370b0222c444f91831f122c9c2878515146a0d3c59e891b106a497c3074a358e4a28d42ef8daa9a2f0a8c23c80cb1a2e1c7c8868f1320e944365508a91081e471a68bc2a31977032c23c8cbb1a2d0a8e06582a3221a11e455f9077158944765f68a748547032c151910d906e16044589109913e1f943f190d387823d548308b4e8547032c869871f054636367898aa117de2a42151c479239e032c869834f0e3e1acc5548ad31536477454591bb21760ea48848d8d0bc644344fe88850f6a3ddc3b082a2a21b0d3c07f80df169e091418a42a3a3ee1d645b082a32271363641d834f00aa246c6be88350d923634933922b01a6186c6244d8d869e246c1e18229169e3ac48f58d8ca2132e5487ac0f30b41434e23c80cb0e4a177c86988b1176d434e0658479239e4346865883321ea20ec4068b4f1e3606ec8f983c2a19b07e46144cbb868a3c4c0488ac688f3032c65d8478a19720ec4084c978bc6372223cc47901961c3438c8c9711761c6c77fc83b176e0d1440885e30ac2157c77f8bd6a1770c440fc8b409dff407c5fac1eb008520461a28d7d258620d42b186c913d911e623c88bb019511e606584790aa618c42ea86a50b122044093447981961c3423c871b0e32325c5fa8aad15b22a3c56184411ce22f325facbf515223bfc5364bf597ea42c68e68ac497eb42c42078bf5176e178c91950b194de2a843a68bec9dff22345f64dd392be149a65dc5530c622dd42ea92271976163264bc8390b9225e62ac8baf0b66398c141495b9ba62aba446ca890f922a423a9cdcd15891d3654c87c9154114d604d80790c6612a494e4479819622bc41b889f0fc21ed47cb895b1b7a1c3438c83c123ca45848a280151312255c4c142058aa618ec6824195907a11e2097c7a71dfd032e09780cb032a08145678ac915aa1d944294479913e352c8678f8886af18c430742838c1e432c30c4205832a04bc7cc8002832b065437586c312f20654375812f01960a0c4188561040a1d343da8a67159e315c3b091d48507000c0ca82258d8632c20cac12f019629ec5678003032a3e6423c4195832a04bc39180030fc61f941ab875306ae032c0ca80030fca1f8c1f1812f0e46337c4468d7d0506321c9088612832b04bc0ca8723000608942af85610a690896001812f019629ec567819508f2325c065812f159e29ec3918195044a11e265ac3a3196911e65608ac90ec63ddc56a4195832a27540014195819604bc3908003032a20cc23c8f6c832b032c001819515e23db641f916f1eda229a0cac0cb158204bc5678ad50eea3fda065c12f0006032c0ca8f98a1471ea410686f8a12f08547f84f99915a18d44ea9183212e20c42b08c4511463e8c7cc8f88a12f18d44568d049f33145430a4e4b8ac2157c90592da8a6b20c46b18535068220cc1038227221935b61ce828a992f184c41f8c971a163e8c0b28d0910f5358e41f83bf114d338e2238c8a992f20fc1e088a6981b026c00e84b302ca18620cac0cb025e))) (q (q (ReplayFast.packedGroup 6 0x23262af898e825347e430287e7208e157c22a8b150252056c30688c925262bac295807d085a09c4106837905624132949d28f18a249fe1a58cc49193157c905927e82532c5430a8f3506fe4b9413b81ed03e2005c7f088c923ea142408681291eb147e658a86051ef32c7472988950d8a0e8c4c7c98b1bde263a44acb1d1ca61b147bc46058d864a4c31b85fb1e8e47e413a88950c0a0dfa949c6c3162a321c5ea929302b618347a392d4a5272f546438b150d86411c30a84b71c654a0e7fe83d29c674a0c73f8e32a50704c493fc04118a149f637b82af0de50bce179816122d604c404942f38132026c179435386a635c2823c161076e0dfc79a916b0bf64bcc04981f11e3d2c7e45b8635188a411c1cd8d3509ce2c7c35586a525c6178c0e952798772228a637c9e5106a31bc89b526f8d8a20d2932cad30eea2b1292fc07900ee1eca92bc2db0ebd49564de89f714562c22929c9b913e6289c584523389da1ec2885c045008216f217bc2f70452096270fce1f158536ce6d9837c9c47209440d82d105f531de2ac8839106a388c1a28c7717ae07bc02186c5221628c407892329d0b0d447425251969e2efc5ca4d1986923462839c61920e6184a822c3b5208949363b18c56a48f0ed41db8f4ea48b15642d98e630c1d2eb60828bac9c4720e471181050696395c33d8e7f0ac52c3e5879046808701040218330a1771acc85d51b9842a46e291cc3a304ba41a291ac3b9142948069008ad0a4670c3c1be4e33907639d40888e329a1f1e7c687522d80f201dc3d8488f8d86083c4474b3380ee085c599522ba0ba417c189821701e20c1a913c83b068a486c7298e750ac6157c020522586a2485290dc715069e436290ad05d20be0c4c10b80e900f948367cb8f829993328c8308cc8a3fb3cd414051fb869235c28fac83b06593c362228f0ca3df1c3473c51eb8d0647a61de88a2a3bf1edc8ebc2e70ff9411e8238874a2930ef48a44fa59f4a058c7e0514982c204c404c868305e645220cac5e50e3e0652179c4b905e53e963f2827b1f4a1b2425c875ea38b11142094fe190760cbc7f08332a1a3221c44183a30f6a36b2088c6c902213a461a585e510763a42127c24f154930ee95c8aa093a71904336865313a629fc61d899514f1342e41d834521a130ee7a086410cda29bc33586531a1629c453e91cf187631b45364c3b8e32475a4e9cc3b238a274c32051db8e2a3cb28ebc8bb0bbe14e442e904f1e6d4716320866d0ca620ec1a2923721a3177c4ec4f41917636363868a0c987730ec685c8b70c6a21e479e8b1f21721904337883b068a325c31f8d0a987719043298c3b1b2620ec320866d15b22b145698d8d0bbe2e8486892e09877190433686531176283483587191dfe4712588c71721b11e967a088348e7b22ac3d28b110e7a30ea73cc6c31cf147561df913ca3a72f54865412f825e20b28e4c22d042a33028e3c21b1e3d2f4e45d87190a722f4a7d1c2d11049342e30b8d0b1f4546a600a80192351262600a8019002e26228d4c017133d45b6457906a9ad3178429c8d689f3b20fc7ce88a2a0a73aec8294e4b9076392a775c8b71dd518fe2ac863e98ef006c63b43598dc60d628b3c1bf22d944861a691669fb3150489042a38fe20a8a717c83d1fb12f867178be0a34f22e43d28cf90f4528a66e18a289d9702a4765508382c6420a819c0a72065437641f90dc9dd7175477543298d3a0ca27b1c0291ec543ce04c90f2a323154490d518d8aa248927a7c0191e9d45b604c916ca1c301ec870403384fa00ca110c6bf044105563378154a1a70b74869444ba416112a17ec07b05f946262b29238a2fb06fc91551798abe495a8b7c6bb2319459e2a8917896df005c5b750e9877243a268ec3431a393e963f28fa486ef20cc1bb51598b7e4aa28a6c83f22b144e641f916e9b6320f46d850a18aa24282817c83d205d44462ca917ca21b19cc8b350af908242ba6cfc6cb1b3d428e36390a293ab19b44ea45978992165a884c841229942ce41d9116a0cb02748594f9b89923e6a810c58720c93ec62d6902087db0fb47d8454f8562153a87acb0718022bb41108b02a0f3029405383d8a0eb20fc50a8227077e4502110c7c304421c0a82dc7c31fda1c0a80fc7c115d9339e41f8ce69f7f0eac7df4cd58d861e4c3798cd50de92326419855f166121364378d591e791d1641d85cd0b6e23242d946418c821d1441c884d0b9215647c7c5b70212440a097cbff025d3d8610a8afe9eaf083c82d4745819620ec1a28a0d1be618fc42d87451f1d3c6e29288009be720ec2f18f6099af083c5984cd5a47e2f9e95b8df30eb924f649e8ad8909b213441c85c901962f12426c0cb10762f9c1a2885b0d3a178c4264be78196283641d8a0c86531a7c1948492923720ec5e248b5835e074a194c49107d60ca23a2c0f106260c548fb8744909b18fc30980f1062a0c4c9618211222118fe2b0855f203e2fd467940f1818e060c078419586a6216a097c82b16320c4a065c0cb032a04bc2a98cd50c7621342c68be70b12060c0938af3231104be06581950c7e22dc31a8c45025e21d43c98b8d030a062c66b86150a121aaa44ec5e51b91190645b8635188a21d479e84e309ce469c8c8463f819622d41a781950c7e22dc31a8c971236341231fc0cb10761c7c0ca855912f2) (ReplayFast.packedGroup 6 0x20541658758a1b73fc40295073844e0cca5bad0730c312d0e1408f24840b20fc1df92ba82cb0d1c02882f6824f19b40af8b750ba6049c0638ee4824f049c3368b7502be3b0410285530c622bc4643816521b60ffc92c80930aa62d0c093416581321f940b280950d9645228d7ca690eea299286fc54f21bd458e5e68ac2a2b3026c25b907082cb02647d28164a29301e403b89e90f6612e495650fd8e2e43f2871c3bf22c5049e0af85530c6219b42e98b751d82081430787ab21b6334c093809b0a5a144435384910302074c0968ee4a1b7438c0af50c98426094a839c51107e641ca826d183036e229a7d0c20f20993ba641788a29b1f1c1479e90de99932b2c35a8ac286af1c8c142c053091908968a483e282bf057c2a982250509057e2a982850c6219b46438b7506ae057c5a18092996b2a3c5568bc9158517fe5368a7512ae29c21abc66d0aa618c41ab85ff05090d5e14286310aa62bc41ab45ff990e49dc6c743bb842e37fa1abcfa5064f20fc66442858cda154c318860f1cc60a1441e9158850b19b41ab8285151a2b245558d73159e22cc7ce42858aa619b4318860f092a08142b285e9050a4bd419388b3236e14c46698fa10e6d0c9e8d18327137a28ac5538a89158e33c48898a4d10ca3ae4774877b196239343588f2b0fea2312193d1a316020c9c4098a8a864f468c35d8ee9235e1d943b887731b0a2aa44e08a4f1c9a2d7c19d89a70f6a32d2142c66d064e154c318860f07760e4c41f81a121920a121ddc66d25ea2dd4662815b02c2154c318860f00fa12a441f81a10772436a193cb7502c2154c318860f116646dc29b8531097a17fc1dd8326a36f22cc5ba8631236e1aac2eb912aa3430be4108825a841b1b1c10686f4a2f30dd4590887aa26f07e48464f49a3ce44dc9038cf116523d2289bcad115963b4c5614205915a0812885c7630ff5432e5648ac10ed62b52833c283097a41cc03c9066a107492c1c982a106f90d5e458835695c333141994681874634aa2c0c0e10b1d0e462ee8553199e03b41a883910bba0d44570812710b50d5e1ab88371ed216048f583b91ffe33222c0c55306ae160441b8f69078219b444f87e3002a4b2c8384357a1061a0441b8553113e14541ab50858dce049a841c5530c6226a4336921892a31c4c4a85051a26e2792823c0991ef140163dc8b2c9fc32aa48ee859c9ef347f41bf4f0795422b4c5668ac51db62a42587cb0f15353bfe5698c5714d539d613a87910eb12cde62a8b369c27384c562446f88de1a9a734c27106f931de6d9908298e31ee47694c6f8032005c8854b379c2a2a22587c7b9153119061a88b3c8c7f18fc3368641077216024e9c07b0c662cda31fc0a10cd2190441c85590b92366c41a83f70c7e2e8463b463f8cd219042ac8d9b0b9220e49228e630c6618dc2fd861920ba058c39a820b0089028605089d2825304a452940a18142177c31f88bb0e3237524eccedf158d18fe63780a10bbe397c41d834518e2276458783a3248e14b431f91e7254e392e5698a6b0546315a58fcad915862b44534806f159518fe33583451076432c08884b71066158431f920b25aa09f458f831106fa0c4c0f58603169e04943534b0f907602842ef834510b6276472f832d065e2c3c82e83930c6614cc0468cc1062a03fc0928f590cd63d3c9478e4b083212b43d58f069c97026404e883b04f604441bf8163252635f404a4e338a5a1a9a638c66f208d31be0508c0d8bbe1a2a4c7c6c50d8e0252464c6c50d8e025a225cced0896107404b468b90762e82050c0a111761a2c464898e963f41741b9854f09c61852587c37b06f2056c0b18a310e692bae662837e931f20ec64b8eff068a18fc5eb8e5303de31ba14fc2fb053e0aa41bc48c98142225645d906a8dcb20c482886128d173d04050c0a113a5182653a8a7f14f23c4c53e40a18c121a2c050460d8d8609d47a3875c8c1302843298609254248da304c83b0c1a028433581110dca491c3048c950d964012372c8b7161d183641d8895014219bc335860d0dca23247bc9085141a48fc72548c98abe15847d89179074639fc4c746e58142232444a8693068a31945eb885b0dca489a464c3491a321a4c6b848958142178c1a980570bc619bc3358dc906961a6409d80ff2486418472983b51cd24822306c6c30c130284337866b1ca639d408886091c65181693e86f309c601f2094ca4f1e26292a050c83b163e04a45a990470c0a1f9c6068fbd112a157c2b0921310da1584050860d0c062322050c37f04ee07c47f080a123e923262af84550ac218540ad929315d614ac03e827106f20e0490348958c0a2c7c0948c0d1f7a21b47298605025231c458f8b53112a484c0fa81f306fe0ccc93f91f4912b479c1fd8ff70c1d181658f8129022218144198561242609f444a83a3248e12dc3af87b5110a488a44ac56124263c7c1a282270c7e1c946f94605822235f4909816322d6186425b92468253181444a83a3025217ec31991a11066157c2b08603119209c4106837d0a9e3a4a8d0c1290c66181458e8345244a48aa44ac1290bf645ac9738894825318148fc8129162a0e8c464855f08aa20cc3f38e7f252e056c306837315d614ac03e820d23414a5e58a8b1f0c2a48fc28484a9252e01dc10692aea52f01f43d886f30df23d640f6818b06f9)) (q (ReplayFast.packedGroup 6 0x3e941794819907a19b45d78a190b8e1a746438452828725bc49088ff105a1af435f8b03258e02ec71d814318f50fce26b84d9189d09863138b06801b19b400683f304c23e745674261801a2b2413083f30fe2206456a87650cda112c42948198cda2dd47cc43f3801a2b244568ad511662b3c3b287b707e6315c53343f3907e00344568ad5159222cc567876504c2026c1f98bf31eee186c53d834120ae48d440c47eb8a3e330a130c00d07e60f8c341800d11660fcc33687eb1ed9003648c866d04c225e4006883f113e3e5c85f850f0a2a026c336919f22ca1aaa4bcc26107e619b44bc8559107a352c8ac8c6e92f309841f989790d06204a4bcc00d1232098409383f30cda20fc341889f114643048d480191946418400a8017228a1ed41d1838712a6250c01a86bb06620cd46238865134e0c14181874f1e1a231a48cc2610cda112a3a7c7710ee62372225c83f24f10986006885f07e619b445982610ab220f44c7874f089633c48268c6f11921a7494d88650a223ccc8f3444b931e20f42ac866d08951d3e130800d07e61d3c4c7883d0ab222cc336904d18de232434e929b0a22300c53c83871e66481a464c83d0cda2f6c4bc474f84c219b441e83f30ab2263c225c1611e9231ba130c8b3024e00341f9866d10fe17a42258261153226f45158ac714ee2a9c678883f240e032c5c98a1111363f6c75d861b160e25bc4b088c9013613c44ec85251232298c3a7868122e92466336910691931fac89c88138032005400b898a84c3112c459800d04c229c44098aa88dab14943fd42e585ca2392130c00d08960fcc36a88b3024e2a6c53c838723ba27044fd8a2f10fe17a443287710ee62844600896f04c213c47f086bb16b2111492c4261907e19b413046d587e6003422586d509e21d944648865070e26944ef87b7123123263b28127236d1ef6860929714811b56093876510ca3ae41c7838714de26944ef8a13218247640cb889b18021b543dd873d84aa33dc3fd46d591b623943de91428897003439e86d5024e2a6455388b3158e28ac4fb89bd09e2217c336887f0bd2284475c889b18022c1c4b78961077206848b587b512321d848f388c913b22a24292874f0e2e112a4eccc6d207e4a2248cca11123249fc63681a72511226e3bd8f9e8dab003439e84f11166049c42f85e9113626c450f8a9321fe2aa43b28c031a8220cc2af8561241630943fd8381154a3b2c22d86d4913722cc83786bb138227ec5178127001a1cf427890670a7e026c1f9866d10fe17a46238a1119c6415c40c81d51136189c1dc81a117f21ed44ec877311ba30044a4896f1fc211042228e369fc33f842d0903f834e19924ecc86513b20e0412e8f2499c7186c319903f0bf5226e42f8ce3113541be006876510ca0e0486787b5112641ba867c66d034142be3db87fa8dab083c59883110dd61ca436a922d2359419e4d68a9b0eca1edc6b98918a07f217c2b780d310c62c2c8f34ce38ade219c0698381035530965f98d410eca1ad44748edb1b063094622cecb19851cf645983f30cda1fac19383bd02c23114453400d87e619b4671800d0ab220f46a588e722b231bc1dc90ce801b0fcc671873d107e1a0c906800c988b1b9441891948e7b0fcc3368c450e7a3e62622c63513aa2dd481f87ea96eb19b45ba88a30c6a275428a919f06e63112671c8b3115a2b2c56887b719c600327a4c66d0772068428a8519259a4a6a006cad115961edc35d8a03139228dc0938a9f0bd22ab429f8701088e11143818f49001a29f27a4cad115961edc35d8703043619b441f83b9034245ac8c18b129ac7083c37a43f38cda0fcc41f83bf114534166a582dd11cd300e3b2866d17e64ba44804b75906219b431a8d04931f20f42ac866d0c262dd434e85b287e7300c2ac88ad1166026433683bf1ac61ed416d90af131e419c83883f3092a19b47998f48931f22cc4568c030cda0efc6b187b505ae3c941c082db107a338c8578559240e263c41a4ce3907a15643368127153e2b2c56886bb0e0210dc2d985c7151e3b6c7998ac2980719b46b182db077e20fc04c809d180533663fd8ce31d951a0e41f868319b14aa63f08ce4a54749b439a529f8f42207a8acc559037606dc5ba8a1898df00546375053896e20bc41888990ebe456400d827e9fb73aec9849052993f3f6c8cf43e7990e327c1f342f3907e0ee47ff82f3064d4a7606f9096a2c320fc1e09161002a010a94bc3c11ddd486665886f7041e482a883c34121b2425c41992189d43085437d49199d961fea130d217220d0036416830506063a8418283031186003448c895d182209841ad917504450a861508280a52708541a68310927f24fc48a528f85da1da43fe527f9d122e5c3fe87fb1f02236a90bc3c123ca458490b52778ec61ef462b4eef82063bba92cc303090d491e1ff8754a48700f401c912313d548de0fc922b81a63f5a913c40f0ae1488e546840f1581419e04e9067040a0252635c78b0d8631aa90cd1f10c25300e58983330ac2300a589c32d16260cca909c7e51ac5482665c88db160e0e0c1e851fd87062c1a1f9c55f07e641c25b5cb6b217947e63e1900ca3eb0e048ba51eb807233328dbcf7714dd339641f8ce4a2932a6454b8c23153d427e5458bf1157d057e5498a9b1ae62a02093c15f024e19b4459909e902b) (ReplayFast.packedGroup 6 0x22147c888870ca621fc117847b078625e47ce8841144a40248a24f9d9f3a204c1178979049220c49754f9d9bde41846518b7c9e5b0ea47964f99a0c249423f5c7eb091530263868c0880db191403649dd8cda277209ac0eb03a204d27cbcbfd0c8a0ac46bf4d758a6635d27b6c6450b193d3e29c848a9e93174c3228e3c9e67006400a86c3144a4184651900911060e8c3da832b0f7e0bd43c5875707da12ec37c807902ce0c241bd4f2da08225ca372c00d105e0e8c5b882750dca367403e84b10eae3d1c3cc8f4e8dcb00348a983a300f2056c5d986e4967306f40868fb11671349e3218d269e3723e40778e249e07014c2494e379e6e026c6d78da58d4a1ab46c8c18d03a535ee28c84909ad7008c2c64d67907647ea6a5c49b0f961ce259dca23001a28ea399c5411fa2218c2b6829b02f2135c467806b11ea252c4be873301b6002405c8b3a8e6715042b684d7081e1e0c06d80b9016e20b43998fd89a2f002405b8fd91dee344627e84a08dd71bac4d44cf789d21632673c5d51dc9338e1c291fc818b2794062905099c335ec0068c25984a24645494cdf9b222b6264fcab115721dac5594c7b9f9a15c4634ca8f081e2b0a612c9191a21302645d8ce0980715e42c2926697f319cc3524bdb95b21b844414baf94f22f3c53a4b75a55601f25b5c5c30aa220e47818ba88b0317742ab858080e31ddc0384b618c7e2aea57ec8b7192d2bc610b807c87bb0f742244291967e1ff44ac829104623c72514c55b17ea0c4250cc67122510e6643b8875073233e24ecc54f221d27562128592931f43342b8498b9c12495a499cf131569247e00680029233150429f8aa29193093c5574899840e089c12b485390ea139c35748198a1e146c35646a1817205e457e4683907617540778345178a0c5418986ef0326164a336c7130bb2435a09ec0ef06a21774875813c8a6b150455d43e7916e21dc43a83b38c923cf2194c31320be03bc157807c85671b0c7a386f9042e083c86184e100f90a0e45c903a82ab099439f414389e61ce209bcaa11a2e2b12093d22315390036093863f001a04dc0a187e30566275453d832915a9050e41f8137028619b4006889f11461f948934143907e04dc456814314f62b54459800d0cda3db490980cb07c60a0c0aa885285070e1c5678ac1044b1dd44324143826e00347d28224826f00343368137028602743f182b320a6227a0a1c00d026e050c336883f1ed21a0c44f87d905e9050e00681370506050a179c2170de90a0e3368559107a352c6828c6f037606dc141414399be0bcc1f3866d0196049c2f4883f1ed21a0c1d988a32352005c8a281430a7e20a41819161066a24ca1f3c66d19cd0a0e5d78a190c32171c7314137801a22cc45683e7056604dc53c832915a104de00683e7026e0a0c194cf7717261d8430d8d6b10662bc2141c00d07ce0acc33681370196049c1598a6f013619b43f18535096e22b4459889920da2d8453a8b3f10662fbc0fc860f0c3229b48f88329211a436a09bc2b3096e04dc464869d253504de159866d0196206445682b3013619b43f18535096e22cc19a833b14a622645b0883320e20a0c30780df0d421a7409b4819824e22b404e82b30cda1f8c8298fff155a032c54f83a31efe226456186b310312266159866d013a1f8c82984b701361b0c5ea8d6b113248642b086f10bf6327a40cc8ad1406272451b8127153e19b41598535096e1f8c278809b11662b0c5b0883320e2183c059861b0bf61a7c62782871ace1044204843721ea448c0d38e82856712dc3f1866d165e482c97586190566400a1f3c127115a22cc006866d107e0bcc065921310320f9c5548a7915a22a6c51789fb242e0e1c45387b505ea262c48f88290e063fb448c498b86763bbc527491f870e219462387610d66214c55f42f580320bd21f3c00d07ce20663369213107e156440c810b18dd0f9e336800d242622b417980cb107e049c2f483b307ce247c0a1882910560c0c4998335067225e489c83c10f6a30241964979a0c2328c5b54933a4860e1c3958f771d76226c50887610eea24cc4bc9144926741e482d8b97119a23744708c01124a249c47283a71451050e48f92430cda484c41f872b10fe17a4499833b0672050c8a29297148d050e1c3853f105a3ddc50886b10d661d840a18a271e5a283a499c91f24860e1c3369213107e1cac43f85e917263ddc50890790c361d843ba8c871266050c4bcc8531549050e75d853f172e050a499cebb2486005400b9145128614fc0a1c1431fb5247e3369213024e46a4093883f1eee1d843ba8a9710a71b0c42943e78cda22b41799213019620fc5568f832272247c89c87b50782049c4568a9f0a7e280c51b883f0cda1c0c3808919043610dc10f914d07ce29a4634899a923f1ac43598ac302aa214a48cd1390f6a0f040cb853f107e21fc2f488cd0e061ffc10d823518c1214e5ea855f0ac2247c37a47bd9f020fcc3fd43b3a42620fc53789a513be284c53e8a7123b243041d9819722721ed447787bd1efe214c414889b119a231458388db12c23c6a3dec33b0f79214e78688ef1efe43040cb8a1313be269443f889b105a300435f896f1606369407a87bc8767284c4d2887f0746229c3da87e52182065c477889b14223004583893312de25841d9808905ce276478d42f38cda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe8c02180ff065d3cb6846831313ca082c1d04ed9868a3d5c10a8ec91076158c48d810d0b5220d2764c83b068a158c04c81bb045a3c7a642c5411f9a15b464280d901aa3f7a5c0c55f1701377e13e837c875f1f541d788848d7b1af46ef4e7b916620c484a4e6d8aae15540498833085243f26ced26b15a93646862913a9a9b1bd43798217085601f2682c0ef0c8e1632651ccf90d4a42e443a84e70f5d08661578218991340b44dc4c6f8c3e2a8a628c5610abe024a60fce6d0f5d025e3dc8ace812b2ac455988e91569024e0498097012a000a5f2c61f15412f86550861f15752df635586a90a72179a5b7cee10b79289632b8ab893c316fc2d949d395da3ea4583499f89a2330a4cdc88315ad26261a18e56930f2fe45c586730c8e042c60f498381de01f24bcc5d31c7925ce4598673114925a676c8f2892a73644352495181da175c7b6494386820b0c67d8a2c91fb2c143db81df16590b5600682d523e61d7c3ca90b484df43bc137469f800619dc7da466d8cae31b2186c71313ba10a43368951209e124c34f8e7b0b2620cc18648138fea0f623f4c5c9138d1b961e0800287c721e43258d50864f13ac2c44045916e011217ac8390ab616da147c345062509862c4858d09d61fa2022c39710f20984022863b0c7d09861cb887710f213b401a801b04c2354403e8f2f018e4382130c07703223532022c39710ee21e427680351d920a9467d807d254606440f68d4c807f0e5c8809068806b0e5c43b8879168a2e343d4818724da083c18340198ce6341200bca870ec62a2200ac6270ee2218a001c47b217a006400b801512a600d48308ca305c6454c00183a307520eb41d58973066621048a2803f1e1e25a4022865f17322594130899b1e5a00843f68c3118ae1b94269881316be1492130c2e322a6000c1d583ad0032005c00a8953006a328c1d1906107520ccc4209145008a197c5768935124611ec85e803f1e1e3c34757826110261aec6088265051e265a130c019002a005c6518003074641841719153075225cc1998841228a00fc02286531e1e25a462889d3263d011601f82e3249100fe00c8015002e328c00183a320c20b8c8a983a912e60ccc420914507560eb44a980350fa61f243df888115da204c17a8935007e2894799901b0a8e260c359882d017a3cb47c88fa91f0500fe6518019002a005c00183a320c20b8c8a983a912e60ccc41787c910261ed43df82f51cea367403c931e8007006400a80171f320b8c8a98045007e2d8c443888516ca0bd413088fd228a40244b4800307c61bf42208c4713120c9c4cf43e385c63e6400a80170032454c5b18887110a2d9413088fd228a40244b480030faa254c01a866115da0bd4022803f12860f8c4c48539064e3cdc4cf85e1188e448c4c386bf0d7a03d446143e385c6454c7cc83e308f642f444287d516ca006400b8015006a254c4438b6304c223f48a2866111be242c804896911ca250c455898712f24bd44cf497986723dfc76b81cb18020ba41eb48fd85c6454c3ea86530032005400b847b217a01144a9803520c221042dd8c6f0b8e172c29e85591312261c4168a2500921bf432e819e84c30b8c8a98019002a005c23d90bd110a1f54443865316ca2d8c0228953006a418413086ff11fa451442085bb18de171c2e585591312261c512865d115523f600b8019002a25e44cf8f9908f642f41719153110a098437f882b10521f543da8b6305ea2d944438def008a254c01f8943006a4024330912312d22bb446f80bd000624d447e8ddd01f622ac4c48539091a452c1ff88b9189e0fa47c18627094525e67cc847b217a0b8c8a9888504c21bfc4158019002a005c3ea88870ca62d8c17a8b65008a254c01f8035231a451480486610b4225a446f80bd000623f407d8327131222ae024819e84c320a47cc82e322a6006400a8017110e194c5b182f5008a00fc3838261133e46348a29009088225a44c48003064d09867cc83e3105211ec85e833905c6454c3838019002a005c44287d516c60bd45b28887008a254c01f8943006a22ac8a28f7f20121104330896913122bb40018539091a469c1ff8f83189e2b6c13048ab9f320f8c414847b217a0ce417191530e0e20ac00c8015002e221c3298b6305ea01144a98943006a418465188410b7631bc19985c70b9615641e18989130e4104512843b009244cc7c18fcd1fa2453c0ed8c850d411e8e08c87d30a021c22193c5d31e710b8e00c8017002a003451287a31f060c9c171899f0c3e27823d1c019002e00544bc898308f642f4589876116de2cfc40981f91bca0bd445587a324da23e2589c8ad1afe0ecc43b4979802e006400a8979133620fc4568f9907c611ec85e833920c2006400b8ca3002a469c010833305de0e8c1e88b7d07022d144094979802e006400a8b13133e00344bc8a2496272f847c182e3864e3e641f1800d144a11ec85e8019002e00544a98943006a41846518973107e2e2c8a28b5717ca188c3128339070e2c4c1d1916107a20f4c56d834305c630044c381c711c92f9600c8015002e446a5f0d061194620fc19983a3115a11ec85e8f9907c62f844098b7d17ca0bd25bed1750f6e322462b49798c3e0c9c88d447b88f6454c117883f12f111ee8308ca316fa11ea7c8c5470cae36dc2ce83e5094111ee00b8019002a) (q (ReplayFast.packedGroup 6 0x1f8c3af42938bbe35920c9c83b0f2603447a387950f161d84361834525fa41641a28c83032609be5688ad9155a215455c4193868a216c2f18ed901c63e54189415995b21b844424131908227c450a809281a31e5c098829304de154c0c9891f0bf63d1c3ca86c3195603bc37880d101263d5c58e8317030a0c8c4d0861681a303bc2a9815913ea416419280d08527158400687930f1604c42f48f4702d61d84149803b0dde169436a8aad13622abc50f8a710f7e220c12a889b1d7636aa36ac7610f161e4c7a3816b001a04c42b0829300761bbc2f4853f172e1ef453f8ad91676226c75d8fdb160e25bc4b0889d04aa19940d385a125121b5244ece8318da111c36ac6ff0da91ef629f8363172e00ec3df8b63132a3a243de87fb0ffa06a416288e5117e257c60089250a4a0bac22090b504451bbe4e086ee8527158400687930f1604c47a3816b0ec20a4c4e089fb0ddf28bc5688ad3153629e443288630712189c60083af155216046e58d0111c917960ac809285271e4c00681310bd23d1c0b58761052616965378a9f154226b450d87bf0ff6218c75d9196852700343c981311e8e05ac3b085a5134a284c53e8a7f0f7e220c432889b0ffa1c24442829320aa3c522d2c7610f161e4c2f4800d1eee2b645018a370dc21fec44182550e12221476e83b1176223947c084411dc515860c987970bf600347a387950f261e2c2ac86691bd6184c0c088bd2155157e10492b0894f16dc2de85c708a509be2a984b9084609ba0c9c7970bf6064c00d8561094d064e3cb85fb0326024c2af84a793d218fa0c9d1c30aa618fa098c1311e8e056c337866b03233e0c00141319e8e056c0c881311bbe064c30a84b71cfd06467a3815b17021e5c39a84a70126153c0c8856118ed129e39a920b096e18640c3816300fa129c04945818a7e0d8a17ac5c7143104f641388630ace1b62021c82f066207cc2b140218bc600844588dc88043010c010863f156a2b4c09e90091552041460285810ca6385c17a85bb10663e9421b8e6308a614640f88b2b0ebe2b1a2c0c88715a504f65698021153618fc55a854100862a2c1d18b9501e6041455484410cae1692010c5dd008620ec1a5885b027a160407684850b1e1554010820f15c61c9209ec5dd10760d2c42d813d0dde1216076908c827b0d2c59e8abf008617945548a8b15a604f47de8956827b010c2ee883b0696216c392813d090a394a2f2c10516d512164fe908101c233da09ec5570aaa15fc571802080871794345889d10be04f44608aa9069620ec2f28bc5090a2ad45b6864115a6195c02148c1869620ec2f281051312158c50c8e7e827b0d442f2883b178a04f455a8485918218fa09ec89d10be31f441d85e514f22f141a88b930c36187c54d80ed1e5a164c242813c913b2b4445b889c9aa321e43278d50a1fb175448d50e780f234243824ae3869e2b8a180c8b7060218fa4a9c5590aba3e9413c91510262439c69248199032143c4a94129825229527adc77d1eb543d6229850b013636927e3c6850fbe239a13ccfa504f23f1a877c7e30fca000a354d1570d5143ae2a88bd48fd320e43f450e18d8e45fa86dc0d3212d3c8624d8f209dd7469c77550d7a552400a7b5c09b01321fba018cf6b00624aa437250d3875229ca867ca6314b2472c52e500781a2024a018c0312006401a866c8a1037e227a083ca6d19de29ba020c107008114d629a8aa0a1870d3c1894efb9df62ac2759cce31d66230a01fc3971fae0df40638183007d343e3878d0ea183298c3b58a60a17b0b4c11650b58d7e20b40f08706a12b299452b836114c541c65458a8925923b3243ec64510f938be65892131f4a4a42690cc791901336e3da8b0c990f0e7c643484990921bb21f3d0b907c6153c1f34c8f9c5e3da466d80029907172469046999b5a3e922e8c5d1190620e41a88715191e0414602898925fa158c0f8919b177e1a647f085b699af007c3638cd6a0df19c42295067916e0f9c43b839f171941867d28c80a0b70bec40f5057a0b60e741cf8b8d20ad416e4568876968b03a45a2505799f235fa5a2c34306250ace01a879321722d140078193056521de43b88790f5233e2829c0e30125400e33b90028ddb325c41d8345141a0f9c72f8bd70dda1c92828caf1062140fe41c902d9f4a20d2801c67900053ffe4728929141103760908123016a0372405c80b10121abc0d986a48fbb1f6c3ee8002835f06c40d783329fab1f047ea87fa880f230c2038b069fc320cc7efc7590a2a1d727e3c8330ab615643ac875f09c612ea7dac34506220c4c518837d107203c42a888109f4b15742ad80929f3f06fc0014f9d90664174185858d09d2163a7c1c3b51f8d3db604d925a9bab22dc2ef8dd49e730784359861d0c420a447a68f1d0db90a463bc8290876742e41d983e29093212438d834f183e19dc33c91d51f31307e1f388490bc63e1445190d30fc6143c68486951eb2153c3248c1e9e672a2c5478f13150d37ce41d8d189997322c5594c879a1221da5edc68700052c566778bdc93d317546c8858d1c72039607280928e6b321c58a809281ff46ec5e3404391764a846f985e3117620ec0218887110643441d187b5065a0cbc07f80930d92332c5b883f905a61d5c11687611ae209144f480790e6a0e044328bda808720ec6bc888721a2) (ReplayFast.packedGroup 6 0x205653b8a790f6e29d43b1920f0ff623f42678815165a1ff42928af716691a7e5368ccd234e415c53a883d115a19cc44f9119221a0f047c4869f0b7e483c2078a6e806322b40184ccd915a00c45804cab907e28a2641c84b1b7131f67d28c0513f208a47704c778a8217d42f98d170292021c250437186e2083c0734bf59b9e20b2018c83f00612e0e3148b8181b215ba5b7c6272326313a5b5ca11002a30047248fab11092d565aa8b3d9f524052598c3ad1a012ba63e3930e8e671ccc7e64ae383e21d62514c8ad07f23da450cd003114527f67a38d4c82a33a3420a404180820544803450b8a76142c338857693f3172c70b49f588ba15b2454c8a91ab927c60738834852301a414849e98d663f52350c0270d4126de7d28b6e9343039c4f4498b83724132192c0e7064925d600f90e0902b1aec6a542d185a22052478c15d208d20667d28d968e8b314492742838c8a0a0a050c00d01411a1e7d287448aaf15448c344c7801a43a20b3c5551c71039e2aa81668127039c049415782ae024a0a8c151012505760ae80928213042404940e181c2024a06fc0df0125058e0b18092819f033c04940c98192024a0b3c5570125031e0638092819b033404940b38166024a00ec01d02cd006e00d8166821b006c08640e3898e210407186870d0a2efc47840e3898e2104071881911e30cbc4f89102913b0cdc7af481987822efa071c55d18ca0274071844f2212206467940e3813a157463291c901c5206610a822c8fd72b4453480fd151d1ef652f861f14b51bf6348838714e6187c53740e38aba027404d821b18ca131c420832f1b6216f41dc84370ac608541888c650126425c071905723ee0e84216879d0d621c1a2aec4c7108226240828c0507820efc6d88b1d045a4a7404944c7908220cc2a8855d1f4a156c2638331065e08145fa83b923ca45c47f28a291eae173c4db88410dfa15ec58d91f68b9f113c2e785ba8dfb2cc4216857b0df2203c7e3469f915a20647c244c79f4a15440828c6484f33db41e182dd04f111ee104825104a61c5c02a42d5907a16ec2dc86870d0a09e20c4c51f026b070c35340d18f26064c09a8189098e034455c8a9f0a821e2c2ca8ad1146e280c3b0869f0c3a1014354856d1986200c3fd8a8f07fe29a417387b50dc21f043df87170dfa19cc3de87eb05aa065c5cc89750ccd0b56361847b04f20b545c347eb8a5a113c24447bd8a8218742b684c90be51bf6370883d0fd51a7e3c9878b15a204d40688f4702d61d8434f883d0dfa1ff43de83a30fd719cc69547bd8f261e2c56881930ec2200c28f81350312131c3c98ad51e8e1ef41eb81c30d8619cc3538cb124da083c7d247bd86720cec5348a5301d2425a37ec7930f162b441778a690f2a1bf234fcad1157228dc50189c915b21b840ac8f050d3e1ff2263c793153e1e2c56880d1157228dc50189c91e8e05ac3b084c715b21b840ac8f050ff61ff41d6840511b5131e2e387930f162b4454f80d1157228dc50189c91e8e05ac3b08a8f0d521ef433984c68f7b1ed43f287e30ff61ff40018521032e236a263c79301a22ae43c58a8f0d5220f43ca8761114e172c26392010dfb085488a44c78f262b54529833b0f160e8c56886fd038e0f5c17784c68dfb1e4c3c58ad10f821f0c52983a3146e280c4e48f4702d62bb45838fc901fa131e2638a688d53150476244c78f260ee410a8606831304d42df81350aa2064c7a387950f261e2c36189f90852314c45e86471da2062435444058a821874267856c826b1e4c3c58ad101a22ae45568f47026a215456c883f0a8e28dc50189c902d61d845ab84050b3e309c2d086530cb22a3c21b84c7153e49fc3da87c303422bb437e8a7c898f191c4bc84291cda174c53480530fd510163c98aad026a294c07a80f703262b540688ab916ae3d1c3c58ad102d61d8426383a321e20ee453e833b0f7a151c51b8a0313922a7c93f87c315da482437e80690c3a42d420247bd8f261e2c5688f470d8603bc13f9097041e29a48fa8316898f1e4c556813514a603d407b80f301a22ae45ab85470f162b4451b8a0313921d8442a8ad90f7a1fec3fe8f0d05ce2bb446186bf118a1c042cd8b9912ca131a3decb570a8e28dc50187c31a562e64329900312ca2fec2638cc321c629a2263c525098e13442f941358f26034455c878b026a3d1a0a3c0eb0c8e2e0a09ac1d1155a151c0b58761028e03ac32385d70b2610a45478441026a03cc613413581d6175c323859307fe04d40238468828f043c556854715a228dc50186cf153e2d5c42a8ad9028e3184636911f0b3a03cc2f0844511e229a49008cc30f863e0429287bd12c203e444e48f180a22ba244ec94711e2105406d85708f7b31842a38aed199a251c72385710ade187420a4147907e2d5c2a38a3714062724329865924fe1ed43e18d2b03422bb41d18a7d0dfa168485a8ccd0012051c05a8eb30c3a15ba37ec4450dfa20b4181830511851d7e2ef8d668ddf17546b346d59106364c91e4181831606046ef469f875a236a2fdc0d31f9916965fd8a848ac30c8c1fccf6907821a7a192c64713d107de10781f6864722c441b8dbd11421f94801427f93ea35e404941938d86064c41b883524361e5c3ca834525fa41647ab8ec90ac6033476c8093244a0fe413f83bf131638ba13fc27f1f32))) (q (q (ReplayFast.packedGroup 6 0xc5a513c85f1256337c006838f206a327a495c8430a0a3b846e78a0110be24ac48f871d1b56327c86080ab206e3cb2495c5051dc2280429c8dcf0ec2217c49590c11d8a289c6d58f2d075a3ff444283d70f6a4092513c92b10be3b142828ee1140214e46e78761071e28444338ee50c3618940bb85d3193e154c1ec82e1103e1ed444187010ca610dc3079295091124ae495833b144e3aca495c22f03c6373c7c28a010fe24c2c6d5892b075a2d547a08eb300ca01641c781c91ffd24ae0f18b791f0a28043f88cb9134e370c5838f4112563ff47ea4b55868e141477085eb1401289e2828ee114020cd42f5c051113214e42f08d6909260fac06f93030271145e33890a08a0f210433a8f3e8a0b1414283885f19be145c1d688870cba327c2f58e971d651d4e430856c8bd7141c42f8cdf15ca432c28b83ad110a1d4c3c08def0676269c835451790be141c66f81e31b9e357498585050b2a3e147a08059071e28444338ee50c4a154464f8bb10cd216fc70b85171e8a3aca282c50710be337c282845b1b9e2de47c28eeb08823b3c4168e351caa42d42f891cd16562cc46138d4715da02f449a88c30946100c1f445078a0a217c57290cb1b9e3e14500800d193e22cc2838eeb088220b472a88c5119a17c46138bfb208e1ed405e8659114a3d048f583a3071e072419d83d28a0f280400cc8b321ca00647e386e48a0b217c28385050bd6337c0068c9f0a8216fc77245f18e0e0b1c38045eb9b9e141c29e8b791f0a35740f185eb10ce0a6c1c78f4100fe0eb4813888720d6194c4fc8eb28bd7217c57290cb1b9e141c6ae9017193e21840f1930b0b2a3a5c759833b1e8a41e45d88549875a4a0a283c85f15ca432c6e78b7914021fc477584410a8e15242a58c9f001a395498588c50e0e337c16387531aba2cc43c08ddd167a22fc0cf838f11ae219c025833b16a9141628288610b2a217c57290cb0a0e3b942a08c9f001a3a5c3348cdf1d660cec5138ef48a0f210428288610c361654415853d10be3e14500851721123e2477a8cdf001a327c31285eb0bde17c41b4867311660e8c1d283a70b661a944b98f41086e147c3da85069deb3e2483c8dcf26162de46ae8ef525020ea49418f5ea113116c42f88410a0a186c6e784c719be357480b8c9f0cd2491280bcf850c4a17ac7df8887075a3d027a2c86120f2373c9858b7914021fc46ae88830f9237344438781075a41ac9698b54944f217c42085050a7a373c2d985b7086e03cc38087b50342337c3a98b2b0f0241ac0e4817b0239141629e885f1b9e3e144208a27193e1504772886707020a6c1c783871f1234747598f450ca616cc21b87070e021ed4163850503423d0432e8cde9e8b217c2638cdf188641aa68ec3431e89145e42f8ae52196116c19d8eb31c2e145c72c4a2790ce217c0068cdf16f23e1414d838f1a3a3acc835876b165637bc6218a27202d41ae42f8ae52196373c19d8d5d26162de47c28a010fe228ac55e8b07167a16bc49583ad038e221c84483d695cb41ac84745178a2e2b92835d06b0b923baa847caf7140141ae41d84411b9e3e14500885f117619048358bb71d66430476285d500923b9431f8c9f1c6231b432a86591e82087c3835081a006112a826c0e102712f6e3428bdaa08f194c42f800d0ce6327c6158eeaa04f1dcc6218def1e2a2caa796cdcf26162de47c28f411e5a45bc55e5015a18a40ea807c8b319d6400c44f4fd585e20f5a7e2c541081e409a7c4ca770ed629d27c2c77f0ee22af27afcf850ed627dc5158f5f14ed3e164f98a2714ea3d7e1d78bb08e67187c3994f419e822af43c092549e831dcc3b592529e5b1dac3c08a2b1679236633088d89dd72a9c3b58aa49dcb2a643b58a969dc32a243b58a869d8b3b148f38ee114d20ce4865883b1db13b868608ec506723b848654dc79176371a770c83b23ce3b6645d86409d8b3b1486083371d653b16534833714a53ace526876b149538e680188a49c5f38bc0da801a9c5f48a40da801c9bd720bc1974dc985f2423a6d8c4e9085d36ae08c87d31f892d562d78b5480db22e40364d978b962b926aec7d316b502ae32e80aa9aa339b485b43258dea353410b820f0649352e0e383d69a0306ec0864cf79afa024a320c5e316d9041e0838d0b0c8130fe45d86ef90760042320cc3f14f220ec377863f14e629bc08383450c820e047e88a7d20ae22dc53f885910aa17245384641868a30fc53c883b14da1bbc31f8a73020e2b7c8dc81f9041e295c2b180fd148219040828a7f10aa29c261fcf41020d1bbe08386ef0d8632a44588a7f107617545a68a7912361bac5398855187e29c2377c107107617545a68a79195222c453f87bf116e29f43778a5705de450c53b4561907615825a6c70d16991bbe377810699e7436484b8f57102b1b140494107820e20544588ca893b335444ec90b8999b154c77289a90c624b4240ac1070baa2bdc8e78a7d0a76041e41d863f020e29fc5398a6f102a29b43368a710b922bdc8e78a7d116e3d744e348158bbe205457bc8bb176d20568e78e5f14f9041e0838345106e177c8074107902a041c53e8cab0d3d041e53a906d020d205653a863f14e629bc8d38a7d0c3e29b42078e9e8a7722dc64b8eea8a1b14ec04d850d22091a7e34f803108b600345399057102923f61df883f2279) (ReplayFast.packedGroup 6 0x14b422788351f6a122c7f084eb20b909e61a28ac310720d5449e8b1f086e16cc2dd81050216274413c8f1e8f4b232477d86570e873c4c55c46839566187c54c45358a66109c24943259abe2a4a159c0ed11510a3e7e8828f1f990a4e1598ad3117632a41598ad315ee2a841598ad3234e2b6445d82930b92338431f8abb0c3e283438681370ad90ace14982b30baa178c3d242b3864a211c3f8830d0e862b1415986c305262a445358b27041e1bd437c884f225e0c440c785350afe03b46c88a5504e6012419b81f70436318a29ac6c30df2007c749923f1d4a47da192c8470fe20c343a18ac50d862c9c192863f0a690c960738683064a3644427821711521be421180928a6b211c14985351236211442787a50fe20a4c5488353146a2aba593c7f1061a1d0c0c98ac4908f32a442349099212072a423c293192e1e9641d8a5514d62a441a28bd703f203f2159c8b705651d0e3f8830d0e862b6445b83e68e4b1c9448d47438d9e217c14987f10e4a43f441b42939a162c9c45d88b7158a2b64569830d170a1dd435985df16d21b640fc83ff10ca0e041888847109e0d448278293091e3ed43a187a4970b1dd47bb810696f31b2c7ce8093062d2d863ac875d0a2a12ea389c379076e0ed4001453b813a0264344430d861a14ec56c8acd158a1c4c1a780908e272b4c1868acd158a1d8c5728efe8a771c4c29d8aa0861b1c4c55085d5107647ec3898aa10baa0c345488ad310762b346b9891b155e1544577c34517a11fa607b80f515dd1c4e2b28ad316c22b643f48b850e2a1c4c5358a9105de20ec57e8b7914a92e165698ac5159a3b6c72f8a9096f30d145eb81f918691fa66ea87e920ce2abc5628ae5243d2d865668ad30eca1594431861f16c12db6049831296ab2ad43dc8ab2931f263c36e4b1581ee3a1a371c6e30b1d2b965728fbd048a2b4a572cfbd0f6e09145664a2795a21edc5654a0185462b4a4bfc5d5170a216a45ac34501211cd613a839306f9044641d81110aa620ec7298d7d0e6a058c7c186171e96000c8be8c94851f034c1c0828e916302746d048af815623947d58efc91530c5410b8b9b0625227e32a8659117d21a63e28efc8c9f33ec1ce864e902b1b1c40a464f99f6085c327831690af108c37c464f99f6085c3278b8d0b0e1be485188149093400c8f480028ddf1b14084467d95a2401456545d18b9220e42e88f5d1bd117462e485511a0a0d4c02a88390ba2366c2dc86710cea45740018345178a1c94114913d059e0944108820700fa107c08445d18b92246c2e4855106a6015442785d122ba162486285070e4a4aac7588229044e46322e8c3531dce0fac32184e520de17242a88d05175222d47ac43538b9220e4377835300ae20e42e483531d0a2db445b8021048a04145ca85d10746212433e8aca90934a9c96e483795b22b1409b8ca68ddf3a1441c83510e4a1bb65d68c7c8d431f0c80f4601819e303a2b0c2dd0c01141644f8ce520050c8e8ad90cd19ca000a122c8b1176e172412285d51526177c54188b10ac22a9c5068323155a1a846f9870d14ba2aa487f81e4864722c42ea8a0d234e415c4244245848a22c441b83bf20060c8c8d385051be60d2460f88568a0b22c419191a70baa1bb2191c245077e0f0400190031162158437785c90baa177c2f1883710d2424c083887f19c200348f191a3172e0e1c19188a9156a293c4fd8a2f0a0a2b1a454d09d1a822aca434cdf322da479c6e781071eee2a7c6348c16904b103c220895708ca1fcc36c46ef877209120afc15f15310c8e5448d4115150916191887f0b92175467085e311623c7c5068345172a03cc660824503d608b416d88a50ca6167a282c61f16b20c0c64283890ee621a2191c3230b9217542ef88b115062a4c37786a10a0a363455445058b920c8c55388b1106e1edc2828a188ddf0c8c2e48aa711622ab48d38dbd21fe400c282c3230b92175454985df150622c42828aa9234e2ab46c686a195ca2c52282c5c90a0a2ab445482db1e3d14162e488b1106e177c54185d515260c8c553876519de2f7468c8c5714b9093642f8a010a0a3b8435090cb049a3a44759424d821e14147708a0110be1a8486587190ec21bbc45785cd117614e45e9885d104a206c1268d7b0fdd22be42f86a12196280445d885f0d42432c08785051dc228043b087190a72177c412885d049a38da377c85f0d42432c50088af0a0a1bbc77046a18a0a373c5bc8f8514021fc442f892b19be003464f8a2716aa4304762930b19d2333c772861f0a823f445c9856d0ade20b414d8c0100d623fc4bf894b1f4e0f7c350841503b63abc3b589b309fe1f5a667cccf10be289c4958cdf001a327c2828ee11f0a280429c88b30ba635bc30d86a517f2400c77582b516ae35a47a04d6f8a0a3b8466785d310be24ac66f8a01116614e40878a27001a327c7c28ff9130e3bac5ab8d691e820ad48404d698a8e196407b859e999f289c674885f1256337c0068c9f0a0a3b845bc8a010fe23acc3998ee50bb6333a674cf8500fe02040418f40999f217c4958cdf140222cc2828ee10a721d84674861b199e1a9441890030fc245544504ce9a4c6219a5aaca010a0a3b8438e885f1256337c0068c9f0ec214e44598ce91b92206c80187df202a000c772861f0a8215bc06988671ff20e041de83791ade)) (q (ReplayFast.packedGroup 6 0xf1601d803d178e0f144ff80e113d6217450789e701c227ac01d803d1082263400689ef0c3e219c1c3930b0e12277c35886bb0f6a068458b883513ee1a144a9498d80b227cc07089eb1082283c4f383c510be00ec01b898d007a281c45e83ed14224c2c38586b1104e27dc3c58d1b00be27bc4ed861f1fa22fdc11f8a3d070240a40fc831709ae31d2507c3c513fe038401189eb10823284985485d866a0cec19c89d70dda276a233cb0d04fa46ca1f6c03b007a4a321e2c153007600f445d83c4801f085400786fa869322ec361819323de206c29883ed0ead03860708039007a119c4f183492246279a233c03b007200f43838827184d0d2601d803d1d820d221e2d28d13f50d265e389f282a7091414940e193de151c76740a990661b1c36280e0814b09f413a815d02a612bc03e40a381361c4a041d1a7156902065128aac80ff189c6dc405d80b20094751804e80b7016401280371611016602d805900ba01fc0408083014a28cc5178a370692288c59d863f0146285c76083c51895028e1a48a23014a28cc31f89a907fe34f450f80a30152110423343499a7a287c0528a33048a28ec32b83490baa177c50d8c6d142d0f160528a33078a22545074349814a28cc1228a3b0692029451983c5141e1c6c5094349814a28cc1228a3b145e28dc03f808100b6020c02c805d078a283c1a48d6710ba494c45d8c16945f02945198a2f0602288a517c0a5146634f48d38a2f143e091442a8a3a9a7b029451983c5141e0d2469e80a5146620e403f808100b6020c02c805d078a283c12288b71176172451d8a37145e35c478992529a7b029469e8a329897494c60bcf13145d2f46077924a945720cc7d281eb0de928a629880029417193c2c8842b1e7a0c5a424c8b3201e33ac3ef8848923f39b471e4843902a16420abc15700f9029e30f8c4e814b0f145078341014e029220cc44f198216cc1038fa4814b282c1e28a0f0682106405180a50246034c1898419189514d61a0871719e5123e5ae8d5e8833106419d8a0a88330cd4053c3c5141e1bb450f8843014e020c040807f00ba0164054805b0a6a20cc4188b5d083236142f08b1124a6123c38e8a2f123e305c4018a23146e1d8c42a8a2b145228ea247c0511132037c1f783f5091d2d765ae820701cd14d61e28a0f0dda36141e28a0f1abe106406986ed143e286c29f80a70106020403f805d00b202a402d85e100a215c41ff8c490c3614d49298bd10e3a28bc4018c171d121efc3b18a37147632ac5154bd180b6017403f8081010601641e28a0f0bc2014429a9253014e02a42f58493145e14cc4018c170ec21c1451b45358e2e14d410a91150df5106650d83c5141e1bb450f8083010201fc02e805900b6425c9298bd1083242325e8ca1b142e103c71f44198422081c2f080511ac204e403e80f3260614cc20c8bd10915357e0768b5d042244c2376c8410dd932e66ca8d74983f12d400143c5878a28cc19c8e1d03f20f1451983390146029483c8381062e0c4406983431abd0f1660f83c5146e469c509ca2f0f7e3a221e2c3c5145e029c05488010f7e307a1e2ccb9066e282c6e38a1b0c7e288c7e8833714160cd41178381078a0e1c56f8a131af60ee451d9009143e2f4c0f58c04997308bc83c8cb907020e1c1d18a131af72b7c78f81eb045a027416987129adf106c2c44d5f8246282a60bc0a70152305a68cc8b707c5312e1c09078981b221444181a9181a312c5768a231e1e287a625c9ef1e1e27aa606c65f0cb62a8a5d2cad91ce2458a5d1d303200d0b963fe873d05c90bce36182f28a073abc10e8bc70a0611225b3cb670c4a188c4704b6790ce218c1c7877f11c120de2e9883117490c3603e90c517450a4e1498c0d052620dc5b388bb061a1b0c0c991da96cf20dc6f98292906f20ec14988371176312a41bcb67154218fc55d8ac515a60c3441b8d1907ce2b6268cc61f193920de5b388b7106d2d9e41d82930baa2d9c68c88b715b20a4c38a8ac51abe2b4c3ba830d052621941c091c11af2024c8614d198baa20ec68c88589abf17541498075917601d268cc349052533be2ea883b169933a633a800299bf2ad47e88a9a999f2a6c654c775152d329e4598c958fb21412642c6bb0d661a0c3c58a970c3e2ac2282c83f0a091b8e41986e2983f091451d4c178eea200a607cdf70df50f861f08e1897bb3e9c2b94bd3980a2be472b4bd1886e448a5c2c211062a2c9e6bc8092963f186c6524a35867629523a2cc510e8a37ec30b4a2183563e92506cfa70ada0f7c25047b18de649f43d8493d9eae1b1406f48c186e2193c510484f81de2e3227dc44909f614042f948478d72410a422c8cf11ba240c46383df1f4d05d60ba817902450386070858e901b1dc48134687855a063c03e41ef9a160a4c0f7899518760a4c31f8021156a2b4430f8b93020e1a1c3da8fbd101a20e47da8395068a2f5c4088a3110662c32406c63f156a0a4c464883b068a204480d887310191a1e441829283df342c61d82930c7e07bc4fd89c1145e299455f8ab515a2396c359865d0cb6187c815931911ca300413cc38f10cd07be3298d0b052618fc3d281ef1a1630ec149863f0f7e3c4c558861f1726041c1a28687118227444368f1e83df177c41c8d0b068a1a1c13c81071182014c5eb89d1146207bc78f8e7f163e) (ReplayFast.packedGroup 6 0x19045eb4859868a054c558804515720a4c41d88b50baa24cc42c48b582a61c7c45a80451572297c558883b138e0e545dc89e50d9635f413e8873161a17243da885911763d9c55a4bb982a61c7c4e38381008a20ec1878bd7044b054c5588ab91076190445d82251569271e189831114620df405180f10306006c00e80de916b2acc0228ab902a622d455847c58f8a27ca38fcbb90106054c41d871f048a271c2ef85c905263634542471f8e3e2ee441d88b724411c7e38f8a851772020c0a982450b920a4c6c6caa30f7e338a5dcc24505262ae40a98ab11e26225455a4adf93d61a82499c8bb1265178e632903e82a7054c5dc85e311762ad238ac6c71c6d178e3df8d8d0bc6297c1778ab91002315c74584d30e2a363455c89b5110a2ed451d835115291d7e4f58a1e8e2b29242f18a5f1772342c542804911762ad43df888507460cdc8e38c628bc72ee43af834f8bc6015445d82150e2a0d3c12b825b059a3ebc56f45e39076178c8fd4d8d916e2ee65dc8df31b1a2ad46858a8510762a8c1a28bb71ae62acc32085d518ca3b242b190ad1d2f03345ea4e939ae62a8a748c673114d3a264398d7c9d0f46c445f4c5b9e52074c62d88bc9d0b3c6c43e4e678fd6294a72fc345042e417a593cd7d164d39362ea8af6972b39343f186e495d72bac5ca45c381ce20ec2e183451ace395693781090ac5394e0ec82008bbb20ec13e89f086a317741a882b29be337c42504e4d9b020f0a724c0e70b21155e34285569c7f154474c4e3d8aa2320271bc6c52606010a4fec6c313f938a61038ff09c4f0d348bb4ae187722b845e04e1d81261632159c0ed056644bc0734e19967627ca70bc0ed069a176c0288c0721da04e26f8c93513e537b6076834d042a0c526dcc42b1b7122a6045892d05e117162a880ed068617144544cf38e220d0467946e5877e1b924c3c5bf130d37a61138eb09bbb14dc277448181de2054240807c857f20cc15f80e69bab085438b8e409b971b0c5f386f89b9323947714dc7861e1be26e2c70f1c8103e607c89f69b83176c2c944cb86760ce45258b5d14c10ae6365875c851b16fc5564005800a1efc12a8882800b30dc15c8b63035227bc4ae89f30f7e240476f886510c605f414684cb0bda27ac002849e85731efc3fe82b910a11d160b18744812f2b9404b4dbd8d8a1b1c06f493d86821c5c49e8b109ae335c4001485d842a0d0442e905e9b731e7c37d4db7a0ba36ca6d0c4d51af5361614b8d7b82fa27ea6b8c3b71ef1358612688629abf40345624097812e2b226acc7c323ad16d613e85b49a7b0ab410583431071348e3b9877113cd346e8488a1113cd340646388be99d327dc4f34ce392ae2ac2650c8e513cd1e9641890c5064e01f2172ca6514ba215452f40599192195c3d28ab4806f00dc02c82e496cf01645b34c9780b240a2422c03700b2211244fc03700b2227a63ac059232d1cce02c87328fd300dc02c87e8901b01644064c5f806e01647d948af806e016445746a1806e01643504c4b80b200dc7904b3d80b200dc59e4b6b806e01645b5429180b20a4260bc05919c5300601b80591e7101c602c8070880f016401b840693a700dc02c89d29763016401b8f90975b00dc02c8f4c915700dc02c88aa9733016478e4b3b806e48223ffc03700b21ffa58dc03724fd2c5e02c8fda8e9f01643a74b0980b247aa583c0371b812c0e02c8dec91b700dc02c88da890f00dc243499180b22642576c0371ec528f602c8037176128ee01b80591c91067e02c8037033d28de01b80591b8928ce01b80591f5528be01b80591b6d153601b854c944b016401b8f52944700dc8194999806e01644cc4a1f806e399a50dc0591d8d285e02c8ed49427016478a4a0f806e389a503c0371be1280e01b8e2893ff016401b8dca93f7016472648c3806e230a463c037118d27de01b8b0293e700dc02c8aec917f00dc02c88be91cb016401b88e493df00dc02c8b9891bf00dc02c88de811700dc02c808a919f016446748e180b22382035c05900d5237602c88dc93d7016458349e780b230024f1c0591bb9028631880a0919700dc46549df8fc225ca4edc82122aa0bea142c5e10509275e1988d010659260e8628983218d26368628ed092a72d3c78f8c971a01239e8f2832c8d331a6441a48a19a4601f241cc0df06250fb655a861f15350f165568c49153d038662f8fcc807b19c4674403b8d8a1e542578be680730e5c5fe403781c227ac01b8839078a00ec01e930b0d621aec35989f713e6064c38487b50072281c3df8c0913f500e645088e723e62f6a01bc03913ae27fc01b8a0701c227ac1e2910c807303844f589ff006e281c01c90e513fe0f1401b8a070072043c00689ef01c227ac41e83c107720efc4ef8bdb00062c6c50183870a6236942df8fd113cd047e3428f10807300dc50389fb01c227ac41e83c5007a322c64789f6806f03844f58039006e00e407089eb023e19c44fc411f81c227ac01c85cb0a0e047a01bcfa5048200dc4ed424190820d1c5d64037867200da08fc0e113d626245df8c048073275c01c89db067a00de1e2803b006e00f412083ed0e162f1c38482e113f627dc4f987b50f162074410870f13c6147c235403993ae0cec01d8037007200f45e3811f21b627ca42ec79f1ab10f161e28a03115a22e450383ed13f5)))) (q (q (q (ReplayFast.packedGroup 6 0x1994459900318c2168c1e982bb07b1168e0e19087021e2df2163c2c70c3e18a44da8d22858f26b44b48a9484df2b6c174838d075609bc1ec408798de2a4a012c33905de00944cf8461010e0f4484d83d7070221841c389eb18ae330c48389610f6a13e429282c71ffa071c0cc819d17c22d3c41f85a314de0d0c0d08f2507720cb416990028b47187c6308a731546167633981a0810f0ce41778461133e009430d80871d1630c462b89e713d6147c430890712c20f640e1819b03962b7c441859d17c2187c2d184f50a423a0c5428aa30ce6171c35345a38b46239256fc961143e13dc2d1c2c516a614922cec33905de11840438c5710c20f640cd899f004a3a2c4f589070396070c4f38c3111062f842d18c25152616742cf84f5022e23941628c628b47147c30d86730d4e171c5408521009239444724461871e4afa043c3a30672267c177802515be021c0d2819b075a06a41ec8be110c20e346618c4511ba244c5d0804908c22d3c2d18ba70c3e26245514ba793122a4a5d0c83f0f6a0ce41778c6304860874681820117de3a44549499f8ef6267a012c0250052090a56fc2c91742330c3be8ade858f0bbc0e58ba1058e2d4a5d0c7f309f22194472838d13cd2d4e19e8e06969f291430f8a48961b36f418a4afd8fca2f6a109c70f0852174c29c891f0926084c029491f8e1e10a42e98539218a247c781425984b205940014af984823e9251cc40f1b05271e6e18fc9167d25fe2e0919892d31894691495381563c14472494f8cae1acc5129319132630842f984451be124ce1768f5a916f3c3c55447eba0360a4a147c5650c7e0a3c2334745800619c46d2471b839e040c09d468b90aa093a0a4c65706c61c342fa8b77029107be2ef824510762e845d381ee8b9b00ac01385728a1b03c46ef40b7816e05b40a441959dba317a022c081008a06521f3c96909ca14320cac107116e0f9c12291a715ca2fb41494045808a02020a9c82d0e721cec181849d092e097c6744081810230fc04081530b9a1a2c0ca8081048a07ba0a9c1950c7e2ab4122815315b21b84787461d88221874627470d81563efc4f94555844e16d2040c345032a2a7c122855502a615040408c6915861acc4c74555832a18fa137c26f039506567268194869327bc4b2426f91be242a0cac349010209140ca845b04dd06562aa8a69048a02045618ad906924c640a986b30dc2065452989c9179a3abc3868aad13263c343f4901a8e1b091456c80811e661764370883b0dcf10dc5d985768b87149403589648aab42cc1a48081048a09be2e8826e8693020441d83490f560d144bf4349848a2b6404083491e6626a420d8ce70aa620ec67b434981022b0c12286e108b617447408bcc832b02041a4824514721c6c41d819506a62d4a1c8c6e710690d26122834b010220ec1c880ed090a27940f58c051e3e2ab41d190f0814343142c940818b860914050808119de17546b3855504dd02061228ad9010249d42e18aad0c7e40240a940a19596342c2e18e81048a2cac56c40818b8609140508ad901020d22050c83b0c7e26a405085530846044458e87448693091456c883b18862b2c5ea824515b2310c56585c30fd618fc441826f0f6a1c341a447eb8b860914677855304dd170e41d8c090b92359c2e18d0b06a6294c41d834517ae07e43f545c38b8615448e148fba12e158a45ac1eb045921661dc8dac90a72b545648d41159d156e362855b1f9d1d0e0c28e2e8e5b27dc48745558c7e154c41d91d2836742943f98bf0825b21bc322818f056201f442984e70d4a06cc27585890aaa451c352818f00fa04b465c40a9885202a45734699906616322b4c8e1125914a647d88be84b301441a3852900fa359420d8259044e4c0c826425984ae0a9c12c4529884a14a424941e98d3202162338ab706722aec1d68adb136a28445988087010a189c46788f513d6253c7fe83d3070e29cc470838107ae0b8444287b5110e069c32988611546159411781e904d2292421f811d009208e42b58743150a1b7c416853915621c3c642881e84d326241a18c0506222be410789c683d314f42b489f9023a2922042c467156e0ce41d68adb136a284455188871ffa0f4c1c3871f13ce248432983d7110a0214431872d0a7a209c4158a0713f2292421f8239046e07a439882688e5b26d446788f500d625f44f5894f11c21fc42b787431ede1cb4416474388ce2adc41480b911c6036c00581e103b644cc83e471f802a189c55988630efe135c558856d0d8614f4640469995762a8c2f581e3147917ae5088abb136a364c44388831f7e29cc1d187b511ca21042f58069098a005482e8ab313a634945588fa517a917ae1d18abb136a28ec68d838d156221943b98ab30d861a622b0c71d0bd5119e1228152844b1b2c23341538ac22ad40a98e4d1529054e2b08ab5187e2a14112815315620d1485d4561844a0a4c38f8a5f02a62ac40378ab31a321d0a112c3810e3e054c42c8561044a3c7c156808c90b3216414990d30e3e297c0418afd05de2924320c33707a1158642c8f6d07021c7c0a991f7068a0894518830f055a2794046801f169e12ec2b0864111762edc2e489528c83054c5588ab90e3e297c55a87b30eea1d6c5728c56844b0a4c42c90d30e3e297c3208ab51bb20cdc1128a488c830d1441d88bb1c9a) (ReplayFast.packedGroup 6 0x174c22d89b50d6614ec2a5886510ce1e043bf861b13f640ec4d3817708c222cc15d8abb1b560eb486983a9117e022c4a4892d14120f84118900d19de220486843e18dba104c004800b11c60f822a5c119152a0a0c55c86b30a76116c4da8381070e0e3c1c68a730ace218c3b0877f13ce01ac4a5854b0dba104c004800b11da0f822a5cd1d149204641418ab90dda1acc29c85d3136a07e41888aff062e297c02980ef0a96124c7a78c0b086e2aec38385f11b5608c44e983ad1a95152e20d842516f22d8229dc6cf136a2acc6b08c551846212c6c2429f956242442338ab7156226d4559892b1ac2308c6d08d8284072a8c4da891914222fba08cc54b0e86207455d82030a762a8c5d588970ca6364c5988c43023229cc7df8ab3104e08bc14f8ce515621c3c3c585b099cb194c672881d1576080c08c8aa316623efc6c98a73112e2eac6218ab31b5a23942a589b51f52424468d89d3152a0e3c2e988670c3633be0738d6f17ad209e045892d0a961d0c52f871d19ca1bb440e8abb0fe2194c4da83410ac229246c98a7310ba2ac484882f11e562cf22d2c8671f52424431582f108c1152e40e8abb0ca6080c5518b3117562a1474e89b50b4a340c2208119104e152c07987070436278c195834114bd33963a191a7157120763a188b32006225c67247438e862aec8018ab504062a8c5d58897103a1a4c34788ad157215fc53984f310b23e0c13d8cd916e22ac441986c910d6031c2c68a9489e72ae44da8ab30eca42bc6b9890109e63b2a66cc27b0d862dc22bfc57f133e297a40ecce515751d0e3298995156917ae1a1896701e23f5a2d8c81d0d2e207a2d6c7130b571d0c1bf4203975600f43398abb04062ae43298883110e434c42083ad0ce216ac199832f05a61c4c3e98393061626342f58a948b5719cc55d8653110621042d885ab0b5a374441a86c92509080e8d386731576194c66c8673157600f45d58653108233bc199820304f62d544414cef85a641a25d5cbab077e33ba411c5390e1e208a677cbab0ca62aec1da8cd99b2629ca5d5c3a320062eac55d4bb388ce2adc19a86ed06720cec55c8a5f14920e5c18881f9042a084467c8d290129225e28d8cef0f6a26d45d98abb0ce6400c44b8aa30fc21f9455a8ab31a322ae43b28d7319b1346655a905715621d8c62b913d14bd2ece3da8bb299df0b747cf4b61a6262d82675c3a31d99339e44281a90d66255c2d78dab147932f60d482c51479055e29c870f1035029613d8275014a000c255906502ad0c8e41f83229973012422088ab0faa39444424c858efe27aa637cdef15651bb63768b4f15292e3e0738b8f17ad2d3e2338ab706720cec52f848f149124f676e88e5162d245606988d59bee1be2376c565066a119c55b8b4f11aa2ac410a831501a60cec52486ed127a2c345518c25150a43643888571156a0ffc6b98f23156523562338ab7122a043c5a7822f0aca0cd44da86ed154630944358ab50ac22a142078c4f0eaa189c84889eb11a92d3e2338ab70672297a4e7cbff0621245619d8a488ed71acc6d58b3c84b3176c38e82588ea71c5c10a8b0d21b11b4e55d88b3169d159e4258d7a89ff1c5c3618d5084070de41bf839b1c5d077616b82db1f060de43a18332810b1d0c1bc402f8d9e1c7c2ca8a49142215940fc89b5005e0e0414b838713ce2384539891504060804729831703aa07740788fa510822f045ea8abb03d202145598a33110613f43a0402f8d9e1fc44da886710ca0a644f389eb11c2325c4a68961122a1aec10182010016076c0eb8eaf0e0e20b43e58567005e1122219c9b50532233c47a89eb12c2279c5f586d70d9e1b4c3b58565156a2e64503822f0ada1d4c2b8882d0c3602e43608c0913ee2a8c087802f07b6014c54285c70a7213fc21b84431e9e10cc03c8f29116607a227fc3e9179a13fc25146c190ca0a644da89e717d614fc3608c6f0ed61b4c2b8882d03b602e44e789f68d830a644708915192e08040ed86c1188d31be4da886505321b5c4708c97122a0804631c1db1979265e35f88c68ea71b5c3a9486b88ce2adc2b2886b004a3272435c77515463ddc539886b123201fc4da8a5f132e279c61f8abb15d22cc42c088e490d718a47bd886a8e7b2d4439e4c3f801a21fc41f83b906824114196832f2006086c07988a725121ed45428703201a1ac45888c208aff0e1c006887f1a823ddc7a88ab30ec2308410a86c30df2425c65883ff01a615fc29e85711529267e1c38467156e26d4177833910ce00942b28ebb133e11844fd4c21956200345624c098ae21d5406d4bef86c62dbc6504be18eba1d646c085151ea9039607385890b1a1094072807c97af039c70e4bb986e2282c2c288150df125060458940976f2d442208707105a07844558e8682a720b41828152974f22b4322903c97431acc5e385f11d0d2df61ff8e6e8153176c05448c1885623025a7c83d1f8e33ac0018bdb23d12b7e52f800d14d525a64b486230c3e26b44f54969936a2a5431389ea8d07119c55b802514be2a543148627136a1d8443087650efa1dd434189eb15621b0c1f682150df20ffc10a8341212e034c2b88827184a1c0c42086ed0436390a1f6c7f50d42066e1e8819b07b10b1e16388e5056a165426c87730c3e26d431488cf12160a3c4b7876507da218430d8b6b17c2)) (q (ReplayFast.packedGroup 6 0x2ac43c586c30eb21d5c6d68cd9014a08b41bd833301e60bc455181090216307a178cab500ba2ac436180392246318487c8d0f20b907a604186ed156a0174558809503c61e2c3618039110a2b6c3da88350eb209f47d28aa31662080a04ac08300722844376856514e6434c1c3809480bb020c01c89b5142201741788abb212216040f442f1956a020c3678119116620fc42482b114e60af61268f76856320fc1fc88a283d32cc459e405d95460ac404180390e3e2104508856502321acc0f4843700ba2a145a08bf103f210cc0ea81fb1f4a297c2de8341198101763598aa30562292404180390e3e2ad43768a11136a116c01f887f2122346c6d581e300b907a63598aa30562292404180390e3e2ad43768a11136a2f1c2f882bd150a00fc43f90911a3636ac02eca3b11ca07a4443805d087d0af65a08bf103ae10ca158c119180a04142e5821b203a16ea041c0831571049629c85c71b4902561e9886507a2219c6e18969144500fe29c8abb1166171c3698bf9197e29ca01cca95169e025455d803f150a04640928ab5056200e4539857f157215f47cb88ad174e328c55985bf1d2500e61588ab1152a2d3c0928ab5012a2aec4da803915721dd464e8865071a1acc2b342b3886e332a158ca95169e025455d8125156a00fc5429057157215fc5398119107e131c0d08aa30f6a13cc22087090d8609fc10d888e824b2a545a78095157622cc08c8125089629ca092ca95169e025455d91a705622ac455c88b3007e2a1408c89b5070e2e4c7bb81250ec213641d188a51dd21f6402f81ad1566297c524877325a627ea158cab9152a2d3c04a8abb116604644da86cf056229cc1c38b931eee049464f83a323a10ac654a8b4f012a2aec4598119089502be82e842b0df2083c1878e48812b02bc3df8883110a02bc3df82b1007e2a141d683ab152a02545588c310a42148c50f8a3d128e110478684171cde06b452442b1807e2a142338ab7015e2a5404a8ab114be425c1a080ef16c60eac1d690d3053e0b0c5518023055f16fc6c8429f8f7e08ec22088c50e121afc74340af956a2a5404a8ab1015e33cc52f42839c6a08c622081c391ca404c0cf40af956a0254558803f150a2a540d68a4903862ae4057838f25a6219a0e1d04100da434c63741ad8bae0d0c15940af807e2a1404a8a95136a02bc433886307020e3468e8a49009206b446e806b1292259480c8d48835b134c26b8dfc815f119c55b803f150a2a544da80af10ca0e041c68d7b1a3a31d426a8dfd149102be43084d9024a27ec31583ad015e0ba414c896d1b4e24340e54095812a1bb401f8a850d9e0a7c0d68a73136a070c1c08867024a0e4c11890d11102339a118ca9501ce025478986ed007e2a142d786b31aba26d40e1838110ce04941d688e5125227cc49b85a521223ea44fd816b0c3601f45c792c50b7e292465c8aa2838702547898ab508ce1bb401f8a850b5e1acc6ae8fa9212206b453986cf053e2a544da81c310ce219430d812513f61d841d183ad02d61184692837b06f227cc47282e104ea029449b892900fa169429b822f09de1c9c20f881f02ba1f720e1cf130dda16bc3598d5d1f52424454a89b5071e2cf446e88e1075a3ff4479892d1a3a0f5c52482f10092037204ac1ad14e62a5455c9041156a3bcc01f8a8508ce2adc3678397145a34743b08a49012a297c1778c571b4e2d540fc8cc70f322f4204ac39706822bfc19481f90f3202520d6c03f150a2a544da8b4f1b2606b40e18381070e0e0c68e8ab91de629241418231121e279c20682af156a01c429186d90dbe330c7dd42af90fa01b43b08d8315650a0e5988ffd034e2a8c8b4811c84630ea45b28bed11ca28cc76e8ab300da2ad20e1c3a916ca364c5f683d307a2067451182bd11ca317c49a8937120a24a40e581c30462279c7e48dc30512224436d4231857a01a420682f118323d443fb87f5213218b426d84390949070e5b282ef197106b654a8b4f075200fc1c283d30386072452485d70686123c02b8c9a824b49744d391ff13f500fe54a8231156a0a0c55886b3007e0494157864503590abe29d8ab8824b2ac455a8119024a2ae43ba8f1302962aec4f4857f14e606843da90ef18ae40340cb89591d0d049655a8ab1007e049486281ad8afa2aec6fa8a2d14e5049603d812515723bcc382412582323c4c55d883f0afe29cc0d083b904ea1ed43f185ad01cb26fc806403f95622ad401f80e50f360ac41528ab91e260f82072c03f15622ad42e9811901ca2ae43d98f131a4e2aec2bf8a7303420ee48778747035a0dfa072d0c50ec2174c5798cab15761efc072812518ae297a072c0e71ade0392092c0ef1c5100fe3b08ab50ba6046455987ab1a121edc322803f0f5e1e9469384250b12164c62b80e714be089c0d781d3068e0494198403f854a0abc7cb8abb007e0aee8698b62850708c455a8a9505061d8415d87a90f2e0ac41528ab9156600141f0cabb0afe3c9453942bb952a08c455a82830ec210a42e989b5218a25e42c9837101de2ae403e84c51d7221946bd8862850710a414190c5057e25e2141c4290ba60a0c10b86f90d8e1b1404986e28507085c7204231952a08c4558870f085239e455986bb0a72174c244843702321c0459587b5157622cc411815705564052118c119152a0a0c55c86ed0fe2) (ReplayFast.packedGroup 6 0x1efc5e78c57086e1d843b1826f145a0e64559871306fa3f84051864b0d3a007494241958162297c0178cab20ae2acc6f38ab0818729cc2338ab7067200bc177803f0b2a2aec86981951ffa0f5a058c03f0072159408c80c30162085482b8341212e21040f48aff19823f940c78397065e418c7b684a68163030c0178ab1056602c43b18ab3005e32ac15d8aba81632ac4359803f0072159408c81e9016221041a08e431982086c4e88229203a26da159c6b30186080e1cb820315fd09be01787610ec628b4559823584ea33e2101c1f904221b6c67c874a818700bc08c8ab901862ac47a88f1314e62aec1a081a1201630720a6c03f005e046441788330d860acc2d940c3842a00bc01c8ab90dda159406187610d061d9455986c30df20ffc2ba872f10cd030e55c805d842a11d4432403f80ba2ae40a68ab120ae2aec06184c51e7a00fc01c8aa3005e3b341018ab2829b017455c80c3098a3cf401c8aa3005e1ddc2088c4f09a2330c36f8fe714bd030e02e8ab908ce2adc01c8aa3046a2ac413780c306720cec52f8a4905c6053435a8ab30f323cf4694414d88ce2adc01c8aa300ba2ae411a80c30672297c19d8a4905c609bc3b08ab102321b6c5f881f9150a2bfc88a85e110de139c35240c384de1d8401c8aa3046a2ac402e803f136a3dfc0a68a5f0682030c36d81f91f9226446148c48818700e4551802f046a053452f8329123209bc3b0873d007e3dfc558805d157226d441486b50d721adc559903d115a2aec5748b3111be22fc4f988db1206242c4638b3b01860f5a0a6c467156e00e4551802f046a246413787610e7a00fc7bf8ab100ba2ae44da82ef22ea315c66183d707020bc441486b50d721adc55983e3115a2aec3e38b3111be22fc4f989031216231c59d80c38396035407a814d01850bc636d8bf11f92170a137c26f05e10f8645f83c7860a231a178c039154600bc11a8ab100ba2ae401f89b51efe0bc430d8cf9189e3124143840913d6237448388f30652297c17783d7195e035408d899904850ca602e8ab91ada33e2178c039154600bc01f8f7f00ba2ae44da8d7f145a2aec5398f8b1dba2cc470c426f88ce2adc01c8aa300ba2ae419c833b14be292413782e38c3633e4624839d058f034c713426f805e1fc45d98a7300ba2ae46bf8df5157508d602e8ab908ce2adc01c8919046a0cd419c833b14be292484b8215161a034c0748b8d11a908d602e8ab920ae2aec01f8039154600bc4da8f8b1d9a3dfc5598b3111b60f441c082039cca186c67c8c4f07fe0eea04ac4111fd1020e0d387fe80bb0174017803f0dda00e4551909b15762cc4574820280bb017408c802f0afe29cc0d090ef0772484c41f8467156e00e4551803f0aca30fc7448eef14be08b48fa8ae080bb119c55b8039154600bc01f87f10aca2acc7668bf31a822aec01286fd187e297a01fc02f0072020c55c803f10d62ac201fc6cf00722a8c017803f00ba05440418ab91232159404a808905ce0b2416288010ffa3e043418c4f1e1a1c244fa84151a6614920a8c1a50352318204ac09501062ae4017803f0fe2119c45e857f10fe00e4551805d12321594341873d128102560418ab9194a020c55c802f007e1fc423388bd0afe00e45518c4f07fe2fcc55986c3074621fc48c86f9042a083c7e18941107e08d44dd4083807e22b455d90d3075a0eac01c8aa307460e5c041887b0ec200e40178aa312321efc39e87fb11ca2c6c7c0895f02d614945c68ce28107186c67c8c4901a60bf202ec02f0fe21bb455c88ad15762ecc869403f874600bc3f88119007e2ecc869805c807f0e8c08c803f00bb1cdc55d403f80ba00fc55c839721a5017601f8ab910f200fc55c83a3023233e439b83a3005e1fc455d90d306f2353c43b825d15662d545968ab0807f00e40178aa30746159408c89b5007e0e041c7838d070e0f1c539805d0d06189c04187b50f82229451d8aba81071ff4017405d807200bc1d18c4f17e6312455980d31a4a0dec1bc80a510c60ffc01789b50ec21dd43bd8ab113d6237436189490de61be43ab92a503f21ed452f823d1002090c1628a1f08c6054201fc867005e00e42b2868310c900be01c8565156a020c3768095157622cc41f8849192a29cc5598387005e2a8c48c8865172600fc1e983a7058e1aec466403f956a020c2338039005e28442b28095157620fc4248a73172622cc64a8ab30dda0e1c55188650ee625a4483861b123204642d189bb18c20674163402f81062ad404a8abb107e2124539838711661bb408c8b930c3600bc1d186e507a614c44d5402f956a119c04a808300722adc55d88b3221a292401f8a85107e2124539838710ca1d8402e8ab1005e04647748973023e017c3f08a5f05c644cc10d902e812b0254559826f0b2a1aec0f18def188636ac1d68a3c84df02545598083007226d4551858116622dac1c68eb483d32be44fc4095956a0174558878b0d86017c55a80830072284402e8ab10f161b0c37689b514be078c04a8841154624645b7858116622fbc137838d05d2324465c86c1150a090c387811b1bee1bca04ac0830dda2ad402e8a5f012a078c01c8a11136a07a41d183ad05e21ed43ee88831d5e0ca42ca853f16de16047868203181a09bc4a388c31972105406a857086532a8c51e810b137e1e8a178cab500ba))) (q (q (ReplayFast.packedGroup 6 0x9466f4087813203cc006802f215a2f5c4338db5010d0a06088800d077206d41698c1d05ae068433983431989009601287bc83cb1b141f786f8836b3de414080771c5d04461dc800d025609dc088412ba31e00e2088c83f1092079400683b903ba30741a1883f163a400c0d0884903da09c43638003021a131c2d4812b228e417408884e924661be2095cbc101e206aa08ac3b9001a04540da81a1025600e413b900282570ee441f812b0666086c5658849247504ae1dc800d05ca03cc0da81a10ca604541dc800d013a16b4169826d183a0c9c18392291c5e061c3398aad215a31840958167153d0c9e00683b9013a16b41698c1d04da03cc0da828f03420d0c1858fb10ca61a4c3398b9b155a318454f41b5877206d419383291f5a3de2194c00d1c5e01dc0c28cfd1e4906d608a83b9107e003401c81f1036a0cca01cc37900720dfa0dac00d0772077460e81150f6a2b2c12e82d7054206d41a1810c836b1aec36381d513920d54006802f098e2a7c1948b591dbe1d043b0849d0df2232c1ff8e10822b0ee4006809b013204540de81b50b5a068462c8d71054207d48c1880710121bd208ac3b9107e0ccc19381a122ce06e408a4327907e0ee4199821b15961ed45ce4325907e007c1de855b19623bbc1f786f9042a3f0c60e830915c103963da883f01c90a4e80188a6851f20fc66e425991661aaa122c27b076a40020f9c6e50fbe141208fc973023e1f84001418d80a21c741a3800d0a721784801871b0d5a1a94249818d09d2096432841ef9ad22eda0aec56d0ade03645d641078ca601dc67a8ea92502032e3b08ad914d62b3447c8de515a501d62a88c81108201d4803815d00060ed4197833305a61c4c2df8f9c80eb07cc73f833280b3004445e83e6802f005c5454045801a00ba008c2450526004408380590752032c022828f048a0a4c31f802f00ea17248048a9280eb0114147885f048a20ec03a91fb1875032e02c8045051e296c0088107070e091414983a910be0c940f78327148a0cdc06583250b922bda193c83b1db20d4a192c059008a0a3c54982450022041c14983a90c7e0c92065cdd915350166726805901961754022885f048a20ec88b91fb0ba22322065c0590baa004441d911723f633340088107048a0a4c039802e80b3032c0088107048a0a4c1d480590baa20ec5e286eb064b402401740cb8022041c0228387048a0a4c1d4805906a2032c52e8aa9148e0bbc32040cb8aa2175441d8aef1235016602c85d50e49016668585d50022041c022885f048a0a4c41d834510b60ea444292a7110e1ed432980cb00b215446cd8ba9086a113465d904b0d964314321820b04e641643ac4301845600f2150c1ed0541044628d850f0d4d008627683268023004401083010c620442180c34500420c04008883b064a27742ec885b0e3232b2192c011004220ec2a98835107617544d4908510b50b967bc8e2f049f01dc0c28b428043091401041e5a30606f40d041dd83e216ac6984021804201120c9c5511af24a62040c373200d008601080110baa359c41d8b4d05260d141a88bc506b202045728193218a2684107912f20be0c4421580af20961d8479382e50436315c8de419380f6397a040c0111076064c2ee89f117c207da010c0110042217c0178e4d08f22afc0408a6118ae004441d8761049a204441980e70bba10347f081dd0fd902067268abf052642cc2e8868a8043020442f81e5049e0a4c36780111c9a008402c92a1068a1b3c14980111076204441980e70bba275c5758be103d60e8c444925f19b60c42127c6cf00221754149802f216601d402c824f0a8e46fa0f2cf1305250316103855481031b3c0088e4d002217542a885071076174428b8f99076a3c7c92882d30b590046040883b0c7e00440f28e89069e0d147648433215a3a5c0624081869609142528081107618fc00881e51d120a3c549834f005e158c07987ea83cb091400884a501020a3c2e48af7068a07bc1a98c3b0d86178a008c245069e1294040828f14b60a4c00885c915ee0a3c54c8a9b161e0792008c63f094a02041478a9305260c9454c8011186e2a6a008c8bb1076004454084db95321d345af41dd876a07721a7c34f094b217c022434f912a0d3c040828f048a30ea1a7cd671be6177c1a74497820e29ea23ac29315ad119e24e849719d1112e3ae87590a2a1c4a21fca311e4910ce19889d10ac5105e2c88a0b08561bc438240a59b5a2dc43c580af0eae02941bd440d8d9628720efc22303be002c60843f98eb209f483043e39e7a2d145ba438986863cf45a29050865314f47e78c2483fb205437481fc85e3170474742e39066193c215884285771b1c4178dbd26060d0c47d42b39982361a137c9890dca041434285ce84d320fc1a183b9168a2f04717832e832b23745d688f31811053636288568233237c4b840c38ee60e2443240b19f4a09f47f0403f9e4a068413d8bda8073061400d402f8162030c55c8467156e00e40178a5f0aca00945f98ab3133e29cc01f8119136a053455d81a121de40bc5ff83b91e4a1d1c69287511f85053649987bf11362844442888315d21d7c61840c3807202c452f802f007e15940ca8abb01860e5c134826f156200d43df8c570ec228b43258cf90d3a085c0a68d2084df02c452f819501860e5c55d802f007e) (ReplayFast.packedGroup 6 0x2c8c60883e51655129e31f8615000508b60dc816883db14a4945802e83d337ec6698e030c2506861cb8d1c810f021c24e85f2810f20b477b8303146d006600c8761010e2c4c8f386732425021e00c876117b607b48f380870ca206840f489890686041460284890086224c57141a183da479c5ed883f008a08b40d0913920da1ba42538775213a2a6a253d09d152d08b65ed81ed23ce19443b0883f008a1ed43f190ef112640bc085832f04362e2c1a0822d116a007c36581f1094e1d7425d807918f20e048068fd1152d07b63b08b12810f2f6c00c883f008a479c5618ad1010e026c3f181a10dd22a7c2a086eb153e29f456186b315a227248f3876110663f847d2875704e607b470481d5092a2fa428884ab0a12301403e8fe502d60d0403881b5050a121c5478c6908760fa2375c6b31afa20d436481090b7a0bd421b8a8f03661c02374c5510dc735f42d8408797b620fc3728003114e042c04346d395522a9c3b28aac8d830d14194876303b9167e553876315490a264eb80cd066107161a28765065103e62a3890f1226239444f859f1d1a03e20a2c3a7028a0dac1b483d107a60a24131882b060a07140ce84670bf1084e35d8fed2315051e35d87cb16b502a610981470f5a02a2109c213123e1e846e242b185623da480146b78e2e1bea34bc38d13d5101627b8f81080a28f2345c7fd09a6200220cc5c7007a106400142d9980a0b644c4468983a218c435340078e0e17c4743800716111a1613d8712864b1b0c192429180ca0a42052c6c301491a0e1a08b84822b20ac08a412d825a15f233fc6c916f119ee88689868cdf150463d466b907e2b822f1c1c70bc519a603d8d8e84d30dc413440058eca001215dc6c50575194641e8c8e8c1b01dc30645e98bd21a22327c5e90ca1006e2f4801a803b17a400e46178bd221ca260c5e9098112fe2f484be897717a425d44c38bd2130a0b4c5e902d100be30b802e8c27184c0174641a42200ba0b1c163005d17962f2802e896712cc01746398c7200ba31ec63d005d182e305802e82b7056c017416182c200ba301c603005d18ee31d802e895b12b4017463f8cfe00ba31bc66f005d18d6335802e8c6719a401746318c6e00ba316c635005d18ae319802e8c3318c401744b7896e00ba30ac67b005d12a6254802e897312e401744b1896200ba307cc51005d15662ac802e8aa7154c0174027804e2112300c61f18ed0a4603082908a07002c28143e7a0420f9a096c12d17f9179e30f8d168bc7196458a42dd85ba2e5220bc6e521b90c362e9830c84d3193c20b400d801a09a22efc33d17b11776387885c8bb320fc473448986862f4a142c2850911000600087e88ac30d0c2b044078056101a2eac02b175917460148b988b9f01ec84145c980562c1a2d8c03d23190f8e1a183e28b5b16544bf45ab86822c422d4c099116116961a08898828f176c0a3455f8d8e157a2d1c34121b115fe2e98d268af7174c6ba42f18aa20bc22b3c34d0ea5156e3268f0a85e71e5c1794323915a0c8a0fbc6c703ed155688983448a9706c48a3453b907e44b2120c2411f4a365a294c60f005d146e30a802e8a2b186401740bf88823afc05f87d30faa14a2287c227065506361208c7c82cb1c740b288b30319141636286c7021113ce4ca8ad089db0b3c19940118022391225ac01118b512960088d9c886b00444cd41278022049a1abc01106ad10ce00890ca86b300446834353802248121a8c0110af50d3e00888bc869700445334347802227121a2c01115910ca60088ace864f004456a42e580222a32169c01115550a3e00885e68503004454e424f80222942102c0110e5107d6008872083bb004456041b580221c8a0c1cbc714e904ae01589ad189e26c208ac5f30bee068c83f40e58a8e38ec2fa4039888a00e478640cf81ce024c5eb8db10b1d021628e84b5021100e62f887d6804b00941dc883f001a00e404c808506660814169837906fe18040c2801c810b00e404e83b9001a16b416b81a10ce6009441f8039001a02741dc85ad05ae068442491e7010a1a4c347865305a63074079834316722b841c0914910ca31845564085813202741dc800d051e437416b85ac807300341dc8039010a077460e80e506f60e0441f812b03ea20d412e802506863ec40d087b5019e21248f340e5801a0ee401c8085025607b471780790306492a067c8651596332439d40859ef206d40424039804a0ee441f800d066600e41138f790222262c300824f0039021e0728ac2807320fc1dc833304360094006822d03e200e41bf81b903421ed46e78702804b0ee441f8087066600946988f2505a608b404383b9107e2e22012c3b9107e021c199802503e20b4c1ba8f78804b00943b0838110ca0452012c08702220ee441f80251b0e0dfc0c28333001a262c01c801d045a033c04e82db2582437426181a10d1e1a5c277905c804b0ee441f8087065e0d04008811107720dfc0c28381107e021c1978333022a0034140898b007200747aa90dd0612031c0d0868f0d261bd434c802515922b3c8f08a6685030ee4006809b013a00e41164111907e2122043c3b9001a021c2d58378810f04441dc883f001a06d416b900f107e00341dc8111036a0b5c147828106f60e040d08653022a1a3c3498673227a004400680872606059c429802590ce)) (q (ReplayFast.packedGroup 6 0x6fa043c031038a0c9c0ab8437010e06fc1a2415780621b040e284330b8e096419380870602042c282800306fe11d424b83a902ad0c0642085b9066616ec1808fa48867096401881c5064e021c23a809710821b043b082e508660d2c1028453049e365c0828a2b0665114e01881c5064e021c19482ef08ea025c1a287670ed20d1c19b80491bde0eac4008c43143e38c44f54433810e11d4420856517da220c24b865306ee32047d2827712ea000c0858d8686ff09dc640425980620714193808708ea0d141d18dee839b08541a08e4282af11d46f783448113210438b86fd1f4a16e42828d1f0211021e3729118806300c404381cd02ae1a741658281011207ce45981f280ef22cc04d809d0a621f7c12c88211036074c388807705f50b2e4fc8841015216fc768850702ce16cc85384530a621a9a044c47500221d840188087039a30cc0ab8345064e1a7442082cb01110b6e51d888481131dc43b986bb068e1bec5088bed1106022427e8d23092e1d0449082650c260754937816285970c9c23a87710ee60d1c3af865b0df506be3388841015216fc768858902ce2eec58e881882af07340ab81af05020b2c23a88b321ad0b2e16980a90eda0b920d7c2cb035e11d2165c56502ae0b4c3b0803118660c9c022861f0d3506be0ab86530869055e1a28761006207346198157116611d400882cb035e0a02165c2d301521e5a153c8c505c906be193847505a61dc43b98347037e111c37d41578ec200c40e68157092e06bc0f9847482af30cc1a2802508ea00443d085390e1e055c35586a51ed617840e98077054d0a860b1861283e720fc0f988a2837f2cac23a41bd88ea06be0088bec80bf017c29c870f1666388a043c0310ec230cc21983450ec2169c23a8011035e0b2c04341af8ec200c42d3834518660c9c3b8877308ea00443c48551030e154a043c5a708ea20c41a28087000606fc0de8e0f0665021e2d3847500220d1401887610c8e22e419382cb00060b6c04388170e1e2fb424b883110663bbc1bf82a103ca1be40d781f111e106be41881af06661a9c0858579051d0dfe051837f070202bc0b08fd10501021e2d38475106220cc37a82a117da125c30a918f010d0b6e2d3847506b20b5a165c5a708ea0b2c1da82d797da125a165c5a708ea1aec16587ab05c90b2e41888330a721c3c37983ef05ae207c16582cd0f6d0b5e41882d705b61ede19981f70199191e2d3847500220d143b086470f6e0b9429c870f1f46055a3dbc6bb0f572fb424b8277118a0b4a13bcfa504ee08ac0fb46478b4e11d400880030fde055c172886d0b4e11d441883451c1e0ccc08591cb05a5169e41888b31cf64aa43728a18861319d42d386a6810f0c241974031a34e00c42198475010e027404d80110f5618643238643030e2f8c4208b1d0b611eae1a28087006211d419387710ee61e2627883470f111c2e0ea81e11f4a34ec38547a9868648523c4c6fb05010a9e2ee8e2284db156464041879e1e0b4a018c0870a6202743b08045116600c480187df086638e4410881b02ae1c444ed807b04da0a9c33d814d08aa130428e40878ec2061c347868d010e1914862843301520b9434e87892072400a3c4c2d308ea1db61a2801116bd1a76329869c8ebf310c23a4087830e194c043869d8ce61a72043c1870d1a1a3c329861b010e011434ec43508e9021e1a286bb05020b4c29f8653068e1d8434d84750bd23dac40d866d05ca1c3c21981dd0eda1dbc8208087092d1a6e1a286bb050214fc32983470062009419384970ee61dc40434187830e11d4459883f0f51193e821848684db01ec03b864e830f061c8d3832705a6186c1a2869b0c561d441a283270d3612941ac8f3502c2000c136905d0e2510d643f84348d370d1c32b8867071e348c274cfbf115d061e0c381cda34e10ca0c3c75f0ec2061c0e68003021633e445c80310fde055c27488210d36141c1fac5bb07ea114a274c2a910ed07360188475002200c415a847519f218b430d88b9006a125c1d482870502150442f86cf0fe2222c32d865d13de25f43c484d70ad9061e3af8281068a1d84193869d0ea2061c00182b50f4a11d400883471106196c32e88e51422348a0c3c7610ebe1a743a883270c36026408581870c9e13a40e647a98dca228a0e6c327108212941ac8333065e219c1c08d2f068222d437c41878c3607340c381c106b22e4c24b469d8c3601ec03b8be30c9e1ea4283869d0d3601147b591851042129415480a28f530c9c00184a506b209b45ff83788ebf1d8432290c5086602a43af875308a6085c0a647a58dca277a3afc0a9068a1d7c3d0c2d30f2f2d7c172475f8f6a004423a86e5116622923a9c6430c8e19144208be313c11d46315863100f91d0e24885191e6d1cde8f886128e5f151c32b8bfb05c91ca600e80c68e4f18d435347258c5a28b2343c5bf1e020b4a050c2ad0d0e0282391c3431eae1222390c60f0a511c7e25386128e330e047b046038ab221046408b1d0c0636cc6b884a706ee14542278e628dfb1b1c67641fd8e2207f237dca3b1bdd07f610a805f03fa1bea378c163200d1bb64608388886b004421a46eb829a024a374c8411ca9194624a85288c07058c301926e8c7f0df46d982a08c2b026415080a28be70e5c834896701e20c4c18b8341146114264f989350d6a) (ReplayFast.packedGroup 6 0xe741cf80210ba6156c212830d0b260c2c09687cf08ea0d2c04b8c568043469c2658397092e0e7c79e834505ca00841698209008a20fc456857d0a8e139c794869519321aaa010c05505c607741cb8f3d065221042a88e250b7e0c3c1858b8f00422c4c23a82cf00de0d2a171cf3d06e21e9c21582e31b8e1642265c4cb0d451ef61038afe8d472ff423a809705ae07745fe8475012e0d1419490e7060e49341a54307868235b457f820706261da41838615003a1f1231dcb8f00f9132e5fe8475012e0ca40188f6107f7315c1a543f187de3f4a19fcd7919ee0c5a198c55122f50c5619d8a4a84af0cec5214169867229aa07dc4251b81010e07d80430c8a05a41cb8257090a03b40d685d712a207e434c859307fe137c2758be71b9e1b7426542578086095c19d831484af03ec03c807b066a010c0b887cf061a05a48d382570f4e2ee46c8425780aa07d4351825704523eba18ac043066a05c43e781690c8a07e418782150b22292c1ff8b4882d3469c32280fb00f2010c19a8d1d0622331c0fc855502e2085419d8a4f11d2292a07dc043066a3cf468e8313062203bc03e821102e1010e31d8335008603cc18a84851a3a0ab467d80fb011a0cc441892c481f70c540768d1d090a0ab467d839f1e7a0684087863b008603cc19a822f1c2e1f3c103833f0b2224ec20f88f70166401c07d819702d201143de4315866a093c19b834b1ada0c5479e807d01de0c4a18ac335049e0cdc1a587cf1ada33ec1fd8313062a16441cb84eb092e15f41f843fb80f20cd4127833706961f3c6b68cfb07f60c441038b8f061a093c19b834b066a0b943ec8bfd08ea1a1c3e247d9849e125c5fe83f087f7093c19b834b1ada33ec31d804301e60cd41cb84970fb20fec2c28425171e0fc4113883f06611f661cb830f066a093c19b834b0f9e18ec0218d6d19f63344271832903da1f6441f884108ea215416947d980f203cc1978ff3061a1a8e02a81f504b50fee1278337069635b467d83350f9e162431d804301e61f64417833110ea089c04983fb0d4613ba3ecc397092e01e419a824f066e0d2c3e78d6d0dda0c341f847cf90621f82376c83f0fc232c21f8c337069618ec23a83a90dda0b4c3e783f08ddb11d431d90090f7918ee376824f066e0d2c84b82151ec220540778da31e79010e021863b06960cdc127848501da34742ed82ad1e7a33ec4ea463b80860cd46b68cfb0fb220c431d47d9866a010c6b68cfb0fc218ee18a80ef06190c561898591084a3cf2021c0430c760d2c24780430c760d2c6b68cfb22e6011419a80550fc60c540fa80ef20ea1f623f1c04505ca0b4c2a38c268fc315440738b5d0f8f089c4eb463b866e093c24280ed1a3a0ab479e8cfb0c76175c2c9463b89d615f2021c3350f8e0b4c42085510f9e20d41f8834b00860cdc082824e87e318ec2a88841066a448402a83f1072e3cf43f085911c523aac20f81090a520cc411484a68fc30c3c0f682cf095a024a1f8c551108220d419a83130ed20fc478b47cf8aa2210419a831501de03b41278055066e0d2c6b68cfb0f9e0e5c4a18a050622331c3b48f2f0c2a00723e7c31501da093c19b834b01de0cd43e783110516081c3ecc07d0b7e2e3a3e7c31501da093c19b834b0aa20cd479e830f0f9e3c5a167c227059e28523e7c8410b0a107c5c78131044e0b3e198825103760b3c1e143158aa20cd418a8313055a0e5c79e839f19f638fc2c68591049e107c19b834b1c5204c40848c0302d2401a3e3c47520361ef623a81dd066a18ec2a987bd01de03b412783370696469c19487c503da12546388345198e12c479e47c581de154c31d839705861c9443c876900fa138c20f915d0a511ef62a9863b066a0c4c2c685911e7a3aac27590a90a511ede35987c116b505be0d4816e8f57072446d47a18aa616342c8869309be14a23cbc4b70a51138627084c08f131c44750476d8e7e1cec3e7849e84a70944129871d00a91da67fd80928ecf1b2c3648b6c8ebf12c43ae4759991a1eb2397c15b09fe367c0b144ff89721b243ab416789fe059a390c6c902c60df237ec27b0fca1d62360d2b71d4a000c30786370a51183625b860d1d4a191a34ec7c70f89021e2a8808705a51a6e03e815b0c25191e3a8860f0b7312dc2bcc6350a5103ae6c880eb13191466258852889fb18642a9897888a73c3400041679cda3d240b3425987464a9a0b3c7171cda10a46ea8add102a164486f9232810f39b4397855280631d8401886c1038a0c9c0438281068a15f423a809702ce0b4c1b88f490f2d059e32288410aa216fc7128b1d02ce024a0abcc310445021e018815708ea025c04381c5064e096416984531e1e18b2229c74b092d09660188157041311d40dfc09717d9055e01886c1038a415c19340898c5a1c82043c56500621b040e28327068a1d84043867102ae0ddc12c8089190219c47d2801f04121be491f8bdf037e3172044c5c7011109661a280310d820714193808702ae19c404e809b1082096429685c705ea16cc0828fa50ab2014c00f848b0e8a109c45684c1236910ce2a0852884b300c436080870ce20d140e2832702ae0ddc4208259003e40b212cc0310d82021c3388345038a0c9c0ab83770aca1d8412c437f8c363e343164259840a1bcc91f842d17be06fe2728d7f2369055e21b85190646))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a6454483f10a82306c913861b01a628b47eb876103f23852051c87b19f2192c051402d8c6618b42ac83750c260dcc0ad802c887b1494618439b969630dc32d85411d9a06a43dc8e73251e2ba445789e7173a322c5ac862103c23a1c4fa8c3086eb00d43168559073e21ec29486131a6a0e6c1ba923f02c212a4256800305421b1c2af82050c090d861e3801706aa00841f8843d08862a8454886a906fe28b44e682a3251e1aec1b08b9c88df0bbc43488830cba1a2c6188ae91b91110e22187b906fe3b3451683a30ec23dd483444438f720e5c0108f6114b60bbc3fe8ecd0ec20e8c516898906f633e407882fc887b008478383c7002e008476684398746105e4c485f288071ad41cb86db03f20c4467585ea87e3005c01086330c5a156439285290c26138c0dc87af0cd227e407843c7802e2b4c0108a9b078e150456383f106fe28b43b08fbd254e48e476f43f195162afc2079227246e46aa1e3c02115362b1c319862d0ab2184c545872503721d8451c8abe873f2e344378288802f005c920439d8802127421c83e8802f005c7de802102be0e5c95392a1074606a41d5837b037215045a58f0f0cb63d845418aa7155229744f986a9251e2cac61889eb0c4227d20dcc1b90e490dfe67c837f042e48aa00bc021072e373c0af9241239a005c0fc83111fae034c1bf8a2d21ce0e461a18232802f1b6c5a0801686e3427c54d4233846603c479742a18c1e0a821b0c761171a1cec0b5830f9e6224844f34307888612641f442e3874a3bb208cc1190ccd0b7e00483e5145d0a260ad837a84e30b146af42678d9212bc3ab422b896200bc10cc72f02c21f720f6c46f0b6507065f682ab053e29c20dcc15b171903f61d48a70812f0edc0e0406f96c609aa021c6330aa63ab4294402180de3cf432682e3008603ec01080fd162500860378f3d0c9a0084021911101f603b417183970bae06e407e85930d3230cc1ff8eab090a2f9c1049202808701bc04b8042825b0d04376410d83b6174204bc83f1e7a19341cf88ad16260c8c27584e70cf63ca434a86ab0cee19e437284171eaa4a44856810d13da1642021c06f1e7a19341cf839d0086156c21285d3061a20dc1158b8f0b2620cc6bc91a70f320c2c14481f117c1010e8d3806f1e7a193417184c5072e0e040218097043207b4096872b133a0aac167827104cd0b3e5238a4100e62952133c2cf158a29fc5488aaf074e0e942a388e5011622fc423890f124e0b7c1ec82ed05de236c0ff82670282408c1e3836c85bf23940e489e700e211044e58ba0859f0eb41d583a913e629c449a901b01ea2ec2155cad3075229e20f6c06f072e07b4130d24107522c0204bc06f1e7a1934171839f072e15442df80970b12141c1ff84e503a6480c353865304c108660378f3d098a0e04021899d043209ac167827107a20aac1e942cf948e402452a42ab838e1eaa138c86915222abc21e86551a8909ae56990091551086610c81ed9e7a19341cb8553096207b40dc422b9e7a19341cf839d084a174c1868533171e154c794801f10de13bc26185130136074c2bf4219a54e49020dcc5530c9a16443d084eb221d04b64ce82091522295453f8aaf0bc606e2037c64517fa0864037410783021c4c2968daf0d4d01be5fe8d1d025a01bc08341e9805e37ec30941078c8a174c1838cef0b2636a421291a7188101be077812d00de156c03e85c10aa2217c3228e8519de082c18887e703d2028c42085070516145c001822b04d621ec15582df063a041c2db40a384e239a4051801a83d319142ad807d0b820b3c0f4406f825a116c32285d319de01bc0f48307234e1ef41048acd158a480c52a8aaf15a629ac3b18d690a8e1cf493b8cc311ca133c771430786e23d220f4c55303da07a42c4406f825a19142e98cef01de28b4820806f060e014c16787af09d6139c0da8492859f09c473480a30e2644ac00d852d0e4d09a607c81fe825b19145fe812d0433399443d878d0ec2331c077807900420c5c18981f90682086400f90c70aa6008c59f8ac510aa2afa096cbfd025909866c9920e84b3139428541b98a8e2b4c5668ac524061d8c7db88470e7a100c8ef83e0825b21ec09688410aa20e4478c412da34e490409691a703720822116cfbd1e1d08261048aa715520d8453842098cae40246c99273002629e20dcc87b00de469c8738761060e3ef47878aa71552379452e41a189c61302096c87b00de469c873876110f2154c09681a11fa616448ae81ed0126184c2718c67013612f20d0c1a10a5200bc0dc8b72834312546e78fbd254e1ce4939412d8aa621ec03791a721ce21e40968fd322ba14a4590825920d104b62a9887b00de469c8738879003e3cbc096871322f20a94294869304c104b6259857881fb03b42eb895107e2164a037c84f04d101b67f48ac4804300844ec806f072e3cf4438806c81f703b407d406d9956276423a806d012e0b4c19480fd10aa154a07ec855096207b43d04097908215445938e2480df0084037864500da32ac2e9887b198e0ca423a8cef0ec203bc7149307069501d642085c11af233dc9428109089e01d4803822d0b6d01be68e824f00420b9403683290c8a331c0778317062607e41a080fd06950086322802101da068468e85d7092e3cf42c984eb234e2c4c10440218062469c19484cb1e7a) (ReplayFast.packedGroup 6 0x2afc59f81f91fae0e44188405b8ca63a52025c95f0979005e025832908ea1efc16b801700b6044e3618793072e28b411a844a80b700840258475002e016c025832916c611d205acfa510f633e4325820b18f1016e1d183a90af2125a025c01700420704550805b00960f541d180b502260e5c15943d58096005c02d802103822a8456980b502260e048ba8a6b07aa150486d857087ab1e4c289424b831a2952089c7931cca0fc430d8e9e816b005c02d86c30f260ffc21d404b80b600840e08aa115a62a444e6801719c22abc63692890882069c76b824b243a15b43aa846508d202d4089861b0a42399446d83811b7e234c482804b03960ce41ec424b87aa0e8c01081c115422abc548801700b64a2407986c30f260ffc73086f3040a092c94343d583822abc0108aa115a62a4400b805b08823b5c9448c6d034e33843618793139a157c1ff923f243a15b43aa846508d21d5c05a81130c3614843da8e6511b6231478683810d7e0f5446389088abf005c02d86c30f2610ee73081b386021bca02dc1c100b629fc0108137158a2a845698a91139a005c03686b309962abc0d98bcd0876157c3b085128367132c55787610d6627340d9843b0a26157e2a087550c9e01c2289c62d06c212c438244cb8d66209202dc021038204dc5508ad3002e016c5628ad31522273403686b3201a1d843bc87771682132c4f381f903ae281c915922680b7008409b8ac515422a443da8c1500b60e8c6d6846d1f4a1acc0d984371b2e17ca265c7550a821c92236c2c9154227346708aaf0eaa0544472827780e23fa202dca9100422a845628c150f6a04dc13b806d0f861acc3b087790eee1fd43f981b3081a11b421b8fa51b2e295419d8f8707ae071c02d4277804204dc5628aa115222abc03684410fe642920e0c0170042144c1d184cb038209dc159ccd5108208140c68341042a0aca1bfc8410ab22f5213bc1c1002e132c361879304ed09061bf8a2c8383005c265851307560ea41d682410042157c66a8a6d0f7e070411782048abf1e4c1d18d4f19f228b2265c51307560ea41d68241002e00842af8595099615fc5378a750afa29b22bfc3a30afd15f6207857d110628f43598d5c8aff00842bccd4f19f217022afc3ab07520eb41d187bf0abe15fc53a8a71134a15e4536457f804215fc5418f0f0c5a17061cb85f3168a331a2bfcd4f19f215fc552829f0e96315a2bfc40f0afa220c5e585790f6e28f22bcc40f0a7e15e22bec54116960fe444187550cb6239446d80710ff915e611d875511ca01c458d455f80422a0454b89571525156e2f286128a27132c442450b9636236c3bc84e58b862002265c7bf0481130e19c833b14c2063452541738c4205cc2b744bd80e20daa1fcc54108223b0a1b5c52511b6200a144ca5b031a2912044c62d011212c425c8d3500fa0a840ad8dde8483005c010828914f209043c98cd50d862fb43da8757247e3984180c2150409090614482ab14f22a2c0108a9b002e2afc2078bed0f6a090419a833906762994527818d07c6477413587990962263c35887568483217c01080170e560a2453c82ab15162a6c5b28abf0482165442083af06d602ac316855906c212c4382874910690906545824115350a26010801707f20e8c1d683ab1a9e12f414487930d8612647878aa904ef32040588fa504ee1fb4206428995162a6c55f840f05120c044418bb50a024292180c59513de25941808a3d11050c0654d8abf0d52149c85284370be604142e5830085132a6c42f8aa923ba3ee46278f0f0eaa237c4b5862f098a34d4144807c897b0e8c6a78cf91536217c3da88811b5a30bc3da8a8b0e562afc2078c15011625ec3598fe918da2d043b0829915521e14354863309fe0a821fcc021002e12f43c986c30932221413587b507f112f62618a9b097a2212261c33906762994527839709830f8c3248d28897b2a2c55f8c150e56217c25e859509261f541b544bd9516090655f840f0e56217c1204089965e022224cc6c30f26183431683f10d8212c469a44938156110e319862d0ab20d8430984b102b634d4663436b881e022c4bd8fe9138e1e143548c5e84832aa47bf8c4f0d662afc54589c11682427c4258fc91605005e00b8241159a098693992a68483005c010836b06e209844e68a7f15422a442218493251e39cc42086bb028e1c045ce84370876086c12083a3074e0e944f989eb13120ccc1968a5501e60cd406c81c90239090623a8aa1139a09040b48a6b05de3abc7c3848713cd090642082408927005c15183708887098492043f18c5a21ea1bac65903330664630426184c2005c1ba8370848309040e64375a0e200841ba43c7828e28f21cdc62117010dd63dc835f11062ba476681a90b2a1aec6ae839b1479098600b837104c23b321b8c2ab254e2b4a1b5c01700420dc41b54373831a296a1b8cf0720e21ee476691ed1db60d7a1b5c0170042217c56989c1151629e454d82ab157e221c20786b5235607e41b88c2d17da1dbc39887d106e60dac2a088af0eaa279a1b5c5950ca618b42ac8c5f0c26065c0d191f11e860daa1b9ca9b138208248ee91a50eaa26421b0c6330c5a00b62ac8528802f005c01083c706c226f45668a8915320dcc55e802d0d52008401680ab06fe28b43b08b8d1f7a26540b587fd0cb6236a1b9c02106c2)) (q (ReplayFast.packedGroup 6 0x171c22d81c104062a84562884102da357c5e6843704c20d5e2ac86330b65098610d8291179a1acc53f89cd0a82211c4168305180a29540ae862118020bbc618819989ea09a20b6c203002e028c04481c1158a0084550804f0b8e116c0cc85410f861acc53f89cd0b2a211c416830502da065c1308a5513120b641e14261874e071c1fc89c707ae0f4c3fa82ef070a174459f41999082156431981988407070400b8089009e41dc420802115d2171c2ca845b0f7e2fb4441835f110a269432983ad175e10dc28085b3147a22fc1ea853d06ca18841ee856c8383005c044802103822b1435982611abe2f3410d84370b8e105c10180e5180a0ed40da80530fda14b424842618f6a039620b80e5076a00f20b6c7c10a821a8408c83d51186188420485f502da15ca0e0c0890042013c3df80ca81cb210420b83b7076a000c17a852d089e041418e851d08322fa41ab404f8112013c19c833b0721013e55f8ad3002e028c044804f05562d9453c80210b8e16543958d930ca6210407280ab0ab206661b085b709724a62072c6b3110a1f5454d89c110be317c4f985411272211c4168305118610247f48dc301af0fe43c2404f8112028c2218f05009e0392065c4391109013e01080890146005c22d84930faa27cc45f83651536110c2a08abf138216540278a650a06032c3aa8621081215bc06b88c6809f235c54d84430a8208bc0c6804f149e38c4065cabf0d662a6c4e08c8313d610e44e340ad87ae02b41e940898146005c01080cb08ea2a845628ce101120cd40b4833b14aa178402883e30c9214cc3cc86b3131e0ffc277848b095e0702044c0cb00422b145578ce101121acc46640898146032c5628089033229fc0108ad3155e2a8467089cd002e116c13083a71efe0e6453586b31e1a271c1a08375131d0e6662b82ef073109864e6845b033a1d547bf83e907fe0e9417788bf14d6235c0278e31179a295421b85e107c60144700419d8a161ddc58d419994fe00845698aaf154233844e6801708b62d443e1826114d60bbc1f483d5074e0f5c0ce819887d30e147be83d887ab239404a80690095098653f8aaf154233844e68261074e3dfc4e386b30682263c20483758822099e32789e684c308bc3e18aaf154233845a887b5139a116c35088bf11ca235c130804f08da0ffc208804b02d638c45798a550bc20f8c02886490a66099c277848b038312ac22c4089819611d4051808902d20cec1cb84c114a902261aa80cb00422b145698aaf154233844e680a3002e116c0448d5f0d66233414883d514d60bbc10f826903820dd21eac6b304050dd64a08f7f012902261aa8aaf154233844e6845b16a21acc3e1808904060fe453582ef058223944a08f7f00950b060a8837507ad09864888f7f00e22cec03484110db23eec36f40cb8196005c130911d05820f545f68a7087ab116c0108bbd06be2cc44418ae9047614fc4f9808b11ca1acc488891d12be1c0c41683d50286019c21e426188f2032c05190fb004234e45de872b16621b5432b865f0f7e14fc53c88470faa1acc4f9882d126a0c1450b88c308120fa41308fe887ab23944af807106d6104420286df0db21ae415143998ef209a634584e4812b27cc47289eb00e20252130c4cd094508d625884ee8287078411140cb819603960518021110a0e8c2bc40cb8f7e028c06588b701130e5c31687250112331c3a3815b06f9032e01091dd157e2a6c06580a281130e5c3168725198e1e6c0ad80891b66355c31a800281972aa45a8839713821cac59887d50d6627cc49a80cb0ec22bcc36c8e5d02d6104453289cb13d5032e5548355145a1c9430d865704d618740728bb08147008400b80a30286032a0dfc475037e125a0a1c1430b2a09a20a1c1431c2644720a1c45b02860e6413087630f722ba476683ad04690e669178a788723293c0c68a6482872c3c1af40cb8146005c22d8021019627345668aa115a62b146708a7f0ec61ad44748fb70606480c6168409090e243c4af82a30a4a1eec0a142a39006330c17681fe8197028c00b8fbd0582032c1518abc81973ef40658bed14ed032e7de82c108b61d8c06542b388123402151d1ed1d99032e3dc888318321fec27b84cf0a4a257c638820917d6165a051c0a30196165400b826988b62b4c1518acd158a1ad43b186db2406357c0eb8291249a1c044f481ff127e0f7211ac7fb18322ed42088dc88147005c06585c7072e028c00b80cb1f7a1f9c1348dcf0b2a116c010823515322af436c87fb179e27a420883dd0a4a0d944b14235804208d2134c397002e032c2e3826901471d84516872507321a3c0518fa5108232042d983f70d9909a655f8ac70d6a032c00b80210fce3ef411ac417076a0edc39c8b2b007a000c24a84370a5a1472119c9e71322195c27441c182a23dfa065cdcf0042032c51687250c3633e4095828703822b345508ad3158a338455782a3189e1d8c62b88e90e023edc0ed8447029609a20e0c0211f7a22dc7878aa70b3e0aca065c3970042217c68481c1159a2b4c56280cb11d207e47eb8311069a08ca0e0c01700421d8422d81c1046a2a9c159c403154908d67de8d090ec208d41d183ad075641a412e82a500fa1314159853f0ff61cf46e442b395322cb454b42359f7a49c43fd87fd1c563e2c7c082e71b9107066848761072e) (ReplayFast.packedGroup 6 0xece1dc883f21e63f021d2c6e50a6219ea122c7dd048902b62d78fa90d662bd41cf8ffd075a269c2b480ac873f1acc6d585af0ed6022c1c7892d1f26219a1cec39d071640d21cec5830d6636ac7d48b3d13fe40c21ccc953206e279a1cbc82b060a236450b89ef13e6351c4ae89c311850e464f38467124205521c4c54715490e0e3bd8c9286eb02ac519930f115d0dc60be86db10960a5c4fd436b93e61a745da8ef082a715040a941578d7e055a164c61b0c3e18cc164832a86c32cac4288def058a285a0d2c661110e069468143498c3e04ac399421982b6354c10c432b8ab218cc2e385390d4e44ac30943238c6615644fc431d9c9e221a176c6dd1fd20a6408642e791b22fba16ec6330ab216da16ac52909720a82164c5591bc50b0616c88b5180905862ac84a70f2e184c0b08002854729d45378bf114d909c650186d884d72d6453b4267858a2d4a131c5411aa907fe26f84ba83370b5457e85ba82bb00c47fa834482a71af44cb882c803720fc33b90030dca44f2007c00f20ae006a064d097042a079406440e3907e0d0410a80e3180a390a025c6b300423fa436e877902da17440e08c30804310242ea89f705da0e0c0cd804a8037003c45683b3001e2c4c3b091a7115a01140108c8700361a7c19187b502ba26e455f8a97157a15046e78153105a1ce43fd8c8b00ce1d541828303093a11742e4415d8f6a01141318541108e05743fe804516960fe42a08c5705da07fc531826703f217447f886211631099e6e786da83ff23a47db8c1903fe0c14204872c82bb01145a58541108e2b1c35a8153105a019431083050ade057436d80d3226e293a131c7b5008a26b454c8a9b0d6623a48858c191da61cec62b928f23be133c24e849b04c607fc2e88a37121e0e144728feb13ed09864af85250545006e58988ad008a0e5c43c8cf9054a437c834837d077a006c394424b8d66281c5768977167e1b7420887848483140c0fd8b40816f150405b42358a8a150c4f38999129a281c5a08502845b084c47240b78ade02dc77b41cb86860caa0e1ca1b011614244918935123a3cc46dd81de837f0eb41d5809483732e5c4d8416f82de25041648270822702f45d840fd8a82012471880fd1bfa15b480884d104cd03f6205840104cd03960a386bb0a8211041ce8c6d24d219644f140b5834e070a051cdbb185a150435a804f0dba15c42b6817b0d6a26642338e0c809f10242ea88c7146e188444f8ef6802f2a6435a8a968027058431b8612801f469c009804f002e217c00780a301a21b0c42080fd106a3e9405a86111f41028e00780131082028c00b85c7009e116c010837101fa014c07289cd15422b345358a010d760bbc3808437251e30c41ab851f09ea1504245924704d103967de80e481fb0e2424487a7084e3e82072c59516c6220c93981a90ca61aec6d588511916086c162843713de28f42d989551f4a11240fb849d16fd003e027800f002d028e02781130146013c00980170b8e01e422d802101ca2a845698a6b1402315c3b0824081cb0e5c420835500423ef40728b6311060e8c329898912ce03c451081ab106a1bbc2db40e59f7a16545638a9b14ca150444186530cb619745ac870b22de2cac04589ef11c625540048448814703940274079908215643198f8e8027028c009847501960ca2009c017009e028c00980fd0d861e4c19a800f02e20e2403c86490a66109c7d084ef1f8612bc981832b05ba162a07ec1bf001e05a419c9094801f1c5c84b82151ec2063c4268b8d001d028e0278113009e03f423a80a3065103f6009804f066a0e5c0728313062205c4074863f041e185441c801d0371032e6fa8496814700c498380e50695004e027801708b6008400989cd15422b4c55780a314fe03f40658b57039629ac104c2ef03820fa4160820398ae30c434582691b8614941d2834883971b0c2d541c18f862d5c17783e905822394482895f038201a41c1836b07b20a640e58243113a045c37f91228383279c0b683f31985032e3c980ca81fb004c0518a7f00422a845578ce115a6273400b845b159a280435d8b0516b22334786928f06060c1407e88c305ce0bbc7f740a38042004c550804f002e028c3c9824081472a846708aaf03822b4c4e6845b159a28045828b570145070656989cd08b612645668a010d762c1446680a3a51e028c07e416d9f02170a07ec68b100209a42928f7f12be054416288e481470bbc0728a6a8027028c009816d16c61b5432b80fc82db0aac1354013809e004c3c98017019718b41f880891e79028e02781130027004c10480130146032c6fa8a708197004c0108035014614fc2c08b3115d227cc49189351f7a4a9c5f692730d762d647868703251e30440f0826481470aac9534035953637d45374013809e005c22d8013014600d442a8aa70f72032c11787b90a8202ac57488830cb622fc49286bb16b2050c38140e5872e3d82065c46f14b9028e554822d006b013c01a862d254e0e8c1cf8a2c8027008454c8b0f15262a6c1cb8f6114b60bbc3fe80130ec21c92044c533084e08d2027c04f00420ca423a8017014602243df82d71082171c1cb841701ca0d6467f867105ea16cc082831d1f4a1434189404f82da013c044802106720cec065824b02d1032e3df80cb17da295c0c68a4082db005c0448021009e))) (q (q (ReplayFast.packedGroup 6 0x40c29c85d3061a1b2c8ce8f291e6e202425b4183830629d44dc91ed04972d8c5c982371eee37bc11ccdc3046b136464b418381ae1acc5e58af50b5e060c11a8a7123b229bc50882e683071acc2d78af51796060c11ac39d046a19a43b582378752269a11ac3870752152462f41838aca1acc6d585af15ea2f2c7d480d714e2148c5988399117e1dac2a98949071e219c30d817b08c205dc9628a410246177c11c82370dba47140c141a7908e1acc4c9830511b2320c1d7836105660e5a081c5d319dd035e081840b0d6609cc223843d080611941d78dab08da12f45f684a301ae3fa4204855f0242150411d884707c220b2090c32305ba0cac3188d5281af102c5f684a31bde2d8c6c986b31b560ebc2238dc30242254c4bb80d68243102c6e18761088e11942ca8323147a0b742fe8459038e068c0d3843b0c3604842728c1b009220ac12581d906dd040e1398103158a29d44dc91ed152e2d8c5c989a70c4e0b2a081c27302062a844e68a7f07162e4c3b0824d0eea186c30f8ad306460cac2fe41038b2a1acc7d48bcb0b5e36ac11a839d060e09341b286d5070e040a1b2c39d1f520c1c3b082dd197e17f216ec5591082171c283835705ba1f74227844d1b16042211ac6b31b5616bc57a8bcb1f5209cc2ca8a6f0a460e6451d8a110646221c62f88dd11c208d452081c7034e0d94416811d048202e4471438b8d6640ac431861f060f1acc57a886310ca3fa41c58d7b0812279c09e864e84e718ec139840b080a100c33e867b08b216fc2a888410d6610f42328d050b5e36ac11d88bf060e1fc46c98bed0ca61ed425185b30b6e354c21b8707043a1534416830513c60f6c0848425115610ea212c6cb1c160c32183c43d09a21b9c5e642738c762f2c2a885bf1a0a165442085070cfa19ec3468a7f158a29ac52a82470d66396c5698b931eee0af430d86250c461d843ee8d6b0b12237403583ff12ca2d240fd854d105a0c144cc83db01260c1c2938dfd15220c34212851704e612ec3ad468d8cf618ec5e58695070e1a345c946959796295c53a8fa90d1716bc72d83988cf716fc2a885950c321a2c6b5463b8cf610f420586b31b56100c1d785bf0aa23414108822f15fe0e0423683a10a922d8c1e88287115108461088207218a18ea123cc9d0eea186c123468d9eee0ea41e883d30c4a188c6e189eb14451a2e31985070e6d19f616084848cf708bc2918f77049a0d0442085511af220d46be8cf70ece04243419007030a0e82291c5d5134a29fc53a87f1015914665088eb905cd1356574867687db204c1f6817713d509560d4846500d627ac509897d13e6322c3c3825482eb3ae417781751e5609a21d8c6730b7e141c8c8431d8c561b0c3ca84b10c1a1b02044c62b0f2a0222175c5590c661d4428c869a84cf194c304423b876240c20bac2eb009208ec0ba886702ee05ec2ef423b8476012426a831d13d61a744f9888520aa099a18ec66106390bae3be82eb10ca0a5c6d344d58ef6148c43184d51bf919e668886008cef21a41c18ca08ceb21048754671802616e400140798b7e01e2337c5d302cd19a633083b1110d199e41f8bd5004919960118bd48a33156428c465996c6110a05fc1a5017d11ee113847a8c5b1e2c3ee881e83df151c0f741258a72049431681b121c918de2268d5a823f18dc08f465588da402421c409f876e027a328c6bb07d1193630a843c8c972104283810b076e41cc7d246498d1a1a3c84544cd90ce218c1c6838f03c63c14055839913e6135c2668b7717b919164558049043e3adc38446378b7e0fd604d86750a0e042c1fa462d8cea171c356461588723c0421d460794e23c0453642cb8c0e3dda0d7c551035e0b2a308d09d154104d632981348c13218c39c861b0ca1073e2228e830b42069c46686648207152451e40979f06000c31b81cf0206025a303cdc31bde325a302c61b0bfb21042ac86330b7214a473184b90b7a042c7e581088beb10ec21c84a316be11722f9cd231926279a2f5c8410aa2320458e86c50a0a024c37845118c7a01f20c8c013043216e40c842458b7e154428388410fba091401e9191000615dc2888b2e82cb28a43a2400f801e05922f2c00f0da513ce00784f28bab003c3044025801e009202cc00f00b1089600782248b93003c733428d801e0a3225ac00f0969170e0078e808b83003c5d243c5801e0f122d4c00f0f61167e007867c8b17003c762457f801e43522bec00f144d04a600781288af3003c8f14159801e0562252c00f094915ce0078f328ad3003c337455f801e31a22a2c00f24c1150e00788c88a7b003c9764513801e4ad2286c00f1991142e0078e7c8a07003c65a44f5801e458a274c00f235d13960078e1e89bf003c90044d1801e1b82267c00f1875130600785fc897b003c97f44b7801e46ca255c00f0c0d128e0078e7086a7003c1a9449b801e447a24cc00f2345124e00791e688df003c710446d801e49d2234c00f23ed119e0078be288cb003c4e4434f801e0d3a22ec00f15950c9e007832688b3003c5294447801e2a7a221c00f15a110f60078ad88877003c5474439801e2ab21d0c00f0741105e00787b28817003c5614405801e29a2201c00f14f910063c08c8487ef1b2c2d443f18aa6186429443e99106218c2f6873887c718e43c7822a87bb129c1dec4b70a29) (ReplayFast.packedGroup 6 0xe1c312861f047a2a6454082131a46051c47241f3802a01145208a6d14ae29bc508861f0a8215bc3548fd110c609ac2b680d50536009c0f081db2265047e45983a5023d07be00a804719e6038a06bc0151166043c0238ca70fe201140d6910d04e6035c1398733018709cc54c8a9317260e1c0618213028a2d5c31281e791ca17ca0e7c343090a3474076820f0afe158c07381bb8b22108c981405f8bc214e438782bb0686017c6878b330eb24164450857f0d5d067e6b4864482e71ccc5224047802a329c126804702e5049633988b3024905ce00a8165808a053e7bb810997ee29ba06bc73314dd028e8b780a2808f035c0308015194e373c1268109008e3ddc65387f1008a29dc52b8a4114e217fc536916f03dd04262d388b30a72174c6828ff71e51035e00a807381da169c2428d1d055a44c2030c01500b3006c0f94047916620f42a886730b7e2e2c2bb804721ea06ec22887a502c9011e33985bf12e631345c34015802a10f4236865900b2005421e846d0806011c039843d088e402421c854108ca01842028f051bde08ec1d78bed08ba23944f987b501a2035c21d86a9182e0f4c1e882e902e6279a06bc6c310821c3c29c8e7905e61bd440f841d041e0bec166810909d901ce02c8015087a100c02387f119e610140398439004621042e284591e0a08ec1d78d930ca60a3405485b3087610dc4554059802a10f42368403008e016422387f1087a01842028def075e2fb45b2845d0f6a0344361837f09fe1d5c21c84b10cd2010421d85c3085a4a244558fa101662c22030cb9109462fb202cc015087a11b420180470fe210f467984051bde0ebc5b2845d01a21b0c1bf8ae7087210ec2e18669035a22ac22c4015808e0054030814f139a29fc56982e1070e1b0c5c983830c36189430f8aa11eee3aec17181ad0ec2279c52a823d11ca016406b8b57155d01660d682150b56425c37c858500b1053e0308015008e1b3c0a783a916c627041ad414f934a29e45b1838312660eac1cc4061802a011c0308a7f0c220e1c4e687f10d9e33cc5358b930c4618947bb81ad015229545488049047a018c64b89eb0426051c4f9406385d20a641214061802a01840a7806281770bd45df406380c6018400a804719e602ec0a7c3a9046e3ddc5c98f051bde08ec1d78dc309b2495205dc015134a053c53b8a570ca21dcc3b8916f073101863f88015008e1b3c395806100c60ea41c382371fa23ddc5c989ad0471018e00a89a514de187c2a084cc80c3011c39587f1002a1b3c78280ab03c627bc4be80bb06b63ddc03080630f0502ee3c586c315ce2e443f8860714ae29b42a888410b8a2904024819f086e16fc28385771a0a06bc3ee803d0c92364200ac047002a073c4e68a7f15a60e1c5c9846f1eee3aec17186c306fe1dec55783ed1e1a08b45508ce10c522c5c47f89210c9e079c41486bf06ce0db44fb8151017638ec4dd87fe845b2abc569877b0ec227342b284fd13f62a440b5846108820acc3fc8d3e839f005402386cf039e08b45b18a791382092a116d273000a0aaa0e7c015008e1b3c1bf81cf04e600d41ad8a7123b229e40f18518839f011c00a834f0aa61b5432984fd0c3206b41f8861309ba072e89586aa802b011c1b2801514fe0e1c55089cd03962b3435d822d19c22abc4328ebd1a4625bc0e7864e845b2b341c389cd064629544328ebd1726348c1648a91047a051c116423d874e32da0e5c387154227343f886cf0e560dfc5c8804119c22abc5358a9110ca2e4c61384d90c5203cc64b8dc305d20a641d1823d186a086c0e58a5485a31e2c3618757106a183c1078fa10dea1c3c91f42c58ea2156c03e4015872e0d943f880470d9e09cc00a8b9100820c1c087835b100a29c48ec8a6f1662078c508865f17de022646f9049192100561b280470d9e0e2c1b792811c6a1f2435d88511bde19841af8f0d058a27bc00a8d7712ba203424f8738808314e438786c30f16022473c82f300be1bd420e807d041e414c30786470082000c168862c872f011c2ca837f0717011c367928106de1aec4288def1b5632f21b7d27314ee26f412543658fe2011c2a984fd0c324b1433d836515222954557844119e629ac024866308d6191427c84f71d7d0d962a98619258a011c27e867b0fe233cc02386cf060f2674183835b8752092a183ca57148229b45388b3103c6012422083019c6a067a06bc5510b7e34144fe82cb01ae0812170cad324622b34500886310ca3b7c48086bb06b617bc41642dd8e7a05b2165c42b00f61b0c3ca82b3057e0c3215ec2150d6d0ace6a683010df109ce0dc89ac834f156415d8c8081af10a42d682f1163e1202023c0d7008e1194201843d081610e423686b316c6110c6c98bed0caa194c3da84a30246111c2a28183834e311a091c5530c320fc425c84b11306431c3c88cf71d4e024a023c0d7030627345578a7f158a1acc1c38b9310963d447bb8c2315ea011c6708aa1108e18a4466840113ce260401c8486808f060c56286b315ea29fc1c38c23057a3d445c9884b01ae2abc4e6804716ce151c5ab8625130a20b4423803913ce0c144fb40478aca29fc7bb87611ea22b4c3598af51096186c55789cd0aa627ec96285b902d6269c0bd817708c229541d18123023a0b8402380f304e62a442208049178e2dec5354273a58a)) (q (ReplayFast.packedGroup 6 0x647f440478b9619cc41e80ed171639641988577131a0fac3218101085e123c86f82050419008e0008015008a21fc0118073008e030c67081b30046005443f80c319c203940008047133a011408f838314de2a045498a451eee3ae45c983870882309c5ab83ed05c642d422940c3800200540228073107a06240728001008e008c4ce8015008a047c1c1807314de2a045228f771d722e4c1c380e307da1894171823d018630c44f3852111c90396000804700e6008c00a804510fe051467080e50367187c2b6869110c60ffc361876103661be2072c0230002011c0a28015008a043c02f807314de057c7bb86c3196203943b08617019105160008015008a008c087805f0706051430f85410b9a2fcc7e8861f10c60a6c2a08a110ade036e467806b11ea25742f380da82a706341028722828b172c00a8673004605141b94047800201cc0118015008a21fc023811f039e338413981d50c3e15bc2b68fd111361a44260886301b203541ff87610536233c46e8dcb1206054c24a8fd906ba04520eac023039e00040238273002a011408f845b14de2a4c52283870bc63ae47bb8b9307062d5c1f6862511b609a20e7c015004601cc2e380e3002a19cc41e800100e6008c02280c3028a062630f85411fa21a441c08bd5163228820a2c145002a01141c18023135a29bc7bb838705de2e4c75d83ed07b2186c0c48c30828b008c0008015008a047e54d861f05fd011e000807300460054022810f0ace028c02380e5808a0aec1a180e5023e03867e8838101c1047e41f80450af2296c7bb838717aa45d43b0861707463f0c196404784e6011a072ca6f14e2187c7e88c731891028e137801480e7008c0008015008a375c30f8a6f152e3d4454d40238002008c0728015008a20fc0d681450706047c0e7819f00e6000401180e5002a218c43386910ec20e0405140739d762674022862513ce27ac7bb838707da0b8c0ea823d11ca2d5c03941d5948628fc52391751862287c615419f842a425c0cf84ab0dd5047e0d6883f0aa2047c5ea90be839f29b4520883f14e22c0422086c304fe083c0cf820514ae06865be86f6828b03940d68015107e0004011804514f2293c54582ff070e3ddc30d823d0ec2047c554844116ae19145328215212e067c375411f907e16fc5c585510216162468282590969008e07280010852051408f8022828b186c86283bb0d21047e214811e8047005441f800101ca19bc0a2842908b601144d28a5723c229dc5ea8023057e1d845ab8c44828b0394214800114f22e4c30d811f92f23ddc3b082be81cb039400a80450002375c31286230c362f2c092811f028a3aec4f381a1008a073c7a88aa5070e08f45ab82e311c9073e00c8f76828b2f2c53a8a4114da41b435989e916d235644328af503f20e044f38aff062e239452b80d3038e177a08fc001002a011455f8a79023e1acc7bb83031ee2006455441258bae03b468e92c50b2611a41f7842e81cb00046eb861b020607542e9845b002a01143128623179620fc072811f024a3aec4f58145033e06840e78023048e2a920e7c9611ad22d5c350852510023bc48af41a19ea2292a0cfc3410f8d051641f85d30ce62e2c2a8810b1d363b4485381ec824b2f2c53a906d0d6627a45b48af5188a174208fc0451bae18943118bcb10fe2afc53c86b315ea0e1c7bb8c2316ce279c46e8019130a1534554882d16ae0c1401c89f681cb040c00f84851a3a4b1470b80fb1a7a0d0c51881eb0702105c2ec8fe1240d028e361883f1ec209fc1028d6280ef0afc5ea40738cca1792034c83f039d018621480ed0bb63a3c2c980e7057e153c0d5405f9382011e3998a9a8003005402287f1194e011c201845d00c2101402f845900e6028c21d80690876329c22e811f08722d7c3da87cd0f96011421c85470b8620fc22c843b194e117435d87070936309c10d821d0ca603cc000833307b61b9422a85310a3a13840d0807680d3012435d8465088e150407e814700d2097c17480631dbe2d4c39f86ff093a11ac3278dd28147116420288b3194e117435d8465008a21fc29c81250e1e02a421c8ce101ae0c0c182883f0bc645bc50b87070e02168410d87b501e60ccc1df914a80e7011c02f845900c2101400a8ca708ba1aec20184650fe20114205807308760a740a380fd088e047c21c85c30bc61912039c40b08b210144598ca708ba11940228539024a10e42a38bf506060c1441f85e322de028c50b8447178e16846a285d3043603cc32983330782369202fc04700c2101400a88b3194e1174201807300be10ec2328045035a4434223843901ae0c140724073808e018420280150806102c4598ca708ba11940228073221a111c21c80d706060c1405140d79df2111a061ca5b213a295a02cc2150a6a168c84b8f6106823304234818f1bd601f437282f90fbe14bc94f4047802a016406b81ef0186005465380470d9e1fc4022819f133a2e4c1c38f770c4618940f381450426348c472814716ae2a0a0f3ca63149a2a2464b804900c5067e5208a7114da295c084c44116ae067a061c015194e035c0f780470152016400a804502124274061410984e60054022826314ee2904538810914ae29bc3b98b571ad245bc5c181e683df035c00a8125023e07bc00a80d7024a329c3f8804503e626740b98f771726) (ReplayFast.packedGroup 6 0xd40b8833501d104ce19c8a6480c3000401a8171066a03b42428d1d055a15fc1d0818b029a0184897805701ce04ca0a6c001006a05c42428d1d0afe0494000803502e2347424282ad0742062c2bf80ed00960d3c19a85db1936164c23f86ae806b000419a8035146a05340cf8215212e3d84234818f0742418c15481c100aa10b41288f23043621442aa41c1800200d40cf8f61212e063c1d082a9029a0cd410a8cc10956012c1a785ab0e2e0af46f590c904b6120c2a5822908fe33d4356414d800200d419a819f042a425c29a8f61095605340778055012637a41d0419f800200d40258101867604a201ac04b091e040410a90970ace3d8415d84ab01a611a437c83ff247e10b40f2818d243a00d436a85750ae2194c30d84328203123c117804b0baa133c0c68543177a04040cf843c830718ac31a84a90a35040629f81831d7a04020d8c551055d068e2b98a908307102c3598182833f14fc6bb8101158a2b4c5b486b300fe2bd442385d082032f2c2c08669127a040455f404b80020cd4025817102d203a47f180210312000419a8171033e1c5408787f1177a38d419c81e314b6073c3998a590e1e14e42f08d0f00822ccc940807d0ca61a220cfcbbd000238d419c8b3103c6295c52d8a6113e63ddc6bb840082630ce452d402181da347424285d7035a279423482ad0afe07ac898807d024a20c42a981d10a720cb4353802119e903a6160884105b2262408285cb211a0c4401e83c30362466c2db85bb01d211a41fa847708ce0c22025c001066a08bc025843d067611642478561031a02d4223843b0872170c2058e35034a448c3598006809700040cf8131009628d40008335034606ce8c08b91042a20bc2aa8e0f1c85068e000833b04e629045238a4b148a160c0e0404b8262067c11787f100020cd40878561009602d615d9180809702d40bf804a816b068c5578ac515223384550844125121acc5fd88cd0be202d20d1c1e303462a5c5528a870b02073a0d1c1e300020cd43598fa91b5606cc1d483871b2607340e78a9318be284420781a305da0da20e7cb3104610736848827315022a0c0e0cd7703772cc43b541b394de4764536840f131d04c60cf8001066a063442081b30e2246047b08215212e31940e686c50a0a11a4255818f045204c44db807d0f123db461c8473234106ce000818d146a067c3f881b317960cec0b941b3800206342ca822f0366095c19d84c303c6290414486b3081e304c6c983a9070e28446ae82ed147a068c1b441b3908204842e3855520f60d5a0cfc001091e28d419a8199033e0cec167419f80020cd40cc848f045e18640cd82570fe2000419d81e31482291c334828283371f3c24785d319de34141138207061a0be412941998f9e123c2df85071a0a084418883a105f2094c11382290b61062619c8404826706ec099417f84e61ccc5498f011501059e44383490cae2a4a0a2ca6b067a29520a0cbcb1a6e0dc2085c41905e904062c1876a81fb1c3c68f40fb8582273a072c0ab0ced030e29f82e6814f154c1dd84810a221642050c24d10ca33c41c38a750d6a0a8a04ec1371b1102667a88a9680ef29b45378fc514e9012e5508137014e2aba011c60f040e3f92010c09d013217a200ad0c501f601f2000c015008a000401184430142008421c804b087601dc22384cb0932102c06886c3107e20d430b80c9040a376c2e440778042008c02585c30876028422c8439002a01142a380010886309c07a80f709322d5c41f8077216a030a03bc83f08b2067c03b8b7d0809030e20580e51741012e01180a108b2008421c8015008a151c00084430806119422d85e316ae03f422380c30096102c0808405042a425c38b84ab01a6303a080c2ef0382080a07ec459008a178c2e9883f008a110c5ab854708ca03f40b38429080a01dc2be845d1e1a144c5ac830513c501de41f80d100ed03f62e9846508161acc423882d060a03942028ba106821f3c50b8d05061a0b8c1c0828a81cb102c359846505de03942d084f5178e17c407986a10436239419983a3138e3e1c203827681cb111450b89e323f1028e2e983410f8e1f3c34180739a0a0c32010c023014211640008403002a008405184430876111c039883d08ca01140718405040a335c7d28bd50afa117435d928f01f9028e339883d0b7e15442bb84370a7a484c1fa86e28043008c05084590002110c2018015008a116c051844701860084221844708b61194071840505de03942be845d0a7a30c4947819881cb01142a086730b8e20f45ea80d10d863e941078fa10dea0ffc238847d0ada15c40cd861b01a6042c353914714410086022854108ca102c35983f9108e00644168fe913d20c1401040c3828218841c2817e814719cc2e3883d171615442ab85771a0a10dc226830d00f6028c1788429102a024c3ce848106420a940fb40a388161acc38086e51a5502860008023002a011405184390a8e028421d8c2701e6126406180d10d8606b4022883f068632c430b80c90ac5030e281883f06862342050c023014610e400080150806110c232804508b602842238b570096102c2b382090809012e5ab85470d6618744238c47060a012c03283850eaa0b8c02740a18bc2008c03084851a3a07e4234850b07fe0282051c001002a008c0518047088e054c039c40b0abe)))) (q (q (q (ReplayFast.packedGroup 6 0x18421e80770c2a0184000804d016a02ec03b8447010615042e58057087a1ea405084890f3e034c6fb8fa08107018421e8001009a014419185f5063a1ea2030c04d0fe2043c03089cd01061ccc0d68aa08107013405a807700c22a44535807f154200043d48323063a2abc5668c6d251245bc0a380828177172c0768e590aa203ac2158b0a80c302ec03b8001009a02d43f8810f06860aec3d481ad0f3e05fc24482c1180a210472b809f25b207c41d18fdf00c249c205dc077009a02d405d808980fe09cc08780010f520c74044888524e234b4508833915b61f54061895a8113433c19c83ad075609cc07c8a11011203ee541895b154e0f1c44140f99502136c54940bb834e013205ac34d0169018630f8060813b1e2c3618f7305e6416a044c5810112030a03bc04d0002014615d8d0f0f5101360288077080a10f404e804d00ae111c21d855f0816043c05d80ab0ad2034c05085cb08721604804865720360eac7238b088177111c19185450872306c3aa80ba809b01dc04e840b00a20624202804d087902ee23280010c36047c22e8c2d1b7608ca026c45b088e043c00083550132151421c81e30d660d8c46c88e5117e320c41688d3009a03e405d901b017a2c2207cc439088e11941e28c4f017210244f188eb03b608fa05dc1e313e624dc491800106aa186c317811f02fa05dc22e84a307b23abc59a8508813b01dc028843d01da027402b85d700fe02861a1813901e6041480d8438813b0054000407f8c32154c962407780fe01443f88077009e02745628a911f8a2a8204ec09d009e0d0c07d80ba813b025c027c343000203b42eb84851a3a279451882ad0702417486285931d5613ac15c804e80ef0d0c028807f00020c8c07c8077026e2a84670809d0ada186c08f407784e60004050861b023e0934432801700ee0e0409e8b3703f20a5c18c80d31fba2a0c544858111b22daa050c1330001024605580a080ff01fc02887f1021e000400a8099012202ee087809702561ccc4338167152e0e341d680a081330d0c60288411cae041404f80ba812f187c31189ad14b61a2c54b4015890a34741568395002901fe000809900a20c8c5e58131158a29ac5508ce1155e284403f86b31cb601ac47088cd12ba249c0a082190076025c3078635077905065628e5b0d6600041aa824d159a362436d916f1f3607ec0aa4131800204c4099c8671ac20e0410c803b1f06183c01a41319796000430d811f049a21940be80170c4e04c4092cdcf157a0e3409241319b9e2f2c57a81bb154e04966d586fa823f00ec307819081f303b400083431a3a27941c0803b009d02861c7876a813303b42a985db180e163c31e8639083601f4925820b02c6173a028c051013210f42b0848f088e15040c684390cae126a04cc0510fe2043c24785610122123c3f8810f031a05fa048c9cd0e662a82030c54100c10146028843d0ac2000401783230be901de55e8a87154a2cc41c6853f1f722daa00bcc89152e005c1b840598a6e1a9a017c249043200ec3a8860f005e19c42588db6805b18cc01640518002123c11783230ac2014404e824d10ca35840be8dcf239a050481586db15ea2fc409e85d118c62a22028c2490432031432380968077086401d404f849a219201dc27d1bbe1b2c82e878f0ebd00d6000821906f60e8c1db88870006194c1de400f8c3608aa000c001066a00d4022800f02e220fc028803b042a425c7b084ab031e0e041d082a908f603245ea85550dd6013c6a0811e809f425c7b0818f20c611a410a84ab0e221e2402c842c80770144000800f006a011418a803b00ee047c3ba804e80ef014401d8001001e0c5401a883f02e20cd43e780911bae155430d812d1af21d9c67b8469218d0146007800106761162027c165006900ee01a8ca7049a000400783150002003c01a8ca70aaa1ad419a804a801f00040278099026601dc19a8035001e01140c481310c3e219c5fb805107021d9410b820f114220e401d8cf0813300d43f88001009e01dc19a800f0aba3f8c02281890262043c047cbbd0e6501de027800f00d200d2027c00f006a01140008335042a37b4586804f088e425c25585411229014601a80450c3e000419a8867070217ec18c404f809e003c0008335042a2c342b38ded021e00d4022883f1ec212ac1c084690df22194433805f085a1d9430f81e51a29013e0078001066a02d2007c035008a00040078189009e0144098861f1bad01460078001006a0cd407684851a3a2794105808d0afe0e8429d85d9191a175c09290031c65013e000800f009e04c401a8ca70b1606245fb8044809f00040078035194e162c0c48f951a39003e087848f031a003c02780510816111c221843b099610e2028c035008a017c0478076809f0634247800f006a01141318001066a329c6e780a10816111c2af898e801f123c01a8045031a098c00d810f00020cd422d8051001e178438d809908ca100c2058447088610e435983f9108e23340278fe9167e052c20480f90c9e0982027c6b3105a0c1402283f909261de4909819500061d5429683ff009e122c21b85f0813300d4007848f021e011402f8dd7029e187c654408fa13a0262030c56d00561cca025c08f10c900d6000803500c204c40258133031205a43df814d1fc626545de865f113624cc16d414d8002) (ReplayFast.packedGroup 6 0x128408a402f800208642ac83411082027c7c183dd0005007600e8001004a00740178082803b00740268dcf0682016c025808880b701346e7802f003a00041a082c300b6012c858404d805e0074026834f10c6219430d8381002a00041a087cf018a0a2c1898767020603bc3b4807d083e12bc1fe84570136366429590a70d5501360008249003a0d04862886507020c4c07787691aa601f420f84af1bb900be017804d004a0002044cabf158a001455e402f803a01346e7802f009e0d04025404f9b9e2b1455e8dcd07d100be0008dcf0aa200741a08841208a129c0258c21157a3734304401d849a00743ba804f154a00bc041c001068204b460e83b9107e0ecc358821b15f60a4a017c7f1049a00049328855132a154c32986190ce20b5410383f6803b093400e8ca7157e00646538aa9000200541a08c1d107e028c10d80fe803b08bc00a802f0039020619d80ac805f00bc1268015000209240408335009a28d419d8a470cae02fc02d8256809b01340004081805e013c5e5824d000209243958565045e00541aa8081155e2b1452a85470f021dfc3598b6716ae35a4416898502de00e44d3840111ba0bb44f98949082611042f84081868208bc0568aa51e022a1c02dd0c50335013e000824d009b15441a080c5190221040c986c90ece0cbc67b8080805f093411780150036007655f926502022704056401b805e000200ac015009a000400d801d09be013c00684d0809f0054026804509a1007600a804f0002159c21d801d001a063421e8f010871007600d8015009e01342218567087635641178045003a10f421c81a5053d013e00a804d0002016c006843d01d6013a02dc0150816006c0268443008a10f400e843900fe15141b18ae9166222fc492805b09a2137a02dc22f0036005402684d1201a2cfc0eb82228037005402680010036003421e804f002a0004026801b001a10f41a184431eca395a00dc015003606b422380010f5201342218045087a016c2028ae9034e10e42c08b3113de259400a8045098a0134221800109a230c418e852508b6126202dc0150ec2006c0d684470576085484b801d0df2034c2a28df68037013400a844308ca0004205801b001a10f402d8189080a21a41778ae9015623940388f87074621544c4843880b70054000804d001a10f40c6804f8872195c279401b802a0134249801b088e102c2218465021e011421e804f031210141778ae9003a10e42a28581166222fc47288d700e21d5420786d724f5013e00a8045087a0134249801b088e102c2218465045e007421c85450b022cc457488bf11ca249403887550da220b42688143201900760228343002a013472b83a302b1006e0008343002a03b42428d1d07260e5403f800d087a123c4f2808d044a30143da8f0f08710056000801500360074006814c803b006c0278bf680370004022801d002a013c099834305761ea418e862b0036017c03b886507020c44189820f01be183c21084ad07fa016c2944077955e0014553405f9542001454c401b800200743d4862b063a0134022834f003604cc56980891f7a220c2f085331e110076000805f00ee00361a18025077220fc1978eef21de216414993031f0600340c2801c80ef017c00a80b480bf005400d804f026601340228543099e2ef402f808318422b7c265807680bf013c0268015099e04cc2a188651ef614fc5de8ad3157e160446c838d167900560d680150037023c099800100be04e400d80248273023c24780b5809e01345fb84ce811f013c09c405f808a017c247822f009e04cc0268543099e2ef44328f7b011e020c61084cb13d20e341e6816d1005023e02680450266150c44d804f10ca3dec29f800106aa1cf40418c2102de1acc5b489c7021a311a041c04f10ca3dec29f88d915d20e345f7405f809e04cc0268ad313822aa44328381071a0e3c9498b310ed62afa027c0b5011e013c3b0813300020d0c15d87a9098a051c02f87650efa020c0128c1d0cce185c7e14083829a187c099826310ce09cc041414d80be04cc54988551541017e026810f00bd051e000804f0f52023c3b08133009a011418e862b069e48c404485e1084e14cc7d084ef0d4a183c256860b01be2e8a05ac1ad009d023e027876102660134000834d1bda08542b39215161a2c9437c80d307fe108491f80df1d4a057c8c48570809f1d840268001092602d40478343183a0ee441f832f1dde43bc2068fc30d924c0a00ac001002a013a047c147016a01342498761026600042a19265011e195c07688830f6a10341a189e4828f04cc026804500fe150c2679265177a14fc2c08a11166205043be8ae917dd050655f8781167902d60268001091e333c249876102660504047801b877220fc1d9801b227e02d4001408f809a333c099810f0a86499432b8995011d05061a68133009a000402285430282186c3158751189241741634141818a183c33882d5208a3e0c13d860b105e1d72099c001009a04cc07541399f2a4a4a09bc0ab09a904ce04c815281d70c8c07585cb009a00041a1818d0132395c0828057077204e40698569099d04ae3b0849305d609d41c98061089503ae00080ed131a0e4c68e40db8c7218f4578924a816b0edc77740a18aa620d2041c10f0ade05e406d407793d23112030c6cb0e41013600081110106)) (q (ReplayFast.packedGroup 6 0x220c329865708720a346f085c08057005c00d850d08ba102c0008355008a10f42518883201a16bc2e08dab1bde06a40e1401b8036005c653843d0e56102c00083550d6616bc6d580ab13e6237c49a802b080a00cc21c85470cae402480d882d017a24c45d88a2f03f61324285402b994e006c21e80010492431401584390c9a195c8688102805709140004029869e072a013c5b90d0a19c200ec37513cd006e000801b0095005e00b8001004a009c00b8045003a0054395802902e22f2c015886310ca188c312861f1536291454b8a5b071a27a47f48cc3029627ac46e8c4508c627cc47981c701b900ae0158cce8053000400b801d005221941c0843f00730ee441f8d2501ce0cfa014c01d002a05c45e58027002e011400c80291496298455f8aa522be3ae41c18d6916ae3cac92988dd0442087c4898201113900a600e8017003200540b88bcb0e56009c000804510fe014c1aa877509d21e043598b67130a2aa41dc883f0a8e2d5c6bc882d007200a446580bd016616846928437237615ec82e40299d5e07ec70d87d6804f005c0888000802f0074013824d1b9e005c044920710c605f45e58af50db2212c4f589e717d6392c7de92a1254e016c2cb83ad07562ca41b58ac6802f009c126801d002e00a404088628053005c0138dcf049a007400a800106aa1594027886310ca1b6c311862507020e340fc802911ba0c5c36c894901a6016c5358a55159a07ec8b7854d07222fd400480bd226a104a00bc0271b9e093400e8015008605c44318865071a05f45e58017007e2a845358a5500da2b346708aaf0c4e45bc2b588cd13d626bc4f9403f802e010c0984017804e093402180150ab200fc431861b10ca373c319832b002e2fc4544888d0c11010e0138dcf049a15942a9886310ca2f2c1b8803f9b9e09345628abd1b9a099c621402d8656010a013c72b004e00b401f802b099d00fe0168015004e04a4395801d02e22f2c01f85431ad201345358ac524ca2b4c1778e5b18ae0e0c3508f2b13d501366b4854700020d54037901b0cae351c1b183ab01ea1c3416f8a2f126a12840338623029100fe01680338aa200fa016c015004e04a400e802d0a862f2c01984cf0a7e35dc0b8804d14d62b149328ad31cb6117c16e8cc2809b0054094801d179635dc0f1804d2122030a019c027179615940198ac524ca1acc432837110c500ce013801d002a04a4016854300022cc42a98bcb02e21864338827b056a38d4472804d1f524244019827913cd013671a8a61157e11e40ba40338aa6159400a812900023ea48488f1313f60e7c0b581c9134e05ec1d185df06f2068c1c9830c805b009c000855905d618cc095839304ea218c030861b08960584016803305a9009e395801d002a009c026808f04c6024401589ad148a2a5c52d8a931f5202044a74091802a00745508a6b158a273452a8145155e187c6278c490d66104420480d901aa266436d89b31c5a2d5c20089f2811f0004046c219023e1cd43a8404d804e1cac00e8bcb009a02044318867053600ac5508091152d020604b8be4809b000410c873505d5009e0008027003a012c3f8801502e22f2c029808d10c6219c3b0829b07020e3c04085d3009a431413a844b0e260df435888330d921b2c3b3867f0fb604fc06381f90eb6163c24a83ff0bee1b741c44081802a01ac040805b09ae134c61e408d8002009c00e804b0fe200540b88bcb00a6186c31180810ba614e4677804d04fa1e3c6a9905d0302041c40786ae810301ac0f1839921222a947808a8680eb0a5414c8c3480d700545358a55155e0424548405b81561daa026c5d30a7233bc20687dd10161d0a025c55307c6086482e837d06f628c4188831f067d009e0008551004e00fe2df8d05005f15444208d7d00ea35e406740278aa20f8c10c905d1b660df40b082750a2100760008027004a009c022872b003a00ae2a0861f00020d54433856d071e0e340158fcd10c6135c03588cf12ba240c7d383df0cf1007600e8027194e01141178001135a2a6c6678a971a6e0e0c64e86db0c4a052c4328af513d20e044f385d111ca076c0cb882d21de00fc1314027803a08bc013824d1b9e00bc3f8805f0112481c43186db071e0e3431385d103b604f4416402f804e373c126801d045e0054017886517963584026817d0c3e189c1c6806b12ba012c092805b0db2102436d85550eda07642e8404b99c2012c562405b804e093400e8865045e2f2c0268d610c4e02b4092404b8db60434416402f804e093400e822f002a00041a08841013e4114001886507022f2c6b0804d0c36187c2ac84a70a52184c25980f102c6081c18c4027803a00bc0138543099e016c30f804a80b7133c6bb853f1796218c433926507e60a6c59883631476030c5cf814080970004062860f0682186c16a86530ce231841da82291a19009e00e802f17961cac11787f1009a006c00a8bcb00020d54131861f1f9a3f440b98a11071a15b443180d509ae009c64b806b119e002c85a8f6f12ba240c3008501009500be00a802f179604a400e84cf00020d04420809f208a000c278805b0c3e15047e888631d3e2e0c14d926509ae02ac4f3814115d2239202dc341108241140b0861b0256218a026c015009a2912017c02f0fe20074117801506822f2c0b980e1009b2a840408a968097) (ReplayFast.packedGroup 6 0x279c4f588dd11ca1a841108f0d04d2231c07a8c268057004c00e80010e56002c00a802b153629145498b63009a0e8c027c31d007741741bd837902b64c4a015c00b003a004c39580150002078c4ce8027206e00ac49980e480570054527804d1551009e2a9831d0c324174013401d8016004c007801d005648c402e8e4a8057004c00792a725423ef40158005138200d2015c3ab1422004c0078ac7137a226c4778137142609b43588700803b004c007800b00020d5400f801d139a48c45668ad31402218c76f8079160a0e0c4778625061d00760058013001e007400fc05f153500760058013001e3ef495086530b7e1544009800f108215dc2db84370a0a2cac0508ac7137a40dc4778136801f210400a80010cea00645ea87951f4a4174632888f06363492005c00f0056005400581b90aca004c00f8a55159a2abc6708a11168e013c00e8e2d0075013e8b782130e3229aa01dc001002a295400981c701ee05444d783d322464a240698381086e2a4484b81ab062e1c3c29c863f050a10740b1401f8372007c01ac03314221aec6f78dab075a007200fca11002a06e42b280130d9e293455381e31c6a14fc5b788d905ce23941c68c91128a21943b08dc30746007c531807500c6046c08b85712246111420a401f802a08541a0859919820cba007c00f00262e44015800b0fe20004046806b0c3e1c3c6358e9e801f00ac00581b91422003c30f8fd117ee3c140558e9f0536078c47284d713cd003e009878b00021b0c7b9803b0c1e00d41c0905d001e219a00ec8e513e6348c43188650c4e1a5a005c02b0026007c00e801514aa284456686bb0aca27342ca800106aa012430f85411f9a218c0978b5901aa348c3a7834111d62534535800b03b642d40f0913309f500762b287f10026000402480130d9e187c2a08fd117ee173414d8a111d3e135c00e8c96809321042ac826d163a1b142828163200e414c3d680490dd20c2c3018db30e3d01262ee878917be07a2021c78b003100ae0098015000200ac0278043154226b4549874d1a262a6407c81e310a22cac71a8b311e1e3c3438785dd043610dc29c89ef00a6296c246895d13c6107460880b304ba07da021c0010026016c027802b0fe200540368067015201944ce903703c6433c02487c9008501b6000801300b6013c01587f1002a29545358acd155e2d1c0548a910882198c32240678aa60004009805b009e00ac3f8801501520194000835503c6433c0248c430d7621445958def0f92194c6d5821d075a286c30480fb124624d43b9844504ca3042024ca89154e012422081a5060101965268a472396290a030c5510b7e34140d8405b842a1c440fe8db917a21eb2027c02b0026013c55089ad0e9a344c54c88830e02194c21b837704da40dc021404f802600540008551015200fe2df803e8087078c4068650807f34140d787ad0362190c10b924b20421202015c013005600fc361878b002a00045508a451526078c71a8043011900fe01580130d861e2c5c8872b0fe21b3c00a800115ce2674046903700d63c1405581e311be23d401f804314ba2a0c024864501ba013c44283c910ca219c03a8234809f013c0f186ff11022d4c56d83cf0732188c433404f9106221c37f83cb16a5010e00083551e1e402480d85470cae1ed407a8e6b145d00fe00a8a471e02290a015c013003f1e2c00080198d860dfc6408fa50162007c7d081ff1d49005e06d8590802700ac0008025002e004c015803f0886005422c8447008a102c00d84650032010c21c8b57099606743e183d4803715041cd4019802e102c0098447005600fc2218043003600644f4401b802e00ac01f84430026111c02d8595008a21fc205846500020d5447289f3009e006c032845b07a9016e20580190295013e46f8119012a240c31080b68087011400a84590002065c71690ef0b3a10e201fc001022200ae00b843d0026111c00a845900561174019840b185a1434232800106aa170425188511b56310c6f78a1b0352248c01f8dbb1d5e284c7988a0f01b2142459185ed0add00fe00b80130056143421e8dab08ba00cc6218def0352022c48e85c1143624d442884a30286035c0ef4033875637e2015c017002a11642058013088e0cec0158443087a119427984d10d662f3c5e18dab02b2086c14883a3037e072406c811d01e6166c1998841087100ae00b8013088e005422c840b000202341fc8541087a02ac395833b06aa1acc2d78dab011627bc4f9882d123a25544ae8033087200ac2028241125e150400480b9017a0304250856f0ad204742fc861b0b8e14e409a403380020d548048113203500ae11780010682210482280c50286027c01e8fa5178e1f7400184370a6202142de401b802e004c2238541002a116420584650abe15a43aa80d500e209c2009c01b002e102c0008013004a005c205801b00260004015803f003600cc0da801500a6005c202844309ea30c421b85c30a3e174c248403f907e35e415883b90f6a34ac6d6868f0d262f5a019c0170816006c0098001004a005c205801b0026020c015c4c70001004e221800106aa10f4268834f15d22d8c5e78bc311060e8c50d821b0522194c4918f310b3e00ac21c85c30ba6195c00a80010aa6186400991050b1900ae42081930665006e00d80010056009400b843d0946))) (q (q (ReplayFast.packedGroup 6 0x93a003c003006e023402480030bd600da001c0070006000416984751e1e00040ee8475002e42443e987d50016218c433838f003d002e00b801b0c4a188c4f5800100160b4a00fc001002e006c169840100172cc44f94003800211d4003800b000602341a282d3166238d400f803313e5007e00080170502007c6b080170036189c31489ea803f005c000909103b9002e000800303ba11d4005804b068a43dc00b8001002200c41a285530d661822005c001000e0b4c00181dd08ea023430c801100020d040cd895705c9001e00081dd08ea008c003834b00160a0400d80170d66187c81593191cb600b4010400b802e00040ee8475000e0d2c98c8e5b004616fc2a88d05000211d40178345003e002c32e8c42803f358400b400b802e006c312862313d627cc32d8c42800f008c0038003001616fc2a88d05042221041a0864b0586411482f81d3218a00f402c400b8016007a016c279002d002e2e388410682192c822800a803f000400b82810c3e150400f81dc8047005c000800303ba1acc23a86330ab202341a2803100221822003c001000611d40c680010b9602641a182d9020a262424482c100ae00f409d85bb19fe0c440e88437044a2cac1a24003800211d424b83a9000e0b4c8048001000e000c1a584970056077423a8023006a0a02003c001002e001c001834b092e0e1c01682811fa200de00084970056048401b876100c617f201bcf77002d00b600081dd08ea00b4252801b002e4c6472d86250c4600864a989e6800f0004001834b03ba0d0c00380210502008e0008497094a000400b801b0d6611d481582d32632396c31489eb00ca198432f89f2800f0d0c07440038002005c01b800700b6125c01583410046017c032865300d601541478cbf068216e42948613097244ac662843100ce0bdc001406b8002018c38e85390682008c2dc85290c2612e40788cc500ce000c8928d53030a0c4a033c341036e143c32040658002364c23a40638c36129202fc001002e00dc02d8497005604847bb8b930ec2181202dc0170002014e140804da13a125a003c001006e0a0423a8497031a0b4c000853f021e08bc2b082e5088238d46c986610002077435980070b4100de000849708ea0ea401b804d009f4024169404d8682066201bc001092e00ac23a80359b26194c4d18122805b18642df802c805700040de401f80020a0460d82e4803700041a3401780020c9a00ac6c501f9004e2a98016801f03bc40a87ad1a99002e0858002800b01143338617003500060008005004a002c0028045002600540008667001e185c00ec01b0f2a41747b0866b217a3c9200dc667107e0ee436186fd01923f0c149833321de0c94066400b800a00040128005002600043618ca7001300241dc883f1a4a09fa004d05d072a0b2a002c005002a11640058447087a004c367800106aa078c004844309a213cc0ac83a3003a117429e85130d764a3c2808a1b124624d47988e050e8209541f2801b1821007621e8001001e10e442a804e8013001421e80130016111c00a845903c600041aa801d08ba128c35d8851165637bc6d583ad011627bc45f891d12aa007c2a08f0f16b2078447581430012035405e91350891007e002843d0026002c223801508b2007422e8def075a078c35d8dab011624746218b2b143624d421b885109461194000804903be10e42a285f5045e3abc387853906c20a1406a8df6803b10f40008b91001e10e40468f0f0c2a1ed438785390139002e005834f000a110c21e80130002007400f80350056005400080610b7e01ec1c98217062e205401b820507ce16a201bc0610726085c18b88150aa216fc283807b1082145c25f92d90c6e024a01ac34105860184015c8550871007e00e800b000a004c27e807909310076002800b09a210f40098001001e10e478780268017002c002843d0026007422e84a30d7602a421d8f0108721c0444181af086e194c3a9401d80160014000801300b6101421e801508b2119436180d1001e2b9c21c85c30cae2892005c0010026001421e808d0bd602a42fa4005803a002c19a8015146a05c400f834f000a004c84b80150d86003c79185ab051e0f9a00fc013066a00540d98170800b1554002833b149d00760058335002600540008171042a425c7b0905f102a0e042158d4310c9002e005801d003e06e4015804d1aee14fc01a924124622b4c500845b0ff61cf4477816c806b06e4953858116de00d451d8eb9158d00ae00e801f03721594005800106aa1cac0158aaf19c22b4c508889b1d72279c4f588ff17d600dc30f8fcd16ae283201bc01514aa004c000831d20ba3d8453582ef00760e8c1da83b707ae000c0e3860d0d421d8401b402b803a007c0dc800b00563c1430f8fd117ee01bc74f829b09ae28ea015c1b91422078c015889b12661efc5b1899513ce27ac51d8917143e36ac0ab87a28057078c50880010372004c55480c3063a0a1c1c6905d00fa21940ad8f3b1b85007e00e800b00260054015801f009a014c4e68a55248248c45668ad31402218c76f87fd120213f44778625056e35a4625405380160074015804d003e004c00a92a11f7a194c78785530c3213f4309852909ba00a2026c077155100ae00e800b00260054000802b139a29545508aaf15a6009c2a38b571ad23ae481b838311b6) (ReplayFast.packedGroup 5 0x1417284750016125c0d687bf0682085484b8f610586021c82f80ef102a43146c880af0d0e220c27384e30ca600a428a40118002001c007867505a62154013400b800e00046fa8474800b005c0008011008a002c140861f10c6000c00b8001001600440078761038a005424b80190009005600b8001002201140058013a13a0a02005c0070002004441f800f0a6a10a41a582ef0ba605745ea83bb00160afa008c001000e003c23a87bf0022004c5f6849707f6000400b82810682085484b8b110ace1c5c7ab905f01a603c441786c3208a35c47e681828027000c0008017000e004414084750f7e003c3b081c500260b4c00a8f0f0037000418e860d06b200ea00ac00105ae11d2009c003002e00040e2876106fe006402640118006001c00084750f7e003c337834b18ae000400180170852174c3b081c5057e0eec039400f8006005c003800103ba0d4c3ba86b3001e0b9400a801305a635cc1a286db03f2004424b8f950071004e0018017000e00040ee86b306a6003c00a8013069620fc3ba8673098e011c24b824f070e315c19b86811bb100560008017000e07740938cb28027000c000835311fa0d0400781f505ca077424787cf00aa16948a0821b07622f24169400f8006000400b800706a601140ee8775001e000c00081dd06a6004424b802507720004003801703ba1dd443288630702186c69281028023005c7a88006801f2fdc140400b9e8e43140778592800f000c00083288007000400b8003194e00c40128f77092d000e00084750006001c007800b050200441698657086a0004009866d05c9004e5c8870f0a7202743da8f0e8023000400b800700160a04008803117ed004600780430005002e000800708ea002c0088187000602a400780bb0aa200fa005c001001e000c003847500160b4c32b8c7f00020b4c3618e75218a02941d19008801f000400b800700a6000424b8475001e2fb2005c0030d861e2c57385bf00160fd43ee400f8002125c00384750752013c000847500221ed4005c0030f16018410b8dff0d8606bc2c38e77062d001e0008475000e0b4c00d808d068a004435d82a70002000c003801b0016023423a80110bba0144007886d20ba0dec0ad80f105fa01f2007c5390e1e1e7c3158427002a3e841428d950541002e000801b000e0b4c001800b003e0d1435d82a70e1e10a40078012803f023400dc00108ea125c4d18001092e006c01580030f161b0c23a82d10eae13fc41884b1008248fc6c983bb1f42194c162401b800211d424b8bed0017000423a800705a6000c3da80110d861e2c5c8875715ce0d2c25882e5014e11041ff807f1cde)) (q (ReplayFast.packedGroup 3 0x72001c003001e002c00080250d860022000c0170002002c0228497000e004a008c0030016001400780e31f4a081466b4007800e000400282e500220d1400c8d7305a50066007800b1716141471e401180060004005883f000a0b9400786c304fe314c096820f05a60d2c034820508820684127400b8006000400b800f00160714008805d0695004600b80030002001c00581c5260e11d2005c001000e00440058475000a003c361801520c20b4c42a89950036183c3298f470c620b5200ac003041e335c1a885b48023001c00080cb08e9002e0018017000e000423a87bf0016125c00881c507f6001c0008003001e) (ReplayFast.packedGroup 0 0x780050016011400080250cce003400180150022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464240 : (runProg 6 (evenMask 217) (s2464240,get4 s2464240 0) p2464240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h51 h52 h58 h59 h61 h64 h90 h91 h112 h115 h122 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464240 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z870 u26 26),Z3974,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1695,Z2307⟩,⟨⟨(R u7 Z286 7),Z3231,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1053 u69 69),Z4102,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1839,Z2422⟩,⟨⟨Z504,Z3443,Z504,Z504⟩,(R Z1215 u96 96),(R u7 Z1976 7),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z661 70),Z3820,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,Z2154,Z2771⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 Z911 51),Z3996,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1725,Z2336⟩,⟨⟨Z315,(R Z3259 u125 125),Z315,Z315⟩,⟨(R u70 Z1089 70),Z4122,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1875 u5 5),(R u112 Z2477 112)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3517,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u91 Z1356 91),Z2017,(R Z2694 u115 115)⟩,⟨⟨(R u7 Z700 7),Z3905,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1531 u96 96),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 (R u91 Z3041 91) 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z976 u52 52) u148 148),Z4018,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u51 Z1754 51),Z2365⟩,⟨⟨(R u1 Z385 1),Z3318,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1124 7),Z4150,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1903 u69 69),(R u57 Z2506 57)⟩,⟨⟨Z590,Z3611,Z590,Z590⟩,(R u91 (R u90 Z1403 90) 91),(R u57 Z2070 57),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z735,Z3931,Z735,Z735⟩,(R u91 Z1579 91),Z2251,(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3178,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1019,Z4041,Z1019,Z1019⟩,Z1806,Z2401⟩,⟨⟨Z451,Z3378,Z451,Z451⟩,Z1163,(R u70 Z1940 70),Z2568⟩,⟨⟨Z622,Z3690,Z622,Z622⟩,Z1440,(R u121 Z2109 121),Z2753⟩,⟨⟨(R u1 Z806 1),Z3952,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1649 1),(R u112 Z2267 112),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2890,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z3978,Z875,Z875⟩,Z1701,Z2315⟩,⟨⟨(R u7 Z297 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z4108,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1846,Z2434⟩,⟨⟨(R u91 Z516 91),Z3471,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u90 Z1306 90),(R u71 Z1988 71),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1490,(R Z2164 u122 122),Z2779⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z929 91),Z4002,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1733,Z2348⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3291,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4128,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1880,(R u112 Z2484 112)⟩,⟨⟨Z559,Z3545,Z559,Z559⟩,(R u91 Z1366 91),Z2038,(R Z2698 u115 115)⟩,⟨⟨(R u7 Z706 7),Z3915,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1538 32),Z2200,Z2797⟩⟩,⟨⟨⟨Z161,Z3086,Z161,Z161⟩,⟨Z990,Z4023,Z990,Z990⟩,Z1768,(R u112 Z2369 112)⟩,⟨⟨(R u65 Z403 65),Z3322,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1130 7),Z4159,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1912 6),(R u121 Z2531 121)⟩,⟨⟨(R Z601 u5 5),Z3635,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1410 91),(R u57 Z2078 57),Z2732⟩,⟨⟨(R u32 Z751 32),Z3935,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1590 32),(R u112 Z2255 112),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1028 u5 5),Z4046,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u112 Z2409 112)⟩,⟨⟨(R u90 Z459 90),Z3385,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u32 Z1174 32),(R u70 Z1949 70),Z2577⟩,⟨⟨(R Z630 u69 69),Z3743,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1451 u61 61) u157 157),Z2124,Z2757⟩,⟨⟨(R Z814 u145 145),Z3958,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1661 u161 161),Z2276,(R Z2854 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2897,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z882 90),Z3982,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1710,Z2324⟩,⟨⟨(R u71 Z303 71),Z3245,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z4112,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1850,(R u112 Z2466 112)⟩,⟨⟨Z528,Z3489,Z528,Z528⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u71 Z1997 71),Z2686⟩,⟨⟨(R u70 Z677 70),Z3897,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1506 u26 26),(R Z2168 u122 122),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z2937 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z4008,Z952,Z952⟩,Z1743,(R u112 Z2356 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u112 Z3296 112),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4133,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1886,Z2488⟩,⟨⟨Z568,Z3555,Z568,Z568⟩,(R u91 (R Z1372 u89 89) 91),(R u112 Z2045 112),Z2704⟩,⟨⟨(R u71 Z720 71),Z3919,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1550,Z2214,Z2803⟩⟩,⟨⟨⟨Z187,Z3097,Z187,Z187⟩,⟨Z998,Z4029,Z998,Z998⟩,Z1783,Z2380⟩,⟨⟨(R Z417 u89 89),Z3328,(R Z417 u89 89),(R Z417 u89 89)⟩,⟨(R u71 Z1146 71),Z4163,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1920 6),Z2547⟩,⟨⟨Z607,Z3645,Z607,Z607⟩,(R u90 Z1417 90),(R u121 Z2093 121),Z2739⟩,⟨⟨(R u112 Z778 112),Z3940,(R u112 Z778 112),(R u112 Z778 112)⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2259,Z2821⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3200,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1035,Z4080,Z1035,Z1035⟩,Z1828,(R u112 Z2413 112)⟩,⟨⟨Z469,Z3413,Z469,Z469⟩,Z1186,Z1958,Z2586⟩,⟨⟨(R u6 Z642 6),Z3754,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1456,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2761⟩,⟨⟨(R u65 Z830 65),Z3962,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1676 65),Z2283,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2903,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3992,Z894,Z894⟩,Z1720,(R Z2328 u125 125)⟩,⟨⟨(R u71 Z311 71),Z3255,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z4118,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1863,(R u112 Z2471 112)⟩,⟨⟨Z533,Z3500,Z533,Z533⟩,(R (R u90 Z1321 90) u122 122),(R u71 Z2003 71),Z2690⟩,⟨⟨(R u7 Z691 7),Z3901,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1516,Z2183,Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z3028 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z963,Z4012,Z963,Z963⟩,Z1748,Z2360⟩,⟨⟨(R u1 Z376 1),(R u112 Z3304 112),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1116 7),Z4138,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1895,(R u57 Z2497 57)⟩,⟨⟨Z577,Z3561,Z577,Z577⟩,(R u32 Z1393 32),(R u112 Z2054 112),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z727 71),Z3925,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1573 91),Z2220,Z2808⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3101 u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1002,Z4036,Z1002,Z1002⟩,(R Z1798 u115 115),Z2395⟩,⟨⟨Z434,Z3372,Z434,Z434⟩,⟨(R u71 Z1153 71),Z4167,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1925 6),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z613,Z3663,Z613,Z613⟩,Z1430,(R u121 Z2102 121),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z798 1),Z3944,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2263,Z2834⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3207 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z4086,Z1043,Z1043⟩,Z1833,(R u112 Z2418 112)⟩,⟨⟨Z487,Z3424,Z487,Z487⟩,Z1202,(R u7 Z1968 7),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3811,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1476 u89 89) u125 125),Z2145,Z2766⟩,⟨⟨Z845,Z3970,Z845,Z845⟩,(R u65 Z1684 65),(R (R Z2302 u61 61) u173 173),Z2875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z871 u26 26),Z3975,(R Z871 u26 26),(R Z871 u26 26)⟩,Z1696,Z2309⟩,⟨⟨(R u7 Z287 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1054 u69 69),Z4103,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1840,Z2424⟩,⟨⟨(R u91 Z506 91),Z3446,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 Z1234 57),(R u7 Z1977 7),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3823,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1483 32),Z2156,Z2776⟩⟩,⟨⟨⟨Z35,Z2910,Z35,Z35⟩,⟨(R Z919 u27 27),Z3997,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1727,Z2337⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3260 u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z4123,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1876 u5 5),(R u112 Z2478 112)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3519,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u91 Z1357 91),Z2023,(R Z2695 u115 115)⟩,⟨⟨(R u7 Z701 7),Z3906,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1534,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3052,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z977 u52 52) u148 148),Z4020,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u51 Z1758 51),(R u112 Z2366 112)⟩,⟨⟨(R Z391 u137 137),Z3319,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u7 Z1126 7),Z4151,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1904 u69 69),(R u121 Z2519 121)⟩,⟨⟨Z592,Z3613,Z592,Z592⟩,(R u91 (R u90 Z1404 90) 91),(R u57 Z2072 57),Z2727⟩,⟨⟨Z739,Z3932,Z739,Z739⟩,(R Z1584 u96 96),Z2252,(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1022,Z4043,Z1022,Z1022⟩,Z1812,(R Z2404 u48 48)⟩,⟨⟨(R u90 Z453 90),Z3380,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u32 Z1168 32),(R u70 Z1941 70),Z2570⟩,⟨⟨Z625,Z3691,Z625,Z625⟩,Z1442,Z2112,Z2754⟩,⟨⟨(R u1 Z808 1),Z3955,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u1 Z1650 1),(R u112 Z2268 112),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2891,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z876 90),Z3979,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1704,Z2317⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z4109,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1847,(R u112 Z2462 112)⟩,⟨⟨(R u91 Z519 91),Z3472,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u90 Z1307 90),(R u71 Z1991 71),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u70 Z673 70),Z3868,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1491,Z2165,Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z935 91),Z4005,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1736,(R Z2351 u48 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3292,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4129,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1881,(R u112 Z2485 112)⟩,⟨⟨Z563,Z3546,Z563,Z563⟩,(R u91 (R Z1369 u89 89) 91),(R u112 Z2039 112),Z2700⟩,⟨⟨(R Z709 u143 143),Z3916,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u32 Z1543 32),Z2203,Z2800⟩⟩,⟨⟨⟨Z162,Z3087,Z162,Z162⟩,⟨Z992,Z4025,Z992,Z992⟩,Z1773,(R u112 Z2371 112)⟩,⟨⟨(R u65 Z405 65),Z3323,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),Z4160,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1914 6),(R u121 Z2532 121)⟩,⟨⟨(R Z602 u5 5),Z3641,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1411 91),(R u57 Z2080 57),Z2733⟩,⟨⟨(R Z761 u48 48),Z3936,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1595 32),(R u112 Z2256 112),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1031,Z4047,Z1031,Z1031⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u112 Z2410 112)⟩,⟨⟨Z460,Z3386,Z460,Z460⟩,Z1176,(R u70 Z1950 70),Z2579⟩,⟨⟨Z633,Z3746,Z633,Z633⟩,(R (R Z1452 u61 61) u157 157),Z2135,Z2758⟩,⟨⟨(R u65 Z821 65),Z3959,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1670 65),Z2277,(R Z2855 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2899,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z3987,Z884,Z884⟩,Z1715,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3246,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z4113,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1851,(R u112 Z2467 112)⟩,⟨⟨Z529,Z3491,Z529,Z529⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u71 Z1999 71),Z2687⟩,⟨⟨(R u70 Z679 70),Z3898,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u90 Z1512 90),(R Z2169 u122 122),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2942 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z953,Z4009,Z953,Z953⟩,Z1744,(R u112 Z2357 112)⟩,⟨⟨Z368,(R u112 Z3298 112),Z368,Z368⟩,⟨Z1105,Z4135,Z1105,Z1105⟩,Z1889,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z574,Z3557,Z574,Z574⟩,(R u91 (R Z1374 u89 89) 91),(R u112 Z2048 112),Z2706⟩,⟨⟨(R u71 Z721 71),Z3920,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1560 u27 27),Z2217,Z2805⟩⟩,⟨⟨⟨Z188,Z3098,Z188,Z188⟩,⟨Z999,Z4030,Z999,Z999⟩,(R Z1795 u115 115),Z2382⟩,⟨⟨Z421,Z3351,Z421,Z421⟩,⟨(R u71 Z1148 71),Z4164,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1921 6),Z2548⟩,⟨⟨Z609,Z3649,Z609,Z609⟩,Z1421,(R u121 Z2096 121),Z2742⟩,⟨⟨(R Z786 u96 96),Z3941,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),(R u112 Z2260 112),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3204,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1037,Z4081,Z1037,Z1037⟩,Z1829,(R u112 Z2414 112)⟩,⟨⟨Z474,Z3415,Z474,Z474⟩,Z1190,(R u7 Z1962 7),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3756,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1457,(R (R Z2142 u58 58) u170 170),Z2762⟩,⟨⟨(R u65 Z834 65),Z3965,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1679 65),(R (R Z2297 u61 61) u173 173),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2906,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3993,Z898,Z898⟩,Z1721,Z2329⟩,⟨⟨(R u71 Z312 71),Z3256,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z4119,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1866,(R u112 Z2472 112)⟩,⟨⟨Z538,Z3501,Z538,Z538⟩,(R u91 Z1353 91),(R u71 Z2004 71),Z2691⟩,⟨⟨(R u7 Z694 7),Z3902,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1517,Z2188,Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 (R u91 Z3029 91) 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z972 u148 148),Z4013,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u51 Z1749 51),Z2361⟩,⟨⟨(R u1 Z379 1),(R u112 Z3307 112),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1118 7),Z4139,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1900 u69 69),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z578,Z3581,Z578,Z578⟩,(R u32 Z1394 32),Z2060,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z729 71),Z3926,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1575,Z2221,Z2809⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3102 u122 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1003,Z4037,Z1003,Z1003⟩,Z1799,Z2396⟩,⟨⟨(R Z442 u26 26),Z3373,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u71 Z1155 71),(R Z1926 u166 166),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z616,Z3665,Z616,Z616⟩,Z1433,(R u121 Z2104 121),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z800 1),Z3945,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1640,Z2264,Z2835⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3209 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z4087,Z1045,Z1045⟩,Z1836,Z2419⟩,⟨⟨(R Z495 u27 27),Z3425,(R Z495 u27 27),(R Z495 u27 27)⟩,(R Z1210 u96 96),(R u7 Z1971 7),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3816,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1477 u89 89) u125 125),Z2147,Z2767⟩,⟨⟨Z849,Z3971,Z849,Z849⟩,(R u65 Z1685 65),Z2303,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z872,Z3976,Z872,Z872⟩,Z1698,Z2311⟩,⟨⟨(R u7 Z295 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1056 u69 69),Z4104,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1841,Z2425⟩,⟨⟨(R u91 Z510 91),Z3469,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u57 Z1235 57),(R u7 Z1978 7),(R (R (R u51 Z2617 51) u52 52) u179 179)⟩,⟨⟨(R u70 Z667 70),Z3824,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1484 32),Z2158,Z2777⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2911,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3998,Z925,Z925⟩,Z1730,Z2339⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3261 u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z4125,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1878 u5 5),(R u112 Z2482 112)⟩,⟨⟨Z554,Z3522,Z554,Z554⟩,(R u91 Z1358 91),(R Z2033 u48 48),(R Z2696 u115 115)⟩,⟨⟨(R u7 Z703 7),Z3911,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1536 32),(R (R Z2196 u59 59) u171 171),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3083,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,Z4021,Z981,Z981⟩,(R u51 Z1760 51),(R u112 Z2367 112)⟩,⟨⟨(R u65 Z396 65),Z3320,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z4152,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1905,(R u121 Z2522 121)⟩,⟨⟨Z596,Z3632,Z596,Z596⟩,(R u91 (R u90 Z1405 90) 91),(R u57 Z2074 57),Z2729⟩,⟨⟨(R u32 Z742 32),Z3933,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1588 32),Z2253,Z2814⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1025 u5 5),Z4044,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2406 u48 48)⟩,⟨⟨Z454,Z3382,Z454,Z454⟩,Z1170,(R u70 Z1944 70),Z2571⟩,⟨⟨(R Z627 u69 69),Z3696,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1445,Z2117,Z2755⟩,⟨⟨(R u1 Z809 1),Z3956,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1653 1),Z2269,Z2847⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2892,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z3980,Z878,Z878⟩,Z1705,Z2320⟩,⟨⟨(R u71 Z301 71),Z3242,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),Z4110,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1848,(R u112 Z2463 112)⟩,⟨⟨Z522,Z3475,Z522,Z522⟩,(R u90 Z1309 90),(R u71 Z1993 71),Z2684⟩,⟨⟨(R u70 Z674 70),Z3895,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1496 32),(R Z2166 u122 122),Z2781⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z947 u115 115),Z4006,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1741,(R Z2352 u48 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u112 Z3293 112),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4130,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1883,(R u112 Z2486 112)⟩,⟨⟨Z564,Z3550,Z564,Z564⟩,(R u91 (R Z1370 u89 89) 91),(R u112 Z2042 112),Z2701⟩,⟨⟨(R u71 Z714 71),Z3917,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1544 32),Z2209,Z2801⟩⟩,⟨⟨⟨Z163,Z3095,Z163,Z163⟩,⟨Z994,Z4027,Z994,Z994⟩,Z1774,Z2372⟩,⟨⟨(R u65 Z409 65),Z3324,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1142 71),Z4161,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1915 6),(R Z2537 u115 115)⟩,⟨⟨(R Z604 u5 5),Z3642,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u90 Z1415 90),(R u57 Z2081 57),Z2736⟩,⟨⟨(R u112 Z769 112),Z3937,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1598 32),Z2257,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3198,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z4078,Z1032,Z1032⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u112 Z2411 112)⟩,⟨⟨(R u90 Z463 90),Z3388,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u32 Z1178 32),(R u70 Z1951 70),Z2580⟩,⟨⟨(R u6 Z638 6),Z3749,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2759⟩,⟨⟨(R u65 Z824 65),Z3960,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1673 65),Z2278,(R Z2857 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2900,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z886 90),Z3988,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1716,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z309 71),Z3247,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z4114,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1852,(R u112 Z2468 112)⟩,⟨⟨Z530,Z3495,Z530,Z530⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u71 Z2000 71),Z2688⟩,⟨⟨Z682,Z3899,Z682,Z682⟩,(R u90 Z1513 90),Z2170,Z2785⟩⟩,⟨⟨⟨Z88,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z88,Z88⟩,⟨Z954,Z4010,Z954,Z954⟩,Z1745,(R u112 Z2358 112)⟩,⟨⟨(R u1 Z370 1),Z3301,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4136,Z1110,Z1110⟩,Z1890,(R u57 Z2493 57)⟩,⟨⟨Z575,Z3559,Z575,Z575⟩,Z1375,Z2049,Z2707⟩,⟨⟨(R u71 Z723 71),Z3921,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u91 Z1571 91),Z2218,Z2806⟩⟩,⟨⟨⟨Z189,(R Z3099 u122 122),Z189,Z189⟩,⟨Z1000,Z4031,Z1000,Z1000⟩,(R Z1796 u115 115),Z2393⟩,⟨⟨Z425,Z3352,Z425,Z425⟩,⟨(R u71 Z1150 71),Z4165,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1923 6),Z2551⟩,⟨⟨Z610,Z3651,Z610,Z610⟩,Z1428,(R u121 Z2098 121),Z2745⟩,⟨⟨Z792,Z3942,Z792,Z792⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R u112 Z2261 112),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3205 u122 122) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1039,Z4083,Z1039,Z1039⟩,Z1831,(R u112 Z2415 112)⟩,⟨⟨Z478,Z3417,Z478,Z478⟩,Z1193,(R u7 Z1965 7),(R Z2589 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3757,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1462,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2764⟩,⟨⟨(R u65 Z837 65),Z3966,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1681 65),(R (R Z2299 u61 61) u173 173),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2907,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z902 51),Z3994,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1722,Z2334⟩,⟨⟨(R u71 Z313 71),Z3257,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1079 u150 150),Z4120,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1869,(R u112 Z2473 112)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3505,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u91 Z1354 91),Z2005,Z2692⟩,⟨⟨(R u7 Z695 7),Z3903,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u90 Z1525 90),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z3037 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z973 u52 52) u148 148),Z4014,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1751,Z2362⟩,⟨⟨(R u1 Z382 1),(R Z3312 u96 96),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1120 7),Z4148,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1901 u69 69),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z579,Z3603,Z579,Z579⟩,Z1395,Z2064,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u71 Z730 71),Z3929,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1576,Z2222,Z2810⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3104 u122 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4038,Z1004,Z1004⟩,Z1800,Z2398⟩,⟨⟨(R Z446 u26 26),Z3375,(R Z446 u26 26),(R Z446 u26 26)⟩,(R u71 Z1156 71),(R u70 Z1935 70),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z618,Z3670,Z618,Z618⟩,Z1434,(R u121 Z2106 121),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z802 1),Z3946,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1644 1),Z2265,Z2836⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3210 u122 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,Z4088,Z1048,Z1048⟩,Z1837,Z2420⟩,⟨⟨(R Z500 u27 27),Z3427,(R Z500 u27 27),(R Z500 u27 27)⟩,(R Z1213 u96 96),(R u7 Z1973 7),(R u51 Z2606 51)⟩,⟨⟨(R u6 Z653 6),Z3817,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1479 u89 89) u125 125),Z2150,Z2768⟩,⟨⟨Z858,Z3972,Z858,Z858⟩,Z1687,Z2304,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2887,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z873 90),Z3977,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1699,Z2313⟩,⟨⟨(R u7 Z296 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z4106,Z1057,Z1057⟩,Z1842,Z2427⟩,⟨⟨(R u91 Z512 91),Z3470,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R Z1237 u26 26) u27 27),(R Z1979 u167 167),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z668 70),Z3854,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1485 32),Z2161,Z2778⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z926 91),Z4001,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1731,Z2346⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3263 u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4127,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1879,(R u112 Z2483 112)⟩,⟨⟨Z557,Z3524,Z557,Z557⟩,(R u91 Z1365 91),(R Z2035 u48 48),(R Z2697 u115 115)⟩,⟨⟨(R u7 Z704 7),Z3912,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1537 32),Z2198,Z2796⟩⟩,⟨⟨⟨Z141,Z3085,Z141,Z141⟩,⟨Z986,Z4022,Z986,Z986⟩,(R u51 Z1763 51),(R u112 Z2368 112)⟩,⟨⟨(R u65 Z399 65),Z3321,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z4158,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1909 6),(R u121 Z2523 121)⟩,⟨⟨Z599,Z3633,Z599,Z599⟩,(R u91 Z1409 91),(R u57 Z2076 57),Z2730⟩,⟨⟨(R u32 Z745 32),Z3934,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1589 32),(R u112 Z2254 112),Z2815⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1027 u5 5),Z4045,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1821 u44 44) u164 164),(R Z2407 u48 48)⟩,⟨⟨(R u90 Z457 90),Z3384,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u32 Z1172 32),(R u70 Z1947 70),Z2573⟩,⟨⟨(R Z628 u69 69),Z3742,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1450 u61 61) u157 157),Z2122,Z2756⟩,⟨⟨(R u1 Z811 1),Z3957,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1655 1),Z2273,(R Z2853 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2896,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z880 90),Z3981,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1707,(R Z2323 u125 125)⟩,⟨⟨(R u71 Z302 71),Z3244,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),Z4111,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1849,(R u112 Z2464 112)⟩,⟨⟨Z527,Z3488,Z527,Z527⟩,(R u90 Z1312 90),(R u71 Z1994 71),Z2685⟩,⟨⟨(R u70 Z676 70),Z3896,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1497 32),(R Z2167 u122 122),Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2936 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z4007,Z951,Z951⟩,Z1742,(R Z2353 u48 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3295,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4131,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1884,(R u112 Z2487 112)⟩,⟨⟨Z566,Z3553,Z566,Z566⟩,(R u91 (R Z1371 u89 89) 91),Z2043,Z2703⟩,⟨⟨(R u71 Z717 71),Z3918,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1549,Z2213,Z2802⟩⟩,⟨⟨⟨Z164,Z3096,Z164,Z164⟩,⟨Z995,Z4028,Z995,Z995⟩,Z1777,Z2374⟩,⟨⟨(R u65 Z412 65),Z3327,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1144 71),Z4162,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1918 6),Z2541⟩,⟨⟨(R Z605 u5 5),Z3644,(R Z605 u5 5),(R Z605 u5 5)⟩,(R u90 Z1416 90),(R u57 Z2083 57),Z2738⟩,⟨⟨(R u112 Z772 112),Z3938,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1601 32),Z2258,Z2820⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3199,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1034,Z4079,Z1034,Z1034⟩,Z1826,(R u112 Z2412 112)⟩,⟨⟨(R u90 Z466 90),Z3390,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u32 Z1181 32),Z1952,Z2583⟩,⟨⟨(R u6 Z641 6),Z3750,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2760⟩,⟨⟨(R u65 Z828 65),Z3961,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1675 65),Z2281,(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2902,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z889 90),Z3991,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1718,(R Z2327 u125 125)⟩,⟨⟨(R u71 Z310 71),Z3254,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z4116,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1860,(R u112 Z2469 112)⟩,⟨⟨Z532,Z3498,Z532,Z532⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u71 Z2002 71),Z2689⟩,⟨⟨Z686,Z3900,Z686,Z686⟩,(R u90 Z1514 90),Z2181,Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z3026 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z957,Z4011,Z957,Z957⟩,Z1746,(R u112 Z2359 112)⟩,⟨⟨(R u1 Z373 1),(R u112 Z3302 112),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),Z4137,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1892,(R u57 Z2496 57)⟩,⟨⟨Z576,Z3560,Z576,Z576⟩,(R u32 Z1392 32),(R u112 Z2051 112),Z2712⟩,⟨⟨(R u71 Z726 71),Z3922,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1572 91),Z2219,(R u51 Z2807 51)⟩⟩,⟨⟨⟨Z190,(R Z3100 u122 122),Z190,Z190⟩,⟨Z1001,Z4034,Z1001,Z1001⟩,(R Z1797 u115 115),Z2394⟩,⟨⟨Z428,Z3353,Z428,Z428⟩,⟨(R u71 Z1152 71),Z4166,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1924 6),Z2560⟩,⟨⟨Z612,Z3661,Z612,Z612⟩,Z1429,(R u121 Z2100 121),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3943,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R u112 Z2262 112),Z2830⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3206 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z4085,Z1041,Z1041⟩,Z1832,(R u112 Z2416 112)⟩,⟨⟨Z481,Z3422,Z481,Z481⟩,Z1196,(R u7 Z1967 7),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3810,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1468,Z2144,Z2765⟩,⟨⟨(R Z840 u89 89),Z3969,(R Z840 u89 89),(R Z840 u89 89)⟩,(R u65 Z1682 65),(R (R Z2301 u61 61) u173 173),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2908,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 Z905 51),Z3995,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1724,Z2335⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3258 u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z4121,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1874 u5 5),(R u112 Z2475 112)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3506,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u91 Z1355 91),Z2011,Z2693⟩,⟨⟨(R u7 Z697 7),Z3904,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u90 Z1526 90),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2791⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 (R u91 Z3038 91) 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z975 u52 52) u148 148),Z4015,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u51 Z1752 51),Z2363⟩,⟨⟨(R u1 Z383 1),Z3317,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1122 7),Z4149,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1902 u69 69),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z580,Z3606,Z580,Z580⟩,(R (R Z1399 u26 26) u27 27),(R u57 Z2067 57),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 Z732 71),Z3930,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u91 Z1578 91),(R u112 Z2250 112),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3158,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1013,Z4039,Z1013,Z1013⟩,Z1803,Z2399⟩,⟨⟨(R u90 Z450 90),Z3376,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1158,(R u70 Z1938 70),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z619,Z3689,Z619,Z619⟩,Z1439,(R u121 Z2107 121),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z804 1),Z3951,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1647 1),(R u112 Z2266 112),Z2840⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3211,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),Z4089,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1838,Z2421⟩,⟨⟨(R u91 Z503 91),Z3441,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1214 u96 96),(R u7 Z1974 7),(R u51 Z2613 51)⟩,⟨⟨(R Z656 u142 142),Z3818,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R Z1480 u89 89) u125 125),Z2152,Z2770⟩,⟨⟨(R Z866 u26 26),Z3973,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1693,Z2306,(R (R Z2883 u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464240 ok2464240)
