import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1071985919098699946) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 3252619) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 121510599237829)) (node (node (lf 253969) (lf 16040730801) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 15704580202) (lf 97318121824421) (lf 97318121824421)) (lf 35738289045536) (lf 68725718605901)) (node (node (lf 117110136283283) (lf 140204310257855) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 119858847760436) (lf 4228243499) (lf 4228243499)) (lf 8412670172895966150788) (lf 1153043564894748832)) (node (node (lf 2214830101) (lf 3244321) (lf 2214830101) (lf 2214830101)) (lf 846777897163571364) (lf 6241755211) (lf 131407143297191))) (node (node (node (lf 1597603) (lf 130307900350669) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 12080685108) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138605) (lf 135254830153878)) (node (node (lf 1695903) (lf 811091) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 12886089792) (lf 58827831877675) (lf 58827831877675)) (lf 7121298999747529801888) (lf 14832804045)) (node (node (lf 10268893331) (lf 17249050873) (lf 10268893331) (lf 10268893331)) (node (lf 8781505959783715651750) (lf 139650460008506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15503843527) (lf 15772475619)) (node (node (lf 8117414157133615939732) (lf 3178801) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716973658265) (lf 15906611405) (lf 57731139051561))) (node (node (node (lf 1122439) (lf 69826438324303) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 15704563818) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956091) (lf 14564368537)) (node (node (lf 5570207763) (lf 136904835801273) (lf 5570207763) (lf 5570207763)) (node (lf 837765199746654370) (lf 16912621692) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 1827023)) (node (node (lf 88520954912905) (lf 3293443) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466419) (lf 138551887888456) (lf 1466419) (lf 1466419)) (lf 128107668971721) (lf 486444291670442020)) (node (node (lf 12819095707) (lf 3227975) (lf 12819095707) (lf 12819095707)) (lf 279256166205636650) (lf 14966972619) (lf 136904835899561))) (node (node (node (lf 237573) (lf 131407411994831) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 12080701492) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117039) (lf 423388948615282714)) (node (node (lf 46730922074131) (lf 140754468831452) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 98967321215016) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 17248805081)) (node (node (lf 102815008792731) (lf 3293455) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 128658162139236) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 1892455)) (node (node (lf 106113677893785) (lf 3211615) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 6107603027) (lf 495455339819909162)))) (node (node (node (node (lf 286739) (lf 59930565189677) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 1105925) (lf 12013854883) (lf 12013854883)) (lf 95507501207548606221221916) (lf 120960776315076)) (node (node (lf 385031) (lf 17248919761) (lf 385031) (lf 385031)) (node (lf 97318121808009) (lf 16912539772) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421857) (lf 12839352759550854397980)) (node (node (lf 117110136348821) (lf 1153061708849987774) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 136351522422836) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 7181475939)) (node (node (lf 6241361941) (lf 3195173) (lf 6241361941) (lf 6241361941)) (lf 846777897163456660) (lf 6241755205) (lf 9076843046387410583718))) (node (node (node (lf 172037) (lf 16980484325) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 12885991488) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 1777877)) (node (node (lf 139273) (lf 2023651) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 14228267092) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933327044768) (lf 16980353181)) (node (node (lf 1253401) (lf 17249050817) (lf 1253401) (lf 1253401)) (node (lf 11215841098488869093392) (lf 125357211287616) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 468418346611163204) (lf 15772442787)) (node (node (lf 4228128799) (lf 3309873) (lf 4228128799) (lf 4228128799)) (lf 136902151184553) (lf 6376005711) (lf 128108608659657))) (node (node (node (lf 1122313) (lf 13503516619794991923246) (lf 1122313) (lf 1122313)) (node (lf 2751782947) (lf 16912523388) (lf 2751782947) (lf 2751782947)) (lf 69823350956079) (lf 16711885001)) (node (node (lf 3422773267) (lf 1121531562716496056) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (lf 15235342531) (lf 17114587295)) (node (node (lf 7969714099905612644488) (lf 3211529) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187603) (lf 126458065109076) (lf 3557187603) (lf 3557187603)) (lf 8560262138234951729288) (lf 128108474425509)) (node (node (lf 14966841503) (lf 3244363) (lf 14966841503) (lf 14966841503)) (lf 279255615845777434) (lf 16040845519) (lf 15638012073))) (node (node (node (lf 630813) (lf 140203773452495) (lf 630813) (lf 630813)) (node (lf 1035923583015338118) (lf 12886007872) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 864796144299262110) (lf 122610379350219)) (node (node (lf 46731190542357) (lf 1153060608667254972) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 116559507521576) (lf 12685025453) (lf 12685025453)) (lf 117111478853827) (lf 17248805025)) (node (node (lf 120409073885339) (lf 3227925) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661720085) (lf 128658296356966) (lf 33538661720085) (lf 33538661720085)) (lf 129207314784459) (lf 56631493189671)) (node (node (lf 7084274890716363292816) (lf 3318163) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738222026805) (lf 6107586579) (lf 131407546245291)))) (node (node (node (node (lf 1204357) (lf 68726792429613) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 1187845) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 120960574849172)) (node (node (lf 9961593105864873607174) (lf 17248886961) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 10201735192) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744825) (lf 14832853197)) (node (node (lf 7822230220957885309060) (lf 17249067261) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 109963645616186) (lf 12819243183) (lf 12819243183)) (lf 13490512067) (lf 6913024067)) (node (node (lf 12684861595) (lf 3211559) (lf 12684861595) (lf 12684861595)) (lf 4161159206) (lf 13758980293) (lf 66527500755045))) (node (node (node (lf 1220741) (lf 16980484269) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 14228168788) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697964) (lf 1777865)) (node (node (lf 1187977) (lf 17114800375) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 15302008932) (lf 129204361732267) (lf 129204361732267)) (lf 5033730115) (lf 1826911)) (node (node (lf 17593863946260) (lf 2105537) (lf 17593863946260) (lf 17593863946260)) (node (lf 106114751783081) (lf 138551351017536) (lf 106114751783081) (lf 106114751783081)) (lf 468418346611163144) (lf 59930162520101)) (node (node (lf 6375596059) (lf 3309885) (lf 6375596059) (lf 6375596059)) (lf 1116998273120764072) (lf 7449731147) (lf 15638257833))) (node (node (node (lf 79791760605864921497911300) (lf 16040943823) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6912548903) (lf 1187847) (lf 6912548903) (lf 6912548903)) (lf 8523341883) (lf 1794139)) (node (node (lf 10403094675) (lf 68726792364093) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 116558433779736) (lf 7315234859) (lf 7315234859)) (lf 46734143692867) (lf 140202699612367)) (node (node (lf 7969822190145161560200) (lf 3244301) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840803) (lf 139652204838996) (lf 3959840803) (lf 3959840803)) (lf 50032947060803) (lf 130307766132901)) (node (node (lf 35736342749209) (lf 3211601) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 114912858317001) (lf 61030211084363))) (node (node (node (lf 1679505) (lf 17248936173) (lf 1679505) (lf 1679505)) (node (lf 26940786663433) (lf 14228185172) (lf 26940786663433) (lf 26940786663433)) (lf 1144019871287591070) (lf 122060556427418)) (node (node (lf 83418980732527781374738436) (lf 8523726910) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 128654135607336) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 17248788689)) (node (node (lf 120409073868947) (lf 3227927) (lf 120409073868947) (lf 120409073868947)) (node (lf 270245118056103956) (lf 136355146301546) (lf 270245118056103956) (lf 270245118056103956)) (lf 129207314768067) (lf 4058752127208773959718)) (node (node (lf 3422855203) (lf 3309933) (lf 3422855203) (lf 3422855203)) (lf 33539064504365) (lf 51132995624981) (lf 131407411962059)))) (node (node (node (node (lf 1335431) (lf 16980484331) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 10201636888) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 14564253847)) (node (node (lf 1302663) (lf 1071986469257216176) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 12080783412) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171361) (lf 139103053766869)) (node (node (lf 2080579607) (lf 2105599) (lf 2080579607) (lf 2080579607)) (node (lf 16040452267) (lf 126456320278586) (lf 16040452267) (lf 16040452267)) (lf 15503794375) (lf 15504023779)) (node (node (lf 14832378013) (lf 3195179) (lf 14832378013) (lf 14832378013)) (lf 34088216215574) (lf 14832771277) (lf 66527500754985))) (node (node (node (lf 73735) (lf 1957999) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 15301910628) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808193998979228) (lf 14564270233)) (node (node (lf 1204243) (lf 2089207) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 15704662122) (lf 102816082649251) (lf 102816082649251)) (lf 5570617411) (lf 1827035)) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (node (lf 11879686313) (lf 125357748158536) (lf 11879686313) (lf 11879686313)) (lf 110514274869385) (lf 59930162274341)) (node (node (lf 10805829783) (lf 3227973) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 14027448523) (lf 16712016101))) (node (node (node (lf 7379454313395251101828) (lf 16040911023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811084653856798556166) (lf 10201653272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8523341855) (lf 51133398278219)) (node (node (lf 12013756563) (lf 68726725247036) (lf 12013756563) (lf 12013756563)) (node (lf 4094009381) (lf 128653061865496) (lf 4094009381) (lf 4094009381)) (lf 55531042021443) (lf 14967087313)) (node (node (lf 50031738707987) (lf 3162383) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148170899) (lf 136354072559706) (lf 12148170899) (lf 12148170899)) (lf 58829979607107) (lf 1062977070778040484)) (node (node (lf 106113677910173) (lf 3178845) (lf 106113677910173) (lf 106113677910173)) (lf 102816351084699) (lf 14027432137) (lf 59930564976683))) (node (node (node (lf 1417373) (lf 16040927441) (lf 1417373) (lf 1417373)) (node (lf 468400752277372964) (lf 15301927012) (lf 468400752277372964) (lf 468400752277372964)) (lf 35738356260897) (lf 1810525)) (node (node (lf 99516071190675) (lf 141304358953183) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 102266661453876) (lf 3288719399) (lf 3288719399)) (lf 125908377247941) (lf 1153043565163249872)) (node (node (lf 2214830107) (lf 3244315) (lf 2214830107) (lf 2214830107)) (node (lf 99517816152213) (lf 139654620758136) (lf 99517816152213) (lf 99517816152213)) (lf 1053962173263995074) (lf 128108608643271)) (node (node (lf 6644097059) (lf 3244399) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 50583239802900) (lf 1071986469458690250))))) (node (node (node (node (node (lf 286725) (lf 1941613) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 3187075) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 121510599237781)) (node (node (lf 385041) (lf 17248919785) (lf 385041) (lf 385041)) (node (lf 101716705222823) (lf 16643981319) (lf 101716705222823) (lf 101716705222823)) (lf 35738154827808) (lf 68725718605853)) (node (node (lf 99516339658901) (lf 140203773386943) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 125356405981236) (lf 7449468971) (lf 7449468971)) (lf 8412670172896167501956) (lf 1153042465383121056)) (node (node (lf 4093911069) (lf 3277089) (lf 4093911069) (lf 4093911069)) (lf 846777897163571348) (lf 7315497035) (lf 9076870068535266394310))) (node (node (node (lf 873787397950718084) (lf 130307900350637) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 12482723845) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557138589) (lf 135254427353238)) (node (node (lf 1695919) (lf 811059) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 13422362641) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545776) (lf 16980353237)) (node (node (lf 10671562903) (lf 141304224751809) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 109964048269376) (lf 1450033) (lf 1450033)) (lf 8486430125394151096454) (lf 15504007363)) (node (node (lf 1302559) (lf 3211569) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 8707854109071898132676) (lf 66527500509225))) (node (node (node (lf 1237127) (lf 69826438324271) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 16643981317) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362592303) (lf 136903762026697)) (node (node (lf 1812127763) (lf 1153058410315186392) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 17046683665) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 2089183)) (node (node (lf 101715631349909) (lf 3326211) (lf 101715631349909) (lf 101715631349909)) (node (lf 434227) (lf 139651399532616) (lf 434227) (lf 434227)) (lf 8560262142083443769540) (lf 486445941139210276)) (node (node (lf 14966579355) (lf 3342663) (lf 14966579355) (lf 14966579355)) (lf 279256166205636634) (lf 16040714443) (lf 128108474212521))) (node (node (node (lf 368645) (lf 131407411994799) (lf 368645) (lf 368645)) (node (lf 783718705347707014) (lf 12482723847) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200686117023) (lf 423388948615217178)) (node (node (lf 46731190509587) (lf 140754468831420) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992683) (lf 102265856147496) (lf 12684992683) (lf 12684992683)) (lf 97926090784102505085681668) (lf 14967054497)) (node (node (lf 120407194837147) (lf 3326223) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 136354743648356) (lf 33538661834789) (lf 33538661834789)) (lf 129206509478091) (lf 57731273482279)) (node (node (lf 10805813401) (lf 3244383) (lf 10805813401) (lf 10805813401)) (lf 846779546229620890) (lf 5704933443) (lf 486447590205374506)))) (node (node (node (node (lf 548883) (lf 68726792478797) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 1089543) (lf 15235080355) (lf 15235080355)) (lf 95509714830349899919622172) (lf 990910679573102740)) (node (node (lf 647175) (lf 17248919729) (lf 647175) (lf 647175)) (node (lf 128104984289445) (lf 17046683655) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744829) (lf 12839492372788972978204)) (node (node (lf 6641530511650192507012) (lf 1153061708313116862) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4058562945784431853606) (lf 138550545711156) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 56630151012419) (lf 6778806339)) (node (node (lf 6241624093) (lf 3227941) (lf 6241624093) (lf 6241624093)) (lf 4228276263) (lf 7315497029) (lf 9076870068535266164902))) (node (node (node (lf 303109) (lf 15906676941) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 13422362629) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 14564368585)) (node (node (lf 270353) (lf 2023603) (lf 270353) (lf 270353)) (node (lf 10994736881380318609451) (lf 14630469649) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602263833815416992) (lf 139103053717709)) (node (node (lf 18143619768341) (lf 2105593) (lf 18143619768341) (lf 18143619768341)) (node (lf 11215908654132681342992) (lf 126456722931776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 360328107062231048) (lf 8634112179769926238370)) (node (node (lf 6375612447) (lf 3178813) (lf 6375612447) (lf 6375612447)) (lf 136902151184537) (lf 7449747535) (lf 128108608659625))) (node (node (node (lf 40134926082057) (lf 13503584176538449985582) (lf 40134926082057) (lf 40134926082057)) (node (lf 56627600613411) (lf 17046683653) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956063) (lf 14564270233)) (node (node (lf 5570256915) (lf 9445854497302006923448) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 102264782405656) (lf 3288703019) (lf 3288703019)) (lf 15235375299) (lf 14967070927)) (node (node (lf 7969822190145161576596) (lf 3227913) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 483379) (lf 128657088397396) (lf 483379) (lf 483379)) (lf 8560262142083443769480) (lf 130307497681093)) (node (node (lf 8191210140627843104918) (lf 3293515) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 8781650092566125297862) (lf 136904835670185))) (node (node (node (lf 9887797121271134814212) (lf 140203773452463) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 13422362631) (lf 1384489) (lf 1384489)) (lf 1144019871287689390) (lf 121510733373595)) (node (node (lf 46732801155093) (lf 2089087) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 119858042454056) (lf 15906250925) (lf 15906250925)) (lf 125907571876035) (lf 14832836817)) (node (node (lf 102815008776339) (lf 3277077) (lf 102815008776339) (lf 102815008776339)) (node (lf 32988906012708) (lf 136354877866086) (lf 32988906012708) (lf 32988906012708)) (lf 120410416439491) (lf 61029808136231)) (node (node (lf 1335331) (lf 3342687) (lf 1335331) (lf 1335331)) (lf 35738222026797) (lf 12470404363979179180050) (lf 130307900334283)))) (node (node (node (node (lf 1335429) (lf 13429720636300764741676) (lf 1335429) (lf 1335429)) (node (lf 24741763391523) (lf 1089553) (lf 24741763391523) (lf 24741763391523)) (lf 106115557187741) (lf 990910679573102740)) (node (node (lf 1302673) (lf 15638077617) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 11274616849) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691323553) (lf 16980353243)) (node (node (lf 1237015) (lf 141304359002305) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 116560715481146) (lf 16040468655) (lf 16040468655)) (lf 127007083520195) (lf 6913024035)) (node (node (lf 14832345243) (lf 3227943) (lf 14832345243) (lf 14832345243)) (lf 4161159190) (lf 14832738507) (lf 57731273498697))) (node (node (node (lf 1351813) (lf 139104127590605) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 14630469637) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697948) (lf 2040025)) (node (node (lf 1319057) (lf 16712130791) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 15435874321) (lf 102815948431523) (lf 102815948431523)) (lf 5570601027) (lf 69825364451407)) (node (node (lf 13745371906056) (lf 3162371) (lf 13745371906056) (lf 13745371906056)) (node (lf 11879702697) (lf 139650862661696) (lf 11879702697) (lf 11879702697)) (lf 468418346611146760) (lf 55531981545509)) (node (node (lf 6375596055) (lf 3350935) (lf 6375596055) (lf 6375596055)) (lf 1116998273120764056) (lf 6375989319) (lf 136904835915977))) (node (node (node (lf 110512261243017) (lf 16040943791) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154436131) (lf 1105937) (lf 3154436131) (lf 3154436131)) (lf 69823216705583) (lf 52233044189267)) (node (node (lf 12013707411) (lf 8389492828) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 119856968712216) (lf 3288703013) (lf 3288703013)) (lf 55530236715075) (lf 140202699612319)) (node (node (lf 1269787) (lf 3260685) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 125358956118106) (lf 3959840787) (lf 3959840787)) (lf 58829979623499) (lf 128108474179749)) (node (node (lf 35736342732825) (lf 3244369) (lf 35736342732825) (lf 35736342732825)) (lf 105015911276715) (lf 14027448525) (lf 61030211084331))) (node (node (node (lf 1286277) (lf 16040960209) (lf 1286277) (lf 1286277)) (node (lf 57727649128487) (lf 14630469639) (lf 57727649128487) (lf 57727649128487)) (lf 1144019321196232862) (lf 999920078253801626)) (node (node (lf 83418980840616371454885892) (lf 8523595838) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8707709976289488486564) (lf 136350717116456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747322053) (lf 14832771233)) (node (node (lf 837756402579759250) (lf 3277079) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 32988905898004) (lf 138554169589866) (lf 32988905898004) (lf 32988905898004)) (lf 981897982156300482) (lf 468430992672604198)) (node (node (lf 6644080675) (lf 3342701) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 46734814781461) (lf 131407411962027)))) (node (node (node (node (lf 1597575) (lf 15906726093) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 11274616837) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 14966907031)) (node (node (lf 1433735) (lf 1153052362329948336) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 12482723857) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728441) (lf 121510733455517)) (node (node (lf 2080563219) (lf 17249067201) (lf 2080563219) (lf 2080563219)) (node (lf 12819226791) (lf 128655343566906) (lf 12819226791) (lf 12819226791)) (lf 13893165251) (lf 15772459235)) (node (node (lf 12684861589) (lf 3244331) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 15906513101) (lf 57731273269289))) (node (node (node (lf 188423) (lf 69826438324327) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 15435874309) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 16711884953)) (node (node (lf 1543675923) (lf 2023655) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 16643981329) (lf 129204361715875) (lf 129204361715875)) (lf 5570650179) (lf 14967070927)) (node (node (lf 101715094462613) (lf 3227907) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953460909) (lf 126457259802696) (lf 12953460909) (lf 12953460909)) (lf 128107668906183) (lf 486445941139456068)) (node (node (lf 12819112095) (lf 3342661) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 14966989007) (lf 15638241481))) (node (node (node (lf 237585) (lf 17114718415) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 11274616839) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405487) (lf 51133398278171)) (node (node (lf 801725406134829203) (lf 68726725247036) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315234853) (lf 136349643374616) (lf 7315234853) (lf 7315234853)) (lf 46734412161093) (lf 17248805085)) (node (node (lf 10404224882845128286226) (lf 3211535) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824099) (lf 138553095848026) (lf 12550824099) (lf 12550824099)) (lf 12175256455500821782594) (lf 1044961022799544484)) (node (node (lf 10805829789) (lf 3277149) (lf 10805829789) (lf 10805829789)) (lf 7010609527555859234970) (lf 14027432137) (lf 61030076801067))) (node (node (node (lf 1679517) (lf 16040927409) (lf 1679517) (lf 1679517)) (node (lf 468396903785332744) (lf 15435874311) (lf 468396903785332744) (lf 468396903785332744)) (lf 35738221944865) (lf 51133398294605)) (node (node (lf 117108257235091) (lf 141304358953151) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 105565196386356) (lf 4228259887) (lf 4228259887)) (lf 7822338331541218279556) (lf 999920078052524192)) (node (node (lf 1946378261) (lf 3277083) (lf 1946378261) (lf 1946378261)) (node (lf 103916265447589) (lf 139654889193596) (lf 103916265447589) (lf 103916265447589)) (lf 1053962173398212802) (lf 128108608643239)) (node (node (lf 3422904355) (lf 3285391) (lf 3422904355) (lf 3422904355)) (lf 35738221977645) (lf 46734747664404) (lf 1071986469458690218))))) (node (node (node (node (node (lf 548869) (lf 68726792478821) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 3219847) (lf 12013838499) (lf 12013838499)) (lf 68723570810925) (lf 119311307415701)) (node (node (lf 647185) (lf 15906709713) (lf 647185) (lf 647185)) (node (lf 128105521160359) (lf 16644104312) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421881) (lf 68725718556749)) (node (node (lf 117108525703317) (lf 1153061708850118878) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 126455917625396) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 1859683)) (node (node (lf 6241394717) (lf 3326241) (lf 6241394717) (lf 6241394717)) (lf 828761849185206420) (lf 5436448837) (lf 9076870068535266394278))) (node (node (node (lf 1089541) (lf 139104127639757) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 12483338298) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472885) (lf 1108007568620961942)) (node (node (lf 927837191354318982) (lf 679987) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831861283) (lf 13422960712) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545760) (lf 14832803997)) (node (node (lf 10671546515) (lf 2105597) (lf 10671546515) (lf 10671546515)) (node (lf 35737416622121) (lf 116561118134336) (lf 35737416622121) (lf 35737416622121)) (lf 1646665) (lf 15504007331)) (node (node (lf 2214846491) (lf 3244337) (lf 2214846491) (lf 2214846491)) (lf 136901614280857) (lf 1695823) (lf 15638257893))) (node (node (node (lf 1368199) (lf 69826438291535) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 16644087928) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4362592287) (lf 119311307448473)) (node (node (lf 3422740499) (lf 1153058410315186360) (lf 3422740499) (lf 3422740499)) (node (lf 1053944578930204834) (lf 17046839422) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235326147) (lf 1826975)) (node (node (lf 119309428007061) (lf 3350935) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959857203) (lf 119860995244116) (lf 3959857203) (lf 3959857203)) (lf 7969930299079227113608) (lf 130307766132963)) (node (node (lf 12819095703) (lf 3162443) (lf 12819095703) (lf 12819095703)) (lf 279256166205571098) (lf 14966972615) (lf 16712016073))) (node (node (node (lf 630789) (lf 140203773485263) (lf 630789) (lf 630789)) (node (lf 1035920284480454790) (lf 12483354682) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 140200551866543) (lf 414381199000682522)) (node (node (lf 46732801122323) (lf 140754468700348) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 105564391079976) (lf 15906218155) (lf 15906218155)) (lf 97926681079912863791333380) (lf 17248805073)) (node (node (lf 102814874558611) (lf 3178773) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 138553766936676) (lf 33538661834773) (lf 33538661834773)) (lf 120410282221763) (lf 61029942616103)) (node (node (lf 12953329821) (lf 3277151) (lf 12953329821) (lf 12953329821)) (lf 855786745484361882) (lf 5704933395) (lf 495454789460115498)))) (node (node (node (node (lf 548899) (lf 68726792478765) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 1106053) (lf 12013887651) (lf 12013887651)) (lf 95509714816837451367415836) (lf 120960776315028)) (node (node (lf 385055) (lf 15906513073) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 17046757502) (lf 128105521160357) (lf 128105521160357)) (lf 106115691389105) (lf 12839492372788570325020)) (node (node (lf 7822122132367603810436) (lf 1148553160883421374) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 139650057355316) (lf 11879702699) (lf 11879702699)) (lf 12027628456416746422278) (lf 6778806307)) (node (node (lf 10805813403) (lf 3309861) (lf 10805813403) (lf 10805813403)) (lf 3422871575) (lf 7315628109) (lf 9076870067985174806694))) (node (node (node (lf 565253) (lf 15906676909) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 13422862408) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 16711885013)) (node (node (lf 401425) (lf 1859763) (lf 401425) (lf 401425)) (node (lf 96218878664867) (lf 14630920282) (lf 96218878664867) (lf 96218878664867)) (lf 1597507) (lf 139103053717661)) (node (node (lf 18143619768329) (lf 17249018049) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783085) (lf 128655746220096) (lf 106114751783085) (lf 106114751783085)) (lf 3837283095438648967176) (lf 1876069)) (node (node (lf 2080595991) (lf 3195197) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 5302214727) (lf 16712016103))) (node (node (node (lf 79790579942186610048679940) (lf 16040943847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154452519) (lf 17046741118) (lf 3154452519) (lf 3154452519)) (lf 4228341807) (lf 16711884953)) (node (node (lf 3025491222364862709779) (lf 1153058409375531192) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3020251173) (lf 105563317338136) (lf 3020251173) (lf 3020251173)) (lf 1017924579749298371) (lf 17114587355)) (node (node (lf 7969822186296669536392) (lf 3178765) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 417827) (lf 136353669906516) (lf 417827) (lf 417827)) (lf 8560262142083443753096) (lf 125909316706469)) (node (node (lf 1318945) (lf 3342667) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 1712209) (lf 9150634525732254580904))) (node (node (node (lf 1286289) (lf 9372022478413690945710) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 13422878792) (lf 26940786663461) (lf 26940786663461)) (lf 1144019871287689374) (lf 122610245001371)) (node (node (lf 46732801187861) (lf 69826438225983) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 125355600674856) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 17248788697)) (node (node (lf 120407194820755) (lf 3162391) (lf 120407194820755) (lf 120407194820755)) (node (lf 32988906012692) (lf 138553901154406) (lf 32988906012692) (lf 32988906012692)) (lf 129206509461699) (lf 495453140528414790)) (node (node (lf 2617548835) (lf 3178861) (lf 2617548835) (lf 2617548835)) (lf 35738222026781) (lf 1744981) (lf 130307900334251)))) (node (node (node (node (lf 1597573) (lf 13429788191944845393964) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 1187973) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472891) (lf 14967054535)) (node (node (lf 1433745) (lf 1153052362330144976) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 11275477032) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744817) (lf 14832853149)) (node (node (lf 17044108140563) (lf 17249067257) (lf 17044108140563) (lf 17044108140563)) (node (lf 11745452199) (lf 119859250413626) (lf 11745452199) (lf 11745452199)) (lf 13893181639) (lf 7181459523)) (node (node (lf 10805813397) (lf 3309863) (lf 10805813397) (lf 10805813397)) (lf 3355754518) (lf 15906480331) (lf 57731273498665))) (node (node (node (lf 1613957) (lf 139104127590573) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 14630821978) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 1777817)) (node (node (lf 1450129) (lf 2040055) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 15436226662) (lf 129204227498147) (lf 129204227498147)) (lf 6644342851) (lf 69825364451359)) (node (node (lf 17593863946248) (lf 3187075) (lf 17593863946248) (lf 17593863946248)) (node (lf 12953460911) (lf 116561655005256) (lf 12953460911) (lf 12953460911)) (lf 114912455614661) (lf 59930430971973)) (node (node (lf 6375858207) (lf 3178821) (lf 6375858207) (lf 6375858207)) (lf 1116994424494424216) (lf 7449731143) (lf 136904835915945))) (node (node (node (lf 6198790635083801870468) (lf 17114718439) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6912532515) (lf 1187975) (lf 6912532515) (lf 6912532515)) (lf 69823216705567) (lf 52233044189259)) (node (node (lf 10403111059) (lf 8389492796) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 125354526933016) (lf 4094042157) (lf 4094042157)) (lf 46734412128323) (lf 17114587343)) (node (node (lf 50031738724379) (lf 3293453) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550840499) (lf 126458467762266) (lf 12550840499) (lf 12550840499)) (lf 50033081278531) (lf 130307497435301)) (node (node (lf 10625473221738958618640) (lf 3342673) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911276699) (lf 14027448521) (lf 59930565173323))) (node (node (node (lf 1417349) (lf 16040960177) (lf 1417349) (lf 1417349)) (node (lf 26940786647049) (lf 14630838362) (lf 26940786647049) (lf 26940786647049)) (lf 1581121) (lf 120960977551514)) (node (node (lf 83418980840616371656237060) (lf 69826371108926) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1433647) (lf 138549740404776) (lf 1433647) (lf 1433647)) (lf 125907840344261) (lf 17248788641)) (node (node (lf 981871590655615122) (lf 3162395) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447603) (lf 139653681234026) (lf 103916265447603) (lf 103916265447603)) (lf 1053955576194228418) (lf 495453140528185382)) (node (node (lf 2886000675) (lf 3162479) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 51132995510293) (lf 131407411765419)))) (node (node (node (node (lf 1335443) (lf 15906726061) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 11275378728) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 135254830153926)) (node (node (lf 1695879) (lf 1153052362061512880) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 12483436602) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557105825) (lf 139103053766861)) (node (node (lf 10256524826167014998022) (lf 17249067201) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452263) (lf 136351925076026) (lf 16040452263) (lf 16040452263)) (lf 127007486173379) (lf 15369789635)) (node (node (lf 14832345237) (lf 3260715) (lf 14832345237) (lf 14832345237)) (lf 106115288703129) (lf 14832738501) (lf 66527500738633))) (node (node (node (lf 319495) (lf 61030076833871) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 15436128358) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592315) (lf 14564368585)) (node (node (lf 1812111379) (lf 2039929) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 16644186232) (lf 129205167055019) (lf 129205167055019)) (lf 6644392003) (lf 17114587355)) (node (node (lf 101715631349911) (lf 3260675) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953460905) (lf 128656283091016) (lf 12953460905) (lf 12953460905)) (lf 128107132035269) (lf 486445941139456036)) (node (node (lf 14966595743) (lf 3162439) (lf 14966595743) (lf 14966595743)) (lf 34638710399003) (lf 16040730831) (lf 15638241449))) (node (node (node (lf 368657) (lf 17114718383) (lf 368657) (lf 368657)) (node (lf 127004935774371) (lf 11275395112) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405471) (lf 52232909905947)) (node (node (lf 1220629) (lf 141304224653501) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 138548666662936) (lf 7315365933) (lf 7315365933)) (lf 55530505183301) (lf 14967087265)) (node (node (lf 10404368998033204142098) (lf 3244303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824083) (lf 139652607492186) (lf 12550824083) (lf 12550824083)) (lf 12175328513094859710530) (lf 1062975421309026468)) (node (node (lf 10805829785) (lf 3342685) (lf 10805829785) (lf 10805829785)) (lf 855787295844221098) (lf 1712333) (lf 495455339820105802))) (node (node (node (lf 1679533) (lf 17248936145) (lf 1679533) (lf 1679533)) (node (lf 468400752277372936) (lf 15436144742) (lf 468400752277372936) (lf 468400752277372936)) (lf 35738289143856) (lf 68725718605909)) (node (node (lf 99516339626131) (lf 141304358756543) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 109963242962996) (lf 7449485359) (lf 7449485359)) (lf 8412634141899923931268) (lf 1153043565163249824)) (node (node (lf 4093878299) (lf 3178785) (lf 4093878299) (lf 4093878299)) (lf 101716973625493) (lf 1679437) (lf 128108608413863)) (node (node (lf 6644129827) (lf 3309935) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 414377900465750036) (lf 1071986469458493610))))) (node (node (node (node (node (lf 286727) (lf 59930565189709) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 57349) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 121510330671253)) (node (node (lf 253959) (lf 15906709681) (lf 253959) (lf 253959)) (node (lf 101716705222821) (lf 16912449543) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421873) (lf 68725718556701)) (node (node (lf 117110136316053) (lf 1153061708850118846) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 128654940913716) (lf 7449468967) (lf 7449468967)) (lf 56629748359235) (lf 6913040483)) (node (node (lf 4093878293) (lf 3178789) (lf 4093878293) (lf 4093878293)) (lf 846776247694688404) (lf 7315529805) (lf 8781695141208057757862))) (node (node (node (lf 73733) (lf 139104127639725) (lf 73733) (lf 73733)) (node (lf 88255274414894044026257412) (lf 12885426181) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472877) (lf 135254830006422)) (node (node (lf 1187857) (lf 6577340466) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 14227767313) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595480224) (lf 16980353229)) (node (node (lf 711652314142883974) (lf 17249050817) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737416605737) (lf 119859653066816) (lf 35737416605737) (lf 35737416605737)) (lf 40136939708425) (lf 15772442819)) (node (node (lf 2214846487) (lf 3260721) (lf 2214846487) (lf 2214846487)) (lf 106115288604825) (lf 5436465223) (lf 136904835916005))) (node (node (node (lf 1630343) (lf 69826438291503) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 16912449541) (lf 1368103) (lf 1368103)) (lf 8523358271) (lf 136903762026649)) (node (node (lf 5570224147) (lf 1153058410315055288) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064422562) (lf 92369177608216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 17114587343)) (node (node (lf 6789122479188201341064) (lf 3178761) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187619) (lf 125358553464916) (lf 3557187619) (lf 3557187619)) (lf 8560226109437932765320) (lf 128108474425541)) (node (node (lf 14966579351) (lf 3195211) (lf 14966579351) (lf 14966579351)) (lf 270248416591036442) (lf 16040714439) (lf 16712016041))) (node (node (node (lf 368669) (lf 140203773485231) (lf 368669) (lf 368669)) (node (lf 1035923583082487942) (lf 12885426183) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 140200551866527) (lf 423388398255423514)) (node (node (lf 29139004497941) (lf 139104060407996) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 109962437656616) (lf 11879686309) (lf 11879686309)) (lf 97926681115943859833552900) (lf 14966988961)) (node (node (lf 120407060603027) (lf 3195157) (lf 120407060603027) (lf 120407060603027)) (node (lf 29140480991253) (lf 139653278580836) (lf 29140480991253) (lf 29140480991253)) (lf 129206375243971) (lf 61029808365607)) (node (node (lf 12953329817) (lf 3293535) (lf 12953329817) (lf 12953329817)) (lf 1548349) (lf 6107586627) (lf 131407546245323)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792429645) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8338730055520019054755) (lf 139269) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557187765) (lf 118761551593620)) (node (node (lf 647199) (lf 17248886993) (lf 647199) (lf 647199)) (node (lf 101716705222793) (lf 10200743953) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389089) (lf 14832853205)) (node (node (lf 7822230220957683957892) (lf 17249067261) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 105565599039546) (lf 11879702695) (lf 11879702695)) (lf 12027736546106338197510) (lf 7181492323)) (node (node (lf 10537361557) (lf 3162407) (lf 10537361557) (lf 10537361557)) (lf 4228177943) (lf 14027432139) (lf 1908841))) (node (node (node (lf 1122437) (lf 16980484301) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 14227767301) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 14564368537)) (node (node (lf 663569) (lf 16510632114) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 15301640209) (lf 102816082665643) (lf 102816082665643)) (lf 4765294659) (lf 9298154428528259072156)) (node (node (lf 18143619751945) (lf 17249018049) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702701) (lf 136352327729216) (lf 11879702701) (lf 11879702701)) (lf 468414498119122952) (lf 59930162520133)) (node (node (lf 4228112411) (lf 3277117) (lf 4228112411) (lf 4228112411)) (lf 864792845361676440) (lf 6375989323) (lf 15638257865))) (node (node (node (lf 79791760533807327459983364) (lf 17114718443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003282983) (lf 139271) (lf 56628003282983) (lf 56628003282983)) (lf 4228341791) (lf 136903761928345)) (node (node (lf 10134659219) (lf 2072701) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 109961363914776) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 14967070879)) (node (node (lf 7969822190145161576584) (lf 3195149) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 417811) (lf 138552693194836) (lf 417811) (lf 417811)) (lf 1663051) (lf 130307766132933)) (node (node (lf 35736342749213) (lf 3178833) (lf 35736342749213) (lf 35736342749213)) (lf 103916399648923) (lf 1513254010252525584) (lf 1925227))) (node (node (node (lf 1417361) (lf 16040960233) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 14227767303) (lf 22542605918217) (lf 22542605918217)) (lf 9371810785588751483038) (lf 122060556427466)) (node (node (lf 83417800140907063963435012) (lf 8523726942) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 126455112319016) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 14832836769)) (node (node (lf 120409073901723) (lf 3211543) (lf 120409073901723) (lf 120409073901723)) (node (lf 29140413874196) (lf 139653412798566) (lf 29140413874196) (lf 29140413874196)) (lf 129207314800843) (lf 495453140528414758)) (node (node (lf 2885984291) (lf 3244397) (lf 2885984291) (lf 2885984291)) (lf 68723839311931) (lf 51132995625029) (lf 130307900137643)))) (node (node (node (node (lf 1204359) (lf 15906726117) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 10200743941) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 16577716441)) (node (node (lf 1695889) (lf 1153052362330144944) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 12080021521) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171377) (lf 121510733455565)) (node (node (lf 1677910035) (lf 17249067257) (lf 1677910035) (lf 1677910035)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (lf 127007486189767) (lf 7181459491)) (node (node (lf 12684894365) (lf 3162411) (lf 12684894365) (lf 12684894365)) (lf 4161060886) (lf 14027432133) (lf 66527500755017))) (node (node (node (lf 1105927) (lf 9298226494919463764140) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 15301640197) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 16711885001)) (node (node (lf 1712273) (lf 17114783975) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 15704342545) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 1576312102422429726)) (node (node (lf 17593863929864) (lf 3195139) (lf 17593863929864) (lf 17593863929864)) (node (lf 106114751766697) (lf 119860189937736) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 59930430971941)) (node (node (lf 10805829787) (lf 3195205) (lf 10805829787) (lf 10805829787)) (lf 1116998273120665752) (lf 7449862223) (lf 128108608430249))) (node (node (node (lf 7379382255801213173892) (lf 16040911055) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6912598055) (lf 10200743943) (lf 6912598055) (lf 6912598055)) (lf 8523341871) (lf 52233044189211)) (node (node (lf 12013723795) (lf 8389361724) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 126454038577176) (lf 7315267629) (lf 7315267629)) (lf 55530505150531) (lf 17114587295)) (node (node (lf 50031738740763) (lf 3326221) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170915) (lf 128657491050586) (lf 12148170915) (lf 12148170915)) (lf 58829979639883) (lf 1062977070778040516)) (node (node (lf 10625612834976808796176) (lf 3277139) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 105015911211163) (lf 1712335) (lf 59930565173291))) (node (node (node (lf 1679493) (lf 17248936169) (lf 1679493) (lf 1679493)) (node (lf 216195324652584968) (lf 15301640199) (lf 216195324652584968) (lf 216195324652584968)) (lf 35738356260913) (lf 122060489179290)) (node (node (lf 86321931657363) (lf 69826371108926) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 139649252048936) (lf 3288719403) (lf 3288719403)) (lf 125908377215173) (lf 14564335777)) (node (node (lf 1286173) (lf 3195163) (lf 1286173) (lf 1286173)) (node (lf 103915996995749) (lf 138555109113976) (lf 103915996995749) (lf 103915996995749)) (lf 1053962173398221003) (lf 495452590436827174)) (node (node (lf 3422871587) (lf 3211631) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 50583239802948) (lf 129207851638955)))) (node (node (node (node (lf 1597587) (lf 139104127639781) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 12080021509) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 122060287819926)) (node (node (lf 1433759) (lf 1153051262549885104) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 12885426193) (lf 1400875) (lf 1400875)) (lf 106115288670369) (lf 139103053766813)) (node (node (lf 87421443301523) (lf 17249050873) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040583343) (lf 138550948364346) (lf 16040583343) (lf 16040583343)) (lf 15503777987) (lf 15369789603)) (node (node (lf 14832607389) (lf 3309867) (lf 14832607389) (lf 14832607389)) (lf 136902151184565) (lf 15906480325) (lf 66527500738601))) (node (node (node (lf 581639) (lf 61030076833839) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 15704342533) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244511) (lf 16711885013)) (node (node (lf 3422724115) (lf 141303956054201) (lf 3422724115) (lf 3422724115)) (node (lf 129205167022243) (lf 16912449553) (lf 129205167022243) (lf 129205167022243)) (lf 3615931174303144902723) (lf 14967070879)) (node (node (lf 119309428007063) (lf 3285391) (lf 119309428007063) (lf 119309428007063)) (node (lf 7084346957107568115856) (lf 136352864600136) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668906181) (lf 468429893160960036)) (node (node (lf 10671579287) (lf 3211591) (lf 10671579287) (lf 10671579287)) (lf 34638576115755) (lf 13893198023) (lf 136904835899593))) (node (node (node (lf 630801) (lf 140203773485287) (lf 630801) (lf 630801)) (node (lf 127005338443943) (lf 12080021511) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117051) (lf 423388948615282762)) (node (node (lf 29138736029715) (lf 139104127525053) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 139648178307096) (lf 11879686315) (lf 11879686315)) (lf 55531042054213) (lf 14967054545)) (node (node (lf 10404369013426501156891) (lf 3260687) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 837768498751226002) (lf 126459138850916) (lf 837768498751226002) (lf 837768498751226002)) (lf 12175328519692063703115) (lf 1062977070777794724)) (node (node (lf 12953329823) (lf 3162463) (lf 12953329823) (lf 12953329823)) (lf 855787295844221082) (lf 1712329) (lf 495455339820105770))) (node (node (node (lf 918828892453732484) (lf 17248936113) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 468400752277356552) (lf 15704342535) (lf 468400752277356552) (lf 468400752277356552)) (lf 35738289143840) (lf 51133398294557)) (node (node (lf 117108525670547) (lf 140204310388927) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 116560312827956) (lf 3154468903) (lf 3154468903)) (lf 8412670170696942895236) (lf 1153043565163184288)) (node (node (lf 6241361947) (lf 3211553) (lf 6241361947) (lf 6241361947)) (lf 103915996881045) (lf 5167996997) (lf 131407143526599)) (node (node (lf 3615787041520735256611) (lf 3342703) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311925) (lf 50583239688212) (lf 1062978719843958954))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c083814b0c1a1b743104c4f85da01fa625c44711e1311e1d288c69887213c5e34be797ce290a61fcc4f143d30f622388f2987700ac01382510f3609ea612cc25147530c64548c1384721ef43ac49ad940a26b2604c8310856238a49fc42d085624fa5f4c71b115d0186627806092c708e43de82778e36205c3ac40658f321e8c60440638b52323a030c113143e046403180650052009c4b188bb117228ec5258137039a289c08c8061141e09dc6188c1312b1258e0898be71486287c08c806312c6292c0328a2700c2283c0148027026e07340eb86c312fa24d44ac8c2d1476310c5f48a1b087630061cd8c5897d330fc5078a070722322c60082570c622fa40484963943e018c4b149df873630ea4b1c0270052044c08c8065144e04dc0e68061141e09dc47888f30b6e075c4be893513be1adc5fc8cb684ef00ac013843b071e1144511840f094e1294191839b04ed24fe417807e80cb258c45d88b91476292c2238065141e00b40148027186225644af8935127e273c4f288f111e604dc42286b1039a1adc2e78bf9145e18a430f87010a0a177c64b4b7d9406277a4b1c02d0052009c09b81cd12c6292c3618c47191628bc31885ff145619e431386ff0a0a17342954963888e30f462588a5145e2fe44b14063943e018c5be4c09981228ea65cc355081e0e02621c2511885309660b8a3696fb24c451344a187360cf4250406397ce04640898063124a291a031c02d0052018c3148a2f0bf62fe445289631232292a4b1ca0f140e111c47888f3072216dc35b830713d62516048894512c5018e0138029148604dc0e6806500c6283c0168c8b1496111c61288f319721ac42db88a91176187c51d8505186220ec4ac895f126a24fc4e789ed13ca173c35b852b17f228ac51785df16fa1bec60b86791026234a645c8b9188e322c5174cb9991632de6258a2e996b0fd41e14cb3915a1fea658c1710ced2f9e3198be698e322942fd4be7822624ac45a88c30f1e188c282802d004e14bc5158be718e132be2608522995b21144774cab8836239a654c82b00fd329e35888f2994b13dc3ab4ca39056227a650c82f1909327e383876c993b1c1c3b94c9b8daa32664348904992f14ac5154c958a321e0a615c90718562422649c31b01493246359884111ed323e2d588ee98e300ac013878f0f9631c2646c39f118d322e5fc8a3319131ae43104be7916a18dc5f34c878f8e2312642c83100fd320e45a8bd899031f144614b7d8f1e1e443cc8a3716fa286a63fc83b0eed31f63508c7b89e618225f3c8c317ce31ea4baca0312e931ee51d87cb04a2286a611c7cb184531e647985b711e131de361890898eb0d541ef4c73812205744ad8977940a25da13bc277143531c613d8a1a98df13e403f4c6d87de235a635c6cb0ade19da634c4ed0c11319e41a807e98cb22e46234c63916a31863da83a91189317e35888ee98bb21544834c5b8d56238262cc33d0951315e45a8633125e230a62ac62d118d311645a863318892fe6016802917f1314e3d688c298a318dc4614c4f805600a45f04c4d8f8e308a625c8f30c5231263588620988f18a4622c6c30c41310e3cc802b004e09ea620c6cf0c4d30c65078a0711e623c42db8c30987f229461ec02d005217ec51786290c421ac436188f3149530ee19e84aa987318a43104c3787d20f0261ac68f0ce130ce4ad8c31908e0242608c3a9182130be3198bea985b21544824c2b8dae21740524c299052227a600c7650f2e30045154c27884e01fa600c1cd0c62177c61287010d863002612c9191801308e1d188c8984318cc60fc8b517d53076351860898370e6c11c8294982f1c1c60b4c19867a0a5260bc02d00561cfa60ac6cd0c4d304e49a897d03ad304619e829a981f14243b649939402264a606c345181700ac014836e981328ac603c51917ed301627b854c9807207c4714bf5917600b401580290a322fdc51785fb11421cfc5fa4c0191e2292a5ffc39f125a23125fec5190f11270650089c097f71c3c4534bf98bc217ea5fbc62b0c452fa65f48a2a97eb28dc38c87a90f112fce42a889c97d300b40138be897e317845174bef884a12aa5f6c8bb0c661eb45f5c92b11852fa629785a70a652f9e45d85190c6e188a5f2c97b133b27ec4ce4be3868a0fd41b54be186860dba5efc4df0e7d2f76383873c97b717844534bc38b262f0a5ecc62d0c412f5e3ad87590b3e20b403f4bd58eb61d642cf84fa9793171c5e44bd3857e20025e8c85701492f3e4268800979b22cc4574bcb8e1220143ee4bc9863e02925e3c8b1122a24125e2c7090fc92f0e2ca88e097830f3c3384bbf88ce11940524bbd90b6243c4824bbb84aa095c5c1cb83001d2ee606e85f8976f08443ae4bb59172119c36b890c976703741b74bb187be07243384baf82e219c25d6c45d07bd2eae26f85f6975309441c84ba78e4222ba5c7c00f04422e3a5d2c69d00fd2e8e20f882497430d6c1ae8022973f1fec40082f10b2a01fa5cec6390c452e6e4ad894f80d624e44a74b9984be0c825cbc933001d2e5639385710ffd2e4e0768b91801e2e3e035893314062532412c827104a01fa5c6c6d10cdd2e2e1aa840f07bd2e2622888f0970f0ffc46a4b858a3218722b5c56b09992e0e0488937140a256a5c0c95b01212dfe26284c30ff12df627b82390eb5) (ReplayFast.packedGroup 6 0x22d46294d67843e0daa614cac50d722ab455485e10db6359c3588679016e02d46b48a9919862a841a1865f114e153c3828d6f156a35c455c870915621e946144d719ace206442687f89adf1c14383870f15622ae440f88e30ff2105441c8a9d08a223da6b6c8390ff22ae26b5c7210ff135a636d8d67158a1ac405a80b3187a23cc550843b084a129a6b3c07100da1ae43574d658686229a395c01d003e1caa6b1c3e711ad358620784729abf087c1b94d5d86860db26adc41b08d1356605b80b5109e206444d4d5787ce0daa6aac6790dfd354e41c876c9aa320e44774d4f8f3a2f7a6a6c3a31189347e3b88d1e9a9722e44574d1f9a3e1d026a4c69311c9351e2ba86769a8b243c4714c15917230526a1c0b7016a11044788839124a226a6a0c90f11c134fe41d876c9a7b0d2c1c94d3b907234e6128876e9a6f20ec3b74d3190721dba693c4dd0e7534964018939924a23823b8c6351a4a2af455c87090c522aa43b88ac1100a24e2691c92511d11dc66928771152a087c10e82171a4e18a45548a9915222a5455e879f157218c455284df1a4619e469888e5124e0eda69ac92711d134ce40288d49a6310941db4d2f84a21dca693cd25157a2ae43848d27158220143148aa91273341449c4d279a4e18d45484d2d8bc617945c84d2b887a0e4a693c771152a349455e8ab90c521e7c10f8a99042e08741088aa91a52349c52a8a1501ba34841c284ad06ae0d640114d298e12201c270873a9a4f02dc05989250c622a9426f85ff0bf619e42f086ff0d722ab2691c7090e7617fc2fb88071a4534963b88a95042e087455c87091a3e18dc31d862d154a2a4455487a10e76200c40288071582256c33c85ff0bee348e2f18d2194a2284405380e101d22e424adc91f11c124d61a588a68ee3084405a80b10ee22ad44ad8abd0f6a0a5c14e824707520e8c5508a99068624d268fc6370c5a2a9426f8aa8926b1cb449a8ac51a27111c1c8495b8ee22ad410880b501620254037895b0f620a5c123825d05860a7455c872d0f6224d456280b7016a0254049807100de344c68f8aa108e2111c1c888f106820d2c41c8a9d1132227441b88dd07b9347e08987b10e121cb40388a151176347c39d879d154a18ac28c8bf30c4e140435884c511de20e43c14d1f816e02d44018805113e249c5604d13872e0e5422383431a2534660e980e7026124de502893697e702dc05887b70a32151a5cdcb9b0121256e68b84df127318c45524935816e02d4038806f10aa2fcc41b889892670d0c1c9477184222ae43848d1912661dc454c8219044224d4562883b14a2284405a80b1014e1dbc3b68247052e1f2455285070a1223bc4788305036a02444ad8939126e26644e3800f0692114445382a70bd234463f287df0b06156a49ac90f12362b045508805170d1dc655c89350e121cb405b80b5016201c4037839b1542346c562890f158220dc4028d110e762a9426787c90a8e0a5c3b888989a3720ec6254d11917e2af438488051a0a345a49ac709016a02c414982470ede20ec6814933957202dc05a8d191a22200c4028809100e1ce444d889f158220e43e488e311c20f9c5528d1904d61c243b7876d03da141c68d86990c5e2ab45488933114e0d0c54c841b06962a72499ca511422029c45285e9001e24cc49a894d130e01ac1118d1d81ce0db268dc679155217dc2f08693155934663c88793157a18dc5524d1195721c2439d8ab90e1208442678d11154a137c68bc629155134561f4847e9a272a641cd8aa09a2302dc05a80b10f92227414b85470ee320e412385050ee1343e14b8839048e1dba686c34507d20daa685c90f120d2fce05b80b5121e2fca684c94d00d5341e07585f89a0b1e746784d0392322b12680c303054d33fe1a48b9699fb24c45504b97926a2e5a67dc43b19f30f9c2534cf79006227a67ac3ff11ad33ce075836c99e3137c39d4cef812221244b089e913f9271650189c48867130c2c88500886310cc03c843098b7249c6768c27105e316a676c8e511c61ab46504ca38bba328a675c0d7024d309e2148c2699d3166c2cb875699cf2164130878499c7338c672c6a710662382671cc6711c2238c3548c2699c32f0c2b94c978a42325a66fc5a100fe1aa441b4cdd8b3a13ea66dc8bb0042147c3c1878910b2098a66cc59d0a01335e42c889c99ab010c023862699a71e3c0198035145a1e6c3d08a3d1472334638c875a999f333c418882f174a01fc21488e4999f238447184271749333602581369997332c59d87a115dd332e3c9879515cd33260dc81c5094d2e9634f8ba48b73170c2dc889c97cf216c2ea889c8297192c380406580ca28ac5f3814b14361e8c0308a17022600b4013852f0a0a331c5178bf914661ae43134cc78c5e188a662c6c10df1322e119802297eb21645e840658296286c089802b004e01946628a3b17ea091c13d406580c2285c31c814b14362f9c089878f00ca1e7c3cc8a2f146e28ec38c85190f0621646454cc58296286c015802704a209ea0a5c061142e18d40a58c3e99871ac461e414b82263224519814b17f228ba0a5c061142e0e840a54c85833216846424cc1867a128a65fc4eb0eb532f644f8313112932ee19b829c996f096c14c4c9790ae1e0a647ca3f100a28da645ca1114122fe451986230c421b3c2e280a48297)) (q (ReplayFast.packedGroup 6 0x237c70288b5122a2fbc700885b10ba0d0c1f38e0900ea0bb4622801b1c1a29e43dc8e0b1186180466e4c45916a029436b8909038a3112706cd6714b9382670388df033e19e47028e0110ba216c1b08bef085e382436b80a5003228345368a75047a309c62d859d14e217847058bab14f1382e3dc875e9c1322d448a8bef10b621741a183e71212121423188c5014a1ee452e8d6714f1381e45a89151c0235044378e029c0b22d448a87c71c0718cc4614e01922a37fe3618db69ae735cc5af8b61168e2d4c6dfc70f17b535ce6b38d599bea2bac5ed8ae89a3f18b43064bef922a22d405a80b707b636fc6ac8d411562200c6ff8d1f120e35cc44e8ab50f1e1f1c54a8bef1afa2a625f7c09501262fbc2344d1f90062ae43848915116a347a6ffc91507b623946a088031b7e2ac46ac8ab90e1222d420d8a991bfe347e4378d1f118537fe6df8ab1016e02d448a8d73113a2ad43c787c71afa2a526fec0a5177e37ee36b89089bf324246fbc1c50c4d36ae6d586269beb1c1c3848b6892b3280c4ac4df3868a229a6f8c4c30ae937be018819b194124fe51c893f160537b601880350c2127d650189f49bd70d141b54de9916224544614ddd87ce23626b6c5f7114a0e4a1edcd6d07b618cc55e4dd388a20e4a6e7c80511a5361e4968c529af724b46464d6d98520f6c6e98abc87b737a41ed4d478c56373a1edcd47158a2b0433c83db016e02d405988d311ae200c1f3889b107223c421d84471b0d0f6e6a38ac5158230a405b80b50cf235b445d83db15521bb449886210c3a2a840898519088e2a9446988f10726200c41c88a5113217dc3d28ddc87b71a3c1ed4d6d9a8e2b146b6844719f935c6387883b1a7135b66b88113156a351c5628ac1012a024c6bd8931154211c445588a907b619e46b64d7b98521bb43104d71956a351c5608c29012a024c33c8d7112622a8423886ed0c4218746368a9d11ae33d41f38a991bb60d541cb8ab5016a02c452a8097048e094454a83a105361f246bd4d71915622a46a38ac515820f6c04a80930cf224c455084711adb35b433588d718da0f9c6b84de98d260f6a6c7c1130c4d351e45c83db185202dc059809314aa025c03889190e0236dc3188635107221546c7884f154a2ad43cb876d0a0a189c093801f01aa351a6f3c09300da379606c81729bc703ac2ff4de19176007c28f81270c4d377e41c87fa9bbb137c5584ddb812629546eac12719d6350e06a83de87b730a405b80b300da01c46a183db1b821aba6e7c8bb17090f6e35183da9b970d0c6e2c21f06dd36be48788551b5d36ae291801f004213246bcc35f115d340e10f8d8499171e3c6bc4c05956a20ec55c494d84ba1e121edcc291a860f6c5588ac10cf202dc0598701155a29440538a11126224645508ac519ea234c46b8c6d15322044407880508062a740358ab906aa2534501844712b223c447985b70d6a02444238ab5174f22ec5d343db9a8630a405b80b30e02340c6a18dc500da01c43578ac1185202dc05987010cf2374c1ed8dd515310f6e55e867918520f6c55a8dab158202dc0588a1514aa301445488ab11a6235c40183e71b962a9427b85450c1e1d7428881011915372e55a8c291b96373c30381070eba2a441088239152a37661288dd7809609ea6e7c60f0ea60e1a6e5cab5142a29546e787570eb2187c2788211047208cc54a802304a2048413d804b152136ae3c787971b9535b622388d31a3623c44018d6c980b0f6c5608a55012e187431081131b56148c3dd8c049b57132426085110c1e2a9406e81071522234c0998803009636ac3ab43db816e02cc3808ac111761874310851f1bae2a643d283da9baf02dc05987011bab33d467e43db91761c6456080b7016a02540378a1514aa24c45508c6d11a6235c54e880307ce0d545f488990eb220e411988f100460b0c21d80d507b5374e05b80b312561c026e8c83911e1373e52a8097180a32bc3ab4dcd86aa2fa26e5cc05154937263a488ae980b02dc0588c049b8f24843804dc59a8630a405b80b31b81370e3dd8ca49b8324943804dbf905202dc05a891f0f72227a6dec8b90c39350e5568c29012a024c03680710cf21bb431486310c6a2aa43578aa5152217845d58ab11a8622e448488291a8a341c54c8d5b884a356a6ddc71904721eac3ad4d438bc22b1441488e31a0e2a64212841b1542350c54e4db9888223c26dbc8b912092fbe05a80b3073e2fba6dac7bb113d36ce384873c92bb25740484db18f4a1d5a6d7c8b7120936b64148d449b571ef454a4da99072226a6d3c45111e5367e6cf8ab49b4b007c0b88d469b470e0c1c38239076d368608983929b3f1c645584d9d87ce36626cdc8b90c41366633c88d69b2f0fd446b4d958226036a6c9c2510729363e42a884f156a1c3c55c4c55916a3152614c6db0d8630a45608ac50d6219e46c74d918e0e34ba6c7c0b5016623cc61e843b1542358c2534d8d820e05426c5c80311a530a63518c289b131c3c3b64d87894e2a826c2c34306d5360e21d89069aa714146a94d7f81ba35fa6bcc7c71af136061d88107076d35fe267860e8e571cac4574d7d843e2f726bdc8af0992148a6bccd39152930a63618c288fe71fcc1f24d778c76311a6bac43b11e535ce05b80b5123e1eb444e4d7187be2a726b7c8030e7535a6075836e98a7) (ReplayFast.packedGroup 6 0x2d343ce8b47067a225c65484131ce5325e45d8c969c9f12643c78aa914621e5c3c98b4d168e0cf444b83a91952104c2514c9591763252718c33d1c9e12625d0c7570eb213ac1168ba11c62008a747c8bb115d3a3645b89069ceb20e43c78b4910761e4444b8b4b102e2d1a727c78f1c69390e157832097a313d43af465383860f7a24cc931155228c419e8e911d1e393c7218931155228c447786b10ca60f9c20984990822235c03f86791733177437f465397a22cd47218e4f074e2b441cd8aff067a3a3c478845911de0d0c4988a71155228c425381cd03ca077c73a8b991d262d2440188d3155228c47468653169539d61a18a71154e28bc5378aa91d2a2d2c5fa8b490e1e2fec3b7876d09720e3c2848bbb01be04c2329c6790d621c3c5fd87dd0ca6153c73a4e9590a621440524e939136225c2ee85d7051a01fc05282af05e53a3e19e8931155228c47478e91969e10542538c8591c632144724e8f90720cf44988aa914623a3c1f384130822235403f88030bba226a747c839067a390c4988a71155228c425381e503be2e645a4883b1d1a2d2a5ccc7b1113a37f444b85d700fe02941728b989d1b3a2c44d8cb30bba0adc03f4e8b9036207403f4e4f92622f445388aa914620cf425184a907ce103c20a84130822079c57f8b4f00fe015c1a185dd11aa0dac727880304221ef43d8889b05262d1c5a48839048e1cc43b74e898312235a4acc95901213a1e2b187f89d0b0b941614e439c862d42741c59d0eb93a0616d836a89cf14c429984af09cd39fe20388d69cfb0c2418383909cf7039c203836c9cf339343af4e7783120db273ac66f1689255603589e912a9395e450873a9ca31bdc44f4dfd912e166c44e4dd5837a12a25e8c9311baa2d243db833d14e22aa467b84a70bbe38d40ef8cd717a137567378e57074e24c46fe8b51067a1f2467b84a714e2077c47786b11baa394267bcaa9146233da739c1e5094d39c63838b469cdf20e4736c33d0f9238d249bc937001d37f65388aa9117237f2735c8b9120d39a63588626996732cc1ee49b9940226e2733c2fb05f20e42732c0dd06d9393e2518e4f053926de50289b69cc7105447142098412081c1ee4e6185860f7272fc2e107b9397641c890c9cb720e462f4e5984aa1c4c3b74e51946229c43188e5115520f7430f85050a2a1db4052870f057a2d2a72bcaa9146224c419e87c9094633de1f38415082610445a7807f0bb633dc46a4c77917231da465c8b50f9618dc4654e55907623ba729c2bf07b939464558ba10a22188a727c3e71c9b08441b54e4b916a2322724c4eb0ead391e11c8cb89a870d746a14e458a221872721c8b914e22aa448d8dfd920e242436a885d1bf939062ef81e51c6538fe0ef816f039538f64968c869c771f044624e3987ce235271bc56d099938d649885df113938ce654889e9c6305941ef4e2f89ea1d5a716c3e507ba06445cf4e2b90061fea654c82d195126f650189bc9c531cf43a1870b09c5389e1a5845107852f66338866f05e206445e1807e88db07140e48bd888d711b404f846a9c4b0c6416146ad8d5a1aac03f4e198d4e1aa403f4d7380f601f42174d5b8f221dca676c3850702066c0864c4596360fbc5964bd597aa2fbe01a875a91bf1c1c6784375922a22d45f78e1911be31141ba8099013628345308c2b1c4a356c4728d4519da20644188ca1033a20a4506801914f208fc1c383411ae5389670c837514fa237c53088b5122a30ac52e82511c0a29b43cd89071072213c5408e238e1e1dba710c34b1c2f10f41c84c2b8f8e35321bac8b5177a2fbc48a8c2b122a0dd4708c85d1bfd3836128843b07210dd65f788b5177a0dd40524dab845a1d626accb13169233565748c4386962ea25dfc2110e790dde1a58bda86eb245445a86d7120a20e40e28bd918862fbc5de8bbf188a38647028dab0c4e14146578523099222bc6ac8d4506ee0dd470588c50f1e1f1c66a88e10cf237d43b68b4916aa381c59d4d599072200c414886f118a0e8c66a8df519961db45a48cf1167533565af8b3916c22bb4387879b0ed9311645a8bbd17de24543668909120a310c66a885d014a07040e286710cee189c34e8c4491bf386445a8bbd122a38145f7836111be1b34484890519aa2efc42e8e170149237e70c8915116a384470688df14f21ee470148df916a2ef45f78915185638647088e0d116a2ef448a8e0517de2efc6ac88df0c5a18ec4728d450cf220a45a98b4715aa387e2f08d069c3322d45de8bef122a21546d78c530f5a241c36b86150f16324e0228c929c23213c7004e0d916a2ef448a8bef1c3218b44618e111ab21f1c1f38e1d068638346fe4e1b8bc217da70cc8b5177a24545f78e191c36387642e8465120d386e1a18d731bf938663198d58977b1b545de4e17838a36aa6b9cdf51ae53856199885d1139384e022831b04c535ce53a8bdb14e1356648a8e0511be351441488191006239433c8bef116a314c461878f0f8e21bc6db89070d9a1b5436b8e111ab202945368a7514f2381c5384d5988c20d0c6b98df51ab138466768e0f806200d43074d599ab2382610f873c9c0f17845d54d73962e2ca41f483451ae5381645a86371901237e700885d10b6213c5f78915116a381c46f86cd0d3a242466a80a50382071433b8627188b131c2ba48df9c0e))) (q (q (ReplayFast.packedGroup 6 0x1e0a75cc0470086188a69bc70f1a6d3ab66d38eac9d673acc75bcb75100a2d9a75ac1c302e53ace5ba8ea916cd3ac66fa8eaf900a1cea756cc3d161d3aae50689fb1d531c2439d4bef80662fba6c8cb6715ee36445b74ea78e520d5c4574ea590ee220c3fc4ea38e4e22ba750c4f30a893a7e39187829d3b0e0c1c48357047d016605880589d3705cc33a4e998022004c1af4e918c1e06743044e7586b222ba671c2df0ff529f600e835914f9336e03d8172951b00cc01883889513011c022878c950b1d74536c20314d92a0610f8be294fb040453cc38507060bb411f4a75868a359a538c7f905ca2002536c2e1047929a61a58a65887a2ea2530c21d17b929763918cda94b324a467140239462008a52aca2914c129265248a5c94a7291452c4a35949a2952506ca4114a528265168a08940b28845024a039432280a500ca3d140127ee51c89fa93d328744f449e7944a279a4ebca3513ad029650a80a4939728544e549c79426271a020c02f008100de5058036936700944d94059805e016202ac02f00a9015e0178056809f02a4027404d81520132028c0a900a1013e01c804e809b00e4026405180720142052ca0d0149006e00d80a4803300640524017802e0292011ca7100452986534802294bb2a240114a59950a008a52aca8d0045294e5408022941329b40114a0594c2008a501ca590045280653e802293f729e401149e994ba008a4f3ca650045275e53a80229397295401149c794a6008a04dc09b0045026604c8022808f011c0114045808a008a020c041004500de01b802293672824011409d813a008a021c043004501ae4d9806a801f26cc007498593662612048c9e9012125064f48940934f27a44e5499993d2279a4a9c9fb12a5250e4fd8942927b27ec49e499793f6269a49dca011275262e500898a92e328044b84969940225a24a5ca011295263e50289c6931328144cc496d940a26224b3ca0512cd2586501899692bf280c4c74957940625b22f5c9d70bd502464b0809092a7257c048406b92ae01aa4a8c95100d5250e4a9806a801f250c00749419282003a49ec93d001d24ee49d800e97a71ca45e94e638e122f6a46fc79311bd336e00d8cda977700f45dd4c8581663212395c0d90e55378600d8de0999f249c6674d5b8e0e356a49fc829127d31fe3878c7e98bb22dc62e4d7d8f2a35f2673c72519cd047601d811c865702b41954bcf8e422f3a194c0ad0651075e05581d683ab02ac0ea40f1805203c2079c02901e5089e0158226844700ac11142258056089212cc03d04b1143601f850c8a1f00fc28744e5805a1392271c02d09c5013e013804e809b009c02640f5805203d22e7c0af0b9d0146013805081df00a4077446d916a11b2723c9231cc537c61cf8cb899d70e6c7234caf808e32ba66ec03519b9336601a8cd8990f010c6754c079176301a291c0470a4513fe01a84fe80b3010402c410b8062042a086c0310219043e018810e867f02d419f41e9816607a202ac04100a9015e02080569793011c5e441278086049a133c04504cd098e022826289f700d427d411180620442122c03304890996022826484d301141344501806a140227ec03509f9140e01a8502848700cc121423f806608fa120c033048108f6019823c97eb16446f84433806a10ca24ccbf51176126422f8b51190e2d34748839b15fe0e9c568849114e22aa422d845d014a169421d85d71ce93a465fa8e9111762d22748c9311d213a5e2b7866e9d2b1b2c3374c87916a2fd624c8a711552116c22e80a51262321c19e8bf50f62175c44e4e938a421e32643cb491262126422f8b5114e22aa422d845d014a169421d85d7190e2d3474883a707362b4457f8e7591e20d0c19e8b49154e28bc53788391cea39bc44e889b166a1ef44018b470e0e1cec47983910726134c0d9811717753a465388aa90932116c22e80a50bae0cf422f8b5108763a444788aa9146220e441d889b1d162d2a748c41303ca12aa643c3a9190d39e640c88e29c7707842554cf78b9216ec44e4c63912e16f444f4c618ade1c8443087f8974315bc2e54499867a2e8459a8cf7169222ec5d08b3519ee2d2463184990f1e29c45548a31126231845a6879d168e2fd471d839b15fe0d0c72783e7082610441b58ca900fe084444f85970ebd393e0ef84a69c77318c5d08b3519ee2d245548a7117ea24c40ef84a898c324c45d08b3519ee31845a44cf789321e3c5548a310f2e1e4c5a68b47067a0ea44968e3b094622a4209841100fe32a4674889e97430cf45d0893109321e3c67b4e418a3218c42a14ba1867a2e844988c63094e29c45548bf5199206f4719c8bb0a32189a718c45711e1350e0298150974312643c78aa914622d245d08d430826104403f88cb169a1e4419e85db1c662d1a465c3a91195350e5d08b4909321e3c5548a311a862d343c8833d168e39042534d43875233025d0cb4918c612643c78aa9146224b45a6879110e22d1c5d083e7081e104c2088aff00fe0d0c27a8e7897432d2424c892d169a1e445a38c6310e21e3c5388aa91462350c4548ba09a8712644968b4d12362d243c88b4718c621c43c78a71155228c45d088ad0e3e1c6c38e83dd00460c646a1886d0b92171c3134ba18eae1d645d084f5046e01fa631c4990f1e2aa451889311c622cd47278b4918c6) (ReplayFast.packedGroup 6 0x426e1fa836ca1330e7465c5097923a31da84ac1bf024d424e3918725141942462d981b51701423e1c983050729423606f834906d931be306860f033e31ba75ec8ad1d79422e279900ea113006400d8042a10f079c0a850858d6632b2841c84d0f09420601880350c2533162eb8cc4a0ff188c2e28caea0fb133c304507b89f236c283cc0af015214cc55150779052238283ac6b311dd41ce2ee8702a0e30cec253506f8bc21982836c0cf021541ae19d889aa0d324944725067878241960f782cd0551418e0f98224a0c303ac099505f81ca24ea82ec1b106062e0282dc3c10fa623c282cc1e70df9415e29b84c109f94156347860ca0a71aa447250518d4213f281bd037103e41061ed88e09ddb3bb43549040a09f1b143608f66a09b00e401e8a772097087c13d504981d63332633c0b3016e0f6c37f48339066319a81ecf89043e2aba81bd0370e36207c01980350eb930a6614903ca08f00c401a8a310d46184a614c0b3016e30a438150458d461832821c709114d41067768f57084e386281fc5e1068a03940ac80cca07b02cc05b8700a07709fc13d82f9065540e634986b90df93e9e1a283f31f4d40de601842914b13fa638c8fe893cb254c5c089e50d6e17844a7903589b640ce33d85f6a063018c2d98530970b18c45c2502f91661eb4464502d87f2235a815c2fd060e09f2814c2db11a9409e1fb88d4a04b09f413d82d30655408e40688d4a0430d4c1e1501f8e26092c3b7501d8c12406e26190198b2213f280bc6790c19252e4a589509d071c6c741871b0eba1d6443b87bb16fe13ea80ac4cf1c35404e38a893aa02313dc807c62b0c11403605d811ca01718bc30650098d321832803c3f51f6b0d1467941fd83fa3ed2802c4f70c1d400e31d8e4aa003012c7b0853109a2143a7ffc63717093ff668e83f1129d3fee2df85749fdf3fbc3374ff9902e1d5a7a5c7a50e323d2a7fbcb710e122d8a7fac729115d3fce025852e9fe3070c06d4fef838619d27e9c7a300963f4a7f6c18f01a2042a798c5311e6214ca7f5c45118853f961a28fe49fd31ea464a4c73868a0db41e183c101ca06c46394fe7903e239a7f2c3f31ced3f8e2c6894e9fc3249c54f4fdf8a0a14c27eec21506dd34761a283f31a393f6e01d803902653f6614f87fa9faf0fdc46a82d107813f5622a845317013f4e03185b50a613f464088a609ba70d2c6e94fcf9532005c00d801914093f363908f989f970fd41a28d971f930f0c32b88f29f8f19f46cb400f8aba27340358a4f001d3f160d680c302b93f0e12887749f831c1c3ca873e9f7f1a244a189da9f7b00644f44fbb8032294a77bcef701e13ee619d889e9f6f20ec5b54fb58fae0aa2030c029004e01840994fb389ee1d7a7d8c4f70c113ebe6f583f11f5b08545c84fab89e218222f5c009001a17aa7d4c7db05513e9e07683709f4b20447d1c80f17213e5e4ac8f9717013e863848b069f3f03a409b4f9d91ca238c41a8ba49f37137c2974f998f5e32527cbcd0909aa24da7cac98f17013e4e386870b126d3e464a289eb0d6d3e3e2f185e5126d3e3610382c09893044c6244f8b8c7214643114f89815202b413f4f8789be1e842fb88a117bd3e1617e830704f13e0e25a88a69f0317e42ff8f3f09c234227bfc5e501ca17e226ac5e309aa17da775c3931cfa3bac08e4f7d8bee1c14267875c9ef7137c3a14ef38c6e3bca5f2c15d17ca0aa27bcc3e719e53dde0758f7589be17fa628c8b518a13dce50c8f43875622d47a14f71905228e27b7c729056a1fea7b6c34507e63dae076836c9ed306f42534f678036005c0224f65809609f27b1c7df0b061f927aec719102e3d727b0c04b0a653d7e38c8f5d8f4a1d6279ac21f0e0e35f44238f349e071c244218f029eb7087c3a14c73860631ca5ecc8e517b223827accf1916493d5e41288e29eab17045fa4f5389be2bf27a8c84311e13d3e33d8ee89e9b21343c14f4b90521d627a4c81911c10fc61a283f09e8f0dbc7a2c8a10be61cfa7a1c63b118d3d0610f8d689e7f178c2f28b969e7b1e845ef4f3b81d62b1a79ccf21114e3cde2f4893a9e6b1cfc5c0858b129d3cce40a806b13e53cc6257850e9e5f18b4796c8b511853cae5598a7b17353ca610f8d7e9e4f1e8c59c4d7f8e7e35fc1b74f2581ba183a791c83b17113c8638a8f1f8bce229a78ec24f04962e0a78dc2111a193c6622088f29e2f1d6c3ab82ef04790fc61f88f1584360daa789c5e90bce055c5c14f118aba27146844f0f88a23b82786c7b90eb13c2e1d588cc9e1325a44bc4f078b9a20e444a4f058e321e9c45987829e071cf45c08807129d3c0622a845317353bfe49e896a9dfb1eb44624ef391663bca77dc15917213be63238ef09def25a44a84ef58b1a34224fec9fd10913bce3d988c2955b2ab400d80170032275a778c3ab118d3bbe45889089dcb3b940ad4eed91c2239421488249dd725c44ae4ee989c217da773c707114d3b964bb8b809dc70fa453a4ee186960e4276fc2b10ff93b762dd85c50a953b6e75c84c90c453b6621e83ef08f93b5e15f8e2c9dab10f41e14ed393f634cc5064ed18212108c1c14ecf838605d2766c04b04fd3b2e5b3879f15ed3b26654807f09f21d72763c319063a083a762c2610f193b0e15f8e8b0ff53b0674587f89d7f028c2e08ebd900229c41604ebb8f5e)) (q (ReplayFast.packedGroup 6 0xdbc2ef863114421c04310839d03be321a7d1c015002600446698a53115a1e443ce8a3d141221347cc4e03914e1cbc2fb4ddf82f228c48768679002a004c00881bd14720d0440c8a410e12229c2f0869313ad06f64568035002a004c00880330eba200c41488d3149105e63148e0e82a300540098011115a00d4018803302f228140a880231c1e184433c81bd149a2a3452a8e031492234c46b8d9710060f9c4f3875d147220145068fa308760f4c6ef88f09f471bbc2524e038026005400881511bab440c0114a8d802a004c00880350062184433c8cf5220629220dec179115606f470191011156216c36a8904837b22ac87e415182f222ac5468151149a06f474c89071212217442d88751baa029274cc45f1d3106f65468151149a06f48668d44837b06f4456803500661d7451c8a8d0026004400a8179140a29248828015002600441a08a13141600bc012803306d60db410f8219044203940768a1d067a44243e487b1052628b4500824709be1c1c3b9873b0a0e3e8a0dec151149a2a340098011002a05e450288ab07ce238c52483f513ce117c70e89071212129442d81bd014936ce10f8db282a3004c0088015151a4414456802f0066054488687bd067a1f243d88a39052628b4500824709be1c1c69b876f0e76283441c88030ff60c54134510d8026004400a8179140a0d044568035006627a488683e706d6087c51c875d100620a4887c8d5149144360098011002a05e45028a8d220a05444f4910d068212ac0e6910f140603ac666836f1412087c3dd8a38a21f2a340098011002a05e4502910502a227a4885910d802a004c0088341115a284c5058035004a00cc19188870eba28e410f836b06de09fc1f380eb01ca03b47a288e31492429445390a30e163e4c5cb89491a12013c3428f8682a3004c008801502f228145468341115a00c40178bef147244244f4821f06de03ac50c81e70c6a0542885c1e709554426017803321bd441600a80130022334c52988ad005e00cc3c78bef14721e7c8824a8d802a004c0088179140a28a454683e707fe0fa452489e711c6200c40c8829148228e48848a4d088e0054009801119a6294c38488ad1a0a23c468d8a0910723e6451e4e098f3e3822884c8e3103222ac03a80131c3a0b0c5de80a508ce24240e183e0a203029470e8e98a1ef00c401781dd028f07140a34e0388ce3a62546c013002200540bc8a0506822a346798a02951b004c008801502f228145148e03149a18d45148c7708762a32701c34119e628641a08031005e111c1c9847f022607340a34a8d806200bc884417980ea01cc1aa8a8d144a0f9c70190f7149a440451484351d5a440c0bc8a30a2130544883c1cd08fd05e61a08a131416009471383c111e231e4770839308fe11f40d8830303ea030c0bc82cb1702253c7cb89770cf63f12881c03500621a8c3085101a1ee293488080150026004454683e706aa289421291031491441686f8a1ca2070054009801111ae389c33c81531bda19c4518867d13ad44061aa8a2521ff1ac46d350f78d860054009801119a6294c45588ad1212241441c885510ba216c4278a01014a29040e2870f0c42189c28285230a762fbc51c87910ed943ae42e885b0149380e1aa8a25115643fa669c8ab1c0628841aa8a2519a62a3487b90eb21ff10ec2288a4d21fb241c484885d21f7216c87cc6d7014943de03a8073123e24b421a50eb99a6380c5108355144a22ac00a80130022231461587ad21d627a287ac6331af543ce79f90dd930e088a669d0dd0c6e28b48658a31115a23045f78a3909be005400980111c0628841d189e9074a280c0258cd306aa28941cf8a29087a310c51e90f30a0a14ba879c8ab115a43c63c190ef8f12216413150dd9c0628841aa8a25073e28a421e8015002600441d189e921ba1eb4875cc43140143764558beaa1ab1c2c3868b969c070054009801121aa292448f88ab1c0643ac86e50eda19a238a875c7c5145a432c51884df0022004c00a87ad0f8e43a650089e921c3087c7e050db84a209e286ac0150026004487090db1256432c51890e91472137c31990e10f1e22ac00a80130022231c86a83ff14aa3dcc1d480eb13d23dd410f88d10e8543568748a3921c20d0486a50e98f724382873c90721cb1b5c36a84610149438e45085faa1c322b45f78a39219628c44558341002a004c00890e101d6286431d88c907560eb451489e907fe359a870c8ad17de28e41a0802f002a004c008803306da0dbc1ff821f14aa28741d490df867a0a7286ec7b91471436e3e28a08a1b309444f450d786122e6a86ac015002600443e38d6713d1434e27084d91721434686688e4a19f170433a50cd80260044212841506bd432e3168e0ea19318a430650c7844236ca862c823104201fa861c1070705430603d8079106d42fe1f38386a17b1f142a6442d885610b403f4c4f91c623843ac819f189d42ee20e841f0d5a01fc2cf88e0a173177c2a550b783260f8a85acb33087a2c82859c3df05c60f92858c2ff03ea0a9a857cc7507c60c5c74250ad84721d62855d07d0e7542a639e90a791460daa788c1bd03d112f645386610cca12f43ea86b30b063c425c7c219171d3d363908f4ca14b101440888d4a1471c341a388a6a14300fc4a79090a13f229c1c983910e22045c84ec1191775) (ReplayFast.packedGroup 6 0x4c0088a491baa29340088013002a29248738a0508a20d2c01a803301d60e4477a8a3910523d7c3af8a010f7a436277ac36f048e284c505802f002a004c0128011006607b4110821f143a0cf414b878f0f921ec45168a0109be1c1c2fd85ff0e763db479f8ef4a197432c0114c73944a43946398a21149a11441a58a13141623c46d38c7907260e4473e81b30122267c1a584511fae01dc0188015002600440198385070e0e6c1f389e911aa0f04124905b055131ce6398a4c9f9342040114c7387ea11441a58a131416009446a8d971fae23c46d38c791f923f942c68c731f7d421e018802f210d43f63269086a1cb446487290fca23b12c42ad50fd923643f288dc2bd014943f687e8e6aa23343f445c891b1209445e4a189af08114456313862b0a45444e6688a3ca20b00540098011115222dc8828a00a2231b4c3375105806a00cc3c787910eb628e2881cd63070d43f687588b921f71b5c231891b1211439e03b8031006643462128386a13f103c1ee505d802a004c00886790d263e064eb8f398bc217e274cc8ab0be539a631c86209c1b11645c04df987ea23522f9c6350c4101de00a8013002201dc2f989251491334e733832897df08841fd836a8be701dc01a8031002a004c00885f30046383c37686108be72fbc03b8931145217cc5268015002600441a08a131416009466989e706aa28141ff8cf5170e111c1c9839106d611fc0c2868511e231e40d3830705b62e6a669ca131416009422083ef1b7231b47eb8c7907860f0423f81850d0a253c82e4bef80ee24c451485f3187a2932546c4571cfa23c2397ca13002a004c01280111072213447888ef1402115c8508791193d17ce48c807682a30af43fd40778be622ac03b8a4d0d86241203bc5f300ee28a400a8013002222b45098035004a00cc5f7815114721d6c3ae87bd0f4a200c40b882913d228045208a491a6e1c3c41d87dd11aa234c20088ef049e34fc47884030b0242820a8c15100ee28a42f98015002600445f783411426282c01a80311bf2111c1c983910e5e0d545128ead171231e40d98e7d170225144ff8a8d00461844881867918da2922546ce7d0722282c00a8013004a004454689e904a209244248f8f20852a365098a0b002a004c01280110f620e845008a0304aa3e3c84f472f8be601dc5148151002a004c0088cd3140a0ec454682910f921ec45188a2d1402137c383873b1006226c2e685290ed61cba6fcc0150022004c45585f3115a054403b8a291bf21e145008341005e00cc22383931a360e44506825104ae287414b8323090211f41f38e0d074228141ff8e79149138360e68e0d034e060c514844719a6284c505802507660d5451286290c623ab41f58a31145a31e44f24e0d8226334c4558031005e05241d983550c4237ee3588eac9bf30d046fc4bef802a004c0088cd314a622ac1a088ad0f1e2fbc51c8791147a1e146fcc2471a2517ce03b8a290be629346efc83918951cbe28288ab0682111c1c988f5022639a22f9c839002a004c0088cd314a622ac45680350066215442e885b109e28040528a410e1e17cc3ae8a390f221db428286d71bf117ce42e885b014a068c4278a41002a004400988551402334c5298839115a200c4378bef14721e447558015002600446698a53115a2fbc51c87910e1e1dbc5ee81ed0eda0d045098a0b004a0d7c3ef87dd09660bfc2d6857f170225744c78f390ab50d7e1a088a6837b118c6fd407780ee293400a8013002222ac1a088ad006a00cc0de89e906be28e43ad875d0f4a21bc5008e0d120d0d7e00a8013002206f44f48cd314a601dc52688ab0f3e0d7c873890486bf00540098011107221544278a011bea34e20dec077149a0544455801300220e6c74c835f120e242470e90fa80ef054400a801300220d044568a13141600d40128033037a37b45188ddf149201dc3ae8a390be628741cd83a7140a280c85280eb1cf60dbc87e82190d0a3e022f9ca39002a004c0088cd314a60d043cf91050f9e17cc453910d0e5e434446a472f8d0e1a14386870b0682284c505802511a22044398872f1a120dac2fd8b97144203841ce8a18a21b380c46945f3802a004c0088cd314a61e7c1a08a131416009488888d311ae2044407910d0e7217cc1b78a2106aa28941fc84511f020924770510d9142284c50580250bfe1cfc0c3910ca22322845098a0b004a1a1434385ef0e761cfc408910d842e34b2882ca39002a004c0088a41100a1c244698eab220317bc4534077802a004c0088341115a284c5058035004a00cc03b8a390eb6205c3c787bd0f4a29044f48a011a6e1c3c41d876d049e092c45388f111de3e3c8484077802a004c0088cd314a6292440188d511a6062c342834100ea01dc39688370f9e43f44f4879f21a143f65098a0b002a004c012801107360e9c5028a03214a03ac684836f04323cfc45390ed8e6617ea868c18b0d0a0d045098025219a28841aa8a2507ee369c2288b89129e16dc7708e7d13ee094442450cd9eb6087c7d1c5f506dd377e0de90d09b671e7c6d941bd8cf20054009801102a20d045098a0b00e6009403b8179146206f451c8ddf14921abc46988d705ba20144078a0d1c061ae47d190cd0e7217fc0c383691a12288479f839b042e27a2866c011002a004c450815111560d045ef8f451412)))) (q (q (q (ReplayFast.packedGroup 6 0x10ec21e89e707ba029448650f78c6a00c401781dd024605226d0c343061628a40088013002a18945248179143236841ff8635006200bc87b5107861628a40088013002a189452483ff02f2286431a8343006200bc2238393022643de88381488c4b189452690f70d620c2c61e8a28a1ef24941858a290c4a293422381791432004400a80130c6a0d0c018802f21ee22ec5008d1b072628340898149039a11fc1f38e78a1ef0c2c5148625149a111c1a18da102f217cc50c50eb9426282c45388f118f20e4488c876712ba07e44c982589ee30c7c238462582f2286431a88b90d8624444828909063e43ac312813d02463dc438046258c6a2854018802f029218940ee8bc8a1d705e450c90f721d5372e1858a2900ee01cc00a8013002210ec21e8909120e279c36386c90d7a372a891c2bd08ca0f927d6c6bd1d9d3dae1ff847c9bdb086c7d64d1587fa3daa520c43d1a29029618c80a510ca0b0a0bcc1790cf2004400a8013061628a41a18a411492391c6f68022a19718a43054a4182f219e452083e720d140e65098a0b1f0323cc63c8f9094830d0c01880150026004467990c9004505e600a8013002205e451880eb1f0200440098015061628a41a181791462391c524869301d604a40398cf31efe17e41f383fb07fa0fa445085e313ce17fc1b786b90ce219bc0b7854f03d2290450486311fcf249481c4a419426282c0128f7509b628e44a88fe71276239c52081ef10061f8a7b9c11318c93dc62de80a49e83243c4844e4787fe33ca639c8c718e6230a6e5cecf014a0c641f24c738f8e0eba516c34319e50c2e6398011002600546e58a49061629144918e47006637c45028035006228b47a18a030c1e0d0c03b80150026004451880eb116a231c46188af07521d144f48dc5147128b620a892311ca19e47238013002200540198df1140a0d0c03b8f73116a18b431b8a31145a03ac45790cb118a0ea44f48f411ee1432e3a28f751471372e0098011002a0c2c52290cb061629146e58a3922131ee462b50478b7e189a7d2c92d1e85372e0098011002a00cc639830b148a37c4502904714320eac3278a2d1f4a372c50e4fa589be0d0c5098a0b004a087c3d08bdf1b8a3d6c386870b01da03947d2464f8756193c872c92d0f8a2332823c013002200540198c73061629146f88a05097a28741d48dcb8f8e442225ec0eb1b950c2e6398077006200cc1858a21081e0e1a185cc7321ca293400a801300220c2c4f484bd208e28e2890c84112b1411e01a8033208e28f4889c7a519a1411e3978035002a004c008803304a234dc506871b102e1d72397c03500661e3c3cc9112897b0ee400a8013002212f452484150e5e26ac0088013002a292410f879f068611d41b7836b030e102c16e90c7141a37564948e788e5f004400980151492087c1a18a0b004a0dbc3978a191baa3824386870b172e0394823511b91de16c43334dd58022004c00a8a491006249c471472f8686087c1b78015002600440758dd4897b087c3cf8343077211d45098025214a0dbc1b58407210e253c6848951134625d44dc9119097a03ac06f815b0e5e228439f84b309c63b34733832aa23311641c990cd836623ca843c80f1eb633062c488d2897b087c1a1879f06d6101c1b783b912ea330425e8fc9817a056a25ed0a5004a0d0c1b584071426234c407895112d20dbc25e8f451c0512f650c8a13006a00c400a8013004a004401180f10c82030425e89d70d1e182a660ca19043e0d0c3cf836b080e0f9c1b790a500ee284c5058031005e005400980250022234470490cd1eb61c24386870b004616245068b97129e02ec1c9908f08762e041ee83df0b4a0af40f38641014a06fc0a4472f8686282c01288a721461c2c5cb811701be0332185c72f198231cc7e4862921ca2934660872f18e63f24843867904d60d0c03b8a13002a004c012801114621a1433e868713ae18d4501911f19e603ac35c83e7080a23441b7866f0ce234244a8854f02de262c11281ed03e607bc1c888a70fc610ec1858a0d07ba169488d5087a23228b41a190a50c5228c434391230c6a28627e4d119145a19e41a18015002600448438a031cf60cf48908a39214a3f24891ca131416009434280eb06de137c68482191e7e17ea890c34300ee01d4017801300661ef482e8817052e200c12388d507220f9c21d83dd062a0b0a88fc45902320e4a843c3a7210d44663e48035005e177c318854c8e5f330463983b921ca293401a802f002a004c0088033067a24c43978a090f92177c14b8e350a8e0c743c082688e5f1cbc51c8d8b20b91cbe1a18a13002a004c01280110f3a235c46990a5080e200c40788051a12253c506872f1136225c2e687b114021c1c453911906de086439c85291426282c01285090a0e2e5c0638393211e383288cc70712c20d0c505802501820da439f84d3172e09540ff839106020aaa82ec03500661ef43af4cc198e600540098011149210546608a03124e439c51880eb1462417447250e78d462392185ca131416009479f895903da07bc22b8e671cfa0c2a86cc40b1deb250c4d74cc1874e31cc20a802f002600cc19e910919820a4c3d8845b04d133064938cc098e743945128c731dea286452681e708a20d2c018802f0726044c31a8148a08f004400a8013004619048234ef5802a) (ReplayFast.packedGroup 6 0x11e0088046951300445444edb80223b6a642c01119091ab600886ac995300446544e1980223862716c0111c593a2e0088e8a99db00446764cdf8022337a650c0111941316e0088c5a94b3004452c4c278022309a667c011199d2e960088ba497af00445eb407f802201fa5cfc011173d20960088824974700445d15133833e064c1f051318b3e13f2897c5910ae544b63518938a2470b84160435f884a249c1af883111c50d7e493842511ca0044891839b1396333c4eb8927084a1ab401185e111c620646508829141a06744fd823f0e120d7c1c35129832605d2891c9cb124e1094891833d0676238c0088ca110523a740ce88e4a24700444938425190a12aa889c721116e1e32887c383070e0e8c11f510591761e32776c0111dd9236e1ff88da971f138426c8b8ea2071c844268786a0bb1c1c85f905d21d6440a82ecbdd14c24172881cf1d170209e416b894ea1d7093c7c2876e9ddb24a477650bf843a417610b8b909fcf08641a3836e9f5b03ac5094ed38f8e2332698c72110c60542512c247144929164e88a3d809642fc7b04a3990e61bfa509c7a1142528c61fd822106e528a62918626944b0c9c10e82789443137c7f94077809601da50ec40314331a0c46b4a158d6a23ca073c40701ce0dca509c21f1b8a228c5ef4a0b907623c24c9c323113124fe269870b0e7d1cbe191847c8c4b175c44a430b80c6173a03bc5070a5d01d631f8917118d01ce2258b9a806b19bc2e487f8806706a40d588f28063243443b8908805f03ac89540258692229a00ac67911a5004e18282f908f9004603b8a15006200540098011006601d4510802f14720e1c1f38025143a4174401893f221d009600a8011002600d45008075144201dc0188033005e28e41c383e700e634c4529830b1452284c50580250e5e11f423f8327064a09441c888a3072e1dcc3b781a71fce28642da81850b1a2e6a01ac02f147200d40199112805f00540098011005e28243188a4484eb0d3c2f288a6805f0c2c5148073002a004c0088d3114a63b4c23e879d04ea286417c802f0c4a13743a1873b03da09b438382590652264c4d2402f802a004c0088d3114a63b4c13a8a19048e1e741858a2900e611f4191802f00660b4c1938bdd143a28f43d882968c4b0c2c5148073002a004c0088d3114a63b4c23e827514320be43ce847f142600947d68185129e268c3128329146209b47bd4a19802a004c008807300ea288477089e711aa286213ac015002600446988a530f3a0c2c51480731da611fc23e80751426282c01282d7144a06142c689511a12262c87583970722069c451834f069a24ec269873f044609d419285330a5e169c4ac50eb942628942c68025061628a40398015002600446988a531da611f416b847f030a253c4e889a30f3a0be43128329146209c426f90e38a6642fe29785a70b9d28961858a2900e6005400980111a62294c769847d05ae1e7423f8075144201dc01880331fce3eb426e8587101e14cc5248271220628741c28a2507420d2c501812d07253eb600a801300223b4c7f3830b145201cc23f847d1f5a18940114fe7802a004c008807300ea288477089e711ae28668818a488c4b286417c8624943329141858a2903a6190450c462580ee00c4019807514420e14698830b142600944a789a3065209ac31283b69f5b005400980111a62294c3ce830b145201cc769847f1426282c01284df0bfe17dc0c088a50bca178c7a28951072207b449d4ed380ea288403b8031006642fa6e5c4d11721293626f90e31a0901ce03a8a2100ee00c401990bf0022004c00a807514420c2c514843d13ce440c5248447149a10ec03b80731b9622a4769884f12323f9c4858fad22453f9e48c8fe712153b4e00a8013002200d40198ed30eba200c46a4dcb861628a42238a4d1232372a840c1c307c934c63198a4580ea288403b803100660e1c1f3801100260054522834b13ce440c52488d700ea288403b803100660e1c1f380110026005403a8a21148a0d2c4f39103149219e48408a310d0a1a1c1858a291a6229342238a131416009446a88f118f223cc23f847d05fa06ac16b8b9a9a630044009801500ea2884522834b13ce440c52488a3061601cc8758679210228c433e89d70d7a44b41f3912f14a644a421d838b123231746e5890b14024414698512f9162245c62389090dfa119c0f451298d7a44a2896c075144201dc0188033070d44a61858a2908fe073448c86fca20701dc018803321f3106c1c350eb80ea288403b80310066440a81cc4d90bed29161858a29148a111c5268919148a0c2c5148447149a10ec63b4fe78d8e43e2707c67d11ad29161c88e0f22522912707c8bd0726044c03a8a21061628a403b8031005e0054009801100660e141c383e708fe11f40e681a71cce052450183b7025609ac7078a31207229247078a3100ee005400980111fce275c2f090eb114e29343828d4aa073004400a80132256275c64488b920722932895c5e10cfa17e2894c075144201dc0188015002600440198385074627a41288a3d224f24ac6294f1587f63c52892c3fb06d6441e169847ca1ef18bc3074da18f621e12312c62f1c1d05e64c58224814b16cc3b6407580ea01cc1b0830b0c4a10e48838a4d11721b0c0bc8a1921ee36841858a2900ee01d400a80130022)) (q (ReplayFast.packedGroup 6 0x2d648888e48163322c55e87451562126c56083db0e0a025404980971b3e133c26287eb0c1a037405887210e522ad44e5879102023f3c39d880311ce0f9c6ae40b19572376c3a280711b3e46343f580b70162152c28c8ab50a0a1d145588c8b157a1e4424d8ac10e0a02dc05a8d3f0eda2b1441c890f1139376e3c78d9f099e1d14558849b15820f6c3828d250e751fae03887450fd6367e1ed8d0f8c5218225f9c81912711d1638c871b09362b043a280b7016a025404b88291132227c487886c8e8b1d141ed849b12722b023bfc1d108fd126e1ed849a8e9305c41f1449b97e602cc05b86fb0126025404b8bf300e2126c38d871d0aea19bc55687190e3e272c6878a911a2e178433e8c8b157a1c6455a88ad0e0a02dc05a85f901ba03ac54c85f71c1e234c2c583e705ba200c1c387490472226454a88390f32407c3b684af1a41126e5f980950126025c6cf87210e521c9c4e5849b1f9e1dfc5548d0f152203ac8958aad175e2a741a2909a9a1f22a431c8121145129f6342880f11a51dfe04b80950126126c7e7806f1b3e1ca4121877f0e4e272c5f98611019e1c9c39088a922291dfe5588d9f0e422ad4467877f0e0a02dc05a80b100e2133c8c6873b0e7e14fc401821f152a343c44c449b9b3e1c9c39489cb119e1dfc0389185093618443f5c62b2319126e393872913962ac43908ab5230a29f45f988cf115a02dc05a8095012601bc036809700e22aa48c88ddb047e0e1c1f38e0f155a19bc5d787eb0fe210d424d889a9bb746145f988cf115a0254049806f00da025c1cd8ddb04220e1c1f38435175e46767078aac9bb71c1405b80b501621cf45ef8803233929f65588721156a1c9c39489cb115a1c1405b80b50162376c53e9185070a084439e873f1006133c3088aa917be467655287c90a8e354c44c518597e60254049809701ba03440808671155244ac5564a7d97e622b404a8093012e29f453c8aa901ba034489591849bb72ac43908ab50e4e1ca44e580b90f9e1c1404a809300de025c7e782431bb6203c408919d152a2a0410f873f21d63a248d284af1a5d469650880a712a229448d2824b12753a262038e8906e5469652880a714222544684893b12c20d1c8d1c2ab03fd467605a80b1012a09a41494ddb8e422ad43938729139602e45f9870514a202d405880a7012a024c508809711a61cf439d8d7d044208642678589152a0a4c1238773095e2e5c68486870d062aa4556861101a219c26cfc8cf0efe2ac43828ab90ee23016402873c8eff2ac46458abd016e02d405880710f1e1e743c88aa5156a467444c877f0a8e18f48c84bf399162af438280710d86367c6028ab11bb61c8455c8771100a1cf43ce879f154a2a54315919117e5376e6458abd0d862b146cf8c0515621ac405b80b5156a1e4447788f3195a20e441d8ab91bb6467e370889a9bb710ec456870514a2029c50888030fda234c46a873b0e7a0f9c0c582d90b120f747808a9c980b2b143588c0511dd367e6458abd233e2a946ed87970f3a367a6edd19f154a322c55e86c3158a1ac44548705016e02d40588095012e23bc47988390876468c3048aa9180a2ac46828bdf10062014108889b11322ae439087290e4e148c3e689cb0c4604841348c3d1b4e0a4c5508a9d0936376a602c7190e3630128d1c0b7016a01c48c687470e9622628d0c65f0fa223ba8cfc0b322822a843618cc31589467603780710e421c6441b519b98da2a728ccc9191851465e0b88a9c991718cc64551958cfa234a8c9c3e706e546462628500991724ac645518f82e219d2645c8a911861ee455888a911861e3c1ed8705016e02d40388c530f8a2ad4552918d0c122aa46788803113620e4645518d898a13f28c5c4c5226146263198c2898cf1b0c63351878412098a7eec3471fb91e2e454878aa30b19c45565183820e18328c0c73f11460dba8bfc33d112d40665bf9018a2fb2c846b88b1aa2f7067466e801f021945e615f87fea2e30e141c0819b22e145de1aa838122eb105c20c807ea2e70d5c38f838507021d643ad819b0b3e45c6178807ea2df22a43fd516d857a0f7418f87faa2d722ac1ef83e5033e0b8c03f516989a217d41b9836d05b607c41a48b90a2cf18b430451658b42067c03f4f378bce3cda8b1c18d02e9458642b86c10b95457e32f906f11e616c40d780bd02f60c244a9895d170225ec49d8f9302b645761a888a6a2b745643548e19194210744714ee58cce197c0d7817f1dc9456647288e1083e32828abc6110eaa0e1a8aac5df0c7a1be28a9c7b122a3097c3c24d27901e349a8a7c46312114536489886b2297118448350f5916a43d28a4c927228f0cf444f51458d1e43228a1c8f118f200cc17e8b809c2f2cc470b8b1e9d7b0d6439088ab06ae2a241aa8ebd098e1e0c3c687b104c545062ef89310e0544fe016802b0e8544f613a834d127544ee03589f3102544e639890a6a19f433c33851379522006400d8017140544d61a18390a17714fc66e4011802242ea216c0110859413e008904ea11300448444833802220ca862c01121893d5e0088f56989f00446274c6f802231ba5ecc01117b13e760088f9c9ecf00447b34ec980223b22761c0111d853b5e0088ed68137004404d4ec180223b0204cc0110131010e0088042813b004404e40458022011275cc0111d71) (ReplayFast.packedGroup 6 0x1c028ffc9611a113f26332865f03623f228fec85b120947ee3e4889ea3f30cec25551f78d821b147e751f580da225c44a833b0bba386461388e8a3e7049404c51f1838a036a147c06d051e01528f7c45106960e6208fc11f013147b60ef8fcea3d7077c37e51e980da1b9c0f28e8b1135479e064815aa3cb200c46f51e384ba0a628f0c6330c39477e17683dca3bb07ec15451db90762a72872c8f311de197c18485b119dd3abe3848eaea17b01b43e285df0c92439437c83ab0752015485e854b098233628ecc34b15f1475e2c98574a3ab071423451d381aa05ca8e5c06d1212472c482508980da005c8444b938bc608645c951d1833610e28e7c6d510ca24128e6c06d0032006c00b8a488a9315242a585970a01472e0e28bc8a393014c14d51c7863a3d9e0368f669d631f3c75850c79012431a76dc8a91db51e2e036818f00fd1e1e3c58786a27b228c89e50bf805642fa5c7c02b171d3a0e40b8e829e3b00f478e4f2b94763caa83dc82b20f529863ca8a609d7f172475f518b8f463b3269fc70f1a7d3f463ca8fd0993722e464d515390b2454a848c03f21213e2e45d8f8a9d8b1c9476251798e5245e203ac8b100e9444e42f911285a318a482241fd85a207f27c6c3151f190f6e2df83da8e971d2c8c551238406448a84ac0d52129424e3909092a38b01b400c8017003628028e1c06d0032005c00d8a54a38301b400b801b00322a22649c06d19253d9e00c8f66a37f08446b451bd842246ee267875ea3730d2c1ca51b786962fea8dac0dd0bfd46ce22391b184a244d28d7c8e707ce36128d6c35b115d46ae1088d84a3532fd433751a7803a042a8d2c3a52005467608383a10709392e32383ad1c95466e45b88aea333111c89a519785b20b5413c51898f4a1e128c2c20104c53bd6101823e881b3bd420651698c8a18328afc5ff01ba0e2288ac2bf0ff5435e00e810ea05f0ffc6c24e5788fe120c17d83289bcf1e445ee4da39cae17da6aec3430729348608c81349a2f100446a4cfd8e1a07b439e4c67882a34d2614c84711e20c145544ac582e619c2560c01f02152af64968e049573191c8174ab585ae0b742414ab185aa0ca2554c7070edd2a9640287091a662a8639e83e704220e0254ec70715331e5469c449b9032239a1edc4c70a4502de0c2847e81670ffc6ae406d89360f6c05b80b300da1bec3589199187a2b12036c06d1a2d126e67e806d155218a4614406d80da18d424d4a95887623c224dc49b154224c4614449b80da18d424d4a918806294634388d694231a1426d85f68937126c56280b701660f6c66186fa8937246463340b181ba044c0a440a7a21a139204bc43b1ba102560758372812708cc1c34071889201be42388f080db01b455e892b231101b6548806d1562126c5608a51014e02540498a11012e01bc35886c30d722b14556867d0bc217e42fb88ef09b2457a037cda307b6126c56080b70166025404980970df618c4552879d09be2464562806f101e20444988aa121ae01c46a780b1155a272e33e8e1a8163126c56080b307b602dc37d8631154a137c407881100e2201455c8a51014e2844338866f02a615c40588f750bf61a1c46888a50bc617944a8893b03d607bc4e583c7232d02c624d8ac1014e2844074806b12aa27544c6830b1ec2088c0f581f11396229c0b885f1233501c6450870b0e1a34842fd406f89be1e746828a4d11aa234c3a1870b0e1a1a1416c8d2080db2a441ed849b1582294405b80b3014e02540498a11012e01b431886fb0d621b0c35c8ac5155a19f42f085f901d217dc70788d320de197c47788f30afe2a72036ca911b462a944988a910bda01bc0498095012e01c455a8a95155a22f41ed849b158201b455090d7153219c405888ab18620edc1c180d1021902c60588671115e0d546f350d794a2029c50883ff18e233d45c384db0d0e45a254ac49b1582178433e80b10bf203ac54c85f71c1e234c26784db09a20b743ab875d1a421e3c1088239152a012c13d81f903ee229a55ac49b1582294405380950126284404b86b10d861ae455a8ac49b470f6c24d8ac114a202dc05980a7012a024c508809718521bfc63386310d621ae45628aa5156b2ab433e85e10bf203a42fb8e0f11a641bc32f88ef11e6136c54ec2dd035e16c486b406f87b6126c56080b701660254049809707ce01bc37f86b9233901be1f38071152222f41ed849b158217b405880b701660254049806f00da025c54e8e0f11ae2ab434386850d721bec3188aa51b462a64498843506aa22bc33888bb186205c455a8a95076e33b43cb804b04a2084413d4da394a2029c508916918e12a761f38a9c80e301c41f38803153b126c46a8ac080e3200c1ed849b158202dc05980950126025c03886ff0d72465455640718bda200c45e849b15820254049806d012e01c440b8931154223541f783ff153a2a641aa88d30cfa2ab435c8da5021a368a820c3ef11a9349608683869917100423e449b924a126a3b8c21117b91d162b8866e8937462455e9041100630a424d8ab10c5218c45548aa509be1e743a188190ee1126e414904081631d145588c8b157a02c4554911509362b041ed87050c622a946928d04a22b126c56089251851426e1a58d2a9bb70e140678cec98e333cc0758c70899313242914d9f8c62148a3f5c2d708f9))) (q (q (ReplayFast.packedGroup 6 0x87c57852078d96481a990c39d2185481e99090cf079a4cac1eb80210f1e19bc2b085bf0ade13f429f87af0f92008427e88e706b6133c903532f9d662dea903cdf50146028400e843b240e187c30688a9024e099c083820f264a084499753319bea4cbe478873f26593ede7db8b70a65b2d8441d8b5ea65700843688b8d0ac216fc27e853f1b794ca648c86f8a6431b2c99480210f7613ec2c887a50f7a1d4c38f835b01464c84339532988663a5291bd23716194c9e051931ea64b4c945bd523795ee48dc5b3532596f22bdc5b38eb71c122c32991cb6516da2bd48708b0aa6430f5c98fc267041d37d66fa8b610e1e2d7a98ec381070e0e84086531b8e121cfa64cc8b719314c662cb84faa62f22ec31153158d1e455431e85df1262415490786faa6270adc454807b262301fc2b48ec0a61f2db433e8b54a40324c4900530d8f222aa2985c44d089e2e02984c23907360e22829c3f516412966494905314b14c1e38c93058c4618842e284c8a607093c980c83f0edd4bfe36286c1258300649605073926241ca97ec33d0f620a6a5c9c4df1a522f7c7bf85ff172617da87cc35521f14bee8678bf50ce94be67328610a5ef21444299088a5eb226c44a830d05be1ef419f52a180fe4a6c95052f38456478a0a5c5df02954bc63de9170a5df0d4c45352ed90be2432975c8af06ae0d6402352e9915a0e12973c7190f061e343d58262a5cb1c643d5822d17a94b8e2678dbaa5c318bc8c152df846a0e2296ec12321114b6e08390f6a5b31c643d587849df7055477d52af8a324aba96ac6d725a94b5e09c9238a5ab1b547b352d38d8636ba685c85d1a15481e3159206a5a326a472b52cf8c1e3a440854da190aa3682966c5710ff14b2e28f8046a5930ffc23f52c7a38e1e22962c51f0f194b0e188889aa583005c00d8a34a57f441c193827e9f3f074c7cf52bd9316254295dc8551236242a95cc57124594ade28f8521002e011a930c19703d11de693091c10ef2189a95ac07f09f21822959c7250e46010a676cced021a01e411f52b1809604ca957c7b70f0d4ab632092310c194aae28a861ea4371afc90d52a990a64a9e1998898a54b0d641ab8a34a243210c89052a38f624522950c10307054a7e33e8664a53b224444182f2a537108c210807e9fc7347c8b3819b0b3e01fa7b5c6710cde05a42b4807e85af0ffc7b5847f170e33d416b9143030a3f8a94cc8b50c5a187205ac6a301694a564888c769e231c0c78886f8a51b439c9469294a52f190c3e28de8a52b238c47086ab085901d61cf8074a5271a94745529184560e02947c8e511c24a36417842ca5170fbc2208c6d208211fc23e86810d061fac4a79142a5131a0c5cd5287887a0f0215dc2bb00314a163518d40a50721ac4835281911e1bf293fc413082201fa93ec34317f549ee20f841d00fd49e62a98b9aa4ef243c93b90e7083a1ab293bc90f22b136061c08d81070d456e492915aa4eb23c463c8cee8fd70b743f5510785b2441a939c34d0492344a938c2b307b949be4288853002d49b64548b84a2d303ec8b4526ba4d62bb43cc8b5ea4d71e443cf8aeea2cb2d943cf8af480db01b48b2516b80da45aa8bbc06d22ed456e036915aa2b301b48ac517380da45ca776c06d1dd900460368010885b01b4216504f80da413a419c06d1065431603690c49eaf01b47ab4c4f80da313a637c06d18dd2f660368bd89f3b01b47ce4ec980da3b22761c06d1d853b5e0368ed69d8301b4760401980da006200bc06d002d006e036801a8d5b01b43564ca980da32a270cc06d1c3138b60368e2c9d1701b47454def80da37ba66fc06d19bd32860368ca098b701b462d4a5980da2962613c06d184d333e0368cce974b01b45d24bd780da2f5a02ac06d00a9015e0368056979301b45e4407f80da01fa5cfc06d173d2e8e0368ba2a4d30b7488b512987c60f740e09128a4cf178c2f28bbaa4cb1e441108bdd05ba0daa931c7af10ae145c3c3526180da3d9c00b801b0032011c3c3525f8e0e1e4439d525d90321ff292dc06d0d361a5c03f4c058e12301292cc2ed0485495e48c8c76a4ab01b421688e324a70bbc1c34fbb80da006c7dd5251926e253c1a38f14a49f167c2d08610a2e301b411c90ad0eb6167c8b8524da446492e4518394a49301b43618c771b6e119c5e48dbca48f24ac702517580da45d2922c2f105de0e22921c103073a3a724b3c96712fd209603688250ff5490630e86270c72049a51cc87114713ef6036801b1f7948fe33b8c150cde48f60c991d2a477188491cc0cf024d194e0e48652a46f087c39f5235915622b43c48e9f063a098a919c60d0c2218f427e523180da1a84352807ea45f1a5c33a522d8ffe1fe418c82c0a45701b400c80170036279a914c7f90ffa1ca4913c3170581489603684f71f621d5c3ad8e910b420bbc03f522384a21e6c3b95221875224b47694ff1915a071c7f8521f8b7e131c2b9521d804215b4161521b80da15a403f86952433058c3384bfd8f6e2ff290bc35d06b6281290ac86b1219474e0df91d291131bf444486faa2c314842eb9160a4271c1c68252118272483e0ca81e8a41b1e7426f8528a4171c2469988051b9e210c39e8d2703160b644a1894f13b62e0435a8688a4131e4458252078a2a1872902c83b160d47263e491c8a40724c48bf520183ce) (ReplayFast.packedGroup 6 0x4db4239522781b2025c2ce9057203214fc30e861f1152071499e8472a0331674281901b0d36180475f446fa5360e0a06cd0190d6211bc04b80d90d324d22903c31f2585406604b80d90b3a415c34d860108de3afc30f8bf5038a23f275fc61f23a619da237c6cd08dd352e8e6801b0032005c9af49238e0a1e346fa446f812e11bc47dc01f098623fa237c0d90c2a025c92d859d09fa14f423788fb08d2246c42d906a91f718545fa801711fd185605081c117ea19da237c09701b214f434d80a3013e0c7c1888bf50cee05cc23787af0e5511be47d889a81b3025c2ce84cf0866352c9a58cd92322007c06c861508de19da47ec0a308e523d64918f4288df23f40e48ba511ea006c23785c912030cec9ac48f5974a1e3c358831f063644141888317087611ac61382f3042223d499f48fd8042007c47e890111c635e62168d788c2b025c66c8433099e185475f8e9b8d6210ec74d4ebf812e10cc66c801f11ff036433b4615803e0364366867681b3064c0e08172812f10ec30a80d91d7e025c3a38753267a4064278935111fe481c9bf809d26dd481e7b58671056e0f343fd890390f60bca47fc8ff120624043fd83d3115d23fe7b58671056e0f543fd88ff17d1406606c80970e8e4cf475f86150876481c80c81c926fe489c27591a8a44f40640e48ebf01b2025c3a3933d240e185421d937526f9406604b90190cdd481e04b87471d7e0364903890312021fec1e98be8a40f3afc06c86150e8a2ebc0218047182945a68ba8386812f489c90393511d7e025c8b4937f01b2185421d938109d246a29c0d3510876406c9bed37d0b92006c9b752278d9a025a8b4d20726a23afc06c8615063e4cf4913937d1152406c29f853722d2183491c8bf6812f481c75f80d90c2a133c3a28baf1ed619c433789fb056e0f3480d9381012e1fec382938322a9025e04b8a34a703185406c8ebf175e1d1404d809d26a219c41e680471ed60adc022866f099e444c8e28707270222a43f8890527071e3c39f821125394e0642787faa40f3afc06c8615087610cc903918f0cde489c9be89030b92006c8d4537d8ffa0f5c33a5227863e2dfc04d4ebf9d7e4d4406c8747267a489c239536f802e46a2913d35101b23afc3a386150d7a4cf43388e9702e601e491387fb109e11ca74bce97002d4cde9ba936f09f540663dd93749d7f40649a884730c2a036475f93510d7a48a6337867120364d5c99b50198c2a036475f831f267a4db45bf90191152026c29f85370c1a033c5fb4ebf8866481c9b68cdb0cde3afc2e4919100fa48a266dc43319b54dbe03e922ca6db0c7c76f9228a353329c51a40d98c2a46a43a980d926de4db421d937d27024dec358937f26864e0c277867507ae0f340b4807f06760bca9c1c8f314694e069be936d08e14dbe051831706222fd48c7867501360f340b484ef26dd4dfe00b85c1231d4df6366937b975e4d0c337537994162c641a283f520b637e29bbcb7316da35c457a40d981b24db423980a317ea4d6a8becb1922fa2b8a9bac591098613ea9b9d1d30ce503668d486150e8e22e406c5371a5360e1a06cc6cd01b14dbe179807e80c3018450b536d81422fd4903536b868a0fa41e14c0d981a288a9b4cb2d14162caa9aecb5116422ccc5868adf068a391a06cc8af0ce219bc06c9342a35346a430a92fb02e24d6c9a1cbf509860272902d205160946a69ae9351268611cc18f91a906224da2998c21126614da68cf92fb26ae41528cfc6df233d4d9e9ab92faa353028c8d44db3900a36ca9b2cb7326c720ec5b653438d9a4d7497d81c126ae19bc2c884c326854d8612082f2a46f2d9c5ba8709246d4d7e50689fb100a3aaa9aec43326b71ae43374cdb8cea006c00b8cdb0a014d66493889aa6af0344867534d9dc62bd29a5c53d0b2e140a9a3c07b00fa10d26a5c537098213fa30acd4b26a2006430a934726964d329a3c71f0ea64d1a9aacb2907fe2c0a9a9c22f05e54d3630a92fb079a239c6a58bf50cde1ac49a8801908ca4d2621d84cf1d371e3c9a046159a963a6c9a88019062e0c7c9a4871f0ea61fec9a68bf50cde324c00c83170e3e083c455831f0c2a3b141a0843b0d7a1ac43de88f326754d460e4934f838219c29a6c01d0c1a433c97d5349a6924d2e394933ca693027c74d8021003a4bec0b990cf00f64d0e99b84fc9d37352c0108e9b26861c7c3a99347003205bc0e4867317ea15a43dd84faa68f0d6c18d93458572083a9a1ce9b1a96133c219866f039200642329345268523d66fa873f265a23d29a2c8e7079a19d29a1c78f087645e4358934191e64cba99fcb6726362dd298fcb5f14162d8274dd31f0f763a6a99ec31f062e1fea99dcaf717522dba74dc0210a0210cc903807b1d354cc66fa873f26614ce6498889aa6634cc45b3531f804213ec03d85911d36481e0e481c10ce53a6e00e8e9aa19f063c0b94d4b8142481c0518473263e481c050801d0da219bc86785610b7e05cc0c78d4b266f14fc3064cb5868a32d26a5c02109fa1c7c3068c151a9618bc643531fa40e028c0508021263e15842df85c109f614fc6de8472821f05340a78195021d4cd65a5870f16914c7e90380a301422e34239520781460d6c86783d7240e1c7c3a987bd0f4a4c7a903c021240e1f1427e85911d294cce05180a108e14cae39f8eb1160e)) (q (ReplayFast.packedGroup 6 0xd497d87fb258228d49e0830d056218348cf8ec927cf059c33853e59072214c8e1922b1b724b0297ad2f50ff54f8e35f867114ca06dc43b88790dfd4cde0e187bb0e8e4dd499b87f90ffe21447f782baa7c3041495640358ade00d29efc2b1065a0bca9eed2ad076d3a562b78e94a7b719c433a86d117e90c061e383c306020aa29e6c0970d7a4f3433753d987fe2c3a9e6c6bd12324f349ebc84f12154f566058a1ea7a70f0c1e3843d089a113c1528a2714ce2e0a9e8c07902ce026c16053cf81d617ea9e6cbf5085e1b4448553cba57a088a9e4c5fb031217da544d1c11d8a2a229e3c0cf00854f1621e8b24a7870edc53c53c1a77e15a497d87fb056247629dfc7f906321ffa9decb89162d4ee66d38b18a74f096c107539786da2c0a976c229041d48be15887faa01305b404c477b916e4bb2395c90d085e19ba29bc235070110be2e18bf48387070c39593a7085e4e843e4859109fe4ebc76a90090dc23d22217c1c31ad614dc29f872b274e3d2466788e710ee1dec2799009085a066c2178f6f05c64ef44125229888e2c3a3bdd3a7272d1cae917877b0e563fbc80d853f1d6b077c8a0472b8ef6070c39593a10f920cf403d859109fe4ebc33a8ed51d6a1834937919e99b70fd41e3472b8e56070c9dc883910a621449608cdb18be48a29dcc1c31ad61ebc29b853f0e564e5c279860d1daa15bc97d93b90ff64ef645493bb8c46033c75c53b98c1a3b542b792fb23b20ac400b93b7a58247149158feb13d14ece2288ba8a5f71ca415d87fa8ef748bc3bd51118e520ad43ff477b83861dec9d087c900f601f42c884ff275e19d476a8fef1d6a007493787fd05821834199919e94cb058c0b68a6500fd1dee0e18d6b0a6e14fc3bd8fef086618343678671031e474c30f477b838635ac3d7877b1072214c937885100323ef48e28fbb13f63abe128930c8ef7070c6b587af0e56406429b853f012e4e5c279860d24523b54358856f22224bec39487f70ef63abc132807f065e0c829cbc501086601ec33a87f923a622a431152fb8ff6444415d91d905623abc8e651d980fe0b0407f809aa2230424080807f1ede28d452a8f1913cd3b563378ed50ce935ae80d87cd109a35aa757c0171f7a48ac7e789fb258629d2532cf6f01311cae9cb872a8ef701ec280860d021203fc1628a0114aa27a453289e68e571b349d742c5868647620e1ceaf274e4444395853f25f6140403e84330cea01ec75a801d058a1ebc3e4809704ca070c365938b11c221dc3bd52fba5f6402476ac1c326ad1cae75793a722221ac4395901b09fe19d44738c5b02a60f9c7568b2116660d2c76a5363a6c623ba9a0c859066a4ce2757d3b30e561ac4267878f265e4d0475793b588a22c7a757c4511d5d4ece39593af0f5e1f249d7878f099e4cbc29b853f0c3e044c6e9917c9d5f2c5c7578b1aa22319bc8888432a62b2c5c2208b289bcb460c3378de526294ec69968b88a75f406c27e859d0cdd4eb658f844116614eae58d844116594ea610f8b0aa74f1a6466c472b8e564e5e29f85372719352e19a889a8da71b443698d4aa717005c0b9522f8d1e336280ccb1f166210f480c51118cde48a46f2c0a117e91dee44883208e57025c3bd901b09fa13fc3e6807b0b2e16749178b8d222219bc0b9801710ba0ccc44d88f90e551dee3d788b710aa406c27e84ff120e243403d807d245e224436986d102e6379400e8017058a0c843bd88aea6ff087c98d533f8cd2235c6e78c449d370e7c1c146158d76172a262c355272d0f363dc87c509f9036618b831105e5025e74d875301b24e2c26286150982130c04b859d0d2a01fc9bf867707ae0f341798893274d131626284c30ffe4cf45bf83d70cee072499f53a39176187274dc0970d1e3a6a998cb2919ea2c0a74dd38b098a130c06c80971d362e949989393856e1ffa998ce9b01b2025c5d2859d0a061ebc9a5938b0982130c2678615199e10749d1878f08e210ec18b831126620bca74dc0970b3a140c3d780d92716130c260934b274614fc267878f1d3619dc34a83d700fe2e549c953a7a53a0bcc903887b274b172c00d5393879a0f5c9c9920127314e4e9978df508764e4c98f831105e6084439f4e9b81b24e2c26184c126964e8c26284cf03923a6c99e8b7f10a2006a9d1c46508ce006c368885b0b954e863de87c909f918560e48614a73f22ec457835d06b63ae29c5c0970d1e4e2a9cecb6923622bc29cdca0b1016210c795533b961a0d0c99d5399a12a187a9cbc35b0481489e4568729244d4bde84492f70ade1ff29cac7ff0ff615bc41c88f125814e4e23881c50392187a9c8c6cd271a2f246db538f990e18829c6c6cd1b7945a61aa9168a717025c248c49119b14e260e29088a70f0ed42555385839211ca85dc60121754e0e58e8d9716114e066368b2491ff007c2b888fea6ff1aec36d86d9240e006a06cc6b901b14df634a807ea6db1b2c00c48fb91560d5c1ac8eb881b3025c47d80d8a6b32d2c9ac8b50a6bf48145c4535994162d229a8c19d033e0e1a47ec0a111f9036604b868f01b14d2694d930881b3036404b84918f763372247c48f09221c0299fc5c900354b0e1fa83ef15f5489e06d8098a0332c7c5b68c4315e919a658b8c6d1651036604b859d20ae036445c86cd0c3a14fc80c40d981b2025c91381c90cd2) (ReplayFast.packedGroup 6 0x2c1c67a8b2ca74b19dc0b793a52856390c00d542b8bae18529d2c893065e4e92a14c931067649fc25384a303ce0ed2729d16906aa0b84729542790b6242c44785caa84b1c3c3b954239cbe4d0aa10c2af2749507e02380430c3d507619d927f05e5506e17187fea83349fc1f0541796c6476c579541595ee2dbc5998a69164150363478010a7f71aec35f801aa7eb0d5445753c1a7823aa458353c19d523d6c57853a187ba0c342515395855e01fa9b6c335094d4cae6fa932b264513161e784c505e54a0e55b8fbe892312444775281967a2bc46eb8ad8a4e34a0437d5237900a2c6a8c7c58d11a943a645b928280230044261935aa0bf4f044774fef95fe087c5744ec792a2417c1b64e5f91de23cc41d94069ad735ac94e4e53a2ea0f726b5c4c507b92fd62238b2e92b730f45944903843e3012395d20510762db41ff8b2a8cdb16ec2e4889a892320ec9a1401180221cac008895b092114f669c8aec89ff22c448a8e1c892319b401a8491002214f44818f550cea0f3c0b48fef231e1ee43e287c7079a13fc03e859708720914365892d27f622a477c810b1a3d240e3668f55120514f63368011006a025c29e937b282a0d6c938453d8d9a3d547f7890306b614f25c6ce5515e1240e3d687c7231e1e3c5068a35140235c44f4466d802219b4395c66f0b220f32336c097006a19b439543d987b21ffa395c0110f7200d43e2901b231e27ec3e389e90f5a2804267849121c22812336d1790cda082a369d3f52622354496043d186b6394a008c6b90021082e1ad8e5e802319bc2c893a10416124400880351ed60adc338816f0cde15bc6b58097099e0f441ee8cb3098a240a1e8cbaf17820bb41e887291dae3b1c00c43d1940a43a44fd420b806a00447b582b70e8e1fec3a98903002200d4337856f0ce205bc7b582b70e8e1fec8e38753175e2f04208940b14aa026c3a387fb109e28d42239394802350345fa8035012e1b4c7aa86751fde1cac10587c909fe239c00883d110ee22449b6825b0641082e3698d6b04162fd4248878f0d62133c5c69236a7b72dc472a8b6a971b37d447793fd240a1cfc10f88f995de20ec578472b806a1b4c7aa8fef281a0d6c04b853d0e564e8403e8bf50416124401a86d31eaa19d40b48fef0d6235aca068097099e1e3c1e88439067a23e4365801904b6354419048f996ce2dd47588b7a8e57082c5fa84910da635ac3c78df5264a1ac4267872a8da735ac1058035281a0d6c5fa8df50922025c267878f275e50543e482b307ba0f9c20e84110da64c92395cdf527fa4cac9d4873e8da74c7c9918eb1282114f61ee82b926d9082ea068bf5006a025c9ed816f04161f2480d8b8d0032217415c825b06660c82105c035281a2fd46b58491012e1e3c3e6853d0e5635049ed816906b6133c369885d05720f749938439065e0c8444d820b11f14c9e42e891b1a951cae01a835b012e1caca0a88a90566477c9934bf59ad61d1c3a9940d0f7a00d45fa8f5526b54c9e01a86bd17eb0d6c337941517ea0acc99354158cde19c42c8816900fd504e2238b2ca81b35ac01a937b0d623d548c78a01141a1b3472a8a349ad750343d287af0f6235aaa07c6b91ed550363d280350f5e4ebc80d8fef0f1e12443d8918f281e13f403e8245281950465b08b071a062bc2a07c4cf26fd5036365826186b61c949a282610031502e159820ea8132d9c57b90e116194dfe50289fb13d24dfc50653a9a7522bd2a03c44716554ca659d8d1b1645397e15f83e4892300d404b835509224ca42ce860724b645d472f9168a63f2ca4223931ea80b0d542079320a807111ca00cb29100a2cb2994c4910c524ca29ffc4f922d14d0e61e8b2ca65312443068035012e4d0c99487af27fd4ca6306934326524ffe80d935aa6531834080810906aa14f4279932922ea01fc1ee82b7056628349bd8a01146a1ac472a5343820204241aa84f922ea01fc1ee82b7056628349bd86b10d7a28d4477883b0f4a2802248c49126854ff699688eea7f700649a28ec7061e226a47cc8f9115d4fe65a48ae923b62d2a9fbc0dd0bf54d169a28018a68700d404b934326b534961aa840f21323492994c6bd26514fd64279310a6870d542c8843322ea1d4c1ee8c7522d205c43c582b705664d0a76acb1715c6438458c4035806a4fd49ec87c5079a406c2ce862d1daa18329fac03527b21f1427f53f39a722b829f8d37716f54fbe5348afaa6e74dcc31053ed8c9a35ea9f5cb5f15de2cac7718b04a7b31ee401a41c3870e0e041d2810c806b00d40e187bb0d1e33729e6cc6d165d4d9e46b92c315f233d4587519fa5864f6457c4035806a467c9b393cca6f311449bc53e99e464f429e6c1c30f764f329f2cb7115e635c45b553d196363fac57853cda6ea4d6a9e0c8f3275620ec97a53b78b8a148a9b3d36722894dbe5c4922911e14cde06e838681ab035402152f596321104595519f806a02845fa8fee806b4f340e187530e8e025c3d287bd266e13e401a936f25ea4edc3fd92fb27a219c4498919ea76f214c9378019276d4bd69b781c30e8e4cdc9e6875325e94dbe0e1933709f24f8a8cfd19f20d60b8c19d91d98dce129a8cfc2c123b20cd48cf860ca5eb00d49f287fb25f64fa49e8867125ea18349e091c3245611049b752f58dc21b7c97a53d1a7a23b24158938aa7d3))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe749504e5b8e362a1472d87faa6570714995534b802e3eea6e4c0e30e3600446e4875d047648fa995c19d01b537266e480e2a5ef20e47b7415190a6054291fcf6b1d071a449be4dc98f761ef40088dc91d062c143de8b4916da1c6c008875d042229b46c283430ff60ffc6b4887916562b5c8efc6352401372638d92810eba29b43fd883910a62a545368dc902de477a741c78f0e361eec3de80110eba48fc1088a6d15ce2cd457e87fb0ffe09446c283431a2620e443c856911e20f9c6b48b2308762b3c6c48e832401477e5368a29003222ac8ef823ca53b0f6c3134a298036422451452818ade21443fc523f8e361d7453687fb0ffe20e42e188530ad20f6c478843b250249bc91f8fbca50305bc6b5921aa47f10ec536821125ee006430f8251088e08f431a8dd728522b32823c45b26d9408e34786089f3b101481140e38d72038a721c23b22d137664ac89a10655372633883e105da496a071c0e3002234963478d0e933335c4506469f842a0d1c12581fe8a7f31d41f183170585038e29f80e3175e1eec3de80110f1e4d6c338816902de36244cc83550d3e37246924999a6b60f6c3388999212a189a4ccc8a911561d74108899916de2bdc5a18dd915bd36961a18d689b1318d40f39270933319c40b7816926b624c49bb89990876116c4788839240a4e7441d91c50bae1584835807e933329b4108867102de4d6c2a783b90ca20f741f382ed24fe235411e858f0ac2080437f801903ce1274190883911e223bc0da89991b0a2c124ccc99915e2094494049998e1e34dc69f87e5101a16cc85886b71332267a658c2d716d914fe0718baf0f761ef4008878f26b619c41ed816902de14fc1aa869f0c4e1cac457469f91521d74108823b046601fc2b085650136507c5008a0913d218d41288dd7226d14fe071867102de05a43dd935b07b62ebc3de80110a7e189c30e8635024d14fe45488ab0eba29b429f83dd08764cec620869f11e24da490287eb170d31065b68af523622c2a34fd33b11e24d649b48c79240a2a44964939d170e00cc9cd453f85da10e2280c1711715038e28080e2891f175c24745018d221a5403f87bd0022140429f835504764dc469281711b4a033c82386768a7f1a4434a807f0f761ef429f861d19120f6c33b81710e5622bc1ea94288a7f1a4434a807f067624c493f86ef0c6a4e1a280c69124fe1a5403f88a911561d74118823b14da50a41f1843b08b605c433585011c861332280ca05140246c44f440e38d221a5403f82c90cf21eec3de878f0a02291c5438abf169e2db45b98af516f62d04598870f10764d8c69f9303203e282c28385092122112c49b8f8f13ca038c2fc450180221ef43dd86910d2a01fc280853f22ea0d5411d88af070e1c7438f93c70c4e0f6c65880468a7f1e3c00887bd0f761a4434a807f0a0219e462083db11ae50ac29f843b0d3d14fe75f850511ae0f9ca15867702e20f74456835b0eba011c13282e70a3600d419088390a7e36245b7453f9a7e501c29f4ebf8cee05c415982af008e390e28d803498831a4434a807f0f7a004430e86270dda1bac31a8c41038a481c2384c41988222b43ae909514da35ae17683e098834254859472b8e3a1c7c0214501915222ac3ae8211047629b4176850107b91a7e29f8b0d19ea2cca29fc72b11e1140621d933b0a0248149ce872b1b091406478933a806b006c0b78676802300442ce803520ae025c35c85010c024e8a280c0350022167482b80970d72140c29f93a2806b025c00887470a021804278939f0069140604b87a90d7200442ce937509f6007c2608677032614048e9817311763102280c67702de05169d186351bc1025ea068145086600442ce86b91c861a7c281853f20ae3afca068145086600442ce85010d72390c33b816f174a1074281934b20ae025c3e488e310ee50846b54e43828a00442ce9057012e390c008859d281a051435c86950866140c29f90571f3a3afa8c8cb2f07fe2c227cec0110b3a50340a291910866140435c869500fe4e4c281853f2696415c04b84cf0c3e19dc84a80210f1e48043e4932f04ca4c7c9d28877029604e4729932a828b004434981449ec7114485a4e838d2a1bbc376907100fd05160a293d90982130c35c923f028a4f6426186b90cee007c008819302e606dca06859d00fe13ac2608753012e1ef47ce8e8316fe2e5443c887b05c61c042538f62a3c34f3458e4f638326474c33c86270c6a22ac8bd8f6320313e7633b819302e6027c050886d0b3a064c03f91d30cf2187c31386ed0dd618d4455906b113645ec80c82e91ec70e1c9b34e4398ee1bb49c6488f916a4782197c6f3094d0516a0686b90022167404b87b90f7a1eec0a2937509f600c401084c122d6509c132819302de006c03f885d065e390a0a2c753281a1ae4008859d0f764dd427d801f098219dc0c9816f00fe05147b1841d1f3a223c43b9421253905163a9916922ee04340a2813b0c3d3d8ea0680110b3a1eec9ba86b909f619dc0c9874700fe4e4c0b784c100421ef43a98679012e133c3c7865104ca50a49d2883910f64fc446b83e705e63d8c5958cf516093d8e16484ad053e0abc7b185a5003550be6b88b709ec7235ca15870f1c463d8c3b687e50ab627244e289c1285a14344e7907921c617fc01381871a1150b61288ae8a857) (ReplayFast.packedGroup 6 0x16240c58943135e342447788f310824484780844b08111a665af8df50f1e194488e8b6d0d32502aa10c693124a4a3aa05cdf516be333c5959379169249cca0546998d324a344418011201d502e478884304ea502c6948c79147629ec5598ea90e7a136485f893b02ee25746509420a81723c44218c7914f62acc328880328423e429bccccf280d447640286b114762acc6028eb11b9e34cc16c82170cf216240c5895500d6267c4e6905d17961f8c42182a707de2cac31885df12621be282ec5af22393abe3c7883b20ba3abc4779379199e346c57253799526286c57a9193980a3ac46e78d331a7e30a450582d90b12062c8504eaf90763aba82ec0e315da3c763c78d709bcb18f43478de50c1139364988cff83ce052a5e2c0e31bea1e3c72688cf178a2adc53f8a3f16c22da45838af11c12087c40180110e7e464c2c58b4b09b23c74596892719fe0b241f88ba5163610544744cff902a27b44f8895501da3f7467f836e9e3b087c39f84d91c12162c8758f1d108a41742259378a0bb25644f6881500ce49941a4905ca6f31fac40a89ed13e225644aa803307fa11fa78ec21f0e7e1364875901f0eda1dbc47788f10b6606d48488f1d1f1e00925e2c0e31c9a37d43e6878f178a2bbc5828b5f1c12087c40188090022464c5a48ccf160a2bbc5af821f26f1464e34c861111ce03748c95379965628ec53d8ab3281621049bc88f308963c0c07683fd06e54de642088430ca223b49bc9421806611fc1f386931a45502ea0588eea81b06dc0c681e8a8171ac4349892527e3177c31886f8a6f329ec5598f90978b39346678bc4a07b34fc2d98d37218e34a450581b5060a42845c080ed1fce3e3c6b24bc581c61e3c69b8a0b107623bc69f8df50ca24c7c9bc8bc5088e2b925e2d0c7060a16cc81e84511c12087c5e24f35a1621f92726c0e31c9a2db45b28af526ca3aba726c0e30f1e393479a53e98d1e45529f2c65127b220e49ea53d99262177c31886b920d63a0c37c53d591de1db4478939d8b6606d47c84f3595e22c1c5b08df51c1220445b48a3f14fe2adca08939d080e34e422c88451e6939367268aef160a240c5af4e4d9bea20ec47786b11b9214f25e2d0910e7e201c4c4898f095e42c42ad8bc49b93373c6e48bca9b2b044c09a4d2b963220ec58d4a85820218424f4cb131b722c9249cc34b26d634ac0d680c31775038e07188290d2624e23a7c6b90c62187a29dc103071107fe313853b0c41038e071874f0f7a07fc38d881713d22c8457b8d950eba08ec119922d0ad215c403f92a5146a059c07e80db02262a145b74d9596f62c8440b871b0e9e2c341a283f50eba39345864a858696364a4f4c74f150a07fc40b871b0eba08ec07182330f761ef43c78211245a15c42b4807f27aa4f646ca89e8a7b348b42b4807f0ae208449ea93d9140236566e9835902ce03f46ca53d9a45a15a403f857104223fac9ea532b82124caa9eacb1116322b8c4f3835902ce03f412880db024209ec0258acaa67725144ea933a950b038c0ff88170f7a1d3c3c78a848b5316a429853cd83664f329e8c3f5068a0f02542ca8527a22c62542c71b150a2e229e8c2c527aa1c6c5318a9b15c62be41288ba9072a115c9e88a8590722a143fd53d191de1dbc80f877521221c4449b80bb176f2edc1b753cd835604d299dc52f0a6216142e741ff81c61eec3de878f267607fc59053a583a62e6a0ffcb6f16ea1c3c5a18af71516292c561834b04a22ea4227844d087a2fec7119223072a20f428380c7261602444ae8937135225c415281ff042604741958f64a6771ef43c7933b26ed4e1e34792e0a6774cec07187bb0f7a1cb43c79386a71b15f403f5387a7ca0d848be93a5279a2acc53d8b3b16d20d2c228911917120e447eb91210492261c113938720b623529c3cb69171229ec559834b274a446489089a1108611447eb8a3b07de0fe4195938d1a12462c9c3868515ae19e49708b48a79b35c49e8474f8e9e025a9d2caef1e462bc29c6cab314f628ec5b4880b069644645c491211a114cee3c780e30f7a194499d8ac314962dbc5908b7b16ea2bdc586834507ea0db45fd8d971bf20fc42f88fe50b1a3efa99dd37722fa4cec5838b0526f335c4570533ba7d24de45b44e5f9b2e2c323a8c4471661078620882e507b9038e071875110061e3c40b87bd105a20ac6548883110e397c35c927f02d24e940b4867103c210ec33c933b270f234c9bb41e18946129c0f083b49cbf4e3472f916922ee040c1db4e5f8d62200c72f938697eb2fd45bc53a586aa4d44338539ba4b619c29c6c1691d0619c29c3cb7b16662e1c586537d84a20e5a8fec33506411b4636891fca6db216c44d536394da1fea071d15b01c5397e72f941326c51d261ae8748a6c74e74583533da67a07249a5532ba4b618428d4c5110999396e338866f02d2159403f4dc98cf2153c3374d6b82e22ebc8598e828a833a0c2a046d388220824a0545418dfe150437e40e380221ef4071871b2502054436992c10d9e1c6c9408151258205bc6b583550eba08ec119867117d219dc2b4857100fe45ac9958a349ad71c6c9408151258205bc6e4820b1ad5372621d933a9ad71d745368d6b04791b4e6e480e30e361ef40088e5b0eba08ec11986cf0d621c6c0a892810036005c8d4843b0da605a420c8c74a543)) (q (ReplayFast.packedGroup 6 0x277a148c5dd27a90a2e34c828b052245da2a0c41706721502376c6b1004a1f24135878f10ee24c491f86b10ca20adc7b78b950ff61ff445486ed175e21be01b89b3138e292452a943d00451bb61ed86b10dda187234cc355204645d42a0807f1d0605a41f18317269e11c22a0c2b7046a0bca1ccc42d11c900962a083991032009407186988a8300948ee802517e6038c1cc886f10061f3440d85411b4e2c722a0cb770d622c742a09041165d2fce01291dd0732207435c923e8d332bcc5b1919116d50e66071802516d60e64a0b8b7087330e64667802501c61f345b583990d322cbc99e80250732038c3e6801128922fcc5848af316d62fd48d84bf3885a511c4718ba510ee0adc7b78b9528991a6666786b100221a645798b2f17e629a458e4bf397e6107415b874914a60f441ad8f6f07c605bc7b84399804a0e648ee52cd8cf2373a8eecaf30f1e50bc5b55191a3b62dc2807c0e902613eee5d08a530e4e4b3276bc17106ba35ac63583e50d9e0af400b4ba18e520d6c76b43998732038c3e680251f7624c42ef86b90c624f645d0870110a6077c9a54fbb81c600945798b631612087c5bb91911b09352e224807287330094071801116c62dac57987cd1a960e6458e8fbb1e322cbca25929b0c561a64807860f24b6040419d8d6f14a53eee358862b0d32403c47d860f24b60404a0f8729056a08bc7b7820f10a6099a1ccd44b073220e454e4d4b804a038c5b18b6b0e0e2bcc3e68d4b1f752e8642885d50a2a2e826a5c5df1262477435f86bb2696214c6a551dd8bbe27dc3c78d3b0a813eee5798b2f23ba3eec99ecf1916393eee2ef89f722ea408c7dd86bf0d764d2c99e82bd0e521c9ca26c74914a547765bb80110d6247742b485db0b4619e434c8677289a45e40b88a52a3bb2ddc5a686b11f762c74a2686870d0a0fbc22087cf15762a0c5218c7911e2211c7e88955129e267c5c081b1078a47741e1544d98da2c727ddd17506aa51345d787450cde294c2b78729057e05441f1816f1f75513674182b7172a1d241f18a530cd645e29a9d25b1ed546a66d38b169adf0ad49a946998e4e15c48d4402581c61f3434c80251ade207444188851d16496c31e8703032a41526b7cd6f00494cae995807e9adf00440718d6f0f99512e40d85690bb613cc34b85a2a8830e2c4535379815602b424050cf8ce21d14542861114ca433a1ccd17506aa403c92d82b728961ff2012c69901c61f341cc802526f22db4a268b2b12625104a278803110e21bc47988d523d233eaa27c9310bbe510435f86bb11de471441c8d4aa89b11d4a0388f2804b1a645e280249f7b005c7de544b8cd60f8aa24c8190ad2176c34e85a2a88f10b447340258732038c34c87cd004a511ca248b28a88f11d44ad40258732038c34c87cd004a2bd4a238ae52893177c4fb88ef10721ae42a0544795d22a4c52d8a1b11de2114423943b13c223caa22ccad1e0223caa21c0d1070d50ce780902d8d0e40b2012c6b9004938364a78e0ca853214c19a845b23d2129a012c0e30d321f342ef89f7073250cc61e8025164a35442a040258bbe27dc47788390a822cc4479843b195a1e3c383911d0bbe27dc29280251d5a2bec811d17506aa3e161ef83dd02d250a24f0ccc100e50e6634c8bc50732038c34c87cd204627845b642fb9f0a23c417d830504f12786358944113c22caaa20c5df13ee24c42a0883910f6214442988f1238a10ec0ef84a7287f367437f49f7903600449ea49e1969228ec53d8ab30f9e1e3c3288475152250eca0388f118f227dc0468e7d0d6e228ca1f89e093ef3e44424911913ee228ca1fc4e1129d408e1cc80e30d321f348118af515d2177c5498a5b14361c1c358878f0ca2025c9ea943d15ca150441c8fc311e150f66148cc1152250ec7e18955129e31e44d48b81065206ac240543b9022345aa1cc40311ad408e07187cd20460e62a1bc24f108e2aa2a1ac58d0e75408e3c79022a86702b4054878f2863094413e45418bbe24c42a0881d20d5150603f81e50a8150a615b807ea7ab206c2b493438d22168a811c7072686408a05bc403016e235a9a1c70727a933064078cc124bd447601f803d0ee5009638384e11fa2305c10f8a510e7e253c684895109b226fc88e8f3f004a24ea7e1c707185223b40da8aa90eda00f4757439981c61f345af839915d92fce5d28f6a978b1a4c5f943998f1e3f0ca13865107322f149a15427908e38c25e2c5b717890e6645181b5036623c43b38398a68729dc5578f909f8719443c78aaf14ee3f0c8114c8b864e322a811c6b10c62509a7e1c8ed036a1dbc3b6824f1d5f16cc7c84a51880e29425e2c5b31f851a6607187cd0f1e37d434c8b61178a3abc04b8d6f8c7a408a04bc78f099e35bc04b4eaf95e22da45b08df51d5e333c9a14ef585c23bd2757cb4b16e62adc53f8a3f195a23cc47788471fa213840398b2d0d723aba039ca9100e52f1634c8b6901c62d846fa8af10f1e2f12a13c2510ee60e5ca05c50527cb044c30f53d591da34e2757c9310bbe4f943188803002a1be25e2cc2914fe2adc3288bc518f23aba88ec00d049614343b944e189c2203c39d4eaf84a20e5c0d98f90978b29fc55b88ed27a91a665e280e30f9a1e3c7578aef16be1a6488e8b6d26f34de4479511d947629ec5598361180a3ac46e78d33043a) (ReplayFast.packedGroup 6 0x19445018a87157e2db45b993819a6e34fc50583052739280e1648df504d61944501931d269e31c446a873d227e1cec0c583630b12229c2f78aa71f7d31c6402880f11a22adc51f8b3d1696137c3438c71129e25244e8804d21c54d3e5828b07152e3f0c505531d9b9e235c59e8b4b160e2f7c26f83690bfd280e1dc80790d6209ac3288355082e08d40fd8679175e4c720fdc3611b9e234c46b8ab714fe28fc5b48b3d1696203c26f85ff030e50f4934416d9106221440e816d1d15042e0858e8b103a221444186b102db3a0c37f818d0ce1042e0fd810b02da1ac4071921300220a44741807f24324f9c4fd41fb82da004408587cf0d6200943e4826b0f1e21bc0fd8a47150e2db45a08b4f163e1c1c6a78eaf05b6280c1b08a05868a08644f788a71e7e16344f6881494073abc5a78b4116da1c1c6a782db157e291c3e7865105224d3c03f858d02ee3cca437d25b273619bc2b4878b0c2107ee085816d004a1f2413581fb2426004435882911d0601fc9f381770d621e3c328938124321ac43c78023140a2804504886f09be0fd46c48c7114054e063288af91446298c54d8b1913ce42946608c2925ee34247e181a318f225620fdc16d021607ec0125219a4324bde394928125ee006295cd3c912a9484e0108727257107ee1b080110d621f24135878f05223a0c03f874524264f9c3588011052207ec03f533d89be2c920fdc1771d061d143e7935b1d2a19c490d815303220634937933d088241041f7943b1b72203c1e283c310720c0c0fd82a925f6267c4e389b312a94cf652a91c325ef214c97d526f9262277a909c1770d622c445898a2315362c6426f870719821cfc92f82db12aa263411181eb27ce279a0b6c10b0d62038c012816d16ca2c5c5578a3705921f3c1468b4724262c0c6cb8df914a21a1489d5213851a2c5c19c8079046a484c3a28e9716520a146dc92f713f5484e33c8d630cd23b061cd893113be442c1c4942f021905b608586b101c60a340b64da3a76a23c2562c7270ae213346a98ec0851b01f43478c350e8a4f8c9ab923282db042c3588025051a05b416487cf0f9209ac3c78a47150e2db45a08b4f163e1c1c6a78eaf158a27bc585858d068a086440a88a71e7e27b2562cb1f0e8a3a5c59882851b724bdc524416d851a042c0128da300f21ac43e4816d0d621d1419c80790f1e19449098931158a1ca47b7928110f2214c37f81df00312b1604c8ac4a42709ac21882b510de28020b6c6710cde3a548e9816d07b6005c93782b10ff622a431342b584520ad41794da38d62368c74bc235067201e403e839b12624a6c9ec910b27be0e2474b810c9b471ac43a2878f0ca20a146d18729056a0d5c7b792ed1072091c4788aa925e90a1611a83390ce23a54068816d002e49bc15887fb25d20a1423583209b4709ac52a8a01004600dc4e389b328790a36164810b0f9e00943e4826b0f1e19e4909828d13df291c5438b6d16822d3c585870709be353c2fb82190bca178c49d8f3f1b4627bc4a385ff102a03ac99e428d8cf20ce4358936711ae24c41f3828d0e4e15c447f9281277e129c0ef801a851b19e49b38339051a077c379942f26724e04428885300310a3619c867926ce24c446b83e70d621f2425384ab08760a3447893df08e623f441c8cc90a464ce4375861ea85f077c379926f2671442e1d3910aa703279c6cb8a04a42719443c7802504d61f2408582c906c24d3c11a83391ac6484c179872705624a049c0801aa69f291c5438abf16da2d045a78b1f0e0e137c6a785f7114a43cc0f681ef155223b42db8847079206c47c85213846a0ce435886511ac60bcc15a82b124264d3c33b856f002e4e060d193d92702505e58c8c6d16554f6649881df13bd4e069ec938116254f669ec8707223a30a426f90791f223f0c63c53d9962231b4591534f86b2510a909c9e701320274020804518da0a4c1cd91c282171ac407180250f92042c401881d26a63dac7578b649ed7200c46986791ed53abe5b68b4124262d3a376c1970dfd042e071810b004a1ac4008828b0dda2c0a448c56922f11bb65b28291247e464415b86ed0cf22ebc3388e9513f605bc9a746ed99ea235c59483e7283a1d2411489fa85171ac41454699833a01fa145c01105220a2c44889310d31042e07180250dda17b435891910f1e19443478c351d2a2ebc7b5816902de0b242a0934f140200dc4d98a05138e29240858eaf14a9042e347854106720adc008829112621044a0e828d0956079c08592329d5f1c1c5c38cf5101e3efc05b88ed036a1124757876ca3e323c48eec43b07c935ae1ae8d6b23e2005a8c8c7270ae24a040a8803497e701fc8ba819d07111bb600886b1004a1f24376923f16922cec5b684df05220adc19c8b9517e62ebc50082291ede507441c940711e12fce15b8b950cf217dc45091908ddb004435880250f921e3c376828b247e1c1c14886b104d6194415b8339172a2fcc8ee8baf10de1ca4114835b1ede083c41c93d5848e4c329a7c72902a200628eec2b7172a19e48ee4bf3a4fe2fcc24c51dda3ba0b241358a47150e2afc5a08b4f16622c2c6a784df17e608642fb83e7114a3cfc6d18d1519e6251c684933d809a161c29951dda3222c9467a8afea323358c5f9c2f30e9208441148d4f14110a2e00882910a8245d403f828b03ca))) (q (q (ReplayFast.packedGroup 6 0x2784596833d0522163c99c42858cf2157c1428dcf16d1157e9b288ee850b19e46fa88ef11e632b441d884708762adc53f8a3f167a2d2c46f881113c24c7459682851d0501ce03980e3004a1f24280c68f26b6406c692416d8ae22b140b4869b0ce901ce3e7810b01c600943e4878f0ca205b45218a8315762dac5b18b3f16ee2d346568073161207ee26f870717be13848528a51043234244a889c51e7e157c45383491276141c25f407396ee2d340398b4d0e0e1e3c3e48b3f09be1cec40186b903f621da039cb770f1e1f2459f8707195a137c5ef84e10e760b6c4018abb1506290c47788f31072211c21d80731f761404597416d8f9e042c07180250f9209ac3c7816d14e227bc8d487cf14e21c1c60b8a47150e2d045a78eaf163e2c2c6a782db1409305e3e78c17195a34445378aa7145e2c4c57f834507ea33046cb8c7111e63f547808989031205fc1b88219060134463838cad09be353c0158cc11a0a41e488e88f31022294ca198af8982f28ac5358aa316222cd457e8cc118e22944a224a71956628ec59d8b5f16922db458290a514a223bc479830913ee34244fa88490b6a16ac90649f79a4e228450849ef93de2d9447788f3107210ec5d08ed713f61c9c2b88a710ff2200415e93fb1ed527be3e787c904d61e3c38389f7148e2a1c55f8b41169e3abc58584df1a9e088410c89ef0b1a20544f689f11e7e4ae24fbc7070f9209ac3c78651051633046148cad11de23cc4fb8c17223a20e46888aa709322bfc59290a507fe33d42258fbf012206149684d118876305c660870709be353c682907905b6200c4f08a5315f60cf493f8931267232cc25385d7057a47b2529ca510432342479f88a714070d9c2fd49f7966a2bf45518a6b145633048528a511c1905b6085802502da27dc479843b14024eb24fbc16d0216038c0128a0313ee23cc21d8a0125e9280e479843b262a2806145829093ef27dc0b6810b004a1f243c7828b140601fc0bb8cad11de23cc423843b052228047ac8b1294031c1c26f8d4f005633046829079223a20447808a0094070b2465688ef11e6211c21d828514023c645928a67153e289c660943294032c4c5118a6315362784587428586720a124fbc16d021600943e48b1105163c644798b2308760a4619e839b12624a6c251428b8bba27da142c39b084224c4251416d804a150408580e3050a05b447788f3107210ec5d0902300f64c443938ed714010a1647788f3107210ec5d0902300f64c443938ed713f505b60858707012e23cc21d82912045042e07180250f921e3c0858b63167e2ddc0b68285169a280c5b8428596e22d8c5bb84df1d6105b60858b770d6200940b682851612344458e828b24b64e6c3a2866f0ad201fc0b1816714a64bdc4018df88517038c358828a9a232c245bb8abb1506290c3589353103a0ce48c88ec108222cbc5fa82d6850b05b435880250f92038c142925b0e8a19bc9d7856926550a1601286b102da0a14071828b903a0a32142c54126a505b60858b7701c62d8c5b580250f922cfc3c78b4d051605b458490a5163a0fd426f870711ae1a1439f8abb14861f3c54186511a2105b6358816d02160a2c358828510ef484c0088e831cb50a16085828b16ee009435881fb846a0ce403c8b1d03f61d1474b8b2f050a294c7b788391b710a2e0858b770d620a2c0b6923f23222c2401283391d821044597887719e92f062ff85f701da34b243bd1910cf22ebc5e08a531ede4bdc43b887902de1bfc0dd90b28517042c5a680250f922cfc0718b6316d6479414580248a8320742a04ec1856e1d2415a8a529cb70a4403f921927ce294a688c4df0e0e294410c8d091e7e27144538349172e141c25f85af0abd07ee33c8d6318da3b04597410b81c600943e4878f0ca2042c6fa81fb155e2d7c9968b3916c22d9469b8d3f14160c142d990910a0e26244c78d1108a242c440682cf11a907ee0fd810b01c6396a81ec417046a0d541c04e5b9bea396a7e1cb0707ea2c6a72dc0971a4931c64089026940717b435888051b9244fc41d8841156629ec9058b3a83f7042c071878f0ca207ec5578a7716be4e045b041fb81c6042c6fa80250f921e3c3288a0303f631c45238a87157e2db45b98b41169e2c7c7578d371a7e282c6a784df1a5220249a74c719bea09ac9f18c7106c24f8c6fa826b1cb630146998dcf05b23f0a72dd3e31bea2cf46a78d0504220b6c8af41fb8216038c6fa80250f9209ac3c781fb148e2a1c55f8b6d16e62d045a78eaf1a6e34fc5058d4f09be34a440493de83f74f8c0fd8c71a63a40f459e8b071a0a429463841fba7c60d841dc865103f61a1c72d903d900a44fc6828aa323262cea72dc4e10d623a0c5d78ab7147e2cf46a78d0505b625444c5822303d6396c5064a039bea0b24501903d148e2a1c55f8b6d16e62d045a78b1f1a9e137c6948d371a7e282c9a7c30503da16cc850939d1fa940f61648df504d61944a1e934f263a31c489f8df916362c4c5318a9b207a2c62a1ec2c90ca208d48afc3611bea09ac8af8fc327c72d245a58aa7145e464a7e1cfc3227e34145518b3b23262cf27e1c68709c220144688ab7147e2da459e8b1b1a1225447e18c2917be25844c5906504460d441e0515f9b9e358c99f8b3d16960e6c26f915ea7bf0c140f690a121224e767c793c89407) (ReplayFast.packedGroup 6 0x2bb28d4c2ef248a0e04069810c927310f449c5193863609a28c8d3bd16cd457e26f8b42a2230b9c17483869a5b005c69650cf838a42c600f8126991307fc3e28c889eb311445894c89916a18cc644861d07b63d62811d20516193f5659e883b16853eee9968b669edf2d2c41d8b509ed70b9c17684a69ed322a44824f598cde48f433b4f4788c2118c9a54be584761d7217bcb69165a29a45784191832201fa0d2c47d08fe0bdc0d28be49e031624a1a4ed796061c1c5824ec18a22490221acb9f05c610d2757c39b04560e22237c39b08dd3a5e1cd83829cbf118423191cc9cb729a45b54e4590ba11844854e0d8e364a026f7c6ff036e06349c54cd599aa2c4a6f2cb31163e29a457a4d499d164a026a1c85d211128d621d890a83ff009451a81fe9a5b006400d89fa946b24640124a298ee60e3445346d1a6622d92366c0a10146216c234890a83ff1af463b88b9146a07fc9c886d110ba18c451441ff8d9a07140e081ff0ced34969e6804b065107fe45c81ff253933c60f286fe999f4b0c46a4c17802e006c52a8a48978b22ac1c14a5593ce31b452a4bbf8242010a5c9c3e711ae4732529c919109e28d635e8db691f70f9c20a836d068a2c82448c1a703a921be18a820704d11fd64018bbe8d17192c1d0810303c6350a305c06b13ba1a2a15ac2bf041d0a2e4558e4511f5088e34885d90df105ce6f788e082db030407840258d720092071ccf50cf2182a012c223199e009204bc64523050096145802502da2c845bd822301c62d9c49893e90f9a05cc586834507ea1a3c5b78707012e4be20b9c93127d21a3c15a929b0846177437f81df02e6007c9d78a84856b4f6493781e50d1e2d9c5b78707012e2a140b9c17318690a2e15a802502da2dec111828b1b122c84586834507ea2d446798ade851700940718b6704460ad43fa8b7916de1c1c5a88b670f922d0c26f878f1a0a4cbc401828b1d2e4a6c03f81e524dd1fd649893f10f990ad6012816d16422dec33c82b51cbd1fc6125901f193a16d428647499e7e4bbc5cb42b5804a2d440b6822301c62d9c3c789310d223a0c94d833b0e921f248858b4300ae137c15a932e8e93088c498802501c62d9c5b787070f1e1f342ef828d03ce1bbc02a80970a8a10c62828d90851b18c4380416d804a2dec11180e316ce2dbc383878f02da2c3414687491d6e2dd499284310f922d0c5b390c716de1c1c5258ac30ca223542038d271f7e373a3a4cbaf1cb61d1493f8a3510362242218cb7b16ce1e3c75b8cf126490a3633c802516f6358c012828c82db00945bd822301c62d9c1aa840f086205b472d8eb71bca2d9c5b787070f1e1f341cd8bbf070105b65b787070f1e19e434d925b012e373c5ba816d1d160adc43783e28863088c2078361077200945bd847501c62d9c5b7870714962b0c3c78b510862396c75b8b7509c21cf46e78d3305b21a1c88b4431804a088c207828d81c619e45bd8749182d088e01280e316ce2dbc3838223051a10c43498b2107ce2de43f88b0d068a29d41b68af701ba025c9328611161a1e3c3e48b4316a22f1459083451516292c5618b75114e17c45c947f1a842088a218d15b04450a36146822286a3239444188e6851b24946a44223804a038c5b38b7916de2dec14683e71a662dd41a89347044610c446b88d50cf2200c3a2866f00224a948678611150a20e43fa87f106fe28d49ea820e90df19ac0b8911114690d465bd83e71a662dd41a8886f05e248fa437cb7b07ce34cc5ba8745175e28d497b816f0ce10d466ce8b7a851b00945bd8b3301c63494590904110063adc1118011051a21ba111c0e3004a2d9c5bd8b3316424104408880f07de2dbc3838b791516292c561865116a22a44684895112ea262c69687cd168609ac26f8d4f06a2294c111435180120d440f783c1078e10fc0ae4d2d96661f245348af69a4b038c0128b6f1c1a2dec59986510772396c75b8d2d170e2c341aa8d25110622148608eaf16a219c4337816f0b2a01fc1778387020e07a437f4eaf96f63adc46a818b166610045b3870714962b0c3c786851a1225844e28cf11d5d349607180251a5a2dec75b88d503162ccc2008b6f002234946968b7b07722d9c3838a4b15861e3c3288b510d0a34244b089c51d823abe5ba8b670e0e2bdc9818eae9d832d445bd8eb716ce1e3c678c7c919e22d0a757cb7b0d0a2dd475b8b670e0e4cbc26c85ef17f61cf40f882a70fbe1f8c41e855a9cb72ebc3a28a35057e0d6c1e883e3038205a474592f69c1b2dec59986791a5a31b43a48b209a5b2dec60bceb711a51d2634a8e831d16305c15b919110a2214c3a492c1146a05bc688c35b07c5305e15b91911ede1d2451a46ed910a1bb46504bd983923da2562c31707bd29c6208927f1d062e62500c33510a647a247fc2af07b90ad6741833d0d2a3a2c15a8a0124de140447f942f0089281674588531dbd27be93f845b094d27867a388a690ef00740864501873608d4149407392c242c2012c6b900e60092085c3e908f901ce349892517b100960858073004a4f6a0fdc1851cad0096039810b004a1f24071878f03f6038c280455f90221cf4142c2d911a907ee9fe855f1bea0a140fd8b3b16d22d244028cf083f737d432888ef11e632b441c883b108e10ec55b8a7f147e2cf45a581fb1a0a2c1c9ad88031022)) (q (ReplayFast.packedGroup 6 0x2c22a60c92522a952fe38c8e8ea97b06a40d38392a9430a9c3f1515f96a2457c5b34a53a9422d3235eca530d79338e40e8ce3112d52e64549457247d52be11d8758a7231eac8564c15959628b457c4bc9901620344a84a0d8036005c00c8a0c8d7b52e435e8919117231dc6db94af258e2f242e19391182a19dca5dc635212952e635e891918ee0c7c6db486b916e21ac48254b78e324baa0e1d35103853c2678480eea3af05bc8eb54b5905a2262a59c7190f4a1e0a734c1231cd152c62648caf0ead52be0e281c129163052963c017258d52b6427890ca7af246c9eb54ab86963b9aa54c2c50721081e1038262a94f1c9453c54a584721d7a170c2e10585528e26f85faa9432cfc26f8b629d83007c76051898e324622a4fcbd7293b08dc03f43eb87d6253a4fcc93b13f110de25184a924fe4a6c1788197086d526e200943ca93351f459d94978f3a2d7aa4acb4b168e34cc5a754938e1237caa38c7b728e1524609a8a8e8287129c0a184a2a917522c33b548f90aa1ebc3c353979faa4e5a929c06d24a5523611b8294a91716fc26391d6a91322a4484548796e61c245b254858a261332532c0550a8d1d163a2866f0ce215a40b18e8b14c941663209058a90711dc86d5481867208d414e547fa8ee2c2a118c71f04621d62a3ec7910f2e2ce2a3dc3a122e151e65b28b0b1c122bd2874c91b21d151de58f936b166115ae391856b003546b638c84f1235a22bc1ae93dea8eb2dc45b1880516ed4e5e5b29355272d51ce3ce879f15cd51c612f8786a8df0d548b4841705c20f8a9f5d01b0ffa1d2e80d874b100145469f58b18a1d31184874486390c645427ffc8b31ffd51b649088c2a8d722142638c8899db33b453c521588ca4852a34c09f01320d749d7546799ce0062a32c6e713dd518e2e285c90f054ebe9d783e4a8c30c4c1878784a8bf0c5418c8784a8bb2fb409e545b89be087c57354598dd6230aa2bc2b7103a1fea91acc052469515615983e2a8a732246498bc90f094f7e02280470f1115ae28e856aa58f006c00c9436a46b3dec59e4fd586862c0a544d2c715113afe289923499131e248e38782910b170c2df8782898b3f5459d413d8d72322445a86b90c661884447892b248e230c46393df07b61ee43e38e830cee3afc9f1813d0e02175c4428893099213144575451821a0f8a8f2c70f0fbd332e66591e516714a967398ca89ca324ac3e38e51254a015a8f2d1e516bd513e1778242a89b205c38d8150865b0cb44f7544b832a12aa862c71b056e43143ff544980ae0a72a23c3ff16195116019847ea45748ac9608fbd1fd647127b7cf6f1691510e51f8a7f156e2e6aa1eca3714ee2abc5cd5437808e010c313543596160d0c5858d6915b938f61d48e3c875b1f1c1d651ad8e3e46b2562cac507c51cae310861d0242144439591ad1d7150ce44f889506260cfa961c83b258550be4028b069feb0d6c7fa542181d604da658ca3b14f62acc595940719622c129f1c61d0c420f6c9f1541d99521d5a9fec3931ba648a28ebc67723ae19c29f4c2370ebd4f9e11b8758a7c7425433b53df8c3a0f6c33747cb8c6e1f2c46145038b3e140a9edc34f127546ee40191baa7b3176c44f4e2f905638ba9eac71b06aa08cc15a53d380f208ec5eb53afa1660b0a9d0c46712114e76a169198a73723cc477843b10722e829c5c44705ad4e062b882bf01314a7611c929c9ff31c6c7fc4bb9914e358c5dc535b92ca03ba9a9c931066a205c4298896a5031f1c9404e51875239449104cbd92561f142ef8cbca69f22c4230891510ba241a504c017003600645044fc592f63f129a3c43f26d5220e07685f88ddb220c37653458f46375a3bcc8bb0ef1490e2119242a44f1c9c913529f8bc24a7a7f1c06d1fc5473e45c91cea66324946048e19251d33964948a5919ca309a781c8411e054cbe1a593d29af349ec6bc4e51926239426b5c1711ad5450e05691429c5344fc7144a71926229c2376c06d0dd937660568dd8a1e700ac87941458a3e05128f4c45b274114fe1aa853e8da70d6c3694779a1121de2374c6e923d142f649690bca4ab01f492a524d84a24932921c07924854cae3c88c2880ef1e6c03b50af86aa42ba500c6e914014c963ca9436a63b01f4a0e4e5380fa394a983c35b26894b9601092e4a6071c3c9815235804248d28fac93123e9281603c8a048a030cdc280469f8e261a7a480c8311201336e1a28cda9fc70bc47f14da1916e36825c2c8bb17094bfe4549306a42b22dc90a4bfd91762ff2761c7291d853d8e1dc8f629c8b246c722505d8afe417290ec6c325fd485e051921ca2f7181c8bd514d916e453283dc71920f540de4949036a2c70d5490b41b7836e458a897c4c3225d01b6178806ca62b02ac0568482907f20fc12b8e229c1b205c70652598eae49643ac52f79bea229a46ec8dd17a210b21d6c3ad20054bd65b08d6715e14bbe4ba815c9913322461052c38e1e1e6c69c5173846645ca95cc59d0ead4a963269280a53b45cc14e8299066609a2940c3ad1199496e1198bd4a4b34dd49df91230ffd49164978f0b8c9a3c2a920c89f113a20744364e51867a0a6c14e820124b2090c25582ef1ca148f66e98af8a43322d45ff410d81a2063c08652138f2a30125dcc341114a2ee41c1520b8b42166444f51ed884606745e251e58f36) (ReplayFast.packedGroup 6 0xb6c04a40258082470c01291cd11e2185c8e2884718f223cc00d8019002e271c4d980370e5e279c1a5928b22323e42397c0412386006c00c8017138e26cc01b8025239a0b5c7e786170e5e28342a08041238600948e680b711e2471442388f30d6231e43978a0d0032006c00b8047138e26cc01b9089247e54dc30f8aad141218a435a8023232a383c16e89e48e5f1cbc505861723891cbe0208f84804b043c02091c311d6006c00c8017138e26cc01b8447174647145058a0d10324cc47e78343226a24cc6b08839108a1d943b3876b004a2ab484e9119145217a47754025924a1a4c01288e9112e0f9c3974d61a386006c00c80171b724c4a5d1c0412386111c30bc0190036005c0238f670f6237443c342df85be0a5a121c8390ff9010600d8019002e0104960921d117250da020c0190036005c121941f0c52008ca9b8a09021e4d2c02091c50f2e0cf413589c713662e8c0ff87bd155a27ec2f087071a0a137c4538bdf29ae0b6c2fb93c9069a19ec9e5424380824714498833d0036006400b86b10486185c4778e5511e6369c41c8a0d0876279c3748eed094e47341f3927f0dc7235c33c907284870cf400d8019002e090c69687bd1746008c36fc6291d71090e35c8aad11d624c4a9b8a090036006400b82430c6a18a437191370046137c2f093cf1f9e49bc6b08c008487006c00c80171d710106498833d0032006c00b8047008242247b387b125fa22ec76d8a89052e0e6c38c8243258e0bbc36f889eaa6f006400d8017008e010431892198bbe1f242a55103916e1c1400c801b002e011c7b391130f1228343d5870913f542e63d891029747006c00c801700823d9c14d829707360e9c1088fcf1b4a44da413cba3104d043e08790b91411043e00d8019002e043c45a9536821f006400d8017004630843d6813d155a33b44fd91c50f8e3ef408791c31822292448f8e070cf2456453489e6a02b4cc47e74ced8f7230825ffc67d2029043e00c801b002e24b408786bd11622ab46768bff1f9e3cbc1ba8023239a178433e8f431a0e44da676c10f0036006400b87b913f61f1450486bd155a22c41ba9537239a008c608c5e10cfa2eaa087cf670036006400b8041182224b40878fcf073e2fb490c87b9116a43bca9b922b22c633b290ccf670036006400b80411822043c90c8fce98231f1c608410fa172282400c801b002e54e40118fbd06c20104844910913f63eb489b83ab0c76043a85cc0190036005c0238041217154e645a801b0032005ca9b4c818c863202a9bc62d1d7142e632487c5217154d608281e3029154ce2ec8ea0aa63177c2a24edb9db622ec3c4552f8032006c00b80472112183476d9317283e182475c91c50d6213e445588b92582369c72a89e7141a54bc93f88ef11e620e421d94570f160f7aa97d2c1187a470aa96c8291a8154ae67087f8a627456c4f34f85888e470a0dbc8bb238a103c1ee88a90036005c41c883b141a06dc9898f84836f2e2c2078175036e01ec0c784a10ae645a477a88170ff14f8e2e2851527c554a66618d46aa4f067c35755258b2e167437f45498c72014c1d08123024215240234e179c2e0d2c58f404382460484a338042aa4722ec30d81c71911548607485f8aa3f0f9c70750ef916a35da782c8b30e3243bc782551d914a0db28abc8ab0212455a52cc42514b107a637c8701033207a2a8dc5c70a9554662ab883d0fb942761a188a712660e442f485e72139232e49788caa83701b40cf87272835545e036819f0e4e1d74a0dc59d0986506c03f551589e21844036875ca07b0e6c81e551395561af456140a78bc2383c46985f705ba061c2c58d09128601ac4b589bb13e6545405380ef06ca544ca6a88a6814f002c05f80a6aa2b17842fb858b09be1344409951301de02fc05e88a70faa4a7aa89c5f70b163dfca698b96aa23002c05e929f20de543e2d7855caa1b2c9c6368b1487d70fb41f5550b854a0f22a84cf4d109a487c3fc4a79887631d2067ca79019e33b2a83c247072154161388396aa071c8c26090f0aa03457c2fb54ff864a1202a7ec8b3185d48a61f183dd03823dc285ac83926dd3d8e85a8f6324513ade75b8b7aa9f72d4c5ad880516ad53e689585fb29ef2d0426f8b64a9eb111c59354f3966219f459254f19ec63b82a77d46119ad53b636186f8a9d741fc65780a12471474685991d107bd3b3e35c8ecea9d3234c46b858302fa49a2a72cead0d62320c08994e4a9cf2ccc58680b316f5539616293fca9c7071c91c54db8c5a536c96754e1888e24caa6fc67922cd51561ad9454a9b7536c83f54dd8a6e01fa83fc62d116a41fc64154db8c5a536c05081c7195e4a62a6dd239024e183400f86ab09f94ede3e3891f1e5d4b3e45a860f259e033c00f8c83276e188a413c8e5104e3862a6cc5070a122e0a640c92d19014aae36092aaa9af0d0c5ed441d91c6238420e8e18a9ab435438a8812a9a7428c1a3881329a31c5c4534885910a15d29d2c47d08fe0c949d245478a2613ac2a34cb78a0201fa2a4c021045645cc65b80190a2a1522198c25f06620a6a2e8c5170ba2151aa67d29b25be01faa66c34901be0dbaa65cc050432431c3848dcf1a663c041b18407114e254479b8fbe8b7b16f42e48700972302fc0c38b90a99317845ae54c78c42048c96354c587fe383aa61cb1d1bf2)))) (q (q (q (ReplayFast.packedGroup 6 0x947de879904a64b044e389b3006e23b40da901f08ee094469c84d511461c444a28395127627ac05d912b0d6d11de1298457258110ae01282530ec211dc215922a88ef094c96080251f7a043c9a587990036006400b89c7006e094422b845909aa2572215c2532582006c00c8017138e00dc47888f3141631e441c88470d6228344ae86b513ae52e496341b7821e4d2c0128fbd0f32094c960801b0032005c4e389b3006e094426a842b11460d0c1a5834f069a34e47e789e7108e501489b81b71276257422c8119072d06de00d8017003210ac1a589e706863f3c087934b004a3ef4128879904a64b0445187731a720d0402390890a0e28245fb862b036e507c21d8ca68857043c9a580251f7a1e6412992c104a21354215801b0032005c4e389b3006e229c5d49119072a1c1c389871108ae114469689e712ba24ec08b8477226e50147e744d5995a21142d9877488ef00947de82532582006c00b8019175211444f3843b04a20e540239089022e02ec89b836d198e18bc1f388ab2a5e507c1ef81931d9d10ae087934b004a3ef43cc88a108ee10ac25c8d2e88ef22940128fbd018e364a215c477115622a412992c1004a3ef42158a0d114a006c00c8017138e26cc01b84d511de32b44798839108e10ec88c8da712ba279c49d8e2d036e0a7c34f8fce89ab043c9a580251f7a094c96084b5914a22843cc8d3911da2ea223bc0190036005c36f442b84a64b040128fbd021e4d2c1dec7991ae1094e844801b0032005c35e8aad077a178412943bd8036006400b810f26960ef44fd87070856473445388eb004a3ef44d9803708ee484c7e087070f32094469c834f069a43ac64e85b5095e27e442544778036006400b810f26960ef44fd87070d7a2ab421591cd114e00947de8fd10f32271c4d98037042e11dc730802288ef19f489584e10bee136439c8b9111b110ae00d8019002e0ef44fd810f269600947de879908563f3c1a1821f1afa0dac40183e711c6244c8e18251226a11dc13c442b821e4d2c00d8019002e0ef44fd80251f7a1e64215880310322f74506821117f60d04487928f26a23282215c42b021e00947de8017003600641af91c314d2279c20d835521f232ac6c080dd0cf217e4011442b80320ef4012823f085635121dec4b50032006c00b83bd22b6292225ac6bd155a006c00b801913ce0ef452480251f7a398401185e114d20d2c8e188a712261c143878ce1141a207c601842724590ef60128fbd0032006c00b8e6100461af455685e1138e26cc01b867d2256383c46985f7030e0b742c5894f096a279c1288ee1077a4c2c94f85af0cc112d600c801b002e398401186bd155a383c89581870cfa234c16e89b3138e17842fb858b12aa27c4684897512a21cb401b83b91f9212c489e8bfb1025110e7be88a6835b1eac38c8788804b009496090890032006c00b81ad04a7319401141ad804a4b0400c801b002e1af455681ad0cfa292480a80412386009496086bd155a06b433f867b0bc2110c135801b0032005c4e389b3068644d489289511316094c1b785fb03da27641124253804a4b0435e8aad035a19fc00d8019002e26cc4e3867b088601048e18343224a253c4d1897f126609ac075889119a612020d6c01b002e00640d689e70696009496086bd155a010412985e10886271c4d98037114e17dc60b86610cbe1c1488184b51dc2153c2bf91c503f21c1c3878efb1a5a2834164881f245906b602091c304a6009496086bd155a1784135801b0032005c4d98037077213541a1834f069a17e406e85f70faa198432f89fb02f612c426f913d127a2e5c4bc896b128e056c077805103a206b409a44d58036135401292c10d7a2ab42f08019002e17e406e85f70faa27ec4ecc4df1ac11f5600d91631f9e08e487c8b93070d135602091c309aa33d48e644d5804a4b0435e8aad0bc2276401292c10d7a2ab400d8dbf141a243c42786bd103213544838ce11a8a0f2c92e44d5915254aa129c0190036005c3ea8a49004a4b04020825308d24a52129c0412386009496086bd155a17842fc80190036005c3ea8a4908860ee426a847f08fa06040d58253220e361480a4253804a4b0435e8aad0bc217dc221801b0032005c4e389b3006e29541298d0912a225d44ac8fc91cce12c489e4a55804a4b0435e8aad0bc2006c00c8017138e26cc2d78fc912f654dc4a184db141113561dc80190036005c3ea8a4909aa009496086bd155a17842fb87d50886006c00c801714aa136c6b0d537141113561f3802525820b244888e1911c9094e2f085f709aa15fc3328fc9017a06c44bc897712762e0489e8253072129562fc81870bee271c4d98037081a34241a191351efe229c0fc84b5172d1f5601292c10d7a2ab42f080412386006c00c8017138e26cc01b912b0bee2a4463688d311ae0b742c58d0912a225d44e28fc9096216bc89e855d0faa229a221c02525821af455680412386006c00c8017138e26cc01b843b1ac2473476d80230bc219f47078a9119ea295446985f707ce10047e7858b18ea3424221844502a6256483785af253d3b6e01292c11cc342246324d61804a4b045d1c43b2529209e413841c93b3471488188a68e5f006c00c80171f9e458c9d7817500f2106473046178cca160c46940258082470c2238024812b27642c68d090d12) (ReplayFast.packedGroup 6 0x163c54488bb1e991d2e3d8884d16f2225c6fe889d0bae177c5de801714f2205c40c8b7b103a3a2c401884d0e421d2c4008a891e9a22ac90d8b5d11aa234c1f386790cfa2d443088109031e2c341f1905294f31ec4426889d0bae225c4018e8b0bbe205c5b38819177a005c5a1881d1bfa1c845fb8a79172722ec3c24a7983b62dec123825d1f1a2e4c0228161166629e46828b51246203fc71c81a097ef21343d888970fde3a2c44e85d7100617342ef881716ce20645bd8bbd002e076c5a1879d103a37f4390802117260b04599816117ee091c53c873b099e305e28f84cc94f3228c5c388d507222c341f38a7897ef42e428284c1241a2d44918861101ba0424a734bbd8e4222ec8a94b93813e0b04556d27f08ba129a544d21b243d29565a18bab16cd2926326912694132d3433e8b5893ff216442b801693f72b841288d5a93f331ac2b786cb0cde064c3908d4893cf2e044a2894f13fe330442449d98e42420a4ebc10900fd271e314891918ca1b0c37e81b925ad26ce595879915c9266642a8f98927b246473549239892374a490c64b00a64862460c829182515262888548912308640048fe706d6061c77b4835926e3e3c25785fa904f0e8402987c3047251ec8b9929d19a222ac1ac84eb27bd084e36b86d50425207e01d803d1ab91f5645588c6861323bc18488f28ef30e9c62c441f883a20cc354841f11c91d3e38d881f0dbf23843ab850d8b3a313a25bc63328d9106e5938aeb1dc62d4a00dc9211e92206435386a91c321a4c47182e905c612dc00d841b116a143220dd331083624847a4869310321a9c35488e31c320ba417184b7109a214442992411182005c8fb8dc7006f06e401b401b92424cc441382c5116a248440c8f490d4e1aa434988e31c320ba417184b710a2214c426841b0a1a4904460801b0ffe15cc00f80211af1006e49088191e921a9c354869311c6386417482e3096e2144429850d002e0f9c73287270e52006c7768ff11b8e0774a0681b9244d1436490887928b112de3fe8b9f1136132c2eb8572883724847a48e191032238c1718693109e22c45de8d410ff61ff435387270ae50d7e2cf860885cb188431b84c883870e0c77a94508033247c00c4037916a1882012c0a30ae5008e304860d0b3e1e2a00cc01928ba008a00cc41b11c623942d0801906aa00740128f5700fe42bc0689254804b01e40ce910e8047106c47188e50b4200641aa912905ca1ab403f81c3033a080c887401b813a026c04c810e80330d5420d88e311ca300c419883503264d44119853e802f0d7c96086bd155a006400d8017008e084c8e28f67222622dc0128fbd291e215450494b3124627ec01b8a49121e12dc7e7928f251a19e47038022896f243c1a18bdb043e0dac01183e721cd00de087934b004a3ef47b3835f2582006400d8017008e084c8e2948f14121e8c45b8855296627ec8e088ad2226248c3c386bd155a28344e389b3006e1de46e78c05100a349c6998fcf0cf2062c33e8211043a085c75583e71a12254401184d3070e2e5c79b92e101ba229c89b80c525610d7e286810f26960d7c8e680251f7a12dc36f8a0d1b6634b43a78213238a1c6400c801b002e011c3d28a888ef31e3c3d2890313f51cbe342880b11a51b7e10991c50e421d3c42691c0896f084c8e284b70426471445d835f239a1de441c88ef0d6210ec36f8213238a213441c80170032006c1dc8213238a00947de8047138e26cc506872f21e21e3c3d287af13f628246998dcf180a1c24693818b043a445a397ca0d0426471400d8019002e1c643978dc913f51de600b8fcf0032006c21d91c30dbe103c8b183b906be473410991c5008e271c4d98f670f0e1e3c3a791c125ce1c14849872113f60f741618d331b9e0b240c58f01222d1d3e10988bb23891b7e00d8019002e279c2288213238a12de25b88f08aff0dbc1b5818705ba43621afc35f0426471447786b111764b1a1afc0170036006428691c306be084c8e28025008e3d9c41c87870f1e15fc3d787a5141227ec9bf84df18b6008a2bfc8390426471439080171ece006400d80472209143610991c5088e312c25bc83911e61ac43bc442b80964cea109c10f269600947de81b723861e6412992c10032006c00b8047138e26cc01b908904a2111c93983971a26228c1a78c3d09aa23c43b986b10366211c5c0861f126e141c3188a08836f10ac00c801b002e06dc524821313ce11de20a8dd48857006c00b8019021e4d2c0128fbd0f32094c4cc92c0842700947de82531fd64b020dbc253258200947de801b0032005c0db8feb13cd06de21580190036005c0db8023021e4d2c0128fbd0f32094c96089c7136600dc10988f111e631e4423825117520e5c25a88a3227a28a40d984af128a17dc4f5867d0d6d084e087934b04a64b040128fbd0f3211dc65688ef108e006c00c8017138e00dc22c8b8104a239545068839077210ac4e08971036e008c23a89b30afe1dcc13a84b7114a3e3c2f183950a1a0474025934504fa084c6ec44b7821e4d2c0128fbd0f32094c96080190036005c011827504a21dcc4778847195a011c4e389b3006e4224453913d0a0e12dc5048ee50e9e275a2bfc023136600dc38288a111461c4c3889457072a24ec05d912b0bf2275c33c940e88ef10ac00c801b002e06dc011810f2696)) (q (ReplayFast.packedGroup 6 0x305660a8b129d7b3e845814eb996ae2d546b88aea9c17118c25348c5832644cc106c3df041a0b0a36fd4c916a10a1e48f87b910523ae436f88a9118a2384471819f05d2125c03f859d0b32382c14394328dbf20a43dc891f0dbd143628688e09d7320a43dc891f113e3ae441487b9123e227c45488c30dd6238275ccce9189d0c3e18e830f112d3aae31b87b30a323ffc2e48870934f16bc153899f134e024435a905c9d3b242423180169d2b079c49884aa9c5f1eec71742ef8b420bbc7458ca9106d3a4e19a84610951296652c92431941399e578880515d93986278875c83c3168403681e09c73386421391f89c5b079c32587029a471a8c691453b874214ea706c4251a6937de0aa83c29bab18cc6f44dcb8a3e52da6e4c0210e3e496a6e3c4ef00fd1f063e08d4c9b6310946508831110e512c74e4d938e3e08f26bcc7191b6135ae19f88989ac30d5c1ac80989a8338646a040fd81fa02626a4c535263131863638c609a5f50b46894d2d89823c12688c71b102e3c321aec35d013133c631f8c1e99c304d409b80bb01e52f364288853002d22ce4598efc89af24dc26b894e93f30d541f148bf80da28e2430c34b06862c7c20c8b0a8de31fec2e187fe88e3218474942e586aa11c41728721179911c645a835501460af41ee831f08e20e1c7fa88af047e1bc4393807d1dbe51742b9447186aa2b1445a80d1021a18b47518ff51d710b961aa82e507020e0c77a83dd07c60704670801685cb27e445a835519e23bd415f8387115e1c9c04c93c701a20f7c238801703920b9404e4471916a028445f847099e322d41ee83e318d6070484a8017117f1b548e788bf0c41338645a80d1031e04340ba862d0d9648ea4fcc8b506aa37c4207839f1dea0e0c1ee833707c6116c00b80d1031e043484a81750c5a188c4fc93e299a73fb41ef4cc7a4f6247c3559158997722d42909463253131ae1f183dd038211c2232c46708ca005a630c6d7002d1f2e45a87ca83c30f7c0f0819300fd03fe07f8098975f2ebc04c4c598bc244ac2fb8a1101d203846e54c499982235446b932b10224a2260cc2bf1a212fce38d8e0d102e5134a2b87f90ff6005c9889381175e06746b54453908e114c4784bbd926233c216fc7111e3d06de2318461036d08a611482df25d92e4e2898a8989d2150a542d1e116ed236e391851f11174e8c3608871a62e548c9d147e7a4624ad23c0c7590eae08ec27c807e8e9704243a2c6a50c191bc6177823e8b2b518c644458fa596148400b840f08ba05ac63a446fa27e28da1bcc8ab07010cde22e83dc8583117400b429980fe0cdc885409d839237da04dc09d0342167c2d08a8501361c9474742838f62306204dc09d0342167c2ca80990e460a6204cc09901350a064be81d683430e6c768929b29b902761cd88ad11560d5c1ac87b127be068462d809d09e2167c86094cf020e0de4141409d8f6222ac1ac8357115a4f7c1cd833d013a16542d094850c22041c1bc9448813b316c3d881a11b760cf486088ab06b20d5c45693df07364a6ca67807f020e520402b8513290a1e0ca3588710501026e04e809b002d0a6696584cc850312ac0dd8436834306841bc83571156042408381010e420e6c9ef8283050201fc19b829d00ae144ca4287e70f050a0e2cf84e900fe015c65d428191561c8443185951d7a1334a42878100ae0a620d0c7210f620a044558863249e0682140c39b070611bc036859f0c210686237884d1d7904964268fcc808f2134390881b1132163c3fc40458f6221343a58045008e206c2ee8898808f1d2c492804516f61ec439088bb22a60a04401801512622ccc49287b113b2091c022872122a60974140880329e22c8440e8e8b109a1e0c141801708e23a5428e804702ca0d7409281a085072a2414181db04ba1c8440082c102c20682141c1630ce90a0642688990de21b942eb80170e8a1c84a8441a196f62d7446a8b8711a60f9c586867d034204245a8412596f6065c0c683df20822c82022c931124a222c1998339109a1c84140807f008a3a1c00b4045909a1c843d88b9306722134390828126222d7403f833306462ccc5bd825d1db21fe45908567008a05ac1ae88bb008a413c092862101b618a406e912b16a10a0619c8b3316f61ec4426872100f6236c0508bbd02c21fe45f9824705060a045448f4d22ee486c5868b5d225e0d0c1ff9135087645ac67a92f917ef19f45a84bf3951242e25dec323177a2cca46dc32316662dec46d8bbd9db22c8246dc333002e31845ae847100f62dec59987b1109a1c845d095090ff222ac90f856d21720114141828102ca45dc7af916b23a22c3491994c516a11d2e3d8884d0e960c8c19e833906662ccc53c807f11b6005c23885d7112a200c40c8b7b1db22c845de8bf30dfe171485c8b8705060a048bb8b0c97e72ccc0e681e324c250342418c75288d2ef600a8b7a91b71d2c19c884d0f6229e403f833d16660c8c39088db21721e144558a8903b61fe44018819111a2dec76c8b21002a1bfc46a83e70ca529e640d85dd1129236e3a5833d06660ce43d8884d0e420974141828111b6206470c87fb0ff222544748f8d0b1e49ea46dc323166621345bd8ed9164229e4401881b1d1622340ed8bbd161a236c33c904f0dfd2ef60ed84191d7a2fcc32986fe94f3213439087f9112a) (ReplayFast.packedGroup 6 0x32366198b19162e094464686b11f4a4a62646cb1904a230cc31688b5162e323408986231f4b141464e4c8d963230cc128862d116a3e944968c8d058a0e527d2cead1641381e6268e3d29c930ce58c813d162a381c5908fa5162e2c4c5658a231536298c8e6801921ea2c7c587867d11a62a44a1d880f129e4214756936f0d6a30ca8e6c5e1239a19f400c8b1ea39b341c57c4fa59c0e2c847d288b50c762c3c5118a9b14c600644958b1f188e4e2c57c4e07a39a381a8fccb130cfa4d9a703cb17027a2c545898019163e19f47038b10a0070eac3dc90029193191c464476991461da41ca4e63843244f48514daf9cc636ba8eac7c91c2936be9988b1b1222384494a86c30d7a2c546d782c523aa2c64632870f17b62c4a8f0c5b705fa25628e7c5e10cc2197ca88815b011e15728e6c9151c09337e31486fc80830cf42ef87c91cda227c40c88291062328466f8bbd03ca17245ec84a7063e01028e2cca31052309c7af88e9046e38628e1c79d1d51398e99882c50d7a2c5462d8ce516262c5c7318eed163547063439520a367037406d4d4b95221cbc6848d4b224223c28c1ccc126562e6a8b5c44911e1029e053912aa2c70d24072836ea27b228445289e0921331844844f93932a096226bcf930e7a1cec10c84d6a26f1c8c39293c6a25318ac912511383be1bfa822c09b2159041682286a3020a3eac41987e7046203ea881c6410c1a3eac07d432d8d4248c436d86dd0659001600294d4972300a45c850ef8042540a870c70f2a3138fe0b59468841f1afc71f417586ae083a080c6a329810266080809882cb059404c416b82d6026207bc0f7013103ee07d809881f303e404c417182e20262069c0d30131035e06b809881a3034404c40b98172026200fc01f02e9007600e8174824f007409350d995ea4d145a050b995a22b4c7078adca12753cc5935089839a1bea81ac5e12069420e1ae8be8a0bb50d45a74197832e063460c505381ba44aa3a8c75116f5413e59385e11649412e15e8320842722c410993a1021d40560cb8195070d083e119820e9ceb39d475180989fff4c3c5a4416782ce02627f8d17301fa0e0a6cfc6211b3e189a1aec35b06b93f3e31892aa9f9b228446985ef0e753ef604d93908deb016437a90ee9e530d0c38387951e513e2e128879520953e1604f8c6a992b191c46347b38f663e2c64a812182424aca37ac3a50c76460c37a8d8c9eb3147c4384f578392514a782cafb088e2c32755c5d50a9532567558c948f6b04f43da94fc9b6f19248934287915a0d5c1434db18a3e3a7a697c467002d331e1f18ac505850c6e18d82669843213c6ff491f897a2b6247ac63310cb22d435583af0dab24ac46346ab8f8e308225bc6d510b636da1bac86510ce005a1acc25d17f90a1e1ac92cb21e1006e2ab9278803323d435588f5050e006400d84b70f8e247c592837521de2d449ce8afe91eb23d400c4287803612dc3d68b4918b6006c25b87ad0d562d2200cc01b096e1eb448f8cc700324a345a44019998e247c9468cc70032006c6978287168e52ac5894cc7803634bc25b87ad1b623c146638b4915fe3c363838d649e0b006c25b87c50f5a0a1c78294db16913c161628db11a5e3b9a6d8c01b096e1f143d6828729b62d1a00dcd2f096e1eb4143801b1b62456c77682c525ed14f67dd853c9dfb2eac57e4db1896e006c3e38287123e36c2412cb5f104a2cea76ac6ef1c7124e63538c2680370dd425b87c70f8a006c143915b26623c1200dd331003520965828aef1f5a2b5a00dc287096e1f1c3d6801b22b6454200dc4b70f8e0a1c00d8b2915ca2bec26f90e0803722d414384b70f1e1f1c3d68efd1eae3c343588d2f123e006c5818fd515da2d9c8ad8633088e35c458b88c716c20fa449a83af1e920f0438286a9053e209443c8bcd03ba370200dc7071a5e006c49a8f1e803712dc3e3870709be22d43d68d2f050e247c1a18f5914362a4c57b86b3088e456c31983911daa231c1f4893900364bd42838559097d3d661a182511a2650227abcaeb16aa2d7459391b3160134be77e84b70f5a1f1c4528f5706ea1b7c7b38fa11a5e17841288f5911ea344c5934f599a5e178425b8efd1eae0dd43d687c7050e3b9400c8ef69a5f12dc3d68efd1eae3e841438f7d06ea1f1c48f8d2f164a3d647f78db1873e10946d888e29a5f1b7c4528d2e9eb33d5c25b87c70f5a3bf47d0942d0f8a3e147b3878f123e3d0c6eb8f589f432d542f08b489f0b2cdc2f08b349efb2d4c2f08b469ecf2bac2f08ae89eb32b442f08ad29eaf316c355cf570c8e12dc143891f116a43bc4638f0d0d62320c30e813b0c1a183c35590569eaf247c25b87c50f5a0a1c94694da9e833d645a84f0d896e1eb43e3828706ea3c345818aed16522d7c8d98b669e1b12dc3e387ad1e1a2c145958aef22b63b8c58c4f0d896e1f1c3d687c506ea3c347a08f5715ca0944a788b0f21c2331c99e4f57896e1f1c3d683750f8a0a1c61e9415198e457ca044f41896e1f1c5708afb14d23c7e8ad8af89e1b2bf45738b23167646cc5a14f0596722bf45888ae71dc62c8a77ec4b70f5a04f20b9d0e70d4605cc8224cc7923e331c8734ef796ba2bac58a8feb16a93b965a98aeb16022b4c25e8b449dbf028404f886c9db71c8ca3544b7916a12da06dc0db01313b3e6858c611e81))) (q (q (ReplayFast.packedGroup 6 0x4fec01a408b801e233c2ba8145002e022c75b86d72575022e2bc8575028a005c0d188cf29f61ec473387af261e1d84a04830911de369ca0f84bb26fe021404580630b6a3f4c42092fd147e2d84408920d12a24c44a02930b28220d0c44888d11e6e439225dc05b0d06235c0be86630cc212ec2d887d10aba29fc7ca45798aea051400b81a3119e53ec007878f0f62399c3d7930f28121ac495d8eb70d6624c40ef808f26fe490c341930b11ae0f9c0c18187094a0e749f1408f951a115c1a588f1283e210c047414590ae169446794fb001e1ebc9878575281224c49738eb7028a0c24479845926fe1a0c46b817d0cc6153c8b041458bae028446794fb0d6205148b085790b26451c37c400f919e15d4401843b001e3a3422e8eb713fe005c47986b10fb224c42eb814522c2226c2bc84930b261bfa3ecc8cf0aea003c7468eb708ba005c4ff843b11e61ac440180110c2b175c30a85bf2695023e5b0930f151a093417d82fd114a0d0c13e82110e724c2c025840f25fa0e74a02838927ee4c42007c43b0f62399c46785750ec2507c1a587d914fe2adc0078ee1049a023c93a8eb6811f2d84408843b2812233c35e846329f6005c2d2944307f237da007cb61102228fca0f843b119e50240d184730d7a53ec0ab808f06960f0c1e48ee1072623441fc81f5023606cc33186610976003a3ecc8cf283e0d2c21d9409246e3adc35e846329f6005c2d2937302ae0e4c1e183c9036623443ec8662a6e720145578a3714ee20341a58f211dc20934124933d1df60fe41e15237869610ec47584730346416c63c8a8d07f24cf22bac8cf0ec2502417a85750876116c2308eb718f2507c1a5911926fe016c1fc905b247515d646792370aea3ada91bc859127915d619a809f0146233c40188bb246e116492d88f3261624c49a086b10d6a17740a294fb253615d4253940f0dee1bcc0f29372a83f2c6c4028b16a81f0d5463a83dd115e0ae43918170a47729fc93a523791761ec419a82f5013e1ebc9878e672812200c49893410bba48dc9bf8177248601fc985842125ea129c1ce81cd0dce1bdc37992fd2476012c306813701d24c4291bc8032682177449888cf0f6223ac19a809f01461ebc9878e6718f2503c22888ed0d621acc0a294fb0aea48dc4f786f30cdd48de91b9190a81f24c419a8da711de3f4c42092fd1636079c4f75409901e202c5b053e3999a4bf29efc6c10d8a005a9dec1dd029d4ebe66c86f8a6db233ca7d91478c5218d498892fd0cfa17842fb84df275d3df6a3e94969e5b246c9b646cf8d9e1b2c00b4f1d912e318c4364de996be20145b4407580ea1eb430c40759bea01d409e8f7d21ea3f544534075919e01d475b863f2442399c5af892d16c23c7479740758c7e279403a92971bd21b0c44792cf29d6415c64ac6a11a3d2ae63c7914724d5279645e88cf28ea18ec5af8b6113ca0eac1d2935526163f541b6931f17f6037475b88b50d7a24547be8f2d0c1e18342ce90570d8618724f2c8cf28ea18ec5af8b6113ca04f47be8bfb116a2ae46268fd4814f19f40534ab9919e51d455c8eb7122a18ec45888c695732d7c46794751bea399c996931f0c9e332c69c49e5916a2ae44678c95122a24b498f8eb68c4b0cec9184147873a4a6c08181470949186e49889ff0c4a4f7a30cc80312624f8c29093df03be3de428c930f13ca186438085dd119e1bf409191d71d6e186c918833b112e2ab441c93bc93cb233c8eb8eb70a324c3c28f85211176188431a862913ca4bf28ebc4632575279698881a316c220345578a3714ee4ebc8eb8b17277a0d2c228905b1b4e16dc73e83f913c94f8e4018f791176189c5c293a3261e18d4314861a9ef324c436086c527bd186e97e88030c363de449881c70d824f7a7bcc80312623de442b86249ef322ec988880327be06e404e93e314ba0cf460084a726163f547bc53df93fe005c19a88968c37186c9ef53e38226233c0e292bb1d6e4ebc8eb8dd3162d4f7e97e909529164ebe9888b61101a2abc51b8a77119e53ec7be867d18b24e061a694d08b2b08ac141412191764c5c30e812302421652021c51f0a4222ec021537fa67a2d844089442a67b2034402943c8c2b24c42eb86150d7641ac2b0933ca69724c49a1906b267b01fc7418bbca633192c8a05313900a204455b918316d14c465a58805168d4c3e59e880516714c2ea178b02a5fb2b644028ad4a5eb24c494d84a509460794976c33b00fd4b9e630890aa5af0d2c8214e8d9236215422f8e8c837f4b5c0df801ca5af03540df801ea59718a4290861c9c17077c70552c7a4024b069938c60a56b0ce48fd52b3905a370a94fc59d09f90296656884501494a768428c48a513137c3ce88a10e7e341410f822104323cfc4a38d090b1a161c2ff853301d60132740c4051d02235293cc03303ad498657c925d858a0db292dc343223149564228c0ea4870d0c73bc4071cee235a920c6410c2548fe35a844b11e548ae0f389310ef13e8e3998fa2a44f24b477c52259d4e0262893c63f224d30ce5f68c32a3a707948e9521d925e3bca90dc5190d724e8a90ccba9114634e2619cced1865484e3198beb8f722faa8e6c71d013132363e38f2e98673234619891711621b0c63291cb25313e9645a8ef8991b2c5c5908c331632381c57187951919381e31688b51c0d) (ReplayFast.packedGroup 6 0x337c98842238c2a088ca3e836525fa4c3c191833d1cce012ca184223919e140435e94fb06ca4bf449884750c2a003c6fa8c8f2812200c2ef8ab90dae399c3ec83230676174c9888e0f0cfa17841118d07114e09441a5827d015249a23ecce45126215ac00b81df287e382a36bc931067a1aea280c9310c2a003c6fa88030a02399c9358575261e177c36b87799a7641aa36bc5010aea4c3c2ef800f24d6233c6fa8eb70c2a0294733836525fa24c445e88030ba64c4411186c90ef223bc25d86d68ef322f440181b50d6a23c436bd4fb107207fc44a46d3901a395450590a11a7d1b260078df50c2a4474647940926fe4c4c9818b608447174c98888cf02ee01fc074912b29f618c411145d3a46245522bac00f24d61854733836525fa22f4292804b0f9a15d419194308aeb003c6fa86151262200c69d88968a0324c430a8803067a15d40ef81e50ba61aec987947d0a011aee2ef91fa8a0310ec19e88cf1d6e0d9449888bd0c2a003c6fa8c8f1006149402b911d11e223cc5058839265a2adc8bf933903fe17742eb94fb00fe005c64986b508b614047e1929c8ba715d40f281df119e3adc1b289310c2a003c6fa8c8f2812174c2ee85df0bae01fc148930f00ae005c164930b1efa0bd488e80a50d762adc5b086c9080e496c98946c9801e37d44678eb70c2a029488e88bd191e1b4c0ff94fb18921b2450a46d3867a200c18791ab052d1b264678eb70c2a323c22c8c488d77201472a8a0b1a7e2abc0da90a11f22198e3418e7e8c2b003c6f445d3867a233c75b8931117a003ca0488032672227c41c81ff0f9223bca7d930f0d661ad4478936d0df219e446b83e709460e6c9858457080e4dfa2bac33d126215d42538c0107ce4c2c2bc8d990dfd15e61b292fd07ce0d0c67988cf1d6e323ca0485dd24fe507c2288fcb11ae36141b6905b05b6062494145758876233c75b836525fa24c445e800f1bea323c40188f311e231e441c932d22fe20140ff8a7f156e2da4a7d86b5253a42741f389df26150d9649881e706ca4c442ba8cff0af2416419d86790ba618546b1910a8c2b003c45e88030f9a235c44b8f1d07ce0c7c25345d386ca4c44498857520b2190490085d70cf215e419d8e45002e358c705457583ce24c445e800f1006174c630833508c21de42ba45d39006003c49881e70d620d949888641117a233c75b85d311de20e430a87030c3341ac91846158c8224c42ee85df0bae1f3402c889706760cd403f8017038e54d22e9c8cf1d6e24c40f386b11aea1de21b2c5d30d6204a440188cf0c2a53ec1b285df0c964b1c75b84bb8bc219f4a0488ef11e60c24837865f035e16c425d937e8c2b1ac449888bd001e200c46786bd03fe1afc35d8eb7002e0cd46a888968ba7079c0948931117a003c40188cf19fe0d9435e8eb703fe174c03e833b1e3a225c4f788391712507a2e9c12906ca3a0c31a86fc86cb4c3c467800f1bea323ca7d8e0f0cfa178489588a70bee061c05f836509be03bc5b08aaf12d22f222bcd23120b115d6993885d0bbe1f3444b456b8bae3cb20ded0f52615043e26f864f075617841d6805921fa03742fe408f91624d3c25b81bd021d003e467800f17da51d2007c00f119e023c75b8855116e500446786bd29f61584a0f933f0cfa426c7b993108ac32464257ce1d18c22412047c00f2802500c05b808e86170ca4240408f801e500ca048c79011e0204041937e811f003ca0194010fd6023a107d26d1f3104b645d92ca811f50240079401191e253c4e8830b12fe34245be8975187a1ac4a018c7911e2023c0468089151a210c18382fd114a0d2c1a7834d16c20e5c23e8481172e056c08988d103aa04b435b8e330cca4c3c258820d8f3a14ca047c00f280230f4358940318f21d84647940926fe00cc0d9911909020e5c1a7834d011e2e14987408f807a34244a7895f172e274412c830b0f4609c429884af0a65004642a8bb4801f233c0078011011e215475b81df126220e40d194091006233c5c488ef11e2507c3588457028a1bfc44f86790676235c9188e83262253ec89586b3030e4dfa0a2c1df126222042ee8aac811f00440d1809f001e233c3b08803126245fc44a88971cce177c30c85dd06764c3c402879d00fe29fc55b808b1d6e023c93a843b08a2507c93f8161041a0f82045c6c923ad0046401861b001f200c2ba808b002205143588561041e2d844088a3f156e0514467878f0f5e1ec4733930f01161af475b808f001e1d84a0481a324761144a0f8579261650441a18407043e4dfc850836f00c6483406e91452621083e0a286b1119e1e3c3d787b11cce022c35e8eb7011e003c45e9409100a15ac0d185d326fe21048c8893103be083c5388579094a048c1da45d3919e1af475b9243261615e4a0f845106960fe482d457982de2e2a2b5c1450d6215d40458803002215864ff8615002d0516467878f0f5e1ec4733857501161af475b808f10060044007940911de23cc6d38459283e05144068805108250f40bb92432616103c1aa8b8b07ba05bc77a80170ad605c439286d300fe174c2b09342828b233c04586bd1d6e1e3c3d88e670f5e15d4479845911de023c3b08a7f156e051400b85a519dd051604588cf0d7a3adc3d885751b4e507c4778839001e02840b78b8b28220f9c1ef9187115a22ac1ae878d098e)) (q (ReplayFast.packedGroup 6 0x4e22364c9170c6638046ea86c310ba216c43c80170e0206ec63b4615a162148a2d8c1df002d15d633e8c588a032b4c0758b44885f0f9c635428f90b634bc77741ff8e76234c26794de80eb233c0ed947503fe3adc007828f25fa27944028ab714fe01d4a008c8f088e10bc16b930a885f233c0ed9475051e4bf40de930f0f8a46921c6c8cf03b651d40de930f0f8a3cba147c129037a4c3c46781db28ea1f14007880303fe18dc49585df197a233444f8895051e546c43641ff919e076ca3a8915037a381498741db837a01d4a008615001e37d46479409119e061475b86bd29f607fc0ed8e6724d644741c6842f262219f42f08e0f18da17dc2fc88a705ba3424035897513ea26ec7e484b1172213940f8901f100a43ac2d8884a885f233c0c28eb7037a4c3c2ef89190c7a10bc33c94ec885f06f4987863d119e061475b891900ea492499f438da8120204041808526fd076e0de930f0c62233c0c28eb7037a4c3c3e489190bbe38546308803112a216c00b92b50ba64c4435e94fb0bc220e403a8615001e37d438081cd03b6077403f92fd0a0215342a180490a0a229c09a838d0eed07fe46781851d6e1af4a7d8075143a50020c2c075280222f40de930f0c2a003c6fa88cf030a1e3c0ff87c9014a53ec733923f143a1b220c2c1bd261e177c03a94010c2a003c6fa88030aea399c9358185014a1b24225803311e2120441c8992830b003c2ba926b119e06f498785df00ea500430a8df51006100c54888d7262219e434181850c7a53ec2418323113220e4477876d0d621414337842f0a8515d630a8075280201c40078df5191e50244af879116c22abc996880d141639546dc844b0aea34249bf90a112c216bc79a8c7e8aeb06f49878075280218544af879116c239542ef86b1119e100c54888d7262219e4341863d0df653ec61a85752819257e1358615001e37d4052895f0c2a01d4a008071191e50249bc80b70fd6253c9bf89a3061700cc185495f80ea500a465c511151115d60de930f00a615d403a930b155e29dca008c8f2715179e2e3886c8aeb041c1d09481255906f646588cf1d6e15d4292800f037a51d47be8075280218546fa8c8f223a257c040844b006623c416b88f31f764c2c35a94fb0bce4bf49c3931108fe137c46885f68bcf232c00788cf1d6e01d4a00895f089623c47dd88110c2a282c05b85e692bf185403a9401119e06f4a3a88cb1d6e01c4292800f1efa37d492a911d28124dfc02d840311ae1a0c7c89422919724644678525001e06f4a3a8f7d00ea500430a8df5281222e43619257120a384425b843b1072005c05b876d0ede068c284825726fd19262ce918c8aeb233c2ba86491d6e1af4a7d85e10c524c423e8c44b288915d646785750cf2192475b86bd29f6178498889c70c19192603a9401119e06f4a3a8525001e3df445286151bea5024a0192551a36446454680b70fd6510a2f3c6150a4a003c46781bd28ea3df46fa80752802495488e8c8f28122adc5b0894f23064cac4d1844b03a223cc69284808aeb2294292800f119e06f4a3a8f7d00ea500430a8df5191e235c201911d0aea53ec35e8eb71a36029488c931316c115d603a940111ae0ffc985933f06aa22942f093110aea01d4a0083ff26160f9c46781bd28ea14940078f7d0c2a430c08383a1070e399c1089483175115d60078df50c2a233c0de94750a4a3df403a9401267e323c97e85751d6e246492445758bd2179c4528d1b1a26029488f8ab7177506f62928575037a4c2c03a940107fe4bf45169311119633d20dec633116a31343e885250aea19244658075280250e40de48cb801e19e43eccd1f22ce53ac83f94e3111d1f4673388cf00ea500430a88a50fa21854733825100ea344ca0041bd919e18547338075280206f4a7d800f1bea50243ec8b611022232c1098eb7153a211c422923f2885232e49a8c328fb3003c73388cf00ea500430a8805263e1f4675b821314d230ca109c91509fe12dc1094649919e06f4a7d93110cfa18542f0857525fa5024733804b00ea50047cf8bab001e37d45b085251996488c69c93030a121f449bf865f036219922bac8b50c7615d498585799256311a2bac00f13ca01d4a0085750e7240ba2bac615001e27943c98df50e7e087c1d68e668a0301ec2ee859d1e2106f6007813c80eb233c1119475037a01d225dc8b5011f18b46bd4075919e088ca3a807526220e7c007813d29f6178433e8df5177101d6467822328ea01d40478eb680eb23ac98588cf044651d403a84bb021f232c7284075919e088ca3a80752622003c09e94fb0cfa193c087930e8977399c467822328ea01d4988800f125a200c97e80551f5a4c3c3e285df197a192485e88951dba21b21b2c8cf044651d400786b106ca4c4409e94fb0cfa01d485e90f5261e4c2c728810f1cce3eb497e4365919e088ca3a81bd8c2a01d431f92211cce3ca40de408f925a023a111c803044614042ef92c11006003c49885010bbe233c36b836500aa088c35888bd1d6e23bc41c9339112a41ac19a81ff29f612ec98892310c7a1c0c75a81e5002e01fc2e28ea08a034c3c2ba833d04461ac498788cf0d863adc479843b11de20e42ba893110064ce42ee86e70522129c2bc930a844724c440188cf0a021af472294fb044615ac00b81df1c160f9c46b8e0f0cf2) (ReplayFast.packedGroup 6 0xea45f182111c0e106c3d3871919a23bcc696cbd5004234b2703c3f5068a0db45f1836115023cec7f749dd86e222ce49788b28837106c5a3464f8f5a49121b8c17f06e2193c5a28b53164e400c8038ad28c9f0dc40bf8fc7164a44245a3441b945a2b541d5864f075a016473290fc86e30fd4467837114762d2453d8b551ffe3e8446c8805101e20440fe83f5068a37cc851870b0e623bec1808fa723fd0dc60bf83f5068a1c1c453904f08362d141b88f67102718cc9104371843e1e547a28370883717841fa83610c6648847f78dea82ff0d145c3844119ea200c9e88cb5053e204c396807513ba2e8c0bf8b49027a1c1c7338b4482ff0d1467a8b87100611049e8829f10261cb403a89dd1dc632d40bf858d1fae07f420d86511c0e286c7df441b99ea2e1c401844127a20a7c409872d00ea2e8c65a84751c0e1cb41a283610772106c73f91509c0f0ee470349dd88ea0fd41a285ed19e6383c4ee813d17471c845d149dd87ea233c20d83ad2171204e67a8441196a05fc5c3858d10060d147eb81fd119e302c5f18955042227c440987cf00ea3d7c4ee85ed027a282c7ff49dd970e0d142208fd719ea16340fe8cb502fe302c4aa89f110264f443eb806b13ba33d42208cb502fe2e1c2c68345114e196c3444e7f8e0e399e32d88a69cbb1ec48bf4e3386da037486441fd83fa2a9c1fa834506da037486486791b2d07f60fe8d96933b1cc483141fd8cfa544c6fc80830102016c1fa834508a20db49e88cb501ca17c40ae88a712f626740fe408787ea0d141b680dd19e642345408d1d1ffa3ebc4bf8a6f14ee021c01d803f026a38cc53584f703ae18f40714e338f4614ba259c4b31f05380e19a893103ce3a54254806d240d380603e80790d5d37de7e485fc9bd327bc00b4dd58f322bda216c42d236a0e1a6ccd37b1eaa19d25d6c16f1759358e7bf879f043e4294469913d1ac6380a6c3cd47180e071c09346538ca6072a6bac70d22b9358e452834721a617da697c94312a225ec49d84b11f9134960c18187026d323e07d860e98a300843948c8e8da7202c36945d98bb213d42a647bf8f7e314267fc35d115d33c675f8d6099df13c48414cbda2ce347c629c13b20fd12ee3168d8709764b3a218caf7248e2d0c49586df224e18fc5b7879b18a61bd445a84bb17d61d2c65e8431138d32f62ee8cbc98a72c3436f912716de33c43dc8b6715ee18fc79446df925618cc6298b5100322dec09e8b5d0cfa1b7c3199247116a2faca804cdf81f61832665c1df155932f63508f10991f1fec3ff85c30ae531de03e85a1286531be07c80da98b31c648564c4981320e0a61cc3ab119119263168d1f0c92183a61ac7230e4a02625f9c44b03a24b225dccb2b14f62acc51d940705ad2ed631988b5111e188c36290b0976308144574ba3909a1fea55ccab9158a19c433a85c1002d2ae60b78bb084b7028c12d93069513101481490a68ef748fc4ac912120e916161c2823b18de183c1c1855189e235821c2c385071222b4a8a8d60895f1c7c8e643af8e4a22ba008cae100222c142a88b0b075e3c145dc8ba8875f15445858ae1075e2c240088b0515f6161441c8a6915f2243c45c84ae8b0b1e641288d3911462e8c1c8455195c20ebc5848011160a1e641288ac915f62a5c50f8a5f14d22be42a88b010d7a2c347828a891ae213540389205016e322c1cb8839187a046435889e717e62c0a2a8cafb0aa21ac43618c3d1619154658485510232045c0898afb0f32094454b8a1f14be161405b839111460d343b98d390a0a16d430f877b0c522bfa3bdcc8b0cfa44ac7cb812b29fd161621d8f051172243441c8e23295a2c1a2a8c79904a20e5c1ca843b1e0a228c45c86c31cba34e2008cac915f62b8454b8a1f14be161455c8b0b00222c347829273251630f491f8c79016e322c358877b02260e4c1cb88a5069e09344a98b8112f6253c49b815b0d021544332477b91762a5c50f8a5f1c662bf42ba8c3915fd004657d858515722c2c0088af9233e426c707811318ca2bfa008c58515721b0c3bd811300211dee90a88bb10aa2ed400b85210c4d004658586c3242a1dec5838c35072e091c6248011002d312645d88690a421e3438c8b031b9e19f40968afe8ef7485445d885f0e421dec5da843b002e0e5c623c24708e130d621d885511761b0c4864b9198c24e8400b4ab98b0a2b849698b0d151222ec41c8ab916062bec58692731e0a1d8454b8a1f14be31e491f8b91060e257493a8f3720862ee68ad82c4972353c478f4ab9924a462420f824729e22be22c2c8bb075e2c245708afb16021af45868a8910723c145648ab917221c8445785851f322bf22c2c34110722a5c50f8a5f00961e8c6898e7d223e4afc12391050a0a147c298852f06ba16ac2c28af917020fac9d24b9196021af45868ae1152e297c5838843108218c457e804b17212ae65808ae10d7a2c345448f0515922ae490d8afc95732c0435e8b0d152e297c0258ab9160e210c4208b9191e64f347c84ab991761af45868761152e297c3e78721115e0d0473e911f24e90ebe1d786d5916a18cc36a4a8991d629c678288f093cb2b048d393ba938f18cc45a888f0c461b1491c90b109fa183a4c9d17505c9257e390939e922f066c1f048cd8d0625422cbc07f24621be42cb86089097109c6a04777863e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x37402e808500be020c02d80811412510c05680a9015620cca1e879f0e1209f409b8a8f020e2a9c63e8381073a2a7c9bc838b088e2f6ca894c7d87ce109498a8a9e90671c6406e80a9015604dc547810310661d743ac84cf0f1e1ea483c4c7b98f62afc8688387153e0f9c98a4c7b94120e1c1f388d510063d7c03a4c57888e544a605c07511a5282645d8a08970704dc5474a0994122e0c39080ad015221343c2824704f92f8e267907897072e0c5d1cbed15752e0e3d1812515452a0640b8ba2946b2a7c506c0ad0156111c24042e385c63862504c8bb0f1e02b4054827d048e1e3c39080a9015e21343d7878d1fbe2a8a4f8c4e90c1d27760838aa6919b1c6ca5748bf9ac2068236fc1df0de62f3499c46c7873a3a52166c56f059a054400b4689856e0f8a1d4c39b19710b36393872902e222b43fb856924fe0f8a10ac2150d061a044aa421591ae234c201880f12a906be31e8c7c82bb01fc9188c7a821f0ea436f40cb995220b49f04005805625544f88d09042a3cfc07288a7000a37b2043c0310196021c1fa834506da2f8c57b821507e22a04545802b03fa37e446b858d0312250c89d89db059a06bc34487151d8d021e018810f01962de4135815d010d196e267861288631b5c03683c78c7a45020aec3f51fca235a065c10f02ba2a0c5f1802b03fa0fd46fc88d705b616347f2845127a207bc065821f22761f5c0d7cbe3005637e41fa88d70b1a0b6c0fe8d09068a0b344538f3f1f7d032e6fc83f511ae16345f182db005607f44a8810f15060d1420d83c70196229a0aec3f511ae3f9421840cb97c637e416d83f511ae16340fe802b12aa267c4a8898b128625ec1a282251a660c04065815d011a06bc36344318862021e1a281fd17c600ac1fa88d71bf2163420d88a705b625544cf836d0be23efc466865b000e29bc043830088632f8c6fc82db07ea235c2c6802b03fa0d145408451196a0db47f2913b086217c445f48cd97c637e416d83f511ae163401581fd078e233242fc1e710be3a5245fc65b1f7d217e2eb8c63113a33dc45f44319bf20d1445384510fae4f421e3c3f511ae1a0c6fc858d03fa0d1421883c68d8f41949e843c78836229a1d5c91d116e217c1b842cd83fa0fd46fc88d70d060b345e440318d7a07f41fa83451bf2235c401858d075600c44068c0b17c60db47f28bc900d627cc1e386c713ba29cc7078a6e93bb0d141668b450be2039480988a68d8f20342c6800729a60b342f88b44878f37e440183ab00620f1c043cdf90bda20341fa8d3311ae19e42c681fd068a302c5f1836d1fca4be47df80dd1792133c790860d1316190416680070072295c0438224859b16340fe83f5068a0b3421888a6878f0fd446b86790d7a043c1a28e3314110eae1d589dd07ea235c6fc858d03fa0d144538c0b1fca2a2489c913b0fae4a1a1d5c9dd07ea235c6fc858d1006246435e81fd068a289c5338b27114e1c1450682cd165a1fec14f83ab146a0f021d5c34507ea24646fc880313ba28340fe88d70b1a289c53386bd164e229c1668b2d0756233c84986790d8e0f1a166c717101a0b32506c84f10aa2cb45fd8b2a93bb0fd446b867912321af4467834513ba424c593865b07861b0c3148c65087653b437e893d0bae06e46a149dd87ea235c6fc858d03fa0d144ee8d0d18160db47f282db0be23efc4a88a6f086127761fa88d70cf22464361862918ca1bf40dc9211219122ce48c87b90c5221cca7648b1968e19f45a947b9923237fa300c91910ba3184a44885b002e1d64300875c8f6b2a0c5218b8286e3241c482846118c100c635e81fd07ea0d14018837100ea2d5c53f8a3f16c22a0446c8be315e21a04341822112a210c497b87b10e8b022c30d43719232213c84b843b08c24f44630829f22de2412018c3f506e22464018846308c2005c630856b0bae216c19d8493112a1bfc38092310f761d147b4875c8e8b42ec9ba84c10b9500c648c88cf0d8639149eb890b10b62834018860129121d62300c91903be549435e887b10f2382c37f87010c02549a018c75d0ebe22a4018464f8f7a45fa166cf210fae0b32218c65b1e6e07bc66d43c7a25e4be21d5c7fd0ff20a7c4548d8307810b3677d83c6821f043c6768df900ea0b341fa88d70cf20eaa20dc2db257a26721d5c8b1122a4a5c427890708764f4414f93eb22cd043e166810f07530bfc21842cd859a043c1fa86c916ba383c5a842cd821e1af43da843082ff518c7ab410f821e05fc1fa8345059a0ea45948be306da084406e83aa8753043c0bf82cd05fe2a0457242ff92563232166c10f224e24ac31f81fd07ea0d149108fa517c60db410880dd20aa0b3454083ab16a60ea453b8e2708a20bfc9e843ab8c7e1ee45f588a90e8a2f5a1d4c2df1e422d7c6888b6885ff0db405e817b042a302c6f6893b0d02266c46c880b20ca0bfc1c842cd87ea0d141b68be3181607f45638a5b15de2bac713845101be0b7c9e882cd03de3bec5cb8681130e2364407822486e308446f5410f88360dc409e83a9021e2d1c3d38c56821f106c1b8813d06c21cb43d69245021e381a1d4c41b06e204f445983f5068a0ea41d58be306da381c10880eb15aa1e9c38c8cd1243a34b220dc37102fe2c9409e83f5068a29246798acc86e305fc46783712126365a1b8c37107ea0d14497864f13ba) (ReplayFast.packedGroup 6 0x3b6421d844715362b0c48c8e1d1211293e25786108fdf03045498a59151e1fbc54d8761015202ac5278a971b2a03045498a5903c2030454987c9126239b42ef8839151e02a4055813701d618c49559249154e2b0c46588ef0d62367a52cc33d14b1293e0608a93067a1f243f78a9b010a020c040805f00b60174675839b287a0a543c88211141f2f7440186d68fdf030454987ef157e1f2449880c115260cf404280830102017c02d805d010e2a5c1cd8c1b052a50f4108879117ba200c111917f1072213c5c48ac28fdf249c3f78c270852030454987c9067a32849ec47ef81822a4c55c8ac312261f2419e8c8517ce06dc25347c38f8608e41c088ad197e35820f0c1e10fde2a6c2288a0f0fde2a6c45d8a4f15462ae60608a931cde2e22527c08101060174042805b00be3cac45c8ac308a21e5c5c48ee10ed62ae2020c6d7008220bc61347ef94121fbc551843b26f22a7c22f8ac326f2293c54f47ef88764de454f845f1586116c22e801726f22a7c45580c1152602a404280830102017c02d80af00ba22ec7958797067a14c45058505156e2f3436085d72672172c40d8e8b0fde49fc85b8bbc94b30e9c8e44a09837a22e45618a0f1412293e0608a931cde23c2507d379153d282655180c115264de454f89dd1156030454980a9010a020c040805f0156016c057805d026e037445d88b91e562b0c3cb88f10a621dac1c88343152e103c74b49dda4562a3a419c16500fd06f60de81e191722b0a0dec447153e030454980850106020402f805b00ba20cc55f81bd07ce103c46a8a9710060d0c1b5821103c250f439b87390dae41e20f0c8a901822a4c3ac875d0f1e1f0c5f141bd888e2a7c49888ab07be111c54f81bd01822a4c05480ab067a48ac2518a8f073604dc54b8fed01d6432455341bd9156111c54f8833157e0304549867903c2234c19e86d7094e2a8c36f86f3037a1ef444f4833915624a420a841d03c22392106c0a9015e137c10645358b4236a447845338bba24c4749846318c2005c37f85a11e590d96498833d11e223bc21d8c0125ea128c0ef83e7179a23541b2838b8f7a328a109c107233a08d495640f38d623932060c0f315760204041805d010a016c02f80c11e561e6405680a928610816089949081e731f40798a9f125a0204041805d010a016c02f80c11e5602ac1028a97157a2a8c3cd9079099e3d0c25d8a8f20922a9a102c0f321ea2a7a079c08101060174042805b00be0304795931526f20fbc54d844704262b0a060c0c1152e03cc54f820515760064120420581822a5c0798a9f040a32d4120420581822a5c0798a9f040a09065c18abe840b0304135838b040a09043d288ad1e2e1d54492850c8483030454b838b00ba021402f808300b60204504944304d60902079c0c1152e0e2c02e808500be020c02d80811412510c13580f3157614cc120d43d1b662afc65a8205048114ce06080f315760e2c45588ad04d61e9429987a3154620cc1028f17047a1d5417390f10a6a24c444f483381822a5c1c58cb519a22afc275835d03fa2a6a299c7a501822a5c1c588ab04d614cc4148abf010e3e2454d821106ba43bc6684533975a3d7a079c0c118f62a5a060cba307160d5454d80ad015603044198a9e818303041ce826b0a6603cc55f45338a660304504838b06820174042805f0106016c04094431f1208445078f5f287a4cf460587090e7634cc45383e70bde27741c44a0f810a020c040805f00b6017440188d507ce0e240838103154e32a4a1e87091f9a229a079c425124e296447140c181e6030455f8fe107160d5454d80ad015620ce21e848081832fb40608a8e8f4f13a430440f397da2a3c504838b06820174042805f0106016c040944304d6030455f928d18124a3c5538ba51556178482182870f4a2aba060cabb0a660e2c6b084ad14120d841a0805d010a017c041805b0102510c1358a4f015a02a45078f8904fa07b414387a50f5e50f45518709114e20cc060933d1a0a3bfc079428791560a1a299c38b04d61e3c3d18cf115450e2e29987a715760e2c108805d00be0204041808500b63234a1e47a780ba017c0408083010a016c299943d071608447c487a11b6e2a8a299c53315761e9ca7e4c5797062a7a299c53315461e8c1c58bad84223e22299c8bb04d60e2c28c87a90e323aec3c4885923090e2e02e808500be020c02d80811412510c1c58a9718ae2aec66d8abf1b6614cc5574ab9815202bc298453398ae2aec1c58a9719b62afc38c87a517ae3d7c66888030a661e8c55184f7154e07f454d88d511a60f9c33c867d155605a455c4533899e200c38c8a0907162a5c66d8abf015a02a413e82470a662a8c27b9263154e07f454d88d3170e235433c8a9f07ce19f45558bad02d24c1c6cc4533815202bc2994cdb87162a5c62b8abb196b0174042805f0106016c0408f4b287a087c646c79f1f11315e62b8c7d80322afa62bc38b152e02a40558b83153e1eb44968f0b1e5e315a63dc7ad015202ac922912718af2a3ca108aa697070ffc98a438b87162e8a419c0a9015604da1c5c05d00be0204041808500b62e0ca1e8a0907162afc63d94431a660f9c1c080dd015202ac4198137153e2a3c9bc8107154e44ac62b4b8398f6037405480ab0e321e945eb813702062a3a419c0a901560e745c1438b98f6)) (q (ReplayFast.packedGroup 6 0x17402f80810106021402d818f288602b469b8ab30f62097c5068a9f067a07f401a839111e20d0c41c8a97081e02aa01ac18f03fa06f40608a93031e02b45068a9f067a07f401a8abf124e105464284a6806b02bc0608a93048e017402f80810106021402d81ad287a063ca2180ad1a6e2acc12e825f141a2a7c0fe8c0503b6373c054883910ae27fc4778bcb1c7e1ac42a78655006a2aaa054c05d00be0204041808500b606b4a1e8dcf0cf2030454987b1015e097412f80a9155636c43678bae815724c4253889d03be2ada054c05d00be0204041808500b606b4a1e8d3301822a4c3d880a90156465455386dd041a026c5478a9706d204da056c18f03fa2b0c1668a9f26f210ec104885501590826057931507ce0824437826907ba22ac1aa8d0b04810b36561805d00be0204041808500b606b4a1e80af048e246c746845f1e564c3441c8a09120d07f602e805f0102020c042805b035a50f4a218709015e091c54d834b1e1e0e544538ac32a26044c2f08c65154d063e02e805f0102020c042805b035a50f4057824703fa3cac98688390ca62a7c0c78a9b1e1e3b84561843b123639aa0c7c653153e017402f80810106021402d81ad287a02bc12381fd1e564c3441c886f01822a4c166843b23260e44761834308262a5c4fc818f1d5d0b363298a9f08ee2afc02e805f0102020c042805b035a50f4057824703fa3cac9868839174209a404f80a30ca62a7c43787ef07ce49fc20788d710362a5c33c87fd059a0d0c8978aab25f2383c55347ef80ba017c0408083010a016c0d6943d015e091c0fe8f2b261a20e4383886f07c20f7465988ad06820d74401881b1d16207440088a709861e2c8998fcd0c222a9a329c05d00be0204041808500b606b4a1e80af048e07f4795930d107221bc710931526f22a6c1f3843b07ba32cc1aa88190483090454b41fd909a22ec0fe8a9f141a02b456141fd815e091c0fe8a9b1e1e3b84561843b123631720fec0c115261ec419e80471e9a213439080af04ba097ca2b927f00fe36c495b835d02ca11740ec91f30ca502b605780c11526097c12380ad015622dc0fe843b09023b8454f845f153507f605792d5121906b60608a93015a07f455387ef153e06b4414882b19522afc98a8ed907fe2a6c54b8239021245a20d6c7ef153e030454987bd015e02b40558a35158606b421d8480946b1fbc51a41ad92320c3c9738c6110aa52240d682688fdf07f455380c115261ef4057833d1262328c10287ef15862abc2b5917f061e471c42a846304d208043004aaf8fde2b0c0fe8aa7105a48c445947ef83fa2a9c0608a930f7a24c419e8ca3040a2afc0578247041a200c65481e511aa0f9c93784a7152e10ec89a452b91aa33ec478420d92620304549833d015e091c8bf8c63113e471c0a28f0f153508164148c271a4507f60608a930f7a02bc12380a90156078454f833d1262328c0fe8f0f153633ac93f8a972216508454741fd81822a4c3de81e1153e24c419e8ca32a26339455f912b1c1e03741f3934922162a5c0758a8e83c302bc1238e2126f2283454d843b037a2ae456141ad84021d62082c5d719ee1be2057c0c1152608143d8820d035a2a3c31a8b83040a030454988db015e2abc38c8105208a2afc54b81fd273e2a6a057c205035a2a3c31a81210a0a236c10687ef1546078405480af0f3a14b42678abd0f0a14ac60e8abe957b1c94647452b8fde2a8c3ce80c115262e0c0d68a8f074e081404280830102017c02d805d109a510c6028211050508360d68a8f040a1fbc55181e101822a4c553820d155e4b6438c88391b421b744788ac2835b08143f78aa303c2030454980a9015602bc0d687ef15462e0c10281e1015202ac0578629026e04d406e811318ca188c55e86211586141429086c508a214ac00b8a9b099e0cb43094b83953e2e0c5478b91015202ac09a8a0d022631945614b918fde2a8c54f8b83151e08140f080c1152602a405580af035b2a9c1068aaf035a04dc28280eb0a564b8c54b4b8383c21b749bc4abd98ca18846538ac2956f175c00b49dd8d4241ca36ec43b01822a4c9158a9f088e10f45618ab9153508163f78aa30102020c02e808500b6017c795879703c227741028ac315722a6c55b843b087a1b7454f4ab783c208145618ab915360d2c36187ef15461e5c05780a90a6214146c78392840b1fbc551879701822a4c04280830102017c02d805d141a2a7c49886dd0876282c55b8ca711e220e48bf8817040a50f236ec7ef20f2133c55180af015214c428281e101822a4c055922b067a24c45478057026e0a5c14d80dd04220e6c54b8d8501d60f9c55384a70c52187436e861293bb0204041805d010a016c02f8f2b0fde2a8c3cb80af015214c428281e101822a4c05587bd287a08341028aa70d621b0c3148ac30c46044c61e88f3026a2a7c21d89dc820b190408242058fde2a8c0f080a9015602bc3ce820d0a622a9c282861d0c5e081431347ef83c2030454987ef15662ff495785190e421c9439189ff10aa02748f98ac31c7e189c87f8a9a92131f242ef8e1518c239b436b833d10b6005c0ef8e0b00da1bfa3f7c7ef03c22a7c4848a0d1585242654f80c115261f242ef8909157e24947678e15157211a463081bb0c62370255cc9190ac3158470e885b1721242605680ab0902) (ReplayFast.packedGroup 6 0x374c54691190b6e3bac04880c70186267c4538e2707920b3c7d440898c8a022209bc021245902260449320807f192c0f3803f228102266b0810713e100fe2ef92011c064f7a01ec8bb21e100e60f39318800f001c250803f14b60904541803d007229dc3cf827d0646022400382cd150e08345338241150606f453d82230f5e213471a4089807e296c1cc8a5f000e0b34543818f0112295c00a8096811300fc52d8a77007200f41208a830f3e09ec108818f0732297c003863d041a299c0de8a7b0252015428c8c071a8e54cc362929b2472321c1c3403f800e063c31e820d14ce06f453d833d1262177c73689ff03be10c401dcbd90e01001e01a8241150629ac0de8a7b007e0834533818f103e297c04d8a5b0f46200c1668a87011200f401c80070076281c13d827d05a60cac4d1896d044e0e544518d27129e234c0c588d4807f083453381371262063c0de8a7b117618a401f81df0d8a1bf44ee86210c3a48c43528123038a147c19d84a709fa47cc94d91a70c1d00fe296803f002d14b60c781bd14f604b6360812c807f06f453d8a6b026e0834533861b0f62296c0c7862904822a0c53b879d007200fc9a085cd0bba166c36c8609099e14b22cdc18f0c5206f453d88bb04822a0c53b879d059a2a1c01e8039007e187482b86090cf2234c13d87390a5913d6722801683b735847f84137837a29ec3d28f5f042229ac0de8a7b03b6296c62c81368943063c0de8a7b08ef1c643d49128873329dc1208a830f3e4132166c20d14ce316c0c7420d837a29ec01e803b072e426c2238a63015a2a2a0edc241150600f401c87a304f5063e1cc8a8b03b6299c01e803b031d076e1068a7703b6296c53781bd14f60b345358b851cda1b144ff442d867a1ec48e242cd84822a0c01c803f0599083601d8399151600f48f78a6303b6296c675813683b7090454183991516083453381db0f3e29dc3d18a6b037a29ec6ef8fe887471464318854a841b076c3c7824115061e8c535879f14ee09ac53783a314ae06f453d87191c5e00e401d8133041a22ec28c8fe901ba297c3c4885919e246149b843a3837a29ec13581db0f1e090454187a314d61e7c53b81370e3233c471793d32541076e01c803d04f60e64545803b23de35741ca839714be0d04223821114c6299c207803900760e1c84c81da873329bc1208a83037a29ec01e803900761af453985e10746296c40f8a5f073210b453587a304f608442fb85f9072a133c26f80dd06820d2c53b8a630e321d7487c838710063774543442d837a29ec2168a770e322662216ca6f04822a0c1d18a5b103e297c1cc86bd14e6178401e803900761e7c13d82110bee17e41ca873901ba0d2c53190f911a62a1a1d1c137037a29ec1d186c31709108e28c863902410e8e53783990d7a29cc2f08a6b074617da1ccc6bd14e606f453d86790cfa2a1c3618911252a23844358c9b0732005c2cd81bb0dfd0e8e0de8a7b099e137c6dd8a76859b1e747cd4241837a2fb453d420d81d63f6a0dec241037a08341668a770f261e5453587cb14b50b3612081bd041a1e3c7978a6f116a00e401d87bf118629ac31d879b14ae296c3e0906114bd090654182411516495c01e803b08760e5a120c241059a296a120c03f007a356c53b876100760e5c6ae84470482297a166c799037a00f401c803f04fa31fc64e8775064629fc53b8839102e225c44d87bb14d6173429842418282299a0dec1bd041908263ad875f115a1c7c38e8ca901fa0e1a0a0c23907360cf43de9173053a0a540fe93090f86464c02b8141094107f61cd87bd04720cf414e91732536108c4158bd70ebe1c7497484f501f2015a0dec1fd103e297c0de8a830f1e1e5c3cc879114d6296c53b823907361f0c94d882b17a107f640f8a5f037a2a0c01e803f03fa2a1c6ad8a77041a1e3c3cb879914d6296c4608829047222b47d9875f11ba29bc26784f511ce19e421641fd837a2a0c01e803f1ab629dc0fe8a6f14ce00f401d820d0412063c545420d807a00ec925911c84131af4539867d0bc206f4541881f14be1e3c3cc8a5b047217dc8dd88d283fb06f45418a67103e297c01e803b007e356c53b839721360e542238a6311462a2c3b988b927ea1e5c2578a6b03c318ac80241db81ba04cc52b41bd837a24544968a67151600eca7041bd99da29dc45a803d007e297c64e87930f2a29ac52d8637184506b65cf82bf0869063e2238396826f207c52f40c18e3e1c7464740af869a4f6a054c4b1136e263c27288050ab902165b68fff282d020e15f82b702d605842b3807e810300645ac405f8eb613045ea405d8d0a3ba2013c035004e252c028405b806a009c01c8b9a806b00d455d8c7d01822a4c01a8abb00ba0e8c54b805b18ad017602e803512562aea02ec0351576030454986331da5016e01a8abb0182204c549403580ba017c0408083010a016c0d6943d006a1e44559879d1546030454980a9157e078454f833d1262242473686d7158620e44ff880303be14aa056c8b7157102a68ad805d00be0204041808500b606b4a1e8035124a0304549879d1546010454f80af048e388454d4035815e0304549824700ba017c0408083010a016c0c79443015a34dc559825d04be283454f81fd006a10ec1c8839711e60d0c08986b1152e22ec2c78626806b030454980af048e))) (q (q (ReplayFast.packedGroup 6 0x12f45854315862a1ece32187c5183d0c563168c1f0f8e33b45a08315224e1f6435089c70a0a2db45b2870724462bd225dc62d116a24b425d8be311851bd64cc873e874b01ac4ea431598fa22d491383a5062a1ecc3e286f48f672cc457a8b6d04a21b245bd919916150e963d6831595ea191c6768b650d9222d461c88c916621d441d28b0b27520d0c8d88b6d0f662d043d08d7f1dc61c1458f8cff19763d62103c315040d0d5e2828c9e81270d5c0494c2390564ae24f5c9890f9503b607280ed1545221e4438f9292d72de45a18b6f15be2bdc12893448a37146c71b491589ee03046e1418d8292063406d451784d221bc42987fa864b1b744d442738a2e3aaa071c3ff06e6429c06e873f099e038a138c32516ba112c019827111e623c4240847f11a206cc41c83970726091c139825104da228c5aa873d117646245a942718896322c5198a9105ae23cc0d98033122a1dcc4b582710c7526161078b5484e312049398397072624dc138834f0bf204d407749158d0a234c2c58d6c864b0a3c5ac8a9116ba28cc48a86b10d6e28344f589e3064a01c4224898513822d5464588f1090201ac41c81d50d0a083c4698b370b0e1e8c8004915987a2d7245eca87090114d62008ab511a906b639481ac851f1b2404041c3922a22d41dc8e1d18c20a3a040cbed01023bdc29a83e703862c040408aeb19da340c5a9453583862c046118b5b021e02045758ced16a6321c29a88031afa2d543d69127248a3b9236ac9d916a914d60878c2316b6070c5808c87190a14d436a845b057a32ca29ac10f18462d6c0e18b01190e24ac6428bcd109a11740ef8b55094e0c8c29a46d58386043c6118b5b1602321c495839f064614d45aa9127117914d60e18b0101022bac6468ced16a6087c86d439fa672175c2ee8ccb002d0cfe03e833b056e31449b041c3990a33b404086d5074a0b9408786d519da0204642808f29ea0e945a98aeb082e10648ba892b17da3a2c2ee8b550c663c4454e85350b2620e419f82bd0ff9023e1aa88b5073e103c6f893ed011e070a642cb57021e32145f68b54993735c45aa4c8d81022bac6768b530f421e5459b8db716a9321e5938a3329ea0b5a642c08115d633b48ed8b52917b24b40408ced0f5a3c2c7724081917a0204364810f16b622d451987c71256353458086332442297c5934c7d8f8e392a63dccf5160131661238839231113fe5f48b56851f22d461984ff051e241262bc7ef156d308e45e8080983b0d5484f411f83ba047c0a44c1b950e18ea604cc271a692ff67cc8d47180e1ebc42b952297cf20bc474401b85460a8400d4be580d626ea5f1c59d20ae271a4e2c9c50c750ebe1ab83ae97b30e8496f48ff8132183206cc0d911fd2f2608383a104720e125cdc4f917352f0645a863f17d52eee03c94b505ce2f5a5d7c9690d9d2eb608484af17ca01fa5d2c7bb1f65071e0e38c8697472bf46fc8b10973f1c7438f80f8973720ac3af4b97843610146c24b91949628ec41d8a3e971f08ac1d44b83a2ea2b125c0c589157d2b0e16c8abf8316239a29ec53d16bd04fe09f813b0c1d2af65bc8b67261a2dba55dc2cd114d2ade406880b0c750c5e00b8c93062e05d2559cbbf0c412abe64289de955722ac618823919524d4480a86fe954f204c3e1427d9ce22d2213dc27b04fa0b4c52b4a6f8cc2197c6d38a6e95471fbc31d4a9f80322d02458c4df17be1cec16d8a668da31f0431d421591621b42057d16d18d5001e00380ae806b00d410a4005800e00d400247b5806a1ed220dc03508352a6e01a913a952f001c01a8d629527001c01a8d2e951f001c01a9288814f001c01a80a68da700d43694a8b800e00d47c0477b800e00d43bd401b806a001c00d44d7806a001c26b4a87806a001c8f04a83806a001c8c14a7f800e00d46a549a7800e00d44d34835800e20d21f5c03507d5224601a889094f700d40038dec94ef001c01a94d893cf001c01a89e68aeb001c01a857494e7001c01a90d2812b00d404a4a6f806a53a2535c035000e532a2bfc0350afd10ae00380350855299e01a93ca94cb00d45e44a63806a3cca52fc035000e4e2a3a4c0070e91182e01a860a94b700d488b4a57800e376251ac00721e5283601a80071f21282601a80072675281e01a8007178127c601a932e93af00d40039274936f001c01a8efa85af00d400382d69333001c86a498f800e00d4890495d806a49a24acc03524cd2556003803521c9103601a840c92a700d4003925092a3001c79b494f800e450a4a5c007006a42fa4a2c007006a2e3a4a1c0352121250601a90a09277001c7c74937800e3cfa486c0351ff9241e01a80071e05239e01a8fbe91bb001c01a8f969183001c01a8eea910f001c4a0486b800e24da40fc007006a3c4a409c00712751fbe0038b968f97001c01a8b808f87001c01a895c8f8300d400389588f7f001c01a89448f13001c01a89528123001c01a80908ee700d44a146dd806a2552035c03500d51b3e01a89508ca700d44a7463b806a342231bc0351775166e20783368a5b51cc7938aec801f003c46944f5980a2d945a7948729ee1cfa25bc64b14c912864438320886348c44eb9232873348c486442cd86962c72120d3b916dd088e1ce803e841b116c1f041bf923612dc27a41bd837e188a0c7c035000e0d2c5c48da708a2) (ReplayFast.packedGroup 6 0x11f4009826d017604ac155469f8c521b0c632835ba39636f2155c11d0652265c4b942818e26204a0f9cb5506863a045ae8343151a496c5938a510bda28cc34f825503e61f2c67d8f7f11b907ce593869f050228cc1478b5916ba0aac5758343151a496c0528c7911420d6c21d81f324562b4a140c255048e28cc1478b5916ba0aac575925b06862c9c52885ed0f2e1d943b18b3711e2229c52c838f126e1404569828102611a7e519828f16b22d741558aeb06862a3492d8a511aba1a7c656884509aa16cc986879718fe2d4c59b893116ae0cf440b86ba8d3f17b43e087cb0f1218ec67d897311a63dfc2c58de302390aae1a18a8d24b6294404385ed0f322e5c1288d7109aa1f2c4c48cfb05563dfc34f88dc89ff1a1463d868518da2c541aa847509fe2d7453e88d30e5e2d4c401858b16ae17dc38d8c13114a2baca5f8b5529ea2ea227fc68511d622e41aa88d3101e202c27f8d4a8e6713643998007114d352e5a986bd16cd26be3b98a9b135e234c20540ef8bf64f24077435b871e2a2a0f9c34301d636942fc813304de07ca15ac35b056909961328b4e9a8727fc8c44d35a8be0b0a447c39b111d08b611687ab23c513ce304860d09e603fc03f4d2f867a128c4ef917f037627fa696cd611ce9185e34086169a4722dc8c444bb89761f62688c4d30e75342e39093f4922b191448a456191721582272cdbf16990006005800109c934262c58a9a97e32fc44a84cfb99f61a0433e8a2f0ca533ee5198b450d0a194a67bc445297a11fa0d4c47d0352120a20dcb450d0e1a1451988a7083623520f9c6870d0a17ec1b7836d1f4607cc202817982f21b3a65bc5d70bba24c4148929b13be06ec0f28c93196d25c63e1834f12e20472678cad3162a11441a58b9fa23e2a2a447c23922e21d6c6b084eb00ae437a259cb9f25d1126e24d888f16d5126e135926b0936200c5af821f0cf212cc8d78b6c8967163410f8a3b07fe20441b590a706e60d1c1a4873f031229cc3678b4912d2204c07884d309662cea447c475111d126e33c8b5f0936087c8538e09170e2dac00c8b6c89372d7c1f383ff16da00645b58e09093637d2447c88f0759219e4338c6099b722ac1b84ccb86762ab265ec343211d26ee04889a8896732f45af821f0a4a17b451d90a5210e039ca66806b0c7626644dd873f09c60d0c2594cbd997a04a43dd8fb3197f1eec27b863d0bbe32ec2a6823700a932f627b8ca90c7a3a4265dc63d24623ec265ac103173e2f5a658c3a71c75329e31a9072993f177c8a089019202386264ec33d221532367878249031d321e26f91c2990b1e443f5910717b931f649887bd067a4a948bf4b8d971a2bba628d39b28452f064478b2b0c2a18fc6288ae517823ca45944c5185fe185260fc5e90c6d223e92386150c7e22d449588c706c2219467a867919791b461ff8cf511aa0b9c3418ab68c2b1b24087808509932c945178a5e86f718ec173d23f210a1f02132ccf51649085658380eb15b104f6392872301f2529a093c0bb0725021645a9213116a08544958d7717da491c0428633260a04f409380a10d8a1324447413d842a2fb44958615010a22b42f6813d051e22d46bb9247119e0994173809f2472547c1c34321857a4772173c633125600dc2eb86d084cb24ac31988b51aee42545f68c2b04ca231c61788ad027a1b241bd8ef5047e0f8c03c82e71c0211ac78888790bae0c84368c4c9002e2ed48f94615a1ea0852042c21521ea18cc30a8c1f0bae005c0d1821517da1b242f6813d051e19f445a892b1aee30ac467810f232a383c60583e705ba0b946198f63010a19a49b783ef07f231e44078847144e1b4260fc615042a24ac45a8d77006f307c36280370e01307e00b86c103d1185610a90f5013e028c10a8bed116a24ac6bb92470c66307c358888f0c2a188260fc6c9042a043c45a93f51d59209600b85d70d82477a326c4df0f423aa210ac8b5042a24bc60f8ced042a11d4a2e864d07720a3c33e85e1232a383c16e88251aca287c5818ac9101e548452d4c39953629262c585f6904b517414791951c1e0b746768215248e39445f688250e0e1c4c51b8b390aea2b52326c28f0cfa17849238c331b2e3bf45814215916a24ac628864d19da233c2f686c9021e292409e8cb1042a0a3c47ac5e11e19193657d924715fa33b461c88b5125631f441c88f50c9a2924940813d160a3b5c570828f0cfa29a461992231fea1414447862323ee2efc46982bd0e4e38aa63ec6c918e729c40874c518c6631ca61ccced0d9223d43268c39160624ac5249281160a408c54e8ae0987323d46768a49027a37d4a6b828e983f1934778431b84ca099c18d831d17412f9601680290bf913965f284e491931c6c40b925886630cc400b48c395fa03ac567415b817a05ec0ad47c794da0f823e2c0eb014d15e65058a9a877f1f743ef85570ab20a8c15288a706a60efc43588f70d6a1f2a1d6c0190103491c040431582d60f7a040c63317da020418a83ad15e90c5618a8b4f19da0204a7b826b264622d42bc408199da0c545a794f716822d943648add0f8a2cc45f68b6d027a02042f087c7069e230c0258fc100ee3e7c819894a91872fb44618b0b116a313457a48c386861f1e3648315169e33b45b28b6d027a1c1c5ed80808f8b0c545a78ced16ca22d49108d7b15ea)) (q (ReplayFast.packedGroup 6 0x2bac10f90871ef62afa073c45f084e0b045ad89310062022c5808a330bbe39b4575821f010e240c58a8b5708c62d7417d9087214a121c07384a7064609e424a880321521cf47ad88d311463e8c55f4495912a1ebc1288b5481cf0b045ad808b160228cc0f381df15a6005c07385a50ca6496c3e5448792620cd48238cf12671118e498890b28524b9a22fc28f16b21e743cf8b371cda2baa213c08b16020b045ad84270bba49fc066442787ce0b045ad808b1602109c401845f16a632a42098df91629117e1608b5b126200c41478b5901162c04519845f15d648ac19e8e6d15a6227459b878f0f622d5438390a91a4e341446c822111ce11861a18e7a88bf0a3c5ac808b16021e7c10f90a8884f0f9c1608b5b1262226c24e833511ae0c4633c93df0dfd0b061608ce516a50b0601882c11262109c22f83110dce2234253445f884e24c4018828f16b2022c580890111d2200c40c8ca116ae079438484a7067a382457544279262022c58083e7082a309c58a85dd105e226c19e835194ea2baa160c9310582309c35385dd105e1bfc24e889a858324c416083111942223473943118bba24c48fa8c0911260cba160c931120223a45de8ca081070af415b8083002e158c90b883285331f7c3f087150b0216bc4e2855a83e724a43548e190d4e109c14c403180622d7421d808b160223c41a191191cfa2a2a0dbc45b058100c60db845f08c611846308b15002e00c448e85d70ad6227448086ed06a100c60458b0100622d6a0dbc1b70622022c58085d71126223400b91f508ba03345ad41b7836e0c4463086b1087607ca1d5d15b16b507ce4798b5c836f0cf4575833b0926123424a828f16b2022c580847514661c0437f8ed50cf248c45ad8b45036e234c5288803152e22545a987a503e506de22f80cd810e2c52045c931051e2d640668b5d036e2bac0458b550f3209441d586c312164f5c41c8e2316ad0eae21d845f1dc22c52045c1b7126203345ae8c7b0756215445b808b195a0e3c363833518c24b9c246848709260e0437f91850cf2462400746c7819a2d74045838f07562d5c42a893118f633f444e87af0f4a2cdc5a985898e121b1a1c7c9310bae177400b929b1c8a118419a91d8836f03345ae81b706e22d520dbc931019a2d744848b37067a31ec1478b590ec21e5c0a08b530e0e1b1c4278589071e175c0db83648d8f0a3c5ac8b531a4e28cc5ab8075181634cc5618c048b130a3c5ac8c7b126203345ae8909166e1e5c3b0814116a61c1c1cd833d109e336c99c838f0fea0e020afcb530f222d520a3c28f16b21e8c3cc879f166e2d5423b8b52819b24c41478b59019a20e447788f117121ac421d8b15081e0d9457581470f32057c5aa88751c9e27fa1b2c33d0736128a0afc78f081e0d544988c7b119e0a3c5ac8aeb0f461e643cf8b3716aa2d4c11185df13fe1c64652805503be38bc3ac85470dfe1abc119816507bd051e066883917122c542078c7b11e210ec498836515d6057c0a381df15a60e74252436587360d920a3c0cd107223c422b88ef0d6226144988147166e177c0af81df0519057e5e689ff02bd051e0259031141903364c2893118f60a3c5ac836108ea28cc6238147071e1b1c5698c69077203342e685df166e015c65b8aeb00963d8429885050b12200c1cf9047039a1bdc37393e50269162646988d50b12062c52d85cb85b2172a066cc7b188e0e3c3638c6906aa0ee4569893108ea227499c880311a623540668b5319d61e9440b8eb882bf2d546b88b56819b062c1b08a331ac6084416c8a5b08123c044d588a111461c3438589750fde057c08b93370199358e0c5828f16b228cc5ee874316aa16243d787b114b62cdc57585cb85aa462a1c7c3e7253623542ee88032671051e1c7833d0b96016419a833b1262175c2ee8017253601fc0ef814718d2058422e8c74871f0cd49ef85cb166e0cf45758323051e2d6463d8c47130a24c423a8a3323be2b4c8c5804b1eca091c126825115162d541c788bb026a4ac48c481cd03022d4c37f81d7043a19e44bf88d31a9b203c32945cb867a2bac19a833b188e24c42ef93df0c62083c3808b5503ca077c6b8807f002e2d5c2b185150b95311e1478b5919fa0cf457587a30f321e7c59b8b551fd22d4a4c2c28f16b2116447888f310721ac46238cfd067a2bac3d18799130a2cda67ec78f12620a3c5ac889d1bfa38d494d8b370d8e1e8c02b8cb715d5311e63d845911e606cc4788839034644646e9839711462c541238cfd188e005c22d82bd23f933f61478b5911e61ac4478883914662d5c5058b551176083c8c48b3716a601d46058c051e0234cc561cd051585311e22c88f30d62175c8ef8ad3014606cc6e98b15081e0e5c47888391262311c5aa825115d60cf4937839f19e307947454c478e4204641cb88bb188d21a6a5e81d686e322dc48e90e921f621a41b84cad916e247466d90e921f621a6434801698f74cc45ad4c69962a33c41a58a8c94fb31a447f4a5986fe1832044c1e70c8227746c6929b24de022402c436590720d92520c707014a2a0a4cbc6790b45262619e8e94904f08e4259882691bb2d743b1c9190ac108f61b08cf5047a2c9c19e8931208e2ab46318016855733f41a6839084db07bc153412b830e296a05dc3e9068a290421e8cf71a1a0db4710909b224a) (ReplayFast.packedGroup 6 0x2c52073d33116b600c45938a3307de31b421e82528117161c2c58f60804b00c4593802501162d6a012c031164e111c1478b59004a2cdc5a28a3301ce0b5c58082d106a2234c40181010f3a1e5c0a38b531ebe2d52080c031164e2d1407392310202111c05b8a3305ae2c04478883906aa0b441a888d3100610041f383d1030a4324918810900fe3b0c2ee80990ace2dfc2d143d1900600c41478a330e5a0e3408484af00fe304c2be907b15d6326c54d438d870e0e0c11c93dc86a300c45938401168a48c45198abf0afa01fc08490c8828f0a3c5ac879d028e2d4c11c8aea85a300c459384471466235c129c2d10fd62352080c031164e111c5198b1502020d2c1f78fd705a1039e0188b2701ce0fbc1298b1481cf039c1648031164e111c51982d1816e463c473425381ce0b241478b5900622c9c4758025166e2d1451983e707fe2afc580835504a62d4c3ce8185103a0adc91487fb0e0a349a073c28f16b200c459388eb004a2cdc5a2810111ae0f9c1ff8b0106aa094c5a9879d030a039c15b922884a70d5403c807d195208ec6c09169095e304a080c0312a19039e40e807d056e515c3fe88ad0e4e15cc051842f11ad00965a280e700622c9c51982d116aa04045ad825316ba53d416b8d1b11e22c045ab883906a219e4350923111ae31b440e83e7162a0d5415b945718d61ff4393802486a300c4073810116b6177c31e8b2705821bec0e6847f07de2c540cb8ec284a7039c0808b5b0bbe18f448c91550ba61c0433c835110ba216c427825303765224959838d11a50d4607389190e0219e40188b27121606ec46b81e907de0ffc58a8b0106aa041c888925311350cfe3d384f2830b2d4c0188b2728760a3c5ac8b5314662d5c0c28c0b1a662e0475442d1968a039c6a342c18f4e23fa0afc1890b1a0b6c47340e78d862d740188cc3164d033644b86e51131022e9988b010176456c58a403180620a3c5ac808b160228cc49880cd100621cc0f98b5b02be19e416086ff177a077c0738e8b195227fc5ab8b531bea235439e8b551982431c92f8abf06c64402160c0310d620b045ae885d18c10b066a8803083e721cc43a8931105e328461386a903ca129c37f831f0392172400b415f9b160332073c0cd00620a3c5ac81e503be32a44ff815e819b07cc33c80e716b6033459b86d70bbe24c40458b01010e2c5416882c124620cec20888d3113e1eec19f807485a3033459b85df006220e4726864b258e1ac44778b5c85832d1457585df15a601542808d070bfe22942678d690c62153410f87bb16a507ce0738b5b01162c040438b15019a2cdc2ef8931006220e431888dd18be1be2073c08b1602033459b85df1262039c4748e2d07ce10545698c5b162a3ed45a240e7819a2cdc36b8aeb0bbe24c470c833b113e1e3c3dd87af16a62d543838d3b006103360458b01051e2d640668b530f3a039c5ad835116aa1c1c0f98aeb043e0b043518bdf16890b060458b01019a2d4c0f98aeb043e039c5ad893111d20f9c20a8deb162907ce06680e716b62d4c498808b160207cc47483e7082a2c54160834524560db406e82d10a010b0606680e716b624c45a981f311d21054604833d00620c7c1e882c1090a14cc9c241f381162c0433c86a303e62d147bb8ad287a300c406680e716b62d4c498808b1602077c2448bcd11d20f445ab4351806221345ab80cd01ce2d6c5a9893101162c041e888e918120f9c20a85dd162a4a8c1a843d1851e2d643ce8a330cf21a8c70c8b450592137c7318d29140d0b064988b991811039e1478b5916a61e74018883901ce2d7447782c116aa213424342c191e206d43ce87072656029450640e7806221544278b5505822d5a066c93100620a3c5ac808b1602039c3c787a30f2e2bac5aa833d085a27fc44f8b5b028a0332073c0e719ca2d6a1c5c33d07150c466e9911f022e18da073c0e716ae24c4018883901162c0423a8a3305822d5442a87a50c362d740d181df11de1ac40438f9d162a051437f8701113e19e419e833b11a6235c57592311016101c5a2865312fe075c824863515a50c161a18a8c85831c3c018883901162c040438b151c461db428488dd11de23c411ec1b5060a2832073c72d126200c441c808b160211d451987cf206e213c38d8bcd16b62d740ef88ef0d62021c58a845d028a1bfc33c88d707ce101c20289af094e0f442be887b067608f43ac403181162c0401882c116b6109c0738c7d06222d5c40b871b010e2c541e88cb30ff229b404183df06ba2dfc3ae445f8bbe1eec44a43118622117c5aa8031084e039c63e8aeb05822d6c498808b16020a3c5ac8087162a0ef45ae890b25ce4c9c373904688bf00c421380e718fa0b045ad893101162c043d2861b112a225c2ee833b00fe021c58a81610f8e3d7a188c2c116b600c4498842701ce32a40f284a7111a0cd4401831111a5039e1608b5b16a6117c0738b3708c6121e2c48b5688c7022c58082c116b600c45a9845f01ce021c58a84271262118c6598487057a0adc2eb85dd073e005c03f8323067a224c0b08aeb07be087c13c82071156094436a448799660f445a9828f112a226c191833d15d61f3410f82790e42091c3fc808307be22ac1ae84c70f19118e0458b0100620b045ad845f01ce2cdc21390a5126228cc4018e8b11aa234c0f284a7067a)))) (q (q (q (ReplayFast.packedGroup 6 0x1fbc86e428f923230820ffcdf50fbe2bc45b08e09160d070603a88d4821f0d7418a40838ff6020c3fc40f781ee036a042c9190dfd02062fb85f901d229ca01bc01914862c745b8815902aa1222011d01d0ff9006608790f5006e00640408085004500de8938036837b0c2c147402395fe008c0438c32806f18cc0de8037004630cc1d68aff07ea043c45a8beb24422d1c6818ae8837b18cc087892f037a149445a8c551df23cbc0e092cf0d422f8c27883cc837b06f49238b35010a2a7a0dec7b3021e008c61983ad21ea06f20e3c6bd0009070e9d181c7262d006e3ef801b0fb904f6456813c821f1aac0e183ad010a2c940118c330d92043c2208bed1ab1070e4958c5505fe491c893802318660eb4364810f08a2070433c9417004630cc1a58c6d17522b920e0c62d0c1a459c62987d8837b021c57e408f84060b82039c07318fd008e5f6802319da070c08781bd263e22d4047878f185d023e0118bed003233b4040808f00ea37d40ff41bd811e24b40de408f804633b400c8081010a2fb40e1808f1bea3dbc5a48ae915322d1a0dece0519da2fb47a184ba811f06f45f6808f004618b445a8e3d189a070c8118c72837b023c9db808117da22d471e8bc0811f22d401b8499011e0eb209fcbbf25fd00de04283ac804733b41d68085004622d401b8499011f18544958c2b15fd00de1d680850046517401b808f169104ee0db8e4e811f1c8445a884d12561eb453c878302761e1201bc3ad010a008c5748b47116a24ac047861515fe2a746bb883905ca18cc4c9841910361774788889b006e0c341e5408f875a0214011892b168e2ba4047924715fe3d0c59a8ad100963e2a09dc207243e2002068c2071c260f82011c1c1027622d47fa802301a2059419f40d18c5a3a4403c807b09d213c426093e1138d008e01188b51fea070409d813f00fe325406881bd067f0d743f98cfe837b22d4011813f00fe32540e088391d461c9c276856706aa146c9df8ac1002e048c64186b110ce23bc08740d181a23a8c393856707b104fe01188b51fea18b409d82b7027e182468f83d3115a0d742619392827f22d409d862d004606f419f90b3115a0d749c9941b098e188c30e8bb5027e1b6c463433f916a04ec3168023037a104420b8ff5079e3a8c5f4848a837b0adc1ee83e1115a0d749c98b95098e06f2011c62d038204ec3f48fe307c23a2c03c91330045070645a81c1056e0af419f88ad06ba18b41ba835f00fe3a4426093df0c390d7e2d0835e86eb1fe45bf85671d2201fa19fc8b502762e840e082b71d4622bc39083750a6618b419f87d886eb04ec1ba83df03820adc0cf807f192a070445a813b17420adc356837507be067c03f859d115e1c84751922501f6180c8e88c81259d0dd60e088b502762e8475182b702ca034464a807e838304ec5d088b503820dd41e9cea301a20f921bac375038204ec456835506ba200426186090c8e2b047f6891686eb070409d913307963a2c5d08cb30ff645d493d927f115a1c9c06891d083830dd40e083cb8b42164c3fe41c182760dd489981c124fe3a2c6594375916a1834308864319de4faa0e0c07f28ae04ec03f8e5317421c9c38d848a82770f4c09d83d7116a0f5475183cb02e203440b281c106ea3a2c3fe846d0ae644bc2c9861088db4ccc2e08bc687a722d409d83d5079622bc7518be901aa03440db862d255619221e5c8b51fe904ee45a8ff5079622d4242855b1d461c9c1e9862d08da0dd440084c3098e459c748860f2532188c4f286db02761f522adc485116a420c1e5848b8c7e2194923853320a2323a242c5630ab6122c2428c548ac706dc45a8ea30e4e15b41e988511001156e0db88b506ba420c67f83e3056e1fb43fb855b190219222adc8b501fe4f1c03f8c830b7617142ad86032775156e45a85a30c0a4eea1e5c8b506aa3a8c1e5840f244a3a6a1e5c8b506aa3a8c7fa93f51b9a489406d81c50ab60dd42b182b70796443a2b1c9f90ffa493c8ba437586ea3dc22adc7f713f245d42c985910c2110e60cf84388a67191c66f42b58e520ad2280ce8700fd13fe014802b06e513ce6198b1c892b043c5bc44898ab2154c551448786720bca231c729222910be2c58a62824f02fc093442792ae1f048068307072d002663c834b031e00244604425895e1d349ff441b914243b220ac71d1cc10f46487856087570d24409435191761e0a185d14d18c10b466c78932851f244c8a688b719323a72142c8bb0e4210ec0db950708e109c67608bbe847f103c1aa838707060e6c11f4253901a0a120dfc80d204d06164c78b8882bf22e448d815f18c221748a5415f923622e48a781be828f249c2128aae820319e460540e7951a275a05dc1d1023204c2059d1231ebd00c603a9040804b177c31881e8800b00145808c7b00622c9c01285ed000a2c040598447152202ec2008c79187a23ac519827109fe18ec3298b7d13461adc046830a817711fc46a847d11ae1fac67d894e816700c4593802514664cc45ad8a9111ba13fc58a83ef087a0d2c84d8fd7078633dc31d80c325dd00160188b2701762c541d58031164e0ffc1a180250bda33d446a86870d0a02cc6c285f105b6001420d402580622c9c51980e7160200945ad83ff1b0a0d0c67a88d502be0db2012cb45004a2d7494286a31165039e01280e711ba) (ReplayFast.packedGroup 6 0x1bf22b6c9310ad61bdc2b680170c02129c48586e7264d1d363c083cf07b21214475874d122a232a48bc43b094e128c0f383b4922b24c464e87bd067a193c02b8f1d063a0a5a3a6c8eb09f224c43a9874d122a0cf432787d51e3a0c7c7394915879e1214465d2c309851e0627c84f112621c643d2861b03be232c35292310c0e1f543c0833b04620164255811f0769232e30d81df12623de437e420590ce13e4102846d24fe4a6c46584f28e8b1e943a248679006219a442c8030d76219e89685888f570e0c1c38239076d1e1e38c87a521de1d5a2c9c6430ce2164c442433f86ba005ca33945f10cd0a0e19e833f05050cce3d5871910b2097c19987871132197c3ab49138f7a2312484c7bd113e3c7444b831f06320f841ee8169115a33a43ea48e3867252d246ec4e5079d23369d984c29197021c1ea48c784aa31fa462c71f1b5522d638e84f10ead22ce38c87ab27cd224625d8a5e884b1ef411c8c13084a1d7a446c3830702043434e42718c4239a4138486782e20f92432cd790595218e00c885f8ac623c2416c34307a91fd620a8098890f1e3c3d284868e6f21dc04946a98a9e192234ec9f9158a023a243cd71079d0fae4c788f0878b1afc365801686a7238c470869d184d0ba639b8e5914690b8624282cb94160f3a150c725273d073e1e083c907d6055c3e541ab8cfa31b20d4c7f515b9016e48c805b10aa37fa05ac8391fd1016e147805a811b0e4412a910705c1016e1ea8b0500b62c0c3c881c7160e023457e80b5161601d446986790cfa2bfc758863d20f902d60e3815f15f6016c4878b0707aa2c145818791143e02d445285e115fe49dc8738af907ce004c21e8a691c4209541e0847d12a20a844d28328816b2c145838bfb121e02d42b08af8816b0ee4162408d80b62c0c3b1808d07aa2c145838791058e2be40e38b0502be2bec50f82c51c422fec16f8c1e811b057c02d8b03011a2bec57c81c7160e287c0d483e70356178405a8afe83572c1c58282c517f506a621f8157078a0f0c23e847f05960a944528353039e06ac2448666811b2c1c585919f1a65016e582815f15f60f5450f81c70e5a0a3c583876315f20ba4585919f0d522bfc35d8afd0f2e235c34086832082203453286531372268c4e8808d15920b1c2e784e70026012c0d4805a80271c3c0099300858f1c3c41e8c0e811b268c4bf815f15f604a44168e5703aa02340d4c329035108de3de83390462225c1638237090d0b1e18c82c6905b057c9f746bb89ee32fc65d882d17491aa60af8b0b233e383c0e342e992322be40af8afb105236b4a968d41225a35cc35482e905da29a457087bd0d761f543af871d09f5213e9c08bfb069e12240d848338802194a417cc931a85108e3d78422827b1c6409e41e383c61a5437d43758e4e0dd2006c795001913d63e784f480070d1c00141b1914a06c2400c7b11001209e4518fa28fdb1784a7c419f80f2067a3c1c0790fd9020e23180828d5f22ec3c14471917611c233ac0792189194632886ae803b194400e401f8ca2007a2bbc6510aed15ce32885728af719442bd40058cea0012338c6710009208e804800482e305c4002416782ce001234bc69700091a6e34d80048cd719ac002416382c600120b4c169000905be0b780048acb1594002469d8d3a001235fc6bf00091ae635c80048d2b1a5400246938d260012348c69100091a3e34780048adf15bc00246cb8d9600122b8c571000915a62b480048fe300a4549472b8cfa473a04ac4ff0129003600687f089eb1cb427a40038006224231cc6390e5520061cd8d2e8c03339430044d7a27e135a3fbc93110bd1fd686c846c833f067c46247f393f60f520b9c92502e51fb617891a88fd351e423647e18cde36420aec63d02b91f6645d8dca8fab1ef4a4f47cd8f463d92076c02901d902a62c580a88a871e8c7b04337866e3e1225bc4b70a8516662cc8c768f8f00ac53d47b5925238e23d9c02d14e51eb60158a668f5301f4a374089873a022228dc7270a3509ce3d78272862f1c7c18b47a78e323ef23c1c7232589166e1aa859a84b7027c12d46f7923a382a376c62b11950106494804088e31c8423846e58736533a2a3c7a90a8d1b6e39088628dab0e8441346c990aa348a363c2db13391af641188cc8d5b14947be41758e3e05d21acc72506b11aae45d8db085df32841774045851e011233bc719272119ce8b2846c8cdf3b2c24a465f89823522324c66f0009191e33980048c8719dc00244f7922a13dc3228e91195106960fa81a48c7f2efc5ce40f7977e03da1a8c72106a1006600c8fb6871b00641c644e580321392319c019157918b600c8aba8c4700649e14615803225aa166c0190599181600c87b48c0700647fb45c580322a12022c019008916ee00c94c28b4300645294589803251d22bec0191cb515b600c8f468ac700645fa455b80324e0a299c0191b010ede00c83b68987006457944bb8032290a245c019165d121600c8b70876700641d943b180320ec21dac019076911b600c8b7687b3006459f43d780322d321eac01916110f4e00c8ada879f00645b543cd80322d8a1e5c0190f990eb630484cf24bd0cfe14b83a700ad0c5611593a6861b30f424a41b18cbe19940d891e68617157433242ff813223fc94f860e85cb2c7c9a68b6485c3229c16f8ba90bd2)) (q (ReplayFast.packedGroup 6 0x10c310492d867a32844938429196124ae38c8c96922f01fc0b4867092170c4c466c56f0d961922432d3e10fcd104620884130fcd217e31a88da909f15a432445f3917617ca425c169000920363479010855b06dc1ef417581321d2c0ba82ad0fcd1d1640989d28cdb19e479c86928b8705c433845a38cbe35e22c4c44111ed15962248a0c89df45743a444b780fa01e432844878f423fca22bc723182d0e2e2918caf082a183c11d8ac086271a4434a807e840b077c4ff42038f7a130a0c2c9310715023e4018185011e071c24a820305963394236885f040a103c22b831305c31a4434a92ed05c10c4e22b893106a6186c24385df08be227c18980170d96170c324448799d6130c1e78251090a0f643cd8e2288af071c24a8487090908161018185011e0b2c498880307aa0d0c10286910d2a49fc03f833b05c21e943de83cf0986094448b839085c324c4631889f036e0cba102c3d5011e080c0c2820507ae0b8422b8a2d07a5121e3de884a88af24c40f38317090e079c4988335194e27ba18bc5d70d961bfa170c08f038e1254170845908ae10ec1ea8203030a0b2c672846d1262081424284bb10060f9c2038ab70f82169418b81e7208e121e00b835382de1afc338431792620c5c00b87d303be0cce1da84a4862f071c19a84a3076a0ccc48442e184060b2c0478ce508da071c24a885f11e10b2e101808f030a200c2c4869318cd080e101808f038e158c24a818506a60f5424584bb05ad080e04781c70ac612540c28803090e162410186910d2a01fc11d82e08407080c4018185011e121c2c481c70ac612548ba82cb038e158c24a859109de00140b8823305c33d7c17042cb90ca1212101c803030a023c243858906aa071c25b820307ba0cdc1f19333062e05a40b8807f0aca177427785a2840712dc4018185011e121c2c4835505963d7c6bc82030d3a15b60b485479b8e05c2165c08f038e158c24282cb092912de4018185011e121c0e385890ac6121424a823b1ebe0b2a243c6931955023e0c2808f06a7456c236419fa08e005a047c20507ae17840c283b9090a12ec4018075101a19f41a984950e8a130c2b684b7156e25d4243808f03be186c336408f890a08140c283d70bc201d44068353092a1d1426184b709762adc4ba84870ada200c4279381011e0f4c30d88cf1ef2067a047c3d70976023c2ba83d8833f117404f893123be18d42ee86fd033e1942047c9310bbe227c19d861b025201542a3835d011e117493f807f02c20f7a427c4850772178433e84bb0cdb213c1e745c98c6216f225bc353092a15b43a284c3040a0f5c33e848500ea233c2f08185100605dc466866d00fe242c24385dd090a0f3c49884c3092a227c44a83351dbe005c2e485c72a4a12dc48ed2c307b1242e48583d68cdb05dc1eb85e100fa0cec328866d1217079c1e980e9121524562ef8db4921717e41eb466d926227bc5568f1d073e005c43c866d0dfd23360bb856d126201d40c288030f4a186c0ef88cd199601fa466c56d00ea200c0c2808f8f4a186c22e81df013e24c47af8d79011e13bca92835d2101217e4988075090a12ec401883900321e9430d8897112a068c19d85dd131e01fc0bb8ab68adb0d4c24a820507ae121425d848b0ada217c5488ab690bf210c3bd474586a6125403a8205030a12ec40187bd0e8a006438c86770666325c1ea801714be1f4c245474580ea1ef41a98495040a061440187450e320ccc64b801710be1f4e3de8931067a077c6518aac8e8b01d43de8353030a200c2b68931067a1b5c6518f1d24fe411c48a81e5293915b642f849486a71d8c0c2c205090a200c166856d06a616240c281c70e8a23720c2c49506a611b42c4856d059a13cc2428803119a1e9430d81a309761f4c22883c9078205f40c28ab6919b13cc24a845105c1232e94d85dd23bd191e0b18646910b2ea42614867919a0f3a425c48709851f5e2638ffa86a715b449882cd09e6121440187d7079a0d4c401886708a212544258d4490cf202440384bb1006219c1e483c102fa055c1f3863b1a8a061424a48678fa6057c24a47d799ca15b23e9c7d3171115b62b683d509e61f5c043846c8faf200c49287d70d2623823ebc20507ae1784279856d07aa37cc279848b0ada0f541f4843d059a12143eb83c08adb15b4998858890bb0f0c1e0815702aa1f4c151863b11ee1acc3e0456d89e608141eb8485100615b47af83cf0e1e21740e385e10c5921762458781890a0f3c21e8a0b092915b611c84c309e615f42b6874d9ac252fa2bec57d091515b63d28a5c840b200c433856d040a1b9e38c87a51ebe22d49e9823301320e62102c56d040a219c40186e706820b343a6823b046648c43148fab11fd1d36212853322ea105c20c86a109f2293c76446e78ada200c43382050916221437384f30dee1ef46098bc9047212bc02b8e21048e0a5c19c83988def15f426146e7879e109426182510ec6158c1c8456d90060814896846d09160f5444884950ec615ae04384f2840b219c314820500f601f43f342058c52200c4338205110a15ac1e980c101121d741ea834304222ecc87b456b8252183c74880dd175a41b41ea92ff06862eda102c62910ce13e44988885100608143a684950dce15ac37b856d002e1d4c42e88968dcf24c419d8335246201fc630860183ca) (ReplayFast.packedGroup 6 0x21343eb4af38f5a298c6f3400d801a085c6a74aeb914a40e400341cf9176073a569c677050e52fa3ebc8bb23110d9e3eb90c70e12398c49b88a706921ecc2fd83672635103620686dd25a120263848809043a1cf24acc95928812b0e7b78c4a8faf34a43eb4ab39012441c39e4a73805a00a40159181143d046e08d87c09407146c00b4925868a0fa48338d0c91eb136c26884ef0c75238669490c71eda24dc31d488386921ecc501873e8fff087c2f0870920860d1c1a490c70e7e1d9c3d947d7a18e18ea3b3c5e10cfe220a3acc80319421cf439d817712891bc63c88d3e874b03a41d243778b9e4002171c4df1479019649280650de220641bb88e105c61a4a1bbc17307ae0f343ac83cf0e0e456c279837715851bc60328495124a121400d907700ca12140b986f1079e456c16684e50fb51bc6032860302e60f5c8ad82cd17b61f5a032c17300ca4cc43ff87db05c61d9c5a88b6f161a23d45b342e3a6622064492915b0e36300c47082e31ae61bc470c47678ffe1f6c99881730ece2c945948b2b11ea2bea3b5d3df27e11d9e3ed806526621f3c0b9915b1ec60b140fc936f18f248fc03893fd07221f0c12a876b0ece1d945f88a288fff01943acc819109a1c843fd82e3924a3d241718e7883f348fc073406582e6456c03287db03f22d445ba8b21041e2dba0fcc0650fb6456c0b981f9164a2cb45878b2b041f17848db41f98ffe20a403287db22b605cc9988f6315a607e438287bd26de1d646958f1b204507e67b1820f114648fc9b78c7927fa0e445468d2b172200240fc87c305ee045c38a88128fff01943ed915b02e637d410747db924a143634981918d720642107cf6326b24dbc2f089351a5501968ad8f6302e61f5c0328b3316a22dd459085e125ae2d9c7a59331156501964928065105214320e7d36f18b20e42032c7d702e64cc416288bb0ec24dbc7569119151a20e435889d7041e01945928b29161e2bec2f0949280cb1d849b78ead18f248fc3ff88a327fa2a3403289d70e121f6c5a38b17167240d40e747ff8ffe1784453834b16362c4458b8a231086137c81a8d4f0f964f2488386528fff2d2c589884306961f0c4538bf10cba542a3ebc8bb124a4cc434986b914e619c457587d70ffe4e8a575cd7317cd2b6e9048b0295a74d6447885e11aca408a3ffd4bb0c4d1bc617686f10ffe545c2b94ac3924a1a4c7a4450d8f4a1c642868d78958319ec0764abd96961c245a34abb8bc24b5a559cf1b16192ac635c861c955f1204558847e8f6f1464a3893df17090f9638580ec863314643188b8506b21edc36293df11b64c5ca38835d01aa0c647b883e4953f229c5018bde953317849e7416782ce19c254bc5e11e9d2a4e15f810e950b228c1a1834d1e0222c253dc67f2a4129ce35c86930c91299e26883aa94cb06d450649f1800e1f0a43bc877021a42ba2bec57d0985037e06f811702610eae1a383aa86534494194415782ae4d1a40fc2df114e43842f4881f13e127f604889fc8d5b1ab468842a191764e8c310851f05422efa529cdfb0c91293e39385670ff1290e2b4800513a7274c0b78bcc93b7184480d80048d3f22e434f4939a03646343ff49018d72239680e864882e718a40b9483183e21eb21d7c8bb075d1f7e3c88b668ee300147aa86708d4f30d45fe45c1914a19922bbc4570aee02842e08de08d4729f403f463f9d4648941c3435b86b6366a2e4c1e70c8227722e3c2150bf5162611785328853146431888bb10b21ebc2ef86ab28e23b142a5863f00a910761eb88df07b1006e00d83cf1c3220c43538925083a1c643d28c4e883b107434986a307ae178416687cf0c06229a20ece191062249420e401b8ec20efc245883b0e1e1a4c70c82c90f9e023c3ee91e50ab2456c27984410b120a9435a801a877f0f3c41d87cf011e1c3c25d84290b8e1a4c35183d70bc2456c1df84f28b8f33941ec83cd0f261f3c047870f0e76133c68785a088530f3c2e387cf011e1724650842920d1172602084c31c1a33941ea8d7d0799171e1e787df008201542ef892511d61f3c0478e191272240419d88311dbe227c672878f079a172437785c710da0c643b882f28b8f0f343e7808f0b8e15142678ea88b93177c25392070b92005a3efc9250e1e1f7c6138c9d09862394474882923b60f32472cc5b07ae079c34987b50bc20e746b283d48fbf079c3538ca68c0b1dcc4ed419191c2239417886490ce22f0c0c843ed8ade19220cbc5d700420d747618bd3057e065c20985c1216e1bfa01bc0211d862f4c03d8572803713cc242808f0fbe0a8c3ee84bb0036155c01b83ed2042181251ac7bd29490a56348831325360cec40e86df09550a4e14982950f92015a519cd6125220262456c8ad0e521c9c62449fb8ad21ffa4f2c0831715274e0b4894d1d8605c24a6c5710e4e1fe23fbc81104421cf23bbc725129917ce3d8833d2456480c3fb89ff0eee1b142f9466b856e4e4c0db866b28311c4672c89c70e22204a4e3ce590ede1db412b8a768eeb396453b877492d718d4698896a938b18d44b549af8c6a4f7c42f88bb156526ae9df80170d7e19224cec56f0cea242a4c9cd310e42118c3fc856f0ae215a40db801724fe043a4c2cec312ea22a43938ab292eb1fe4a2b856900fd25ae9ef94c692af1cec3a1870d05b21eb2497c8bb0242))) (q (q (ReplayFast.packedGroup 6 0x496c18286dd0c76263c4cf88ef04da0a62032c21d05da01d461f88d5080a101c60591950d0a1ae431d8b8500ca243c567879d06cd0bb600d8a4716e6521c56e834301d6229c2f086b9170a2d043ce8d29218e3dd41768a2c843b006c45d8b0b16062c3457f82f90e4221340928afd0f3a27dc10e87b10d5627641238cff1e1e2be210ecafd09be1e745648a1f0ec22b842218543147a14142d389cf13a244144de82470a1e4d142f1821d2792194a17cc01b161601d417c919515fa0dc635c8b84865f019431d42f980362c0c58580751d7a3412101c413116101960758fe7126e17ec413806483e70b5c587414780362ca45b28075170d046e0b7835321660c4a032c8a723820d1c1a487b280370194672801a81631e1c66e8d7880374cc40328c5b00ca3bb41df801b0fb501063848e6311c237ca00dc01b00ca010408d80b102be2bda08dc04100ca057c5b340b1808202c4032834302362d2c5ba85e106e24bda08dc147065e2d42058c05b1619010600d804115da2bc4570817315d101060208b0316c23f545a380b122b62c5a08ac1b7002e077c25240b1946e3c8c5af80b1022a2ce45ed87170e2a1144101876707e2136c6488f0f1ba61b3c31d824d0236204a08ac64b03e502c651b806508ea000456a4041a2b60b140208b4b160e2c6c10f85e10f3e398c6f98a9707e20f941b74041858a019402081e7003604540a38b131e4602c45a4416d843e1c24404873f1bd60dbc26e83f3175e05b20f9c06503ce24a401c85df0f5e327c70c81f31f7102c610f863508460dbc6e980590161010617c915b00810be65a5891f160d010600d8055022a051c5898ad11e4601045a485df0f5e0e8a08acaff15762be2000c34501d61784683867f0cf63c842fd83f106de24343e3897f207e000408a81d7209101063cf880914e6010457f8afd0bc234a426f804b21c60e942fd40418f3e2024384806508ea087c3ff82f90e7e2cd468e84dd00810be63cf88090e12019423a88cf0ffe087c39f8b350e7a4d148c584dd09a60be4195857f07562692216c21704f10efe30187db07ae535c1ea42d18eae364c3af42a596362fec58c42038bc24e0479085fb0bee0fc456041bd908223ba0c8cdf50a79051e3cf87fe80831b7402589a92075006e19780410036019449387bd0e9e20a4327842d054901060a38064803701940208c5b0035010603281e7125a0e9c31a87b520e6302200dc0650082006c197892705a206f46fa8203161a2d9c5a8915f15be52640c893cf01d61a4c2f2875911f623a2197c15f00c9080e46e8494837b006c032804105a206f4a4c8df50fb630941df85e1065e229c40182031fa90efe475849916963d045a48ad116260b14790839119220c42197c0650bc2229c7ea82c518ce19e433685f709be230a152c065067a249c0f98f1d22920c7c2ee8c27065e30220dec065077e12120c8cb0d16a2457c54c8ade82e71c24a6b401b82e617cc03287b10082206445d81bd124e006c0c88b51145e2bfc24c8b4716962b447a08b3506862c4c384879d218e347488f8dd31e1e044c123828304221cfc483873d11ee200c15286b125461bac310419180ca17cc40c89270a1a28dc5b08ad5160603ac8ad8b170cda06440bcc5e1126a09ac38b81788a1b006c2f9806500822064493826b0b8e14322f9c065125a0e9c2f948b1836e129a0bcc5e11a0e19fc33d8da5145a0b640bc45c78bc2171c53488b11aca2bf2458c5e10f3a137c9c08d2917f217dca6b867f116129a6a6b8b068b8f1c2459e84df0b8d006e40c83d70c0601940de84951032121400d892722b213cc49a85e1032120660328927109a206472e48dd80ca24a41ea81c7037a0b4434f88dd0909293631e854c8ceb0924551466b8e3619ac2b7867494431f0c4a88a0c939308646bf4987878a0fb24b7cc351d1d259633c867087db0fb4338816f002d243e5b08b3d042a2932443cb1716263414588481f8c9219c41ed93988e7322bc0e1c51f0385182e3e187cb1026194c33d8f7e88872b245708a2115f9107e78788871ba6045c0c742ed8316182a168ceed00c90a9640187391aae23a2101c8a306861cec7a98afe82ab44dc306406580ca4cc402d8155038e0b44a9686791b5a0f9c414890f02e60f5c245841f1c3213cc1768f4b079e29a410182a482ab0194998805b038e05cc4e4828f02aa2c945958b2d06b70d0c6df42a58bc217dc26791ab0ebd05564b7815500ca071c2f082d12a5a19e46d683e710524cc402d8d850422110a0aac2d100ca36b4a9683e7051e243c4e4933100b61cb40b98b4916964cd420f8e191b5e0b249e2815485471e5c59a41558686071c51782df17f60db46c283c126d617a415282a302aa22e436189b70fde207c1ad8965130e161c2c5863102da08942a18b3492df4cc4032834300b524464b787cb023a32f246ec3cf068613921e8c25523450a0616f8281114d0b46032828f00ca071c16884852662016c1a18173139223721abc22107f63612168c065051e2724998806500b624440e381731bea22e436192951bfe10ec41c83d1058a2f6c5a38b490f220d5c16849c9a5a60192446c355076e2232185d095278e1ea429f415b8bc217dc26c85f917f22a5c453834b15d625e44e4815b06150f461e88064961325cc08e4b01888e229c38381f88faf) (ReplayFast.packedGroup 6 0x1b3c202809511a90196013804d16ce006c5b28a3700ca04a405386b91c9a0be2032c01b16ca294451b8ad501d644ac02886790626234c60585ff05921f3c68440518d7218c42ef93f10df619c4498940c809b01040138051293203cc026870729323094032404d94762cec26f804d11421c3438594a313ee429407640f3803652645238b4129ee2db4383804d9a9e087c10c8221153e2294547893700d2251c4e78a0721c6062c679804c80a3009c020805101e605cc3c8879f16de28ec14241738082009c02880f302e62dbc383844288af20e499c444394960196731806482e7010461290a514a205cc142841b8e0e02941f2d25b15050a1632585df15de1f2402989210a9a144466c8a5f00722caa079c01b16f62db400d87070f22291c0948e63014a0d0c45385e51276496c48840518a4a009c020805101e649ac3c88ad716de28ec075834314be33cc5958405080e07646fa828516d103ce29280f300a3006c5238add16da03ac3c887070686229c4f08e6304ea178ca8e8937043e0884409894700a2349436789451e0217fa079cc2501e50cbe31885df27e21c0c50093de81e742945288e6300ca2284451870700ba44341978ad680cb429452884e10c7624dc44188a6804f006c0208b0b143e2c0c5868ed715b62c140138afd09be019492f8803101e4cac07981290c6a029c35c83e504d60fd457d8f0515222a2c090911887eb24c40f38c9d1b3a1bf21f2c12915c21fcc9f98c8d0a0a20e457c861f08c625345df40f380362c1457e8adb1dae2c2c92a8b0309be497c4018d4f05b6287c56480f304d60efc452911f15061a1c0748f74877f2eac45391c1150903ce5648afd160a2b6c76b801115c24fcc1e589311e0e150a013c01b16062c340208b051616287ca138cc1004e01941d2867d0bc2383c8ca82dd01e62a441bd40f38036287c5858afb01e629ba1d2c6310bbe2c3435c8e4d03c63c1474588f1151620e488c89850589009e00d804115b63b5c5858b05014a2c0c6608525143e2b2403283a504d6076457d8c3d28762a4401393cd1505076649886d7067a39b44018e8b10722f340ec852a874b010456d86310bbe2c1476b8b03002201543f993f31262141441c8545099e497c401889b16fe0cd466c876a82431cfc92f82db1061019600d8b03160a2c2c56d932b19823b5c50f8075240a302c6f388d511e223bc3b6868705b22502020c04107ae0f5403284230b420d0c09042a18036125423684bb0745048600d8635117611b415084c30f62048402189cb06cd0a8600d842307b218d41ea83cd08da0e942f08d670d720fd415084f2874b1e841d2821f14263cf4386870b00ba03b21d2c8111eb50e8e2b182d709150106020834190aa1ee2020c01b00822d3c5a88aff168e28bc0328087214a2c4c1a08ae91fde1e7c8438e8905f618ec31a842300b2297c92d8be11b0a2c943e080dd07ce24c40f385a50292411c96e434180362d3c517849914be2c920b9c79f043e398c8528a51210e458c31d87b30de901060b9804100ca04a431a8423074a14b41d18087077e2c5c1768340877f05cc032842300820e9429683a3010e0efc8af8b4315ee087c7ad8bdf1f0e234485343bf884618d445d812905da1ae45588367054214140898b11058a48349fe85cd23bd0e8e00d8b65168253dc73183a2874b22ec42687b10db61ddc4d743a380362bd49d48a131eb62f7c7c3893f214e163416e80ec85f3297c594417380362c2c5868a1f00ca04a405388bb0c6a1ae41b382a1022648f2020c2f900ca04a431a804100ea05cc51b8df9162e029c1a0417380ca0be40208635117604a40b987b10242010c1b382ed987e029a0b9c17305d9010600d863511762dcca4380410f62048402194d706cf1ae4310404180362d9452386350ce62bd402087ff163e0d0635c82a085db01d4296923528b64f020b9c07511aa0ffc605867900722cb46d98ae480cb006c03281c700b60a3c056817308da0f5c04784f30cfa0fd446c417380ca0a3c02d817304d908763ce8b3482e7071c2f080ad051e016c10e82c505da2b540b98ad885db17848038b1720862c6a10ec01b290e37cc58f4065803622ec03284bb08da0f341ea83d707a6125410e8721109a297c25e848b098624c43d88e5d0d56200c67f85ba843b006c03283d307ae0f3404783d508da087425e84c3092a12ec0758a5f0916121445d87ed0b761ae4966833d0f6224c4324867106a616e476d946702e10a161a18275114e1cbc7f385e31545087645d87af0a3218c42ef8ab117fe3902032c01b043a01945178b4716a22b445a7834304da049459a879d010e297c8528e7b16262c9424c8ae91fde421ca669345127e19d2136c01b169e01d45a38abd1c122ba4a4a8df907fe2c4c24c8b2480cb006c10e80650e4221341368b6515aa3f540758e4719e62ca41fa8b17050a515c8958ba106261ae414cc6490ae2170a136c065024a2134390821d117609b414c8adf142e021c0538a5f15962b344c98cff0a0615c422b42998e4222ec0758c3f214a29447f388af068235a420d88a70bca24dc4a2863b0d0a17fa136c01b024a213445d8add29ee03ac25e8af50f621b6c3bb8f4d0d564f7c3f685ff256e208c4b24065803608740328a3716ca2d845b38ad500ea37e446a9195080a101c605872f1b4a)) (q (ReplayFast.packedGroup 6 0x50a49ef417b91a61a0c89f8681214a18ec329821f1c120bec450899924b62f843e580bd0d66446a023c01b008200d43398af527521fa43a188a11146521c384870d0e16133c6e290a90302011c5808b30808f037423a817b008d060600d84dd024a2d020bdc015059248c486540478036061c52386dd0c76267c4d887ef081602f422883c911e20c0c1544041806a0104023807502f60494296417b8ec229cc52f8ae5060a05b2023c01b008200d400a85ed148e19cc57a93a916620b941dc817b008e006c59887510fd505ee034858b0b1a160c39f918111421c343858fc90cca25e405e8812808f006c91f8a47008e03b41fe91391abe0dac39f80bf02f6060445283470b8211fc33084b108921acc55340ed803648fc5238a630c7601264c7916b0ef5011e00d8a4701da011a020c803006a1d8400a8475008229cc0248075100a204440780870cc60c14390865302da2b8c426925b1a62118c04189d70f96098c21d85a5002e1abc9ef81df23e6072a0b6c8110cc6203c36e89a906561b3c3298805043e09e46c2925b049223443e589510d662552024c01b14e64ea400d8be11b0a061c16e925b060a2bd423a88030ec203d40248b41100e162c2c38b7313ae150c9da8add117604b44b54041803619cc020852c81eb24c43d780390bbe3ee49184049803617b453186dd0d9e1c244d4873f2076133c02480f5168224fc02583ab0afe05b445340f58f5e177c52640ed8312062c1b940478c0a1a3201ac0ed04d62c345818015006a011c78280f50f3a2bf4a948afa81eb006c57d8b03143e2c2c05b943b187a23c463c86b11072091446982ab199e19e457c867102d20a6478087ad0e79011e00d87b116062c2c19e80470f3a03d44698afd0a1a0052023c0f500362c2c46a83e711a62c0c50f8761002a17b4498827d0e0a228c75e870922322a34426804713ae338c03f843b1ce500d6076826b160600541f6801b1e0a2bec5868a1f16161d84a1d8c3d11e200d445d86290d6226543108113072e0e4c18381f704b10fb600d80ed0f6209ac5868b031616005419e83ed07ea1e7457e850d11a5143e60391f313fd143633c8503878e081473643f5803611d450f8b0b0ec2234c3408683126223541fa82c905b231c46028af9160e2134023889d00fe12f62eb844383ca080a1fac65314b626441a584511e1e2a34155825887db006c07687b1161603ee4018075109a480a076c01b16062b843cf8b0d143e2c2c00a85ed01da03ec57d8f05287630f44788c79016e1ac441c824511a6235433c919f0ce205a413e82998e0a3af47458082848b20e400a8761100601d4402880f0e4218ec4fa884905ea2a3416289750d360fb207dc0ed15c22c3407a801b16162c0c46a83e70f3e234c33c8a1f0ec200542f6893104fa1c144518ebd0e124464546884d13ae114457c899328ae0d4c745890b002e079482340f580362c0c5858761100601d4402884d13262be416280e788a2446407340ed80362c0c570879f161a287c5858761002a03b457d8f05002250ec91f88bb025a31e405b8423138a2bf417a89d70f821c24693863a81db006c5818ae10f3e2c3450f8b0b002a17b423a80ed11a6235433c86810d0600e457e862901ea0b2416c8c711012465c16a82450e862be4583824723160ad4267884d0d5e2b2407d861281eb0a6452d40ed80362c0c5708b0d1616005403a8811101e03d446b801b109a200c23a8a1f161617b449880ed15fa22ec09683f507f2060c0c38af9199a25ac56443f592ba0a660b98c8c81eb006c401847515c2287c58585ed0cf2234434180390d9e2bf44b488bb025a05cc56480f5191a25ac9304173809605ca13ec18b0e7a3c0416c88e680731ebc31e80391d6a01544ff82731c6a09b619a801682e7194c367897f12d249e467040ed8bbe1ebc44a4041824a01d2013c3dd11564e3a00ac027079a01041eb83d5002a0f642d0801b079e1e4c383846d097605cc2f285e301da2f7c10c881304fa088413686850d9d09f634385fe81db006c23681730bc61e4c46f8811101e398c07641738f261c1c54f4015804e0f3402083d707aa00541e7870706862f6c0e3401584fa009c02083cd07ae05cc00d83cf0f2a130c24a870707ae0f5423684bb114e178400a8a5f0915005600d86b908da24c436b93f110060052142c9310dae200c8ca88d30d7219e49f8427d804e20b20b9c3cf079a20b40b9426d8bca1ecc2ff417380360f5423690a5003611b438384e107aa294425d8ee70bca178c3678e631025025620288d4804f01040138aff168e09f404a8b51051e09b204ac01b145e2bfc5a78b490f22021c5898a6b1696029485283e500cb05dc33184071d161ae446b89d312c90136035863b13aa1fbc2e784d30a0e14a2013c027051e01046fa81c70bc2359402d402780360104013804d146e2d945b38b5f00ca52640438b17012a2b5405386350d72297ca13925b16522a2c49881e723be0fd421d86fd0bba064434a831324fe3a2c15b833b1ed60bca04ac01b16ca526459c8087162e29445af8a3701d61fb435c80f302e6341c04a86791bea07b633881eb82d23a2c4e94173803603ac5b28a37114a54746b484050c7624dc0f581ed1a6e2d8454d88d30cf20a62079c68509b6378a04aca511422341c9e788a709a20d1c1a483ab0fde) (ReplayFast.packedGroup 6 0x294523936511de23c40da87c3141a0d0c72c81f2807709fc0ff803b000649ac00a806515ee087c0b68b330c52038a0b6cb6f15ee087c6be88031f8249ac8438087164242946128475126205b433186531346096481d8b430a4e1f820b6c68f054e0d4c07ac3cb02f5019601d827f03fe000c852926b184a021c00a80f502da09b45718ae500ca0ffc3e88a4084db18a48528087043e038c5878065083505b65958aef093633d207ad0a524d630942f6893102da1c1c0528cc104da2f3407a83cb02f6200c74588d317ba23540bb88e704320d8c0f986ce84db18a485281a303be1b1454186fd0cc61a3a0bdc931179a225444b85d704d905b6314893108ea49ac612808715de2c6410f825905f60bac0b6817a84ff07fc01d800324d6005450f8b0d1dae2c145708cc11fa24cac13f8af90c520aa457d82ab05ca0bae347890085cb0b9c50e863a85572bec58680a526562b847e88a1f0f9e3c1400893f3187a02dc1d286b513cd0aa600a862900062c1476b926b126209641e587f327e6141441c8a7924fe060430e88a928ae48c43008596854f24c4347835322aa0f1c3658a01002d09fe5868003160a092e7f58ae081eb24c407a41ff8076000c00a85ed049607fa127c63b09122584a50424b80ea37d49358e09143629ac57841ff80ea000c5868b05160e2b84902930d11de07fc127824b24be298446a8bcb11e20eec4d34259865e48c4350881d0676010436f8aad179903d619792930083177c30c832e8077006c0018b6d0e0e2dec57a926b002a1fa401d801b0f9e2db457a93a91f82162c38380a51852200c58585ed01ea2c7c0208b3104b248fc34786b913a619c212cc7bf13e620541fd8327156a28c4033812f04fd010600d8b0b15ea2db49d48fc10b161f3c07a8a4708ea010207ac01b148e09641f88a628077006c5b6870716f64d9469c40398c7a1ebc2ef803901ea48c417882eb113a27fc0ef803a85330d1461b42838d86351a001c00304f3005412fc9190d3d09661f98a74848b006c5988b1f275a249210dc451124623ca0f9c951114d07067b18c3f010e07ca07dc62901f506f62248f508157006c5988b1f275a0d141f48db91e32042c3e882fd150e26841944003800602aa05cc69b130d02ae00a83710d7218a434788e4808b04e49384041868615fa01ac6f920b21bf428f85dd03ca13f483686128007000c020803500362d949aa80150c5203ec0e04035800601045b3803500362d9400a80b90c5203ec5b0801b16ca198c4698f9d060a496c340943d0d6606f2020c0030082006c01a804516ea292c5bd80150bda055410d8b42808301040018035015600542f681550c5203ec03a8b87144e2c8c596821b8f3a29aa07dc7b111b622ec4268f4d0db61ddc95b93df23e61882055c041006a02ac00140ed824a2ff43158c07181644dc80b40aba14a02ac3c7879d0cc6005419e89310172234c46a86790d020f9c2818a2b1746194c31d830524b61f2c2d286b3036e23bc2538839131e07949018e8b167902ae852866314e6005419e89310172234c46a86790d020f9c2818653117604b431480ab0d621acc35a86210f96332417a801681570cf43d888ef11e620e421d92030eee02aca27825f050502e63d880fa8083000c01a801501da010400d8b310436006c45d923f0f6218a446d8c3d0d621acc497862115ba044c68c8245060a1f2c26b83490bd2533484680b9114e08441f4825d290e0ad458f424587f60962020c01b0006005410d8003006a03b4020801481e3043c00b404180360c1492d8343148e09ac3b0804101e248c4164881d290e2dcc39e88a71e4208644a8841f13361f0c15385570fc503c63d885030c52236c898860881db000c01a801501e2006c076821b8f3a05545a040ed80362cc43d883570c5222ec0aa8b41187a1ac430e892f0c42141456e81131a3203b42c585870a5105563d8863d0bbe2e4c1ac850f0f6d03c64018040808f2ff4603862b02a9010600d833d0f6224c4901889f107227fc0a28da28007006c01a801500062d945b38041008e01b69aa88d480cf019c10d83271e2a0dcc241834903aa259c0784047808e1e3c036852c808f006c23a8aed16ca28dc04388d3162e19e4340868311aa00e41f3840516721b7432989a912fe49e445d812d008e2b540258ccd06d240ea023c93103ce411c4e2404180362d9451b801505f2006c5b280750e42200c4268087162e515c6989231126218a409693df23d6005a001c01b006a00542f6804116f6292c57b866f043e198c85290870dba1b3c4d489b900062e1c70488d30e8638a481d88a30cf2133c0258dc515be0374920400380362dec57b90a51496421c33186cf043e000c59983ff01c644e41b5873f0756134c31e8b428007006c5bd8af712062dd4390884d10061fe42a79087214a292c33186dd1352087c2f684752076000c0928b428007421c85286630ee625ec3678087043e24fc02583ab000637141b5895111a23f22020c035002a010402382450f1e1e7c296806d170e2b9212cc2c9044228c491890a701ba196c3a04049a47e0122036c931007203d4918806d067638d44ff8cc9180d09162f688d30cf2021c89f8b8711aa29ac1f3817b15c62b94578884d126200e445d8629025a00dc0c093a30c421be428f93c70bba13f430941819262))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a2a032c065002a17b400183d509760f341908a6b090900d645d8931002a18a434786b906e22ac401a836680cb000c24a849b002a18a400183d51262019425b84f30442025409680fb0e42213424e4095879a12dc1908095079e234c3e7832109761a043418218896f37e4190449b802a18a400183d50642200c4988065093604b407d8721109a021c279849d9a6200dc041945727be0e7c0689231093a1bf224dc01500060c841e68065101e20441ea849b096e0ee41e787cf079a0c8425d86630433509c1a18707043112de2ad832089370f341e787070642203c40887cf09761a0c0438343284e086610c88a680cb24c4314868f02da1ae403286fd117619c48e986208913023c5c34483931e38c43e044718006043e1ea80870641034639088bb01a21e3423886af256e06dc087401b803612da0d4c01b035111b600d86508873006c21c4265803609920d6c01b0359118600d84f4886f006c82e443580361d42217c01b0b89107e00d88608837006ca79440b80361fb21fec01b23a10fd600d94e687e7006ca7b43f1803610da1f6c01b290d0f9600d947687a3006ca3f43c9803637921e3c01b1cbd0eee00d8434875b006c62043a580364d921b4c01b26ed0d8e00d901886af006c9da434980364eb21a3c01b0ce50cae00d8e168653006c86043278036291a192c01b16e50c8600d846c860f006c598430380362c2a17dc01b15b90be600d8b4e85e3006c5b642eb80362dea155c01b1681091600d8836843f006c5b2418980362bd20a3c01b163d019610f81eb036e1b2c032406d80360f542b5846c807720446a64003803600ec5b28003051e01d4036815f0005030e3478648800700ec0018b03028e006c3e7803b00062ca45818b65146e33d45c3858d272e40bc0c482db1535000e00d824500762d945b3800301863eec6fa8b6100ea095a154c0750cc6302c7ce87dd0d021b3c2ac86590756229a12bc8ef11a619543ee40c3800600ec5af8015018649ac0f9947c8187006c122893100762d945b3800316be2c0c51b8015010e198c58b908504b22ce412b86b51faa509c16f87cb0f8625b413c85e9114e2a24a1e86810c2e234c05e80c306de1da492686c684f318dc38888ed0721095e4988259167208845af88ef11e620e421d81d906460cd419e833b27be2bb4918905904a21f3456a41d992620762122c003002a05b6498816c843f060c0f5927f28320f7c15b835d00fe15c434d800484330d0c38386cf0dba25444cf821907a107fe00d93ad141609120f6ce7d04ae18ca0c1c6971036290a071c1eb07be2b140db83c500cb15bc321404d878a190a01dc27900ca00ec00180150bda01340c187910e0e30942af81ed161a2ccc5c38cf5101e038c92188e681c71e445c3880f0e0e157c33186cf0c52038c10c81fe83db1e4413585ed03da1a3c0fd8afb010e29ac5878b2d06a607ac33880050d621b2c2b888f3002e0d7419041fb8f2230a466087070abe0244019844b016e0c9455740918f221c1c0528c291482024420189a903f6235a0f6c7910e0e02946148cc10abe0b941548afa83070134032800316de000c5dc8b04820b28ec52f404d80060054498816d03062c3410f81050076019400a8a4b0e0e1e440438b21036218a40f98b431a4e07b43fb804c83db118456f404d8e0e1b3c0f690a3114e0d241d5804d09a6141c2aa84be83db22940f64183843e1e44082803b126201940018015184a05b43c887070abe02940c182a98cc60f920ecd339073e177415e927f1965060e13f87910e0e02940ec8af903622b240c182a71505060e1108629126205dc34188d707ce061c0c181810262044c310861f11520f6c9c98596854f1ad422c88f284ff09fc1fc8a1884ff31c43c88707014a2a0c136c4511429087e082803b067a24c40328003002a2c14043821f16321a3c1a981eb179a19c400286e90d9615a46f4421f80ca000c5b78b05020a00ec00a821f03b2526210fc087163206c456b8663214a28ec23a81d9167618a410f826d11a61a043b9863b1306266493c80de84db203c398863b299a266210fca3b1a4e087c36742218c523a2c35281e508260604444421f94760d0c45381ed939225420d8c931193a172493f410580ca01d400a8629020a234c33c83ac820b00ec19e8065000600542f68a3b160a2da40f6800316d22c1451d80150c5200ec19e80650bda37d44988a6b18161e3ca4c86791c6a041441c886d17960bd432c81b083db01d453590a5181623543c79499157e38d42c08839179506c603a80872146229c8528c0b0cc60d24340824e82db18a434786b920b2455440f40658036000c5b687070f222dec585803b04d60054614806502da006c59887cf161606c410f868f0d7207b4055421f80362cc43838791014a30a45858a47247e1f0c0ffc9511ac906c600d87070f22291c1a382191fce2fbc1b58bdd0e7e061c217416d80362db43c8870716f630a4032801b0c5207cc5a082eb00361f3c5b687070f22029461481b117ba1cfc49f858b24b6006c52387bf0f8627cc1d5816c8363006c3e78b6d0e0e1e44523821924b61e243e181ff12f6254403484dd1e02229c6f981b10b061cea0ffc01b044208645b68707148e1efc3e189f312a2205445386ad075507ce498832f25261b5a0b6d2651029019600d8b6d16f6) (ReplayFast.packedGroup 6 0x3c61da84a281671e9438c88bb0d72325c0598a5d01e205bc1a985930d2a213440b897481e31e9438c882f067d02ce3d280b30e32325c35c83711176454c00b816f06a6190c34a831326ea32a49f440b391761a3c31491ad0c11018e28b804500c6000c3d2871901562b2457c82c508a22a345cf4063808a018c00187a50e3202ac05982fb060e051c1f4834519e60db417c80dd0d1e4322059c04500c60702055c8bb0c6a02aa031c063028e0d5c00187a5126202cc17c834506e20aac35c88bb1ba63c3c089824706ce189c8c483a70c6a141441c89ff03120bec47b81a30f46012c12685a9141102ae445804306cd018e00183710f4a24c405983a301561c6464b88bb08ea021c3978f9d14a2303458887730c76194c4c1927924b6120c182898f1516018c477843b128603c457187a3209214a456584cf138a339c78b40f19262061419e87d52456079467c8c1481671ae445d868f20b218a486488db06ce1bf49e381e5234d02ae001804d064a021c58d404d8f4a2a0440b9353016501160268321008a122c24a83d50156000c2938488808b011402683cf092a0f54055800301e20064078808f090a0f5c35c852b07a603ac38791e50fba0a7c2a786490cf21a5418985f919524c7445291be82671c3c039c8d30fba19e4354404d81560114001804d16de2d4458680730d720bac5868b3319ea19e433881eb16ea2c341fa83430be22fea039cb6f01e2080c57b879901e22dd45258b510a1e14ac5a18adf01d6012c7ee9303058e412409981a714121f2c3e1850712760eac5fd404d809a02ac00180730a4e0a869028a7080e72c1400180f1160e080c1de8ae0809b013403981059656041417840738a7a013415480450156013429e854307722944a11820b07fe2e1c03887d109fe2a2c50682a111da16bc2d9870f1f3a2adc03987e48417508c5288a27165a082c9b4454395862c9229ec0030156149e40b81eb0e361ae433886430d2a0c4c2b88975056e0d7441c91f0809b02ac022800301e2080c0268aef05e22d240788b69147611d4287852b16762b5c528872f1f3a14f2079cae9077a2d2a078c71b102e26740db80f1179a0d4c348866b0625013623a80ab008a000c2878527009a14ac10180f303121e641b440f394a2018410a834306da101407988f915ce2bc43cb870f24b609d44e340f3877a2cf456c80f30a7b4124329897f24f1080e0c287bd040649fc34a8ca905c114ae35c893103ce477c31a86fd0bba175c189927f036e41c2293c49915d20ef45a5804d8e36205c02640ab8156145e17584dd161902ae055806c863b1fac2bc40ab863a145c18180ab04d60eb228bc31d233e145c5828afb15f20b1428cc44119ee114c5454517863a14260438455981a297c587431d8006145c287831d160a2be457e9205160e1c3c3cb876d0a12115218ec0030a1e145c022831d05e20be41558147074a0c943878797068a1dbc1238369074f143c49886b90f7a0cf428c81e70c6a0e9c37e948d0625146602b82fb237e0a5a22ac8ef11e2114c22a8a0c863b000c2878517008a0c7426bc08716322b8c1de8b1a863b24c4001833d063a200c65481e509ad0c7619e80030f7a24c48bf8f1d063e0c749158057052e08441d18087058a35a4565450f92621ae49f8850f0d2a32a228bc0450006205c2878517160a2be412587bd1191145e00180450a2e0bc40a384f5102e24c43de917f10720d5c47845178006205c28787cf12621cb446487bd0746021c5288c0d16322c4457185170cf20c4c46b88d305920cec1f38a9b0dbe129c508843b114a2ea228bc7bd102e1c6c35c88cd0c9219c49ba875d14da1fec42988791bdd143e49886b927e2245419d8312808b011400144fd8f321e5c57340458d1e1aec31490c90d72143427e86490a0221941ed8231008a187a286c68f0c521ae440f45038196244c88145019952065444444fd8d1e18a435c9103103d13d67f5818889bb021c5904203867a0614498927f121232a40f283170405135e6fc8d2b0a55134e40b817a87fb2adc31d868111a50ab65408a6d1eb901360f582ad082649fc4ba856910a60132156c3fd055a0cd41e243ad886a0eb225fc67d0bc2341c053421581d60854238c3bd158d0ff60f582ad18321b2c1e28517036e214c82543a385f2021c589420b8e5e3e7431d8343284e2fec4a088c7126d03c60f5820b0ff61fe44ba894d057a15bc20980f0855b07ac32185710ade0d7415642a9860e346c19242a1960e504c16b8b2c83e71a6c03f413f87fa036a060c7bd102e2fa445a835c80cb282c19240358f7a32a43ea88c5027d009e34d869700fd005631780c11d225072001c003002a2464238856109e5005601a806500060f541508003079a005449881f308e2009c27941f39262130c01c87a107b100d6001849507aa0c8425d83a300060c841ea8065079e00541e6879307b21e542618707097639b441c81f3090a0aa401a44bd90fa1bea25bd4570a011276393857280cb000c1ea806505410abe4488320804f005409681b7117618a43d881550362236c15780270c421a8435284fd20da183a157c7b1067a4f7c66b85dd28c9009e66286fd0df207940ef85dd002e49fc03f82af004d126e1f08fed219108660518851073d00d600a803502d902564268931067a1ec472e889d097a)) (q (ReplayFast.packedGroup 6 0x11d4036804500061cb405181a30fa6117436280b302b2022c17d83270556062417c80eb0bc2341c9e7867f09a23f740eb90488117000c3e981df12621cb43318061097e2d2407987cf0116064c6aa408b966a2ba4568879711ae234c202808b1535064e22e81df1262177493f833282b31b140ef89310c6a048c8ef86fd039617740c9846c81671b140ef89310c52277437e86251559028e072847500da0114001872d01660c9c17882ab0f2e056417c85e10ece028c17d80eb279e13440ec81892092012c7ee9061034e075e0eb8225075626020ecc7bd09a649f419240a3838220941b480a303b1056617882ab0f2e18a40ab841102b20da2059c0e500da0114078824b01662b5c0178b48816701840018237126202cc26981d9102e1e3c10c84bf06462cd4574942d1eca2b420eccbcd1262005c0db8335088632a40ec40b381660854895424b926218d40f38825066a411c4f783e70dc508de24c867d0bc217e401487c481e324c400186290822055c0c286a5246232a419d81b1050a1bcc99c883911e210ec07841b19262079c74a9047094e005c9ef848e830b18a42088931198a183400b81b7066a050c07841598c5224c438d88170302134c0668bcd02a21be4449839e82af18a420889310f7a06c40ff8cc51f5618340db835d19a50396001806d008a00fe11887bb1262018c072815700aa00fc09b927f092e482a0abc0630c621aec3dd85df1262152c2ec851508da005c19a8442826f24c472681e7208e4f7a072c0630c621aec4988185067a39b423681e50b7a110a059c49901e501b6036851701ca02cc0d18045026e055c193830305e20c1c1a4834505be343414c83e508a642140f78159154d055e09b80e5008a000c3968237143e055c5824237810e04de072814715f2288c5878f6305ad039628b80b3008a000c39680e5143e0c0c5828af9026e2bfc33e823115fa1e5c81a88d304ee235c1fb83f9153504de58281df1262000c362862913ba1bf49af86a50e363fac3ea8ae081cb02cc0ef893108ea068c050804500061cb40728345046e021c19382f105f2178411882ab17b61c14389870f0d8a0c943b38817044a0bec31a81230dfa187c00d83db026e148a112c0eb279e35a41b684db05b2194c36e897f131a075c82482248463077c4988230846f077c498809f010e0bc431486c513ba1bf43529231067613d465487bd0faa1c6c78e40e5828e039417a42318bbe063e362828c81cb051c58c81df1262028400186bb0d8a18a437e86790d4a48c446b8ca906760f9c0728cc90716187a059c0b300d903363528ca9246224c438d8bcd20d6175c91780168167011400180b3019a092c175818f060507fe314923106761a9465484d3113e225c6318f1d04621bcc8e3831f00ae12a47b582970769063e178814708a642140c7830703fe48fc4f5418f85e2051c1a28679046e0e8c2f08bdb1a0e1c4c0c7423785e20aac3cb81470d4a48c4654828107ce0cfc49884d3046e0da2140c6a5195218a41a2836d1bd60374108860f05521d1c22888f1078220e47ec83a484970334059867900060a0450f8b0d160a2be457e879711a631b413b880315f62c1c4988bcd0c9e092a140c28109b908c69188015046222d444f8c63177e1b64657861e850302cc33c804505024d9a18bc6a517ad0b1658c879716210a060438280855324c4352923117ae183c654833b1152227c63186d9195e1872140c9310cf2000c58c82f50d421a9491888d719520cec1f380e505021c6c36f87d5050b0ed42554281846e135a072c93103ce442c2538ae308760b145d440cd80061aec02280cd05d62c345908fc716a1033600186bb008a0334193830305e2051c17c8281060e0d241f4847f08fa17841a2836d01ca37cc16f871310d6253a140c6bb05f217841a282f10f76134c5fd8324819b02cc33c8045019a2c149b380030d762bfc57c8a1f0f7619e42698b0704ee1e641428ae084ef234c46b83f908a61b4a066c087019909363dd8276819b000c35d810b0f76134c26b8d8b0dad02ce02280030e5a02cc0668a1f161a0c0c5828af902af2bec2208c6d016e1a0418e9040819b03340598045049a0c9c1788307028e0d241a283d102ae42142298f190cba056414087c2849b02cc0228305233e432406e925c816702cc02280030e5a24c41268a1f161a0c0c5828af915fa1e5c22982a915fe40d48ca8e0f07ee0fe43698a9a855318a43048fab198a13e42b982a926bd09360668045000609341788147068a0c5c17c8bdb0e1e0c94269833f8f7a13d218bc9310c5218247d58cc509f215cc15483251e460bc2126c0b3008a0934182c08705eb288c25f8b12849b24c400186290c123eac66284f9002e15cc17a82a9010e2c6458887970cc60932154c0170e36205c9df424d94462c646958b1b0e1e1b4c12b40b380061aec022806301660c0c57c8aff03562bea087d35d05d5042e8fc8146816702cc066c4dd05d502ce00180630c620114059810f068a1aec3dd85df05e20c1c1a482f907d21784085847f0646073437d8bfb064a205c5e680cc821f000c0318508816711540a340638c62177c49891410df207949ef8ca9066a2452022c003008a02cc03184f300c6043a101c6b12111018e00180450166018a0cfc9310d2a104c18b819e838324c40c2927f1939) (ReplayFast.packedGroup 6 0xbc23a872d009a0c14193814705f20c94032806705f605e4000818880cf20ac3628231013e1e9445d871910be18d490089af09f621cc66887850eee4612032c003006a1e94017830505f217840a3834500ca0bec07585fb237a35a2032c6c50462077c04f89310f4a22ec31a89af0dfa4b940584035805e24c43d2892b11761c6400b8c8928ce53bc8a9865f1e2d00be49887a5125622ec38c907b005e27fc00b94530f0a0cd48a9830f01960ed41f8402f8c5224c445d87a50e32077c36286fd0c4248c418b81c51ed5005600a83d5092a00bc157848a805f00541e783d5064201b40228003006a0f5c032802f07a501961eb85e10686139445384850e0a205c0a8882508ba056201ac003008a01b401f8931002a0f3c24a83d509760c8431480b308220614242808f003200d433c86a5246207fc654833b05921c3c46c91e50fba101c14f85530ab20bcc36783ab04221d4c792836e806b18a420880b3126243246628609002e06dc27c83350286110c9ca849a802b022c0228065011601140338015006a287c1818b0515f62bf457f867d206a235c20081b0806b00540458045019a005403380350346022c022800301ca0c9c18382ab05f2178481a8767210a01c417387c312fa268431d83fb01fe0bec09783ac81ff4f3c5338cf281cb0394a6284c881cb289c25f8b24818312fc2644015811601b40018629002a2c147828a0b11e22c1c41c871b102e118ca2b80fe802b022c08280350c52019c0458045002a0eb41d8908501820ffc27f8a5e818313f402c81a316462b945cb8251284e295c6ae8f6502264ef45664015806a18a403386c503460284045806d008a000c00a80c1060e0aac21a82fb0f2e23cc3598071027e1f0a060c0030f7a03041ff8cf511aa19e44018fab0c1a244ca5893c70c3d019e045804500061aec03380cd1609019e00186bb0f76177c01a808b008a019c1818307075a0be42f083270346075c17d8d07068619fc67988a705be0fec389908500e2182a033c0030d761eec2ef8035011601b402280e515f60704033801083832bfc2f0867d143e1cb40eb8ac9238217dc46b88d31a36055e2c584011535039600186bb0f76177c01a808b008a07041ff80e51c1e055a033c6310d761eec2ef86c5013e07740918e990df6187c00d843900ce0cdc29c8a6d1ff21d6c38f82c281cb18c435d87bb0bbe0ffc46b867d01c9075e31886c503ba048c02986fb0036019a0e0c6310d8a106c59285e11a0e2b340ee81230df6187c00d806700a614e46c582d080cf176434c8148806b022c022803500cb0bac5868b3307fe235c33c867d16a218a430680dd07e900d6045806d008a019401a8a1f06062c1457d8afd00e2019c57f8e0f206a100417240678006061415040358116041401a8065011601b40228003075a13f40e08663210a075c03084bf15d2019c5928b3504ca0ffc038923f08561a0484687cb0a0e254a0ebc18503260ffc03884ff0da2504c16b41858c52205c5e6818508c603fe1cc87e706ea03fa0e0c1290382019c33e8cf5144e029a0e0c63510ca0b240c2819307fe235c34084ff036301c4172419395ca0ef459641858e362f34a2b403581160414032808b00da01140018035060e0aac3cb908500e248fc17387c312fa268409782fb027f0c1c91f9085064e10d449988f30686045c16f8278825f0c1c1358129002a10d417c8aaf068634540ea403580061cb401a813f210a018425f8ad1164a2cd41328bf307fe2e1c03887970d021f0417289b5139e14d416d85cf06e604bc273413f806a000c31480c107fe037e3de88d711aa19e44018fab0c1a1824462923901fe13e497f87d48183000c3de8a27159a2c8c3cb83431cee0b7c842942724b61f0c3c4898310d2037c388863704f220e46ae839109223144089843b0e36205c0608083116a22ac09f4035800604a400a82ed0991005631a87bd0a06005435086a509e200d2032c08b00da0ee402280030d76019450f8303160a2bec57f80f18cfa178446b88d30802100c0389085247e028e17287cb0b16160c4bb8df680cb000c35d808b008a019406680f1075a000c35d80a302af4e7459240f181e21aec0ab82f906b60c920abc1570cfa17846838acd142e297a0abc5df0f761aec31880e5164903c631887bb0bbe1c6c40b824d179a4aa43fc8899002e16fc144854a81cb28bc3318cf5170e01c417386790d02200c55b863b16962ad495481cd27be1bea032c0030d76022c0228065019b0bc45a494c5165501960018045011601941d68003008a022c03281290d76019c051c67d19ea46545728803077a50ac38d824d179a4d8a033cb25145e2ba41ff88d70d0201c491f806705c9019635d87bb0bbe248428a801701460414066843500c9033626494c50415028e40b92a88117022c58682eb00da0114051845d016605645a8802f15bd028e0458003008a01b401f8b43161a0bac49880a316a219f42f08d0715be079c0e088250ece28447bf85f715ee411c268834307ce1f1c1b540a396de2d0c3cb89310c52055c0c2841115ee1a9491880cd19520cec5ba81b10e1e0a143798778811701b4022808b0606287c23a83b9000600fc57e80e508ba02cc0ac80a281cb0c0c001803f15fa287c23a83b901e2092c051caff159217847079195206a47044ae408b81ca))) (q (q (ReplayFast.packedGroup 6 0xe00180db008203345af8b6716522c5c5a383ef0696383c28c40cd81b601047b18003019a2dbc5a88b2116661c1c3c883ef0696383c05b82750abe34cc1e083c3034a3b82066c0db00823d8c00180cd01d628ec59580d7169103ae06d8041019a1e4461280ea819b3d8c58c8a23161e1e440668fd126fa02dc8668a40808301045af8b67162e28dc075c0ff018711441a580eb1b4d0106001804116de2d445258b210e0e1e44061834b00ea203c13a88a70bc21ae4082810b1686457c56f80571a9e04bc0878af68083000c0208a3b16322d240888c71018f031c0534111963211441a5824101d72a3463c80ea808333040888791184a330413f804100ea200c35c932b020a042c02b812f079605ec0d18451151504be000893100ea0e6c19e8cb7052a444c060411181961c1c3c8855f184a11d40018b1304ea04ac08888d311aa1a1c52d412b8196383c095912a82230004065807510061e4438381051622137c6a7810b1596015c0878ae3077e0cf465b845705d1043e10b80770e8a28f2085c0010d7224c40f3839d0c6a0a5437e410580021ae403a89310c62177c118832f0e02030424f829481d7446450640e58d2a3a2a06bc3ef18da02dc3428c711e3236e43e88c1b08f9031e2f0867d225635d4070808081871c1c3c884e111a619f402040c1900601d45e6889a80831e44383855f11a6235492f83f9157e136431d8fcd09dd000e001804105e2051c27a82ea8083000c9358c2500822dbca0a8b2116ce2bdc3f0847506961c1c1288fd1175207b41ca8d39114e113c2da84b9018e295c3e1842d10250106001926b184a01047b18ead0186039407f80c1282e0fbc32b8e26818700049b788391d5a1ac493586290e961a3c9708609099e03ac06b80c3109e406c2b8843105820a2c0d6858881d72c645718b1715964cac9be811915150106001926b184a05b4020826d01fe2bbc1208c8d06962e247878dd30d662a344fe8249022e1f2c790886a808300040b6847524d62c645718b1700820224995908504a23f440d182311596295c7b28b1081cb49ac6128b1915c62c5c5878cc126563f441724041800218a43a58b1915c624c41de8b1b1d162f340bd80410795000e00180db85e20bac10f87070f22051c1938453014a0d2c6d38f0f2232229c12a8a2081a7000411a822b24621a8a046c001067a02241cd862905220d9460085dd0d420d7c52c81df198a4ce48e382928007000431480e501a61d2c046878f293205742ef82c900fa1bb445f8f6300061f7c5b740038182036c51b8c6d20821a0c340800300e9036e1f7879106960412060ca27165609fc594408d819618a407280d3184a03ac5b78b6706961c1c16f855f01b63d8ca788b33011a09541f78c6d180a030206dc0db000103ae612862901ca034c07f8b5f01d60d2c22883ef020b34cc0fc40ff84da09fc842919106961144787800905be0c42075c0010c521d2c5958241073624c410d86b10b2e22ac210853681cb00041358b1914462c8458b81fb161e036e044833d01b6182433c923111a6302c21088030dbe49ba06dc0010f220cf41cd8707099e497c39f880300ea084436b82932036091c43782432619035e03a8df50e764ec2069c0010c521a3c30492e10d72030c028901a81a31a5c84540cd9632288c59081fb162d032e1b0800081831a04341863b136e258418040b18d221c6c4108569133a26aa04ec6b90626213c48b40738d6201ca045c0d1057a0832043c0331a4101b681888ee80cf543c3954065856e0c4a02dc6d300e5013648c8855002322dc62e817f12090006000891911721b0c616800100b600441478325038e0bc438780650099004600089190ac2004402d8067038d00962ef8025031e06ec92b406780ca021c085406584be0002026d4d705f101166548bd100fd005663092ba8023057c00040038f9e2a6a000c003002a0114000802f009a019403388bb0d8a1e9452e8011170a027c38c8061011601b441c8785230a2f52045c2eb097e2d42036c8f1018210d2033c003002a0114000802f009a01943d286c5170a015c03383b3045a027c0368817195220ac742809d107221d4045829d0eaa15da04ec1610d560d748f980db03360cda036c057076608b445d806d10722134045851f013a189c84a88b31ebe389410883e1086e0f9c7078aff09922d42045c35d23e605ac06d80dd022206541fa8a95039501b63d288bb0d561ddc1ae816b23e6036c088807b09f635e2033c003002a0004017804d00ca1e9408788bb0e3242d43c282471ec652a2032c6c5013e1e9445d8719084618d40ee8123135e187c972805f00b208040a4918921ae067425e86fc809b000c3d2892b11761c644ff80171912519c7f486ab22a6518400187a50e32013441584fb1e2d013600180358f4a168c44c402f8f4a22ec38c862911b600bc3628621037247cc5d887a50e323d7c18b8888805f52fc3d288bb1256519c4ff862911b61c6406980d70732432431086d9177500060228015000600d4118802f08ea1cb40008a1f06062bf457f867d0bc217e446b8187014e17dc50888d312ba0b7447a85750e2e2a6a000c003006a1b140ef809f005e24c43d2892b000206dc3e9815914ba0ab42bd83b5022a0f9c209927f0bba54940268ca9132d013646b82f91c3e0bea000c003006a) (ReplayFast.packedGroup 6 0x438c93d281db00042ef864b0daa0e8402994810a9a167c12240df8002177c3d7864b0742014c49092f304e6144c06f80f9023d037e4ff92a7002d035e18986bf0c8d033601c800281431ebc4ff861b1c6a0ca419a833b00fe005c2cf85d080bf0004736820524dd00e65c2842927bd0096000803901361b5a009c47701d9000e00982f1000602841e44003802602841788003051e0c940a381c701ae017c3de834b004a033448c88b90d861b34087405f85f60c1c1478325064e071c10f8791004a0aac1a5843d17f63c842f482c700bd035e000801305e2000c14783250e1e071c1d080d704721ef45e484b3196a0e245eb82f9083e2f6a06bc0a100260bc4001828f064a1c3c0a381c70696037c06b8bdb05f1037e00083a11232177c3e4864b1242014c8ea854d0982520463085d3275d03366df82f880bf0d2c7708393023218da009c0010006037c009805f02860b1448c878f0142071c45c86c30d9a043c6e48159100603343cb91951669017e00180a100be0092009c00100be028406f8003117224643618025002618a430e874b0d9a32a41c587e68027052c00180a100be009414781c702ce004c5a4867d282d004e030814d01e205ac63683ef0d0619f408b8b4b166a004c55b82c70f8105ae5968b2508362c8c38781bf0bc2470447a85f682cf000c0e38b0f15962c445718b13152219f42f085f9206a383c46982a50bee038416e87f103ee07c49a2414b8002000c050805f004a1b0c48c88b901be0a3c0e387bd0d9a043c6e48159100603c40a58b1882b3000436188b9215a52c438e94890c4e38448f9846882972c3c58d8b1116262a44387867d0bc217e481a8e0f04ea234c9c085f705ba1fc2087c0010c5218743a58ca92961017e0a581290142037c001828f038e1b0c31a80d700be043c0b38a3b02b1059e00181c705ee083c57493c51885017e00082390f7a0e84259805f1b7905660538b48829f4bc4000414b8002028406f80030f761b5435d864b0bbe24640e386c329da052c2cc819908d905360538ad0827f2fe4053410f9446043a06fc003051e028403a80df027d00963618919004904fe00181c7022303c48ca8b12821f029c58940f191a6410420d40df84be000a06bc0010c82246445c86c325b618743668cae819b410459540a182be000a031c0cb162e157c52d40418a0a10aa001c00100820bac031800306c6258c1d2936e808300040878063000601045b78b2116660fbc7b1834b17522bdc7078b5117921aec314874b01be32a43f380a10d8a30c41c5861c8083043c0318f6300822c64595834b07de28ec0668b6911ae23540df868110b903363e781f88083018c7b1810f0006035c08880f10082044439687cf019903c600180631ec6035c078811180022c3c1a58ba914162b944b18b2c81af018c7b1810f0006044409f804100021cb438d881712c6370c06b8a2b1876286a09fc111027e34ac625413f8002288c08880631ec6043c001871b102e258c6e18ae302862c44097cba926fa486445188a5069a0d3c5148847247e29da088c00100c63d8c0018b0f06962ea4572896326d101062208041208231b48428a0b04da114c3f5858d2885033622083ef0082383c8208c6d145e0332078c10f144603c4589410f8002018c001810f02222dbc5258b2116662d447b1834b17522bdc4b18b750e1e0d2c1f780b717f641041e085e31dc22adc0fa8748822f10fc3bf41118222018c7b1812f022e4dbc9b487651c4234aa097c0631ec6000c38d88170d724dbc7568c791072211c4a687fb0ff228342b4856f0346005c15d82b10626059c03f411780c6000c396905f022e1c3c69b8a0b014a08f208bd3ab16362cb451f80d6821f0004001880d0d1e4b8428640638002018c175814705e2000c0a084f480c7000408b806316422dbc0018141021e2d4433e8af704a20d2c5a885e1027e2d0c02c8bfb114e2dd42fb87052372205c267875d02260844097934515bd04fe1a58b510bc204fc5fd8b74822f00040318b2116de000c0a08af704a20d2c3cc8a4b08ea143c5a18059175246e4226844f022604bc56f8117268904be00081e7073a18d40a741178f9a045c02582d314ae1dd42da85ab0a6103ae07c814c80c7000409780eb0f1e000c0a081430292088c02a863100c6177c09f85d90a9a056423684eb0eaa06746b093708293000489484af03c1050e27e8b3b0f462bba075c001025e043c07580030e5a05040048055028640b433e8e0f232a17841fb814917ca200c0ac85f7014e162c54d865304ee46844df89d116762bbc359837682b324c43dd86310bbe245422f854b066a179a0a4c72d0f9e018461c414396923d0466a413f8f7608c4269400984da04a4004412f818603aa004c45100122e22087c00302170004314874b0fce01f4210823b126232a419d841505e63584437937102ea12bc5d693df17ae181c66285b124e104160658227207503ae00180eb00022c643cc814115c503ae511847501d62c4c082867d1c1e46542f082dd149204aa082c00300022c6423a81410a1e2b8c58883bd1636042c565804b284e03fe1288087204a13544dd40eb8002000c314874b0fce000403e842104760504654833b22fa10546b78d6101324dc206dc25104f5035e63680412082282c066c7eb0b1a2a6a020c441016d)) (q (ReplayFast.packedGroup 6 0x302c1f381eb00ca0012075d26b184a000c33c8005263e01d46fa93f91f9a3c0439e873b0abe1a1c39986ce800b00041aa8004819b2ba43cf8b46800b07ac002406580ca27e204bc4031481024600081070c8a025c307869b0d2e13a403f9169045e05c43d4405380020444094800306aa09ac09c8091064e0c1c10f82eb04260be42f0805305560fcc3ce8bab279217ec91f843511e231e40938a851181014e000800306aa084c048821f0742014c3e4864b0bbe1a2c49081792902153403f84c1064a10cc2cf91790a9203aa048c001027204a40018355042603340cd800100060d541098129012204fc0cc40918002000c1aa821304d604a4048813f00021ec40018355042604445928c3d0d6206120cec04907f90336000800306aa084c09c8129019a06740cd40cd80021f242ef864b00a6153426780cd00060d5410989cb01d90676000800306aa084c066826b012304440948c25014e2c945a38b49247e50ec048419b9496029c5a840e78bc2039a09cc111000604e4175817f064a10d4505818f05e105e617580cd12420bc428286f0827305e409c4199843a2d1a09cc18f027106562378b47157a09f20c7c7b10d72061631a892e82730004001817f00ea0e8435c863511aa0f9c605867902ea19c41ed8ab10c3e0de45e28139046a1e2c2ee86fa82ff00041aa854103d60c4c002c005130e15a45c141798002000c1aa82130742014c3e4864b0bbe52042a68313086605d635c864882d700040f582bf18321ca48ba881b13f5059e5a18ae716760ef459e414789be09443838fc11ab609d4283894a82230004001839d081e079c4989047094a117441241058006038e000840f06aa038a078c7f5000103b65a48791168d039e2fb802d014d037e0008aa111a9035e31487e6819b00043d8868b01be3a2c07640b59176048c0218bbf13fe3a7a055c00104ba165204fc00125360a4493788fd063e16c2046c001007a0cf449886290e96034c046829311fa464c649802103be277445f403d800218d40f3922b131200f40e48473253617747019072807b00044658988804b00044988295119900563dd8e488013175442888988007000c0048025007a1c6445b86c90f4a091c64b832b013e0f1c6738014807b00240a380250696071c14783ed114e178417c815f060e3dcc84d402580120bac0a38003015602d41ab834b039e00043d280fb004a372401e40b5801202ac001814705d602d45c440c780964f348158a8a8187000431e87af0bbe2e4c6b086a702aa108c6c386228157002410f82eb028e000c3b080ab05f2030c2f0834b2086039a061c0c305d502ae00482eb028e00940014063899e343a012c6291176086a008c93100490026001800900c621543d2871912320042031c0c701e2018c0888001000600243d2880315a5018e00480cd018e000c3d2871902ce035c05588d511a6062c00180cd0012018c0788c450e5a01840b59041037e2c8c5728acd164a1e8c02586850ca61b3c4d189d1131628f408285ef0e2e23d20b5c18b0f4a2c3c5888b1315c62b2c20086850f4601ac4ea8a3d099e17d46688ccd042211ec76640d780021e9408787190cee36ec11c8ca926ea2f5406b89ff0d55059e00480cd018e000c3d28063021e03c44018d7926ea0c4c7b18a5314962c845ba8b51166606fc1f7880b069634f41e1902d0ee63f12063c00101e2002400187a5021e41ec03f8109018e000446a923107ce18442a8838c818f000400180090f4a200c063416395ee1e8c5a1409f800203ec3d28719116e246c04f40f18002000c06680090f4a03c46e4800101f61e9401ec7190fb200f207dc0010f4a1c6433b888f047207f429d8ca8813f1b24131809f071e53ba078c0010006002483d929b0f4a043c03f810901261e9c38c80f11006234c33c861122ae13c497590f081e31b9c00040c7916a1d32031c7a5021e2a047c687d68013000c1a08008801f14b4306860901ba133c7548b3915da333456a4009818e033400480f100ea2354622800f07de2c8c5948c871649003e58b8709110d00260638475019a03ec296806300ea11bc00180f1001e00240b181670299058e06680c701e203ec23a852d00c6030c09ed15f1d650026000800f073a04f40b1867d00122d420b1c67901561ae46c440fb8002000c3d8839b018e01d406688d507ce24c44c4926f06ca015c0ef88fd066103c6063807511a6000433c80cd00060ebc970862921920bfc0e1896e80c701d42378c0b11aa062c58d8b170e123c0403140c782d60a3c0b180cd01f605d40638b3303562d42063c16302d6033407d817501e21f3c001876102f219a46368c71144e031c592417984da19f420d88d113d2110478c847d0b6e0bf44fe417596222c4c6088b1682d7058c001815f01f603343e7816b0bc219f40ba8a550ec2039a0bacb1117562c5a0b5c0030ec22d440738b1282cf032c066867d0d061a0459a8b5116262d1c0b58ae881f7000407d8e8b103a04241cc40fb8006213407d816682d731c40b94167800222ec39083af0ff634b410386ae82c7052c001415988d61ec4426872111760d4435591530eee4adc1e291f3104618840e586ef0ce1039e1a580e68297000445d884d0e423a9c69686af0d5615c43d88207179d047e39b8000822f00043388649021a058c2b486e4821f) (ReplayFast.packedGroup 6 0x32c4ae414fa2ea00020a3cddb000104fe8bb8000825f3b44000412999d60002093cc75000104766dd8000822332e4000410993be0002083c1090001040e083800081f32e2c00040f787020002077c387000103ae1c1800081cf0d5400040d5882e000205ac419000102c6207800081530dfc000406586fa000202cc23b0001014e1198000806b08e400040338736000200fc39d00010016000811100060d5400f8065000a1e94075842300b200d2002c00100a60bc400282eb00060d5400f8065031204441838129247e01c4842878912e610d49be8ba9069e0472002c001003e000c02780a90e321e9401993d3000902a6000805305d6000c1aa801f00ca0624178879900020d5403280b106d1014e001801f025202a45258053014e039c5a84053800202a4029801f0006013c05a8b6f0f4a043c002cdc9000902d6000811100060d5400f806500a602a40b18b4316662bdc52582510c6a1ae40588b7526060b1ca1285050a0e187c0898397072a11144f840b1800202c40f58185013902a6000805300060d5400f806500b20444054878f016a050a002c0d5062635e4002856d0ee102a6000805300060d5400f806500b2044405487a5016b03ac01acdc900021e9438c835500ca325c31a88bb14ba26bc05a887101f22164a30818d195200d2075c0010e321e949e98355020e41ec8ba838c81530004054805300060d5400f806501ce04440758b25145e2ba459a8b49014604ba075c129027d039e0008635020e4b6c43284f91c8502a600080530006007c05487190f4a4f4c06a8f5f1af208cc027831326ea00143b8884b0a8d03560008817195210640b48103012642ba05ecdcd000102a600080cb0006014c1aa801f00ca0444094804f015231e44788839017a3dbc9b488f9172213145488c8b01aa2da4939872f14fe1b3c31d911912d224dc1a7800709a203ba06ac8f311e231e44238a0d03664df205ec71b28ae0272054c0030876501c05494132846064c99482c7036a1592054c00106aa07ac859809c8147111c592406580020e8411c84b3029d014e00f812909ee014c032819a80f300043dd86d506aa1c6c35e831b00f238bc00a93d5179a01fc0b080f680f3000440b871b02a21af46b5406995d21e645a440658002044400f86d500a613dc292872d0252108c0328b2515d205e45a440658196044409480030772178433e8be5232a383c16e8065247e2a440348c7914fe2a6c30b858b0b0617f47e480bd1e1101a6548923f232a383c16e85e10cfa2f9400183b90892501c84280a280cb032c8ca8e0f05ba178433e8be500060ee459580a914de509c84280690d6a1f2c4d6840880a7000c029801e80671eec38c810f013a00ca029c0010bbe192c3dd86b903c618e44548e2f27a601fa019c0010f7638bc9e9917500fe05a408180930a7d007e06581110252014c00f8307043e0d1c175803305f203541f9843518f223c4032923f0bc2102c9e48127084e4d6a032c18911e61ac447888390556000c31a806511764e8c31085050a3e044c5df852f072e05ac137846106490196001836900ca01e404e40d5803e00cc17c8111043e014c0c482eb068e0c1c094843518f2035491f842305e201c4383937d0f1209d458440d591e61ac447888390bbe192c0f1842300cb00040c4800306aa0bc41b4937d02d63a2c0f5894d022631ba019c0010222007c10f805305d60d1c00181070066190421a88f10c1a20e496d83990d42133c8b4918d0422515c1f6873e806700040838111003e014c17583470006191421a88f111e620e435880c307321d2c1b494571d8622a4138401f80a604440948003003e14b40be803314962d9c57b8b331686457c5a88eb31522029c4fb8005028e1a545b78e8b0e4221344ba4033800205f40888053003e14b4001803300ca235c4698c0b07ce200c16e80d50e4221340418c75266622ec4b540d58252039c61280d481cf039c5a340d5822204a40738b25012f2d2491f809680cb0444094867d0d06106c3408a2f168e50ec91f87730c76111c61e898311e2075445e40338002000c032852d0222000c33c800500ea2354237818b032a1a14075876101aa2ca45768b3912b62d84200844718961b3c035863b18f227044ea898f0b9e00cc0d98f312a0a120206ac52d0222000c33c800500ea23540ca80eb246a084435c8635117605d4558867106a61884263852104c203520bec0010222007c00181070c82024400083550cf248c4605841724a6444415b8d6f18d602bc17f84cb140902469708000809f000434792e0803f014c0948091003e066c2928423022204a4935813911a601d461287cf009e2ca45768b5f02f3094491f9427210a111c6898971072d013e08888d705ba04a440780a9247e100c01d8a411292501c57789d7009e40ac47840a981960b7400183b9164a2cac52d85e1284e4214537818702fa1ad42fe866501521f2a00fc0010222024432581070002000c1aa860d0cf248c435286a11816105c15b83dd18d60cdc1f19333140a007c2b941398cfa106c3408a2f15d22d1c5a48fd1264a0b92048c00100a604440018091027219bc57b8b3316a22a440bc81eb000a1a441898185a2ea0adc4fc417996ce01d45ba8eb31f9a1c24404938104ea1eca09cc1110006024421180eb8002000c075806591ae)))) (q (q (q (ReplayFast.packedGroup 6 0x614086816f02e2066c4ff87231d3e34d43c2851d19260822016c0b7005621343e78005001e11d400180e3024a00b459a8b51145e2b44574808b10063a2c46a88d302ee1a042e5817281171c84058808308c6022a05bc7cf001e000c24c802d01c5003e033802b002224c40398075000602c40028629016604b400b88d3208e19e40e690c9001e037456c8af1199a2cf204dc8090349009e45d80e7037e097c11c872302e2009a039c0030162026c498821480cf000c015805d81ce2e9a015c06500ce01d402e8073005602dc23a813911a502de0798072805701cc0338df500ea0174002800301ce0ee42f6814d038602dc46988d50e7a1a0434183e708020844015863b0d9e03bc39d89b901ba03dc57b8b6f15be2dd410b930312a2093c97b800b018a4ac427140f781ee01245b440f380ce37d403a8003077223546128c0b0d021a0c0f840df96a203cc5a440738006019c6fa807500ba0014073814d01be37d403a8b5f16ce2d8499680731ca9037e1db80de816f02dc594414d80ce017423a8191016f30946fa807500060ee446988d50abe3c040c581a4812f0144480406780ce1f3c02e80b7184a033c09c88d311ae0b740168b2516a2025c5a3413982722fda067c003018307ac04e80d5056e075205bcc25000602c402e806701c6060449880b70256001407388d311ae200c16e814d0462177c3188bcd002e030438081971f9e127c067414d80ba1f3c0338005079600b40a6817b16a22d1c5a48ae9166a068c842804b1a4a2a0a05bc00301c611d400286790cfa1a043418a2f15a22d445a38b4915d224c419780b7166903de91f8a4080cf019c001805d01ce18a40ee8e8b063603dc33c90c90c12018c39482b5057e05440548c6a81ef017400283b70006039c46988d710060f9c11d916d18d63bd40bc40f581ce060c0f5814f158a07544c382b703e501ae110806a81c302c40fc845d1525019e02e800300ce234c401806a80cf19e43148066816f3f440b9406b816603d4498825880cf000c304860d020e3a2c0318ec3057e07e45e640638456088c03f82b712710176032805c805b178433e8003077202e446b85f708061004016912b11a6162c0358773139a25ec7e484b100cd01760708df500ea03dc031826b11a6309446a80b703f6062c7e6805d0abe1cf40dc88a681c31f3c07b806304d605fc61281fb0cfa178470788d305ba029c05c912b1c362a44070858b153602041a6910c83f72c945a88b4703f62d2205cc67d0172234a07bc4750006018c24c80f71bea01d400183b911a61a1c3428c2511aa07c60d2855f059e2d7c5b38b61265a4792084c109067a04540f28e8b043103de0018063093203dc8ca81048257116c15e820881ef000c031849908ea041405cc5e10cfa000c1dc88d70bee0b74016858b025502de5af80f716cd018e03180658ec6000a031c06500c637d405b81c30c5202e20e1cdf516ce2d8499682568173234c33c90aa816f37d405b80650bda09ac4698c2501722d7c6a580f79652346c5b040b991aa062c39e855f1e02070c3b985eb03e2229a031c0b700ca09ac00180b911a61a0434188d500c62d7c5b38b29210a48fc038949a80c7234c34186810cf2018c12640b780ca000c073820f0342234c33c8629045501ee00180e70342206c11b406580ea0a3c6128075000606341098803046e01945958b6f088e23c441c86292462118c1ba821c80cb000c03a818d100609ac07380f7016e2d9c383823f00f6019403d8075100619e4314815d0456182480d9178847f01fc0838398816f01d43e781fb088e02dc3f58a9b0c5207749c640f7800601d440180e716662ca484288110e0e0a9c54181770d0601fc032c8d707ce18a41cc80d301ee000c0738065047e22a405782bf013213b42b38a4f1aa6133211bc003031a001407380b100660cf410781a1043608ec11b815109da159c26682690a3614440db8057044e3a9414d421380ea05fe0bf80028173039c0c6818303d6053c03f8ac5017106e60f881c28203040c45d900b04260402013c1b9004e276a002c0030ec60012065c0cb081909860658af280030c2c0004121819604820b9c0cb02e5097e4b7800084ab2234000424d8196255a125c8770001092634e8000848b10940004243946a0002120c295000108fe31f8000847b2794000423b915a000211cc3af000108de5198000846b1eac0004233862a0002117c2ff000108b64b18000845729f4000422786ca0002112ccb70001088e1608000843b23fc000421b847e000210ac8010001084e685800081130224000420f971e0002106caab0001082e5ec80008413307400042058c460002049c0930001076e0ed8000828305040004201842600020ffc3a9000107f6104800083f3166c00041f78d7a00020fac385000107b62c2800083c70a1c00040fd81fa000204cc099000107866b0800083bb1d2c00041d98b1e00020ebcdc9000107564fc80008137026c00041cf8cee00020d0c1a10001072e81e800083931b9400040cf819e00020e2c7830001070e06587ac838352dc00041bfa7ea00020ddd253000106e63d48000836b520400041b1a3da00020d6d3d5000106960658a5a83372f140004193954a00020c6c5410001061e9378000830b14fc000417da2d200020bcc533000105ae94d800082c7) (ReplayFast.packedGroup 6 0x2b62050cb2b144e2cb49b4870f1a6e029422c8958813b0004396867d0bc2383c8ca8be505ba02e45488e1b0b1603dc54d4087800a000c07380c100ef383c1f3905304690106020800f00020014001806d00960edc03b80818c52077406b407780fa016409f406d8a862d42025c0350f7a09145cd8ca9020e05f2020c001045a003c002804100c2012c5a48b5115a22ba4038942d014649cc61e8d1326fa1ac425a88a3069e044c08c8a290a0a29dc30f86311669012e0008817045a003c0028003076e0c6c0d6862903ba07b4078805901ad0106000871b102e08b4007800500062ccc5958ae5159a2c946e180f51646421402582a7284e036a007c00308ea003c00081290082003405c80b1000a039c287816700da2dbc57b8b750c2a094498182c70422094c7b280ef14ae037408c92b080db02e403b8aef16d2012c39780870102210403640818906273c2e79001138627043df89e30d6e0c2203bd42700ee012c07f407795e22e3450582c714c90106007800308ea02e407140378b16058a007c001000604a4007810b01bd003e000800f00562d245a88001000604a4574847501c6421401f8b35009650b4a1382a704f500ae0858000801f00140858ad0801b001456f8ad708e22b62005c5e114f500060018763001e087c00082f9000a0bec00583251a520c9c0208189101200ac31d80e9006e1784006402b80ee003c175802b00160c944c78067886a23c201bc0050082003c0c4803700020be417d802b060e3e7c025806680ef003c0208189006e001417d802b060e0bac91f844b11e223cc063806786e20aaa020c00f05d600ac183800105f2001417d800b064a06f410f8d2907da0c9c00183b904d610d463c88f3156601043e089a10c76074c5574041864e07440d9900f019500de00782eb00560c1c00580d0801b19fc2fc400b801e000417c800505f600ac183821f064e000c06085e1152e002c1788721109a049415583f3279200340c48487147a14144e89105144a194a006c00f00020be400180c10bc200ac00582f10f9e0c1c175812507e64f2410f82ab175648fc193826b086a275c5428a8c8017003c00082f9000a0bec0158307043e000c0608a970bc20bac91f87cf064e1c1c61480a505ce1efc3e188a713da270c4e68037031200340058813088e1364642881524bd002e2f0800b017e0314064855d0bf2102c09886670cf218c42ef8202806f000c06087cf04d60c1c54b8327086a0d345758c850cfe0982015c00f00560c94020800105f2087c01b85e100ce06248218d291012003c00082f90bc2001417d821f064e0d341a780810cfe00e43d98653148a0aaa033c0011262019a01bc931001e0c9400282fb00020be410f83270006039c04d8067031234a41b880b705560fcc23086790096438c10b85f7126e273a015c0410e42000c09580b1109a24c40158073006e098c0ec91048083003c1788041064a0bac1d28001043e00145548369048e00cc19e82930422283c2304041801e01041754073926204ac0588033021101060078001000624c417c80b10056178410f8707114e0d3400282fb152e09d43e78327210a509c15387cb02b621ac33c867f09b20cbc0908077055500ae07381eb0d120272000c003014202b4007802b064a000403982eb000a0bec18380a1022a062491f8629086a030c6258c3d18f20aac42186b100824e8a08ac2eb0f6210d44788629107222ec35581550eee08ba039c0a1001e001417d807303120044155804b1262000c05888bb0c5202cc0968017208e073409a8ccd02260374310832d21910006050802b00010286015800301421d8c007830705d603461d28c4a8143057c007802b05d60da4001807b81ce00cc0ff812f0c52034a015c00301ce2e9c007828f05e200ac03d8189060e0bac10f8629086a30f4128937d0d62502c6ad407b80060634918828f05d618a421a860903ba23c4745883908c6018a015c07b00d6000a007c00f005602b4001409b88ba046a033c0030162001407387b1042a00cc19e8329049647a408a81c910ae37f201bc197006d009e0738ac5078a19c2000c003000a22ec0138239037e301c0688723029e0002007c00f00ce01d405088d508de302c0c5809b0d02106c33e840116a22d2c07bc0490c75026e0338075000a00ac050846f181623540ca86850316000c1dc800f01ee026c200863b12c2194c4e8867906e205d409e854f02722b545768b61167228f42fa92b1199a069c23c83ea8273001400183b9246a04e438487e3179607bc680413995b22bc41718b3c81ef019c0158c0b0cf2000c079c7b111761ae40ba83531db627fc3bb85c281372b94594809b165902860338075001e001405088d507ce00ac00180e7076e097c07540a18056001400180e702aa022e02b802d8f6222ec31488db03ba08bc069825d0e4a1ddc6738229052e4f7c918887f11021be2007c003077211d4007802d00ea302c46a846f0316022c05080b90d022d1c5a5809b15d10286002800f005a022c02a802b00ea2354605818b0cf211bc23a800307720d4c0ca8685034a0b5416c80a1246a2b54576918b167102de001800511761ae43388de1212a170c3138521036e005c055c2b90411022e002802b00ea2354605818b08de000c058847507721ec40198499015602e434281a50592)) (q (ReplayFast.packedGroup 6 0x3600084f3079e12541668451110a00cc046400b80020f3c1e6849502da003406084850016476c261400b8002030424280b101ce24c40198c9d23d20f140008003079e0f3400583d90b421e4c758400b806624c436b800b27e10036000849509e60b344338001001a023c0b683cf079a1c1c00783d90b421e4c39d400f8d7224c473693f10d22027a006c16d126200cc120803d0d7205d40128671109e045c2b8909526ae05ac0cd8d9e8017071418940099ae21212003ca0b0909001600084ba80070c84000c007000602b4003805b000a0024003800100060d1c10f879d06320aaa004c001000e00240028003025206243d18039055500260028003000e02c40008347043e1e7402f82aa800b001402d8006800b0014000852d000e002400580cd181619f41b8400b800a00042968013000d00260028001001e14b2002c009000e1c64000878f006a2f5c00181cf105605f40258005021a02d4116810f00164b940c2400b8006002400381cf006a20ac0be871900021e3c5eb811d09d60d6407e4009800e000c0568009001a009c00580751816235433e841b0d0610045178b51033a2d2a005c00700120004092800b0331009e0038003019e0056605867901e5003600480030932003433e8c0b000e0254001400d80660032007c125000d0036082800301620014073811101d6043412440098012302c003805d0005002600380050006039c0458679008e001e00080050006039c0038009001a0bc43cc879703120aac0258035006e03bc0868ac518c22ae448c85df041900360018009038e0004002800d051e003c00a80692a3e095200ac00d0002050c35d8006801f057c004400d8012071c006867d0bc2001c0018129000a039c030400d80060024147800700960014094803500021e3c0738051006e03bc0868ac5024e119c232920f10b6175400688d31006231444c8339198d003633c8c610109002600380010006002417882eb0f320624094822d074a019a004c009001e001c3968001008a050c03489b3004e178433e8015001a17e446b802908060102006c00d00010056000878f000a000c38d81f7102e38bc00a802b829e01fc1db81da804f0024022800f004e033c001800100d2050c00380e711ae234c1f38803003a00ac000878f000a000c07380dd021a17fc12484cf03f9009e00180010286001c07386790182009c02480ef012609240b4817119520072024c5df000a0154000878f0006053c06a803710561764029801d28661b842e14027800a000c0868027015200da022c009001e001c002800301ce0124022807700a101862fc80dd2a3e08d2028c00105462d22022c049000e00d400180e7006e03bc06e80451e72001c004822d001e01b2022c0070006039c01a803701de00043c786790c62011438f88c504b64f7c2804045800e00d4000878f006e07f427585df0006039c077822d01fa4f1c65480451f9e0ce406c886d296901260038035001e00043c78005000601240eb80510d22053c0be917b03f9014601a80050006039c02880ef021a009a028c003045a00d4000878f029e02d44158bd704861c740b887708093001c0078003045a00d400480010f1e001407385df006e03bc0fe810d158a049c3b89333062621b4471403780021e3c00180d5016a0112006cdd516dd00260078001000e000c0948143009201a433e85e1001211d41dc85f9001a00a40748e1b11ae00dc4694049800602c4000878f000a039c04d80491952047c00e82e102e2009a024c1e5033d00ae04980ef02e201640c2401d8e3a0052004c001000e000c094814301621e3c38d812b03ee0c6c40b8e2f035a005403f81db01c2059400b80f9091a0022007c00700021e3c001804b0292050a003c001001e001c0769499000a002c03a8c0b232a19e4028400b800a018400080030f9e030433e80a71c36383c8ca800b0b161cd416e8a9a801f000410f879105e1001e0038001293249ac3c780050006039c00789190bbe18f40d78e15029e31840f4870108ce50341ef400f800e0004a4c926b0f1e000c31585df03ba1bb40ae80d300fa05f404c80030566035400280e728aa31ac19b9095046600744548366800f0004a4c926b0f1e000c07381cb041e068410d85db0dda0262000c0650002016c002800f05f600ac17c82f105d60c9c000800301ce0124183843500e2346c61e809d11e231e43e187cb064a20e438d8817045a020c231818924e62ea49be84b511460d3c0038113145220d425691b28093001400782fb05e20bac0008003016204a40c4836904a2205c09580e3126200fc15587cd06460e7c10c813b179900ae000805b0056003c1758001000a000c02583b706d20bc4001804b03120944002871b102e0c6c6e181ad0352084407881f4808301240208b4a809301241fe8ab71a2d003e000800f00b7000c07394be808319f4707919502ae386a007c041001e0004002808700b6292c5b78adf16ea2ccc3878a91107e09d404e80a1107a1db472c85ad0a16315c3ee40a18f821f2c55b88d311aa1a14419409d800a000c07381d1088a02ec052847e80b70004002800301ce0274a1186b101422a440518061017206f402d9407016d016e387883b00b502e600280a30006039c5b4941300e202de54587d1017602961f380dd0469028e0028ad71a36) (ReplayFast.packedGroup 5 0x48c5018bbe801f00140038817045a1c6c00487bb0bbe38bc00e81f700f200aa004c001092a002400783cf090a00140a084c3000e00fc48e400f800a0024003800b1262205c38d80b1017a06040078bcd08ba077c0a280f9094e1bfc0b0887b184611b2007c931025608f41cf81b7092612342eb84b703621bfa005c0050016001c02580e70102035402c81788017042c00240078002000c00484f300160f5c33e800718da122a005c00109e6125400580071b72122a005c001092a00640038005045a205c38d88390c5202040ee8059082a07841dd81788013000424a800900260004004848b09e6003c0008009091613cc002822d0ded00260008495079e001c0718485011e00640018e550d6204ca003c001000a050426183cf04a2125478784f2800b000400180050012122c1e783cd0e0e1254014800709861e547e8932500160f5c33e84e1006a0dea005c001079a125400483cf000e130c012800b01ce18a40ee8a9d107200647618027040a02643939456800f0004014800b00120f3c24a801b0ac6001c0c680268037000424583cd092a0f5c2b18c3d0d6a1acc037801b000500d6a1c8002804f18a491881dd0c123a2c03f859122f2018a012c001000a000c005800909160f3c1e68707092a009426187951fa24c9401383d709c200a454e8845006a000418640358d6a1f2c5488652805300040058009092a004e2b18012804f000426180e7079a12541e7804f0206024495686a101aa06ec0be8a9d1dea20e400c8cb3015e1ff4999849c804b000400580e70012122c1e784950402158c0098c3d0d6a1acc000800307ae0f34a13801b8f9646540028003152200ea009c001079e0304003400b8002002c2798009000215f2005c0010012004c00d800b0002000c35c848b09e612541f7867102a6389a00dc00300020f5c24581ab09e5004e00080050006004c004848b09e612541f783cf079a509c00d90410d6a1acc3e58a190075006e0008ead0929004e0008009091613cc00780130d1e18a404b4013820608043208091255a0784307941b0415003e0008780801b0244005c679085d0026000800b004a0f34006800f092a0024000800307ae178433e80130799002600083cf079a130c3ca80b1026e015400486310462177c05889310256060419780170e02006c28a81e500fe1674a98402580020f34006800f092a00041e783cd09861e540358008801f000405880e712620f3c0398187193a089c04781e5036e01ec00780010839003e360803312621b5c7e793f105de051a006c001001600341e78001001e0f5a009c00107ae2eac1ec400f800217841e687070c59))) (q (q (ReplayFast.packedGroup 4 0x1df40088485011e3aa2008c00513fe071c06092fb057611ac250400d800a213439086b91176189c3c69095040e19c407287fa80130004002803907b2002426183cd000e0f5c006800f890a023c326400d82960012005c1e1115d002600280390012015c35c89310f6200cc19e8225036a227c44e831313fe077c51c40098d7224c400f81e70c6a477c37e85dd062605ac19d8e94800f001c0178004800f0014004800700421c940f0919a800f00240028855000e0a0c3148c65127a433c1174009800600040058021001e001c00680e7079a001431480c30012257c1ec84c3076e12143d081928017003c0038005117618a4061800a801f0014008800d000e04b431480b3036e005c00780ab045d003e28f90b1262d0036000849509e6003416680010006122c22083ef000a18a40619041006231b41e08803109a19e414f8022801b00140088007117618a411c800b845e1c8c39c4009800a1ec400381550c52236c02b81e10059001e001800702020012003c00101120032002c0010006001448c800709160a3c0478561208213ca003c15f000b0004004849510c60004004800b000e001424a871b102e08b40a882670ac606b400780131ba21fe2009c001079e130c1ec879b04a21c6c1ed93750eba08440098dd707a5004e9ef86350c3e) (ReplayFast.packedGroup 2 0x19f416581250b42386a004c001000e001400883cd07ae0dc41ec80090986003c00288bb0e42003428f800a801300040018009000a122c009808f002e00542794017a082000a009c1c7000a03040ac4011800200241e68007000a22ec211818f0c6a0f642d084c315620d9c3d085210a3e048c0218bbf138a)) (q (ReplayFast.packedGroup 1 0x125400280030f4a22ec2b188f1107252cc35581c0800f001400180fb0f4a078ca5f40038006000400383d7001219f446980030002001400383d70012) (ReplayFast.packedGroup 0 0x280030e321e940268001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h28 h44 h56 h58 h59 h61 h64 h91 h105 h107 h112 h120 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2752 u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),Z3854,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,Z2154⟩,⟨⟨(R u7 Z285 7),(R u120 Z2895 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,Z3970,Z978,Z978⟩,(R (R (R Z1612 u28 28) u64 64) u160 160),Z2337⟩,⟨⟨Z457,Z3256,Z457,Z457⟩,⟨(R u7 Z1124 7),Z4054,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1744,(R u112 Z2486 112)⟩,⟨⟨(R u6 Z644 6),Z3471,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1317 u122 122),(R u6 Z1914 6),Z2639⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2785,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3908,Z863,Z863⟩,Z1518,(R u107 (R Z2219 u105 105) 107)⟩,⟨⟨(R u71 Z312 71),(R u57 Z2926 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z3990,Z1013,Z1013⟩,Z1634,(R u112 Z2366 112)⟩,⟨⟨(R u107 Z504 107),(R u112 Z3302 112),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1158,Z4089,Z1158,Z1158⟩,(R u107 Z1789 107),(R u121 Z2525 121)⟩,⟨⟨Z682,Z3545,Z682,Z682⟩,Z1415,(R u70 Z1951 70),Z2663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2820,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z3930,Z895,Z895⟩,Z1538,(R u112 Z2262 112)⟩,⟨⟨(R u1 Z377 1),Z3098,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1051 u69 69),Z4012,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),(R u112 (R u107 Z2413 107) 112)⟩,⟨⟨Z564,Z3325,Z564,Z564⟩,⟨Z1216,Z4111,Z1216,Z1216⟩,Z1842,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z726 71),Z3645,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z1999 71),Z2688⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2844,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,Z3948,Z937,Z937⟩,Z1569,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z425,(R (R Z3205 u122 122) u125 125),Z425,Z425⟩,⟨(R u70 Z1089 70),Z4032,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,(R u112 Z2467 112)⟩,⟨⟨Z609,Z3388,Z609,Z609⟩,⟨Z1269,Z4148,Z1269,Z1269⟩,Z1880,Z2594⟩,⟨⟨Z777,Z3752,Z777,Z777⟩,(R Z1478 u125 125),(R u57 Z2070 57),(R (R Z2724 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2760,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3896,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1502,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u7 Z293 7),(R u120 Z2899 120),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z989,Z3976,Z989,Z989⟩,Z1616,(R Z2351 u48 48)⟩,⟨⟨Z466,(R Z3260 u125 125),Z466,Z466⟩,⟨(R u7 Z1130 7),Z4060,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z651 6),Z3489,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1321 u122 122),(R u6 Z1923 6),Z2644⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2790 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3914,Z872,Z872⟩,Z1523,(R u112 (R u107 Z2250 107) 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2936 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z3994,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1638,(R u112 Z2371 112)⟩,⟨⟨Z527,(R u112 Z3306 112),Z527,Z527⟩,⟨(R Z1186 u56 56),Z4095,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R (R Z1820 u44 44) u164 164),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z694 7),Z3550,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1419,(R u7 Z1967 7),Z2676⟩⟩,⟨⟨⟨Z141,(R Z2829 u56 56),Z141,Z141⟩,⟨(R u27 Z900 27),Z3936,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1543,(R u112 Z2266 112)⟩,⟨⟨(R u1 Z385 1),(R Z3102 u122 122),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1057,Z4016,Z1057,Z1057⟩,(R u65 Z1682 65),(R u112 Z2418 112)⟩,⟨⟨Z575,Z3352,Z575,Z575⟩,⟨(R u57 Z1226 57),Z4117,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1849,Z2571⟩,⟨⟨(R u71 Z732 71),Z3665,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z2004 71),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2849,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z950 u91 91),Z3954,(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1581 u91 91),Z2304⟩,⟨⟨Z434,(R Z3210 u122 122),Z434,Z434⟩,⟨(R u70 Z1097 70),Z4037,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1721,(R u112 Z2471 112)⟩,⟨⟨Z616,Z3415,Z616,Z616⟩,⟨Z1286,Z4153,Z1286,Z1286⟩,Z1886,Z2610⟩,⟨⟨Z786,Z3756,Z786,Z786⟩,Z1482,(R u57 Z2083 57),Z2730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2771,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3900,Z845,Z845⟩,Z1509,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z2903 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z3980,Z995,Z995⟩,Z1620,(R u112 Z2357 112)⟩,⟨⟨Z473,(R u112 Z3293 112),Z473,Z473⟩,⟨(R u71 Z1144 71),Z4078,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u107 Z1774 107),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z667 70),Z3500,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),(R u70 Z1938 70),Z2649⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2794 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3918,Z878,Z878⟩,Z1529,(R u112 (R u107 Z2254 107) 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z3026 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z4002,Z1034,Z1034⟩,(R u1 Z1647 1),Z2382⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R u120 (R u112 Z3310 112) 120),(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,⟨Z1194,Z4100,Z1194,Z1194⟩,(R (R Z1824 u44 44) u164 164),Z2548⟩,⟨⟨(R u7 Z701 7),Z3603,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1423 u91 91),(R u7 Z1974 7),(R u120 Z2680 120)⟩⟩,⟨⟨⟨Z164,(R u120 Z2835 120),Z164,Z164⟩,⟨(R u27 Z907 27),Z3940,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1547 27),Z2276⟩,⟨⟨(R u65 Z399 65),Z3178,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z4021,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1695,Z2422⟩,⟨⟨Z579,Z3375,Z579,Z579⟩,⟨(R u57 Z1234 57),Z4122,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1857,Z2580⟩,⟨⟨Z745,Z3690,Z745,Z745⟩,Z1462,Z2038,Z2703⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2887 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z957,Z3958,Z957,Z957⟩,(R Z1585 u91 91),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z443,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z443,Z443⟩,⟨(R u70 Z1103 70),Z4043,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,(R u112 Z2475 112)⟩,⟨⟨Z625,Z3425,Z625,Z625⟩,⟨(R (R Z1294 u58 58) u154 154),Z4159,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1895,(R Z2617 u179 179)⟩,⟨⟨(R u1 Z800 1),Z3816,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1486,Z2124,Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2781 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3904,Z854,Z854⟩,Z1513,(R u107 Z2205 107)⟩,⟨⟨(R u71 Z308 71),(R u120 Z2908 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z3984,Z1001,Z1001⟩,Z1625,Z2361⟩,⟨⟨(R u27 Z480 27),(R u120 (R u112 Z3298 112) 120),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1152 71),Z4084,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u107 Z1780 107),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z674 70),Z3519,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u70 Z1946 70),Z2656⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2806,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3926,Z886,Z886⟩,Z1533,(R u107 Z2258 107)⟩,⟨⟨Z368,(R u121 (R u107 Z3037 107) 121),Z368,Z368⟩,⟨Z1041,Z4006,Z1041,Z1041⟩,(R u1 Z1655 1),(R u112 (R u107 Z2409 107) 112)⟩,⟨⟨Z554,Z3320,Z554,Z554⟩,⟨(R u120 Z1202 120),Z4106,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1829,Z2560⟩,⟨⟨(R u71 Z717 71),Z3635,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R u71 Z1988 71),(R u120 Z2684 120)⟩⟩,⟨⟨⟨Z190,(R u120 Z2839 120),Z190,Z190⟩,⟨Z921,Z3944,Z921,Z921⟩,(R u27 Z1553 27),Z2281⟩,⟨⟨(R u65 Z411 65),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1074 6),Z4027,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1701,(R u112 Z2463 112)⟩,⟨⟨Z599,Z3382,Z599,Z599⟩,⟨(R u121 Z1252 121),Z4137,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1869,(R Z2589 u122 122)⟩,⟨⟨Z768,Z3742,Z768,Z768⟩,Z1471,(R u112 Z2048 112),Z2710⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2891 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z973 u28 28) u148 148),Z3966,(R (R Z973 u28 28) u148 148),(R (R Z973 u28 28) u148 148)⟩,Z1590,Z2329⟩,⟨⟨Z450,Z3243,Z450,Z450⟩,⟨(R u7 Z1116 7),Z4049,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1736,(R u112 Z2482 112)⟩,⟨⟨(R u6 Z635 6),Z3445,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1303,Z4166,Z1303,Z1303⟩,(R Z1903 u69 69),Z2623⟩,⟨⟨(R u1 Z808 1),Z3821,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2747 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2753,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z3866,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,Z2156⟩,⟨⟨(R u7 Z286 7),(R u120 Z2896 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z982,Z3973,Z982,Z982⟩,(R (R (R Z1613 u28 28) u64 64) u160 160),Z2339⟩,⟨⟨Z459,Z3257,Z459,Z459⟩,⟨(R u7 Z1126 7),Z4056,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1745,(R u112 Z2487 112)⟩,⟨⟨(R u6 Z647 6),Z3472,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1318 u122 122),(R u6 Z1915 6),Z2641⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3911,Z866,Z866⟩,Z1519,(R u107 (R Z2220 u105 105) 107)⟩,⟨⟨(R u71 Z313 71),(R u57 Z2927 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z3991,Z1019,Z1019⟩,Z1635,(R u112 Z2367 112)⟩,⟨⟨(R u107 Z507 107),Z3303,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1163,Z4090,Z1163,Z1163⟩,Z1795,(R u121 Z2528 121)⟩,⟨⟨Z686,Z3546,Z686,Z686⟩,Z1416,Z1952,Z2667⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2821,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3933,Z896,Z896⟩,(R u27 Z1539 27),Z2263⟩,⟨⟨(R u1 Z379 1),(R Z3099 u122 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z4013,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),(R u112 (R u107 Z2414 107) 112)⟩,⟨⟨Z565,Z3327,Z565,Z565⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4112,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1846,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z727 71),Z3651,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z2000 71),Z2689⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2845,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z945 u91 91),Z3951,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1570,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z428,(R (R Z3206 u122 122) u125 125),Z428,Z428⟩,⟨(R u70 Z1091 70),Z4034,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1715,(R u112 Z2468 112)⟩,⟨⟨Z610,Z3390,Z610,Z610⟩,⟨Z1274,Z4150,Z1274,Z1274⟩,Z1881,Z2598⟩,⟨⟨(R u112 Z778 112),Z3753,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1479 u125 125),(R u57 Z2072 57),(R (R Z2725 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2761,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z834 65),Z3897,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1505,(R Z2165 u105 105)⟩,⟨⟨(R u7 Z294 7),(R u120 Z2900 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z990,Z3977,Z990,Z990⟩,Z1617,(R Z2353 u48 48)⟩,⟨⟨Z468,(R Z3261 u125 125),Z468,Z468⟩,⟨(R Z1132 u151 151),Z4061,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1758,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z653 6),Z3491,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1333 27),(R u6 Z1924 6),Z2645⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2791 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3915,Z873,Z873⟩,Z1525,(R u107 Z2251 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2938 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1028 u5 5),Z3997,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1639,Z2372⟩,⟨⟨Z528,(R u120 (R u112 Z3307 112) 120),Z528,Z528⟩,⟨(R Z1187 u56 56),Z4096,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R (R Z1821 u44 44) u164 164),Z2537⟩,⟨⟨(R u7 Z695 7),Z3598,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1420,(R u7 Z1968 7),Z2677⟩⟩,⟨⟨⟨Z161,(R Z2830 u56 56),Z161,Z161⟩,⟨Z902,Z3937,Z902,Z902⟩,Z1544,(R u112 Z2267 112)⟩,⟨⟨(R u1 Z386 1),Z3103,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),Z4018,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1685 65),(R u107 Z2419 107)⟩,⟨⟨Z576,Z3353,Z576,Z576⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4118,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1850,Z2573⟩,⟨⟨Z735,Z3668,Z735,Z735⟩,Z1456,Z2005,Z2693⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2850,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3955,Z951,Z951⟩,(R Z1582 u91 91),Z2311⟩,⟨⟨Z437,Z3211,Z437,Z437⟩,⟨(R u70 Z1099 70),Z4039,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1722,(R u112 Z2472 112)⟩,⟨⟨Z618,Z3417,Z618,Z618⟩,⟨(R (R (R Z1291 u28 28) u58 58) u154 154),Z4155,(R (R (R Z1291 u28 28) u58 58) u154 154),(R (R (R Z1291 u28 28) u58 58) u154 154)⟩,Z1889,Z2613⟩,⟨⟨Z792,Z3757,Z792,Z792⟩,Z1483,(R Z2086 u43 43),Z2732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2776 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z846,Z3901,Z846,Z846⟩,Z1510,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z301 71),(R u120 Z2904 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z3981,Z998,Z998⟩,Z1621,(R u112 Z2358 112)⟩,⟨⟨Z474,Z3294,Z474,Z474⟩,⟨(R u71 Z1146 71),Z4079,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1775,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z668 70),Z3501,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),(R u70 Z1940 70),Z2650⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2796,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3921,Z880,Z880⟩,Z1530,(R u112 (R u107 Z2255 107) 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3027 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z4003,Z1035,Z1035⟩,(R u1 Z1649 1),Z2396⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3317,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,⟨(R u120 Z1196 120),Z4101,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R (R Z1825 u44 44) u164 164),Z2551⟩,⟨⟨(R u7 Z704 7),Z3613,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1424 u91 91),(R u7 Z1976 7),Z2681⟩⟩,⟨⟨⟨Z187,(R u120 Z2836 120),Z187,Z187⟩,⟨(R u27 Z909 27),Z3941,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1549,Z2277⟩,⟨⟨(R u65 Z402 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z4023,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1696,Z2424⟩,⟨⟨Z580,Z3376,Z580,Z580⟩,⟨(R u57 Z1235 57),Z4133,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1860,Z2583⟩,⟨⟨Z751,Z3691,Z751,Z751⟩,Z1465,(R u120 Z2040 120),Z2704⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2888 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z958,Z3961,Z958,Z958⟩,(R Z1586 u91 91),(R Z2326 u125 125)⟩,⟨⟨Z446,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z446,Z446⟩,⟨Z1105,Z4045,Z1105,Z1105⟩,Z1730,(R u112 Z2476 112)⟩,⟨⟨(R Z627 u69 69),Z3427,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R (R Z1295 u28 28) u58 58) u154 154),Z4160,(R (R (R Z1295 u28 28) u58 58) u154 154),(R (R (R Z1295 u28 28) u58 58) u154 154)⟩,(R Z1900 u69 69),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u1 Z802 1),Z3817,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,Z2126,Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2782 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3905,Z856,Z856⟩,Z1514,(R u107 Z2214 107)⟩,⟨⟨(R u71 Z309 71),(R u120 Z2909 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z3987,Z1002,Z1002⟩,Z1626,Z2362⟩,⟨⟨(R u27 Z486 27),(R u120 Z3299 120),(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1153 71),Z4085,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u107 Z1783 107),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z676 70),Z3521,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,(R u70 Z1947 70),Z2657⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2817,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3927,Z889,Z889⟩,Z1534,(R u107 Z2259 107)⟩,⟨⟨(R u1 Z370 1),(R u121 (R u107 Z3039 107) 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z4009,Z1043,Z1043⟩,(R u1 Z1658 1),(R u112 Z2410 112)⟩,⟨⟨Z556,Z3321,Z556,Z556⟩,⟨(R u120 Z1204 120),Z4107,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1833,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z720 71),Z3641,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,(R u71 Z1993 71),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2840 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z3945,Z925,Z925⟩,Z1562,Z2283⟩,⟨⟨(R Z417 u105 105),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1076 6),Z4029,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1704,(R u112 Z2464 112)⟩,⟨⟨(R Z601 u5 5),Z3384,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1260 121),Z4138,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1874 u5 5),(R Z2591 u122 122)⟩,⟨⟨(R u112 Z769 112),Z3746,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1475,(R u120 Z2049 120),Z2713⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2892 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z975 u28 28) u148 148),Z3967,(R (R Z975 u28 28) u148 148),(R (R Z975 u28 28) u148 148)⟩,Z1601,Z2334⟩,⟨⟨Z451,Z3244,Z451,Z451⟩,⟨(R u7 Z1118 7),Z4050,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1741,(R u112 Z2483 112)⟩,⟨⟨(R u6 Z638 6),Z3446,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1306,Z4167,Z1306,Z1306⟩,(R Z1904 u69 69),Z2624⟩,⟨⟨(R u1 Z809 1),Z3823,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1492,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2748 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2758,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z826 65),Z3868,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1499,Z2158⟩,⟨⟨(R u7 Z287 7),(R u120 Z2897 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z986,Z3974,Z986,Z986⟩,Z1614,Z2346⟩,⟨⟨Z460,(R Z3258 u125 125),Z460,Z460⟩,⟨(R u7 Z1127 7),Z4057,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,Z2488⟩,⟨⟨(R u6 Z648 6),Z3475,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1319 u122 122),(R u6 Z1918 6),Z2642⟩⟩,⟨⟨⟨Z35,Z2787,Z35,Z35⟩,⟨Z868,Z3912,Z868,Z868⟩,Z1520,(R u107 Z2221 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2928 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1022,Z3992,Z1022,Z1022⟩,Z1636,(R u112 Z2368 112)⟩,⟨⟨(R u107 Z513 107),(R u120 (R u112 Z3304 112) 120),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1168,Z4091,Z1168,Z1168⟩,Z1799,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z688 7),Z3547,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1417,Z1958,(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z3934,Z897,Z897⟩,(R u27 Z1540 27),Z2264⟩,⟨⟨(R u1 Z382 1),(R Z3100 u122 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1055 u69 69),Z4014,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1676 65),(R u112 (R u107 Z2415 107) 112)⟩,⟨⟨Z569,Z3328,Z569,Z569⟩,⟨(R u57 Z1223 57),Z4114,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1847,Z2568⟩,⟨⟨(R u71 Z729 71),Z3661,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z2002 71),(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2846,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z948 u91 91),Z3952,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1575,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z431,(R (R Z3207 u122 122) u125 125),Z431,Z431⟩,⟨(R u70 Z1093 70),Z4035,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1716,(R u112 Z2469 112)⟩,⟨⟨Z612,Z3412,Z612,Z612⟩,⟨Z1275,Z4151,Z1275,Z1275⟩,Z1883,Z2601⟩,⟨⟨(R u112 Z781 112),Z3754,(R u112 Z781 112),(R u112 Z781 112)⟩,(R Z1480 u125 125),(R u57 Z2074 57),(R (R Z2726 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2762,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z835 65),Z3898,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1506,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u7 Z295 7),(R u120 Z2901 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,Z3978,Z992,Z992⟩,Z1618,(R Z2355 u48 48)⟩,⟨⟨Z469,(R Z3263 u125 125),Z469,Z469⟩,⟨(R u71 Z1139 71),Z4062,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1768 u43 43),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z661 70),Z3495,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1336 27),(R u6 Z1925 6),Z2646⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2792 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3916,Z875,Z875⟩,Z1526,(R u107 Z2252 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1031,Z3998,Z1031,Z1031⟩,Z1640,Z2374⟩,⟨⟨Z532,(R u120 Z3308 120),Z532,Z532⟩,⟨Z1191,Z4097,Z1191,Z1191⟩,(R Z1822 u164 164),Z2541⟩,⟨⟨(R u7 Z697 7),Z3599,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,(R u7 Z1971 7),(R u120 Z2678 120)⟩⟩,⟨⟨⟨Z162,(R u120 Z2833 120),Z162,Z162⟩,⟨(R u27 Z903 27),Z3938,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1545 27),(R u112 Z2268 112)⟩,⟨⟨(R Z391 u137 137),(R Z3104 u122 122),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1063 6),Z4019,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1687 u105 105),(R u107 Z2420 107)⟩,⟨⟨Z577,Z3372,Z577,Z577⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4120,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1851,Z2577⟩,⟨⟨Z739,Z3670,Z739,Z739⟩,Z1457,Z2011,Z2697⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2858,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z3956,Z952,Z952⟩,(R Z1583 u91 91),Z2317⟩,⟨⟨Z440,Z3231,Z440,Z440⟩,⟨(R u70 Z1100 70),Z4041,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,(R u112 Z2473 112)⟩,⟨⟨Z619,Z3422,Z619,Z619⟩,⟨(R (R (R Z1292 u28 28) u58 58) u154 154),Z4156,(R (R (R Z1292 u28 28) u58 58) u154 154),(R (R (R Z1292 u28 28) u58 58) u154 154)⟩,Z1890,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u1 Z795 1),Z3810,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1484,Z2117,Z2733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2777 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3902,Z847,Z847⟩,Z1511,(R u107 Z2201 107)⟩,⟨⟨(R u71 Z302 71),(R u120 Z2906 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z3982,Z999,Z999⟩,Z1622,(R u112 Z2359 112)⟩,⟨⟨Z475,(R u120 Z3295 120),Z475,Z475⟩,⟨(R u71 Z1148 71),Z4081,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u107 Z1777 107),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z670 70),Z3505,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),(R u70 Z1941 70),Z2651⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2797,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3922,Z882,Z882⟩,Z1531,(R u112 (R u107 Z2256 107) 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 (R u107 Z3028 107) 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z4004,Z1037,Z1037⟩,(R u1 Z1650 1),Z2398⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3318,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,⟨(R u120 Z1198 120),Z4102,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1826,Z2553⟩,⟨⟨(R u7 Z706 7),Z3632,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1425 u91 91),(R u7 Z1977 7),Z2682⟩⟩,⟨⟨⟨Z188,(R u120 Z2837 120),Z188,Z188⟩,⟨(R u27 Z913 27),Z3942,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1550,Z2278⟩,⟨⟨(R u65 Z405 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z4025,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1698,(R u107 Z2425 107)⟩,⟨⟨Z590,Z3378,Z590,Z590⟩,⟨(R u121 Z1249 121),Z4134,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1863,Z2586⟩,⟨⟨(R Z761 u48 48),Z3696,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1466,(R u120 Z2043 120),Z2706⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2889 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z963,Z3962,Z963,Z963⟩,Z1587,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z447,(R (R (R Z3236 u59 59) u64 64) u191 191),Z447,Z447⟩,⟨Z1110,Z4046,Z1110,Z1110⟩,Z1731,(R u112 Z2477 112)⟩,⟨⟨(R Z628 u69 69),Z3441,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1296,Z4161,Z1296,Z1296⟩,(R Z1901 u69 69),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u1 Z804 1),Z3818,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,Z2135,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2783 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3906,Z858,Z858⟩,Z1516,(R u107 (R Z2217 u105 105) 107)⟩,⟨⟨(R u71 Z310 71),(R u120 Z2910 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z3988,Z1003,Z1003⟩,Z1627,Z2363⟩,⟨⟨(R Z496 u43 43),(R u112 Z3300 112),(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1155 71),Z4087,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1784,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z677 70),Z3522,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1413,(R u70 Z1949 70),Z2661⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3928,Z892,Z892⟩,(R u27 Z1535 27),(R u112 Z2260 112)⟩,⟨⟨(R u1 Z373 1),Z3052,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z4010,Z1045,Z1045⟩,(R u1 Z1659 1),(R u112 Z2411 112)⟩,⟨⟨Z559,Z3323,Z559,Z559⟩,⟨(R u120 Z1207 120),Z4108,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1837,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z721 71),Z3642,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1431,(R u71 Z1994 71),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2841 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z928,Z3946,Z928,Z928⟩,Z1563,Z2289⟩,⟨⟨Z421,Z3199,Z421,Z421⟩,⟨(R u6 Z1077 6),Z4030,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1705,(R u112 Z2465 112)⟩,⟨⟨(R Z602 u5 5),Z3385,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1261 121),Z4139,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1875 u5 5),(R Z2592 u122 122)⟩,⟨⟨(R u112 Z772 112),Z3749,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1476 u125 125),(R u120 (R u112 Z2051 112) 120),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2893 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z976 u28 28) u148 148),Z3968,(R (R Z976 u28 28) u148 148),(R (R Z976 u28 28) u148 148)⟩,(R (R (R Z1609 u28 28) u64 64) u160 160),Z2335⟩,⟨⟨Z453,Z3247,Z453,Z453⟩,⟨(R u7 Z1120 7),Z4051,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1742,(R u112 Z2484 112)⟩,⟨⟨(R u6 Z641 6),Z3469,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1309,Z1905,Z2630⟩,⟨⟨(R u1 Z811 1),Z3824,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,(R (R Z2142 u58 58) u170 170),(R Z2750 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2759,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),Z3895,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2161⟩,⟨⟨(R u7 Z292 7),(R u120 Z2898 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z988,Z3975,Z988,Z988⟩,Z1615,Z2348⟩,⟨⟨Z463,(R Z3259 u125 125),Z463,Z463⟩,⟨(R u7 Z1129 7),Z4058,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1749,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z650 6),Z3488,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1320 u122 122),(R u6 Z1921 6),Z2643⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2788,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z870,Z3913,Z870,Z870⟩,Z1522,(R u107 (R Z2222 u105 105) 107)⟩,⟨⟨Z315,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z315,Z315⟩,⟨(R Z1025 u5 5),Z3993,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1637,(R u112 Z2369 112)⟩,⟨⟨(R Z521 u91 91),(R u120 Z3305 120),(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1174,Z4093,Z1174,Z1174⟩,Z1803,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z691 7),Z3548,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1418,(R u7 Z1965 7),Z2675⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2824,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3935,Z898,Z898⟩,(R u27 Z1541 27),Z2265⟩,⟨⟨(R u1 Z383 1),(R Z3101 u122 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1056 u69 69),Z4015,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),(R u112 Z2416 112)⟩,⟨⟨Z574,Z3351,Z574,Z574⟩,⟨(R u57 Z1225 57),Z4116,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1848,Z2570⟩,⟨⟨(R u71 Z730 71),Z3663,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z2003 71),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2847,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z949 u91 91),Z3953,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1576,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z433,(R (R Z3209 u122 122) u125 125),Z433,Z433⟩,⟨(R u70 Z1095 70),Z4036,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1718,(R u112 Z2470 112)⟩,⟨⟨Z613,Z3413,Z613,Z613⟩,⟨Z1277,Z4152,Z1277,Z1277⟩,Z1884,Z2607⟩,⟨⟨(R u112 Z784 112),Z3755,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1481,(R u57 Z2081 57),Z2729⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2770,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z840,Z3899,Z840,Z840⟩,Z1508,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u7 Z296 7),(R u120 Z2902 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z994,Z3979,Z994,Z994⟩,Z1619,(R u112 Z2356 112)⟩,⟨⟨Z472,(R u120 Z3292 120),Z472,Z472⟩,⟨(R u71 Z1142 71),Z4077,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1772 u43 43),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z664 70),Z3498,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1339 27),(R u70 Z1935 70),Z2647⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2793 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3917,Z876,Z876⟩,Z1528,(R u107 Z2253 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z4001,Z1032,Z1032⟩,(R u1 Z1644 1),Z2380⟩,⟨⟨Z538,(R u112 Z3309 112),Z538,Z538⟩,⟨(R u120 Z1193 120),Z4099,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R (R Z1823 u44 44) u164 164),Z2547⟩,⟨⟨(R u7 Z700 7),Z3602,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1422 u91 91),(R u7 Z1973 7),(R u120 Z2679 120)⟩⟩,⟨⟨⟨Z163,(R u120 Z2834 120),Z163,Z163⟩,⟨Z905,Z3939,Z905,Z905⟩,(R u27 Z1546 27),Z2269⟩,⟨⟨(R u65 Z396 65),Z3158,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z4020,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,(R u107 Z2421 107)⟩,⟨⟨Z578,Z3373,Z578,Z578⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4121,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1852,Z2579⟩,⟨⟨Z742,Z3689,Z742,Z742⟩,Z1460,(R (R Z2035 u48 48) u56 56),Z2700⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2886 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z3957,Z954,Z954⟩,Z1584,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z442,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z442,Z442⟩,⟨(R u70 Z1102 70),Z4042,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,(R u112 Z2474 112)⟩,⟨⟨Z622,Z3424,Z622,Z622⟩,⟨(R (R (R Z1293 u28 28) u58 58) u154 154),Z4157,(R (R (R Z1293 u28 28) u58 58) u154 154),(R (R (R Z1293 u28 28) u58 58) u154 154)⟩,Z1892,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u1 Z798 1),Z3813,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1485,Z2122,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2780 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3903,Z849,Z849⟩,Z1512,(R u107 Z2202 107)⟩,⟨⟨(R u71 Z303 71),(R u120 Z2907 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z3983,Z1000,Z1000⟩,Z1624,Z2360⟩,⟨⟨(R u27 Z477 27),(R u112 Z3296 112),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1150 71),Z4083,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1778,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z673 70),Z3517,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R u70 Z1944 70),Z2655⟩⟩,⟨⟨⟨Z88,Z2804,Z88,Z88⟩,⟨Z884,Z3925,Z884,Z884⟩,Z1532,(R u107 Z2257 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3036 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z4005,Z1039,Z1039⟩,(R u1 Z1653 1),(R (R Z2404 u43 43) u48 48)⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3319,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,⟨Z1200,Z4104,Z1200,Z1200⟩,Z1828,Z2554⟩,⟨⟨(R u71 Z714 71),Z3633,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1426 u91 91),(R u7 Z1978 7),Z2683⟩⟩,⟨⟨⟨Z189,(R u120 Z2838 120),Z189,Z189⟩,⟨(R u27 Z916 27),Z3943,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u27 Z1552 27),Z2280⟩,⟨⟨(R u65 Z408 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z4026,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1699,(R u107 Z2427 107)⟩,⟨⟨Z596,Z3380,Z596,Z596⟩,⟨(R u121 Z1251 121),Z4135,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1866,(R Z2588 u122 122)⟩,⟨⟨(R Z763 u48 48),Z3703,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1468,(R u120 (R u112 Z2045 112) 120),Z2707⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2890 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z972 u28 28) u148 148),Z3965,(R (R Z972 u28 28) u148 148),(R (R Z972 u28 28) u148 148)⟩,Z1589,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z448,(R (R (R Z3237 u59 59) u61 61) u191 191),Z448,Z448⟩,⟨(R u7 Z1113 7),Z4047,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1733,(R u112 Z2479 112)⟩,⟨⟨Z633,Z3443,Z633,Z633⟩,⟨Z1300,Z4165,Z1300,Z1300⟩,(R Z1902 u69 69),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u1 Z806 1),Z3820,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3907,Z860,Z860⟩,Z1517,(R u107 (R Z2218 u105 105) 107)⟩,⟨⟨(R u71 Z311 71),(R u120 Z2911 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3989,Z1004,Z1004⟩,Z1630,Z2365⟩,⟨⟨Z501,(R u120 Z3301 120),Z501,Z501⟩,⟨(R u71 Z1156 71),Z4088,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u107 Z1786 107),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z679 70),Z3524,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1414,(R u70 Z1950 70),Z2662⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2819,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3929,Z894,Z894⟩,Z1537,(R u112 Z2261 112)⟩,⟨⟨(R u1 Z376 1),Z3097,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1048,Z4011,Z1048,Z1048⟩,(R Z1661 u161 161),(R u112 Z2412 112)⟩,⟨⟨Z563,Z3324,Z563,Z563⟩,⟨Z1210,Z4110,Z1210,Z1210⟩,Z1839,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z723 71),Z3644,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1439,(R u71 Z1997 71),Z2687⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2843,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z931,Z3947,Z931,Z931⟩,Z1564,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z424,Z3204,Z424,Z424⟩,⟨(R u70 Z1086 70),Z4031,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1707,(R u112 Z2466 112)⟩,⟨⟨(R Z604 u5 5),Z3386,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1263 u91 91),Z4147,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R Z1876 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R u112 Z775 112),Z3750,(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1477 u125 125),(R u120 (R u112 Z2054 112) 120),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2894 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z977 u28 28) u148 148),Z3969,(R (R Z977 u28 28) u148 148),(R (R Z977 u28 28) u148 148)⟩,(R (R (R Z1610 u28 28) u64 64) u160 160),Z2336⟩,⟨⟨Z454,Z3255,Z454,Z454⟩,⟨(R u7 Z1122 7),Z4052,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1743,(R u112 Z2485 112)⟩,⟨⟨(R u6 Z642 6),Z3470,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1312,(R u6 Z1912 6),Z2632⟩,⟨⟨(R Z814 u145 145),Z3825,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1494,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2751 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
