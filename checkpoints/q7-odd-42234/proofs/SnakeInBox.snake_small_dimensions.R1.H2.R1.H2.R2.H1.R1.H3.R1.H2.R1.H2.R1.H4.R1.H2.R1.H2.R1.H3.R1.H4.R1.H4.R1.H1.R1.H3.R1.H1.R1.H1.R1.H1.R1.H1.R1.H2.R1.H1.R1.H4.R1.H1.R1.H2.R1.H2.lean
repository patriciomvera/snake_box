import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2457789 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 983112) (lf 286725) (lf 286725)) (lf 8560118009301034123400) (lf 14027448525) (lf 3277077)) (node (lf 1695879) (lf 3557187619) (lf 68725987057749) (lf 3490139)) (node (lf 18143619768329) (lf 68723570860085) (lf 1062977070778040516) (lf 14228168788)) (node (lf 14966579351) (lf 113263053914246) (lf 16040911055) (lf 15301640209))) (node (node (node (lf 1089541) (lf 14630748250) (lf 1089541) (lf 1089541)) (lf 129205167022243) (lf 14698569875) (lf 3227943)) (node (lf 3422724115) (lf 33538661720085) (lf 6510338079) (lf 3309933)) (node (lf 10404368998033204142098) (lf 69823216705583) (lf 66527500738601) (lf 1089662)) (node (lf 87650737709102135901454371) (lf 129206375243971) (lf 1859763) (lf 116558433779736))) (node (node (node (lf 1368199) (lf 1884286) (lf 1368199) (lf 1368199)) (lf 12684992677) (lf 990909030104334484) (lf 3359035)) (node (lf 46732801122323) (lf 1396149973103820838) (lf 1859683) (lf 3506553)) (node (lf 4093878299) (lf 5033730115) (lf 13355929156955920744490) (lf 14630469639)) (node (lf 88255274414894044026257412) (lf 14027432139) (lf 210015244632126) (lf 15436415016))) (node (node (lf 1679517) (lf 16040452267) (lf 12765561280206010400794) (lf 3457353)) (node (lf 117110136348821) (lf 101716973658265) (lf 1876069) (lf 57349)) (node (lf 1302559) (lf 55531042054213) (lf 13429788191944845393964) (lf 10200743953)) (node (lf 127005338443943) (lf 6375989319) (lf 3178765) (lf 12482838586)))) (node (node (node (node (lf 548883) (lf 14227865684) (lf 548883) (lf 548883)) (lf 58827026554915) (lf 6107603027) (lf 3195163)) (node (lf 927837191354318982) (lf 417811) (lf 68725718556701) (lf 3318163)) (node (lf 10330428896601853558792) (lf 68723570810909) (lf 1062977070777794724) (lf 1089632)) (node (lf 53328528793625) (lf 44535120453641) (lf 1958121) (lf 15704342545))) (node (node (node (lf 565253) (lf 15704342624) (lf 565253) (lf 565253)) (lf 1053944579064422562) (lf 46734814781461) (lf 3162411)) (node (lf 5570224147) (lf 11363464594523139899412) (lf 69825364451407) (lf 3285391)) (node (lf 102814874558611) (lf 11732696719070832476190) (lf 128108608659625) (lf 10200743943)) (node (lf 11476983971) (lf 129207314768067) (lf 25233924200) (lf 15436283928))) (node (node (node (lf 79790579942186610048679940) (lf 1015928) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 188022797254726) (lf 3277117)) (node (lf 83417800140907063963435012) (lf 1515577) (lf 7181459523) (lf 3375485)) (node (lf 6241394717) (lf 13356277955) (lf 1071986469458690218) (lf 15301640199)) (node (lf 99517413531813) (lf 14027432133) (lf 3195139) (lf 11275321384))) (node (node (lf 385041) (lf 8781505959783715651750) (lf 999920078253867210) (lf 3342673)) (node (lf 1677910035) (lf 11584834534455804051498) (lf 59930162520101) (lf 1089553)) (node (lf 6375612447) (lf 97926681115943859833552900) (lf 130307900350669) (lf 12080021521)) (node (lf 1384489) (lf 14027448519) (lf 3293453) (lf 125356808634426)))) (node (node (node (node (lf 1597573) (lf 14228062292) (lf 1597573) (lf 1597573)) (lf 10994736874783114616866) (lf 680003) (lf 3211553)) (node (lf 401425) (lf 12550824099) (lf 121510666272924) (lf 3490145)) (node (lf 6789122479188201341064) (lf 12685107373) (lf 9076870068535266394310) (lf 1884293)) (node (lf 10805829785) (lf 12101532526851584983048) (lf 811091) (lf 1015825))) (node (node (node (lf 1613957) (lf 15436906596) (lf 1613957) (lf 1613957)) (lf 3288703013) (lf 1531274456545656852) (lf 3375413)) (node (lf 10403094675) (lf 103915996881045) (lf 14967062734) (lf 3391859)) (node (lf 120407194820755) (lf 1564857) (lf 61030211084387) (lf 12080021511)) (node (lf 55528088969251) (lf 5167996997) (lf 206716307046456) (lf 10201579544))) (node (node (lf 368657) (lf 3154468903) (lf 1777876) (lf 3178821)) (node (lf 99516071190675) (lf 3825541145) (lf 15772459235) (lf 3473789)) (node (lf 10805813403) (lf 13624729795) (lf 68726792478821) (lf 15704342535)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 3416479) (lf 119858847760436))) (node (node (lf 385055) (lf 1450159) (lf 999919527894007962) (lf 3490133)) (node (lf 253975) (lf 855787295844221098) (lf 13134568226422340206628) (lf 11274616837)) (node (lf 4228112407) (lf 125908377247941) (lf 1067481769849749676) (lf 589841)) (node (lf 89464347826477860678582280) (lf 16040714443) (lf 3244303) (lf 12483264570)))) (node (node (node (node (lf 1335443) (lf 125358956118106) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 14698586323) (lf 3178789)) (node (lf 1450129) (lf 33538661834789) (lf 69825498701915) (lf 3424613)) (node (lf 7969822190145161576584) (lf 12685058221) (lf 9076870068535266164902) (lf 1089656)) (node (lf 2885984291) (lf 58829979607107) (lf 2023651) (lf 92369177608216))) (node (node (node (lf 319495) (lf 15301853284) (lf 319495) (lf 319495)) (lf 7315365933) (lf 121510330671253) (lf 3359031)) (node (lf 12013756563) (lf 846776247694688404) (lf 1585320401457348640) (lf 3408249)) (node (lf 981871590655615122) (lf 1515697) (lf 61030076801099) (lf 589831)) (node (lf 55528894308389) (lf 7315529805) (lf 208915598639164) (lf 116559507521576))) (node (node (lf 1286289) (lf 7449468967) (lf 51133398278171) (lf 3162439)) (node (lf 117110136283283) (lf 66524279119897) (lf 15504007363) (lf 3383707)) (node (lf 12684861589) (lf 55530236715075) (lf 68726792478765) (lf 1015815)) (node (lf 2751782947) (lf 5436465223) (lf 3547567) (lf 128654940913716))) (node (node (lf 1433745) (lf 1450153) (lf 68725718605909) (lf 3490135)) (node (lf 86871553228934) (lf 855786745484361882) (lf 130307497681093) (lf 12482723845)) (node (lf 10671579287) (lf 1630279) (lf 1648378493627121710) (lf 14630469649)) (node (lf 6789194545579406164104) (lf 1712209) (lf 3522835) (lf 786504))))) (node (node (node (node (node (lf 155655) (lf 1015880) (lf 155655) (lf 155655)) (lf 8560118009301034107016) (lf 114912791199888) (lf 3424537)) (node (lf 1433759) (lf 3557187603) (lf 68725987057741) (lf 3178845)) (node (lf 31338296188951) (lf 68723570860077) (lf 1062977070778040484) (lf 14630469637)) (node (lf 14966841503) (lf 44535120453701) (lf 16040911023) (lf 15302008932))) (node (node (node (lf 73733) (lf 14630764634) (lf 73733) (lf 73733)) (lf 837765199746654370) (lf 1744981) (lf 3408169)) (node (lf 5570207763) (lf 11363464596172608782372) (lf 69825498701903) (lf 3342701)) (node (lf 87421711769747) (lf 69823216705567) (lf 57731139051561) (lf 1187847)) (node (lf 11208532131) (lf 129207314784459) (lf 1728691) (lf 119856968712216))) (node (node (node (lf 1630343) (lf 15704457322) (lf 1630343) (lf 1630343)) (lf 15906218149) (lf 990910679573102740) (lf 3391803)) (node (lf 29139004497941) (lf 1396149973103820822) (lf 7181475939) (lf 3539321)) (node (lf 6241361947) (lf 5570601027) (lf 13355938164155175485482) (lf 14630838362)) (node (lf 99517145063587) (lf 13758980293) (lf 210015244501054) (lf 128654135607336))) (node (node (lf 1679533) (lf 12819226791) (lf 12765570287405265141786) (lf 3342667)) (node (lf 6641530511650192507012) (lf 12416524441) (lf 59930430972003) (lf 1105925)) (node (lf 2214846491) (lf 55531042086981) (lf 15906726117) (lf 10201735192)) (node (lf 127005338427555) (lf 7449731143) (lf 3195149) (lf 116560715481146)))) (node (node (node (node (lf 9518817198302440767492) (lf 125358553464916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831894059) (lf 5704933443) (lf 3244315)) (node (lf 1187857) (lf 12550840499) (lf 105180088500219139439820828) (lf 3375457)) (node (lf 10330428900450345598984) (lf 11658617006051033448476) (lf 135805726957799) (lf 15301640197)) (node (lf 10625473221738958618640) (lf 57729796874309) (lf 1941737) (lf 15704662122))) (node (node (node (lf 1122437) (lf 983136) (lf 1122437) (lf 1122437)) (lf 1417261) (lf 1531274456545771588) (lf 3309867)) (node (lf 5570256915) (lf 11363464596172608667668) (lf 69825364451359) (lf 3309935)) (node (lf 120407060603027) (lf 12819325103) (lf 15638257833) (lf 10201653272)) (node (lf 12013854883) (lf 981897982156300482) (lf 206716307046456) (lf 128653061865496))) (node (node (node (lf 684626317392527492) (lf 1032312) (lf 684626317392527492) (lf 684626317392527492)) (lf 3288719399) (lf 188022797254678) (lf 3277119)) (node (lf 83418980732527781374738436) (lf 3825639465) (lf 7181459491) (lf 3391869)) (node (lf 4093878293) (lf 13624713411) (lf 1062978719843958954) (lf 15301927012)) (node (lf 125905692598437) (lf 14832771277) (lf 3219847) (lf 102266661453876))) (node (node (lf 647185) (lf 1369121227842879504) (lf 999920078253867162) (lf 3375445)) (node (lf 2080579607) (lf 11584834534455804051482) (lf 55531981545509) (lf 1187973)) (node (lf 2080595991) (lf 117111747289283) (lf 130307900350637) (lf 12080783412)) (node (lf 22542605918217) (lf 14966989007) (lf 3326221) (lf 15436562490)))) (node (node (node (node (lf 1204359) (lf 14228095060) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 679955) (lf 3277089)) (node (lf 663569) (lf 12550824083) (lf 121510263619740) (lf 3514795)) (node (lf 7969714099905612644488) (lf 12685107357) (lf 9076870068535266394278) (lf 15704342533)) (node (lf 10805813401) (lf 12101532530700077023240) (lf 811059) (lf 1187964))) (node (node (node (lf 1105927) (lf 128658162139236) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 121510330785989) (lf 3391797)) (node (lf 14161191059) (lf 846777897163571364) (lf 14967062686) (lf 3424627)) (node (lf 120409073901723) (lf 1564849) (lf 61030211084331) (lf 12080701492)) (node (lf 55528894275619) (lf 7315497035) (lf 68726792364093) (lf 98967321215016))) (node (node (lf 630801) (lf 4228243499) (lf 1777816) (lf 3195205)) (node (lf 117108257235091) (lf 8120639529) (lf 15369789635) (lf 3506557)) (node (lf 10537361557) (lf 8338874188302428700867) (lf 59930565189709) (lf 15704580202)) (node (lf 8412490009117514285188) (lf 15906611405) (lf 3449251) (lf 12080382004))) (node (node (lf 647199) (lf 11879686313) (lf 1810525) (lf 3359063)) (node (lf 87421443301523) (lf 855787295844221082) (lf 13134550210374361710628) (lf 11275378728)) (node (lf 6375596055) (lf 954875284410613892) (lf 1957999) (lf 1187912)) (node (lf 89464347826477860678565896) (lf 14966972615) (lf 3260687) (lf 12483280954)))) (node (node (node (node (lf 1597587) (lf 15436824666) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 14295916739) (lf 3195173)) (node (lf 1712273) (lf 33538661834773) (lf 53332690034719) (lf 3539301)) (node (lf 7969822190145161560200) (lf 12685058205) (lf 9076870067985174806694) (lf 1015813)) (node (lf 6644080675) (lf 12175256455500821782594) (lf 2023635) (lf 98966247473176))) (node (node (node (lf 581639) (lf 15705358442) (lf 581639) (lf 581639)) (lf 11611234469) (lf 990910679573217476) (lf 3408183)) (node (lf 7748434236364146507923) (lf 846777897163456660) (lf 12986944728738600452128) (lf 3424633)) (node (lf 981886983818403986) (lf 855787295642878112) (lf 61030076801067) (lf 1105992)) (node (lf 55528894341157) (lf 6241755205) (lf 1711436585126035516) (lf 119858042454056))) (node (node (lf 1417361) (lf 7449600047) (lf 12765570287955625001034) (lf 3342663)) (node (lf 99516339658901) (lf 66524279021593) (lf 15504007331) (lf 3408255)) (node (lf 14832345237) (lf 46734412128323) (lf 68726792429645) (lf 1106044)) (node (lf 3154436131) (lf 6376005711) (lf 3383707) (lf 12080578612))) (node (node (lf 1695889) (lf 1466419) (lf 68725718605901) (lf 3359067)) (node (lf 1253401) (lf 1548349) (lf 125909316706469) (lf 12483338298)) (node (lf 12819095707) (lf 4899528771) (lf 16040943847) (lf 14630920282)) (node (lf 8560118009301034123428) (lf 53331750412361) (lf 3178773) (lf 15301640264))))) (node (node (node (node (node (lf 286727) (lf 1032264) (lf 286727) (lf 286727)) (lf 1400875) (lf 1728595) (lf 3490073)) (node (lf 1695903) (lf 483379) (lf 68725987057693) (lf 3277149)) (node (lf 18143619751945) (lf 68723570860061) (lf 1044961022799544484) (lf 14630821978)) (node (lf 8191210140627843104918) (lf 57729259987013) (lf 131407411994831) (lf 1884177))) (node (node (node (lf 172037) (lf 15301640288) (lf 172037) (lf 172037)) (lf 1053937981860438178) (lf 51132995625029) (lf 3457321)) (node (lf 1812127763) (lf 11363464596172608782356) (lf 69825498701855) (lf 3162479)) (node (lf 102815008792731) (lf 8523341871) (lf 66527500509225) (lf 1105937)) (node (lf 11476967587) (lf 129206509461699) (lf 135255098540210) (lf 10201333784))) (node (node (node (lf 1122313) (lf 15704490090) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 6376022039) (lf 3440955)) (node (lf 46732801155093) (lf 1396146674166186006) (lf 6778806339) (lf 3187075)) (node (lf 2214830101) (lf 5570617411) (lf 130307900137643) (lf 786439)) (node (lf 125905424130211) (lf 14832738507) (lf 3162371) (lf 11275272232))) (node (node (lf 918828892453732484) (lf 16040452263) (lf 122610379350219) (lf 3178833)) (node (lf 7822122132367603810436) (lf 1531963) (lf 57731139264549) (lf 1089543)) (node (lf 2214846487) (lf 97926090784102505085681668) (lf 15906726093) (lf 11274616849)) (node (lf 783718705347707014) (lf 7449862223) (lf 3244301) (lf 119859250413626)))) (node (node (node (node (lf 1204357) (lf 15436775508) (lf 1204357) (lf 1204357)) (lf 58827831861283) (lf 5704933395) (lf 3277083)) (node (lf 139273) (lf 12148170915) (lf 121510733455565) (lf 3408225)) (node (lf 10330428900450345582600) (lf 11658900734477227884572) (lf 135805726941351) (lf 15301910628)) (node (lf 10625756950164884652048) (lf 12101532530700077023300) (lf 1941681) (lf 983057))) (node (node (node (lf 1220741) (lf 1015904) (lf 1220741) (lf 1220741)) (lf 3020251173) (lf 1531274456545771540) (lf 3211569)) (node (lf 82814444134824463330082835) (lf 99517816152213) (lf 8523604047) (lf 3482023)) (node (lf 120409073885339) (lf 12819325087) (lf 15638241449) (lf 11274616839)) (node (lf 1351717) (lf 1053955576194228418) (lf 25233924152) (lf 10201530392))) (node (node (node (lf 756683911430455428) (lf 1032316) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228259887) (lf 188021991850006) (lf 3350935)) (node (lf 83418980840616371454885892) (lf 3825639449) (lf 13060772240729089523746) (lf 3416479)) (node (lf 6241361941) (lf 14161584323) (lf 1071985919098699946) (lf 1884167)) (node (lf 125906229469349) (lf 15906513101) (lf 3227907) (lf 12080185396))) (node (node (lf 253959) (lf 11879702697) (lf 999920078253801626) (lf 3391829)) (node (lf 204823) (lf 11584825526706189451290) (lf 59930430971941) (lf 10200743941)) (node (lf 4228112411) (lf 125907840311491) (lf 15906676941) (lf 12482723857)) (node (lf 89464347826477860678582308) (lf 13893198023) (lf 3162383) (lf 128655343566906)))) (node (node (node (node (lf 1335431) (lf 14228111444) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 6107586627) (lf 3359011)) (node (lf 1187977) (lf 837768498751226002) (lf 1826911) (lf 3260771)) (node (lf 7969822190145161576596) (lf 103916399665325) (lf 8781695141208057757862) (lf 15704563818)) (node (lf 725166411895472272) (lf 12101532530700077006856) (lf 679987) (lf 1032209))) (node (node (node (lf 73735) (lf 15301804132) (lf 73735) (lf 73735)) (lf 4094009381) (lf 121510599237829) (lf 3424565)) (node (lf 10403111059) (lf 846777897163571348) (lf 14966964382) (lf 3252619)) (node (lf 120409073868947) (lf 1548465) (lf 59930565173323) (lf 12482723847)) (node (lf 29140078370853) (lf 5436448837) (lf 208915598770268) (lf 102265856147496))) (node (node (lf 630813) (lf 7449468971) (lf 1794139) (lf 3227973)) (node (lf 99516339626131) (lf 8120639513) (lf 15369789603) (lf 3539325)) (node (lf 12684861595) (lf 1613893) (lf 59930565189677) (lf 983047)) (node (lf 8412526040113556504708) (lf 8707854109071898132676) (lf 3482023) (lf 125356405981236))) (node (node (lf 9961593105864873607174) (lf 11879686313) (lf 53332555817045) (lf 3408215)) (node (lf 83573018345606) (lf 855787295844155546) (lf 13134568224772871192612) (lf 12080021509)) (node (lf 6375858207) (lf 1026932878448541828) (lf 69826438324303) (lf 14227767313)) (node (lf 92919941079177) (lf 16040714439) (lf 3293455) (lf 14227767368)))) (node (node (node (node (lf 1597603) (lf 128657491050586) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 14295916691) (lf 3227941)) (node (lf 1543675923) (lf 33538930286629) (lf 6510338127) (lf 3391851)) (node (lf 1269787) (lf 1564735) (lf 1908841) (lf 1089660)) (node (lf 2886000675) (lf 129206509478091) (lf 2023603) (lf 102264782405656))) (node (node (node (lf 1122439) (lf 1884280) (lf 1122439) (lf 1122439)) (lf 12684992683) (lf 990910679573217428) (lf 3424567)) (node (lf 1220629) (lf 4228325399) (lf 1585320401457250336) (lf 3449251)) (node (lf 1286173) (lf 1597507) (lf 13355938164705535475786) (lf 14227767303)) (node (lf 88253503491431971867082756) (lf 7315497029) (lf 69826438225983) (lf 11275075624))) (node (node (lf 1679505) (lf 11745452199) (lf 12765570287955625000986) (lf 3375433)) (node (lf 117108525703317) (lf 12416622761) (lf 15772442819) (lf 3441023)) (node (lf 14832607389) (lf 46734412161093) (lf 68726792429613) (lf 1032199)) (node (lf 10846892702916925472774) (lf 7449747535) (lf 3178761) (lf 12080611380))) (node (node (lf 1302663) (lf 434227) (lf 68725718605853) (lf 3391835)) (node (lf 18143619768341) (lf 33539064504365) (lf 128108474179749) (lf 1089608)) (node (lf 14966579355) (lf 5302198343) (lf 16040943823) (lf 786449)) (node (lf 8560081976655523119240) (lf 53331750395977) (lf 3195157) (lf 1884232))))) (node (node (node (node (node (lf 286739) (lf 119860995244116) (lf 286739) (lf 286739)) (lf 58827831877675) (lf 696403) (lf 3162395)) (node (lf 1695919) (lf 417827) (lf 68725718556749) (lf 3342685)) (node (lf 10330428900450345598996) (lf 68723570810925) (lf 1062975421309026468) (lf 786437)) (node (lf 1318945) (lf 57729796874311) (lf 131407411994799) (lf 1884305))) (node (node (node (lf 303109) (lf 1884256) (lf 303109) (lf 303109)) (lf 1053944578930204834) (lf 51132995624981) (lf 3522857)) (node (lf 3422740499) (lf 11363446580124630417428) (lf 8523604059) (lf 3211631)) (node (lf 120407194837147) (lf 8523341855) (lf 15638257893) (lf 1187975)) (node (lf 15235063971) (lf 129207314800843) (lf 2023654) (lf 125354526933016))) (node (node (node (lf 40134926082057) (lf 15704506474) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486564) (lf 5570617367) (lf 3522875)) (node (lf 46732801187861) (lf 1396149972701069334) (lf 6778806307) (lf 3219847)) (node (lf 4093911069) (lf 6644359235) (lf 1071986469458690250) (lf 1106016)) (node (lf 125906229436579) (lf 15906480331) (lf 3187075) (lf 11275305000))) (node (node (lf 253969) (lf 16040583343) (lf 121510733373595) (lf 3211601)) (node (lf 1237015) (lf 33539064487963) (lf 59930162520133) (lf 1187845)) (node (lf 4228128799) (lf 97926681079912863791333380) (lf 15906726061) (lf 11275477032)) (node (lf 1035923583015338118) (lf 14027448523) (lf 3260685) (lf 12483035194)))) (node (node (node (node (lf 1335429) (lf 128657088397396) (lf 1335429) (lf 1335429)) (lf 10994520702001000833058) (lf 745555) (lf 3178785)) (node (lf 270353) (lf 12148170899) (lf 121510733455517) (lf 3440993)) (node (lf 88520954912905) (lf 12685107381) (lf 131407143297191) (lf 1884165)) (node (lf 10805829789) (lf 12101424440460528091144) (lf 1071986469257216176) (lf 1187960))) (node (node (node (lf 1351813) (lf 1032288) (lf 1351813) (lf 1351813)) (lf 7315234859) (lf 1531270608053633044) (lf 3309873)) (node (lf 10134659219) (lf 103916265447573) (lf 8523603999) (lf 3359091)) (node (lf 102815008776339) (lf 105015844126878) (lf 1925227) (lf 11275395112)) (node (lf 29139809902627) (lf 5436448843) (lf 206716307046456) (lf 10201563160))) (node (node (lf 237585) (lf 7449485359) (lf 188022797156374) (lf 3547567)) (node (lf 86321931657363) (lf 8120639541) (lf 15504023779) (lf 3441021)) (node (lf 6241624093) (lf 15235326147) (lf 1941613) (lf 1884295)) (node (lf 125906229502117) (lf 14832738501) (lf 3350935) (lf 116560312827956))) (node (node (lf 385031) (lf 11879702697) (lf 990912328639266970) (lf 3424597)) (node (lf 188435) (lf 11584834533905444192282) (lf 13134568226422340206660) (lf 10201636888)) (node (lf 6375596059) (lf 125908377182403) (lf 15906676909) (lf 12483436602)) (node (lf 89464347826474012186542088) (lf 14966972619) (lf 3211535) (lf 12483231802)))) (node (node (node (node (lf 1597575) (lf 14630518874) (lf 1597575) (lf 1597575)) (lf 129204227498147) (lf 6107586579) (lf 3424547)) (node (lf 1319057) (lf 1482805) (lf 6510338139) (lf 3391845)) (node (lf 7969822186296669536392) (lf 103916399665309) (lf 9076843046387410583718) (lf 983045)) (node (lf 2617548835) (lf 1663051) (lf 203416228479026) (lf 1187966))) (node (node (node (lf 188423) (lf 15301836900) (lf 188423) (lf 188423)) (lf 7315234853) (lf 119311307415701) (lf 3522869)) (node (lf 14161207443) (lf 828761849185206420) (lf 1585320401457348688) (lf 3375481)) (node (lf 837756402579759250) (lf 1548449) (lf 59930565173291) (lf 12483354682)) (node (lf 55528357437477) (lf 6241787981) (lf 208915598770236) (lf 11274879016))) (node (node (lf 9887797121271134814212) (lf 4228243495) (lf 52233044189211) (lf 3342661)) (node (lf 117108525670547) (lf 66524279119913) (lf 15772475619) (lf 3359103)) (node (lf 14832345243) (lf 46734143692867) (lf 68726792478797) (lf 1106040)) (node (lf 1368103) (lf 1695823) (lf 3514795) (lf 15436513332))) (node (node (lf 1302673) (lf 1450157) (lf 68725987057755) (lf 3424599)) (node (lf 86871620378758) (lf 846779546229620890) (lf 13134568226422339960868) (lf 12080685108)) (node (lf 10805829787) (lf 1026937276964839556) (lf 69826438324271) (lf 14228267092)) (node (lf 128104447402149) (lf 16040845519) (lf 3326223) (lf 14630469704)))) (node (node (node (node (lf 873787397950718084) (lf 14630715482) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 14698569923) (lf 3211559)) (node (lf 1812111379) (lf 33538930286613) (lf 8523620447) (lf 3457387)) (node (lf 10404224882845128286226) (lf 8523341883) (lf 66527500738633) (lf 1032197)) (node (lf 6644129827) (lf 120410282221763) (lf 1859795) (lf 10201137176))) (node (node (node (lf 1237127) (lf 1884284) (lf 1237127) (lf 1237127)) (lf 15906218155) (lf 972894631594852500) (lf 3506487)) (node (lf 29138736029715) (lf 4228276247) (lf 1585320401323032608) (lf 3473785)) (node (lf 1946378261) (lf 4765294659) (lf 13355938164705535475754) (lf 14228185172)) (node (lf 88255274378863047984037892) (lf 7315628109) (lf 210015244632158) (lf 125355600674856))) (node (node (lf 1417373) (lf 12819226795) (lf 12765570287955624935450) (lf 3424585)) (node (lf 117110136316053) (lf 12416622745) (lf 15772442787) (lf 3506559)) (node (lf 8117414157133615939732) (lf 55530505183301) (lf 13429720636300764741676) (lf 1106046)) (node (lf 127004935774371) (lf 7449731147) (lf 3227913) (lf 12080627764))) (node (node (lf 1433735) (lf 3959857203) (lf 53332555767885) (lf 3440987)) (node (lf 13745439023113) (lf 33539064504349) (lf 130307497435301) (lf 14227767301)) (node (lf 12819095703) (lf 12027628456416746422278) (lf 16040943791) (lf 1187936)) (node (lf 8560118005452542083208) (lf 12396576851988690042896) (lf 3227925) (lf 15704342600))))))
set_option maxRecDepth 524288 in
private def p2457789 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1044644989898620ea4c3c6c50bd926161a583ac927f165c49f8448930700b401884408d4b1e5c3bf87930f1e1e0c04586e708e6127c4c085a90d721aec36686bd0d961a3c36e85b90b6a12dc25c85bb1196051c11c85510ab60f6c12d80570af2178436286a4930325243c7497f84fe0a8a4bec5510b6924a637587271251234e04d80990af6234a337c6bd0cdd1a6635e86988c071af4301465f8d7a197a4acc31d12b125ee0a384b892f3036415a40b9817204da4bbc2e30675255e4ab82a6912b22542df46778b6a1b3c35e8677089125d604d80990a9e15442c7857b0f1525ce45285aa92e316a44b7c8ef085525b62bd878692d7133c0e685290a0925a61aa842a92cf130c27845f18be201d24b2c6bd0cee247a4b1c5270a01258616a876292bf0e1c25b495d881e125c48f495b80ea17cc354861303151a4634986908ba3006c09a85d092b3039c161495783721d9a4aac40f123d254e18085b892a324342da494f8a3a16ba4a6c2fb0675252e2da88eb0b7d252628f87728bb317640f9494784fa0a8a4a2c1cd0405250e36e863d8d7a18f24a0c4d70a8d1abe03d8077096918fe33c86930c7d176e2ed86af0b2d24fe33a86cd0d6124f617d85b88ce7101c0628672926b14943b9493391c61ada497c5250b5d19ce33985c6925b101c48f46738ce619aa493c5730b1d2496203842a8ce7176c3394923857e112a339c673123f03b42254189831212f247fc6b90b5d214647f84f0909f21bc27846058b2e213c2d745d785aa16b22e8c3ad08e1171e203842c8b8b026404a851d0a42080c3b345bb893e16fa157c27d123d0336066878e83d7214434c40cd819a174435c81ad013202540f587670b52147410182c90b5907ae29082d30b5d03363c584c30d2e1ac436589230ece06e43b5878f0a4224cc49680cd05f60abc18787930ede154449384ef0b76101449740cd92461d9c49681b90ed6033416f8762819b1e3c49187670a4224b416485af0d82175c30286b70bb618e4499842303721dac0d886b1035a1e2c26187230dce24f415c827b124a104420980ed058a002c49a81eb0b8a042c2e38145019924f63c789230ece148449682c90b5e1b042eb8605017a03b449a493b86be13ba49cc41110c124d61648109008e1dca496c9330f1e248c3b3852103721dac0d689350ec60b6c2d786b70d82176c2eb86390c0a24b415982bb04f602f407682c503d6042249bc0ed021124b617d86cb125924d604b809500ee1c9c06f82b702220a3c07c492d925a1e2a499c78b0d2e1e3c3c98777098615444878772926312042da492f88e60d54220492d8f2624ae2a885b692530a34147801e924f0a142cb492584f6165a491c78f0f0e06b404c80950a5607f40eb8203059216b435b85db0c722474171892181da1d8a48ec2c9058a09f448e45c98d8e1722431c86300e903362fd80cc923f03b4162454384fa0b0a29fc5430a7e0ecc1cd491d85ba1daa48dc2f10edd24662f08056922f0b3c2d6491585b216b2489c90d0b71244620380c50859243e28f836109dd21862e38860912f1b0444b842c921b1b3c2e9c5d30d7616b2485c0750af217d434486aa921310642354907898620f42bd8842879b0f341e48500920b133c28249038932207a480c8810dfd23fe43785a884e709cc10148fd8d7216a247dc6dd11f322dc2d448f78d5a198247ac54f0a0123ce0eb851a91e30c7c46548ef8cda1ae2338c6710b56175c36048ed8b6a23ae44986c891d31b3c2da46d78bb61b5c46548e791061122472c6bd0ced238e36c867291c30734296850291bf13442d248dd804e009444fc27d113d23160e6852d09a2158c28143db87b62312454c029004a22a246dc28b061e0aca2fbc2dd04f20cea2e7c0750b9e17da46cc30105d5235e13e82a691ab15b403246278d8607bc2ecc5d90c4d234e2b1858e91a3214431a48cf90a219ba466c6250dfd232e24f85c28c47230431148c984c60222433c8670dad231e25184bd118b0f742df48c38d9a18ca460c6cd0d2d22fe08688bd8d8222ee349860491730d2421d48b78ba61aea303c6c50c0d22d62e183e50b8122ce14582f28c131b1c30448b188920f8c2df48af8bb61b5c2e146258052009431248ad86e20192312c407085d17562ea862491570dac21d48a9890210c2453c5b9114b1ae4451c6cd0d95220601480251101228624c85c2911b223431246378bb218da44fc2a7113b18cc2e8889b8d7216b244cc6b90d9a18cc15348978bae19c2336c6cd0cd9225635b88938db21b5a448c86f0b5d223e23b85b8911b1ab435f488b8dae176c35b85ac8c431ad4310488985d219062ed8640910f09fc442c027004a0a9a441c6770d7a1b72440c409085d21fe35f85ae90db16bc436863290fb09fc18082a290f70dc421b82b906360c6403248798a0a140c1e8856f00c921de282850307a20dca133c3f504cd21d62bd854c90e70d441f6838090e3130c2a8853c84cf099c044486f8d2e21b636686b890ab2154005486b826a11aa434c0ed0585219e2ed866a90cb15242a68245078e0192431c5ef0b97015c2e585e290c31714005485f8016015c2e286c50bc1217636c863890b70a2c18782f290b30c7c2e0485786c21fe242ac0750b921b1c2f748538bde01d2428c5d30d9d213e35786d90d6d0d3e1a7834b0a8d) (ReplayFast.packedGroup 6 0x193e374864e807b00ac01e40338dca00ca326c0210c99022601788d2809b00ac026404b8056012a024c08d006a012200bc0170111005600a80888027004c044401f8e7e007a363c75b003d1b163a3801e8d7b1d5c00f46b58ebe007a359c753003d1ac639d801e8d531ccc00f46958e56007a349c74f003d1a263a5801e8d031cbc00f467d8e6e007a33dc743003d19e6393801e8c9f1c9400f407f80fe007a03ec07d003d010e021801e8083010400f403d807a007a019c033003d1936371801e8103020400f40578c9a015a03ac68900e9133635484cc8bcf1aa42f345cd8d521732005c6b50015187635a861c8bff1ad42ff45df8d6a177a30dc6c70c3517f636385fc8c531b1431445978d7a165a0d0c6bd0341191e36686b08c871b3433e46178d9a190a2f5c6d90bd5185636c867a815b193c05645f98c9e191a2fac6930d0117ce34986788b2f1acc2cb44cd8d2a13320d0c617034117ae30a81a0815b17e405640758bea01d22f3c5f300e9015e2f580568bcb179402b45cd8bce015a005c5cd001521ee018887a90e7010c43949878b5a20aa4c2c043132d174621085d0927b134449e48dd859e2372135c09104d521d626b88748317023c0c5418d811e0632065c0250195070601381c0837b009c0de41bf804e06fa0eec03903b90dfe01d837e86cf00a41b3436580520d921b4c02906d10126011804887ff024c1ff40c9804a0322469c23b135105de16e81768807149c469438180860e02026c03d0099099e04d840281c700b407140e5805a0392025c03d0095065604b819481ef010c133403f807e03da07ac03f01e9079602081e481f300fc07c437380620dca0f3c04103cd0dd6018837486ef00c41bb41d5805e07520e9c02f03a5074601781d082a3025c0a848e78786261234ec31d119503fe07f88e7101503fe07f88151012204418e869d0d75239e07f88151012204418e88cb0fea1b7446ac51f11f11aee44588ca8d5b16a435d86bd0dba232a34fc6ad0d3d1b2e34b85ac8bdf0c942e040ff8bde03fc40887f50a3e202c40a88090d3a198633085ac8d3b0b2416789ae8c6b1af431a4639881e239a319c6cd0d3917be2b980ff0a3a1ddc3808279102217bc17d830f06260cdc18887cf11aa019413e87f50a3e202c2d6856f0d72163c36683c90c6626722f7c8151026204440482790ae603fc28e87750dfe1cf43bb87f50a3e203440584cf13420b2416e85ad0f9e1ae435d86b704fa1b3435e86d90d961b7431c89b91376178c4e1880e8bc727042ba80750bde1b1c2f189871379270e2b185470b1e0f9c1e08402934303fc40887f50a3e202c4048815102609e43ba86ff0e7a0cec0bb81870f9e09f416785ad0d721aec35b86cd0d7a1b64365868f0dba18e44e089b9118e26ec03a85ef0bea1b1c34485e30d5626f42bc89878ab2155c02b493d8ad2151c1e185008d2f268435c46618d761af436e85ba8ca715942b380648bdb086417845e1829a16e22eec98700e90f761ce854681ff20443fa87750dfe1cf413c8815102620242d486b90d761b3435e86cb0bda0b2417182dd0f421f3c4e080ff137a127c2f040ff8b521ae436686cb138209f435d86bd0dba26e435b86d90c721a3c35f86ad0cc218cc0f487750dfe1cf407f85c10b7e0c9425180750bde1b1c2f1861b138617742dc830700ae0ee41de84bf072a040408282c5054e065c0df40ff84fa16a435d86bd0dba26e435b86d90c721a3c35f86ad0cc21ae436686330d9603fc32984a307ba0f8c25b83930b660414152465384fa26ec4e087750dfe1cf403a85ef0bea1b1c34485e30d5617742dc830700ae155c2bc45ed9022204c3fa88090b521aec35e86dd0d721b3431986cb102a09e43ba86ff0e7a16ec24f897b0bc217b43e7827d059e03fc4de81870bba24f419d45ed902a204c40887f5101216a435d86bd0dba232c19287750e7a127c4bd85e10b7626e434786b90d9a1b2c34b86ff061e17dc0bb81871016231c25e89c300ea0ff42db85f500ae1a2411a86ab09e2130c2bc45dd890616cc02b8237054503fe2d486b90d9a1b2c4e086b70db218e413e82cf137615cc35d86bd0dba26e434786bf0d5a198431981e90eea1bfc39e88c700ea17bc2f686c70d8a178c32985dd137a153c4e1880b0a5a163c1fc84bd097e16f424185b3138a0b0c15280ff009127161c98395067e0da24e1c55b0aba015a4e0c485137f0c242dc49bd8b6e16d418483070906015a4ddc25b04b20b024dcc327136f12942e140c381860c24152499d933a14224dac14d054926ce0d282f08bd3015c34485e8936311dc40349af82ee1f3a2e4c5c90015195635a8654935b093412582c0935715cc2de844f06f214524d4c1a503a906ae0d581a905e1269e11282f0934b11dc2da49a381da1e824d0c6cd0d9616da4cfc22105e126760d682a282ef073446d415182ee05440ca499b830e12f2432c40f100d055617c82f102aa219246ac2c9059e1f3c187833a8adf15bc46a46598d8a19622f0c5e70d52184c2f086c50bda1b742e185bf04b61a3c1938075118e0f8c0c582d501da16b4499844e92f71b3c347848512f616e24ccc327095e170a4cbc38107d20fd42c7499584c208924c9c2b705660564072487790ee264601885048d631ac42cb498f870612da4c6c3610fed262e0e285029193)) (q (ReplayFast.packedGroup 6 0xebe30b8630828b273450084b90bba05144e140c3818602fc24c8a01096e214c2e585c9075e105422d45d3903e24343bc87410e0622742e98a108d0711dc24c895311d6170a0b5c48112a61b3c36488b7112616b448185c2814b05ac052812082c722740b18645921a254a0b1c30104fe0a940da813f0f2a1c7c24185d30bca19142ff82eb0b5a20144fd809f0d8205ac0b180cb1176011c085439182e2059c085434787f60df41c74345921a0c044a989c10b6e11cc241889d0602205413f85d30c8a1e543ae871f12fe06d415281af0bca17a405e85ff0c5611041aa85ad100a1ae435f852511ee18c4065885f008e0e441a383450c8d18c604f80a305da191c1298936828720ac3be870704fe0c0426681430d92190444982eb02de170a0a1c27f0602254c2db83bf1112174c245864502860baa245c48b0b9a1a12266c90d060227cc3be870704fe254c2db85d30c8a13340a6889d054913361df827f0602122c34186870d0a181c02b81b5045e156431882ed0242001c00480ab099a176a509c0150d01280e13f86b90d6e230c30b889312fe0ba42e0823714051bae00a86bc827f09fc180813e8ccf182422a827f0602254c2db84730906222450986670dd6234646e87168ccf170c36e86db0dbe180c31a86170d22221415282eb0b96173404f89fb0cce1804039816b02c6032c25e810b008e0ffa375ca1b0dd616b43aa413f93821b3c36486350c8204fa061c9c111a2030a375c4a3094a09fc18089530b6e120c44485cb0bd2214c35086eb0b821b7436d86350c2e27ec17546eb84fe0c042bb825505d2157c32286350dd5222613f888893a7274c0654a1d8eea1bfc22a881105ae16b450dc27f06021ae435b88a31186185c449895313820bac2e18483094a27ea1fec48307f9286604e8413089528562e58a1510a5184630888530316285e1fd84bc942b128c50083db0906271c25e49378a6e0842011c025004624da509c27f06021e343ba8419011a024c2d686b90d7e230c47b82a5017a11041aa87710a4a0e52508c6dd0c8a254c24189c106420c8c13f830112fe06d44fd81af0b9617a417688530c56128c10885e30b7d217e4bf81b5035e217a507c36f087527ee13f81b5054a173404f860d024126f60b384b8911306d411788890c6108163de827f060220ac16b89f3104a261c35c86b71146185c44985b705d217042a78533040a15cc504854910511b5e4a986098dae1b221adc4a3094a12044a986cf116e0d6c4de87c486b7115424089530d9e18d4337827f060222a41ad82d70eaa1e344298609081a048406382a9085a06bc205440d881a0304216435b8902254c367866f11521b4c34886c9112622dc31a827f060216b44bf89fb036a0a943aa878d035e03041ad48b1895a22c24f7c3e3089118a616b827f06021ae435b88a31186185c4a985b713de25fc4fd82a5077e06bc06084271232179400585db0c0e18a4264812104220bb21adc35b1403128c500435b8bba214c48c835b0b91283626384c50b91282e24f89fc9413133c413440b881610342e44a078352088a502c89311e10966046809103e5093e127825903d9280e12a886286b7102c1ad842a94030f6c25b49ff939a271c25c49fd880e112a4fdc27f05fe031c15249f9802e004c020413f854a04fc17549f5899e158c4fa49f7899e27d6293850293e706e4290886d12fd27c60dc84f691cf0fbc47346658cca0ffa44bc8970b5927be16b81b584fe06d24f6c2a70853164421484f2882f105c00545618ac2015c35149eb8f0a1d3443149e98a4a1fea4f3c4c9082a191a4f2c18b097d278e44a85aa87fb0ff425b42fd879a099a0dac2fd036a0a8a4e5c4070dba1b7c33788e51396165a4f0c7b30fb61cbc36e88b705a616b24efc691096d268618f89a093bb0c7c16143f587ea0e024edc5ad13921ada4ecc3e904cd275e191832110c5275616b85ac93a717fc2f249d187c6242a4e7c6ab0af12736049808f09791dee3bd80170026005433d49cb8d22112425b8651868e0f642158383076a0d9c328865906fd2726449872e938f062c2e68612938b1b6c397436386c610aa4e1c60f031526f62d689af85a60b3c3d949a99352127c2538816935320bc24b882293430a14160499d905611dc40f4155844205524cbc8a512552646070831b0569234e076844e8f330b5416987988ebf0b6c02381f28eb720bc23b88228eaf20e429087c88ea715bc03283710a0d078e0f1851a8e9f088432985488e97194c2a347478a9a08fc1114743830200fa39dc73b0e7f211c2a888388e77211c41c8737898613ba399c02f13211cbe18f85c28967137c14685a4896312cc04284b08b1316242c585468e57106c26e85a48e4f13642884725856a0aec14681d2809b0254026470581da1e8a366c6cd0e0a16d238ec43f02b610ea38ac28f083a1692382c5b706021f4c23b87d08e0319ec23b86c48dfb00bc01682ba8ddf010c020851a888f111c16246d9834a1b62375c1b910f91b8e15b82b50482074a366c6cd0b6908fe2a3823f0a991b6611d81d08d9b1f9c23b87e4803f1c0400f46c78e3a1b1a362c7090d891af638c86bc8d6b1c8435a46b38e2a1aca358c6fd0d611aa637b86a88d2b1bbc34a46938e221a4a344c70d0d111a0637986808cfb1bec33e467b8e0a19ea33cc6eb0cf1) (q (ReplayFast.packedGroup 6 0x5a42e1402b88f216e2010c40908f210b2008c4ad06fa1122006c00d0e31003e2408924801b0944015802d005e003437b830f0571003612887210022003c00680e90d020084018870c815b15d42ee4031806200bc388852712090086008800f001a0084363409d87be118a010c1b90a420b3c13e82e50dd200842d586b90d7e1adc36188c11146230c2ea889310ba27ec15382a306120e6c2e589190bca18b4303865509ce027406280bf023e02b42c884f306860d943af89ad04d5139e19382c302e6170a1cdc55b13e20eec2da409d837214841cd809c876f027c08f409d859e16ac35c88a313f6008413e88c305460c2437485b50ab617942ff86b711260a9c360869110ba1b9438483b7019602744ea8686876f230421484e687370b3c0dc827d0a4216ac35c88c305460c2415388a313f61b0434886b710ba224c46086e90dca00842d9884f13e2131c26283bb10c202744ea8a150e1103a6008800f001a1a0c36b870907361c02056c27d0dca008432389f3098a218407480bf015903ae19380eb05850e361af83b707191b5e34187210e120b3c13e86e90dca00842d686b90d6e1b04451889310ba1a442dc85b5138226e450083070a9e1b5c386855b14611b5e018802f0a5a142235ec4190881192624c85c308ba0c7408e82f2861b0c342e6864884a30944341c011001e003436342518e421bec18f8011001e003438482510d521a0c33d86d707370044007800d0902260c20c801e84a31c8437d831f050a00ac37486e5005a00440078021001a00bc15b82b90d7a0b2417d85ad0d721adc4518617112621742dc84cd13620ba44dc88b50582120c48c82510bb90d061a0839a937b12844de49d781e2112a185c5cd0c920c2a4dbc5db0d6d21b618782f08e670c8c4db426d829e052c2e3426983c209b413446fd86021b2a015c011001e003436387090022003c00686bd0dfa21b42d482c900551bf6514872104f61ba437280210d721adc36088b71146224c42e86910b7216d451282fb04721c342ad8a010e66129451986fb0602133437b85cb13ae214c37e85c1059226ea519c721145222dc35b88930d821a4435c88a30b6a16e411c8a250e1a156c39984a514022174008800f001a1af413d86e90dca008414586a9059e2704518c5cb145f214c516c32513761702399ca010b7e170c37486e5004216f412d897b0e6612e2515c21f0a9128a62d189838022003c00684730902260c00f4a27914616d4273c66d0c8e139c2154a258b4200c4008800f001a00bc283854f0b6a1b1a436c011001e00342d686bc8e67059c43146f390da0a8a015c011001e003435e85a1005600bc28e87330e1a1484379484f8a4206e442785aa8de71bcc511c2790405288628885170b06079250fc4c5098e218250ec5db0d91259e0dd89668ad315ac2b480649437037c15a4a1180c2017c2b8449d893a234a107c2f3047a0be20cec251033a083a504c1cd0a05280e3bf801500261b124fdc3070aba16da4f9c4c70502191a4f3c2df11b5278626c84db0d652756161825705890dee208837b089922b621e843f02ba22b23a3c5a10e8d267629085aa930f15ec289493786e2258a499c093011a0e543b8475b88121172116c199045a084236ac19b037d199e49985ac8c8b1b2430a845a8bf317e436a464190a618a650685da8ba709640dc8780849700ec01b844c83e707cc0f7824b04d5133624283050b710da61b486550bc9115e347897b07fa24620b1c1630fbe1f4c24f89e0875f0c0c2db435b8ab216da1a2c43b04ab0d2c1e1837481c7038c2204163818609543e4884b05ae191441782d713e620543ad847708320d140b1432186aa1024215425581862132102c37b0369067e0cf8936836b1044224416b881e191a0a2c407089104fe4f384688187275409f87c50596030a0a1c5630a01030e415830104fe030c18f881102d612044a986c90c82224c17582e90b8209542e140c38f1a1d5438b882b0f8a0c0413f8667103e267424c868312a60c8c19086cf0d921b4c31a861511261a4443e82a5036a06bc0618144827f275409f87450e0e1df43de82d706b611540a18809130e081419183210c510d6e1d784568287108c16b845502860c8c266425584aa0d6a09fc9af111627542e9872d0de21d9418f85c3116a12942d6813f06021ae445189530b6e120c50145d393aa27cc2e9831f0d06287440349f3890219122e9c9d50e5e126433385d30b5a1c0c3bc8a1a8ccf0c7c09f8423063e199a4f2c843098620d24eac9e50dba22dc3e389d51091279e0be846e913b1494023889c81c7054c05880e2936b09fc4da49e591e220b24dac2ff136927761bc8392938706bc15349b1860616dc11782e892070fec1be8392913b0f6c1f1839291130a144ee485f8b860c8419185b90b6a12dc50083030772218a3a0c3c104cd1b363b58013002e005435446a18c2605940c546879402177450a860f07722792342c4811361115e40b882b08ae1b2431bc8931352170a22bc30104fe254c2d686b90d6e185c44982eb08ae170a1d7c82b075e18dc3618684875f20ac1d786cf116e1a162d586318a4a1fe21d7c30112fe06bc0d6827f054a06d441589f3104a205c3be87070e8a0b9436689530a9e0efc23e85e90c561a8431883af10be279c2af46318d7216ac28e8a090a05) (ReplayFast.packedGroup 6 0x1474290876705c601642e240198f1e006435c80cd92c21dca00cc45f0eee01dc03c807b0f261dfc34e84770ef61064451878f09c206ac04d8099012e025402d805d00321e2c2b8892b05f6033428e85210ece1e1c16e82010bee163c28686f70b4903363c9878b0aa2130c3c780cd10a100663c7894912da1dfc3c7845f0eee16a435b889300ee01e403d87930d3a11dc3bd841908e6190c00c867911461dfc3c787930a9e16dc17d85a90d6e224c03b807900f61a7423b877b075215144948975063a0c7c48d497591961dfa00cc1ab0a8e152400c8a310b861cbc18e885b0edd1a7632188a30f261dfc0d585b50b7225f42a7855b0aba0bec3c589750d6e1b04449885d0d22280434e82c9066228cc3b7885b12da0a2c17880190a8d28ce3bf89b90e46022c37384cd10b20a1448c89bb0bb91a7604c80970d3a0cea4bac78f12ea16a222fc7930f1e1dfc240845f0dba1b6c45b88a30b5216d44bac51d12ea1e1a22fc78f0efe1e4c24081ab0132025c519830f05161a7419d82c90b5a1ae445186430b6a25f42a7878b05e2216c00c896d0a8d006608e877f00f201dc03d839708be00643bd469d8d3a1dfa519c77f11e21dba37bc07900ee1bda33bc49f080e120433b4a318efe01e403b807b092a12643bd801908d5289e1df83b9097d285e2518a1680b301640ea401987520062507c4190ef527be2a884c3125613c4357c2fb035a0aca33cc6af08d1016604c80950406068c100401980ee016433c8019044204da33cc07900b619e409a8222938702f415280df0ed5242609a89089303170c4b9c1710895258604c809500f201dc03d85a90b5a147428f852505921e0c3b389578406073416786cc924312242dc48f5890e0d742154367944e0d9a467c3e513dd22c64718893116121ae210886a9173071c15c48958dba1b6c33788a3080a10aa352c8cf004118a614886788bc316a443784f2835706ac3c945998aa213c20d5c1ab0bc216622f9c55b0b69178626b87868557230c45183090bc20aaa2ccc5990f061e3c260878b019a1544428459993021e0a1bdc9730b6906ae2678786823311e42da40af8f0e06ac29380ae82270a044e140af8356147405780e7012e025403c807700f61e0c51885a90d721adc46188930b860dec2ca82bd01da1d8c08c811305be0b8c05e89570d990dee0d5851d0f0616a435b889314621dcc05788e30b8616fc12d81710e46022c00888530e461b9c07782bf0c5106ae05780e70ee61e1c04d809900ba16642d686b90d6e230444981ab0982167c26784d90f061a941ba8a31087616fc3bb857306f6243a0d5c7730f0e02bc07385990b5a1adc44986b90cda01ec0d587830d4a28c42f987770b7e15cc44a8381083622e244ac0e7012e025403c805d0a2a14442cd843b06ea03b400e876303ca0b8c08c45f381ce025c04a840706c217ca0d5c7730f0e02bc07385990b5a1adc44988e30d72228c391808b00f21b9c3c988951462170c2df831d02e215cc12d88f50a9e1b2c2da82fb029e24843bb8407090e0044224885306f2172c28a830706061dac3b781ab02ee0792490c9210836283a490ca3100f60e0428a85110b3610f4076872f0ec61dbc06981ab0cf123d604d80990b1d22563c980af01ce16642d686b711261ae4451809b013211cc2da854f1462249c2df45f3885e02f408989208b33025c04a8960880b0d5447a85b486f7153c2c740af86f61e1c51884050896113c1bc85f30d6e2254449885d0b8602bc2cc894d83ae111a2ccc573135614662cc85188be702bc2d644058136026404b867511ca17cc45186dd0d8216fc2e18573063a163c2a787930b5a16dc164894c86f71e1c293851d0ee61e1c51885a9112a1adc44988e306f6113c22589fd080a164420987770b86096c519852b0ecd28ce2d486b711261a9435c88c108761dcc1be87830e46022c373835509e606c42e4899910a528c624f877e815f025c04a807705920b543b18119023602bc07c4961859204644b049f989e6164c15344478b2a111a0acc2b7056605644fc4a2b85160acc514c315062e0192512c28d09aa0adc15985030a0a05641e889f9848a01924e8c25b093e282c203817113a211224d6c49f0b7e11241f1837e88bf11dc24c845e93271354283441787a605740324415882a105a4c1c44109fe0ae249dc52b11e7078428948ef8ab624ea1fdc3fd096e12e41fd814710c51d1e14784d70b3a0a34377828b0e8e0d44288851b115b14ac0f248798052009c27b471180ae1a8c2af4569863e2164160857311e50cfe3b18015002e004c34a40b3856e02cc38841b5867e06d2006c00d0ad11d4e00688ac8e9f00344fc474b801a1d4a390c00d0e9d0556006815480ff003403f4719801a1d2a03ec00d00f902060068080808300340204043801a010a377c00d0ddd15be006856e8ca700343294711801a264a386c00d10f1019600680648e130f441ba4701894e16fa1e1c3c307551bee11d82228de70b3c13e86f28def0a2c19746e9893e12da372c00d0082010c28e86930daf135c2bd851487c311341f0844a8d8706cc14082a6820f03b4083468791de10ba341c4d70b0e28aa256c40f092e1122255c47d0b71118e25585c2868711e44b840e9881e03a2128c359098a13ca074c4a7089500c625385c2805f101c226402d82ce)))) (q (q (ReplayFast.packedGroup 6 0x28962d385a4943b12044124a138b861cea1b9c3c906e505e62ad823910c502d60bc80b501f1283e0e686b585ba0aea31dc0150d69080613c852b040117f633a863b0bf92586032831912c11e2e0e1878a94171694146828f0085281e2d082b693d7133c288851b0a5207924f0c4cf0a5227460e288769387072415d4975860202bc2fc82ea823f181c08f46b58026005c35a496d8c3a179245ec8a3134916c616d80470b6222f4084496787d20e02056c5770159258606d82b488c311e4230431986360c64032495b881211d444b495983860aca1fac51307ea145a10ec21d0029255e189831100c9242e2e088b51215252641885210f81105e41b85210f8d006600c841682b300640ac493b803228aa49bc0191449003600c800c8ea700643a9474b80321d2a390c0190e41055600c81548e33006438c401580320052009c0190025005e00c80168adf00642b746538032194a43dc01910f51c3600c870c8097006402540f7803203da032c01900c924d611c830a9253101c4db85ac923b0064247848d00c9166626185988dd7006400b86ea92370f441e98440921300640e68a090a0a0f440ac488b911600c2474c01914511c9606d82df0e4923262d486b711c6282c360869111261ae4451866d116e127c20384810b7616d44b8842d097225ec2e185b9077a03f412d82391429227e240897c84cb006400b8a1284c316742d085170e4e09940f242238a96151c1308222874b00741d282248d530a4c14886a8876f118422d816f076d1e5e26186048e8319bc49243e787ce1d023c9c6db10b103ce079807c8f1f058c3e5478b83be07fa3c3c3f30c51090612082f087bf224c30a85c30b7e116c12d83df12151e0e14287ca8eff0f141d64777880e1dce50e85b48edf1fa40dc87b48ed711c42348157026d1a16342880908f2205a363c019002a005c00986c68ecf0994308c0190c2115a614285688ca3164432840c3852e030a28cc55512cd145628c85148ec70b5c427475f811e256a3a7c70f13d51c8e2b689368df714943af46f78b0624ea0f1c4db03c5067e117819e8dcf0974503469d834a1bea34bc4d713c11a4e00c80150026005c34946798032004c00b80150ddd18a600c88c88c2300543a74609914e16c2201c8131416213200cc0190ee5026e05e843081330a442d2401980321e4a02ec49908ee12da00cc77f0f1e1e5c4b086b71126174402e854f00321e0c04d80990806163a2e8c5730b75100e2938786852b113c44188ca819b006c09b405d8f1e1dfc02e8777090216d436788b70199025633788e8811712044a8407b86de110203cc0df05c20ada03bc0df08a501763c38797011601e403b807b012a100c36685d10036007402e82948ba317443b782930c5117463bf80af063e1822201c0190f0624a41b7896a812b01743b780950f1d02be18085b6812b022c00c87830a52026404a807900ee01ec05782c912ad02be04580190f061b2c37e82fb0ed6073404bc2dd056501763cb808b00321e0c2948099012e025403c807700f601743c780af08a603e41718203022206b40e680bd0d9a0b3c44f405d8f2e01e403b807b096a184402e877b081e1e3c3bf849f0ee616d436786d311ca22dc34885a912be112202ec0190f0601ec02e84030ba118463bf807900ee01ec239847712121dea045c767011624d43c7408b81161e1a0d5c235046607b2045c08b0f2d03ae293851281171e3c3b382d30b561ae445185b50b6e1dfc17d848509061e3c3b382d30b561adc44989b911c61afc2ea86b9114600643c181ab0e46022c373852708061e2c30885770aea03ac42987630b9608d411981ed01da075c4d588ca81d71dfc00c87830e46026c04c808b0dce15cc2bb85e30b1e1dac06f80eb05be13fc15d46118b761dfa2fec447123d068e0d181e48b8b03b4085445f834a074a075c77f08e61204075877701be1102221c2210a91075634b85a881d71dfc03c807700f6120423b8a0f0eed006600c879680b709f41624059898e065c278401989c2026404a807900ee016c03d878f00321b3422f86b90d6e230c42e80eb0a3a148402c87670ec60b5413e844305460bec07682c3058a0c7418f81d70ede07f40ea808905220bc2221c0eb00b21d8c3c785210ece147422f86b710ba026404a81ad0b8a07f40eb80ed123907e6229844281d707e43b1877f08be1adc471889301d6143625185bf07c6234a075c78f00f601e403b80190d9a1dfc0fc876308be1ae4451879313f6270435b885d1126022c373850d0ab6172c16c8723011603aa286c77f13820b64391808b0dce16d424185cb01d709f40758a2e83f307e43bb845f0d6e238c449877f093e27f446582bf080e1dfc24f845f0d6e238c44986b90e46022c46585bf0c8e130c4e841f980f601e403b80190d9a1e3c167850d08be1adc42e86b9118601ec03c807700321b343c78099012e025413e85fd035a06e43b381f903ae0b04162831d01ce0cec08882fb138517f613e8099012e025437982a705f602f419d8959022114363bf849f0f1e117c35b88e30ee6081421180fb0d821a4442e86b9118601ec03c807700321b34391808b0dce0b8c3b381b904fa1bcc153814b1432032c2fd85fd10c207641608325064e184222fc07b00f201dc00c86cd0f1e24543b185a900b300643c784e100b6) (ReplayFast.packedGroup 6 0x12d2578c81514ce10ba4e1c3191386019207cc01b01f12bbe0bf832e95db23042cc81b30a32228c261897d12562a7c14c83090c8e179420a848a92770a2c15a893b01c2090c0324aeb83ae1452574ca6707b10b0e0b3816505850da61da836895730c9c55c4abd902a2af441c485790ae2042573c1cf0a051dfe09082108ed714a450446b38aae15642f24589802e004c00a86b2875b0d441c0413780261dfc3b58013026e0eb211fc4cf0a4e14420f2c3a709ae21d411f85890dce144a0d4c1a903c90f862f2891900160f8407789d495cb136c3714ae38a3e200a11dc23b0449275e0e682e1056500be01d8037005d0f862ee886101de0f8242bc80106c220d22e3c80910ae2092075c4cf01d5128638681cb00c90f6625089d68497120420386b90d6e1b0445b866d11c61a444bd85c7028a27f412584b709720f640b280fd0ebd2b863fe851f10612b7e4a485aa8ba71da42e98764855f1ebc3ee82d9055d1e6e16782d50f352b760e581fa826f01841cf807d026d264e0e38992876b0eec1da84b695b72114261883685d70bac176427584ea0724101492787f2249a56cc0df05752b5e41b87dd0ec61f1a56aca990a3e295a4bbc19112ed2b4e42188350aa22122568c51f0a421eda479c013002e00f22fec6cf114623942fe88d28b0f161c479454d8b0e15321f9c54f13ed0be61f983f70a21083e10782f88ecf08642b385488a2f107c210804081ef1d9c31480f70a25010602080430a2d2b3e40788290cee2112566c80b107228a40a247678a2e1d9c28843f187e20fb42884acb8b8623ac2db421b90d6086c1098a8d00fd00362688219001a152a431c0b105711e2638987510f12218a564c70b0e921e04431409989aa026212fc25f05ed2b1e2a887d8958b16e42db8ab30aa228723bfc4710efe11aa561c1cb0a050dde1e8837690cf120424f85c310ce171a560c05f039e1c3255fc28b11d224ec15a81cf01b60192107c20f04492a26077805a950b170c2df831d0ae60552132c3a704ca2a22202c4810cda228c202800e828713440a146b18026005c00a86b094bb09e44f0c04b0405178e2bb85e28e470c6c39144618812118242fc9cd10bd06264e6818887f727341fd472585162a122d8c5250b611c8e02f872484ef018c13b4721803a2782130c01d04c11aa613f8a5c82270b5c08943b189be1c821d2c08707490d061d883408787133c391434b85161aa2122c34b0785006612280189273027c1084937882624e243bc1c7126d098e1e7850082a706b415d40e5838e21da058c0b102a603920f3c26303cd2af61b08804956b004c55a4abb8db623c251bc31f0fc519c633885c685970b2c3ed477789021dda216c7e3146e10b254fc3bb153d08fe1d3823e957303c42a14a5185ba294238ec71d0d7a2ade06e84529513194c5444ab5802a005c3444ab394e62112558c59d05692abe2ce80db147d2ab612e81a903cd2aae2ca842c8a870b3c2a14aa98146032a553c2d50f612a9614882f684bf097c1794a03802e280a4f6c8c1118627b43234aa3893e1fe225fc093011e12fa47ac8ef0b2223d2550c51903d627ea12bc56704ad0c5618a81c905160aca1d7c55d075d1b16240880c8cd327ec48c43ff803e12043624265825a11c212bc31504ea0864123c1c9048d055626f829102a9062602b85cb0cd2214c1ff8188849f004c132424d849e1704126825703d92a7e1df84ee953b0ef42da4921861224822f9c4830be5117e11d845e93df122413685b891fb23f446088a313dd2a2e0dc859890e318cc451897d151621c254dc0db05752a6616787cc952f0b3c3e74a95808e1ec2085c173021505a6180827f05d1042e0b4810a95270b4c3da4a918fea12043fc4a8f946222ba476c8ed0b812a3620f846b08d204b41cf8064951711cc1cb846892c30b7c4b046eb80261baa120c24103a12a261d3857d0a8d0d6e183835a950f0c1c2dc4077887601dc2204a8591660bdc12f8224950722c43a7427784ee255c1234a8192ae0bd2539ca73105129fe3e781b90f7129f616787d6933f0a444cf4a7b9062154441d4a7987e60fdc28d4a5994b21f1a53bc28b061e28d253ac371149d29ce240880e94e303b44444a6f8b52298635b889314c129b64228829001e203a04bc319012d29865188a6094d7166c09f4a698fe21f9c24087e2945728ac4254a67880e20523d4c49f0fcd0bae0b6812084a7247c3d4421185da0bac1298210910b221437a49b7939a1df20dec96d03791bbe4db85a883c719e40f186ee94cb205449687b094c70b7415b4a618e5e1faa152c2cf054904c6098807c94bf07241594a5d86020bb23c1c27d0f0528ee0be8a3a94b70c7c3f84a5983721f7252bc2cf0fa9295610c854a949f0a2c52748a7914e16a2529c407102505760ad815d057128e60428a3894a30c6415a4375879e0dd2527c8e90571293616a87a6949714cc174497584fe25d2524c31905711bb601186ec948f28dc48f879c948b058c3f94887910e1be23b7c76f0f95290e16787de94830d241c04a3f85c20ad251dc0b1147528f60418087096928ee0a981369473021c19748d984fe2362343c6870b5128de20387e2943b28744054a3585be286a519c84d093e20b2518c49f104d26264c48830945f20bc00788149457127c41548fb91f6170a514c49f1049)) (q (ReplayFast.packedGroup 6 0x7960f282ad051a167407080df01b2135c16e8041061a07fc139430d87a209ce032804b04e507fe2ce84d70b0e168c1e3874706a6143c02581fe83cb135c295830d069616742c3891b03c90d2e16e82b514a200641e88440861b166c2d1841d0836298c0e1804083cb29442bd8746812f14ac4268279078210342a785630ca6159c0f2859b0b3a025a132c1d70abd025e09e8839105e212c40281790a3e1ae435b88c10cda228c42e88e3134a208c222891d012e0d5438e40978f2a1d7438f84ef09ee16442c984c7098a06b42db85b507b2025c11a848314860f820f2c84d081a158c41c85670ca6153c295882f0af6135c42586f7069614440ef880502f21ae445189a51046145c1ff830d04ca07921ffc82f107220140bc86b911462694411866d00260e041a883ff123a111655e8a2e881b09e42bd852b0b1e135c1f38546878315ec26b85650b1e0f042a343ff824e11ba1f2c815157a11e4492437f8b061604009434b89ae261a186c08714f222b417c42ab89ae1c62150c89310ba1cbc2228888849f00c444180e883c706cc00386c30546052c4e941798a3e16a2021c4770b22228c32185b5007b14d422d4033894e18e200fc0370072016a00bc5bf04b6170a009c63b0dd600f4009840c802b148454540138066162400f86eb0d8e00f435c88c10d2605e41278015002e004c02186110ae6145428e852715161a2209cc487026f155c2da40338dd600f435b889307fe1a4c26b8179049e1bac00f82d70d8e00f435b88e310ba1ae446188a31182005400b80130086193c32680330c2215cc28a81e30a3a2ae413e89bb026e04e41cd89fb03720aac15385cb1232179450c88530bfe287c1f189ed11a6032a09cc5730d26135c00a80170026010c22b81e2826f1bac01e86b710ba05e412782d704fa26ec55c86b9002e0054009864f0c9a00cc2de83e50a86214c07784450c8e283422b401f8dd600f435b8893003e0dfc2e1401f826e1b34187801706961bac363803d0d6e224c192801f0d8e1bac01e86b711260a842b985bf092a0c7409b86930af615cc0098015002e0b94375803d0d72228c460869302f2093c021864f0c9a162409c8a210a3a149c34486b1125625f42cc84c311de053c0db830a82731624375803d0d721a4c00b80150026167c267813910e21a22150c0130d9a005400b831d026e0c3c1a582e50dd61b1c01e86b91146230434980430c9e193430885150a3a0a8433c89eb09821a5c26b868905e20894495897d0456053c54f830a8543005c3668325026e0c3c1a586eb0d8e00f435b8893003f007c5014137802e0054009867d063e005c00980150cfa1bac01e86b710ba224c3498179049e010c32780330b82170c2b98495094e12bc33d82a103c6166c09b852f05a60a144dd890a85431a4c00b80150b3e135c09b420f854e0a8c0a58239061906561da842a8273005c00a80130d9a0d2c107813900be0c5c4d34179940618ec24f8017002a004c23086810cfa05dc344829706960c3c1508a030dd618ec363803d0d6e224c16e85c302f20c744c881950bed1a063758a030c761a5401e42a194061bac31d8013002e005401e86b711261a0423086b10026005c00a86c70dd605dc53b82a10d11118637586cd059e1184501863b0cc21baa230c015002e004c02186110ae611843494695940a1ada340c8f10cf9196e50085d18ebe12e22afc52b0dad11862958514807b16b434982c9002e0054009803d0c220b4c2304457802e004c00a85a70ae6010c30885150a4e2ad2206c6b711260ffe2df837f893e280a19fc4110992191a00fc5bb0ae6127c4dc8013002a005c327864d0066010c30885a70a2a14742d488c90d6e007c42e88e3146a0cfc48f80ed05aa234c2ca841108260b141f188530b9e172432d81d906fe1a041ff852915690ffe00a801700261a04150840d0d250a8628f85a90d72228c33688c10026005400b801f07fe0d842dc897108620bec05e8429035a0a8435a86cc881b004c00b80150086184425a85bb0ae6145429586b1049e16ec465825b093e103436086910d7e23dc2ea86b9114622dc0098015002e193c32680330e5e26e4169867d08ae08ac4fd855d036e1b3436585b514ee08cc37d869488af0ff44bd8457142a22742ee440d8026005c00a80430c2216a428e86930ba214520bcc013002a005c327864d006623cc308801f07fe10342e189b9064a05e42d682c905a61a4c230c2010d0105e635c86c1116e228c348897b126216e45008178881b005c00a80130dba1b6c45b88a30b52227c372858886cf2054240884c86af16742cd80e113050c5620d836f0882006428340c98a4216bc437859881430b7418a4009914619b4204802b0b6a10ac11c814b077a24642e680570c02195c35183570012032414d840d15f2191a004c00901420d9a1abc66d081210ac1de864306c20d5c2af840d0192028404f86470a6a1182206c66d08560ef42068af710c121ae2cf841f084201040ef83f48d2b11cc3d784770f462a344358694960713641a48a209603101c4044aff893e232c44181448e7f1cfc4264afd903220842a8881c885f0084217880306c220da432c40710c91d063a0868e94bf297c0324afb83ae016a342c685104220b423a881295f3287c264855e95ef27cc140855f15eb132c3234af38302) (q (ReplayFast.packedGroup 6 0x290225fc4cf141111862538588889315ec2a4438781aa02ea18ac21b039e1d4c21f82b506de0a3a10dc2b704360aea173c0cb000e24e210dc5a1062a0a3a109c4d50dd5059e23b8a8682cb11f42f241618d9e1b744dc85e2823f11dc20784610a721dca053c49708ee1ae435b86c11146238c34885b90472190c207844b0d1212e425f864708ba0594053891905ce047a09fc47d137d040e0248a7a8203103c302404995a6193c080873f0ae6012409f810310e104fe0b084490d721adc10988a311262bf442c85bf0b82184c251831d064a177c44e89c10e8d040e39f817902cd0406327873f02062bf402481010b5a1adc449821b065a177c350410180920214080854f0c7e09e42c783e704ce0f2c535886b027d040e23b81028427126423b86b70d8222dc449869112f628041c340498c9e012457e84770e7e040e08188708093084c02486128437184c142831f0c9e16b435c86b711462174516853e80931cfc32788f1009221c2109c2130656086c009421384261a863a382cf0e7e193c22487970cc223742d686b90d6e1b0445b88a31126217447186e50d2225ec00b801f139a22742f183e31066234c2ae8a148427153c080837f05160c3c42d82f1025a084c10dc3d710e21cfc3cb864f0206012424283868427004c25a82710426086c2c783cb00c9177e099885a870f11244dc8386868710241b083428a7f22d42e18449094a227402784cd0bbe14fa080c1010e7d184e3f685df8aa21fa229fc75112150406295863f020221c2224c55b0aae20ca1c3c01711390da61bf86290a290796538894311e1002623c800883170a1c57a41679066155c2ac87810e161d2432787970206012424285bf1232266405640498c9e1b7445b81790e16040c24287970dbe1a444db88330d66177c2ac88e5040a12041b485a910621d2428e86db0c66197c31e8477077e040431f81e90a9e09e40f280fb0092062c0b0837f0b1e0fe425e838f02ce05941bc844b0a2a1654163c1d7058d062e2ac85cd0c26015c3318919040a02b40c584bd142e0e1c44e84490b2224dc104853e820704043cb864f0e261b7436d86df11ca22dc45186910b5205e42dc89b707fa12dc25c83870e1608e4344844f0b9a040c3504713820218fc3cb864f0a9e170c00b85bf0ae61c4c44183fd096e26f41fc889d12f622dc2d4851d04f2163a441c64f0f2e16fc38985c3002e040431f868f0d1a19bc45b88a302f216e44198883099a270413687e90e8e03fc53b81e49107155c44f47138aea280441988d50d1d04063cb864f0b5a1adc36088b711261a444bd83fd02022804456464f91062092080c7970b5a0efc3608691136e1adc44985bf11c61afc47b8485115a15d4463837d0e2620cc227855d0a3e173448186130202193a456c5ad0d6e224c00b85c3113f0c9c44ec86f106615743c4486f8ab215445644797893e227231fc86f0f2e18fa44eca291107154441444af895e2602438c7ff0aa21fea437c7c70f2f0b4c5694747958e1f52349c28505a61a4a38ec49913b50636016818c8e2b0b3c13e84e68def14ac13c869b87ce163a259c4b300f917662ec869a8dd7134c03e46e5912626e236bc70d063618e2366c51f02f221bc39b42938b5a1ae44518487153a0a4a363c51f0b31193e016818a8bf3129401684b8801319b40048020883b02bc2fc816888370e0c2154295893e0a5200ec01d16050aae00e864e827715ec15540d9883604ea03ec0d900f904a6094807c8247048c03e412f825e01f2067c0cf00f9034e069807c81a3034403e4135826a01f209dc41d00f902de05b807c8037006c09d40f5803603d233ec2dd0cf91ad638a872b00f91ac61b3882e825704ac03e46a590ee035415a46a3880e22c2149c40712de16b2148c29105251a5e2c885b5084a13ba349c5210f2d092e35b824b1126005a344c147029e12e2340c0410ed5145e23b851680e701c403985788ba3127c335866d0cde224c458868d12f6266400b85d08cfb0c6c19d40f7830603da33cc5a112f219e233dc37f0a2919e626c84db00f9193e26a89d08c9b28dc40a40bb817601f2322c37915d50cd619a858e8c7f1f0c2a887be8c770dbc283463985c22a6a308c49f0fbd162607682d1123e18fc44440e5803a1354072457f899e258a147c28d051e01f206ac0d500f90fde1fb84b485270a4c03e43f5803a136c1fa457d8afa15fc009455f85160bda29ac449089a125c38245178932252a06bc0d700f90f46352811882b3133c482850307a20562287c2211549118623b86451349115e2818501039e0dc403242438486074a03fc52900fd02ce2d180b2884321e4385441f8b3a0aca1ffc32d05e107de28881f70a350d2e1968012861b1adc44988e30b860c7c52342b18842107c03e41e5949a16b203fc4cf12110106020808107a20f4c0f282dd00fe09ce0ef81c303ff14ac13c81fa83cb036420e844080ff01fc02082dd00fa106c1a580df0562012c2958a2280ff010416e82b5056603640e181e500fb01f403f41e58082106c04083d105ba286c1e984530875020616e89910632297a020c2dd0b421674146828f0a5601040f2808106de0f4450889c301be0ab418640818a56168c16e827901020f4c22080df055a2782040c52b03ca25ac50882dd1386019406f804b04e901fe040807f0025) (ReplayFast.packedGroup 6 0x344025401f8d6e217400f4093803e1cc2048c01508ee26942dc845b08ba08e41d981410e21023e169872c811b005447189fd01de224c35185c3002e0afc320406b8c221f4a034c221043204bc09283a100c9019e2438362802b00543c640538006226a027c0e70a85005602786c1002901460948064809f1a4404780930efa013c25e4015802a16b2027c49f0f29007628f85ae802b00541678768802b005416a8760802b1e543be801d0eda00543b28771063e014418c86ad0a3e013c3c081cd0c7101463ca877d003a1db418f877100c21ab4027c0150eca147428f87810f0a15bc25f401d802a1d943b8806b00d2019c029804f00a205dc53b8ac9003a1dd203cc0790386036200ec51f0b520d84359401580ce01a4028806b009e014c3a7808d0ed20144035805300d2013c03380910f121e3400e8ac9002a1e4200ec78d0332149c04687690f1a0594086859d03d21e4403881690eda06b4148801d120902363c6808d05be1e440cc808d012204340b2827b00a201ac0298069009e019c3c481690b5606b435c88c1114605644fb8ac910de030c26184ef1256191c17d842502420aea0acc5ab0d72228c460806b00d2019c029804f00a2153c2db82fb0576037c06d87750ade2b2426186970ddd02363c681990ec205942d586c11176023404785c4821b1e3416987710a4a04340d68168821b0144035805300d2013c03380910f1204343b4878d0f2200540ac8780802b0b5c0dc8521002a188c12c41598f1a149c48281990f1a04343b482d710fe0d54350410d8f1a0144029806700d201ac027810d15921484048879104221e240cf82fb056602f4116410d842202f4046808f099e149c0ac82c90b5a1b0445d870d021a036c3b0422d811a023c16482df0b5a22fc3b042118f2208443b082db01220ae417d86cb0a9e27dc081421185be0ada0cfc9970b51030e028806b00a601a402780671592040c290837a8123024404680c3033e1e3416985ab0d7e175447b857b03e2075c28a8379011a024c1c98770833f1e340ccc5250ee105a60b485aa82d7158c1524169911a0962061c0c302cb0b4c3c640c38f1a030c28e8091011a253c35f85d511ee07c40eb851d09ae0234049857b0a3627743b8412181be1dd2061c5270a3a135c2cd859d0a161e343b882d300a2014c033806900d6013c56481e9011a024c2d786bf0d82175447b88bb0ba609641ca81ad06aa0d843ba80c30572110400c815d0a8e15241e2823d00c9030e04780bd01be041c3b040bf89a22b9a038c00305ae23fa036c28f0101001e16e88da80070a5c0b180bf03d2000c051802702d6185c451830104fe20bc44780af0b7208dc1df85cd05f21834323807100da001c0cc82ea817f000c42588c311460c0414b85b9148626d2038c8a3060216e4051861702d223640cc845900d9000e00180a30c2e228c18085b900e20c7c0b4819902ca228c05783010b720efc0518237004e05ac2f2875504fe0be4276806d0c8d01c6242882a8007230c45183010b72000c16789b48007228c05783010b720efc0518237004e05ac30b827f0b9a17942f4860d0c3a18ac06181e905f2191c00180bf00da001c0cc82e905da0c8c090406d8146228c0578237060216e41df816b004e17a431585e50c3a1734306861704fe06fc495821101560484038816d0459000e001806d000a1d140df888f12561dfa0b2c29703d2058a05fc0a3114602bc11b83010b720efc013816b09da0592051c8c304fe0c04154802512fe05ac30b88a3015e16e41df814d017e1384051819f0b9a1c443068601045e0b64323853705d20bb40b6809f05ce0482117c16b11460c042dc80af077e230c13f82a9004a02fc270814d033e1c4405186171096191c18f853702d1067e461830112fe0b3c451827f0c2e26c418f884a8147230c13f83010552228c2dc814d015e25fc0b58617084e028c0cf822f13620bb40b684590242182c2ff864e833f028c213814d077e00942e686010c9d02fe461827f06020aa445185b9029a00944bf80bf084e028c0cf864f859a032a0cfc8a3060216e405783bf02d6185c13f85fb0c02181c2e689fb045e26c441c82ed0646116409040bf918609fc18082a9114616e40a680af077e00944bf816b0c8e067c16c80bf0eaa20d450f8668833f09fc45180af020614bc4618301055225fc14b819f09d3295c41a42e78056032a0cfc8a3060216e40a680af077e00940b5861704fe27ec4f985cd0bd21834300862b05ce084423c88a312420c042dc80af0c2e09fc21380c10c8e04840b6816911b213a40cf44ed91460c042dc847d015e0efc0b5861704fe13b4327422d845a05a2327c2f90c8d184e3aa871710a913b622c841503321aa217cc23712da184a07bc2f901ed13a60388120889325a428042a589ae11220b5c78d11860c0413f816b017a0a920b5c2cf114613b43bc88c300a6013c034806b00a2019c3448ac904fe21f40b584e9015d13b6029804f00d201ac02880670d122b2432787751186228c18080af0b7211cc35e8355059e21f42d684ed0d651a264518689015d1ace35f86a191ee24ca344c54f00d601a40338053009e014446182cf10fa06b44fb874e8c9f228c4a984810ef9184e27486d48c0b1cac03e409b86aa026a2efc2d30f91162614d8aaa8a7f228c4904539810e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a435b88e310ba1ae4381833f10360fcc30ec3d906f61b2c24282350629186e241855706f517fe03486b7112617fa309c55906061b2a308c0ad10b1182e28e881f0fee012c292851f0f76206416e82791289175e28e881f0fee149428f87bb1032030c50781cd0bad17e604d88170d76207a0aac81b103e208c0aa831d1042026c2d686370d6d055641188210a5e141c3f2857b02a9141e142831f0136207c40b89db0b5a129435b889310ba0e9651682ec873b09f45164069813616bc40f4051843e08640348013073a0e9402844598e2a207a1a5c32b069510ae09482f28853156c0b442e1817a16c2160c81f013616b445b8703102e1a1411b415381b222ac276409b903e026c16987ba81370b04164881f05c2201c34281531032073416a87a308b210a435c866d114616e42da82fb0a9e283c04d85068853073440f85a90a3a1b5a0a9c81f02a6147c3fb415385c2201c40f85a90d72228c33688c10d0a0b0416485b905f626342158431017a054c21442e1902e0b0440f87f705aa1e8c1708a7710321f940bc86b7112617e22ffc8170bf323c441142c185821f422f8c4f1053a16da160c2cf103d016602c8287058117a60a582ee8bcf16b435b88b103e20a4c0b243298652079c32540eb86fe03aa2eec2dd0bb917962bd858e89db036427645e3916e174c01b41018986040201ec6b90c86228c23b89a5007a029a11bc68f0d9e1b744bd84b70b6a16e411b83b905d117760e68a5c88b3116450345d781b6116438645d38d821a4435b88930bf116362c6833a826f120c09b43f194e21e9a1d6c3f10759136e26d84d901a22b922e8c3fb0b9f1b2444987008b9b224c30a86488a1704bc17943db94320baa146c0ad02c909761ed850a835309740d44263851a22e2063c56d04c5030606080c7071d172e16f8ad88b930b5c0dc88991339167e185816489f30ce449242418db2090200cc4d309aa167c2b784f901ae04a4220801905e51716145886c8b47117432186748ac3125423689a88a87060c3c34537890a12e2285c1f10cc913b603e843c80f3168c03c42e181be0b840e6821a87eb166c1fa80d888730dc421c43f583be0fd225fc5ff031d122e06e815e88c30a3c43d445989a6135406844398ada1422219c1c3000d109e0a7826c884b1fec07685b0882b24341fd440b90860b3c3ec43ff92920dea1fdc1030b690f86424892b10690f7e4e585c2878b15642ab8164859726bc16587c48767071c4f34217842e019201bc68f006d0e8600b8210872b117c2a44393801608421c7c22f02c902360f88164800b00140464015802a184a1b1c0150e210d8600a89c68013001400a800882c3001400a8160867300142e841e3802a078a191c015000a2bb2107c015041d06f600a81bc862b001400a83e08617001449b42f9802a1582177c01506150626002818885db0054002890a85d7001450f40ad800a005405642e9802a24d2173c005002a0f7a16cc00508290afe00283fa856f0014205427f800a2832136c015091509660028015142908f6002875e846f001442f4231800a1722005c005001508be0028860845b001400a88528423001400a85f083e3005400285dc83df001400a85ce83cf001400a85e680eb001400a8074834f00542e64199802a17a202bc01500ad063e00a85e482d300542e54165802a24620acc015000a178a0a0c30f07fd048656889e90f7d02962048970809301244a840a3881e1182047c2850fdd00ee147803a80df069c06884d303a500ee06882b48073165424f8923119500de002801712f6196a017c0150c4a00ba01ac2e905de0504052402f84da24d200fc0e9057a00c2002c755005e1d3439c803b003e1cc4020872d0a4a00142d787550e9a00ec017801f0e62010404740058eaa1d3401d802f003e1cc4020872d05a6005435b885d0d7e175435c88a311821d5439c874d007600bc00f873100821cb4292854f0eb201bc01c8035000a00dc37081ef03e208c4135862d0c360704162859311de172c2da814f0b6d007e051801f122e1d52051c2cf0ea9024e0c9833a80771ce401d87450e921d540bc81210d6d00ee39c874d006a00ec267852713ee14041aa874501260dfc0b480a307f20e3c090865c814700bc3a684cf0a4e14041b789f70786028c2c7819904f20ce403281d1051e1a92049c739012600bc3a684cf0a4e14041b789f70786028c0b481650e62056422b4165835a00bc0b481650e5a072c0328159831e048a051c74d005e27dc0d683c30eb21d5418c89570e621cd405181630d7216b448a815882d306b40e281c70e5a0594398412381ae048c0af416582d21d52049c02f0e9a133c2938501086610e421a816513ee06b4049873882cb00bc3aa82c9062a1cc416b82d90e5a05660b2872881271d543a685ad02b21adc396885d097e024a0ccc755035a1d3429384cf1582072c398872d02d30b5c0acc755007200d42928627125d00be3aa81590e5200bc2eb415982b200be017873c82b3056439687550e7216b42d4851f0e9205963a684cf0a561d541678731039a1b5a0acc75502ca056439e402f8d6e238c017416585a61d520acc667005d048647180370076113c24f875c821b073416e82790a5a21dc10181fb0186283c0f3804b021e17da061c2dd0a5a073413c820310ee0c6c38684d3140e) (ReplayFast.packedGroup 6 0x1d2c10a82768b4709f42ca882b0e2e17e208eca2b023a168c4ae45ff84fa212441584770f5a165438b884b093217e64b282368bd7149c41e4329902220ac42484810651161e24c823686531eb4425827d10561c5c5158329125908261cb845883b7138456941a58abe097c0d241a1898608240d981db0341124622c8a3b0071123e077823088df05f4009403d881e1ae401e8557117903ae31480ea8553133c15441e38b22078a000c2810001092e24f824a885f10242174051830a014202fc5a10b0d003602f800c88ab1154248401b88aa006a1d5c455075500e6237803888d711ac01c4131826200e209ac135007104ae095803888cb119401c448d891a00e2233c48f007110662338038824f049c01c412d825a00e2099c13300710e7e1cf8038874f0e9c01c43a9875200e21d1c3a300710ac61588038876b106401c41e38b260ed2000c00103c50e76167839c81ab0a3c06a40198b420062157c2af1091175e56b8848894314b425040c1804a0302021c4990085161e2678ae4837b009c0de456b8b5221222a6c4cf0d01050614581408a6b0b744e1450b89ae161a283c4d70a9902fe2b580be89d7133c3b544db95322002258ca971021129654987ee88e3290c4254417882e2122236c75710950dce1a4837288d326bc3e2445988d200e2221c46d007109c6238803883a709c42c740d580ca03545248a5103a50fce14782c50fb507f60fe82e300950f763ee84770fa50dd606c807d09da0dd421f43ad875a14421ebc40f0ee50ed626284c706290e46148850a80a31524028854686a30b440f2432991ca08da170c2ad0c090aa62d084da847707641c941618dba05842dd41a5834a08ea141c51704fa047a122c8bd0db5087e474893a806700cc01841c187ba01920cbc0cb0551061626f844282ab084c27d8a74825f16442758686824b0ed41b240f589a618ea071c1b30015026e141800a8073208c41080390fa2207c04d85ad0d6e2174449839d102e208440f809b0b5a1ae445180390fa2038c4e08703103a04dc1ad81690d6e224c4dc82c1094608b2071c0390fa2208440f809b103612c42d686b900061f9436086910d6e224c45188170e0614bc41189c105c207042db82fb060e06640b486ab02aa194c03980e310ea087c1f9822d04b20bb41eb88c701f60c740978013030e049407a818481c7207c40b8821013616b435b88930a5e00e43e886b910460b8438188a3138207042db830703321aac039839101c501ce25280730b7d038e0aa854500721f44410881f013616b435c80030fca159438182e1102e228c4e08823038216dc183816906521a140cb84730a5e1b0434886b7112608b412c82ed07ae03ec18e824501c62a020aac70305c2205c410881f0136206c25885ad0d72228c01c87d100061f944e08823038216dc183816905f605542bd84d70a5e1b0434886b710ba224c34185470a92014422c827d145a08b417683d7118e0c743bd812f030e0bcc0c283510b3a039c57d851a8383055401c87d11042207c04d881b0b5a1ae400187e50af6135c3b388a30a9e151c28389fb1032149c1f381c08a0f00e43e88821103e026c40d84b10b5a1ae400187e51046135c2bd854f0a8e1adc449885d065205542a4845900a21a0c2d9881705c2228c4e0852f0d821a444618703031e05a41b1862107e608b417683d7118e0c743bd8187128e06140dc81b301ce077402d43f39042207c04d85ad10461adc44983919352005a194c2e100721f44410881f013616b435c88171146270441186c10d221adc42e88930e06174c2da85b9140208e40b4839d04590b86410881f013616b435c86c10d22228c40b84830b6a0ee44d484b6858b000c4e242c18d721adc451889302b216fa121c361097904be4cf829105e60bc4097821f0ef50706281858f04f207420cdc69b0a8d065e0aa80d880d30c3c14582b9056a0b740e94039903600e440e857b09ae208440f809b0b5a1adc44988b7052e205c38188230a0e1f94145830f135217e41608237150a0c7453b84730b8a216c35a805102a21c642a385f700c20d5c0708243149d00e601c85d70c1500e640f852f052e205c3818039103216a435c86b71182228c42e88e31042026c1fd892b0b32188c30d8685090a0bec0d685cb05de1c14142833f058a065c0cd40399042207c40b8703013601a435c86b711462174471861b00720b740bb81cd0fca0a1419f819b0316219410d82130d02206a0cdc4cd0c260594142830b072100e63fb87bb00d21adc47188930d72026c40b819b03820b84194803910450ca603486b711c6207c40b83d90136186c42e86b911461c0c19f83910fca0fcc3d185350e0a247c434837d13aa127c19443f3861e0a2c04d881f05be29dc15a88070d0a02f4338439187b21334309831485c3207c40b809b0c3601a435c88a30e061654432841108260c2c11882e114ee1f94266861302c90b8603486c111761adc42e86bf11ee026c40b87a30e0a21a402389d512060e4411641c190ba0a1c0ec84cb0bd60b14323820d07e5066e3dd80690d6e217435c809b052e06b417081c103b2066c16286470bfe0fce382886514ee1f920e0c81f0136188c270870307e6070418586188c47156411a86ca85c3207c13d82850fca0c3c4f382b90f461c1417043f3835a207c40b809b0c36)) (q (ReplayFast.packedGroup 6 0x1b0445188930d2216e4239844106e201ac4cd83f281cf04ac2b981a105960b3c3ef80ab06560b2428e8ad504ee09ec06c80d30fae085426785010a061f4c1b8806504f2163c37b819305fa27641f5851503ea0fcc08d81110dba10d407388e501d21162095c20b0a3a068416582cf01560cac3ee8207114616e423983dd076a2b5413b827b01a611041b887d7042a133c0328503032604ac2358039091628f447389570d3a0a92103c2cf0fbe1b6c103420b859e16a435b88930fbe081e2dd87d2837f224c35189990459068616781a10fb906f603588fa834312c416787d305961f7c13c80ab090216e436786c90da622dc44986910b52147403580e38b7e249c25b40ab81c60b3c3e980e305960b3c3ef832b0fba1bd405584e909b6147c2a780fb03d205e435c86b706e6230445188930b6a16dc2f9893108e6121425883b5032e0d540d086530816166411a88f105dd068606e8440832f13bc27b84c7046a06f20adc325064e0962022c82b100209f438b82c9145620f40b0852b0089038e41580e305960cac42482c9015609e440087db04fa1c5c274854f0b1611c4515815b081627940b080458b2e1a6432f8411082613d40d6829d0366080c5658231008a0c9419383470459056e2a782c90aca194c0c983ef053e091446540e388e202ac3ed882b100213a41af88490e2e28ac071868f0d1a1a2c47288a311261b944fd89c11196005c0b482bd045a0df422740e3945611c419580ab0fb609f4415880109d20d641af88490e2e153c0ad8187032614dc25e86530716102c4f281611542165c34c818f0826038c278415b865602ac27487db05922004424882b04fa11c4515815b032e0d641af87170a9e03ec2c6831d1596232c0198295060e0c2436e829f01e203bc0c781650ca60d84005840b142e06840f841978a9e0b241c2838300ba12f40c3858d063a232c14f86db0ca62794067415b945611c416482cb065602ac3ed827910562004274835f10921c5c2a780fb05f60cdc2db8acb07de1b3c36486d3057a0c9419385650d3223944498691089e102c1c2898f0a32121412c40eb80260874283401581e203bc00a40cf9182228c2f840af825a143c0af82b1019e0ea401c40ab859602ac16787df0f360f7c2a782c90fae09e42b787dd0326065c25881bf015e0cec0b782fb0f960c7c0358aca815f064c29687df063a0d2c05780eb06d2166c4398379070200cc07c811502b61242057c17f02f6060c08a80bd02b60f4405741bf85920b2c1ef80ab0f360b3c3eb8451032f15bc0c987dd0ada14b413c87df0a9e0fd406e87d307e61b6c45188bd0b6e119c17d84410b1a122c520812706d105be2b7819306261632055c3df09c20b2c16487db04fa0b343d6847104f215bc2b685631092064c1f780ab081502be155846a815704f43d687170a9e07a4215834b0fde000c18080af12ea107436d8acb0d9e05bc103820d0416170445a863503e208b429d85fb0c32165c0df82b70156065a215c19304f2153c19d82fb14562b2a155c2ab05610f7e2a7856f0ada158c1ef882b059e1f4a1efc47108160b2c13c83df0f360b3c3ee819308e2021c04282c907e61b6c45185b50b6e24c423982fb0962122c19d832f117a04b21f9c8cb11e20c743e5895706750f7e16487db109209f416687ad03260f7c14f83ef863a0c7c19d89570fdd0a7e51585c315961b6c17d829f0602228c43387ef0b6a2044096847309150f7e24c83cf823e145a0e9c0130a5a0dfc13781d30786099a1dcc3a70a8d0dce35b8893093211dc2f1433d83220dfa199c12d00710b5e14b82d708d10cae3cd87db059a1eb2194c34b05e5068e26481a2858f149c33d41db864a07c20d1c4cb018105760d18514823b212c0ed8843023a0b1c408882b1456101c0ae832b0cd61a2c19989250652272c25b89bd0b7e005c12e83830a6224fa199c48110910cae44985db0a6216fa0fec27903fa07fa194c82b14560f7a137c529099e160c0f0826f0a2a163c1b98500858f076c41a854f058e01b441e41e580061e4a036c7ef109220ac1e1852704ee079403687db00062aea0f2c52704ee0f0c26787ef109220ac51583f302c6115c560899112c20b240f287ac858f21240ed8835023a20ac2a7828710790a261488527099e128413d842a850f149c13b82910786255c26788430e2e09040bb83f504f2128413d87db130a04a406b816105e602ec31e831d065a039c163867a84830f0c293827712ae27dc120832d0656068c33d8333130909062938277052227dc4d982770522133c12082f30252115a13dc4d5131509de269836f0a01085626785291585071e29681cd11c20554284415d87720efc1de87410dd10476047827d0fb6076c41a811d13ce073c16f830f04f60ad40bb806f0a9e0ecc01d8abf06da17ac280411d8b2a09ec0ed88351056153c3d6808f04fa1f6c1878329038e11cc10a815d023a06920aec54f03b620d4047827d0fb60ca40e3821504f6057422a854f03b620d4047827d0fb60ca40e3821508e60c3c3d685951056018c1e78993023a1c9210ac48d08ce01940e78277042a293c07a807c838f0ca40ed8835011e09f43ed830f05120a1c3d6827b1056210c38b854f109217fc1da884b1456168c24283c5045e0cf40e382f3007211ac1f7834a838f04b409a84d5038e) (q (ReplayFast.packedGroup 6 0x139c1d240c58faa1ecc4ce86b91146230435b85210fbe1bd43ee826d06f616dc23d847d018a1f32136c7d50f6626743ef87dd0aa21adc00887cc84b7224c008823d815a1c020f2c14f09e22a7c11a826c818b224c0088031004e0c7c177401191c6224c20780310e0212bc008825b0389019e033884b1022215c3ed884910561204062840709f10316424882b090228ac339406780ce1f3c40588130fea05e435c80030fc60a9403387cf101620243fa81e50a5e205440987cf02f21ae445189fb13821bfc2f981690d4e18b400187e30d821a4435b88930d7e175428f80ff0f7229fc0f9824d008e01cc12c4067802a019c3858837143a20943ea87fb0b5a1ae435b86c10cda228c29f889310ba1a441fd85b90b6a14bc183836310720d7451385d3140210c4062839d04790aae2d680c18d6e0016416884d112626e438d8a330009019e15585ad0d7219b445188c3057a03044fd89290b22131c03342c38af601aa060c2bd0b5a1ae44618885105a21342d686b7146606da033c4c500ce030215ec27d05571f4c2d687dd04961f7a152c0ff05ad072e208841300ae059432b822f06ca072a00fc12d0ca6007a14ec29d0b510a7e1ce85ad0d6e238c44984af0bcd0a7600486b883cb202c40781e51026154442787b90dfa03fc3f140ab909a20e43e480ab108d0a563f9879d01d303b407442878372130c46088c3004e13cc4bf82a706be0bfc25f8aa884a7094c41c4281894615d44f1427f893216b435b88930b7e15d400b86b90c8611d4204895b0eb6116c2e9818b013e0e641c9426f802a212c2078839108e1f7c13e84c30c8e1ae400e880484a7209438e87e881cf0b7c0c980db0235015650084b70972097402a823c801b134407383a7001909261988adc8477111c2088413047509164aa87a484871fa43f1890f0fc108fe3d48a4684631d0c05d4223882608c210ec27f09dd085607780e8841b276c2b48495041721cc22c412f89360b0c25c40c181820a9c272812e840f176427841ff8932102435b85d305cd07ee0b5826f0d39065623f8194804f130c2aa8026836f224c4dc8004804f06dc27840258052009401389f90de907ae46886f483cb203c261880a800b101c00241df84420e4204dc2810135074e1f683aa839706cc2f041c580ea273a0dec8250a3e1fe2099c3a30072007e00f81330af90686096812b08822adc21d417d876a0d1422c417590721fcc4028847050a147c20784c30ddd059e44884f6825700e4473846a81e3103c12940cf92ba20ba064c45303f210f41a68708818f1cac25982b88173147c47d40ab8372032204ac17512e5024623c8095085d0226147895900f901ee1d1854a80db098c15a80d900f60a3a02ec03908b205f405c404580a2216a01bc36b04f214ac2c783cb00ed007e096819f076204d200ac05d002a007c2bd883c803f00542b9805d145611c416582790fb60cac08e883d06fe16fc36d88a3109207942db87ef05f604aa00ac05d002a11c4055832b01f60b2c00f840b107a047441582790fb609f4295858f10920fe43bb8811006e20d4143806c806f09f4415871702c2165c2098a2b100223941028699008a0d7c01b844f06fa0e1427880cf03661b6c00589b9074100de15e80f111962b2c36f830706121a44121401f80ba02ac165883d0dee250200ac2cb0122007c2968014803f01744008591145620ac23887db0e2e15cc2df86dd0db62394451844b040a20f4077857b08162124265835b026e27041c7401580ba02ac165884904f2163c1f38091006e20042c884c1145620ac00f84710fb61c5c16485470816132c2648161107a2394044844b00220ac400a8459007209241f5846e8123130402e80ab059613a44f28907107a010e37b8546806f11cc2c884c100ba20ac00f8471059602ac19580fb0a02140c063835503960194233884909f212c200fc05d109201743ed832b01f611c40d0882b08ee129c2078717006e23941ec801f0db61b7c4518643008622f434889c102ce02442ad89fe8343017419587db04fa11c420780fb0b2e00de36e84a7105611dc4dc8036833f0ea426e8546830f17cc0f588ee82570cb44bb41238b42137409a82f681d704441d18223007211640be80ea81cf086452a834b08322a0206ec3a7069502260e281df03f501ae34184d7030a151c1d383a907460d2c00989570721017616780dd0f9629f407382fb059602ac19582c904f201741a5897706fe004c0e981e104d202240ff405d859629f42958279059e01ac3e980e705f602ac19582c90b02163c1fc840100ba0cec0c38193097a019434788b70b52085456a405d81560b2c13c8a7d0a5616042c783e908020fe437b82cf00d61f4c06e87cb0fbe1f7418e88cb11f61b7c56a8691099e08fc374805d0942166c23983328223135c2c283b881bb0cac07d82cf0fbe1f7406e84b109b61f4c240831f080e092c2d48aff06720e1449240dd85960b3c3ef831f05ca29f407382fb01560cac16480dd09d20b3c3ef84db0a3e06f206ec2790a560f0c26782770afe128413d819301ba0cec51c81d302fe048c21a811481cf0b3c3eb811109d20b3c16580ab0256039c2b986f70fba067c4a0840a82230b2c296832b034202ac13b82cb04f6034c06c80e7025615cc16787df059209e42c783f90fa61f742d486b90d6e) (ReplayFast.packedGroup 6 0xc7c231405b907e0096053806700e2009442688390e3e20bc402851f02f21ae435f86b71182228c00185d510ba27ec4e087f3013a14ac04b88470e76130c30d859906b209f43238165035a06cc0fe822f03ae02a402d409d909a20e44fd851f0e3e1f2405581b90736066431781f3015e2a52012c071014e009404e8825106e1c2c51486610b5a03f435c86b70d8222dc36588a31126217447186e50d2205844bd83070b6a232c1ce81c5090604140ad409d804a01c4053809d0b5a07ac35c86b70d82228c449885d11c61a444fd80fd0b6e0c2406585f302ca26e41ce82590a1a07c2082c3e30939032e2d686b9114603f42db85b513f61adc42e88930d7e23dc46081eb00ce108c213839d077606f43fc832303ca0e34414859106f2099406540fd84f214ac2a781030782044413385e4813b01c401280a704fa09e4295882d00ce28cc2d689db0d721adc36087f11186224c42e88e30dca1a441ce85bf0ae602740718803040a02bc28f80fc815f0b0c2b2865312ae119c0c980ae81fb230438d8adb108a13c432382810366104c1c940e38f5e0abc32288d2813b16fc2b987f10e36153c04e82c30b1e038c0dd884507f20efc05684bd02920592065c5ab0d72230443c86b711c6217444984af116208b4544821c804b019c03880a70846009441b87bf02c61fa406281050a4a209441b870b145219842d686cb0d721adc36083070612228c461889311c61a442da8017090604940b281a70616104c30081130196062446383e301fa113a082c837018a209421185ab06f61ae42418485114616dc183870b034e18040cc862f02ca16ac36086910d6e224c35f85d50d72230c4128a29002e09ac092830b082606bc08980cb03e6041446386fb031104964718893095e22c456440c58a9e0b0c081402582c601c40538067084616b435c88c11146230c062813f024a147c012809b0be60e6c3de409b8a3e16b435c88a30b6e16d40a789fb0d6e238c42e88c31182109c0b2818f093e081404d814709e20f6c153414783660c2c30e41258b5a1ae445185b70b6a053c4fd86c10d221adc47188931182051c29086f10f7a04942f981650cb2059c27a8591098a26b20b3c1b309ca052e14c830b0c8d051e2d686b91186230401285ad0d72228c2db85b5029e27ec36086910d6e238c42e8893118204940b389f109de06cc14c87bd0b2213142f984af062904960a783bb084e063c24f8655036a049209fc5ad0d72228c4fd86c10d221adc44986bf0baa230c45b854f020615442ad857b00d61f9c3b787a90f6a221c4bd8661002e14840cc862f0d5607cc039857904b2231c08288d6818b16b435b88e311261ae4461816300e2029c52c8a330b7e005c04e85d70b22130c25788b1038902762b987f10e36153c03588450aa609f4107407180e202742958839106e09e44128499020216b204ec071013a025c137409d8b5a02740538071018a147c13c852b0d6e224c38080310b7a04043fc40c584f214ac35c88c31182019c21180250d6e224c35c8701006216f406281018d821a4435b88930d72228c4d284770a9e038a062c323013f238c449840f094e1c0445884af002e071204ec5ad15c6029c13e86b7100604040084071814e01c441c809d024220dc38585ab06f61ae435b847b08fa228c2db83070ff6059404ac8e31126103c12d80950061027609085ab0d6e20dc081852f00221fea038c0a700ce027442687c908da267435c88a300e226944174071909a1f244ce86b911822a2c42384d70af6153c2a3839711460e6c4fd871f027e066431786bf0baa06e421181f3100a267435c88c111460e6c4fd813f034e18340c78643118601c40dc8251008e026c00085c905460b642d983b6813b029c03380c5028e048421185ab06f61ae435b8477118221e4191814b06f611f42d586b9118221e423d88a313f605940b486b710ba224c35f85d50c86230c0dc8763049a1644175871511ae08b404f84a9013a278a0a3c0c50bae130c20b85ab0d6e004440140c5814e019c09085ab0d721adc46088c31126217401280c50aa20e740a3814b80221eda0a3c55d0b561ae4451813f0ab60664317826b031e05a42a886b710ba224c35f85d5037207b4379871503b216cc11682d909520b9a062c5ab0d722304461802514b216ac35c88c311ae1bcc0a582390d6e1f1c35f85d5018a200c2a98010818b230c460842305f206640c784c30c5e07cc4018251008e026c10782870bb5029e06287df014e14ac0f487d504f2077403383b50faa1bd43ee85ab0d721adc46088a31126217415285b50b6e11cc0a787d3090626e402c822b046a0ebc2cc84f10f961f642c9857b078228b4035806505da04b4199831d0a8a2a02053c7d5014e051c0eec51f0f99051e3ee83dd06f501662d586b710ba224c35c88c102d20bbc30f8285063e2684516805903b9029e06282790a561f7c3ea86f50fba153c081855b0bca0fe43e983dd0932051c27180a70b59051e2d586090d6e1b0444986910e5e12ec0a382e8818b019c06283b50faa1ecc4ce86b711261afc2ea86b91146230429087df0dea1f74152837b0b6e11cc17d814f02c61f4c3e5848313720bbc11a8027049a1f64176857b063a01ac329812d0666151417a42a590ba224c3ea87dd0a9e040c2a8857b00d61f2c3c1826d863e)))) (q (q (ReplayFast.packedGroup 6 0x1f4c3fc85ad04fa1ae435b889310ba238c1ce87150022103c4588215067e062c1c94003801620bc383882d0fa600040068003101216b435c86b71146224c42e88e31242006402b882916020d6c257839d0bcd006641685ad0d72202445189210d6e2174449870700ce20a41ad8b01053d000e005800d0002000c0b1805700d61f9a001c3b500020f0c41687d3099e09e4250805108ce16b435c800303421f9a005c0190e362134005804f102611d42d6827f03fd013e00c884d00161264000800d0a4e133c1e185ad0d6e224c42e88e3114216fc18e8573009e058c3f88957095a0de428885150b3a06a4178404f863a0f0c29384cf04f2128452d895701c60b8c049400b80321f74426871b0002003402788130b5a1ae435b889311c6014c02b88451466294c20186a3002e12bc108827d031603bc19f800a80a716b435b88e310ba224c35c8813109a1c6c0338845073a09f45298403067e06fc0c5848e809f0064426800d000216b435b8893009e058c02b806b0fe1013e1da80010786133c13c84a100a2119c47881a10fe10066000800d009e015c02985ad0d72228c00c881506ce1f7c4238a67112e16e42da8557053608e40d18646803316b400c824b0f9d00662d6807503d6006203ac24b101d014e0278001001a16b435c88a300ae014c03589a50a9e0902011c4770d821a4445d86b7112622dc24c83730b7e005c2e98a0100460714160823680d70ed412080750add014e000800d009e015c0b185ad148a1e3c37c805280af05ac36c89f4809f003402785ad0d721adc33688a310ba238c02b881506ce1f7c04b85b90b6a14fc1838589108e155c38f8a6715d2062c19f831480af00042d682790a4e02a40338057049603fa02bc5ad0d72228c03587cb099a015a035c6b91186221c02940678af6158c03581fb13e9013e13c8001001a149c26783c309420fd42d686b90d6e228c42e80670fbe025c00187f312ae01d44d2854f04ee09ec14880d7051204a418e804f017501d623381a080cf16b409e80010a4e02a423380510342015e2d686b711261ae445181eb00a61f2c3ec873310b2184c09b828c80a71ae400180190fd9014629384cf0af6014a006c83d1082209c41f800d101a092c2d6402d803e09c41d483a705220ca2006c00d1079006635c86b71146224c4e08056801b210441f801902c6209c00085ad0fd61adc449800d151e1f5c2d686b91146270436086910d6e238c44986bf0baa1c3c51887fd10761f0400b83fd06b60b04292816502d2029c0168171061618b425e844f035e0e240f9400d8ac601441da80af00b60034233806480af0d6c09b80ca80a312642b184d1114216fc542831d0ae61d9c02881d101ea1d2c148831305e500663eb8019107d014e2b1819a803309e4000852d00a6169c2d6801906e20dbc14880751082015c033856f076a037203ac52d0ac6237c13d80d8803316b435b800100a609e429681431082019c5478099076a0c742298075003210ec269848d00ad0266171852d028616b435b85a700a609e40338a8f076a0c7404c816f04ee015c069848d0881037609680dc80af0a444ab82790a5a09ec02b813505ee097c1798aad0492089206ec4670255026e233848d00c901d62d686b91186228c00085010a0a153c0d685b508e607e405e88d680cf16b402bc0a9104d014e02987ea804b1d9c0e0400181360004515884b10561f6c41a88490e2e019c211883d01ba1fbc01280ab1086279403a86dd0db61a6431a88e511460f844fd85f31382015c0d381650cae18040b384f504fa191c19f82a715520d941c288d280eb000403388491056212c51587db107a03743f780250156279442188350e2e108c00b85bf0aea03f436786d10d3218d434f827d1332165c08f8101042207bc03a8411082617ec331862b001606cc36184f505460d0418383090a822aa40ce85fc81fb212c51585bf00ce212441580dd0fde1f6c01280ab10861c5c4cc815881370004515884b10561f6c41a88490e2e019c41e80dd0fde0094055884313ca026c36786c90d32224c2cc80170b7e06cc2ba827d1332176c11684110445026e41a87db1092019c01280ab10862a844f2871707c217cc4e0816501fa1b7436d86990136166207ec849106a17cc3ed8067004a02ac4218aa10e2e2704065c0fd02c902ae29781050d92224c2e18a85063a03640558477081e032a012c83510921c5c2a7811d0aa2031426b857b08ee103c2a3839708b619fc32185f511ca1b6c36980170b7e270401286a7119e15e206ec84b01ba1f6a082c5b5134a11cc0574101815a17bc0f840fd937205642df85c10946076a06ec2c51091032e30a82e702da1172012c55d085100060008025106102be1da801f0156037401c40ab80b6007c4ab8a8105e6086414880650752119c01c40a98932040204dc1b3029501ce2ad848306f5016e24685650265000602d80251082019c21180250fae1c3c4138a310b5a1ae435b86c1116e230445188c311261a444bd85f313f6005c0c781650caa029c2c8859508220c2c0d98001054601cc28f818906ca28042d984f480e716542d686b9118622dc4bd88a313f617cc0b2830b03660a8c207859103321aac35b8893002e1b0434888c10396026c2cc80730b660afa053c8e3112612bc541409d8aba16dc11a84f080e3) (q (ReplayFast.packedGroup 6 0x8c0428527007e133c2a7850106aa16ac02880a501e902162d5803f010a00341bd40cf863a170c532400d800211cc011802b0a4e039415886b710ba224c3588a691342216439781d70ae6125400640858b561adc42e88930d72185c336803f0056008c0398527099e153c2808355010a030c3048305119a29b45178859078a0c7c44482850a66181c01a40c38d6229cc2d9831f10b20a1452540858b561ae445186f90fc61fb453481390ab2019c2d586b90cda18242f484308107000429384eb0bba073406186390add00fe00085ab0d6e238c449802b00460f0c18c852701de0194070826301b21534267800f0a9e0dec239844106ae0dbc5058a20801f000405f83c30632149c077806501c2098c2a68277051e258414a80010a4e09dc14780d901de0f0c03280e108a6037421e8157017600fc0428083001e15cc38080ce817f00041e183190a4e03bc03280e104c60364233806d087a0b7c22940738a4e03bc2bd816b13ea050c373869d0a721452038c7e90986090a02cc00108e60ed439b804986aa01da011c02300e6040c0158059024201242d586b90d6e23044518893084202fc2db830506060444085847908f601c43fa825b02c9042e011807300b204842d586b91182228c05f802b02160122088cabd0e75042e08185ab0d72228c2db8303060a230421086b711261ac450e8a911566130c487810a80b3008c03980590b5a1ae445183fb01ab287428f8a9080b307a40118073020616ac35c88c1114602fc2db83050606019c08185ab0d72228c2db88c108420dec55986b1143a2a4439b835f00b1008e011812101aa01cc08185ab06f61ae435b847d08f62304451889310ba108405f85b7060605940ba8071047a03f2011c02b0a560fd406a8073022605d42d680230379035606a812100e6040c2d786b91182108435b885d1126228c21186cb06f602fc17d814f060611cc08f81111072211c3e4873b0b321a4c1dd81b10b3d0446039810306f603f408883f0823f00041da80df0e4628d4220825500b90356486800105ba0ed4039810300560fec2db847305f6035433c80df146a172c5588441051e0954095834900ba11640fb812707ed044e000802b05ba01cc08185ab06f61ae435b84731182228c449885d017e16dc17d80d50cf2037c51a8ab108820a3c1aa83490ad21cea088c3030b561adc44986b91182053c261810b83ca2a7c399861102c902fe081842107f616dc0a787ed0fd2130c54f80be81ab0004025807300560b7429582790402080c0eb81ad0b5a1ae435b88c110ba035441c88050d8e211a06ac07301aa2684082c7e10a3e1fa206ac9a10fda16643f4409f8fc21f8c1a187e880e7035404f854f00e6038a04fc02b01aa14bc039840d024216bc35c86b70cda027c1f240118fea004440a40738056010c09085ab0d821a4435b88e310ba1ae445188b701aa14bc08282530046269423b849712f601cc38f87f30aba255425c8285025e0d82082c7f9002220ba07ac81500462022028c47900a10356297802b0192035407a854f0ca6041409e81210b5e1ae433688cd0d8222ec35b88e310ba228c46085b702221fcc41c8815100a1f243d8830311ea243c023892d0216078a088c5af0d6e238c42e889301fa08fa07ac0010056032406a81210b5e1ae4336857b09ae14bc2a38549033e0e8c439845f03520a3c18c80f50a36166c15c80bd0162044c2d786b710ba224c35c866d02221254235847301fa10b2089cabd15e1044618685ae81ab000401580c909ae0b742958279012e0f0418c85ad0d72228c206854f0ca6159c2da8111009608043c586e710ea0ea406a4111800211cc2d686b710ba224c0158639155e070c53482b104190326000857b008603ac32980e108ce1c8c06440eb8002135c0758549033e117c1478a4901c2085c03e4043800215ec26b804100850416391800081fb0a1413640f580020c6416f82bb01a2036c10b40b380020ac40e180b281d70ed426b8063091a03aa077c001099e2b02071c5ad114a005206ec7b111e21e9206bc4090891034e0008877134a223c2a782fb04ee00ea065c881053902fe03387e9013a0bba054c0010ade115c13b85a109aa084c276844109f621ea053c7fd0a4a1f0204cc0010ade0c640328493039e02fc56085090b42218c095400380061f0a035c06700d5024e14285ab0d721adc15086468057210453085ac8043019c01585e9004101d60338839104a01ae23b858680cf0a5c0004057862217b200ac9a50029015645486fe802b04644044001802a0002029c3050955014623b8808807b18c43de4019892e00f2007c52704ee27dc1c0815c801b149c10585148017228c31985b50a7a11cc10440038ffe16c43d540018006002c000800d1056212c24c88490fb6003c02b8843023a0a0a007c82b09321f6c424827904fa0144421811d079d002e00188491056002c408848110961f6c000800d0032015c08e8a2b1262101c33b86cf0d921b4c33788e511261a440078911095e005c4c7805480332124415881109021f6c00084e100ce047449886cf0da619bc348827d0eee19dc32886e880170004001884b001a002c0b1805700d61fba005c3b500020f0c3ed8849099e09e4250805108ce28ac16281a10fdd000e005882f0032000a027c3c502ca11ec2da40198e0e) (ReplayFast.packedGroup 6 0xacc03782b11449005633688a300410016002801d012a0004004801d14ee03ec0908014803b00040048a7701fe007441b8803018205e200ec00100120c3c53b80ff01f60a2c00a80d5037a2b8400e84090046040c1fd80530b9a1b22011c00108120024187828b012e10342e6854f0d92046200ec001001203ec53b801515c206f406a851d01fe03142da86cf0d921b4c33788e50d22015400e8053004628a43fd895f1599008e28f8aa3036d007600082790516095c1e08960802b008c2d440058002002453b8015106e200c00e86b7000a204a00ac0010012005453b80fb024216bc011c6b9116e228c33688c100120b9400d800f12020a7404688148037019c08183fb158a108450e8a91029e29cc261809d11de0bba00ac001001229dc07d80ff0046002407f81e90b5a1ae4451801501aa006c57040158b5a1ae433680150196003a00ac0670b5a1ae445188c1158a040c1fd808b143a122424385c7032d003e0008009061e007c42d850f088a0c7415888fb092a00b2006c00103aa1abc4284009800200240068799009a177c04a800f05920aa42528035002a1144073802f0b52147409080ef10ee15bc032857f079a0db4068803b02360cf419a402f806a1a542ef40158002003416480150a4e03bc43b80bf0786034c18c80650d9200ec0c9889304ee163418e8030802b003409085a90d7200fc45180c907f618fc23985b705f6047a004c001001e020c00682c9009e09e429580b900122a9c017804b08a609d41018013007a120400a801b87f616d42a7840c802b003404f8aa680270004041852b07ea010c1ba8103002615cc28b8015091a054a00ac0010102019415684670879004e000852b07ea010413c858f006e2764040859d0e4d00260078083017209e400682c90092114405d810300a600242b9837f00260c744bb82fb158a1b3c36488b7112616a442c81048027170447686dd01aa23e2004c00f0106012400682c908a202ec05c810300a603ec0278279010e01840098377078e0f4c00a81910186136400d8115016a05fc0c0856112ee110c17d800915960c7c08240158002021c0078083009200341648451017602e4081805300260f4c1e383770a560184027801509b203e400d8115022e01c419b859d00ba0aea00ac001010e003c0418049001a0b2422880bb0172040c029801307a60f1c07d804f051e034403880b5016e158401c801500121b244e4810480e3000408a8337147d01760fa851280a7014c41c4013810e09e4007852b0b1e0f241e583f901261bdc00682c9009e012422880bb00c6089c03080830172040c07d80130322030c26c801b022a02d457985610886014400a80090da6277c0de401b8172040c05e805d002a006c04886c90ac21934457405d800202e4081800d05920ac402e835306f22b3c03883fb01aa23f450e40718d9e1b2434c88e5116e224c0388acd0b521cbc28f8aa28187000406880f30229004e2958013096a0784134867b063a259c06685610886170c4758014810f00040078083001a0b2402484510176013c2958319010e28442b885350926072413a80d103fa107c08784d903c21c9c2c6832f075a0de418e818302f6110c0198174810f000418c82790b1e099c0438a39045217dc0c9824700c902ee00082790a5610341e086530632036c0c98aaf0cfa04542858aee80930004007808301720034164804f04f214ac02080430152163c2b9804906fd02e64268a5b106e28cc05c88028093000403c8103018602ec41c8847100a05d4366848d009102ee000810301760dac03b84730ba2123205dc00101be0a3c0798a3501760bec09885cf0b6d030e00081030322037c18c853512ee0c740bd815f08e6119c47681748153000403c80df014a14d41338193147219f2052c00107960f2403b409f8d9e1b244728893047e0b5406e409b870e000204ac2d30f8d024e2c084010b1d014e4238805157a1b32027c273000100461b6857e8013027c2d486b90d6e19b445188cd00a600243fa880b002202541d7804e811b0024042c06b101101fe3e382db0f5d01ce16a87ae801f003c41f406d8b521ae433688cd053a203201ec2d50f41003e00680850bbe01cc042807f001a1e6405385a9006a177c07d82c9007a00041da80df0436073c04d8001001e01b418d80a880ff003403f85de810b0004086884100ff2b845374073814e16a4413803f916e0dcc03582db0de100f624f86b711261b142f1403585a61ef2017c2d50f4900ae00082dd00fd0036006884d005e0034015803d00e6211442687f114b60a14401871b010602fc3e388130a4a16ac35c86b70c2e224c42e88b510b228b427389a11112079c11681d90c1a0adc01a853b0bb500f600687f1106e200c00e86b710ba224c28f884d01fa130c049402f94b6222a011c2ab106d003e0008441087a13f41b78460801b00ac0118527001e133c2d686b90cda003402880e301ea153c06b400d801e16b435c88a3005e00342da402f801e00ac01185270b5a1adc42e88930d72185c3368073099e153c280835514da28bc46685590aae00f4489802f063e222442c872f060a22d42bb8173011900be033802f0fc500f603980c314d1003e0158023010602fc01f85ad0d721adc451889311c6003c2a789a5007900fe2d586b9114600fc04280150056))) (q (ReplayFast.packedGroup 6 0x441e400992ba2394035400580021c5a001c8490003001400180010012018c3e3852510050016000800315c620da000c009001e003400a80370036000c28e80b901de001400082b1011604b409a856f00220262000c00500021e6400d800d001e038c02885ad0a9e1ae407a857f0cda0c8200dc00f00360032007c0010242000a000c001001a133c001851d00621c3400480b50ada01ec0078005016200e407080ef0e42022a000c01d001203fc0008479003e105416a8024803f11e40068003004606f2000c02f0002001401780b3001200340258201009e00dc01d84d7003e10340168049016e194c1bb85450e86150c1a9809a8003002401b80050076017401e80b10001009600180050f4e147c3cf401d804a003200cc053019615bc05d400d801a000c0048063014d00365708003801a000c00280730b5e1adc4718813000a1ebc519892c8007000c00c801b8012018c01b80050076149c1e180ef00ca014c12080d3007e13fc06c8453087d006641f800d801a000c004800500c61e62006c00d003600142d586c111761bb400e88470d6e238c00c808c803b003400285ab0d8222ec37686b711c622dc035808c801b003400185ab0d7200a400e8815099e149c202882e80530034001852701de0074004803b005600dc00d80050b561b0445d86ed0d6e238c44986bf0baa1ae4451866d005220a43d287bd10122c044cc80ed0d460a4c4f7844d02020f140b283790c1e16dc0c681ab020e075c05e8515058e034c4ca80cc8053000c29384cf000a16ac35b88e310ba224c125849f0cc2232c3d089a3123e234c4a689aa803b003405f80028037000c0068009002b00ec01584cf02d6149c2b1857b0352050c16185470a2a24f41a781d2801f00c429680e7087215bc029807a801b16ac006882704962102006c003001216ac406800d10821adc4718005094e03c2006c3b50b4e03e406f80cb006a1102001c003001a204c41b80c10ad500360018005001e0034012807f0f8e2114001884d106e00143d7899d0d6e224c4cc88e310ba1c6c4168a330502247c00b823b11a5003e001883e801b001400187af109a003403985ab00ae1ada006c00900b60ed40578037005200b423384650275001e1da803b006e00bc06b80810142123406e8089086e0e7c05283d48007000c00d80030b521ae4336800d001d000e003801d004a040c00482e50b52075435c88b71182228c21083fb029e005400e80050b521ae445183fb08e61adc44988c1076a000c18e845300ee05f41aa84951425000e0048007004a00142d486b911460fec08188c1006e00ec06a845f007e02f400180590f4e10943df4003800a1eac0768002802b269423d801500ea20a40138094804b002401b8005007614ac04082790082024c1a5805505e500760048037000e135c2bd8767003a1594329809f00a601a4198899e803b1d9c0228185069601a40298024800f007400380050f3220c42d786b911821c3c45189890206001c00482e507fe075404e8a9f029e0252014c3b5007600dc2d380f9018e117c079401d8052003400e405791c603a200ec009003a0ac400f8037005a012424a831d11f62102006c5a9001a22dc37f8085102900a6002800700121e6401d8adf0d6e238c2d3872b019e15f401483ff0a9e061403e806d00d20cc402b40298b4e00a423b808c819f00dc066832d03bd02360028245094e20ba014c00900761cac01b8005076a007c00e802d01b608c200ac7c900d61ef2003c007001203fc01489890206002417285a903aa1ae446088a30e1e0fec2448487002900a6004800701fe16a435b889311c600a4006c5a90d72228c23c800d0b6900a60048005005e00dc059801f005a012424a80ce802b025404e8830801b102423c800905ca16a445389710d7208e401483bd0029001e017808d000e2624004803b001a20c2050c0a100d1023608180078012023406b800700d2169c072405582a2015202dc3b5001200ec02d8080806b1234233807b006a019207cc03b076a1692079c4df024500060d2800081cf071c00040c7818e0002022c04500010226044800081cb0b8400040e1918a000206fc155000103760a9800081b712cc000406980d20002033c067046d035e219800081ab171400040d384c60002068c5cb0001001e0038000819b0504000407980f20002065c213000101f603e800081930a3c00040c38cf2000205dc457000102e60728000816f157c00040418082000205ac4eb00010206040800081430284000409f843e000202fc05f0001025e13a8000812b019c177409195620002046c257000101de03b800081171c94000408794ee000203dca4f000101c618c800080df2584000406d8dc60002031c17700010186459800080bb236c00040558bee0002029c0e10001013606f80008093216c000403f8572000201ec2b5000100ee145800080730c5c0004037861e000201ac1cf000100c60e68000805f0b74000402185be000200dc00905ca16a435c88c11146006a00ec001003e088428784df11d2159403d400580020074004800505be2afc145830f056a0ecc068836d0ada15fc41f401d8002001416f8009157e0a2c18782b5076603441b689d714ee03ec2b6857f014e01b4000800500120c3c14589d705be2afc15a83b301a20db42b6857f00c6) (q (ReplayFast.packedGroup 4 0x101c2028067112a19d4346866f002e12bc0a286e9032a106c12e40098002000c002884b000e2044415848110ae28ac492866f00cd001e000800d000e149c00c83c300e2034c42580d901de019404187c5017e00243d6845301da028c21e824f0fde055c18e8060801300040378087019209843f78379063e00ca003c00100060014415884b00161eb400480010006001400587ad01da28ac415800f05ca212c41a800d018a02ac42189e5000e1f141688801008e148c0c380110d9e1b2436986990c06239444986e50d221cdc0138109089e16ec056898f029a0592008c0010006001441a85b507c2121404a82350466081a003c041000d003e000800f0f8a20ac3f7884b00160d443d6400f80160004001800d0a5620ac425802f04f2013c02580970406114c009400b8002000c04387ef10560084026800d1096002c02f800f08ee126439786db114622f42dc83fb0a9e0bec2bd839501a1003e00080030016021c3f7884b063e20ac0078a2b11e22b2c36d82fb114616d4239811e801f0004006854f023a15ec075400b8002000c0068087011e20ac021811d13ca002c23b83d680170004001800d008604744218079008220ac4258021010e09e429587ef063e013451580a911e22b2c2c786db05f615cc1bf80c312ee024407b800a801b) (ReplayFast.packedGroup 0 0x200140018007102220ac240800d0012149c267884b1456))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457789 : (runProg 6 (evenMask 217) (s2457789,get4 s2457789 0) p2457789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h32 h43 h44 h51 h56 h58 h59 h61 h64 h91 h96 h100 h107 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457789 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4110 u100 100) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1002,(R u120 Z2040 120),Z3417⟩,⟨(R u71 Z310 71),(R u57 Z1225 57),Z2341,Z3739⟩,⟨Z532,Z1488,(R Z2588 u122 122),Z3918⟩,⟨(R u71 Z730 71),(R (R Z1794 u100 100) u107 107),(R u120 Z2838 120),Z4001⟩⟩,⟨⟨⟨Z35,(R Z4138 u126 126),Z35,Z35⟩,Z1048,(R u121 Z2109 121),Z3501⟩,⟨(R u1 Z376 1),Z1286,(R u43 Z2389 43),Z3816⟩,⟨(R Z602 u5 5),Z1549,Z2662,(R Z3938 u127 127)⟩,⟨Z814,Z1884,(R u121 Z2943 121),Z4021⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4157 u51 51) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1100 70),(R Z2168 u122 122),Z3589⟩,⟨Z431,(R (R u27 Z1344 27) u59 59),Z2488,Z3863⟩,⟨(R u6 Z641 6),(R u1 Z1647 1),(R Z2725 u61 61),Z3961⟩,⟨Z870,(R u70 Z1935 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4042 u51 51)⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1152 71),(R Z2301 u61 61),Z3656⟩,⟨Z466,Z1415,Z2541,Z3895⟩,⟨Z686,Z1707,(R Z2777 u56 56),Z3979⟩,⟨Z931,(R u7 Z1976 7),Z3372,(R Z4078 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4115 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1017,(R u57 Z2070 57),Z3443⟩,⟨(R u71 (R Z314 u69 69) 71),(R u57 (R u27 Z1232 27) 57),Z2348,Z3756⟩,⟨(R Z551 u44 44),Z1500,(R Z2593 u122 122),(R Z3924 u112 112)⟩,⟨Z746,Z1806,(R u128 (R u120 Z2890 120) 128),Z4005⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4142 u112 112),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1056 u69 69),Z2126,Z3517⟩,⟨(R u1 Z383 1),(R Z1294 u58 58),Z2396,Z3823⟩,⟨Z612,(R Z1558 u32 32),Z2677,Z3943⟩,⟨(R u65 Z830 65),Z1895,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z4026 u51 51)⟩⟩,⟨⟨⟨Z162,(R (R Z4165 u124 124) u126 126),Z162,Z162⟩,Z1110,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3602⟩,⟨Z442,Z1375,(R u57 Z2505 57),Z3873⟩,⟨(R u6 Z648 6),(R u65 Z1670 65),(R Z2748 u125 125),Z3965⟩,⟨Z882,(R u70 Z1944 70),Z3319,(R Z4047 u127 127)⟩⟩,⟨⟨(R u7 Z286 7),Z1158,(R Z2323 u125 125),Z3696⟩,⟨(R u27 Z477 27),(R Z1450 u61 61),Z2548,Z3901⟩,⟨(R u7 Z695 7),Z1718,Z2785,Z3983⟩,⟨Z951,(R u71 Z1991 71),Z3378,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4120 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1027 u5 5),(R u57 (R u43 Z2078 43) 57),Z3470⟩,⟨(R u7 (R u6 Z318 6) 7),(R u121 Z1260 121),(R (R Z2379 u112 112) u126 126),Z3762⟩,⟨Z574,(R u96 Z1509 96),Z2641,(R Z3928 u51 51)⟩,⟨(R u96 Z771 96),(R Z1823 u44 44),(R u57 Z2926 57),(R Z4011 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4147 u51 51),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1069 6),(R (R Z2143 u44 44) u58 58),Z3563⟩,⟨(R u65 Z399 65),Z1312,(R (R (R Z2429 u107 107) u112 112) u127 127),Z3835⟩,⟨Z619,(R u128 (R u96 Z1620 96) 128),Z2701,Z3947⟩,⟨Z849,(R u6 Z1912 6),(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z4031 u127 127)⟩⟩,⟨⟨(R u6 Z256 6),(R u7 Z1122 7),(R (R (R (R Z2270 u100 100) u107 107) u112 112) u124 124),Z3632⟩,⟨Z450,(R u27 Z1383 27),(R u121 Z2519 121),Z3877⟩,⟨(R u70 Z661 70),(R u65 Z1679 65),Z2758,Z3969⟩,⟨Z892,(R u70 Z1950 70),Z3331,Z4054⟩⟩,⟨⟨(R u7 Z295 7),(R u120 (R u96 Z1198 96) 120),(R Z2328 u125 125),Z3713⟩,⟨(R u43 (R u27 Z493 27) 43),(R Z1476 u125 125),(R Z2563 u58 58),Z3905⟩,⟨(R u7 Z703 7),Z1736,(R Z2804 u126 126),(R Z3991 u100 100)⟩,⟨Z976,(R u71 Z2000 71),Z3385,(R Z4088 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4133,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,(R u121 Z2096 121),Z3488⟩,⟨(R u71 (R u70 Z344 70) 71),Z1274,Z2385,Z3778⟩,⟨Z578,(R u96 Z1518 96),Z2645,(R Z3934 u124 124)⟩,⟨(R u1 Z798 1),Z1869,(R u121 Z2936 121),Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4152 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1077 6),Z2161,Z3572⟩,⟨(R u65 Z411 65),(R Z1320 u122 122),(R (R Z2458 u44 44) u64 64),Z3859⟩,⟨(R Z628 u69 69),(R u128 (R u96 Z1631 96) 128),Z2712,(R Z3955 u100 100)⟩,⟨Z860,(R u6 Z1921 6),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4037⟩⟩,⟨⟨(R u70 Z271 70),(R u7 Z1129 7),Z2283,Z3642⟩,⟨Z457,Z1391,(R u121 Z2528 121),Z3881⟩,⟨(R u70 Z676 70),Z1696,Z2762,(R Z3975 u126 126)⟩,⟨(R u27 Z900 27),(R u7 Z1965 7),Z3339,Z4058⟩⟩,⟨⟨(R u71 Z302 71),(R u120 (R u96 Z1207 96) 120),Z2335,Z3722⟩,⟨(R (R Z526 u91 91) u107 107),(R Z1480 u125 125),Z2573,Z3911⟩,⟨(R u71 Z723 71),Z1746,(R (R Z2829 u51 51) u56 56),Z3997⟩,⟨Z998,Z2011,Z3410,(R (R Z4105 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4111 u100 100) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1003,(R (R Z2059 u100 100) u112 112),Z3434⟩,⟨(R u71 Z311 71),(R u57 Z1226 57),Z2343,Z3742⟩,⟨Z533,Z1490,(R Z2589 u122 122),Z3921⟩,⟨(R u71 Z732 71),Z1800,(R u120 Z2839 120),Z4002⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4139 u127 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1051 u69 69),Z2117,Z3509⟩,⟨(R u1 Z377 1),(R Z1291 u58 58),Z2390,Z3817⟩,⟨Z607,Z1550,Z2663,Z3940⟩,⟨(R u65 Z821 65),Z1886,(R u121 Z2944 121),Z4023⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4159 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1102 70),(R Z2169 u122 122),Z3591⟩,⟨Z433,(R (R u27 Z1345 27) u59 59),(R u57 Z2493 57),Z3864⟩,⟨(R u6 Z642 6),(R u1 Z1649 1),(R Z2726 u61 61),Z3962⟩,⟨Z873,(R u70 Z1938 70),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4043⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1153 71),(R Z2302 u61 61),Z3670⟩,⟨Z468,(R u96 Z1418 96),Z2542,Z3896⟩,⟨(R u7 Z688 7),Z1710,(R u120 Z2780 120),Z3980⟩,⟨Z937,(R u7 Z1977 7),Z3373,Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4116,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1019,(R u57 Z2072 57),Z3445⟩,⟨Z315,(R u121 Z1249 121),Z2351,Z3758⟩,⟨(R Z552 u44 44),(R Z1502 u32 32),Z2625,Z3925⟩,⟨(R Z760 u32 32),Z1811,(R u128 (R u120 Z2896 120) 128),Z4006⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4144 u112 112) u124 124),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1057,(R (R Z2138 u44 44) u58 58),Z3524⟩,⟨(R u1 Z386 1),(R Z1295 u58 58),Z2398,Z3824⟩,⟨Z613,(R u96 Z1562 96),(R u120 Z2680 120),Z3944⟩,⟨(R u65 Z832 65),(R Z1900 u69 69),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4027⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4166 u124 124) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1116 7),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3610⟩,⟨Z443,(R u27 Z1377 27),(R u57 Z2506 57),Z3874⟩,⟨(R u6 Z650 6),(R u65 Z1673 65),(R Z2751 u125 125),Z3966⟩,⟨Z884,(R u70 Z1946 70),Z3320,Z4049⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1187 u32 32) u56 56),(R Z2325 u125 125),Z3707⟩,⟨(R u27 Z480 27),(R Z1451 u61 61),Z2551,Z3902⟩,⟨(R u7 Z697 7),Z1724,Z2786,Z3984⟩,⟨Z954,(R u71 Z1993 71),Z3380,(R Z4084 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4121 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R u57 (R u43 Z2080 43) 57),Z3472⟩,⟨(R u7 (R u6 Z319 6) 7),(R u121 Z1261 121),(R (R Z2381 u112 112) u126 126),Z3763⟩,⟨Z575,(R u96 Z1510 96),Z2642,Z3929⟩,⟨(R u96 Z777 96),(R Z1824 u44 44),(R u57 Z2927 57),(R Z4012 u126 126)⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,(R u6 Z1071 6),Z2148,Z3564⟩,⟨(R u65 Z403 65),(R Z1317 u122 122),(R (R (R Z2431 u107 107) u112 112) u127 127),Z3837⟩,⟨Z622,(R u128 (R u96 Z1622 96) 128),Z2704,Z3948⟩,⟨Z854,(R u6 Z1915 6),Z3178,Z4032⟩⟩,⟨⟨(R u6 Z257 6),(R u7 Z1124 7),(R (R (R (R Z2274 u100 100) u107 107) u112 112) u124 124),Z3633⟩,⟨Z451,(R u27 Z1384 27),(R u121 Z2522 121),Z3878⟩,⟨(R u70 Z664 70),Z1687,Z2759,Z3970⟩,⟨Z894,(R u70 Z1951 70),Z3333,(R Z4055 u112 112)⟩⟩,⟨⟨(R u7 Z296 7),(R u96 Z1200 96),Z2329,Z3716⟩,⟨Z501,(R Z1477 u125 125),(R Z2565 u58 58),Z3906⟩,⟨(R u7 Z704 7),(R Z1741 u100 100),Z2806,(R Z3992 u100 100)⟩,⟨Z977,(R u71 Z2002 71),Z3386,(R Z4089 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4134 u51 51),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u121 Z2098 121),Z3489⟩,⟨(R u71 (R u70 Z345 70) 71),Z1275,Z2386,Z3783⟩,⟨Z579,(R u96 Z1519 96),Z2646,(R Z3935 u126 126)⟩,⟨(R u1 Z802 1),(R Z1874 u5 5),(R u121 Z2937 121),Z4016⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4153 u51 51),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1089 70),(R Z2164 u122 122),Z3574⟩,⟨Z417,(R Z1321 u122 122),(R Z2459 u64 64),Z3860⟩,⟨(R Z631 u69 69),(R u96 Z1634 96),Z2713,(R Z3956 u100 100)⟩,⟨Z863,(R u6 Z1923 6),(R (R Z3183 u58 58) u61 61),Z4039⟩⟩,⟨⟨(R u70 Z272 70),(R u7 Z1130 7),(R Z2297 u61 61),Z3651⟩,⟨Z459,Z1395,(R u121 Z2529 121),Z3882⟩,⟨(R u70 Z677 70),Z1698,Z2770,(R Z3976 u126 126)⟩,⟨(R u27 Z909 27),(R u7 Z1967 7),Z3341,(R Z4060 u124 124)⟩⟩,⟨⟨(R u71 Z303 71),Z1216,Z2337,Z3733⟩,⟨Z527,Z1481,Z2577,Z3912⟩,⟨(R u71 Z726 71),(R u43 Z1748 43),(R u120 Z2833 120),Z3998⟩,⟨Z999,Z2016,Z3412,(R Z4106 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4112 u100 100) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1004,Z2064,Z3437⟩,⟨(R u71 Z312 71),(R u57 (R u27 Z1229 27) 57),Z2345,Z3746⟩,⟨Z538,Z1491,(R Z2591 u122 122),Z3922⟩,⟨Z735,Z1802,Z2844,(R Z4003 u51 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4140 u112 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1053 u69 69),Z2122,Z3512⟩,⟨(R u1 Z379 1),(R Z1292 u58 58),Z2392,Z3818⟩,⟨Z609,(R u27 Z1552 27),Z2667,Z3941⟩,⟨(R u65 Z824 65),Z1890,(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z4024 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4160 u126 126),Z141,Z141⟩,(R u70 Z1103 70),(R u43 Z2183 43),Z3593⟩,⟨Z437,(R (R u27 Z1346 27) u59 59),(R u57 Z2496 57),Z3866⟩,⟨(R u6 Z644 6),(R u1 Z1655 1),Z2736,(R Z3963 u112 112)⟩,⟨Z875,(R u70 Z1940 70),Z3317,(R Z4045 u124 124)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u71 Z1155 71),Z2304,Z3689⟩,⟨Z469,Z1428,Z2545,Z3897⟩,⟨(R u7 Z691 7),Z1715,(R u120 Z2782 120),Z3981⟩,⟨(R Z945 u91 91),(R u7 Z1978 7),Z3375,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4117 u51 51),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1022,(R u57 Z2074 57),Z3446⟩,⟨(R u7 (R u6 Z316 6) 7),(R u121 Z1251 121),Z2360,Z3759⟩,⟨(R Z553 u44 44),(R Z1505 u32 32),Z2638,Z3926⟩,⟨(R Z763 u32 32),(R Z1820 u44 44),(R u128 (R u120 Z2900 120) 128),(R Z4009 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4145 u112 112) u126 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1063 6),(R (R Z2140 u44 44) u58 58),Z3546⟩,⟨Z391,Z1303,(R u43 Z2399 43),Z3830⟩,⟨Z616,(R u96 Z1563 96),(R u120 Z2686 120),Z3945⟩,⟨Z845,(R Z1901 u69 69),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z4029 u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4167 u126 126) u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1118 7),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3613⟩,⟨Z446,(R u27 Z1378 27),(R Z2511 u51 51),Z3875⟩,⟨(R u6 Z651 6),(R u65 Z1675 65),(R Z2752 u125 125),(R Z3967 u51 51)⟩,⟨Z886,(R u70 Z1947 70),Z3321,(R Z4051 u100 100)⟩⟩,⟨⟨(R u7 Z292 7),(R u96 Z1194 96),(R Z2326 u125 125),Z3708⟩,⟨(R u43 (R u27 Z484 27) 43),(R Z1453 u61 61),Z2554,Z3903⟩,⟨(R u7 Z700 7),Z1725,(R u120 Z2791 120),Z3987⟩,⟨Z973,(R u71 Z1997 71),Z3382,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4122 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1035,(R u57 Z2081 57),Z3477⟩,⟨(R u71 (R u70 Z342 70) 71),(R Z1263 u91 91),Z2382,Z3771⟩,⟨Z576,Z1512,Z2643,Z3930⟩,⟨(R Z787 u112 112),(R Z1825 u44 44),(R u57 Z2928 57),(R Z4013 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4150 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1074 6),Z2154,Z3566⟩,⟨(R u65 Z405 65),(R Z1318 u122 122),(R (R (R Z2433 u107 107) u112 112) u127 127),Z3854⟩,⟨Z625,(R u128 (R u96 Z1628 96) 128),Z2706,Z3951⟩,⟨Z856,(R u6 Z1918 6),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4034⟩⟩,⟨⟨(R u6 Z262 6),(R u7 Z1126 7),Z2276,Z3635⟩,⟨Z453,(R u27 Z1385 27),(R u121 Z2523 121),Z3879⟩,⟨(R u70 Z667 70),Z1693,Z2760,(R Z3973 u124 124)⟩,⟨Z896,Z1952,Z3335,Z4056⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z1202 120),Z2330,Z3718⟩,⟨(R (R Z524 u91 91) u107 107),(R Z1478 u125 125),(R Z2566 u58 58),Z3907⟩,⟨(R u7 Z706 7),(R Z1742 u100 100),Z2820,Z3993⟩,⟨Z980,(R u71 Z2003 71),Z3388,(R Z4102 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4135,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,(R u121 Z2100 121),Z3491⟩,⟨(R u1 Z370 1),Z1280,(R u43 Z2387 43),Z3803⟩,⟨Z580,Z1534,Z2647,(R Z3936 u126 126)⟩,⟨(R u1 Z804 1),Z1881,(R u121 Z2938 121),Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4155 u51 51) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1091 70),(R Z2166 u122 122),Z3575⟩,⟨Z421,(R u27 Z1328 27),(R (R Z2460 u44 44) u64 64),Z3861⟩,⟨Z633,Z1640,(R Z2721 u61 61),Z3957⟩,⟨Z866,(R u6 Z1924 6),Z3231,(R Z4040 u112 112)⟩⟩,⟨⟨(R u70 Z273 70),(R u71 Z1148 71),(R Z2299 u61 61),Z3652⟩,⟨Z460,(R u96 Z1412 96),(R u121 Z2531 121),Z3883⟩,⟨(R u70 Z679 70),Z1704,Z2771,(R Z3977 u127 127)⟩,⟨(R Z921 u51 51),(R u7 Z1968 7),Z3351,(R Z4061 u126 126)⟩⟩,⟨⟨(R u71 Z308 71),(R u57 (R u27 Z1220 27) 57),Z2339,Z3735⟩,⟨Z528,Z1486,Z2583,(R Z3916 u100 100)⟩,⟨(R u71 Z727 71),(R u43 Z1751 43),(R u120 Z2835 120),(R Z3999 u112 112)⟩,⟨Z1000,Z2022,Z3413,(R (R Z4107 u51 51) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4114,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1013,(R u57 (R u43 Z2067 43) 57),Z3441⟩,⟨(R u71 Z313 71),(R u57 (R u27 Z1231 27) 57),Z2346,Z3749⟩,⟨(R Z550 u44 44),Z1499,(R Z2592 u122 122),(R Z3923 u112 112)⟩,⟨Z739,Z1805,Z2845,(R Z4004 u51 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z4141 u51 51) u112 112),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1055 u69 69),Z2124,Z3515⟩,⟨(R u1 Z382 1),(R Z1293 u58 58),(R u43 Z2394 43),Z3820⟩,⟨Z610,(R u27 Z1553 27),(R u120 Z2674 120),Z3942⟩,⟨(R u65 Z828 65),Z1892,(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127),Z4025⟩⟩,⟨⟨⟨Z161,(R Z4161 u127 127),Z161,Z161⟩,Z1105,(R u43 Z2185 43),Z3596⟩,⟨Z440,(R (R u27 Z1348 27) u59 59),(R u57 Z2497 57),Z3868⟩,⟨(R u6 Z647 6),(R u1 Z1656 1),(R Z2747 u125 125),(R Z3964 u112 112)⟩,⟨Z880,(R u70 Z1941 70),Z3318,(R Z4046 u126 126)⟩⟩,⟨⟨(R u7 Z285 7),(R u71 Z1156 71),Z2311,Z3690⟩,⟨Z474,Z1434,Z2547,Z3900⟩,⟨(R u7 Z694 7),Z1716,(R u120 Z2783 120),Z3982⟩,⟨(R Z950 u91 91),(R u71 Z1988 71),Z3376,(R Z4082 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4118,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1025 u5 5),(R u57 (R u43 Z2076 43) 57),Z3469⟩,⟨(R u7 (R u6 Z317 6) 7),(R u121 Z1252 121),Z2362,Z3760⟩,⟨Z564,(R u96 Z1508 96),Z2639,(R Z3927 u51 51)⟩,⟨(R u96 Z768 96),(R Z1821 u44 44),(R u120 Z2908 120),(R Z4010 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4146 u112 112) u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1067 6),(R (R Z2141 u44 44) u58 58),Z3550⟩,⟨(R u65 Z396 65),Z1307,(R u43 Z2401 43),Z3833⟩,⟨Z618,(R (R Z1586 u91 91) u127 127),Z2700,Z3946⟩,⟨Z847,(R u6 Z1909 6),(R (R (R Z3076 u44 44) u58 58) u59 59),(R Z4030 u126 126)⟩⟩,⟨⟨(R u6 Z255 6),(R u7 Z1120 7),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3620⟩,⟨Z448,(R u27 Z1379 27),(R u121 Z2516 121),Z3876⟩,⟨(R u6 Z653 6),(R u65 Z1676 65),Z2753,(R Z3968 u51 51)⟩,⟨Z889,(R u70 Z1949 70),Z3328,Z4052⟩⟩,⟨⟨(R u7 Z293 7),(R u120 Z1196 120),(R Z2327 u125 125),Z3710⟩,⟨(R u43 (R u27 Z490 27) 43),(R Z1454 u61 61),(R Z2562 u58 58),Z3904⟩,⟨(R u7 Z701 7),Z1727,(R u120 Z2792 120),Z3988⟩,⟨Z975,(R u71 Z1999 71),Z3384,(R Z4087 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4132 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,(R u57 Z2083 57),Z3481⟩,⟨(R u71 (R u70 Z343 70) 71),Z1269,(R u43 Z2383 43),Z3776⟩,⟨Z577,Z1513,Z2644,(R Z3933 u124 124)⟩,⟨(R u1 Z795 1),Z1852,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4014 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4151 u126 126),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1076 6),Z2158,Z3570⟩,⟨(R u65 Z409 65),(R Z1319 u122 122),(R (R Z2456 u44 44) u64 64),Z3858⟩,⟨(R Z627 u69 69),(R u128 (R u96 Z1629 96) 128),Z2707,Z3952⟩,⟨Z858,(R u6 Z1920 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4036 u100 100)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u7 Z1127 7),Z2280,Z3641⟩,⟨Z454,Z1390,(R u121 Z2525 121),Z3880⟩,⟨(R u70 Z668 70),Z1695,Z2761,(R Z3974 u124 124)⟩,⟨Z898,Z1958,Z3337,(R Z4057 u51 51)⟩⟩,⟨⟨(R u71 Z301 71),(R u120 (R u96 Z1204 96) 120),Z2332,Z3719⟩,⟨(R (R Z525 u91 91) u107 107),(R Z1479 u125 125),(R Z2567 u58 58),Z3908⟩,⟨(R u71 Z714 71),(R Z1745 u100 100),Z2821,Z3994⟩,⟨Z981,(R u71 Z2004 71),Z3390,(R Z4104 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4137 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1045,(R u121 Z2107 121),Z3500⟩,⟨(R u1 Z373 1),Z1281,(R u43 Z2388 43),Z3806⟩,⟨(R Z601 u5 5),(R u27 Z1547 27),Z2661,(R Z3937 u127 127)⟩,⟨(R u1 Z811 1),Z1883,(R u121 Z2942 121),(R Z4020 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4156 u51 51) u126 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1093 70),(R Z2167 u122 122),Z3578⟩,⟨Z424,(R u27 Z1334 27),(R (R Z2461 u44 44) u64 64),Z3862⟩,⟨(R u6 Z638 6),(R u1 Z1644 1),(R Z2722 u61 61),Z3958⟩,⟨Z868,(R u6 Z1925 6),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4041⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1150 71),(R Z2300 u61 61),Z3654⟩,⟨Z463,(R u96 Z1413 96),(R u121 Z2532 121),Z3885⟩,⟨Z682,Z1705,(R Z2776 u56 56),(R Z3978 u127 127)⟩,⟨Z928,(R u7 Z1974 7),Z3353,(R Z4062 u127 127)⟩⟩,⟨⟨(R u71 Z309 71),(R u57 Z1223 57),Z2340,Z3737⟩,⟨Z529,Z1487,Z2586,Z3917⟩,⟨(R u71 Z729 71),(R Z1769 u51 51),(R u120 Z2836 120),(R Z4000 u112 112)⟩,⟨Z1001,(R Z2034 u56 56),Z3415,(R Z4108 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457789 ok2457789)
