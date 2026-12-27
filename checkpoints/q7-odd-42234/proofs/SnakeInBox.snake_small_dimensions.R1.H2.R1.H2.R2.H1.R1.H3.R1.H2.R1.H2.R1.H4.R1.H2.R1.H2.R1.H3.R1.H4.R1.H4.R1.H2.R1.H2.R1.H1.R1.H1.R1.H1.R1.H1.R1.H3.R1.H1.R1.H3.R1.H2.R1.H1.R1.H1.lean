import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2440986 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 12148170899) (lf 8523604055) (lf 3227925)) (node (lf 963857191877664914) (lf 68723570810909) (lf 131407143526599) (lf 3318163)) (node (lf 10805805208) (lf 1663051) (lf 17114734831) (lf 98967321215016)) (node (lf 1342097980676988962) (lf 102157552558725185994768402) (lf 1711436586065690684) (lf 139654620758136))) (node (node (lf 1695903) (lf 828761849185206420) (lf 1144036915530023070) (lf 3162411)) (node (lf 6107127827) (lf 139650795946142) (lf 136905372803241) (lf 3285391)) (node (lf 29139809902627) (lf 7315497029) (lf 62129856716849) (lf 126455917625396)) (node (lf 11879686309) (lf 1540282755446358086) (lf 1720444884832075838) (lf 11879686309))) (node (node (lf 1220629) (lf 31339638497305) (lf 15369789635) (lf 3440955)) (node (lf 14832378013) (lf 15235326147) (lf 1941613) (lf 3449251)) (node (lf 125906229502117) (lf 5302214727) (lf 1007715) (lf 125358553464916)) (node (lf 11879702699) (lf 136354006220952) (lf 141304291852528) (lf 11879702699))) (node (node (lf 810733705035423890) (lf 4228276251) (lf 130307766132901) (lf 3244363)) (node (lf 14966595743) (lf 1026937276964839618) (lf 16980484269) (lf 3441023)) (node (lf 15503515811) (lf 5436465229) (lf 141303956185273) (lf 136354072559706)) (node (lf 7583703081) (lf 121510733455517) (lf 3547567) (lf 7583703081)))) (node (node (node (lf 13020446866) (lf 29140480991253) (lf 69825364451415) (lf 3211543)) (node (lf 119307280507017) (lf 138551150149804) (lf 1071984270166999206) (lf 3490145)) (node (lf 2886000675) (lf 120410282221763) (lf 140203907735759) (lf 119858042454056)) (node (lf 95669055742114) (lf 186922681647124) (lf 141304224653501) (lf 95669055742114))) (node (node (lf 1543675923) (lf 12819259543) (lf 23623090208) (lf 3309867)) (node (lf 86871888846994) (lf 1441184869865881632) (lf 1117020816129425576) (lf 3457393)) (node (lf 55528357437477) (lf 14832738507) (lf 1657386792661942320) (lf 139650057355316)) (node (lf 15906218149) (lf 122610110881943) (lf 141304358756543) (lf 15906218149))) (node (node (lf 46732801155093) (lf 8120639529) (lf 15504007331) (lf 3408193)) (node (lf 8117414157133615939732) (lf 1017924579749298371) (lf 68727060930637) (lf 3187075)) (node (lf 1026919682631049378) (lf 7449862223) (lf 811059) (lf 138552693194836)) (node (lf 11745452199) (lf 12765696389844703002698) (lf 3195139) (lf 11745452199))) (node (node (lf 1237015) (lf 11585104750432842235930) (lf 1062977070778040484) (lf 3375445)) (node (lf 12819095703) (lf 56630687883331) (lf 139104127590605) (lf 92369177608216)) (node (lf 10920724719606218145828) (lf 131955422773452) (lf 140754200363192) (lf 131956697071716)) (node (lf 132503030833321) (lf 139103053717661) (lf 3244301) (lf 132503030833321)))) (node (node (node (lf 147339658756124) (lf 11363464594523139899412) (lf 122610245099679) (lf 3195163)) (node (lf 7969714099905612644488) (lf 516143) (lf 136904835916005) (lf 3391845)) (node (lf 11476967587) (lf 14698537163) (lf 16040911023) (lf 136350717116456)) (node (lf 7315267629) (lf 119311307415701) (lf 140754468831420) (lf 7315267629))) (node (node (lf 3422773267) (lf 104465954128022) (lf 6913040483) (lf 3375413)) (node (lf 1286173) (lf 6644342851) (lf 15906660555) (lf 3424627)) (node (lf 99517145063587) (lf 15906513101) (lf 141303419314385) (lf 1867876)) (node (lf 3288719403) (lf 118761685827734) (lf 140754602934462) (lf 3288719403))) (node (node (lf 99516071190675) (lf 16711622837) (lf 55531981545509) (lf 3490115)) (node (lf 4228128799) (lf 55531042086981) (lf 16175177957) (lf 3416479)) (node (lf 56628003266595) (lf 16040730831) (lf 1851570) (lf 126458199326806)) (node (lf 16040452263) (lf 122610379350219) (lf 3285391) (lf 16040452263))) (node (node (lf 10268893331) (lf 499757) (lf 1892455) (lf 3539285)) (node (lf 1318945) (lf 118211393151171) (lf 69826572574823) (lf 117657945423896)) (node (lf 101716705222821) (lf 6107603027) (lf 8389615707) (lf 131956831289446)) (node (lf 1466419) (lf 1135028616763637916) (lf 3211535) (lf 1466419)))) (node (node (node (lf 13691617436) (lf 103916265447573) (lf 140202699579551) (lf 3178789)) (node (lf 7969822190145161560200) (lf 8523341871) (lf 136904835915945) (lf 3408231)) (node (lf 12013887651) (lf 5436448843) (lf 140203773452463) (lf 116560312827956)) (node (lf 11879686315) (lf 118761551593620) (lf 69827243663455) (lf 11879686315))) (node (node (lf 12013707411) (lf 1515577) (lf 6913024035) (lf 3506485)) (node (lf 12684861595) (lf 6644392003) (lf 130857723248810) (lf 3252619)) (node (lf 125906229436579) (lf 8707854109071898132676) (lf 8892402629997261095088) (lf 2064508)) (node (lf 4228243499) (lf 136903762043033) (lf 141304358969585) (lf 4228243499))) (node (node (lf 99516339658901) (lf 101716973658265) (lf 130307766132963) (lf 3211591)) (node (lf 6375858207) (lf 125908377247941) (lf 16980484325) (lf 3539325)) (node (lf 127005338443943) (lf 14966972615) (lf 25233924152) (lf 139652339056726)) (node (lf 3288719401) (lf 120960977551514) (lf 3416479) (lf 3288719401))) (node (node (lf 14429659287) (lf 4094074909) (lf 1612349146650951718) (lf 3490135)) (node (lf 270365) (lf 117661570228418) (lf 69826572574767) (lf 131951596797976)) (node (lf 8560118005452542083208) (lf 5839151171) (lf 1007707) (lf 136355548954736)) (node (lf 417827) (lf 6376087631) (lf 3326223) (lf 417827))))) (node (node (node (node (lf 1335443) (lf 1466531) (lf 6376054815) (lf 3277077)) (node (lf 1253401) (lf 139100905971885) (lf 131407143526567) (lf 3375457)) (node (lf 2617548835) (lf 43435877294147) (lf 16175194319) (lf 1376296)) (node (lf 11745468587) (lf 1744981) (lf 208915598884924) (lf 139654889193596))) (node (node (lf 1695919) (lf 846776247694688404) (lf 1144036915261587614) (lf 3195179)) (node (lf 10404368998033204142098) (lf 1441185969646010416) (lf 1117024664621465828) (lf 3309935)) (node (lf 55528088969251) (lf 12249124497688531386436) (lf 62129722499121) (lf 131953475846196)) (node (lf 12685025453) (lf 1540282755446358038) (lf 1720444884831944766) (lf 12685025453))) (node (node (lf 29138736029715) (lf 66524279119913) (lf 15369789603) (lf 3522875)) (node (lf 12684861589) (lf 13624729795) (lf 68727060930661) (lf 3473785)) (node (lf 810742502202319010) (lf 7449731147) (lf 1007699) (lf 126458065109076)) (node (lf 11879702695) (lf 136354006204568) (lf 141304157634800) (lf 11879702695))) (node (node (lf 954848893111279762) (lf 11584834534455200006170) (lf 128108474179749) (lf 3342667)) (node (lf 10671579287) (lf 125358554316997) (lf 139104396091621) (lf 3473791)) (node (lf 15503581351) (lf 7583965263) (lf 141303956054201) (lf 138553095848026)) (node (lf 11216124826914795126824) (lf 139103053766861) (lf 3383707) (lf 11216124826914795126824)))) (node (node (node (lf 1245321) (lf 11363464596172608782372) (lf 52232909938719) (lf 3277079)) (node (lf 119307280490633) (lf 138551150149788) (lf 1044962122311188646) (lf 3514795)) (node (lf 3422871587) (lf 14698520779) (lf 140203907735727) (lf 125355600674856)) (node (lf 1417261) (lf 1531270608053633044) (lf 141304224522429) (lf 1417261))) (node (node (lf 1812111379) (lf 12013854871) (lf 193520355377184) (lf 3244337)) (node (lf 119857371906203) (lf 4765294659) (lf 1117024664621465768) (lf 3482023)) (node (lf 55528894308389) (lf 15906480331) (lf 141303419363565) (lf 1736788)) (node (lf 15906349229) (lf 122609976533143) (lf 140203773386943) (lf 15906349229))) (node (node (lf 46732801187861) (lf 8120639513) (lf 1859779) (lf 3440961)) (node (lf 1302559) (lf 1613893) (lf 68727060930605) (lf 3219847)) (node (lf 1368103) (lf 14027448523) (lf 679987) (lf 139652204838996)) (node (lf 12819226795) (lf 12765570287405265141786) (lf 3219847) (lf 12819226795))) (node (node (lf 47830433718291) (lf 11585104751532353863706) (lf 1044961022799544484) (lf 3391829)) (node (lf 14966579351) (lf 56630687948871) (lf 139104127590573) (lf 98966247473176)) (node (lf 92919941079177) (lf 16107839694) (lf 140754200232120) (lf 136354743648356)) (node (lf 97318457409704) (lf 1135028616763703500) (lf 3260685) (lf 97318457409704)))) (node (node (node (lf 1417373) (lf 101716973740197) (lf 140202699612367) (lf 3244315)) (node (lf 7969822190145161576596) (lf 516127) (lf 128108608659625) (lf 3424613)) (node (lf 12013838499) (lf 14698504387) (lf 17114718415) (lf 138549740404776)) (node (lf 4094009381) (lf 121510330671253) (lf 140754468700348) (lf 4094009381))) (node (node (lf 82814444134824463330082835) (lf 101167016493206) (lf 6778806339) (lf 3391797)) (node (lf 2214830107) (lf 5033746499) (lf 16040878283) (lf 3473779)) (node (lf 125905424130211) (lf 14832738501) (lf 141303419117745) (lf 1884262)) (node (lf 3288719399) (lf 122060220711062) (lf 140203706269886) (lf 3288719399))) (node (node (lf 117108257235091) (lf 12416524441) (lf 1603340847750594628) (lf 3178821)) (node (lf 2080595991) (lf 1459221259950268482) (lf 16980517101) (lf 3441021)) (node (lf 1324083581899038754) (lf 13893198023) (lf 2039929) (lf 131955757547606)) (node (lf 16040583343) (lf 122060556427466) (lf 3293443) (lf 16040583343))) (node (node (lf 118207768879251) (lf 499741) (lf 1612349146651181126) (lf 3359063)) (node (lf 2214846489) (lf 127007486173379) (lf 62129856897103) (lf 119856968712216)) (node (lf 128104447385737) (lf 5704933443) (lf 1024123) (lf 136354877866086)) (node (lf 434227) (lf 1135028616360984732) (lf 3244303) (lf 434227)))) (node (node (node (lf 647215) (lf 103915996881045) (lf 1144036915530088654) (lf 3227941)) (node (lf 1269787) (lf 8523341855) (lf 136905372803301) (lf 3424615)) (node (lf 15235113123) (lf 5167996997) (lf 9372026984762097385646) (lf 117659824472116)) (node (lf 11611234469) (lf 120960574849172) (lf 69827243663423) (lf 11611234469))) (node (node (lf 10403111059) (lf 3825639465) (lf 13060754226330580041762) (lf 3522869)) (node (lf 14832345243) (lf 97322144410151951708749891) (lf 130857723052202) (lf 3375481)) (node (lf 99517413531813) (lf 1695823) (lf 9445818464107209818288) (lf 2080894)) (node (lf 7449468971) (lf 136903762026649) (lf 141304224751857) (lf 7449468971))) (node (node (lf 117108525703317) (lf 136901614280873) (lf 128108474425541) (lf 3342663)) (node (lf 86441664369572614550798358) (lf 116561924366530) (lf 15906676941) (lf 3359103)) (node (lf 15503532199) (lf 16040714439) (lf 25233924152) (lf 125358956118106)) (node (lf 7583703087) (lf 122060489179290) (lf 3449251) (lf 7583703087))) (node (node (lf 10671546515) (lf 8389107765) (lf 128108608643239) (lf 3359067)) (node (lf 270361) (lf 126457663250626) (lf 69826438291503) (lf 136349643374616)) (node (lf 8560118009301034123400) (lf 5839151123) (lf 2072701) (lf 138554572243056)) (node (lf 417811) (lf 8523604059) (lf 3490067) (lf 417811))))) (node (node (node (node (lf 1597587) (lf 1466515) (lf 8523604047) (lf 3293461)) (node (lf 18143619768341) (lf 139100905971869) (lf 131407143297191) (lf 3408225)) (node (lf 2885984291) (lf 1486230763086635074) (lf 16175194287) (lf 116559507521576)) (node (lf 11611234467) (lf 46734814781461) (lf 208915598770236) (lf 11611234467))) (node (node (lf 13825851550) (lf 846777897163456660) (lf 6376005665) (lf 3244331)) (node (lf 120407060603027) (lf 1441185969646010400) (lf 9150666052579048063144) (lf 3375473)) (node (lf 55528894275619) (lf 14027432139) (lf 1657386792662171728) (lf 136351522422836)) (node (lf 15906250925) (lf 1540278906820018198) (lf 141304358887647) (lf 15906250925))) (node (node (lf 46732801122323) (lf 66524279119897) (lf 1892579) (lf 3350935)) (node (lf 14832345237) (lf 15235342531) (lf 62129722662989) (lf 3506553)) (node (lf 1026915284316102818) (lf 6375989319) (lf 1007667) (lf 131955623329876)) (node (lf 12819243183) (lf 1794139) (lf 3162371) (lf 12819243183))) (node (node (lf 954862087250813074) (lf 11585104751533025017898) (lf 130307497435301) (lf 3391821)) (node (lf 12819095707) (lf 1630279) (lf 139104396091597) (lf 3506559)) (node (lf 1035923583082487970) (lf 7583965261) (lf 136904835801273) (lf 139652607492186)) (node (lf 97318524526761) (lf 139103053766813) (lf 3178765) (lf 97318524526761)))) (node (node (node (lf 1376393) (lf 11363464596172608782356) (lf 122610245099727) (lf 3326231)) (node (lf 119309428007061) (lf 138551150084252) (lf 1071983720075411622) (lf 3539297)) (node (lf 6644129827) (lf 120410416439491) (lf 17114718439) (lf 126455112319016)) (node (lf 3020251173) (lf 186922681532436) (lf 139104127525053) (lf 3020251173))) (node (node (lf 5570207763) (lf 12819161239) (lf 23622975520) (lf 3260721)) (node (lf 119857237680274) (lf 5033730115) (lf 1117024664621449384) (lf 3359091)) (node (lf 55528894341157) (lf 14027432133) (lf 141303419363561) (lf 1753174)) (node (lf 8707709976289488486564) (lf 122060287959238) (lf 140754603065566) (lf 8707709976289488486564))) (node (node (lf 10182836931263069331474) (lf 12416622761) (lf 1859747) (lf 3522881)) (node (lf 2214846491) (lf 46734412128323) (lf 13429788193594314162220) (lf 3375485)) (node (lf 56627600613411) (lf 14027448519) (lf 1666398938913718322) (lf 119861129461846)) (node (lf 16040452267) (lf 12765696389844703002650) (lf 3227907) (lf 16040452267))) (node (node (lf 47830836387863) (lf 1548349) (lf 1062975421309026468) (lf 3424597)) (node (lf 14966841503) (lf 1468220762757849154) (lf 9298240007367613317292) (lf 1245208)) (node (lf 128104447402149) (lf 16107839692) (lf 136904768684216) (lf 138553766936676)) (node (lf 131953275027628) (lf 995415378645057692) (lf 3326221) (lf 131953275027628)))) (node (node (node (lf 1679517) (lf 103915996995733) (lf 140202699612319) (lf 3277083)) (node (lf 7969822186296669536392) (lf 1040447) (lf 136905372803303) (lf 3457381)) (node (lf 15235063971) (lf 981897982156300482) (lf 17114718383) (lf 139649252048936)) (node (lf 7315234853) (lf 120960776315076) (lf 139104060407996) (lf 7315234853))) (node (node (lf 10134659219) (lf 104465954029718) (lf 6778806307) (lf 3424565)) (node (lf 1946378261) (lf 5570617411) (lf 15235375275) (lf 3506547)) (node (lf 99517413499043) (lf 15906480325) (lf 9445818464107210014928) (lf 1966192)) (node (lf 4228259887) (lf 136903762043093) (lf 141304359002361) (lf 4228259887))) (node (node (lf 99516339626131) (lf 16711622825) (lf 1603340847750594596) (lf 3342661)) (node (lf 6375596059) (lf 117111747289283) (lf 16175177933) (lf 3473789)) (node (lf 11342766243) (lf 14966972619) (lf 3080313) (lf 136353804124246)) (node (lf 8781505959783715651750) (lf 122060556427418) (lf 3326211) (lf 8781505959783715651750))) (node (node (lf 10671562903) (lf 1024061) (lf 1612349146651181094) (lf 3408215)) (node (lf 270367) (lf 127008023044291) (lf 62129856897071) (lf 125354526933016)) (node (lf 6789194545579406164104) (lf 5704933395) (lf 8523833435) (lf 138553901154406)) (node (lf 3557187619) (lf 1826911) (lf 3260687) (lf 3557187619)))) (node (node (node (lf 148439304618014) (lf 846777897163571364) (lf 1004422578034032798) (lf 3211559)) (node (lf 6107144219) (lf 17114325167) (lf 132506789388457) (lf 3457383)) (node (lf 8338730055520019054755) (lf 5436448837) (lf 1974385) (lf 119858847760436)) (node (lf 12684992683) (lf 1761367) (lf 69826438225983) (lf 12684992683))) (node (node (lf 12013723795) (lf 3825639449) (lf 15504023779) (lf 3359035)) (node (lf 10805813397) (lf 13356277955) (lf 129757540335786) (lf 3408249)) (node (lf 125905692598437) (lf 5436465227) (lf 9445818464106941382832) (lf 117661971955796)) (node (lf 4228243495) (lf 136354006221012) (lf 141304291885304) (lf 4228243495))) (node (node (lf 117110136316053) (lf 136901614280857) (lf 128108474425509) (lf 3162443)) (node (lf 10805829787) (lf 125358017388738) (lf 15906676909) (lf 3383707)) (node (lf 11745419427) (lf 16040845519) (lf 25233924152) (lf 126458467762266)) (node (lf 3288703017) (lf 121510733455565) (lf 3482023) (lf 3288703017))) (node (node (lf 14429642899) (lf 4094074925) (lf 131407277777095) (lf 3391835)) (node (lf 10805821596) (lf 126458200121538) (lf 13503521126143398363182) (lf 138548666662936)) (node (lf 8560118009301034107016) (lf 6107586627) (lf 68727732019261) (lf 139654083887216)) (node (lf 1482931) (lf 6376087583) (lf 3178773) (lf 1482931))))) (node (node (node (node (lf 1597603) (lf 1482805) (lf 8523603999) (lf 3326229)) (node (lf 10330428900450345598996) (lf 103915929829532) (lf 1071984270166999238) (lf 3440993)) (node (lf 6644080675) (lf 1486237360290627659) (lf 140203907735783) (lf 117659019165736)) (node (lf 11745452195) (lf 186922681647172) (lf 141304224653533) (lf 11745452195))) (node (node (lf 1204243) (lf 12416606359) (lf 23623090256) (lf 3260715)) (node (lf 120407194820755) (lf 1441185969377509408) (lf 1080992019110461608) (lf 3408241)) (node (lf 29140078370853) (lf 13758980293) (lf 1657386792662171696) (lf 138550545711156)) (node (lf 12684992677) (lf 122610110881991) (lf 141304358887615) (lf 12684992677))) (node (node (lf 29139004497941) (lf 3825541145) (lf 15504007363) (lf 3375425)) (node (lf 14832607389) (lf 15235375299) (lf 62129722662957) (lf 3539321)) (node (lf 1026919682362613922) (lf 7449731143) (lf 811091) (lf 136353669906516)) (node (lf 16040468655) (lf 52232909905947) (lf 3187075) (lf 16040468655))) (node (node (lf 954862087519248530) (lf 11585104751533025017882) (lf 1062977070778040516) (lf 3342675)) (node (lf 14966579355) (lf 56630151012419) (lf 139104396091565) (lf 3539327)) (node (lf 1384489) (lf 14027440332) (lf 140754200363224) (lf 126459138850916)) (node (lf 132503030849705) (lf 139103053717709) (lf 3195149) (lf 132503030849705)))) (node (node (node (lf 368669) (lf 11363446580124630417428) (lf 140202699612375) (lf 3490073)) (node (lf 6789122479188201341064) (lf 1564735) (lf 132506789404901) (lf 3309923)) (node (lf 11208532131) (lf 13893198019) (lf 16040911055) (lf 131952670539816)) (node (lf 3288703013) (lf 121510599237829) (lf 140754468831452) (lf 3288703013))) (node (node (lf 1812127763) (lf 104465954128038) (lf 1859683) (lf 3309873)) (node (lf 119857371898002) (lf 5570601027) (lf 16040960203) (lf 3391859)) (node (lf 10773348923201055662114) (lf 14832771277) (lf 141303419347177) (lf 1785946)) (node (lf 1433647) (lf 122060287959190) (lf 140754603065534) (lf 1433647))) (node (node (lf 10182981046451145187346) (lf 12416622745) (lf 1876069) (lf 3547567)) (node (lf 2214846487) (lf 55531042021443) (lf 13429788191944442740780) (lf 3391869)) (node (lf 56628003282983) (lf 14966989007) (lf 1859763) (lf 125358687682646)) (node (lf 12819226791) (lf 104576584825607806998102042) (lf 3260675) (lf 12819226791))) (node (node (lf 1252017190694215698) (lf 499765) (lf 1062977070777794724) (lf 3490133)) (node (lf 8191210140627843104918) (lf 1468229558850871362) (lf 1957999) (lf 116558433779736)) (node (lf 128104447402121) (lf 5839167571) (lf 8523849851) (lf 139653278580836)) (node (lf 131953275027624) (lf 1135028616763703452) (lf 3162383) (lf 131953275027624)))) (node (node (node (lf 1679533) (lf 99517816152213) (lf 140202699579599) (lf 3408159)) (node (lf 7969822190145161576584) (lf 8523341871) (lf 132506789404841) (lf 3359079)) (node (lf 11476983971) (lf 1679437) (lf 140203773452495) (lf 1474612)) (node (lf 7315365933) (lf 120960776315028) (lf 2089087) (lf 7315365933))) (node (node (lf 10403094675) (lf 104465551376534) (lf 6913024067) (lf 3473717)) (node (lf 10537361557) (lf 6644359235) (lf 130857723248842) (lf 3539315)) (node (lf 125905692565667) (lf 15906611405) (lf 9445818464107210014896) (lf 2031736)) (node (lf 7449485359) (lf 119311441764505) (lf 141304359002353) (lf 7449485359))) (node (node (lf 117110136283283) (lf 16711622809) (lf 1603336999258325028) (lf 3162439)) (node (lf 4228112407) (lf 125908377182403) (lf 16175177901) (lf 3506557)) (node (lf 11745435815) (lf 16040714443) (lf 25233924152) (lf 138552827412566)) (node (lf 1450033) (lf 999920078253801626) (lf 3350935) (lf 1450033))) (node (node (lf 118208171548823) (lf 4094074925) (lf 1612345298024710182) (lf 3424599)) (node (lf 2214830105) (lf 127008023109831) (lf 69826572574799) (lf 126454038577176)) (node (lf 8560118009301034123428) (lf 6107619411) (lf 1040507) (lf 139653412798566)) (node (lf 3557187603) (lf 6376087639) (lf 3293455) (lf 3557187603)))) (node (node (node (lf 1433759) (lf 846777897163571348) (lf 1144036915530088606) (lf 3457321)) (node (lf 6107160603) (lf 17114325151) (lf 136904835899561) (lf 3342701)) (node (lf 1351717) (lf 7315529805) (lf 62129856946257) (lf 125356405981236)) (node (lf 15906218155) (lf 52232641470535) (lf 1720444884832075870) (lf 15906218155))) (node (node (lf 801725406134829203) (lf 8120639541) (lf 1876195) (lf 3391803)) (node (lf 12684894365) (lf 13624713411) (lf 130857051963562) (lf 3424633)) (node (lf 125906229469349) (lf 5436465223) (lf 9445818463007429755056) (lf 119860995244116)) (node (lf 7449468967) (lf 119311374647448) (lf 141304291885296) (lf 7449468967))) (node (node (lf 117110136348821) (lf 136901614182553) (lf 130307766132933) (lf 3195211)) (node (lf 12819112095) (lf 125358554259650) (lf 16980484301) (lf 3408255)) (node (lf 127005338427555) (lf 8781650092566125297862) (lf 141303956185305) (lf 131956025983066)) (node (lf 7583703085) (lf 139103053766869) (lf 3514795) (lf 7583703085))) (node (node (lf 14429708439) (lf 8389107765) (lf 131407277777063) (lf 3490139)) (node (lf 10805821592) (lf 126458200178887) (lf 16175194343) (lf 139648178307096)) (node (lf 1400875) (lf 6107586579) (lf 208915598884972) (lf 138555109113976)) (node (lf 12148170915) (lf 6376054863) (lf 3195157) (lf 12148170915))))))
set_option maxRecDepth 524288 in
private def p2440986 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa042c14925880e168a023c04705020832491c56f0b01248621887408b931724000491f8ae215fa48ec50d0b65246e16584569233103c2d94917893e15a2352c4c312251a5e3528696922b0ddc39f49138a4e160436786a68caf1b2432b49118a1a1d0a487c15b045d24360b0823692170f7c2c9890987aa0f4c0d580b90f820062483c3df08520fdc38e490581d203b43e6490383c20a5415147fb8a8a1fea480c3e907ce006247fc015002e0a1a47ec0ed054123de110821d0186018a198c33106cd2276250889c8ff323dc2dc87f9053a23f2357c6af0a9923f647b88fb853e009247cc4a104aa15a247bc4170f7923d6285829d0b5d23c628088f088df126c23748f383460a1a478c5b90b5e16b420b841911df0a7401248ed876a0e5a457c29f083216c231bc12b0c6e22ba475c0e9076523a605c83d88bdf1b242f746378c6e082a335c54d0cd60e82473c1f30415239608f87ce91c716d42d648e18b72159a46fc56f0afd19b6360866c8d271b0434948c18ade130c41988c10afd237610280a8917714342d6468d89de12e2326c64d0c9e1a3421446a390661a8c2cf46ab91762312354c6ab0d51236e16588d98aaa21741c348b9840215423f7c3fb0aea22e2337c66f0fde083246bc2cb070d235614a85a091a71b440bf863f04c917ce2f9801c8f231e442aa47e58fca1552468c8030aa91976364865d0609182e00e85f50d42182c03748cf89c62252466c0fb0859232e0fe8550919309142ac46898d161a22463c46708fa0b22462c5730c3d230e2b9884891831f4c36646a58dba1a9245fc05d013122f642685829177206436948b99052167a45bc4290b0622d636786849167095c04b48b1851e149c27785ae90db01e443648af82561f3a429c3b910a5046e25d84b702360622456c4c108a51a8e370869b8d821a6a2adc6a30ab522ae22284b68cd719d436886ae8bb3176433546bf83fa10f42a845db849603ec2ac84290bb61afa454c0fb0851229e0f08526914b01a440548a386de0e1a450c25510e9227e12a8232913b096c2b4489b86de0e22434c86908a91eee3dd8454913305842464897852a1ffa44ac5b70b21224e14a889181f60a92447c5b70b1d17862f0864c810f03ec043488d84a207f410e488b892a16ec2b445c98d961722444c0f90bcf179c00e48878326063c1544885808e0832441c23f110307cc137820a8bcb179400847918f221afa43fc36f0f4b01241c445c78b8e1e92351c6c50bbe0e2227ec01d09fa17dc34086a290fb18dc22a428b857e0c9c17042898516004c144487b8b26164443cc3e9103521de21884ff0ee521d60ad817a90e71f0418a487186660b6a437c33305c11eae1f287aa90db0edc1d8486b847e1562434c7bb0aa917662ec86850851219e35e855490cb20a42d14863827621860fe822090bf1304233485d8fda1af242dc1a7003121662c9859110af0f943ce485584ae15aa429c25d0ad5214612e8568909f15fc426c7e70d99212e1dc856c8db714043e145e38bc61b6c415484984fe160a423c7d9074119de36086768ce71b7433947af8f5e167a422c4a10b7d17e621f85508baf00742eb85f890870a9c290842a90830ddc1fb83cc907f19ac3688684907b0af417d483b84a215b241cc78f0b05206e272881a8f1f1e3c31a48378f1e19b241ac3f7085120ce278843108e520c62188476905f10c42788474905b056c244482b8802168a414c6db0bc61aec2aa4827882e209628b85ac9047056c3f947f98b5e1fe42d84821839e00922edc5db0d0d1ebe3d786da903f09442b5481d8c9218ce36886328feb1fd42cf46918da21a4240dc4e70031183e345860e9033155c40bc5db0d7d205635f86c10c95204e2d183490b4117c600e80a30be2184636586109023130c3e7480f901e18c23f4c5590fd2168a407c5e30db6168a406c2d90031202e0fe82510461187e13a85828bbb177430f4809881a0c441ed480785aa0e52402c4eb0031200e35e86cf8da21b3a400c3b50ad51ffe1fd85a28ffb10441d947fb8f72082a31dc5e10c751fe620c87f78a1600923fac7e90ab11fce0fe824d0465177e2ef866e8fe319bc3f7c68b0c711fb6368866a8fd7096c2b646378d2a18da3f4c6bb0fcf1b7436d47e588e61f4c35d47e3881e0eca3f0c5d1014518862e38621030118f62f1863c8fbf12442b347dd89b216423edc2eb07420d2423947d98cee1b0437047b98ab6189e3dc86328ba318542e8862703011f5e0fe825104651f560f9827b04151f4e36e86968fa30ccc00c47cf886211523e0c3290f811f361da83ae8f9711ac234833505b51f261ad87c48f8f14641ad80248f8b074c01247c38b7216b23e0c32b0b1d1efe22185508f7b14242db85ac8f771a443dcc6d10d791a76355869c8f6f082c08f846c8d2b177434a47b5888a15423d9c5010b5d1ec602283888f5f178c33447ad88da119c24f81428f3f0004096879e8f570f8c00c47a9897212fc0d5832b00311e9e2da85b08bcf17c42e5c0110b96179a3d2c5c500011e8e225831309791e86000879f8022171436485e48f3b138426f80188f370c4420983d28f33153c3c44797898609fc2c04795800200742e486cb0be11e4e2f8801c8f2315fc3c7c5db0da51e3616082bf096d1e2e03c83b08f13056c245478780ba0e623c2c0b70031) (ReplayFast.packedGroup 6 0xe841d180d7084e0cfc34582910c621e4c32785c9005e0f321a1c343051e2614328896b12da26643ae89930af21c243b0812b0ff5264e4b689930e9a0dbc4ca499386e20fdc3aa89930e0d1d763ae8579132e1d8a4ccc74f07ee1d6a3aec96d0e5a07cc1b783f70e121d743b146518ca215e43ad87090e3a1d8c09589970ec21fee121826f0ff5265e471865383a6144c47d46518ca2194c3a0876b0e161c7c3a7898b848607cc1b785590d7a1aec36287ed0cce19cc4b4c6890742244632b84268ca7194c382873f0e7a1c643a3837703e6090c2ac86bd0cce24442d646538ca61d54383874d0e36090c095837112d1194e1b786530e4a1c742aa86bd0d761fb4339898a8ca70dbc32989958e121d844c9c12b048625a62ac89710d79194e0f9836f12d21c4432989918bea1aec435465392d226442d6465193261d043b6871f0e9e1d6c47181f306de19443f686650cce0e241c383c90572011418d8653074219cc3418427067a2652334c2d300021952329c38706360e2402282b906822652328c36f03e619d434283a1084e0cfc4cb85f50bf619a4328838707920aac18e82d30cba194a4cbc427067e0adc32b86690c9e0f341e480a1063226564ca84390cc1265628687668caf0adc19f8389070e011418e86569327264c382873f0e7a1c643a4837703e6238c2a68911886224424c9c72d06de264c384871d0ec607cc3aec8e30a9a10c4286875c93271c5c4b48702932310c4286870c931f07cc333498592ae261c4c2874b0e821c144078718930b255c3968987130a1d943ad898d8e12203c38e498586de263438f876f03e6168c37086df0cda19dc2fb8665070e226c1d082b707920c6c0228984931b0dbc4c687290b461b8436f866d0cee262e332838711360e841d183c905a20b3c014898a931b26342d189690e2926360f9836f0dc21b7c33686770bee19941d083c9068225da1a1c5b1068525ce2e686128c2f095c2b44343930e255c4b987290e321c7c38e871b06e2260c3f68665070e0f341e482d1059e027c050898b0742185c37285a30b3e0a6413083430f26199c21a85c893170d044c4866703f219824c4c431086a25e24c3c5770af21d924b9c95712e61d2c3a0880f0e0925ce0f9895712e61dbc3a7875b06ee260c3f686650cce0e1c44d83c90562011418d8975074226161a0865785a6194c32b85c708720bba4bac6170dca256a4b9c97312ea1c0a4c1c6df12b52606101816492ff199c36f497592ae25d44b4c37112f619d434283a1084e08ec19f812b06e225fc219843512ee19a4338864f0c760f341e488e7013a028418c896892ef10d42198431113601144bb497f86e225f60f9854d8a9a18ec345497b8c661a2a4bcc34112ef0bbc000865a92eb203c3ac497392ae1d94407870892e307cc3f686330cce083c4738433086a012c02282770b8e17944b7c2d1070d198618285cd0cc125b638e83f70e3525ae39f83f70e7925a613b87a0901f0a54407868a92cf18443c949658b460a6c14c85550d7a1b143f686650cce1a241c483cd079210cc21a842700560cf43ca45ff8f2617fc02649638cbe0c124b0c249047e1c024afc55912bb1aec3f3895b852a168a345c26f0d15255e4ab895987f610043a649578eb20fdc3b24955830612ea4a9c399057a0ec24a8c417129f1064012494d86ca0d8c2f3411d839a074408e415f82be12324a5c4d5096d25260118355128f12fc0cf8188928b0d3c1b5494381ce02a23c2c43f0d5a1e1223ec41b06ba108400f80eb0a3611f41d8494186ba146c49fc01f084524f6226841f83fe154220dc41f0042106a49dc52d0a5e12da49cc44b0aa124de07580808f0b10fc16b8313073612dc0cf83d909b61e1249ac00702320c5425f49338ae615fa36ec6d107e20e52368c399018a0e52356c3dd0d591b2e03e82308d830afc16a86b68d7315cc461857f09861c7a358c27b0ae6130c358878f0b011ade25b819f09d91ad62368679822219e2359c2570dd51ac609587d48d5f095c37a46ad87a20f840cf80188d43088410f81a702891a3e189830b07a20b741ca468b83e608ec095820a8d03080c33fc205001119f618982c8833f12dc0cf84be8cf703ec12382a88cf3066c0a1464582521f3a008c6450021000632280008c1b191430646078c8a181a00ec6810039174e34085d28c0b1a0430245eb8d4217aa2eac6a10ba9173e35085ce8c5b1a8431645cd8d72173230dc6b90c35180635c86008cbf1b2c32f46238d96188a2ffc6cb0bfd17de36085f68ccf1b4435743238da20c8a332c6d10cf918fe368863e8beb1b742fa464f8dba19ea321c64f0c850aee34582ba80671a2c01946518d1619fa30bc68b0cf1153635b854c8bf71ad42a645f78d6215322fac6ad0a9917b6359854c88771a3c21d43818cce0e02191c66506450aee32882ba81b7185c06d40338bf600ca00ec5f7003917ae2fa801c802317b400845e98bd200422eac5eb002100062ea80008ba7174c00045cf8b9e00022e6c5cd0001231e22388c6921b080c48646c9893e15b22e2c431086e10e4000812f0b8a1b2430c493181f608f4152492f86220f4a496c2f7091924ae18884b686a314dc1a8853e8c6b0c44222850f096d0d7e188835e89af1b0431a44d589aa135c00c49298f3a16422f7c5ef0039249e199846c8503)) (q (ReplayFast.packedGroup 6 0x1c543c1874b0eca0dc438e87810486156435e87ed0c66199c1c3842f12ca1dbc4cf88e704da1f724cfc2cb023e25c626c846c92cb04ac4b8471d8e960dc438a81f30d661bfc120804913610f3e13080d7130e0f3c38e460583e6267a1c2c20f0a8e0e1422b43cf930e18144b283ce93631e94338863b133709bc10646058c0a25961fd872e8c0b1814397475b86e60dd42e346058dce178436f86650c7e1b8426b81f3052a09bc11d893104ce239c1068265054602740508121024e07640c086290c4a18140278371079217dc15c85cc8e3b07cc38987050e120fec38e87111052167c277875b13361c2a3adc3fb06e2259238ec70907f60a5413785a30dce178449886e90d670ee442a426181ae261c39d82610e021c9c38e83fb052a168c37385e10d661d6c39246b3876a15ac4d880fb0d6526c61da856b04720a9c15281e104da21ec39147e986fe17323adc29504921fa2130c73b04c2035c4c389b11366090c4c6875b12bf0fec4af49b5899a004434f49b3930e26cc3ad876b07f60ed44ad856b0dce178414a826f12621aba4d9c9b307f61d841da856b052a1a2c13786330c9224c412b86f29367261c40749b18e76035c4c3870907f60a5413785a30dc21b9c40b85e112621ba41db89b10e2225842ab49b190aa1ba24d7c3b50acd26b61db89a980f20eba130c26113520fec2f1876293570df4333414d829e05343ca426184c226a62f18782934f0edc1ca47ef823e220a130c7ef130e178c393871304c21dfa4d2c46b08ce06a40a149a38e2226143bc49a180f208c24cfc277024e082a3f7c0d7130e0ed42b3856b093612443f787630e4e1c4c3c1877b0eea0fec278859f04ae1b9c37e85e104de26760f0867a8bc713642f189010b1d262e1bf837d013e1e523f7c7ef076a159c1ca845f0b1d25a60f085288fdf24042f1c4eb087e16440d3819d08da12e425e82d706ae21ca06bc98712ae035c22785e30fde1d2439387570f0607cc4ad87fb86de1b84372866d0cee25a42fb47ef889e255c4c387fb0fde1e0438a87590e96262c39447ef8ff6255c4c387ef0eaa1c1c130871a8fdf261c4ab87fb0fdd244634484268fdf2444392871d133a1fba488c9110ec2155435d87e70b3e2676277899a922307cc227895b06ee1b84372866d0cee205c2fb8689074215544888746933710fc26c84b70b1e16443e083ec8ff71cec3968957130e1fec4bac43f09b2163c2c8846706660fb606383ec8ff71c5c397837703e6126c227898312ea0e841bb872b0e6a13c42cf86e10dca19b42fb86891221178e06b87fb0bc526662f086e68ff71cec3fd8716930b078411d82a29307124439947fb92ae261c3fd870712b61b9c2f08295047609bc49882a30de207841dd87530936159a3fdc1f30706261c3fd8709052a08ec137882b12f71b8436f86e709ae18fc2f080cd841a099c49882a5016600ac066895d8146013c30086128ff707cc1bb829504de20ac37086df0dce19dc2fb863f0bc20e841d1826504ce24c415b810d013e02843fd48678dbe167a3aec35b05f11b8e21e8491090d178e4c386e30e521c942f1871a8dc71cec4ab89870dc61c44414895a8dc7255c4c383cf0dc2205c37189930ec11b8e37385e1130618fc31981f307060a5411d826f12620834133826511ce0a8c04e80a1020a049c310c1d90a9b013c31085fc88370b5c16443cf930e256a1a6c66710cd0d0e1a6836681af255c20d89870686035c38f876f079e1dac4ad86e70bc20a5413789310dea0eec357856a879f1c2c130c95d1325035e20d834312ae261c2a6875d12ae261c4bd8957130e261439487010e4a1c741bb86e30aaa1fbc35e86bb0cca199c33987e703f207ec1d083a30b460d1c06b829904c217cc1e782b30b9926562a782309327090c2ac498592ae261c4c287810e2a2636345862710d5261640787110bc725842ac82950bc61aea2a6c957130e15344bdc7590e0e203c38d4979810a10a22a6c9870a9a26343b24651892a15a22a6c9870ca215323aec7270eba1c4a328c6510e2d0c6618c83048ca30a3c1bb81f30ca217d433386310dbe168c34587148ca325e4328871492f310d421981f3051e1a2c11d826f0c6218cc31e864904ce099415180a103b207742e68625030125ae1dd88548a9b0ddc4c3854d0e521c0439386e3052a20ac37086e50cee17dc34483a303e201a411888a90d65241e03482308dc70ddc2a48433086a0a5441586e10dbe1b8c37286770c7e19943548689074225ac48389010792109c1e680f903160c644b6c0a10f4125ae2c9858f04da1304269826704ca1c8c04f80a1114e17341a381bb0be515361bb898703e6153438a86510cce260a328c1f3070610cc21a829504de20ac37086df0dce135c31f85e104ce24c404e80a10dd2171c1dd85fd0ad6013c11c820c8a9b07cc1bb89870ca215343c1882b0dc225b42fb454d83e60ddc2a68377085e25ac1f489010d161e7431885910c9e06741e48301097925b621a843308620ddc37086df0cee19941d083cd079202844bc496b92d61a2c11d826f0c66163c32484d3054607843be496b886a10cc09581f306ee20ac37086df09ae19dc31f83a30b2609b410888e704ce00a4120809f0ff71724304806e8ca307cc1bb89870ca215323aec80f0f0519464bd843508660ddc4c386750d0a) (q (ReplayFast.packedGroup 6 0x1b3c46149cd8d1210a24e5c105031a06024e4c3f5080226b438349c780520dec1d149c587ea10044d6875493870ed41dd86f093831bbc42b873c936326c43c9421186f600bc1d141278e7601cc2b982951381003e0f986d30d9a135c2fb863d04ce09940868181001e049c05180450421270646186cd0fce168c20284070b4209ec0f9863d04ca06ec13386d309ae19b41e287b10bd61e4c30a80a3009608441c4810506e526fe02582108ba326f409085d0937b07cc42c820d008a028a3d8c3750f6101ce03987169377111424649b78e4613c439047158b26164427587aa868703ec37540d78802184a039c1f301ae0d0c03987130f061c5437e8241052a01da1b9c37306ea17224d1c43f08d11b8e21e86e305ea1f2a0d8c5ef0be617340d885e4903b045c0c447158e2608ec2bb8713078a1c543bf82950d661d5c41586e10dbe1b9c31f85e1064620724b3c3f510af0ee44d447158aee156435e8633052a0ac6158888280e70d0c06b80730aee1cea318c2db08d901ce039873a80ef09bc03b455b86de1d62059c66f113501ce03980b30ab62584388455b847602ca1c6c2f700490b362ac86bd0fda0b32158c5590d761f9c2d18405080e168435e863310b218fc3f6812103e609dc1c68373070e0ac4333438d8b9e173430a85f3014606ec13543178bde1794168838c859b17bc2f985e50362173413bc375008a156a0d8c373059a0e1a059c07303621c541fa885703e60a5413783c500e606c413b85a109de1c54202840707ea259c47386310c7618cc31e86c70c92099c13282a50546026c05981bb03ae07840ee85590ef214ec2f785e507b60c5c4dd4967878a01cc0d88715080e0a5413b85a1024e0fd42c8858f11fe0f9447984ef04de0a540f989670c6218ec319863d0d8e19241338559013626dc4d149bb86960d9a4b3c12104de0a540f983c510b2083402288810c82099c13280a303761742440c8170ab21cda38ac3c512b609de37084d70c0a21640f986e70bc21b7c31f829504de0c8c151826704ca239c10681d90e2906c60f983c50e220a5413782770ab216842d186bd080e1014319863f10b208341338265008a17c2039c70304761c0c0d8896711020fd4200859d10ae13bc0f985910b1e09b447f83e511ce0a1c3188633034618f43248267013626dc27780729373111425c407392620a8c0f08072936f14ec1b3834b07b52206381896711021b844ad49678baa256c1fa840712ce215e42b890892cf16442c783e5050e16440d1858f07ca09b42ce840107ea04ac27789b90c66192449882a312ce07844db8072937316440d1858f07ca09b40938121025613bc0f983c510b20834022804912ce26dc03981e109f20a8c324863f04ce1f8413240738df201cc3a949b7893614da4b3c74f00e61bd22eac967053617524b3c3c512cd220626b8880836323544db8405080e1b8426b8859078a06c24dbc59f0dce17844db829b064526de1e287030b3e259e37086df0c7e1b9c2f0881d89ae21640f9829504de0a8c473820d04ce09940ec81dd024201143f0462d847a1ba203bc04912622074106407387720ebc1d6807700e602a41ed82c300121e74181c44d030a12e213bc6e70bc21b7c31f86e109ae09bc14a83c511ce0c8c13b83028c270dbc1d145d58dce1784191c26f01ea0a9213bc27703e6063414a826486071b8426b88590dce178436f863f03e60a5413781b10546099c13288e7041a006c01581050146184c30a861b0b9a18b42ea812f059e078c18184c506ca0c8a4aec0f9085121660f982790096083238ac045020a1f820d8c6e70bc21b7c31f86e109ae07cc14a826f04ce099410682a30056028c0d889668687035c1a1857710b21e0a1a1c0d706861c544ae878290331c4c40c877e9367083405a826692bb1c4c4ae877e93631844311818104d200ac051499f887e1374236481984860a5406685a10b460d24203897a8e2b206438a874b0f020f7c12185930b1e09b44c384d90edd206640c87470e0a2576121895d080e10144bdc55912171af436386330c7e1784300c1f3052a09bc3004819903208ec1ef858f12f6256c1fa890a930f04ac3dc88e692f70f1406648198e2225ec3708961103125ee1ef890907ea256a1a1c0d7078a0d0c3a487130f0608ec4bd84010eae0ed44d780cd130e1db424d84910ef61dd427888d4930f15ac14a868b04de18cc324893104ae1bf24bdc713047603344ad49658ef613c43ba40cd8dce178436f863f0dc2135c0f9829504de03321a1c34310b31c743a5434383e60f1438e870512ba0fd4203840508021cf448483e30f56259442c874109d60a54137897b06861684325864909ae18fc106826704ca00ac05a85f1837617c24bdc26f03e61b8436f86e709ae18fc2f08601841a099c1518931054a00ac05981d9009e18042f94965847209042b583b90ddd21664ae83f508021cf448487ab07ca0f8c42c864b0dc21e741a1c59104da068c14a82a3126216840f086ef09de1d141dc853b06860eb2484c5931212163a42cc12b09ae239c136885892bb07cc1e2829504de08ec4bd85a291d300ac4ae471d87be0f3e2c784d907be164c2c781ab12160f3c06180190f820f6401b8942879f06ac1ef839b066a0b7400c82bf11d1035e06b871684c313fc24340d783e6098406b8987079e) (ReplayFast.packedGroup 6 0x83447482668dc7230c12086d90bc22762323c3830aee0a5431d89dd0b4515361bc83a083b3230c45a842680ef08f403b40738e06006c039854d03b21d242df8295047601dc37e89e104760a5403b86fd0aee07cc40785a30eda126c3fd875704ae212a310c36f0741181603d823083b315dc0f985bb03b2188414a826f04760784151864b0c92191c26b863f0fce0834473860504ce168c2d08813016a048406a83fb09f226c2310c57703e61d143af888507f60dc414a826f0dbe203c333863f0cca1da42178265079205fc18084d9097907661e286210dc61b8436f86e70c7e17844c281d88ba301e41dc88b283b3135c2bb81f30e8a0a54137823b06460a8c473826704ca18140ec85d08dc70f142bb81f30dc6256c203829504de08ec0f085a1054613e4325864909ae18fc302820d11ce099c132802b016a04843f0495b8aee256a371c5770df20a542d1882b07ea215c3a94621848218844f382410aee0a5441585a109de13c44b384d704de01dc34588e70e7a1d0c3a0811f09221b8a4b3c64b13c9206625b86ab8b0e0f4a310c6ab0e8915362bb81f30706259c2a6876307f60a54137823b0b461b8436f86e709ae18fc2f088e7041a1814132826713ca0a8c090809d01421882379c64f0d0515361c188190de61b8436f86e709ae17842a64985852a225e13789848a9b18fc2bb81f3052a09bc11d82a505460834473826704ca181407c81d900561532379c8190aee0a542d183f507f61bca442c577112e1d7a40cc0730036279c12085bb052a15dc0f985a30b42204c1fd84070ebe09bc4f2881909f2192c2f584d70c2a221410680430145259e1c183c5052a259c4ee85770b4620ac1fa875713c615dc2d18407102616841e281f3048209bc4f288190c96192426b863f110a08344ea826493d3080c0044967852a006c4f483c5070615dc4ee89669387250c1ec496787be168c41583f513860f4c1ea8397072a1cfc02d8053057e095c054800901ca038c4b349e987be0f141c1857713ba20642d1809b07ea0f524f0c3f5080227824f1c9ad0df9278642b8756937b23b439f83d4824f26f41e9401b80e6006c2bd85bc8037049c41487110476006a46bc46d0bab19e425e42b18096226a00dc01b024e20a43a3877f0e221b7c33286e10cda15dc0f985d505621d841b88667079210bc180880f0ed6136425e867911ae11b22eac127003620a438887470aee1752300c2050aa1006e09389e113c61c443b089e7047615dc1c186e70bc21b7c31f86e109ae07cc302829504de0c8c300826704ca239c106801b013a02842a6c1210a99279e37385e113c914a61b2852893cb0a54498c26f1261278e414812693c3049c4148383078a1c444eec577047603323dfc2030f7d276e04e83cc824f15dc093895a938b1cfc1ec49bd81ce0f624dcc203089a15424cdc1630919242e0ae822e8e7f02dc01b8060824f049c2bb83f507f61cfc3bf876107be0f5404d8295138a20660f9826f1262099c31f86488e7f0fec09383830aee206448582450ab21af431f83fb07ea049c2bb81f30e7e1c241ef83d501360a54440473f921609142ac8405080e1cfc09349938f3a1652485c12712162722379c957135a1bca485c24313261014203873f870615dc48545f183e608341338265008a03542f841278aee049c4ad82b187f61c2439f8761052a0ac24bdc4d90b29220613782668563090c4c986bd0c6615dc15841278aee049c4ad81f311021c4438282451192012435e86331335220620284070aee0904440874712162322442c1f304f22212440c2410d570a5403bc1f300ed049e2bb81270e221c144ad857703e6101c20282950b42258413782770ab21af43f686330c7e220c42c8265020a06340dd81b0824f15dc4ad8577080e10140938747048625ea093c57700e60a542d0812704762202093c4ef08020fd42bb81f30c821aac13c812704ca099c3bf86fb0eaa05fc04d807907aa0f6c1d9858705860d4c4dc82fa8d57192c3208405080e0f142bb81f304de08ec151826703b21e4c30880a3137a1fc43d8412784861564313885880e7049c03985730d561ca24b3c20304611aae38086ab048e276c3758725052a259c4d9c9b30dbd259e41585a312ce1c6a4edc6ab04921c02355c6ab0e4a0a5446286cd0db21f9c2f0882b0b461c6c1fa88570dd6276613a889093a31af44d9c6cf1189049e39d812700e615cc4e8823b1365274638482950c7526ce09380730ae60a5431d89d10ab21d8431d828113661bcc4eb89da936718ec46186cd0fce20ac359874c8c770fec4ed40d38c761b64461402f81a600bc0514127824e1cea0dcc1b9030118b63dc820c824f049c1e280730ae60a544d9870513b208e44ee85a30dc2205c2aa87110c5a277e1dd856a93bb08e4200870713ba200438849dd848a27264e486e893b327644edc9d30b45276614081f304f6101c20288c30da61b3426b863d0fce083413382650b4200ac2f849b38ae608ec4d949c5938a1bea4d9c9b3050307cc13d828093670f140f9827b11861b4c36684d70c7a1f9c4738605041a099c13285a10b46048401581bb080e1f82140c2810da61b3426b863d1365011e140878f008d275e202840703e609ec46186d30d9a135c31e87e7041a099c13285a113ab010c2f849d3939e1b7a4e8c6bd139f)))) (q (q (ReplayFast.packedGroup 6 0x2a9e07680e507a92a961b1852495470a7c4774aa18a1216b254fca07109a24ca54ec31305f12a6e1fb842695330f6c1e980bb01512a5e00983f286d300ec054434b8862114a192c34b064a0da254ac0bb06660fca2ecc0fb0bb21e92549c157045d021e024823d010d2a3e14e8a8e9523105c28985ac951f14542d74a6580ee1bf24edc0e90f9107460e880248d97177c37846578a8e195a007c207001d0fbe10286ca87d70fac00a83ee819b1344066400f8b2e003a492c1f312491536160854c926b153c49a4637847618da2efc23d0bbd26262bc89da85730ae44c4494986ba25220afc44902bd26ee28689ba8837110420d481d8392207251ec35314c91e7e08c8a3c822304443cf4a35807628d2546c7490f06035c3ab48f7800604e447b488981ea2222545c7d910552a260fe8079049e08ca2c0c57304f61602540c49f15012a1e02e825904412a16126821c950701741e04a81877629fe12f856c94fb0b0c4a342e785ce11ca53dc05d0735200e11f880294f3055411741b5854a0aa40da81e294ef07f43da4a758cca0f2222ac43502061152539c1fd127129c645e85a094df0b4446c431f863e10b2536c43108e928be11e8a2e94d707f434b4a69821e0512533c4c70bc9299616182fa8d83134c2c7454d85ae1b02265c1db0a99077e26581df0a4d260611889810469217e37086df0cda1b3c42f838694c707f41114a6186260f4a3c4c4930f1122c645882a294bf088401a88f6858b0b1417d419183220a8a52ec07d0765276626189d894b70b0416e497f86ee25fc5164a598596119a42fc2cb10be15fa52bc05d072d29262498a4890fb04ac43e868a8dc71e343714a558466287c118488584420874061888494a707fc2218221043a11a423580c3066a22160d580188fa71f4c339888494a30ed41ca4a4f866e031c00c47e986fa1fa2526c79d050a164a525c1590911292624b84ec93e727cc1ea483f8096257441f889a8c8b0d943224a478af2199a2a6c1df0bcd0aae155854c93f327e444d4a45866a0b72521c5750812167a520c3e9125128fe1938314947b06740c44a3b834607b242ec0b901511f560ce84bc8f3f066c0c446458802109a183c2d1059e1e7a15dc7db05d20c1c15d41238f9e191409141298252048e09187a0871721741c540d381a61f5251cc50d0b5d28de2db85ae946b038c04041dd86ee0fdc1d0416983ba04a40b4463784de07cc31b4a3380fe08da518c59700e528be2ef854b0f4928b62ba84090b4528ae1bb83f70745272624c89c894530f4c513c35d096d289628984130b65288e0e281ec944316cc29685b0943f073c0b2491383c209fc4894a1d8d9e19220dec1bd03660a8a4b8c43f12e1286e2b8858294330dc41c44a1784fa082c0c7c18f0545285628085c294270edc1cc4a118c921b3c42448158ab220541524a0f893215b22efc27f0092083431c84d70bbe1b4c1c48543109119be024866f10fd161626185848b03191c2c049d387be0e6a492c3710092274a191c2930645189e2bb829b85362492122c2450c4d283618e88a2941713dc202859e941304b413e820a900715644018848940f15dc46a47bb8f76155a502c433086a171a501c25f0ad528060f0816893ff1a9c36789fd84fe16124fdc47f046927e63d8812d024a012c4fbc2d1059e1e824fac5f50d9927ce1aa83d881c3038407e49f189ba136c00c49ef80ba087a3cac2e905d61e524f6c283050a00623e8c5910b1e0a0c14287d090b716442c78469018e216a4f5c3710f49278e09f846893c31a4c26b89dd88aa152410548e791ce114a4ebc13f1183137426d821d0442030c00c479f824a1e7a130c44504c1213e21a81f50ccd036606c88c08d2f094411740d98ade13c4427859f068a168434b80d90862130c2eb865b13ae276622986950daa15fa4ebc34505561004176484f8ade130c42749d5876a0eb234bc4f1098606f40da882f0d2e149a4e9c27b0fe308343f883889393056c12a8178930f010c0fb820c901b0e5c1cc80c71019251e2a789468487090c4c349bf89fe12224d9c3b106b220f24d8c35b1079259e1b883cc9193272c132462780922324313820c8c87190c36c492781420274027490b857a0b72474c2c306a60be2473c6950bd922d614c84f90b412016274880491670a542bb89b30b45221623985470741203e101890a810b19dc3368613010a226a3f0c22b0aa11e3e1ca8709857e1b8e19382dc80e701cc38b463b8e7e0e6a30ac6810aa10a061ef8394837703ec02740cd887e249c06640d586ca0c8429240cd887e11b4234852d0f1a0b6a039c00f0e75011e1db839680370f7c1cb400f8aee07cc039857b04f6003c00d88c30da61b34336863d0fce0a5431d826704ca168c40985a101aa06ec1fa87930c221c2404d870507aa0f6c19483f301621ec4051401b801e01cc2bb829513a6168c4e4823d13b2273c324400f80e609ec00d857703e60a0414a863b008e230c366863d0fce099c2d188130b4203540074047808e15dc31d823b019a04862d1882b07ea2702007c1f30d9a18f413281bb04ce1b4c26b801d0bd61e4c3148615001e0dd41b980a3024226fa023c57713a6168c120857703e6011c31d89d68c8f1e3c106428180e609ec2bb81f30706191c1fd8407052a1b8c11d828111861b4c36684d70c7a) (ReplayFast.packedGroup 6 0x29525c3c6e3030e2dfc5a8870905ba2d6c199841508262da401283970a2a157c2d74b858ece1c3434587208d4307f41288861022b154408a86a0970714540124b7f96fe0b7a5c0c7050e32130c31b4b7f88b621c416d84630c6200542a888dd87b2049c46e46bf89261afc0394b7d918a21345034b7b8ef62de62788a0693a327442aa4b779332281a5bac35905f5038e07580e2963b2c743c040e381c60f5a2adc55b0e9507060e084b894530c445144a278622289a542c1fd150919fe2a8832d0cfd2dce377899d0e0906e613481b904cd2db62b98b6c830f2d440c34b71814a00225b7c18900492d660f0870a96a700940af8008839b11345534189896e073425e41878312061c25147f58aee1fd24aac51512a921be196800885c3007c28d40a7814e00220c3c635088a061c38482dd16b612dc3b2851101ce00920c3c4450c6a21bc170828b002e12f409381871571250e28c8159091911ee09d821c83131b8c0c48b5916ce2d4c00a832716b60f645b481270b2a250c01d88dd08f623fa5b6c27b04d12d861d88aa7806a0022196c44d030e12e20c4caa70311079e2268185097906265b08b6716a6005400b832705be2d6c1ec8b69024e250c0018ad5097606241cb802303ce0cb2181c30300312dae1d8855100fa11340044b6987a62d7c1ec4b678e1212a427f88aa96cb207411b4b61954e2d82181c30300112d8e594822296c31b8c280870905ba12dc25d83d9002a005c2a7881d06d208da5afc0e7165111ee23d84a9049a2d2c0b6823488f7154423d823696bb103420883ef004a203c0044b5b8e120b7419983d296b30f7c4374b5788f615425a9c49d05b92cfe22d855086bf104c289835e9667170438a46e38dc62ccc22d8b2b16a6001c59f892e96ab230c3924b5396662d4622d8614969f15445a6c93d04020022497c005062624ba5a5c24d10c12d06127886096671b8c5a080ed07a22cec599878d06ba00925a4c57313b12d1e07480e50012081401f4b458b7e207a5a1c15b09192d063718b33000a0afc4974b338dc62a9e19982dc93e70ccc171492f87b602ec07280a88dc72a9c371845b165627cc5998b2b125d2cfe0768b3392920092497c92f00491b8e59f8aa716662d04002802506ba1b8a5a0c9f3154e1c241ec80a9002a004c59eca5b15711b8e3718b3d05b92cfe0e986e316752cf600b8ab49677074c4aa8ab485b70c9c15f82da96731e04007872494bf07f452f8232910307cc4404b37881a009259ac3b504aa15aa2dec2bd05f10cb6196853b0abe16f2196c32d06cd2cce38483d2965300dc5944b3187ea2192597c015002e0a32596c27f0e3d27ce4f98aa7165a00921d3c3a705f12cb62268b2b83a6072c25c4b29816e02a24f9c7bf0042001c00182dd002a02a44f9438b87161552033c095012e02f40334b278e4601dc37c4b258e8a0dbc3a94b2388260f5a590c78308021d5a58fc4010ea11df63be84010ea52c762008754963717042c74b198892154258bc32d05b5252e00c830b12952c561f088ec96270264364800c89cf0a0c273859096230f7c26c858e838314ec29a81c1033212740f54b0f91460e1c1b8874c961b07ec2fa4b0b8a9e0882509c3b7142601741cb8333120227b457dc13b04492bae1db8a56942701745094ae7887a124c244496d813a25b24a7c0b9015523be3008008904f0584242c417071a16a42d2894f0832105c2428163104e153c1018afa904f058c11b8aeb0756057a242c205004a058c555438d8a1a23ba0b0c38d02c2209a1c6ca5d090a0a7414f838c890b297410285b3090a2aaa0b0c1610b662b9c4868afd0765058614e829f0b4e05841c68009088e2b8c116848c904f209c55185b0946f142c51b4b0987321b440304b0780f226b41298b0592a22c0e0ab823495c700941788ae296030a7c57fc07504692bf617a800895cf01fc5734aeb94662aac5738aeb15f72bec0044a33853e28ca048c253001a02423c4c43d0f112bee17a848c95f301f45754af78a22143c01241a58a7a14d40d281ea95eb0c4c55c492d83fa0934487416182c21124012851712592bce0b1838d07652bc62e185b095df05ec0bc81a103d92bb628985b2952707f41268a9295d71124223800895d3058c14e822e95cf145c28c802495cb0504442846c95c725441d94ae1801a0ef404a458d8b1a087c02c881a95bf056c1194851894e214256ec2550ad92b6e12681fd11091ee643d87b915b316442c783e713d92aa614e8aa895af164c2c787b989ca27b23aec4890eba122a0c3c1870049065e20e85b2832708fc3dc88828323065c0c8418f8326063a56ac5030a0a0092569c5730b052b4609687cf032e082a567c4d309752b361f083dd0031030602e80c1072d26460f98990959708f44c34ac988262b1e20a8024958b0cd419b839a93c704fc4f1846b066a2212561c0c705192b060d581a9044923be2d785ad104e03b44774abf8f3a12e24edc2330916276c2444abd86ae0f6c3f183d3157702ec1b4476587ba0f623b1c7630f0615c43b247638ade15d43b147bb8a821eea55cc4bd096e07340c44ab5896e2ad425d4ab78a02252c25d85af156b1134559c1cb03112ac61f183e5125327b44944a4d949a163a557c0c5043d2ab61a982c306292aae03e8236823b04cc08e4aa98a3216ca1b4c0e306d1)) (q (ReplayFast.packedGroup 6 0x13ec00e862f03c6133438f8ae584de08fc15144cd8f560f8c572429989a6049c14c82b4864307cc38d42b588021cb214cc3f509a60a641ef83d507a60e541cd830b076e168439f42998e6615dc2aa83f508621b0c34e86bd0c7e1aec269872b080a101c19083d30616168438b81f30bea11542ce829908e6175c32d82b488ab0f5404d888086431aec3f383e30f5623540c58407080a10c4361869d0d7a1a4435d857b0a3a13ec2eb87930cb61a7c572871703e617d415a83731062040c22a845706421332572c9ed13f529e61018a789543055c0124a978aaa2a5635d87e712b52a0e4db873693f704ec54249f38e120e6a4ebc57f0e7126de4e887389207113422d89030049252e003844b15e9240e282832c915b112c189819e8e23003c254467d867e11ca2d0c9ed0b290c7e36286890d7a1a4407d831f085a0c741a5439f889619f20a7c14f09f629b214bc4fb052e16821a2c30b0671033616588ad01990ad61a2839f056a0bb2373c01715c91afe124824b0dd1161602b839a85931afc373400f8f4e003c26c843f08da0b242c246e782821eac4bd458589b22ccc0d385848d7f069c26c843f027227b41858ab88593003c3d384e3059210fc236814102721eac55c897b061627b2164c00f0f4e138c21f846d0d7e163c38a81a70f55003e3d386410dce252c00787810e521e0c468843f0f4e27f426082c90c2919063468072801f1e9c00786410dcf07f412689b68c8319043bf89d70dbe1b3c5aa446187b602ec4f8400f8c821dfc4a587790e22275c37385e1001e08e413a8902801f275c37385e10c82252c007872503fa1c4421f87790f4e118416488c1028204e455c80090616006402a80a5043e00fc13680710df6078414a82470545275e320894b0ee62de43bc49b7827e10fc4eb846c8c831a34320496580e20022460c1fd08da088422084431711118623088c0902f10dc239438180020e02320c555129610fc2bb82950d761f9c2d0864103e626da320c6bb0fce16844db89650d7a1b3c40b827b13fa1304320463b8ef62b3431d494b92961a3621f88ca8afb017c2be46418c821b8413285a102fe1a324a5c49d00e524b613d81f304c91fd60fe88cb0882110c22e8b8916151e9e22f80cc8ef72b341ea46e388262a8235fc43f093a14b433c84b88b0b1eac58d42c986260b2425b835b0a3515f6566839a8a07049c23644ad947a0eca22dc3110a0612da1b4c39515060e6a171c017152d061e22084430011049e0938333019a061c248877b144e0f8438486e307b60da417185b10b6615844fd42e3819a061c0938333144e1244384877b07b60b7452d855103e2026c48589d507be1e8c0bf8b93164209d45b14187830e1dec371891d0199061e093818707be0ccc22d82e2830f03343bd812706661b8c22d890b030e001415f83db01760da405487fd0f1a252c27784ad125a1fd222dc6bf019b15f406689f3024d03363bd86e308b616143d380cc8c872d9c0b2446381760f6a22dcb51057e116c2be877b05960f6c04d8b3f03e21e8c0bf88cb0e6e155435e863f0e2e09bc13485430c8503365a88005024e16141f282bf0ef60f6c054802108b6146c2be81270b0a2d4423187ab019a1e8c0ce85908b0b2d4415f857d0b0923665be87808c8723643954585824e1dec54a83da8afb1dec09386e305960e3c1f08393159a0f7c5788b6f0b6228842d9856109de2e345c38005057e0b041ed8551094e026c1b480a903e2037404987a3001605fc0ce8199033608940ba814b0e722e3c2be87710e4209fc32185848afb10c453686990d221b3c2298ad30afa187a5c7c71f118a190e3218b6c96df1dec0938b6f07c2061c00282bf05820f6c05480210a352dbe578849b0e12049c19984a114b60e3c49d881f00e52d8e2b98ad30d9a18f41344af196c6049c3bd86e316de0f7c5784b6f8dc62d8c3bd8a2096c7049c1c7877b06662d8c5c6890b07592d8e09383df171a2b341c9818709521e343d184ef03362d2c3fac7f5163a155435e86bb0d9e1f9c4628a070f05289e24882e28ef71dec5b7840d081e289c5b1812707a20ccc171845b0922146a3bdc12707be0e3c5138b6f081e2d8c1998b8d1216296c1d885510b7e2e3a120c70f0ef61da439186f9025609040694b8f844e15aa5b7c12706662e541718127171e105420983d108b62dba5cacb8f024e2b3420a841307a225540124b8f824e0ccc5ca83df171e0b8a5cac3f517271cec5c8c8b30e712e3e5b18a27024e0f4422d8491128212da5c6c2d7030d2d8e51386e3171a16e45b14b8d824e289c24d833305c60e4c25086a100e52d9e0e48b66944f061c1608007024e0f4419987a3144e06240128415171a2ae4009819d07e62e3c17185c10fb92e3e49d8590971b061c09383d1058206245138025082a1e3427783f507be24e40fe87f5971a1dfc3938783047e1fd25c6c573118a1b4c36688170fce15542cf878096c7104c20a87f70b5d270e00a89c290bb21745b14127830e0b0415f812696ff1c6409587049287250c2564b67838606b2514c34f06ba14ea093c12714522dba4a5c49716cd22661ac8765889222622b2c5011295146e25b81890a35061e5a8818716fe1c2416e833317161594384801506662374371823106d21d92071c0e3010124fe011893e97172da41cb4b89954e) (q (ReplayFast.packedGroup 6 0x2dc03148f7877229fa062c92d171224b41dc80c50e971d2c38b40c5925a0ee447b856305c62b0c0fe821f018a018c0028a5d00fa0fbc17d87d7039e008415049c18f2a0e824bec1f30bbd1c7638d871d0e4d1d2e3a5897d132f1e0c14a8a6492fb07cc2ef86ec8d97187c36985f706de1b2a496c73b17261ce247bc00f11ca15a23a5c7490e961bbc38c88c5143a2792472c25104aa01ca38ec40111650dae3ba8b990eed038e19b832f0a7d003e00780e306d61c741ef855f072e0f541ca80b70f3a049a1b5c36b001e038c2da89970b61219e45387008d2f2c9c3a2436b801e0dec1b5457d80fa29521bdc49f00e61e9c1bd436b801e15f41b58697073a215c43346e78e3e1dbc3a086e70de9219e39d80770fb71d0c3e2c7210dce1bda03bc4f10f8a1c5c14a80770dd91f1638c89c113ce281a34bc7310afa0dac399873b0c6f13c438b872b08621cb415a88668afb003c2be84a10e691876218897c8afb0dac03944598e0618dc38b436b8e6611645ce80e30eb62d9c53082df0e62038c007873b08621d6c5b381fd070213c450386e10d261a6c23a814b0fae1a5c07482a100460dac1a284c109be239456d4345868a168222cc00f01c61cd41c0c5bb09ce1eac56b437b893e094422c88ca81c71ccc07187a70301066e2898024830310fc0cd861481c7003c2be8b970e72038c3984167824a0e02071c7c5171e129c07181538e5a130c21881670ae624cc36986d50d9a1a4c34d81b30c7a204438b81f3024a04b42fb837906f617342e486250c3a054c23b8475068e06042f9829312591f165c787348afb15f40718b8f0f8a23da094c69b086219dc1b785f703f607cc0fc87010b921f6c0948b3f0f252e065c0874491ef1ce422ac7310e6a130c21889330ae6115436648c194c20f4c2a88a3d089a297400442e180420b823fac7490f061bf439386e7852a01da2becb8f0af9161619b84ec8afb1ce45cd873a88bb190c59d8236883f110c20f40a9873e02a417f40e38fea003c12881fd11ee1e9c24f857d08b21b9c566801914a216141ca83bb051a087409c8a5500120c24071445988ba116446048f7801e23dc3fa4b9f80ae002247bc1fd04a224f4553893916b60024431c58500ae218c56647f5801e2e7c24f82510fe907fe0ff88f68f8b003c5c4855f095b16c42d684ad15221f125cfcb9d173e003c49e81fd0aa2112c0048a5d00fa28f417d87d707b600840b68b2916952e7e39c8b8f001e2e74398825b0e5a15cc39588610e692e76553800e90c3187c36986930cda204444d811f008221825cdc73101b21cd25cccb1f11652e5e1da8b88972b043c0044b93856a22ca5c7c00f09361b6c2508b8d954e01ca5c4cb89075d2a9e128893d03fa1a842a88a5508962a9a5c4c3ad147a2aea46ac4e911a92aee1e98abb07b5029e53080a707a91a960ed84f50d4904de275813708d92de609f8b4a94db0f7c536430d853a16ca054c021000a0c3405483da95eb25ec1ea84a5834e02e400c400f801e070457a84a5087e13643d3846d059219e43d1861495eb003c5bc87a709b210fc57a846d0f5604fc4bd828701720f525c3c07f00492df638f84310e412de60e084a296cf1eac4fdc58b13f52af6137872283cf0f6c0f380a69257144c495499f86b62af24a5c43f0aa21a0453082e308c1066e23084dd133e066c3d1446186262984230894a95eb04f44cf4a2187c22b344f8899f033612e2371c311033d1ad60e988fa8acb0c4435b400f801e15942d886530b59025e06f80e9012d15960e085c283d30cdc1e941c18e6e07a40078a21082610540e084e30b6e223c44a87ab07c6068c1b384a98fee14ea0e0c00f03d2159421f850109a212a437181c08acb003c51081e9093a1e9c297852d081e1054209843f097212dc196831307a22d9c2aa86bd0d76009436786730306159457a86b496cf0da435a4a21801e2d9c5104b7182822b341b44b67801e2d9c0f44b6f81720a325b3c7a716ab14042688b54925b15cc4964b6387aa0e6c0728b2896ab10fc59584b9022211b2231c31108b6118c3cd4b5183962b3c1e886c0966716dc599445b89aa116a0f4c1e90e6d2cfe201895c88ab1cac396871706de1152256c40f01d2039425683da83d307a426984c10aaa1ce4590c6bd0d9e24ca536c3d516520e6a371cb3308260d9a254c015002e29b20f4c4a9001e140459089b70dc6223c3d583e303d20d9c29d4b338a0216b2590c00f0b6e26da2bec0130af92c6e35e8b0d8d9e2ada536ca6d00312bd6004805516e2002410083d5007e0fd4207806915e2184c3954af1918a1d5a4e8c9d10e912ade462873894db0c2c55b41b38d3a1aa427a8a6d0366149a560c045060d2ac65b4839a952f10c43e7830708a5219e1b7886695071cfc1cb48678aee219c4c7c577131d23561f1858e90d310c44344831847e1c823adcab114991c465608acc8413082422b41e387de29e4004400f83c6003c25140bd817a02fc10f462f805a013a1bac37500990aee15d85c68b3b1d6c58685c689f70b9441841e383c61cea266c6d3118911560f985f4870b0f7c36042998d2218cc1c2866683c71cdc54b8737001e2a0c38882990aaa1af431f876703c60fd42bb84d307a60c2c2d0871f052a11520f1c5770aaa1b1c2f086bb0fce23543d5818b080e10140b3851d0b3a) (ReplayFast.packedGroup 6 0x18de21c84370862150413a85830da61b5c33686770d12228c44d8613084e00a450686688a7b10bc38d871916fa00940d7853d0e4e16d43a5453d8872151c2a082750b061b4c36b866d0cee1a2444d86130742100c014879484cf1db4459876e8267018c1fa802f02661d0c3a8872104ce12a649f877711fa035e4ad86e10cee229406b42678e86018c1fa87510e42099c3ba84758b6a1d6a099c06307ea00bc3958133095224fc47e853d0e361d643a98a6b12b613c40a586e10d3611d229ec4a900c624fc47e8717101601a41b783f5074619dc370895b0e7512a603184a900c61054209853d0e4e009414e8a930a6d14f6396806307ea099a29bc68d154d099e1b78573118a1b4c36b866d0cee17dc34488a311360aac0fd81f912ba10a42e380fb0bfa0132099c0630266099c1c087f684cf24fc47e83f503b2202c03482670eae1e0c14a8a8d0aee2a2a133c80b00d224b41b783a3161a19d20ecc71d0e5104ce4848062821b094c581402f805e1cda062c50b0b6e2d4451b402f91820fd41e280c50a82151c2a481330e861d440ec826f09521ddc14a895b107e1b8436f86770c7e035c1d0826704ca0adc108802f021a25ca0ecc1330ea21d0c1fa87750a8e150442486d303b214dc336867707420cfc4bb41338a7a24fc218842f07ea081c099894100e618dc496874f0eae127c26c8697022212e231bc53d040e04cc03984310dfa18dc24f82ae8c6f1dbc31b87688dfb081c039872b08620fd42df86fd10fa252a37ec5370df904ce29e8431040e1fdc1038073094204cc4a5c76d17261dba29ec4150826252c29e474b89b2145459585ae8a7b1cac1fa872d0e7210c429bc5470a82187c0ec86d30cda19dc32b83a0866314f419885368cdf1b7c4ad44a5853a04a62dc850b0b5d031646081290e561d2c1fa820712ea129406287530eb225fc33740c586de031439d497f86f60aba4bac8c10e96104c20a8739129716d447246fd8eae02cc37e487d84be245a254c5b5082a104c4724129918204a43a583f5040e12a403984a110fa12942dd8616894b1d5c252878290fb081c4cb87f780e616ec47c44a991821d2c20984150e7216e436083e307ca1eac1b3881b112a068c25444558b7223e2094c74b0e9204a42dd820711f201ca094c12909361152094c415082616ec1fa8741129604a4382887d0982163c44a87f707a21eac0ce8ace825316ec2508128929716ec37780fb11f21c1434589cd0c7124be3d88a968e971d2c395492d91661d62484c413082a24223a5c74b0d7124262dc88e5951e00921bcc37905d219aa46ac04b0711230e263812d0f9d2306031873690c32d741d6485b8aea25fa2bec0030af9215e12c8a128be3081455545e39622178a1a4c3490be11e8e3d181e68afb08142be4151887205423ffc43f1441118e2098462812715d43ff40918122024a2c0c1f30b0120562f189748fb707cc5b64715925e298208ec443023904de2218136874f0d641d346cb857e28fa0d5c1ab149d1ae60f9857313ea230a358c29301ea2052357c5550d7a18cc441811f047e1b1c2f083230d861a7434881f304de18b40258045037a0b9c34b874e85cf2b4454b8125098a0b342f284f305ce171a34bc4d91345177e53c8155053a2bba212c0f5084a2702201c4030acf03d4214415189ea054423a41bd89ea06f423a42bb89e61e4a008c04506de25bc5688125158200442f28663057512b64fa861e80ef07cc2ef826f048a1dfa031c00f00c61a5c03b82c90eb607f45538b67118101de256869717120ee43ed85670d2e2e241dc84ad0baa0e7403b46a18e2e279437646978ace018c256800f055e1a5c39a87330c6f18dc39842af887e136423382af08d11a5e00780630d2e0b2621f84d9059211a234bc75b0ace07f4553855116ce0f4c192828b09620d12256c4ad0e7519be3a886370e9d175614a86968acf018c2dd800f0ace242222ac5bb0e2a138c22a858f08821eac0d381a308de2c5c29f456787c60f943d5881b0b2213360d183518a7e0d441b344ad80c616d400786170ace12b41df445591aa138c42d4453875e10fc268855108d200f4089800887e704e45294133826610fc268846708d20b6c2ea40b384de07cc024823d016504ce21f84d108ce11a416d813d02662ae2157c2db02cf062408884bc8253097c2b440b793ca2664415406392961ce409482510e6204a4007856d016e018c1dc872b0e661cb439a857310c1018e09481fd00c600dc1ed82e306522b0c55783f2825302dc0b384530252215c22982af08a9114e11c87710ece1c8422986b104be1c32094c455047204a43a7871f04ea07cc33786ae8253115412b8431099a1c8c38d86b904ea15cc36986d70d4a2764349868905a20b3c4088255025113362b981f30d9511563a082551701059e22a8b890772059c229c7430e4225f437b416788aa2e241dc8167055f13343368717145e1bb20b3c455073a02dc1e287410e321d1413a8573098610c43cb81f30d421b4c377869309ae17dc11e89871022114c157816688ab1ccc05b84548e970dbc39640b78db602da350c00f109502de472892d016e003c2b683b90e9512961b780c592b6263c36f40b7818a02dc4964037806e087c1108b2f094902de007856d0772018e0fe83d50aa200dc585821f0d4204ec5b74037806e))))) (q (q (q (ReplayFast.packedGroup 6 0x13e1ef8b8b07820e0c04187330e6a1cb438b80250aaa08fc13781f3035e1aec36286b10c5a19cc344895d138e013c2fe85ef09e60bac3e9435f801a023a0f7c805003216540d3846883a3047c5a0415f8e4209ec3ba41438286103c48e871502be07440f7848f16aa0e3c22941d18286057c2228463081e247438a8b5b03a20f8426a8b2b11f507465b1891c82bf050c207815f03a207be48e84450f360f545b180e506961d2a0afc143081e247438a8b5b03dd050e286844502be050c1b683e10ffe074422d85bd06bd0db60a1891d0e2a1434222879b16c60be41afc34b090d050e3da850d088a104c20a86ad02861e1417c8b53069600e41cd415f888a057c48e871516b607bc23182f91376090614f882083df24745b181d18a1a16b403d81ee82bf14342228413082a2b240af82410a320742120c50d088a090418982f9137620840e48a390a5e12e2120c4450f5a24ec0e58a3882bf104c20a815f088a14343568ac900f60d7c17c8241000a0c4c4e1875a86bf250c245424185f20af412082808697117c09342fd8b6e0e120a1c413082a057c21e814305ae0742179c63f110109061d382bd05862da44e941ef87be170a0acc44705e5050e20a841300f610f42a9846b09162dc40a18ac90f8e056457341d58d161c1a0e8c413082a1faa0d6c0fb0de9066e2dc86508307141c3e1407b80f60604222850d0f6a18040048313128e067c54784a5159a16d42a68ab08303080c58c414782b62bba03dc7f700f504be5ac86f50cf61c2a03dc19b0b6a1ce403d843f0c0226e40cd812f0b4a1e14004412f887e18044dc818101530b5c004407b9372066c2da807b047209542b18251028e0a240548413082a16943478b8b159a0f74356854f0896296c0048399004a010401a845d0982160438b40a9833616d412889b904aa051c2dc85630472060c0ea80a905962d6c3848005127215341ed87c503e213bc04d8241025e2df45a4871e825f062c13f8ad30da61b3434984d70c7a082c2b98b8511021f6c148817f020a272c3d186250982186c489834b025d02a60ea819b0b6a0a242dc839916121cfc30083db096612c425a85b3035a0a740f7407b830626e40cd85b50b721dec2b6807b082616a42d2867505fe2a9c0548709071e15341ec8009146a081452a40a98512051c1cf8009040a2954117803507362b3432184c112661b4c26b8b8508b21cc203dc19b0b72060c3bd856d137218140e88aa70c76005c009836d01520bf41af8009040a180452a8abb00f612cc186802483a3066c2dc81830ef615b430289b903a207f4431878792720022302cb5b071e29820e8c19b0b72060c3bd800b0bbe18ec00b801306da02a417e835f15460744340860500111dee2538675001d060e0cd85b90776095c2b684a7001e104c20a85a90b4a1a3c0128b8b02ae060c56646e984761ba233ac413082a16a40128157046a08bc102893683cb1a4c40841d58ef62b3454141d18b66003c512802503a219d20c1c18303ca0752388c3bb14ae017412e8711077609743c381270ad9066e547819b0b622894563419b951e0a7c405819b0b59202e14f841300491fde2078b968fe70eec50145118a22292a2b2c50f0ac91fae17c848a8f9f056c12a89db121d071e03181c7024d1f161898a988f5b144425f451982c6111c244415f800e009417c851902bd02f605e80fc8a2f2dcc3a242f38a2e0bcc243456f8ade22f42cf47a786b20d74243476f8ea62c941d041c7866a289a0e1c1c7038612223adc00906261ada3a5c48b10421f24244448b89160744243472986ae0d4c24346e789120d6c24546c9947605f2323c56f0b46213449146198ade29c22a9c46b0352119a29fc25f0d91018e2a980cd081e018a28dc07904ae191c4d0436b918a1dd2066c36b0aa60334031840d082214dc25087eb0752146a1b5c55300c603340398411081a128412a836b0ad914d629f8535038e07aa2eac25d1095115e30c812e83a710c43e7845709820b2c1a240cd819a14dc03940cd819a16fc2a980630822103412a802502ae074c1d4856a8a371fcc410880a819b154c28d8b8d0aa6018c208840d04aa03341b5c3a91542074e11982350a9e080c10282a10396074c1b58008819b09542a9851b00c610341fa86fd0ada055c39480cd127a07f43f98939045301f400440cd8dce1cec2ea8229019a1d0a114c7c5019b15dc27884310b3e1b84349869b019a11cc172839f07622dac11488608e5301e408683b10396074c51e82c5097d146e031840d0d1a10fc26c82af0aa2146c3d3820307a211b43d681a712f51c7612a89168dfb104459b4675838e05ea323c821046517fe32385828aa7154c017453d8b722272264c1f50cd112a613f899c88eb0954364442585d2205a1c0c4c906ca27fc29240f781ee10a21bdc1db0a4d0dae18984be84cf109421441d98ae615dc3c1413387a21eac2c3895481af24f40a2402f8e6e018c1fa802f01ae1d0c3a8872102661dc4254872107ea104c20a8025035e11d43ba88c50da61b5c33686770d12226c309895d0806109c214802906c603ec2ff413380c60e04484836a81af04cc2188063005e14f40ec826701ae0dec16440d7927e23f41fa87410e9e035c3b7426780c610c41fa868d04cd07660ec897f16f914f603183f50826105429e842f1195) (ReplayFast.packedGroup 6 0xb0c17c4011809e003c031803b0a1a238a007c73700760044007899f123202cc0078011007601dc2898311152220243cd8a250136161c14780c5097605fc2aa86bd0c7e053438b400f80ee00ec012800f053e0242007c077004a0a7c01d80a7001e013c157803b00ee0044053891909de009403f87e305ca0ebc02785550d7a18fc2d88111058a28f41e183db097a048c04d817f0aa207c439987e50a822df41378268822312bc35540a78076029a065c07f0ff900460088736814f01dc0ae4011807600440538513144a02ce2d685c30622144c02781990f360f6c17180a509aa2ad2053c03b00ee004447d80918b6628542d84011814e004421f84d91255004601d8077014e031428985b31666013c0b1800f012200443a9874f0e361d4421886ae8023155435e87ed0d8e178435d86730d861a7431986910d8a00ec03b80c50a2616cc147833b16660f1405980cb0ed21c8c55e8431047e07cc15880111105032e19d85130b660a3c06285550d7a1fb436385e10c7e18cc1e28717047e07cc158826f11060c8c5728a170c5a076c02282cd0f26041430880a304c502ce1b787710ece20c4390896f0165031628983110b6616b438a86810042032c062879b07b612ec2c58b290222088a065c3110a26008437184bf0c021eac088885d164502462aa86c70bc21af4319828f0e3208040658143047e07cc1378ae5023e094c10682a503ae05dc02080f1045a0ef40484163814e144c01d83110b5a111440c414d83e609bc13141438e3224c437740a78e5a00ec03b80a7009e057400782ae8197064c38c40a780ee23ec05340b386460ac42658ae4814f00ec03b85550d7a1fb417e863302c613bc2d880b30196050c0538614828701dc01240cb8aaa1aec339810d0d861a74212836f0d7a18cc3f6815d14c2009422581430f56032c172889b0316232c1d2847308f200a45be814d0b8a220a059c03b0b6201dc0ae80250ece05a405980a7889a12cc06280a703ce1eaa059c8ef11962e143908a790166094c37b41698896228c465872113f2220a0b1c03b00ee23ec2d9415d91f624720a1c8db073d04ce0288b78821b0bac086412383fa048a094c15b15cd048e03a82c8821b0ffc31040f581f61bb2062c4b10d55021e21f8a5880ef00ec0e0405584e2172a01dcac90076013c0318055147216d409484450a2a1054209840f02c6266c24484910ac20be43008ae9062622b40a181890b0a2372038c4450932144202ac04f00c6111428a8413081e073c0e589bb153a12fa01dc04f081e0c0c01d802f05be013c2078303005e155402783f5081e0c0c017803b03a2015414e80710a3a1af436186bb0d8a1b1c16086910fda1b3c2ee86730d12178417282eb05d2184c034815d06de0a741a3895d118a01a403b8a9303fa1a3438982370eda09240a5896f02d226d4091407780d206bc393810d00ee0c8c305407186d61dd436985730bb6200c33686770dee1c8444d8613049e2a4c020806915c10156027840f005e013c4e8403b818a103c396804f081e0c0c17e8245087e11342258009005e1554361869d0d7619cc362860f0a9e0a74547813300760fd420a861300d208c407a824f01fe25140f783450f3a16240528055019100ee21f854f085e103c1fa804f0c421d4423b814b046e01a4038803b0de20f64043828b064a12c41a2871a848b0bf418188cb009e0fd4207802f0aaa1b1434486c70bc21b0c34e86bd0c661a440d7830d01ea1d44173875281eb0b9414e85550d8a1a2436385e10d7619cc36186a9035e184c034815d063a0bac1a3810d01ea1c8c55e81f306460914305410d84722c0c4b040f5835e043419180f4821b176c30540f580d203d4149806d08560a9c37585230a420434433434786de155435d8673004e271c004838b05960e7a18ec5550d7619cc30980690d8e178436186a9035e1dc4418872104de07cc05983230c5a1bdc4e3810d0c161c341b1834712d10c362aa86c50d121b1c2f086bb0ce61b0c34e86bd0c661a443b786210ea20b9e38d895d047e09bc0f98883064618b408f804505ce1d3c26c85030d2d0b9e21882e686071cdc2aa82fd081e1cb435d8673088a14541fa862105ca266a17ec04f0e550b7e4688af085831af435d86cf0ce6188457842018e8e1d0438c898d0e090046008862c83df0b0416f415d853a0574101823683831454186412f825e1da20ccc02106222a620a1c01500261adc276831310dd00e601c800880f70c74213404f80f61cdc4db8143009e003c1ef81991372029a0ccc3df14da29845ad82d915ea1a5a02bc43706f1013e03d8737082610542aa802500f6103c35e86cf082610540a1804f05fa07bc39c83030a0207040cc89330982240c004820100ae0e5c1e0829d00e20b22181ca7303df013c17e8717163621aa0e9c7210eea2c84435419987c22b341ee83d109aa0d9c25d81990a71013e03d804f0e6d07462e18a8e809f01ec20a8413009e170c472404f87be0f3c1ef894500f6103c0a1804f06d207bc384873316d22e2c1e085550d7a1a4439881d103a50b26127823083df0d2c164404f87be1054209840f07ea050c03d804f06160c0c1e0828100361a3c21f897b0696030c0f7430380f6050c1fa840f082610542d2804f06160c4c1818709087e136433f430393a6014c02d879d0605)) (q (ReplayFast.packedGroup 6 0x12641864149893209540a44139877604e218ec49904aa060400581499392052443a430d84aa056c4e48875063a05260d08148857f0954507425f8186069c10d8286848f097c0ae412b84761e5c13f812b0da5084e3d286ec8227044c37486ea822708f41238700807b1b4c55b403b8a262e0a01cc17b01c610fc26c8039092200ec031868d066216d42af803d09b210fc51e806b136212da01ec3ad076203ac23e842106aa12da01dc03909220ed42fc803d14a20014368803a807b124416b8189007a27a201cc4d902f61a5c15f82af076a15b42fc8213022600e400d830c82f7127c0bd82bf8882136434b8467057e0cd20bdc17b02aa002410285f882f7127c47b80e304aa002c0bd8aef038a203c2f8800882e3111451c850d117603b40ac88991291053e0f985fa81c7053c1b4835f02e2125425080e30b761cbc39585790f720d9a0f5c59111fe0d1a0a7c14f07060da41af8171092a1284071872f06d615e41b385bb09ce2b5c12e87f906be05c425081fd11ea16340f58347065e14ec284835d0d6a048a1b5c14f0ff20e0c0b8849506be1cbc1b484a101c616ec2bc836b06cd053e1af872f0e76053c37682c901f610a434182678fce01b20a7c17106be1cbc39d8575092a038c25083690b760b24399873108621c0c1b3895b10a61b84372872d0cee1a6c2fb868903ae053c0fd81f904cd0dae1df881e86d30d7c1b4872f06e21caa1b4c369076a16ec0718171092a25ac40f80050ad60624113887b0aa223fc52d436986be1cb41bb872e86cf1cc438b87030c3a1cca1afc171092a16ec1c28062807f00fc004435d804a056428587c282e3134c0b8435186be0efa0b8c5bb0b1e16440638171099a00620b8c5bb018e005c1978535113a0a1a071c5bb0936138c07185690b1e164406381a300320ccc197846f02e214d2071c4e3093616ec2c780e306a10d664838a2a869710244ad41d783ae256a19dca91151e22bc012433186620cea1a3c58f07da164202cc059049e087a1a2c4d9149a1f743e880c700750046275801086830d740ac433b887e13643ee858f018e00640d381e90c610cd621f81668663137c2c787c1066601aa195c35901d60092192c25315fd0c7600384490eb90c3621f846708d2059c33c86cb06ae12e2181c4f30cfa149217ec4b906ae12f2179c353097d0b463cc8ade821710c416782d10d360dc42ba882f09e220cc2fb859f02161b7c3328967079200c41a0866081b31cd439c873101b21cca174c4f114850b9e34887ed125d0536336814d0e550b8e21b89aa835323643bf41458352051216fc4450a1a04a44dd42c987f61cea160cafd091a208407688ea84c70ddc13142b582b6125c15a40bb90120c4420683d30176143c2228635033e116c3ce8584856b11144df42b18eae1d34378871b0e0e15c44248a1d09510a4e55a85b28517093c4d042638812211c5164129903a12fa08ec129023a056c3c487c901d208cc17a868084c32b3455840ff815e032607f80c882df094410f40f38986247a06dc5d5017a2a240b7800c80db0fec4ad406b89b210fc46b40438af2027c0798293081601b417980da806707cc1bb80a100d6010c4c380330c710916271888e840315ac422856c83df07f44f141d1866207440d240df8ae220dc42440bd84ba07f42e889a101be02f20f3c49903fa208c57c87ce823b1e2417a815b092610f437381290be20024101890d023a2e1a0d5c1ab018e112c0f341e98356031c225846d03cf0ccc15f87d50031076e16b839b035611b20ebc9110dc90666128819883a30d9c00b81ea835f004c1f8419b87f622ca0ccc199033501561398054833312540cc419b833606bc0e5c2b50e7506be4458739033622cc39d419984c20bd42228b4e8327100441587d90c41050e2ad800f01bb03740a1873c81bb050c48a40bf91521bc2030c0bf01ba03f201ac3b515ba2cd42da83b50ac2126401a8079135a21b40c483590da20a0407084210ba224140b78234806b126459a83b5006a294400289fb120100d659a8561006a07f403089010b1611ea030c3b5166a16d42b08499031201f403f8061075a07f4476805f032627b40cbc47b0031064e19a82d5024e00242108a79004623f2030c2bd107a002401182a114f100d624c8189093e01f401a89d5121600541f3806111d900d61da849f0e12064c24c818900fe2cd42b085b5006a11f42108023032e0e5c1f385870f1a0b720cbc07d0016018400a801305ba296c0f6800702921f840ba419380360f7c4e24189876a26cc3e64035894216ec4d7400587322c2401a80050f9a2dd41d84177898a299a095c12b098627820b4c5a91609058e0d58ad882bb12642b4409783fa095c02e83bb150e15b40b68173045e026404b80bc82b310740078422829b0e240a1c37106de1d32060c05f04ba0eec06080988273097c507411193722d82077c54f1685031608c854f126a12e419584be816709fc0f08a110545029e2c08724813716942d380ee80ef003c25f8119128e2acc011801f032d013e1d683b1082e106401e8009004a145449a403b887e27c4236814102722ae4194801880230504234400f809e00ec03b800f00c6004404d815c8023003c01d804f00c6060c0088077088a0574188863503d2159204dc04f00c610f424881590dce1f2c3008b948123) (q (ReplayFast.packedGroup 6 0x6a215ec2c30a560af446342dd88621d3a164c7a7065d0aee31281b8856307f45448a1f13410abe49c8b9e85330d8c1fc842684f309e40dc428b826e29ea144c3fd0acd0a0621a81f90be906ae1cb839903560b720f4c4d90fba25c42c781e910e107c62a781f10f6d079e003844d03cd09fe26188de83cb1b9434486e10cee19b4451864505561ec426487fa81e703cc0f286d2828301740a040e185820d7c2e889a90da2038213ec19d0975079e25c84bd06ae0c520d0c2bf03ce056c0d083bf0a9e022444f41a19392079c0ad825510ea153c11781a1144501d612e807484f71cbc1da83b90af61d8c164872b0dda22a434386850cda1b3c4f58a190b061c5c08ec0410239071e53b807282df071c0af82f5073d0476136816e8183030408e422184aa16fc0ae414183b605044068399043e0b5c5a641db8442076c112416f83fa05ba0edc54f03b62d3209bc901050604da0b1c44302c504de1f48901100a050409b82230a9e2d34130c2d708d904de480814107d220141c9846d026e058a123c3f712f228aa120c3f906c2109a113c4f50575082e1a28330840b1cbc38b872b124a1bb20f3c499105906fe23b81bf08e506ee12789ee82e30ed412b8251000901d602e83bb00e900b601681ba823b079c18e40c184aa047204ac38d02e101d604a80c1117e01d407e407d81d201f20f7c93d173d07b624882ae80cf0ee403341d385ae18520e0c229031106a60f78b7907e6058e2208b9e824f0cd40b18a4c82170954100405b87f60dc417486e10cda042c1c3401b8776016c17b83df0502006c5c5879d04be049c34b870883271c440314111824a044442741878a8629ba0afc4450c2904ce5a682228253131c13e812d13b904462a185470a960a62075c0eb15ed03fe2da85ae81a721641a440678582019a027c00f009d03362188302816708ec05940bd8a1a02f2057c577052d01660fe8058815b07f414540538a1a22aa004c053001101460288008804f009c0044003800602b2040c003015d01f6001808080ef01dc20c8417104201f203bc077048201f61f780cc80ef01dc03e80cd830e232a03bc0770016008c01081ff03fa0ebc5798a55027e08741e189170a7a157c364407783fa0a2c03c8a89053e0a74571895115e6107c0b2813300110196011801f02b20702017c4c109b200bc34680a700ca01dc39785710e7101de395807701531cb41fb872e80ef275c39c80dd0da619b436b86890cee113c213872d0e2e0e8432b86b880cb029c03b849f0d1a00bc4f884dd09b2134421f88f70e7215cc005825507d60a2438b82750aa207c4102806501fe007c0f6817d023e082c11e86ec814f01dc5408077087e127c34684d90f7e1544102800905ae11ac08f87390e2e1bb411e80d280ef01dc32040a592a20eb203bc0a509b200bc03b83eb0d1a27c4053833b0772158c2be82890151029e05280770d1a00bc26c84d1098210fc3df87350e721cbc48f86d30daa1b6433686a90bc21c0c395871703c208ec587827f11620b2c2af89a4814b136401780770982029c05282570e721cb4006872f123e1b4c33b814d145601040348094814b01dc05384d109b200bc34684c1014a1ce438b89fd04fe1b4c36c866d0bc2145c43f86ec814f0cec26c802f00ee0fac34689f1087e15444dc8289040a002405389a50ac2019c054c06501fe007c14f807f1301029e22f82bd0ada089c1d8407793e210fc03b8551076a029a03bc0a90d1a137421f85511372081400482d7134a157c03b8513095e0bfc20d407780ee16bc1878aa2815327c421f8551014f26e4368820501510296158875280e322e43c3402f8d1a137421f80a509b2029c066802f0efe1c943a3897d0df500be007807309b2003c268802f019a10fc26e8491025201c40128111077e154420884610d0104462df87de819b033408841298622143c09486e68223003c03940cd814e00bc39b84d9001e13442df8246814f003c26c802f03b2137426d843f014e1e0c3a4807314921e24416851106b600943fa878905ca056c129811d0eae064c1478324814f003c26c80cc805f003c26c84d1005e13040e980a7019b07642608790814f1e0c2aa86bb0fce2dea017c00f09a2137421f802f0ef20334052c2610f7e23ba017c00f09b227c401780a500c61e043b984f10351029602d83bb0e6d00be052800f09b213742608063005e1d1c3bf87810ee62ce439286fb09e2012413d856f0c32029c1fa828f047211840f140a5801e136426e89f109822b3413080a505be044437e89bc8223003c08887750eee057c58f82950c8d0446007873b001e07641b68738814b1374130800f09b227c4011836b05f6044449f84dd04c227c456680a482230ed40888b1486db13c41b686df0d9e27f438b436d8b3e0fd4052c3d5014a1efc004436b89820b7e3bf87810ee613c454f426186260b5c130419f873a0fdc1b5877c817b11140cf82de80cf01e412b800d0afa02f4033405b80b60f841cb436b801e1d7a1b4c05d16810d7e03c818886bb0eec2b643478e12153452284b6866b29042c942f787760f7c00d805b1325082e41c820a8583095c1dc89a90f160bdc19a80ed0582153c28d433587de0cd2160c3b90f160bdc4d480ed0a361f24101820505810cd657e83ab12190cbe076874a861b04e415f800b076a) (ReplayFast.packedGroup 6 0x2e7a05fc44104c102f6286844d0f6a1d9408c82f3018902ce104838a814f201c19340a592ba2534215409985b20a2a048c7b31202068c43c8aa3010f28a43de408585460344154408386ca233203bc191031e21a2027c2d905ae003c053843f0aa209ec027403d8e52024201bc71b0e9e04ac383403185f6130c398402f81b200bc01b80310b520252018c0d900ee16e40178031006e00f41608383010612640d04083806200bc01b80d9058202a412b800f0e5e15c430f800d070605641b886d30d9a1b5c336864f0d120e241e4842900820c040788099017a0cac1a8407781b228e4017403d8582095c2d283410c2e11fc5804037805e0364286802f01b200dc551882501b200dc01780310582051c22280d90b721cd4147800f0e5e15c438180b311961c5a01bc5b301b100c601780d90062121406c802f02c200c646286d70d1202a405f84290da60214376402f805e00dc1c183bf006100de13a802f0e5a1ccc04180a901b2003c397857106e20e0c50d88b70da61b343368677029a193c1c38613021a271c1e4831b019e01bc16f8608806309d406c802f0152003c397857106e20e0c50d86d30d9a1b5c33686770c9e1a241e68037007a17d401880770e2e09440a688b7008222a40788b130dd901de22780a903ea1cb445182ab00f619a201ec037089e0364017800f0e5e286c36b868901521b4c33b866d007a1c5c39686210cae2a6a01ec02f015220ec4c186370e5900de01b873501b2003c397802f015200f42b8837114361b3432783c90dae1a24369866d070e0a6403d82ad023a19742fe403d81b2003c3978571005e02a41b88a1b0d9a193c1e683c90dae1a2436986770cda1ae416e86211536084415c8656806f00bc06c85b9103e09d4054800f0e5e21540c0402f81b2003c03b8037005e11542dc881f033100be06c803700ee003c3978371005e00f438b80df042500f612a856d01b2003c397837104ea286c369866d071201045a5832f02da1f5c535822915460a7417880a4805f00dc03b802f094e20ec043403780ee00bc06c800f0e5e0dc42bd813f0b7200f401b8aa7010f1c5c06c800f0e5e0dc410980870e6a19c426185e1165a04ba01ec1fd0e2e00f43368212806f036409f85630b7201dc005855f0bbe003c397857106e20e0c2bd819b053a0a7c30f8aef0da608b43368ae304260e2438b8041006e00fa0cdc13f0ac60364118822f00fe0ea40ab8aed004906660898198827f0cec06c408781b2003c397857106e2084c33686d30afd01de06c83b900f2095c1c186b300ce05a44d4402f869e03641c1819b047200bc03b813e805f066c06c800f0e5e0dc42bd8113093e00f43368387005e021a0cdc19b01b20e0c03b8251027f07fc09f81d0833703640078199870608120c0c57103020d0c45b418186e205762ec86ec81830b04060411d86e21b4c36686d70cda193c3448389079a22a44ae802b0099036639d80d903361cba06cc0d9070615ec031819902ba01ca06cc22101b204740c080a904421cec2bd81d904fd04761c181810442018c06e811d0af60764039843f093e217a110c73b023a28c42bd8220823b29dc0c080a90e7615ec0ec811d04ff09fc39a411d8706018c2bd81d90dc21b7c0a686cf023909fe2cf84f10e65036639d857b01b106061c1827f068e018c2bd8180868f29dc13fc27f00e50af638b80490dd909fe39d857b0706076415e827f0182018c39783fb0e661cd438b86ed09e21ebc4f5427f8e761cd41dc827f0a7e1cc215ec73b057a0b041dc853f01b10af6369866d07060304031872f0dda27ac38b4183892a060a05ac6df0cca1b843368389016a0f320aec06304aa057415a85be835f26a43c583f505ca1a8a0d2c43d0f9e20b43c482bd0d01043e08781648307141c0c1815903490626277800f076a06240d78585068e0ccc1948005073212dc49e844b173d0d1e277800f06ae296c1a3404b89960aa2022c04500961e820a3c4990b720954554815b057e051c00583bb011206842d3823486c30fd40e0435f88020fdc39d81cb801e1cba054c1cb001e02a217dc8a70e0509ee55682fb06b612da0c2c3e712020f7c0c281e684a7094c4b28232839b089c4b4411d823a160a0c0c27b168905260c08148831329444768189068e15340e64357876a294436883f0869f0ee423a800d01c2019a1a4c0fb116d070636d8a8f0b5a07042d8420b8bc6082a0acc023003e056207bc9890de603da101c3f507ae255a0e0c653038101f6101807c83a31a041148a54834b16e43e181d1069e06920a0c3bb04ba0502170c2950e7509f613e8ab483830b84150417183820b5c0b841c182e21efc0e041af802e06ba198c50d128d0cbe0988b4a837707f40dd425984b22bea193cb9f072d067e0cf8752838710f445081c3028d0c9612f846c863b22a437a4311919626542d98237049a120c0b2430f89ea0dea09ac681026a04ec127896514a90c0e3aa8b1d07ee003c3b042ff843608640be420b902a127c10542f792421d0a16ec2dd0ea10ba6218885a80fb08cc03e822e827f11044654077893e23dc12d813f035201dc52f42df855a258a099c13707360b6416b89ed02650b6e0b1839a858729f434040e187760382008c697002213642338167064e0b6c48085a081d7111417a848d075a03ac1d841a9893e)))) (q (q (ReplayFast.packedGroup 6 0x2a6185872e813f0dc405a409b847e04a204ac68104a5022612782b0810f093c06c4011887e004203dc23f0e2d01d61e9872e800b00141814067800a21da031c0050b81016e00285c280af00141e0404f800a1d52025c00507850126002874680870014392403d800a1bea01cc005095500de0028772806b00142514033800a1daa018c445058900be0d6842c802f003400b89b6801f24f4007824d03fa24e411481ef007e08c410f80e5129d006e01e8486802f134c44a85b70d82005c2698501001e031c14381a3033a021c55f844b10e62b3a00bc4d30b6e14042738591149a27b42d783291569003639b800580620e0c01b80630e5e006c006801700ce00d408e80050e75005e00d8031070600dc031872f0af200bc39c801702f600e41dc873500661cec39984f1035e1cc201cc031005e1ce400d8255070600dc01c85b500e900de006871700360b0437681f3003600340188383058203040898049008605bc3978371006d010e025801b00861cbc222815f01760bd4065848a808700c400d82c10182010a025c031005e1ce41c181ec80870dc4006811303e609bc15e87f080631cac018873300360ed422287b50c2a0bd4075822b076100d600b87348067095403c83b9135205a42b5403188e2006c00b800d0e560ed401987390ae609d401a803104aa080438b87350e62003c39781f3139e1e5c21886a501e6130c25686990d4e1b34092812d019a1fa431e898b057500c6006847100e6006c00b800d006100d600d83b5001a11d40278072806711c400d8017001a00d402787170e6a1c0c0a3873a8037006c39580330e661cb40178739003600cc031872f002e1cd42bc80dd01c207cc006835f107e010c39d85b503d61304105873108620b9c2f686850d2a06cc2018a9b11862532021c57912b6016c0f2403380361cac00d8017001a00bc39c804b04ae010c39d80db0932056c15f81a103da05240448033046a0b94240835b05f20a3c16487150e5e098c3964043805e010c39c404b80360efc15f802f0e72036c021c5b5012900de13787f08067095424c82d08037003438b80170e6a07cc04d8037002e00cc3f98a8100861cec2df801b0e5e1cb414a82e90e61010e01b803315021fcc04d800d0b6a1ce40a987308067026c01b809f001e1cbc054871d016e1cb42bc81f306ee1bb4398804b047a010c07b826f00ae10c426284c702ee00cc333866b0b96171c34c82eb02a21e4a025c3770af207cc3768731047a03ec02180f704de10c40a788e70bee19ac344807b0c960bac02540b7806e02dc1b0409f8e7615dc376809f0e5902a62da87390152273c09940b78272002c05b409b806e026c0058733016f095400b800d0932070c186409f852a02da04dc1390e6500de04d80bd077625ac06d800f0e5e16d439987390152003413a8579002e1cd412b88c50db2178404f83210e361c1c01b81e104760aa42ff80f100822c4a04fc8c50d9a193c36a86a90da615e41bb8989079a027c05080e103e617dc21b84390b9a1724113838103be17a2070c00d0e2d02f60068073001a038404dc0db01361244007844500ca14343da80bd012a0cc42da855f0e1204aa04dc00f088a019428687b5017a121c01e8330802f005c04d80e30b7212544d784550305038e00680730e76038c39c802f0ae600340768719139e0a5432486df13ca0482076c09b092a003418681a511f1026e0718017013603b439d800d0e72042c1da80a90e2e273c33740ed8136036e00680728137005c2dc80db076a23e404d40db8b72005c47084a1029a026e006896b01c100e60b08038802f038c09f400d84a229dc00b800d007201d42da813e80eb15ac19d83be8073018c397873b07f601d200bc00d14ee005c04d803500722a9a04dc01701b6003409385b50e76096c0d481fd1272026c03ac95b00ea1b9204dc3f512b22d6c0f789d2802f026c0b18a77002e16fc12880ed02c20532076c739002e2e4c39d40db94ee14da00bc2510b7229dc00b80db076a026a06dc56d0d1a129c09d813101b60e641cb87090666161459e40db842e0aba04dc00d0e7202a42b9815c802f1ce42b9800d002e0ed4054815c80eb1a2407a4017802e01d44464097813600ea03ac05f001e2cbc10a828d127222140ce81e7173d005e0ed80da801b097404b801700ea0d741dd805d0282277c2da800d02e6036e1128b2f0355005e04b813f0b6a0974429800f041629dc071885101b6005c07f81230075036e2da81c0802f056407685ab004a0d5406c801709be2ad204bc68d02da1cec53b81930e5e0fec06d809702e2038c5c841718e761cd4396872b0e62016c399416d94ee2a9a0b1c3b5103d058601a83b50401051e0a3898481c31cb4007872f07ee15e4070873902bb09d41a486ec81c3003c39783770af216d41058366809f0534018c735000b003401880e102ba16d40028716806304fc2da833a800b1ce41da8005029a273c353804f031200c20aec14d100226bc0b884a6829b14dc4788072828f13c45bb413f8e7200bc39541338d0a03d607a842882570e5436e8337065212da08ec37107f6057438b410d82c6043208cc23f141102160f081bd0552021407c894d039904361cd813305b211942d040df89e62a9206cc1fd13da01640cb40d1826e0b6416d40cf8a8e11441c540c594e6) (ReplayFast.packedGroup 6 0x225a01ac32304de07cc2bc8991037a0dfc01d87e9006a17cc0ca80de80770ddc3a785790206041423b826905ca0f1c436831c806b17242e3808508ad00b613781f30af218cc31f82e30cce220c106888104ca0dfc1e3809d020a176c2e786030c5d00a60f987e912da189413c85e880470024005807b000a1c5c0e58383002e155c35e86bb0d8a18cc31f86730d1215e40f9826f005a0464106843508621dc45c2802301422b2c01488810dee28ac1478b0705b900b638b826f048607cc0e583830c66199c08c8883041a0dfc1be81250fd2173c301802d0ab218ac13786c50d8e1a242f08323036a0a9414885f307f20292016c0f900590026005807b000a1c5c0e58471001215e40f9826f104e1d3c2ac837707ee1af435d86330cce19cc441820d020e07744e382b70ba610ea004c005001601ec41385590d7a18cc03284450a1a1c5c0e5803506ee1ed400480ef03a900d641384450a1a1c5c0e5838300ca156435e86bb0d8a1a44319863f0ce61a2401a809b0af207cc13782810d16199c1068023005228ac38387b5001203ba011c4330af228142e985fd0c52008c0dc4035802e072c3a9868b03ba1c3c172815b1375008e4b68083124d0086444842c802b03e441a40058e760034005803b000900264dc82c30aa10016002800b019600241fa8015004200f402180fb0c9a2792010c005002a002c03d85590d8e178435040158196011c05b89a68013005406c8075076e1cfc4f940058e76002401a800b0aea134c0108043009e00cc00281f304de0a544ad885b0dbe234c03340218012002c01d401f84ce1aea004c0cb006a002c36084d30b2a23fc010828711e606740d3801f07360e540118057016a022c0468009089a1ea4296817d00e500d6005873b006a032c006803b8aea01ec4af403580c6002c19a858f0f3a030c05c839b0e12080c006873b00f62a542ac4021818602e41cd870901b5007e3848a5b097900563c780748017002c006801f13da0a0c14283e7006a005402e8aeb0042072c2ae86bd0d761a4433981fd06d2093c08f803b00d228ac3a788cb073610bc48d403b846208cc14f8a6901fa05ac0474021803e27b41f3800d002a2bac141800b03fa093c2ac86bb0fce19cc0938063004200ec049873a80770a3c02f835912b61d62010c4df07ce02a403a80db02b2039c56a811a802b007c00a81cb0042007c4f683e700ae24f40534015803e005401d802183fa0a144dc893903de00842a8403b803e27b414181fd007e00542a884e507ce02a4226893900ea08a405d802501ca2cec5b24015803e27b4136800d0016015c00a855905c21aec36387e70bc2224401d401587ce00541cb403f80c6049a01dc6f106961bfa018c6f9033e176a00fc1bb003e2404270818507d2032c030807d03fa01c449c8021845200fc01d80ab07660084018407d9202138409b83e700ae0e6452d870902ce298a030c01f120213840c280c480bf0fdc1fd8758803f25ec02f4003803e000a02fc1fd0b2a264c270805f0446087c12680d6806b27b427482d901a2006e192839a802b02a4011400f80a6143400d400b847207f400680f307ce018435f800b012a01f4157400b801a018435f800f00c203cc04c800b0472003435f83e7002a07f40748551021a030401a84e515ae038c197839b05aa08a40f1803f168e02aa072cad5159d038e0fe821b01c603945cf82c7067214c429982fe806b03cc1f38239001a018435f81fd0aa2043407480630b1e2b1410d84450069026611c800d00c21afc07983e700ae01f4053409580ae0e5a030c0f307ce07f411c836900ba06ec04c813107360b544b2803f00c2023c0b58094813303cc04c836903fa017411c8114806b002c01a80ed02f2055c51d40f3801a07f411c89ed0376087c10e805f003204ec35f40ed801600d40be407d82aa01f2060c0cb03fa08e442b800b01d227b4060839b065e1c2416a822900ea08cc0ab8024818307f412f802301c603045cf40e983fa08e410f85930b2a017c40d806281c705540718a7881cb07f41c882d5014e078c0aa80e3846605d407481c5054102de384802280cf10bc03384b8812f02d422584b6806f10c401b4091815201d203fc46d027a24042ca825f0735016e2db82450122233a028c44105ae119a025c29b10261e4a012c0bb016e009201dc0e70155008e03a8b5f01b5004e12781fd0d7a1aec3f6867311360e8c0208069168208cc047816b021d001e071801709821c5c0038013003f0a74549801f004607f40e58515065a1544225822903a208dc0e484bb01ba005419480ab0b2a086401f400781c6001c38b401380b60cea003c4c1000725440fe81cb0676000c49c89b903de08a401f83110766039455185a706a602ac009829280070cec0fe81cb0096144c01d85a71466048c03f8231049a0594003844d022e12f406e80150202000c04b404b92a216cc55181fd13721544225822907660ebc1a9804b04fa0a4c044805104b103ae1fe85e681c729dc38b406f867e0ddc17786590cb6197c306806f04220c641e540e185da196432d85c902a2175a056ca89039e02b2001c3c5000502061e2808081bb0f1418a40ab878a02aa06dc3d90e5d03661ea872e819b0f9439740cb87be1cba060c3090e5d02f61f1872e8177104439740b7881a1cba05ac3130e5d)) (q (ReplayFast.packedGroup 6 0x1d9c3628689051209dc1b883870ed2002c21b84390b920004113865501aa0b4a005c1cb06e22642004c005000601ec00787170396156435e87ed00460dc43198277070e0c1c4414005800a000c03d80070ab21b1434486bd001e1d0417b87430012002c14481ca8017003c0e580030e2e18cc2a5811906fa150c31f8883005a0a4409287e9005209042f94009800a003c001871700f6001c2ac86bd039600242a2800a80130bdc4c84007800601ec00781cb000a11c400980110012156435e86bb0d8a1fb433286730d120a2400388270e9d00260088005001e000c00b80130e2e072c03d85590d7a18cc3488735013615e42ac86bd0fda008c3488009109e0d340fb89f70165004600280110e81004e2cb882702850046002800300f6003c00880170e8900462ac86bb0ce61b0c2ee81cb002226ec17281dd104e1cf2008c14b02b6006a004c5490ab21af431987ed001204644278433008a033c107400b85ee291a001c00d0d1a000a003c38707120fdc0ee8a2b1536091c155806e8007081c00781cb000a005c0fe800b0ed21d041b885550d7a1b0c36286c70fda1aa434485e107120a24020801106761ed400380030ece0c3c2c4879d043e02c402c824d005e04bc138894c80230014007800b0e821554362868903960dc4032874f14ee0fdc41a80130639002e0fe800f039600441b885550d7a1fb41c4804100160cec3da80030b12161c270879d043e088c02c824d14d2051451980810191002e008800f03960dc400b85550d7a1b1434486bb0d861a74354806514ee00641b8857905020a643f68387059e0e2400486730cca0a2400e84310b3a199c0fd85c90f26089c0df800b002a038200ec75107ee07745158a9b048e01ba00cc6c50d12067c3a980310852004e0788012802307f40078017040e072c2cb80050e8a155435e86c30d761b1436386650d521a242f0829900220cec3da800700061d0c434830f0b121e7408f80b100b22a1437785170bb60c7c13880ea80230a64339857902861cf414083f703ba210421383c901420d941598660801f0014010800f00220064024873b0aea0fec00e803300da10fc1b884d30dc21b7c3368665070e0f24165830108ce1274035401d86e21cec2ba804300e601b40f982b50dbe00dc3334011803a0d1421f800f000a006402483710e7615d41fd8021002201b449d86df060229d200ec0190066003c002801900920dc439d857507f6081c03681d70dc21b7c372809f0cda19943448389070e25bc4b383c911520b3c015833d060a0134303866280331cec007801f0aa9003e010800f0bf210fc2698681012e02d428284bd02ce1e7c34b852d0fb9003e006873b052a0074007801900f6155435e86bb0d8e18cc31f87e70bc215dc31380af008e204c0258623006a1c7c03b80388033003c00e8021004e15dc11c81fd007e11c401084d30aaa219435d83f50fce281c2778097004a033405e858b0032087409d81350d7d009e0fe820709a6156435e86c30d761b1c3f6863f0d3a1f9c2f0857712b6281c3138047015e204c41583f509de1e4c01280970c22033405e8019031600e43a7893d0aa208a4013842f0766028c0d882e503f209ac0848476807317bc2fe85590d7a1fb418b85e514de0c7c1ba400f803a008401c807b0ab21af435d86330c7e1f9c01d872104de15dc007895a8077134c27f803a80730084269851d14ee15dc01c824904961c3437b8087166202f42698024807315dc2ac86bb0d8e1f9c2f0895b140e204c31383f5163e13f401281b7017a24f415380fb0dee021c04440258072168200ec021000a1d0402787430aee155435e86c30d761b1c43286330c7e1a743f385e1080a10042038297003a1cf43c98629006a1c6401286ef0496224c18f8054809f0ad40e3404781f209cc1524025808e02b40124047951201e40a584fb076500e605e8090804300340318021000a0d1426c858f0fba031c14381a703d10086414873b140e00f439a80630e76013c03d87310aaa1b1434484f909ee00e426384c50a3e008201cc5550d7a0144023859b007101462aa86bd0b3200e601c8716808f155436385e10d8a1a2427c84f70b46061c3dd818f008d013e036803e808f2224421403f949a033405e8928807b0014395403b812e057a01cc6910c66026c3f688b50536282c0888793059a0dcc46a403583e609bc464888280470dc446a401b8e0a2dfc500400f81a6281a005c4cb02ee149a004c37112dd0016002800900b6002c26c843f001e008c2a8400980121cec0058043000a13642f1843f00c607cc1378577052a006c03686df0c7e09940bf84bd09720bf4296805108ce0b6406e401b800a10fc26c80cb12f6074c00d40238d020b5c028807f0071003e26c8827087e143425c8053001e23a424989bb0cf202fc3408b568013001421f84d90aa2002c38b807b0ab21af4319861505ae09bc0f84005801a002c002871703960e0c2bd807b0012008c3b3857903e609bc00b87690aae18b435e86c30d761b1436386330c7e0b8c354869d0ce61a242f08883064600d401d818f110e06540c6829101f6037c13485eb0c06249a01dc42f1106010413781cb00761544340803d15961bd41db807912a500f608385c5000217240f0869f044e149c29484ce8077041c3a783f703ba271c2e287950522) (q (ReplayFast.packedGroup 1 0x1c5c03d85590d7a18cc3f68001039600f41b8838705961fbc4b84001801a003c001807b000e001438b8009002e072c2ac85790d861aa40e586bd0fda) (ReplayFast.packedGroup 0 0x1a155435e86cf118a1ce40068003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440986 : (runProg 6 (evenMask 217) (s2440986,get4 s2440986 0) p2440986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h36 h44 h46 h48 h52 h53 h58 h59 h64 h91 h93 h96 h100 h105 h112 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u29 := (R (R (R Z4078 u36 36) u93 93) u100 100)
  have u117 := (R (R (R Z4108 u36 36) u53 53) u100 100)
  have good : Claims4 f s2440986 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u121 Z1252 121),(R u48 Z2388 48),Z3415⟩,⟨(R Z522 u67 67),Z1500,Z2632,Z3756⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1852,(R u117 Z2834 117),Z4032⟩,⟨(R (R Z1027 u5 5) u53 53),Z2086,(R (R Z3180 u58 58) u64 64),Z4166⟩⟩,⟨⟨(R u71 Z312 71),(R Z1319 u122 122),(R Z2432 u112 112),Z3517⟩,⟨(R u29 Z599 29),(R (R Z1584 u93 93) u96 96),Z2691,Z3823⟩,⟨Z847,(R u6 Z1924 6),Z2869,Z4057⟩,⟨(R u70 Z1095 70),(R (R Z2191 u44 44) u59 59),(R (R Z3233 u59 59) u64 64),(R u70 Z1095 70)⟩⟩,⟨⟨Z421,Z1389,(R u121 Z2522 121),Z3593⟩,⟨(R u70 Z674 70),(R u65 Z1676 65),Z2753,Z3861⟩,⟨Z889,(R u7 Z1971 7),(R u57 Z2923 57),Z4116⟩,⟨(R u71 Z1139 71),(R (R Z2274 u100 100) u112 112),(R (R Z3315 u96 96) u112 112),(R u71 Z1139 71)⟩⟩,⟨⟨(R Z468 u66 66),(R u29 Z1440 29),Z2580,Z3665⟩,⟨(R u71 Z721 71),(R Z1744 u66 66),(R u117 Z2788 117),Z3883⟩,⟨(R u91 Z939 91),(R u48 Z2013 48),Z3096,Z4137⟩,⟨(R u32 Z1181 32),Z2362,Z3339,(R u32 Z1181 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1277,Z2394,Z3424⟩,⟨Z562,(R (R Z1529 u93 93) u96 96),(R Z2642 u123 123),Z3762⟩,⟨(R u1 Z804 1),Z1883,Z2840,Z4039⟩,⟨(R (R Z1051 u69 69) u93 93),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3199,(R (R Z1051 u69 69) u93 93)⟩⟩,⟨⟨(R u1 Z370 1),(R u91 Z1360 91),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3524⟩,⟨(R (R Z627 u69 69) u93 93),(R (R u32 Z1613 32) u64 64),(R Z2697 u100 100),Z3829⟩,⟨Z858,(R u70 Z1940 70),(R (R Z2884 u52 52) u64 64),Z4062⟩,⟨(R u70 Z1102 70),Z2203,Z3247,(R u70 Z1102 70)⟩⟩,⟨⟨Z437,(R u32 Z1393 32),(R u121 Z2529 121),Z3615⟩,⟨Z682,(R Z1687 u105 105),Z2767,Z3866⟩,⟨(R Z896 u66 66),(R u7 Z1978 7),(R u57 Z2927 57),Z4121⟩,⟨(R u71 Z1148 71),(R Z2297 u46 46),Z3319,(R u71 Z1148 71)⟩⟩,⟨⟨Z474,(R u29 Z1453 29),(R Z2589 u122 122),Z3707⟩,⟨(R u71 Z729 71),Z1760,Z2796,Z4015⟩,⟨(R Z973 u52 52),(R (R Z2061 u72 72) u112 112),(R (R Z3100 u122 122) u123 123),Z4149⟩,⟨Z1202,Z2374,Z3375,Z1202⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1294 u58 58),Z2421,Z3443⟩,⟨Z575,(R u32 (R u29 Z1536 29) 32),Z2675,Z3776⟩,⟨(R u65 Z824 65),(R u117 Z1892 117),(R u117 Z2845 117),Z4045⟩,⟨(R u6 Z1073 6),Z2158,(R (R Z3206 u122 122) u125 125),(R u6 Z1073 6)⟩⟩,⟨⟨(R u1 Z385 1),(R (R u91 Z1371 91) u123 123),(R u57 Z2490 57),Z3563⟩,⟨Z633,(R u1 Z1650 1),(R u117 Z2732 117),Z3837⟩,⟨Z873,(R u70 Z1947 70),Z2902,(R (R Z4106 u36 36) u100 100)⟩,⟨(R u7 Z1113 7),(R (R Z2220 u105 105) u123 123),(R (R Z3260 u123 123) u125 125),(R u7 Z1113 7)⟩⟩,⟨⟨Z450,(R u91 Z1405 91),Z2551,Z3629⟩,⟨(R u7 Z694 7),Z1710,(R u117 Z2780 117),Z3875⟩,⟨Z911,(R u71 Z1994 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4126⟩,⟨(R u71 Z1155 71),Z2304,Z3324,(R u71 Z1155 71)⟩⟩,⟨⟨(R u91 Z503 91),(R u32 (R u29 Z1483 29) 32),Z2594,Z3715⟩,⟨Z739,Z1783,Z2811,Z4022⟩,⟨Z988,(R u57 Z2070 57),(R u57 Z3111 57),Z4154⟩,⟨Z1216,(R Z2379 u112 112),Z3384,Z1216⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1307,Z2427,Z3488⟩,⟨Z579,(R u29 Z1549 29),Z2682,Z3786⟩,⟨(R u65 Z835 65),(R u6 Z1909 6),Z2850,Z4052⟩,⟨(R u70 Z1086 70),(R (R Z2167 u105 105) u122 122),Z3225,(R u70 Z1086 70)⟩⟩,⟨⟨(R u65 Z402 65),Z1375,(R u57 Z2503 57),Z3569⟩,⟨(R u70 Z667 70),(R u1 Z1659 1),(R (R u117 Z2748 117) u125 125),Z3854⟩,⟨Z880,Z1952,Z2908,(R (R Z4111 u36 36) u100 100)⟩,⟨(R u7 Z1124 7),Z2259,Z3295,(R u7 Z1124 7)⟩⟩,⟨⟨Z459,Z1415,Z2568,Z3644⟩,⟨(R u7 Z706 7),Z1736,(R u117 Z2784 117),Z3879⟩,⟨Z931,(R u71 Z2002 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4131⟩,⟨(R u32 Z1168 32),(R (R Z2327 u105 105) u125 125),Z3331,(R u32 Z1168 32)⟩⟩,⟨⟨(R u91 Z510 91),(R u29 Z1487 29),(R (R Z2619 u52 52) u59 59),Z3722⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R Z1794 u67 67) u100 100),Z2815,Z4028⟩,⟨Z1001,(R u57 Z2078 57),(R u57 (R u29 Z3124 29) 57),Z4162⟩,⟨(R u57 (R u29 Z1234 29) 57),(R u48 Z2384 48),Z3390,(R u57 (R u29 Z1234 29) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 (R u91 Z1257 91) 121),(R u48 Z2389 48),Z3417⟩,⟨Z527,Z1525,Z2633,Z3758⟩,⟨(R u1 Z795 1),Z1853,(R u117 Z2835 117),(R (R Z4036 u36 36) u100 100)⟩,⟨(R u117 Z1034 117),Z2117,(R (R (R Z3181 u46 46) u58 58) u64 64),Z4167⟩⟩,⟨⟨(R u71 Z313 71),(R Z1320 u122 122),(R Z2433 u112 112),Z3519⟩,⟨(R Z602 u5 5),(R (R u32 Z1609 32) u64 64),(R Z2694 u100 100),Z3824⟩,⟨Z849,(R Z1926 u46 46),Z2875,Z4059⟩,⟨(R u70 Z1097 70),(R (R Z2193 u44 44) u59 59),(R (R Z3234 u59 59) u64 64),(R u70 Z1097 70)⟩⟩,⟨⟨Z424,Z1390,(R u121 Z2523 121),Z3596⟩,⟨(R u70 Z676 70),(R u65 Z1679 65),Z2764,Z3862⟩,⟨(R Z892 u66 66),(R u7 Z1974 7),(R u57 Z2924 57),Z4117⟩,⟨(R u71 Z1142 71),(R (R Z2275 u100 100) u112 112),(R (R Z3316 u96 96) u112 112),(R u71 Z1142 71)⟩⟩,⟨⟨(R Z469 u66 66),(R u29 Z1449 29),Z2583,Z3670⟩,⟨(R u71 Z723 71),(R (R Z1745 u66 66) u100 100),Z2790,Z3884⟩,⟨(R u91 Z942 91),(R u48 Z2019 48),Z3097,Z4138⟩,⟨(R Z1186 u8 8),Z2363,Z3341,(R Z1186 u8 8)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z1291 u58 58),Z2395,Z3427⟩,⟨Z568,(R (R Z1530 u93 93) u96 96),(R Z2644 u123 123),Z3763⟩,⟨(R u1 Z806 1),(R u117 Z1886 117),Z2841,Z4041⟩,⟨Z1057,(R (R Z2141 u44 44) u58 58),Z3200,Z1057⟩⟩,⟨⟨(R u1 Z373 1),(R u91 Z1362 91),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3547⟩,⟨(R (R Z630 u69 69) u93 93),(R u1 Z1644 1),(R Z2698 u100 100),Z3830⟩,⟨Z860,(R u70 Z1941 70),Z2887,(R (R Z4102 u36 36) u100 100)⟩,⟨(R u70 Z1103 70),Z2214,Z3257,(R u70 Z1103 70)⟩⟩,⟨⟨Z440,(R u32 Z1394 32),(R u121 (R u117 Z2531 117) 121),Z3616⟩,⟨Z686,Z1693,Z2768,Z3868⟩,⟨Z898,(R u71 Z1988 71),(R u57 Z2928 57),Z4122⟩,⟨(R u71 Z1150 71),(R Z2298 u46 46),Z3320,(R u71 Z1150 71)⟩⟩,⟨⟨Z478,(R u29 Z1454 29),(R Z2591 u122 122),Z3708⟩,⟨(R u71 Z730 71),Z1763,Z2797,Z4016⟩,⟨Z980,(R (R (R Z2062 u72 72) u100 100) u112 112),(R (R Z3101 u122 122) u123 123),Z4150⟩,⟨(R (R Z1210 u72 72) u96 96),(R Z2376 u112 112),Z3376,(R (R Z1210 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1297,Z2422,Z3445⟩,⟨Z576,(R u32 (R u29 Z1537 29) 32),Z2677,Z3778⟩,⟨(R u65 Z826 65),(R u117 Z1895 117),(R u117 Z2846 117),Z4046⟩,⟨(R u6 Z1074 6),Z2161,(R (R Z3207 u122 122) u125 125),(R u6 Z1074 6)⟩⟩,⟨⟨Z391,(R (R u91 Z1372 91) u123 123),(R u57 Z2496 57),Z3564⟩,⟨(R u6 Z635 6),(R u1 Z1653 1),(R u117 Z2738 117),Z3839⟩,⟨Z875,(R u70 Z1949 70),Z2905,(R (R Z4107 u36 36) u100 100)⟩,⟨(R u7 Z1116 7),(R (R Z2222 u105 105) u123 123),(R (R Z3263 u123 123) u125 125),(R u7 Z1116 7)⟩⟩,⟨⟨Z451,(R u91 Z1409 91),(R (R Z2562 u52 52) u58 58),Z3632⟩,⟨(R u7 Z697 7),(R (R Z1716 u2 2) u36 36),(R u117 Z2781 117),Z3876⟩,⟨(R (R Z919 u3 3) u27 27),(R u71 Z1997 71),Z3052,Z4128⟩,⟨(R u71 Z1156 71),(R (R Z2323 u105 105) u125 125),Z3325,(R u71 Z1156 71)⟩⟩,⟨⟨Z504,(R u32 (R u29 Z1484 29) 32),(R (R Z2615 u52 52) u59 59),Z3716⟩,⟨(R u32 Z745 32),Z1784,Z2812,Z4023⟩,⟨Z993,(R u57 Z2072 57),(R u57 (R u29 Z3112 29) 57),Z4155⟩,⟨(R u57 (R u29 Z1223 29) 57),(R Z2381 u112 112),Z3385,(R u57 (R u29 Z1223 29) 57)⟩⟩⟩,⟨⟨⟨(R u7 Z297 7),Z1312,(R Z2429 u112 112),Z3491⟩,⟨Z580,(R u29 Z1550 29),Z2684,Z3787⟩,⟨(R u65 Z837 65),(R u6 Z1912 6),Z2857,Z4053⟩,⟨(R u70 Z1089 70),(R (R Z2168 u105 105) u122 122),Z3226,(R u70 Z1089 70)⟩⟩,⟨⟨(R u65 Z405 65),(R u32 Z1386 32),(R Z2511 u53 53),Z3570⟩,⟨(R u70 Z668 70),Z1661,(R (R u117 Z2750 117) u125 125),Z3858⟩,⟨Z882,Z1958,Z2909,(R (R Z4112 u36 36) u100 100)⟩,⟨(R u7 Z1126 7),Z2265,Z3301,(R u7 Z1126 7)⟩⟩,⟨⟨Z460,Z1416,Z2570,Z3651⟩,⟨Z709,(R (R Z1741 u66 66) u100 100),(R u117 Z2785 117),Z3880⟩,⟨(R u91 Z933 91),(R u71 Z2003 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4133⟩,⟨(R u32 Z1172 32),(R (R Z2328 u105 105) u125 125),Z3333,(R u32 Z1172 32)⟩⟩,⟨⟨(R u91 Z512 91),(R u29 Z1488 29),Z2624,Z3733⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z1795 u67 67) u100 100),Z2824,Z4029⟩,⟨Z1002,(R u57 Z2080 57),Z3158,Z4163⟩,⟨(R u57 (R u29 Z1235 29) 57),(R u48 Z2385 48),Z3408,(R u57 (R u29 Z1235 29) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 (R u91 Z1258 91) 121),(R u48 Z2390 48),Z3418⟩,⟨Z528,Z1526,Z2639,Z3759⟩,⟨(R u1 Z798 1),(R (R Z1875 u5 5) u53 53),(R u117 Z2836 117),Z4037⟩,⟨(R u117 Z1037 117),Z2126,(R (R (R Z3184 u46 46) u58 58) u64 64),(R u117 Z1037 117)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1321 u122 122),(R u48 Z2444 48),Z3521⟩,⟨Z613,(R (R u32 Z1610 32) u64 64),Z2695,Z3826⟩,⟨Z854,(R u70 Z1935 70),(R (R Z2880 u52 52) u64 64),Z4060⟩,⟨(R u70 Z1099 70),(R (R Z2194 u44 44) u59 59),Z3245,(R u70 Z1099 70)⟩⟩,⟨⟨Z431,Z1391,(R u121 (R u117 Z2525 117) 121),Z3613⟩,⟨(R u70 Z677 70),(R u65 Z1682 65),Z2765,Z3863⟩,⟨(R Z894 u66 66),(R u7 Z1976 7),(R u57 Z2925 57),Z4119⟩,⟨(R u71 Z1144 71),Z2276,Z3317,(R u71 Z1144 71)⟩⟩,⟨⟨(R Z471 u66 66),(R u29 Z1450 29),Z2586,Z3672⟩,⟨(R u71 Z726 71),Z1746,Z2793,Z3885⟩,⟨(R Z947 u67 67),(R u48 Z2025 48),Z3098,Z4139⟩,⟨Z1190,Z2365,Z3372,Z1190⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R Z1292 u58 58),Z2419,Z3430⟩,⟨Z569,(R (R Z1531 u93 93) u96 96),(R Z2646 u123 123),Z3764⟩,⟨(R u1 Z811 1),Z1889,(R u117 Z2843 117),Z4042⟩,⟨(R u6 Z1063 6),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3204,(R u6 Z1063 6)⟩⟩,⟨⟨(R u1 Z377 1),(R u91 Z1365 91),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3548⟩,⟨(R (R Z631 u69 69) u93 93),(R u1 Z1647 1),(R Z2699 u100 100),Z3833⟩,⟨Z863,(R u70 Z1944 70),Z2890,(R (R Z4103 u36 36) u100 100)⟩,⟨Z1105,(R (R Z2217 u105 105) u123 123),(R (R Z3258 u123 123) u125 125),Z1105⟩⟩,⟨⟨(R Z442 u2 2),(R u91 Z1403 91),(R u121 (R u117 Z2532 117) 121),Z3619⟩,⟨(R u7 Z688 7),Z1698,(R Z2777 u53 53),Z3873⟩,⟨Z902,(R u71 Z1991 71),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4123⟩,⟨(R u71 Z1152 71),(R Z2299 u46 46),Z3321,(R u71 Z1152 71)⟩⟩,⟨⟨Z481,Z1481,(R Z2592 u122 122),Z3710⟩,⟨(R u71 Z732 71),(R (R Z1768 u3 3) u36 36),Z2805,(R (R Z4020 u36 36) u100 100)⟩,⟨Z981,(R (R (R Z2063 u72 72) u100 100) u112 112),(R (R Z3102 u122 122) u123 123),Z4151⟩,⟨(R (R Z1213 u72 72) u96 96),(R Z2377 u112 112),Z3380,(R (R Z1213 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1301,Z2424,Z3446⟩,⟨Z577,(R u32 (R u29 Z1538 29) 32),Z2678,Z3780⟩,⟨(R u65 Z828 65),(R Z1900 u69 69),(R u117 Z2847 117),Z4047⟩,⟨(R u6 Z1076 6),(R (R Z2164 u105 105) u122 122),(R (R Z3209 u122 122) u125 125),(R u6 Z1076 6)⟩⟩,⟨⟨(R u65 Z396 65),(R (R u91 Z1373 91) u123 123),(R u57 Z2497 57),Z3566⟩,⟨(R u6 Z638 6),(R u1 Z1655 1),(R u117 Z2745 117),Z3840⟩,⟨Z876,(R u70 Z1950 70),Z2906,(R (R Z4109 u36 36) u100 100)⟩,⟨(R u7 Z1118 7),Z2252,Z3291,(R u7 Z1118 7)⟩⟩,⟨⟨Z453,(R u91 Z1410 91),(R (R Z2563 u52 52) u58 58),Z3641⟩,⟨(R u7 Z701 7),Z1724,(R u117 Z2782 117),Z3877⟩,⟨(R u91 Z926 91),(R u71 Z1999 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4129⟩,⟨Z1158,(R (R Z2325 u105 105) u125 125),Z3327,Z1158⟩⟩,⟨⟨(R u91 Z506 91),(R u32 (R u29 Z1485 29) 32),(R (R Z2616 u52 52) u59 59),Z3718⟩,⟨(R u48 (R u32 Z749 32) 48),Z1786,Z2813,Z4025⟩,⟨Z998,(R u57 Z2074 57),(R u57 Z3117 57),Z4156⟩,⟨(R u57 Z1225 57),Z2382,Z3386,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1317 u122 122),(R Z2430 u112 112),Z3500⟩,⟨(R u29 Z590 29),(R u91 Z1578 91),Z2686,Z3789⟩,⟨Z840,(R u6 Z1918 6),Z2859,Z4054⟩,⟨(R u70 Z1091 70),Z2170,Z3231,(R u70 Z1091 70)⟩⟩,⟨⟨(R u65 Z408 65),(R u32 Z1387 32),(R u121 Z2516 121),Z3589⟩,⟨(R u70 Z670 70),(R u65 Z1670 65),(R (R u117 Z2751 117) u125 125),Z3859⟩,⟨Z884,(R u7 Z1962 7),Z2910,Z4113⟩,⟨(R u7 Z1127 7),(R (R Z2270 u100 100) u112 112),(R (R Z3313 u96 96) u112 112),(R u7 Z1127 7)⟩⟩,⟨⟨Z463,Z1417,Z2571,Z3661⟩,⟨(R u71 Z714 71),(R (R Z1742 u66 66) u100 100),(R u117 Z2786 117),Z3881⟩,⟨(R u91 Z935 91),(R u71 Z2004 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4134⟩,⟨(R u32 Z1174 32),Z2360,Z3335,(R u32 Z1174 32)⟩⟩,⟨⟨(R u91 Z516 91),(R u32 Z1492 32),Z2626,Z3735⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R Z1796 u67 67) u100 100),(R Z2829 u53 53),Z4030⟩,⟨Z1003,(R u57 Z2081 57),Z3167,Z4164⟩,⟨(R u121 (R u91 Z1246 91) 121),(R u48 Z2386 48),Z3412,(R u121 (R u91 Z1246 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1269,(R u48 Z2392 48),Z3420⟩,⟨(R Z550 u44 44),(R (R Z1528 u93 93) u96 96),(R Z2641 u123 123),Z3760⟩,⟨(R u1 Z802 1),(R (R Z1876 u5 5) u53 53),Z2837,Z4038⟩,⟨(R u117 Z1043 117),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3198,(R u117 Z1043 117)⟩⟩,⟨⟨Z368,(R u91 Z1351 91),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3522⟩,⟨Z619,(R (R u32 Z1612 32) u64 64),(R Z2696 u100 100),Z3827⟩,⟨Z856,(R u70 Z1938 70),(R (R Z2881 u52 52) u64 64),Z4061⟩,⟨(R u70 Z1100 70),Z2201,Z3246,(R u70 Z1100 70)⟩⟩,⟨⟨Z433,(R u32 Z1392 32),(R u121 Z2528 121),Z3614⟩,⟨(R u70 Z679 70),(R u65 Z1685 65),Z2766,Z3864⟩,⟨(R Z895 u66 66),(R u7 Z1977 7),(R u57 Z2926 57),Z4120⟩,⟨(R u71 Z1146 71),Z2289,Z3318,(R u71 Z1146 71)⟩⟩,⟨⟨(R Z472 u66 66),(R u29 Z1451 29),(R Z2588 u122 122),Z3706⟩,⟨(R u71 Z727 71),Z1758,Z2794,Z3886⟩,⟨Z951,(R (R (R Z2059 u72 72) u100 100) u112 112),(R (R Z3099 u122 122) u123 123),Z4147⟩,⟨Z1196,Z2372,Z3373,Z1196⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z1293 u58 58),Z2420,Z3437⟩,⟨Z574,Z1534,Z2674,Z3773⟩,⟨(R u65 Z821 65),(R u117 Z1890 117),(R u117 Z2844 117),Z4044⟩,⟨(R u6 Z1069 6),Z2154,(R (R Z3205 u122 122) u125 125),(R u6 Z1069 6)⟩⟩,⟨⟨(R u1 Z379 1),(R (R u91 Z1370 91) u123 123),Z2488,Z3550⟩,⟨(R (R Z632 u69 69) u93 93),(R u1 Z1649 1),(R u117 Z2729 117),Z3835⟩,⟨(R Z868 u2 2),(R u70 Z1946 70),Z2896,(R (R Z4104 u36 36) u100 100)⟩,⟨Z1110,(R (R Z2219 u105 105) u123 123),(R (R Z3259 u123 123) u125 125),Z1110⟩⟩,⟨⟨(R Z443 u2 2),(R u91 Z1404 91),Z2541,Z3620⟩,⟨(R u7 Z691 7),Z1701,(R Z2778 u53 53),Z3874⟩,⟨Z905,(R u71 Z1993 71),(R u121 Z2943 121),Z4125⟩,⟨(R u71 Z1153 71),Z2302,Z3323,(R u71 Z1153 71)⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u32 (R u29 Z1482 29) 32),(R Z2593 u122 122),Z3713⟩,⟨Z735,(R (R Z1769 u3 3) u36 36),Z2806,Z4021⟩,⟨Z987,(R u57 Z2067 57),(R u57 Z3106 57),Z4152⟩,⟨(R (R Z1214 u72 72) u96 96),(R Z2378 u112 112),Z3382,(R (R Z1214 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1303,Z2425,Z3462⟩,⟨Z578,(R u32 Z1543 32),Z2680,Z3784⟩,⟨(R u65 Z830 65),Z1905,Z2849,(R (R Z4051 u36 36) u100 100)⟩,⟨(R u6 Z1077 6),(R (R Z2166 u105 105) u122 122),Z3211,(R u6 Z1077 6)⟩⟩,⟨⟨(R u65 Z399 65),(R (R u91 Z1374 91) u123 123),(R u57 Z2502 57),Z3568⟩,⟨(R u70 Z664 70),(R u1 Z1656 1),(R (R u117 Z2747 117) u125 125),Z3841⟩,⟨Z878,(R u70 Z1951 70),Z2907,(R (R Z4110 u36 36) u100 100)⟩,⟨(R u7 Z1120 7),Z2253,Z3292,(R u7 Z1120 7)⟩⟩,⟨⟨Z457,(R u91 Z1411 91),(R (R Z2565 u52 52) u58 58),Z3642⟩,⟨(R u7 Z703 7),Z1727,(R u117 Z2783 117),Z3878⟩,⟨(R u91 Z929 91),(R u71 Z2000 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4130⟩,⟨Z1163,(R Z2326 u125 125),Z3328,Z1163⟩⟩,⟨⟨Z507,(R u29 Z1486 29),(R (R Z2618 u52 52) u59 59),Z3719⟩,⟨(R u48 Z752 48),Z1789,Z2814,Z4026⟩,⟨Z999,(R u57 Z2076 57),(R u57 (R u29 Z3118 29) 57),Z4157⟩,⟨(R u57 Z1226 57),(R u48 Z2383 48),Z3388,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z1318 u122 122),(R Z2431 u112 112),Z3512⟩,⟨(R u29 Z596 29),(R u91 Z1579 91),Z2688,Z3817⟩,⟨Z845,(R u6 Z1921 6),Z2862,Z4056⟩,⟨(R u70 Z1093 70),Z2181,(R (R Z3232 u59 59) u64 64),(R u70 Z1093 70)⟩⟩,⟨⟨(R Z417 u105 105),(R u32 Z1388 32),(R u121 (R u117 Z2519 117) 121),Z3591⟩,⟨(R u70 Z673 70),(R u65 Z1673 65),(R (R u117 Z2752 117) u125 125),Z3860⟩,⟨Z886,(R u7 Z1965 7),Z2911,Z4114⟩,⟨(R u7 Z1129 7),(R (R Z2271 u100 100) u112 112),(R (R Z3314 u96 96) u112 112),(R u7 Z1129 7)⟩⟩,⟨⟨Z466,Z1421,Z2579,Z3663⟩,⟨(R u71 Z720 71),(R (R Z1743 u66 66) u100 100),(R u117 Z2787 117),Z3882⟩,⟨Z937,Z2005,Z3095,Z4136⟩,⟨(R u32 Z1178 32),Z2361,Z3337,(R u32 Z1178 32)⟩⟩,⟨⟨(R u91 Z519 91),(R u32 Z1494 32),Z2627,Z3739⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R (R Z1797 u67 67) u100 100),(R u117 Z2833 117),Z4031⟩,⟨Z1004,(R u57 Z2083 57),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4165⟩,⟨(R u121 Z1251 121),(R u48 Z2387 48),Z3413,(R u121 Z1251 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440986 ok2440986)
