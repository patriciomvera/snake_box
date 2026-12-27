import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3326221) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 119861129461846) (lf 101716705222821) (lf 101716705222821)) (lf 13624729795) (lf 105784551419033653416149022)) (node (node (lf 117110136348821) (lf 3178821) (lf 117110136348821) (lf 117110136348821)) (lf 7449468967) (lf 128107668906181) (lf 130307766132933)) (node (node (lf 120409073901723) (lf 3244397) (lf 120409073901723) (lf 120409073901723)) (lf 34638441930791) (lf 16040714439) (lf 15906726061)) (node (node (lf 87650737709102135901454371) (lf 139649252048936) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911276715) (lf 136904298930389) (lf 141303956185273))) (node (node (node (lf 630813) (lf 3195163) (lf 630813) (lf 630813)) (node (lf 58827831861283) (lf 138553498501216) (lf 58827831861283) (lf 58827831861283)) (lf 125907571876035) (lf 140202699579551)) (node (node (lf 87421443301523) (lf 3342667) (lf 87421443301523) (lf 87421443301523)) (lf 11879702701) (lf 12175328513094859710530) (lf 16712016101)) (node (node (lf 12684861595) (lf 3449251) (lf 12684861595) (lf 12684861595)) (lf 828762948696850582) (lf 1008921229322191048) (lf 7449960527)) (node (node (lf 55528357437477) (lf 109963377180726) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810909) (lf 1558297154224275530) (lf 16980484285))) (node (node (node (lf 3422724115) (lf 3408169) (lf 3422724115) (lf 3422724115)) (lf 1053944579064422562) (lf 47834058006599) (lf 15101272273)) (node (node (lf 18143619768341) (lf 3473751) (lf 18143619768341) (lf 18143619768341)) (lf 12148170915) (lf 7315497035) (lf 59930565173291)) (node (node (lf 6375596055) (lf 3441023) (lf 6375596055) (lf 6375596055)) (lf 136901614297269) (lf 1531270608053633044) (lf 17248936173)) (node (node (lf 1026915284316102818) (lf 125356808634426) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 34638576148527) (lf 16980336845) (lf 141304359002361))) (node (node (node (lf 46732801122323) (lf 3408183) (lf 46732801122323) (lf 46732801122323)) (lf 15906218155) (lf 40136939708425) (lf 15369789603)) (node (node (lf 7969822190145161576596) (lf 3391845) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464594523139899412) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 53328528777241) (lf 136349643374616) (lf 53328528777241) (lf 53328528777241)) (lf 34638710399003) (lf 122060287959238) (lf 1071986469257216176)) (node (node (lf 100067236446375) (lf 117661166649416) (lf 100067236446375) (lf 100067236446375)) (lf 1144019321196298414) (lf 53332690034775) (lf 3260675)))) (node (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 136353804124246) (lf 128105521160357) (lf 128105521160357)) (lf 1613893) (lf 123710025195679)) (node (node (lf 954862087519273109) (lf 3162439) (lf 954862087519273109) (lf 954862087519273109)) (lf 12819243183) (lf 7969930299079227113608) (lf 1062977070778040484)) (node (node (lf 981886983952629915) (lf 3342703) (lf 981886983952629915) (lf 981886983952629915)) (lf 30239992635415) (lf 53331750412361) (lf 139104127639757)) (node (node (lf 15235063971) (lf 109963242962996) (lf 15235063971) (lf 15235063971)) (lf 855787295844221098) (lf 136903762026649) (lf 140754200363192))) (node (node (node (lf 1679517) (lf 3440927) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 138553766936676) (lf 102816082665643) (lf 102816082665643)) (lf 117111747322053) (lf 9371954918371161129118)) (node (node (lf 118208171548823) (lf 3162451) (lf 118208171548823) (lf 118208171548823)) (lf 1466419) (lf 129206375243971) (lf 136904835899561)) (node (node (lf 1319069) (lf 3187075) (lf 1319069) (lf 1319069)) (lf 31339772813353) (lf 5704933395) (lf 8523735119)) (node (node (lf 10773348923201055662114) (lf 123157516910646) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 103916399665309) (lf 14967070923) (lf 210015244632158))) (node (node (node (lf 5570224147) (lf 3260715) (lf 5570224147) (lf 5570224147)) (lf 4094009387) (lf 5839118407) (lf 1859683)) (node (node (lf 10330428896601853558792) (lf 3391835) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12282388627) (lf 14027432139) (lf 13355938164705535475786)) (node (node (lf 10805829783) (lf 92369177608216) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 14295802005) (lf 16040927441)) (node (node (lf 2751782947) (lf 139650460008506) (lf 2751782947) (lf 2751782947)) (lf 69823216705567) (lf 15101239453) (lf 141304358969569))) (node (node (node (lf 46732801187861) (lf 3522871) (lf 46732801187861) (lf 46732801187861)) (lf 12684992677) (lf 1477224663142137864) (lf 1876069)) (node (node (lf 1269787) (lf 3539301) (lf 1269787) (lf 1269787)) (lf 101716973740181) (lf 7449731147) (lf 68726792478821)) (node (node (lf 123705863954585) (lf 100066832859176) (lf 123705863954585) (lf 123705863954585)) (lf 34638576115739) (lf 122060220711062) (lf 811091)) (node (node (lf 31338833174537) (lf 128656283091016) (lf 31338833174537) (lf 31338833174537)) (lf 1597507) (lf 53332690001999) (lf 3449251)))) (node (node (node (node (lf 40134926082057) (lf 3227925) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 125358956118106) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 140202833862863)) (node (node (lf 30238650343447) (lf 3375433) (lf 30238650343447) (lf 30238650343447)) (lf 16040452267) (lf 8560262142083443753096) (lf 7449894983)) (node (node (lf 1946378261) (lf 3424627) (lf 1946378261) (lf 1946378261)) (lf 11437233557518980268054) (lf 114912858317001) (lf 15906676909)) (node (node (lf 12013887651) (lf 123157382692916) (lf 12013887651) (lf 12013887651)) (lf 855786745484361882) (lf 136903761928345) (lf 2072701))) (node (node (node (lf 148439304618014) (lf 3391779) (lf 148439304618014) (lf 148439304618014)) (node (lf 129205167038635) (lf 139653681234026) (lf 129205167038635) (lf 129205167038635)) (lf 954875284611965122) (lf 193520556818464)) (node (node (lf 118209782145171) (lf 3391829) (lf 118209782145171) (lf 118209782145171)) (lf 3557187603) (lf 129207314800843) (lf 15638012073)) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (lf 66524279136297) (lf 6107586627) (lf 16040943823)) (node (node (lf 99517413499043) (lf 138550679928886) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 122060489179290) (lf 1720444884026638398))) (node (node (node (lf 10403111059) (lf 3211569) (lf 10403111059) (lf 10403111059)) (lf 7315267629) (lf 118211393167559) (lf 6778806307)) (node (node (lf 119307280507029) (lf 3318163) (lf 119307280507029) (lf 119307280507029)) (lf 1482805) (lf 14027432133) (lf 130307900334251)) (node (node (lf 12819095707) (lf 1245208) (lf 12819095707) (lf 12819095707)) (lf 833265998702641304) (lf 47834326425623) (lf 17248919785)) (node (node (lf 3691372583) (lf 1785946) (lf 3691372583) (lf 3691372583)) (lf 105015911309487) (lf 16980287645) (lf 17249050849))) (node (node (node (lf 99516071190675) (lf 3195197) (lf 99516071190675) (lf 99516071190675)) (lf 1433647) (lf 110514274869385) (lf 1603340847750594596)) (node (node (lf 10404224882845128286226) (lf 3457383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996881045) (lf 14027448523) (lf 68726792478765)) (node (node (lf 123156108132504) (lf 116559507521576) (lf 123156108132504) (lf 123156108132504)) (lf 11584825526706189451290) (lf 119311441764505) (lf 1859763)) (node (node (lf 10920724719606218145800) (lf 117661971955796) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 6644342851) (lf 69825498701855) (lf 3383707)))) (node (node (node (node (lf 11275534473) (lf 3277079) (lf 11275534473) (lf 11275534473)) (node (lf 8560118009301034123400) (lf 139652607492186) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 122610245099679)) (node (node (lf 47832447049751) (lf 3162443) (lf 47832447049751) (lf 47832447049751)) (lf 8781505959783715651750) (lf 50033081278531) (lf 196819964149798)) (node (node (lf 4093878293) (lf 3252619) (lf 4093878293) (lf 4093878293)) (lf 105015777091735) (lf 123709085556937) (lf 139104127590573)) (node (node (lf 29139809902627) (lf 138550545711156) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860085) (lf 9150593986187843141784) (lf 208915598770236))) (node (node (node (lf 13825851550) (lf 3227941) (lf 13825851550) (lf 13825851550)) (lf 129205167022243) (lf 1026937276964864197) (lf 15101321433)) (node (node (lf 963870386017198226) (lf 3539285) (lf 963870386017198226) (lf 963870386017198226)) (lf 3959840803) (lf 1053962173398221003) (lf 61030211084387)) (node (node (lf 2080595991) (lf 3539325) (lf 2080595991) (lf 2080595991)) (lf 66524279119897) (lf 46734814781461) (lf 140203773485263)) (node (node (lf 125905692598437) (lf 116560715481146) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022429913244) (lf 15101288605) (lf 140754603065534))) (node (node (node (lf 1220629) (lf 3473717) (lf 1220629) (lf 1220629)) (lf 90673421238059478307651620) (lf 117661570236615) (lf 7181459523)) (node (node (lf 119309428007061) (lf 3440993) (lf 119309428007061) (lf 119309428007061)) (lf 33538930286613) (lf 15906480325) (lf 131407411765419)) (node (node (lf 14966841503) (lf 119856968712216) (lf 14966841503) (lf 14966841503)) (lf 1116994424494424216) (lf 1540282755446259734) (lf 17248886961)) (node (node (lf 100617059377319) (lf 2031736) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 1135030266031079580) (lf 3187075))) (node (node (node (lf 117110136283283) (lf 3277119) (lf 117110136283283) (lf 117110136283283)) (lf 3154468903) (lf 128106595147913) (lf 128108474425541)) (node (node (lf 120407060603027) (lf 3391851) (lf 120407060603027) (lf 120407060603027)) (lf 846776247694688404) (lf 13893198023) (lf 13429788191944845393964)) (node (node (lf 2885984291) (lf 125355600674856) (lf 2885984291) (lf 2885984291)) (lf 105016045559963) (lf 136903762043081) (lf 25233924152)) (node (node (lf 92919941079177) (lf 128657088397396) (lf 92919941079177) (lf 92919941079177)) (lf 6644392003) (lf 69825364451407) (lf 3195149))))) (node (node (node (node (node (lf 548883) (lf 3162383) (lf 548883) (lf 548883)) (node (lf 97318121808009) (lf 123159664394326) (lf 97318121808009) (lf 97318121808009)) (lf 15235342531) (lf 123710025195735)) (node (node (lf 810733705035423890) (lf 3195205) (lf 810733705035423890) (lf 810733705035423890)) (lf 7449600047) (lf 128106595131529) (lf 130307766132901)) (node (node (lf 120409073868947) (lf 3342701) (lf 120409073868947) (lf 120409073868947)) (lf 31339772698647) (lf 16040845519) (lf 139104127639781)) (node (node (lf 11208532131) (lf 100067638165556) (lf 11208532131) (lf 11208532131)) (lf 105015911276699) (lf 123709622493337) (lf 141303956054201))) (node (node (node (lf 630829) (lf 3244315) (lf 630829) (lf 630829)) (node (lf 10994520702001000833058) (lf 139653010145376) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747289283) (lf 9371954918371161194702)) (node (node (lf 100615582834835) (lf 3178833) (lf 100615582834835) (lf 100615582834835)) (lf 11879702697) (lf 120410416455883) (lf 15638241481)) (node (node (lf 1286299) (lf 3473785) (lf 1286299) (lf 1286299)) (lf 855785096552431766) (lf 5839167571) (lf 7449960495)) (node (node (lf 55528894308389) (lf 116560447045686) (lf 55528894308389) (lf 55528894308389)) (lf 11658617006051033448476) (lf 1558297154224275482) (lf 140754468831420))) (node (node (node (lf 5570207763) (lf 3457321) (lf 5570207763) (lf 5570207763)) (lf 1417261) (lf 5302198343) (lf 17248821465)) (node (node (lf 18143619751945) (lf 3490135) (lf 18143619751945) (lf 18143619751945)) (lf 12148170899) (lf 5436448837) (lf 59930564976683)) (node (node (lf 6375858207) (lf 3473791) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 186922681532436) (lf 16040960209)) (node (node (lf 1026919682362613922) (lf 128655343566906) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 34638576148511) (lf 16980336797) (lf 17249067261))) (node (node (node (lf 29139004497941) (lf 3424567) (lf 29139004497941) (lf 29139004497941)) (lf 11879686309) (lf 1477224663142154308) (lf 15772442819)) (node (node (lf 7969822186296669536392) (lf 3424613) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464596172608667668) (lf 6376005711) (lf 1062978719843958954)) (node (node (lf 1297054836638056472) (lf 138548666662936) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 33539064487979) (lf 999917878962077846) (lf 1153052362329948336)) (node (node (lf 100067236438178) (lf 119860189937736) (lf 100067236438178) (lf 100067236438178)) (lf 1144019321196298398) (lf 53332690034767) (lf 3326211)))) (node (node (node (node (lf 1597587) (lf 3293455) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 138552827412566) (lf 128104447385737) (lf 128104447385737)) (lf 46734143692867) (lf 123710025162959)) (node (node (lf 1237015) (lf 3211591) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 8560226109437932765320) (lf 1044961022799544484)) (node (node (lf 981886983818403986) (lf 3482023) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307581975) (lf 53331750395977) (lf 139104127639725)) (node (node (lf 11476983971) (lf 116560312827956) (lf 11476983971) (lf 11476983971)) (lf 855787295844221082) (lf 136904298930377) (lf 140754200232120))) (node (node (node (lf 1679533) (lf 3178785) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 139653278580836) (lf 129204361732267) (lf 129204361732267)) (lf 125907840344261) (lf 9371954918370892693662)) (node (node (lf 118209782161559) (lf 3195219) (lf 118209782161559) (lf 118209782161559)) (lf 3691421747) (lf 129207314784459) (lf 128108474212521)) (node (node (lf 12684861589) (lf 3219847) (lf 12684861589) (lf 12684861589)) (lf 31339772813337) (lf 6107619411) (lf 8523735087)) (node (node (lf 95119098552483) (lf 125356540198966) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021045) (lf 14967070875) (lf 210015244632126))) (node (node (node (lf 3422773267) (lf 3309867) (lf 3422773267) (lf 3422773267)) (lf 7315234859) (lf 12027664488512367419458) (lf 827491)) (node (node (lf 10330428900450345598984) (lf 3440987) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550824099) (lf 13758980293) (lf 13355938164705535475754)) (node (node (lf 12819112095) (lf 98966247473176) (lf 12819112095) (lf 12819112095)) (lf 136901614280873) (lf 118761551593620) (lf 16040927409)) (node (node (lf 3154452519) (lf 1638472) (lf 3154452519) (lf 3154452519)) (lf 69823216672815) (lf 16980385997) (lf 17249067233))) (node (node (node (lf 10182836931263069331474) (lf 3359035) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 15906218149) (lf 114912455614661) (lf 59930162520133)) (node (node (lf 50031738724379) (lf 3359079) (lf 50031738724379) (lf 50031738724379)) (lf 103915996995749) (lf 6375989319) (lf 59930565189709)) (node (node (lf 123705863938201) (lf 102265856147496) (lf 123705863938201) (lf 123705863938201)) (lf 11584834534455804051498) (lf 123709622509781) (lf 811059)) (node (node (lf 89462576903014139050622984) (lf 136352864600136) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4765294659) (lf 69825498701911) (lf 3482023)))) (node (node (node (node (lf 145138219417609) (lf 3277077) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560118009301034123428) (lf 128657491050586) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412161093) (lf 140202833862815)) (node (node (lf 47830836387863) (lf 3408201) (lf 47830836387863) (lf 47830836387863)) (lf 12819226791) (lf 1663051) (lf 7449894951)) (node (node (lf 4093878299) (lf 3473779) (lf 4093878299) (lf 4093878299)) (lf 11437260579666835849238) (lf 14027448525) (lf 16980484301)) (node (node (lf 15235113123) (lf 125356405981236) (lf 15235113123) (lf 15235113123)) (lf 1548349) (lf 9150593986187843240136) (lf 25502392428))) (node (node (node (lf 1433759) (lf 3457315) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 138555109113976) (lf 102816082649251) (lf 102816082649251)) (lf 1026932878649893058) (lf 1585320401457250336)) (node (node (lf 118209782210711) (lf 3424597) (lf 118209782210711) (lf 118209782210711)) (lf 3959873587) (lf 129207314768067) (lf 136904835670185)) (node (node (lf 2214846487) (lf 3441021) (lf 2214846487) (lf 2214846487)) (lf 66524279136281) (lf 6107586579) (lf 16040943791)) (node (node (lf 125905692565667) (lf 139650191573046) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971869) (lf 15101288661) (lf 141304358756543))) (node (node (node (lf 12013723795) (lf 3375413) (lf 12013723795) (lf 12013723795)) (lf 4094009381) (lf 118211393151171) (lf 876643)) (node (node (lf 101715631349911) (lf 3342687) (lf 101715631349911) (lf 101715631349911)) (lf 33538661834789) (lf 1712333) (lf 130307900137643)) (node (node (lf 14966579355) (lf 109961363914776) (lf 14966579355) (lf 14966579355)) (lf 1116994424628740264) (lf 1540282755446358086) (lf 15906709713)) (node (node (lf 10846928735012546469922) (lf 1835104) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 105015911309471) (lf 1135030266031145164) (lf 17249018081))) (node (node (node (lf 117108257235091) (lf 3277117) (lf 117108257235091) (lf 117108257235091)) (lf 3288719399) (lf 119311039013063) (lf 1603336999258325028)) (node (node (lf 10404368998033204142098) (lf 3506535) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571364) (lf 14027448519) (lf 68726792429645)) (node (node (lf 123156108116120) (lf 117659019165736) (lf 123156108116120) (lf 123156108116120)) (lf 11584834533905444192282) (lf 123709622509769) (lf 1851570)) (node (node (lf 10920724719606218129416) (lf 119860995244116) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5033746499) (lf 52232909938767) (lf 3178761)))) (node (node (node (node (lf 13423018121) (lf 3375385) (lf 13423018121) (lf 13423018121)) (node (lf 8560118009301034107016) (lf 125359358771296) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953868503918762827842) (lf 140202699612367)) (node (node (lf 10256632915856673923090) (lf 3195211) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1450033) (lf 58829979639883) (lf 196819158614054)) (node (node (lf 10478020867438799962132) (lf 3375481) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 105015642841239) (lf 14027432137) (lf 9298226494919463764140)) (node (node (lf 55528088969251) (lf 139650057355316) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860077) (lf 9150593986187708924056) (lf 208915598770236))) (node (node (node (lf 1204243) (lf 3227943) (lf 1204243) (lf 1204243)) (lf 837765199746654370) (lf 1630279) (lf 15101321425)) (node (node (lf 963870386419859607) (lf 3359063) (lf 963870386419859607) (lf 963870386419859607)) (lf 3959840787) (lf 1679437) (lf 61030211084363)) (node (node (lf 4228112411) (lf 3359103) (lf 4228112411) (lf 4228112411)) (lf 66524279021593) (lf 186922681647172) (lf 140203773485231)) (node (node (lf 125906229469349) (lf 117660227125306) (lf 125906229469349) (lf 125906229469349)) (lf 1135011022429847708) (lf 14698586317) (lf 140754602934462))) (node (node (node (lf 29138736029715) (lf 3506485) (lf 29138736029715) (lf 29138736029715)) (lf 11879686315) (lf 117661570228418) (lf 7181459491)) (node (node (lf 101715631349897) (lf 3490145) (lf 101715631349897) (lf 101715631349897)) (lf 11363464596172608782372) (lf 1941709) (lf 129207851638955)) (node (node (lf 8191210140627843104918) (lf 123155503644696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 12617996332616565440534) (lf 15638077617)) (node (node (lf 100617059360931) (lf 2064508) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833775) (lf 1135026967093543068) (lf 3195139))) (node (node (node (lf 99516339658901) (lf 3309887) (lf 99516339658901) (lf 99516339658901)) (lf 4228243499) (lf 119311039013061) (lf 128108474425509)) (node (node (lf 120409073885339) (lf 3457387) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 14966972619) (lf 15906726117)) (node (node (lf 2886000675) (lf 128654135607336) (lf 2886000675) (lf 2886000675)) (lf 103916399648939) (lf 119311441666201) (lf 25233924152)) (node (node (lf 128104447402149) (lf 136353669906516) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 69825364451359) (lf 3244301))))) (node (node (node (node (node (lf 548899) (lf 3211535) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 125358687682646) (lf 128104984289445) (lf 128104984289445)) (lf 15235375299) (lf 123710025195727)) (node (node (lf 954848893111279762) (lf 3227973) (lf 954848893111279762) (lf 954848893111279762)) (lf 11879702699) (lf 119311039013001) (lf 128108474179749)) (node (node (lf 837756402579759250) (lf 3162479) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307680295) (lf 8781650092566125297862) (lf 130307900350669)) (node (node (lf 11476967587) (lf 102266661453876) (lf 11476967587) (lf 11476967587)) (lf 105015911211163) (lf 136903762026697) (lf 136904835801273))) (node (node (node (lf 147339658756124) (lf 3277083) (lf 147339658756124) (lf 147339658756124)) (node (lf 10994736874783114616866) (lf 128658162139236) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907840311491) (lf 8265145767599913156766)) (node (node (lf 118207768879251) (lf 3211601) (lf 118207768879251) (lf 118207768879251)) (lf 11879686313) (lf 129206509478091) (lf 15638241449)) (node (node (lf 10805813397) (lf 3506553) (lf 10805813397) (lf 10805813397)) (lf 855784546461073558) (lf 6107603027) (lf 69826438324303)) (node (node (lf 55528894341157) (lf 117659958689846) (lf 55528894341157) (lf 55528894341157)) (lf 11658900734477227884572) (lf 1558297154224209946) (lf 2089087))) (node (node (node (lf 1812127763) (lf 3522857) (lf 1812127763) (lf 1812127763)) (lf 3288703019) (lf 5839069255) (lf 17248821409)) (node (node (lf 84626873552489231146975240) (lf 3539287) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12550856883) (lf 7315529805) (lf 61030076801099)) (node (node (lf 86441664369572614550798358) (lf 3506559) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614297257) (lf 14564368581) (lf 16040960177)) (node (node (lf 1026919682631049378) (lf 136351925076026) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823216705591) (lf 15101239501) (lf 141304359002337))) (node (node (node (lf 46731190542357) (lf 3473719) (lf 46731190542357) (lf 46731190542357)) (lf 12685025453) (lf 1477220814650114056) (lf 15772442787)) (node (node (lf 7969822190145161576584) (lf 3457381) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447603) (lf 7449747535) (lf 1071985919098699946)) (node (node (lf 1297089471455674396) (lf 139648178307096) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 33539064487963) (lf 122060287959190) (lf 1153052362061512880)) (node (node (lf 1384489) (lf 123158724870216) (lf 1384489) (lf 1384489)) (lf 1144019321196232862) (lf 69825498701915) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3326223) (lf 1597603) (lf 1597603)) (node (lf 101716705222793) (lf 139652339056726) (lf 101716705222793) (lf 101716705222793)) (lf 55530236715075) (lf 140202833862871)) (node (node (lf 30238247673875) (lf 3227975) (lf 30238247673875) (lf 30238247673875)) (lf 11745452199) (lf 8560262138234951729288) (lf 1062975421309026468)) (node (node (lf 1286173) (lf 3359091) (lf 1286173) (lf 1286173)) (lf 11437260579666835947558) (lf 1513254010252525640) (lf 16980484325)) (node (node (lf 12013854883) (lf 117659824472116) (lf 12013854883) (lf 12013854883)) (lf 855787295844155546) (lf 123709622395033) (lf 136904768684216))) (node (node (node (lf 13691617436) (lf 3211553) (lf 13691617436) (lf 13691617436)) (node (lf 102815948431523) (lf 136355146301546) (lf 102815948431523) (lf 102815948431523)) (lf 125908377215173) (lf 1843297)) (node (node (lf 100615985488019) (lf 3227987) (lf 100615985488019) (lf 100615985488019)) (lf 3959857203) (lf 120410416439491) (lf 16712016073)) (node (node (lf 1286293) (lf 3375485) (lf 1286293) (lf 1286293)) (lf 66524279136309) (lf 5839151171) (lf 13503584176538449985582)) (node (node (lf 99517145063587) (lf 128655075131446) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 14698504347) (lf 210015244501054))) (node (node (node (lf 10134659219) (lf 3522861) (lf 10134659219) (lf 10134659219)) (lf 3288703013) (lf 113812943986883) (lf 7181475939)) (node (node (lf 88520954929301) (lf 3490139) (lf 88520954929301) (lf 88520954929301)) (lf 12550824083) (lf 1679563) (lf 13355938164155175485482)) (node (node (lf 14966595743) (lf 100065759117336) (lf 14966595743) (lf 14966595743)) (lf 136901614280857) (lf 1761367) (lf 17248936145)) (node (node (lf 3691323431) (lf 1736788) (lf 3691323431) (lf 3691323431)) (lf 69823216672799) (lf 16980385949) (lf 17249050873))) (node (node (node (lf 10182981046451145187346) (lf 3391803) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 15906349229) (lf 119310502125765) (lf 59930162520101)) (node (node (lf 50031738740763) (lf 3408231) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447589) (lf 7449731143) (lf 59930565189677)) (node (node (lf 88521290514584) (lf 1376296) (lf 88521290514584) (lf 88521290514584)) (lf 11584834534455804051482) (lf 119311441764553) (lf 679987)) (node (node (lf 10920724719606218145828) (lf 138551887888456) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5033730115) (lf 53332690001951) (lf 3514795)))) (node (node (node (node (lf 145140366901257) (lf 3162391) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560081976655523119240) (lf 136354072559706) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 122610245099727)) (node (node (lf 47832447000599) (lf 3457353) (lf 47832447000599) (lf 47832447000599)) (lf 16040452263) (lf 58829040083011) (lf 7449665575)) (node (node (lf 2214830101) (lf 3506547) (lf 2214830101) (lf 2214830101)) (lf 11437260579116744491030) (lf 14027448521) (lf 16980484269)) (node (node (lf 8338730055520019054755) (lf 128654940913716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504365) (lf 8265118743802991411352) (lf 208915598770236))) (node (node (node (lf 1695903) (lf 3522851) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 139654620758136) (lf 129204361715875) (lf 129204361715875)) (lf 1026937276696404162) (lf 1585320401457250336)) (node (node (lf 819742003801809042) (lf 3473749) (lf 819742003801809042) (lf 819742003801809042)) (lf 3691405347) (lf 981897982156300482) (lf 1117020815994978472)) (node (node (lf 4228128799) (lf 3473789) (lf 4228128799) (lf 4228128799)) (lf 31339638497305) (lf 102157552558725185994768402) (lf 17114718415)) (node (node (lf 125906229436579) (lf 1523770) (lf 125906229436579) (lf 125906229436579)) (lf 851282596235411612) (lf 15101288653) (lf 140203773386943))) (node (node (node (lf 12013756563) (lf 3391797) (lf 12013756563) (lf 12013756563)) (lf 7315234853) (lf 113263121064130) (lf 811075)) (node (node (lf 101715094462601) (lf 3375457) (lf 101715094462601) (lf 101715094462601)) (lf 33538661834773) (lf 15906513101) (lf 131407411962059)) (node (node (lf 12819095703) (lf 116558433779736) (lf 12819095703) (lf 12819095703)) (lf 1116994424628740248) (lf 1540282755446358038) (lf 17248919761)) (node (node (lf 96218610196643) (lf 1867876) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866551) (lf 1008926177527169180) (lf 1157564759124410592))) (node (node (node (lf 99516339626131) (lf 3309885) (lf 99516339626131) (lf 99516339626131)) (lf 4228259887) (lf 114912455614601) (lf 1603340847750348836)) (node (node (lf 120407194837147) (lf 3539303) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571348) (lf 14966989007) (lf 68726792429613)) (node (node (lf 1335331) (lf 119858042454056) (lf 1335331) (lf 1335331)) (lf 105016045559987) (lf 136904298930391) (lf 2039929)) (node (node (lf 97318121824421) (lf 123159530176596) (lf 97318121824421) (lf 97318121824421)) (lf 5570617411) (lf 69825364451415) (lf 3227913)))) (node (node (node (node (lf 13423149193) (lf 3490073) (lf 13423149193) (lf 13423149193)) (node (lf 1400875) (lf 128657893703776) (lf 1400875) (lf 1400875)) (lf 11953940561512800755778) (lf 140202699612319)) (node (node (lf 10256777031044749778962) (lf 3260747) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 26941189365801) (lf 58829979607107) (lf 196819963920422)) (node (node (lf 10805813403) (lf 3408249) (lf 10805813403) (lf 10805813403)) (lf 855785096552530086) (lf 15101206733) (lf 1957999)) (node (node (lf 55528894275619) (lf 102266795671606) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860061) (lf 1794139) (lf 17249050861))) (node (node (node (lf 1543675923) (lf 3309863) (lf 1543675923) (lf 1543675923)) (lf 1053937981860438178) (lf 47833655337027) (lf 17248821471)) (node (node (lf 963870386419851410) (lf 3408215) (lf 963870386419851410) (lf 963870386419851410)) (lf 12282405043) (lf 5436448843) (lf 61030211084331)) (node (node (lf 6375596059) (lf 3383707) (lf 6375596059) (lf 6375596059)) (lf 101717107974313) (lf 186922681647124) (lf 1144045712696787118)) (node (node (lf 125906229502117) (lf 119859250413626) (lf 125906229502117) (lf 125906229502117)) (lf 1135011022027194524) (lf 16980336853) (lf 1153061708313116862))) (node (node (node (lf 46730922074131) (lf 3522869) (lf 46730922074131) (lf 46730922074131)) (lf 11611234469) (lf 1646665) (lf 15772459235)) (node (node (lf 6789122479188201341064) (lf 3514795) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608782356) (lf 1695823) (lf 1071986469458690250)) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (lf 34638710399027) (lf 122610110881943) (lf 1153052362330144976)) (node (node (lf 95668787273890) (lf 2080894) (lf 95668787273890) (lf 95668787273890)) (lf 140200551833759) (lf 1135030265628426396) (lf 3219847))) (node (node (node (lf 117108525703317) (lf 3350935) (lf 117108525703317) (lf 117108525703317)) (lf 7449468971) (lf 128107132035269) (lf 130307497681093)) (node (node (lf 102815008776339) (lf 3178861) (lf 102815008776339) (lf 102815008776339)) (lf 1499191) (lf 16040714443) (lf 16980484331)) (node (node (lf 3422871587) (lf 136350717116456) (lf 3422871587) (lf 3422871587)) (lf 103916399648923) (lf 136903762043033) (lf 25233924152)) (node (node (lf 101716705222823) (lf 138552693194836) (lf 101716705222823) (lf 101716705222823)) (lf 13624713411) (lf 69825364418639) (lf 3260685))))) (node (node (node (node (node (lf 141841429446674) (lf 3244303) (lf 141841429446674) (lf 141841429446674)) (node (lf 101716168319113) (lf 128657222615126) (lf 101716168319113) (lf 101716168319113)) (lf 1017924579749298371) (lf 140202833862875)) (node (node (lf 954862087519248530) (lf 3342661) (lf 954862087519248530) (lf 954862087519248530)) (lf 11879702695) (lf 8560262142083443769540) (lf 1062977070778040516)) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307680279) (lf 1712209) (lf 130307900350637)) (node (node (lf 12013838499) (lf 1474612) (lf 12013838499) (lf 12013838499)) (lf 102816351084699) (lf 119311307448473) (lf 140754200363224))) (node (node (node (lf 1417373) (lf 3440925) (lf 1417373) (lf 1417373)) (node (lf 96218878664867) (lf 136354743648356) (lf 96218878664867) (lf 96218878664867)) (lf 125908377182403) (lf 9371954918371161194654)) (node (node (lf 100615985504407) (lf 3342673) (lf 100615985504407) (lf 100615985504407)) (lf 97318457409704) (lf 120410282221763) (lf 136904835899593)) (node (node (lf 12684894365) (lf 3539321) (lf 12684894365) (lf 12684894365)) (lf 1515577) (lf 5704933443) (lf 69826438324271)) (node (node (lf 10773132750418941878306) (lf 119858981978166) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 103916399665325) (lf 1558295504352788506) (lf 69826438225983))) (node (node (node (lf 3422740499) (lf 3195179) (lf 3422740499) (lf 3422740499)) (lf 3020251173) (lf 5839052867) (lf 9445746397715736690848)) (node (node (lf 10330428900450345598996) (lf 3359067) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12282388643) (lf 7315497029) (lf 61030076801067)) (node (node (lf 10805829787) (lf 3539327) (lf 10805829787) (lf 10805829787)) (lf 136901614297241) (lf 14564368533) (lf 17248936169)) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 16980386005) (lf 17249067257))) (node (node (node (lf 46732801155093) (lf 3506487) (lf 46732801155093) (lf 46732801155093)) (lf 15906250925) (lf 1477224663142154248) (lf 1053967672365564066)) (node (node (lf 7969822190145161560200) (lf 3506533) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973740197) (lf 6375989323) (lf 1941613)) (node (node (lf 88521357631641) (lf 98967321215016) (lf 88521357631641) (lf 88521357631641)) (lf 34638576115755) (lf 118761685827734) (lf 1153051262549885104)) (node (node (lf 22542605918217) (lf 125357748158536) (lf 22542605918217) (lf 22542605918217)) (lf 1144019320927797406) (lf 53332690034719) (lf 3416479)))) (node (node (node (node (lf 13020446866) (lf 3195157) (lf 13020446866) (lf 13020446866)) (node (lf 128105521160329) (lf 123159932829786) (lf 128105521160329) (lf 128105521160329)) (lf 46734412128323) (lf 123710025162911)) (node (node (lf 47830433718291) (lf 3342663) (lf 47830433718291) (lf 47830433718291)) (lf 12819226795) (lf 8560262142083443769480) (lf 1062977070777794724)) (node (node (lf 2214830107) (lf 3391859) (lf 2214830107) (lf 2214830107)) (lf 11437260579666835947542) (lf 1513262256791076940) (lf 15906676941)) (node (node (lf 15235080355) (lf 119858847760436) (lf 15235080355) (lf 15235080355)) (lf 846779546229620890) (lf 136904298930329) (lf 1153058409375531192))) (node (node (node (lf 385055) (lf 3277089) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 138554169589866) (lf 129204227498147) (lf 129204227498147)) (lf 125908377247941) (lf 193520556818512)) (node (node (lf 118208171532435) (lf 3375445) (lf 118208171532435) (lf 118208171532435)) (lf 3557187619) (lf 129206509461699) (lf 16712016041)) (node (node (lf 1548445) (lf 3391869) (lf 1548445) (lf 1548445)) (lf 31339772715033) (lf 5839151123) (lf 17114718443)) (node (node (lf 125905424130211) (lf 136351656640566) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 122610245001371) (lf 1720444884026638398))) (node (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (lf 4094042157) (lf 118210990497987) (lf 6778806339)) (node (node (lf 101715094462613) (lf 3277151) (lf 101715094462613) (lf 101715094462613)) (lf 6863008549520194945170) (lf 15906480331) (lf 131407546245291)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 52232641470535) (lf 17248936113)) (node (node (lf 3691307043) (lf 1753174) (lf 3691307043) (lf 3691307043)) (lf 11732412989545260630046) (lf 16980287693) (lf 141304224751841))) (node (node (node (lf 86321931657363) (lf 3178813) (lf 86321931657363) (lf 86321931657363)) (lf 8707709976289488486564) (lf 128106595147973) (lf 1603340847750594628)) (node (node (lf 50031738707987) (lf 3424615) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447573) (lf 7449862223) (lf 68726792478797)) (node (node (lf 123156108132508) (lf 109962437656616) (lf 123156108132508) (lf 123156108132508)) (lf 11584834534455803985946) (lf 136903762043093) (lf 203416228479026)) (node (node (lf 10920724715757726105608) (lf 139651399532616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5570601027) (lf 69825498701903) (lf 3547567)))) (node (node (node (node (lf 110512261243017) (lf 3227927) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 138553095848026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042054213) (lf 140202699612375)) (node (node (lf 47832446984211) (lf 3490121) (lf 47832446984211) (lf 47832446984211)) (lf 16040583343) (lf 58829979623499) (lf 196819964149830)) (node (node (lf 4093911069) (lf 3539315) (lf 4093911069) (lf 4093911069)) (lf 101717107957911) (lf 15101206735) (lf 139104127590605)) (node (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (lf 33539064504349) (lf 9150593986187843240088) (lf 25502392380))) (node (node (node (lf 1695919) (lf 3178789) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 139654889193596) (lf 129205167055019) (lf 129205167055019)) (lf 1026937276964839618) (lf 193520556703776)) (node (node (lf 963857191877664914) (lf 3490133) (lf 963857191877664914) (lf 963857191877664914)) (lf 3691405331) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 6375612447) (lf 3506557) (lf 6375612447) (lf 6375612447)) (lf 66524279119913) (lf 1744981) (lf 17114718383)) (node (node (lf 99517413531813) (lf 109963645616186) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429913260) (lf 16980386011) (lf 140754603065566))) (node (node (node (lf 801725406134829203) (lf 3424565) (lf 801725406134829203) (lf 801725406134829203)) (lf 7315365933) (lf 117661167575234) (lf 811043)) (node (node (lf 119309428007063) (lf 3408225) (lf 119309428007063) (lf 119309428007063)) (lf 29140480991253) (lf 1679557) (lf 131407411962027)) (node (node (lf 14966579351) (lf 117657945423896) (lf 14966579351) (lf 14966579351)) (lf 1116994424628641944) (lf 1540278906820018198) (lf 17248886993)) (node (node (lf 100616656707747) (lf 1917034) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866543) (lf 1135030266031145116) (lf 3162371))) (node (node (node (lf 117108525670547) (lf 3162431) (lf 117108525670547) (lf 117108525670547)) (lf 7449485359) (lf 128107668906183) (lf 130307766132963)) (node (node (lf 102814874558611) (lf 3359083) (lf 102814874558611) (lf 102814874558611)) (lf 828761849185206420) (lf 16040730831) (lf 13429720636300764741676)) (node (node (lf 2617548835) (lf 123156577386536) (lf 2617548835) (lf 2617548835)) (lf 105016045559979) (lf 123709622509721) (lf 3080313)) (node (node (lf 101716168335525) (lf 125358553464916) (lf 101716168335525) (lf 101716168335525)) (lf 6644359235) (lf 52232909938719) (lf 3178765)))) (node (node (node (node (lf 368669) (lf 3162395) (lf 368669) (lf 368669)) (node (lf 58827831877675) (lf 136354475212896) (lf 58827831877675) (lf 58827831877675)) (lf 117111478853827) (lf 140202699579599)) (node (node (lf 10256777044239291965458) (lf 3293515) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 167129056133164) (lf 12175256455500821782594) (lf 1612349146315407398)) (node (node (lf 10537361557) (lf 3424633) (lf 10537361557) (lf 10537361557)) (lf 855785096552530070) (lf 15101206729) (lf 8523735147)) (node (node (lf 29140078370853) (lf 1490998) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810925) (lf 50033349713947) (lf 17249050813))) (node (node (node (lf 1812111379) (lf 3375401) (lf 1812111379) (lf 1812111379)) (lf 1053944578930204834) (lf 4899528771) (lf 123710025179345)) (node (node (lf 1253401) (lf 3424599) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 5167996997) (lf 59930565173323)) (node (node (lf 4228112407) (lf 3408255) (lf 4228112407) (lf 4228112407)) (lf 101717107974297) (lf 1531270608053633044) (lf 16040960233)) (node (node (lf 810742502202319010) (lf 123157785346106) (lf 810742502202319010) (lf 810742502202319010)) (lf 1564735) (lf 14698586269) (lf 140203706269886))) (node (node (node (lf 46731190509587) (lf 3359031) (lf 46731190509587) (lf 46731190509587)) (lf 12684992683) (lf 44535120453701) (lf 15369789635)) (node (node (lf 7969714099905612644488) (lf 3375461) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363446580124630417428) (lf 5436465227) (lf 1071986469458690218)) (node (node (lf 53328528793625) (lf 128653061865496) (lf 53328528793625) (lf 53328528793625)) (lf 34638710399019) (lf 122609976533143) (lf 1153052362330144944)) (node (node (lf 100066833784994) (lf 116561655005256) (lf 100066833784994) (lf 100066833784994)) (lf 860289795624386718) (lf 1826911) (lf 3227907))) (node (node (node (lf 117110136316053) (lf 3547567) (lf 117110136316053) (lf 117110136316053)) (lf 4228243495) (lf 114912455598217) (lf 125909316706469)) (node (node (lf 120407194820755) (lf 3195245) (lf 120407194820755) (lf 120407194820755)) (lf 31339772796951) (lf 14966972615) (lf 15906726093)) (node (node (lf 6644129827) (lf 138549740404776) (lf 6644129827) (lf 6644129827)) (lf 103916399583387) (lf 123709622493385) (lf 25233924152)) (node (node (lf 128105521160359) (lf 139652204838996) (lf 128105521160359) (lf 128105521160359)) (lf 15235326147) (lf 69825364418591) (lf 3293453))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0c3d14c3f8cce1dca61ec71f0d2d30ee2f587a898730acc53d4c379496308261ac2b3061d292e52588e298670d0415e82f29863111434d4c2f8e3e1a62616c4150cdd30ae206843d08c930a629687d6984f073434d4c258a4e14a4532481b90be24f440d4c23888a155a610c6e90f29307e0e68310983b0acc3b747db92561f6a535ca6b0061306e04a8556983302541884c1785560c3a60ac6cd0d96130424f4c1380c60b7259fc067167d296e52d88ea8fef1fdc0124c11872629365e98796923f293448f4c0f8a463036033853c9817105c3374c0986721dea3ecc40909151f5e3ec87d6980f1fc445d8c05888a154a601c6e90f2530063bb806717ff2494586853c97fb019c16e4bfb8c9a1ba45fcc4170cde2fde52688e297eb1e4c5e9cbd3125d2fce20b866f161214ea10fc21f0442168c2d080eb01de2fc624e849714c92266494889887730ff42658436876f0ee401383b697df1e8c2e88b6097db1e5c49687f11276295a5c2c51d17092fae02980b497d3133425a4be789b600b42e6871a97cb135c2184be389ae10da5f0c56508e615a2538c5c314e12f7e2c6864697bb15c42b34bdb951e1dda5ecc76717af0a2c3ae41d583aa085a5eac53f116322c45e9c7e717a324743bb4895921622525e7c6e70d0d2f361e28b7897972bfc48e4bc984d200b25e3c34d0f152f161a6878895af2b5c34b4bc395fe150a5e0c3270f152efe0e38320977b1e4c5ddcaed12592ee63978a9e976f24f446f4bb58bd62de45d9cacf0aa522fe49088be976324f445d4baf9576237a5d6c031079e20244838878975706ec352868890e324ac43848d387660ec44694ba98ca62e9e2228696974b19743b94ba383761a945d0c65d0df61a225cfc815125220aa5b6c4e316d9234e389802c901b234c3f2c0310fca20325cec39906d92e6e475893d11212e6629585e10b452e5e3b886de972b040c2d84b9386821e325c8c3fb08a92e3e0818390908b1c3c01647ef8fde21125c6caed11bd2e2e39487a897132c2c55b4b87885a1a1a5c2c70f0ecd2d863898b609707292c42b4ad795ae23ca5c0ca4b11652dfe325869696fb192c34d4b7b858a0f541c54b798bd61eb25bbca5b12752dd657688d496331ee458c87ba96e70a4c01c47ed916e1e5c3f6893696e30d043c54b6f8fda24943bd4b6d89ca1ea25b5c86f07492156498885496d32c443d44b678c0615925b2c89316c724c44704b618e2a00b25afc925103b237440e4b5d8d5a1e1a5adc71f0d3d2d663f4891e903f24a440f4b578fd2247c3bc4b558d662bf25a9c15907cd2d4615f838a969f00c40798805104324ac4104b4d8aa613b43d44b4b8fe224ec3d64b4987560e2a5a3ca870d352d1639a85170ec52d0e4918a870d312d06217802c967f148c29f4843857a0d0418f47eb8fd6210a59ec615167712c42d84b398e3200b259bc77d166b1e5c599c91d166324c44974b2f8fce24bc3cb4b2d8ade1e32595c56f0f152ca642a87e7108207ba58fc575163d2c9e3f388ec964b17943d64b238bbe1592590c56b163f18342b24adb95b607ba58ec6190ad12c6e56282da90bb1fbc42e4b198c422c5e39b8038962b22c43f38b13923a1dea588caef0ef52c3e15e833d06412c363f688b6961714fc584c8e5121622d2583c53f160b0b7c581c8b71603237442d4aff926222c257ec34b0f192bee32582df0ce6216653f885895f31ca43d54af78fa22bd638687a295e706ec1094af18efe1eac577c91b15db24f449d4aeb8efe2ba634b8ae79576246a572c77105e52b8e30b856895c3110c34b4adf8c9619ca41dc919107521ae3f8886a95bb1fc448d877c95b7210c3f589230ef92b664928ad788ca225e3f6889695ab1c0c3d14ad38b0a1e1a568c4490aa613bc34b4acf917e2b364908940911b24644464acb8ca61dba2f9c52b0be611242a94ac988761a5a563c56d0acd2b163be8a8d951a2152561c2bd06820c82560c7d30f0d2126412890710912afe156839905b52af61558329039a0b7c34d8853157724f44754ab989ae00b255bc4170ce52ad63258670956704bc2ec84cd09b61b8a558c7c90b1e1e2a557c5250edd2ab62b7856495571a2c34484d90e2200b2554c68b0d1213642184aa78a022a82552c2390dc92a8e32686e90d9123de49e88f695430a5c01c4a9f8f8e1eda54ec64d0d992a6e2678261005920fe49e883e953308a41c64a9787b22a561eb8038952719843b94a918e6a1f0c3db4a8f91c22a36498891c9517026404b8a5295132194543c90b11e12a1602c853c950704bc1c54a818cde29fe3f588e494fb02541874a7b839a0c3253aca75117529e630e8a778c3600e253ac7f1115d29ce34686870d5206fa531c007034a298a538c5c1005929be36f86e504da29b6267802c94d720143eec0250fba1fe23ebc7d7000d29a633184b30dc5299e0348a65800e298e01287d712521fda530c77d061a246c52fc93d10bd296652c880294bb22ec52dc7f112361dda52cc92911451c2638587090059295e1e287aa94ab105c4f24a53839e0744528c00700621f6c4958804949f20140184a4d8f26292e3f4893294931dbc3bc890d127a246a523c3ff07fa1b72522c34301c9290e0558566948301fc2a54a3f947a267c51f8331037625b251fc32705e628f64cf8a3b865a261a51cc11f0059) (q (ReplayFast.packedGroup 6 0x34645938d0d0ec6192c3738675130626844d38b6107662fbc4d1852515020aa448646758f8e348c69688b711ca2a5c172873705120f6c3db860d1a322c9c686876310be26144b58b610cea0ecc154876d17de24344dc485f8f8e348c69688e505ca1cdc14487b70c1a34645938d0d0ec60acc33a885e955f243c3b7485f8dce343c5b0812f17dd19d63e38675064e0cbc3c5857d12a119d60e682e505121cdc3e387b70c1a34b46918d191a1a1d8c32586e70bbe0f6c01983bf11ca22dc186885f10c2219449e89311216237c46a890f11e21a6c55786e716c204bc21d8d2317de04b44c589df13ea2d9433a819705f60be43c2834d17d6159a5b2c45f0c5d2abe557866f082e278a172cd2d05ca00e2593c6a113a92b5e0d78688921b192c37387a10e26175409682f9032e33e4338841711be26dc4d082eb927a243460e42e58f8e18843db871d02aa2ab45dc83dd1a5a2a5c1df88e51a46337c2b285690afa10ec5c8845508061dcc1548b6518820bac1728d1b0f121abc4ea864b15ae25d44b88697164e2aba56bc9511396273420b801115ad2d9638e86e70e1a1cfc3c483270696347c3258d0f1a26268c4d0894d082e00443378b6508c9347e4d58a2512f2194c689c1cd19ee1a5a472cd2d0f8e185c3dd87b717721cdc01c815102aa16c42b485c11a4122de69687c71a460b4445b86170f761edc54b873700720f740aa8cde916f34b43e38b191a2623946968a971a4a347c2b7857d18821c345088a25138227dc4ae85250ca60ab403388b70a79344e69687c70dfa1cbc62087b9152e344a472cd2d0f8e23942b78d311a49239669687c711ca1b9c6208d311a3d22de45b8aaf11ba2452472cd2d0f8e2394698cd091a5f1cdc1eb87b891cb1f1c6918d250afa2392696c61f152123964e6864b11ca34ae20b89ca91cb19bc472890b116a14ec2a1852500ce2562694c2a30e6e1d92693c6210c3e00e2692c7c71a46347c620870d0dce1e1c357873f0f6e1ee430b861f0c422fbc01c83db1a2227543258d0f034619c4472890b116a27444e689cb18bf149462f4d238af22d7268fcd130e6e1cd439787c71a3e185c2e087bb007205440aa85b10ad2348620084b69a3f04bc3e38d130e6a1cdc68f802b007218843dd8155163e2ab42ea4d1f825e0b441da4d1d8346105c67c4d1b8d421a3a68bc1210059344e3e387b70f72183430f86211a261e243c3857d0af2345c1a283df051234663af87650e26148268bc2d11a2a0d42689c7c70f721edc30f86210c1a1ab46868d131a2b0f6c01c4d1387be0a243d087629a230ab4155899c9a1f192c4b7897512e22a0620b8a81155d343626985209a1300e454b8d089a1700e41ee8d098c421eea42cc1a310b23262683c1550ad1337e66f85689a0b00341674c73983a31cc6314d03888a1dbc5938696900724a44014a819502244a42cc85905b534061fe84b6975f1a5c5d7866e99ff1dbc6398552920b24a44824cfd8062026c40489071031238649888e099f70ab416d4cf98a762c243394cf795120c3267ac7c10f6d33ce3e3878699e3071c34d4cef970214ea459c9211165238e49088e29997332c4a14abd83462af25f6c3990e3e2fb2676c6db0b6133ae08b863099d3194c38f8c8c90d321fc4344ae98c962ba2622c00b00a23112673c6db0721339602a810499c70b143b94ce180a20e2a56eca87118123ae56e88ea99bf1154005800d08060b3e1678772959b1dbc3d48acd1221337615f8ba499b70c6c3b94bcb8eee2f2c29d4cd985861dca5c3c6a3170d324e2f28c92960322dc58082dc99af11145bf430b86161a7266ac30f15160c32403c8070061334e04a8c2299a32ba43bb4ccf888a33362a988c11997242c478869699931c346204cc780622024483882f02c5331638e876299870af43b94b7596ea18c2660c71f1925236e46e88da997f002c0818c448f372ccc3cd4cbd8116156265dc1970ce132e61cc8796996f1b743b8838a8fe323ac3f8892d0f2524be373891e8fcf1f9c4978792907f1dbc0f7883f121932d63258c2699672aec4964cb180fe039a657cbbb0f2d32b63c98cab97761ea248fc91f0ef132a659888d6994f0d1c07248e191c22ad2652c6530d2d2a963328aa499471b9c3d14c9d80b2327242fc85f11d60c3434c83bf0e3a1ee2650c07905f12f760558bdc993f0d4c03f8356993b10242a54c9b98ea1dca64cc1a315692ede5db885e992f1b5c1c84c958afa2f1a649cb770f511fa647787e912821ea2648c5790f19323e03382de991b073434c4c8b8ede1a64593cb27121d32261868c879282218e4908862990b2504641c92111dd3206196877898ff019c5ffcbff0ef931f605580e498f7230c46e886681b3036406b805698f33074186890f1262218263bc7f1121a1dba63ac0090016199a639c8bd1262243a638c523088a105c2a98a750a7531be1df87ac98db0e4c3cb4c6b83462b7a45dc8bb0fe223543184c69869a039a633c33b0ef931965d8891a98c702542aa4b6f8aaa2dbc4614c61915e02543f888bb0aa9317e20b853a98bb148c29d4c5b8e3a1eda62ccbdb156d315e2f58c4898ab0d2c3c44c538a4614f2628c15f0c69313e5ed8670989b1dfc54786709897148c524493b8ef6246c3f8893b18931c7c3d44c478c9a19c2622c4b70b61310e02685689883) (ReplayFast.packedGroup 6 0x389e37386709c4b1624711c3470f15387e70f89869c4303bc5324e1f92da387c156852b0c9622ac49f87ad13b9387e0d182ad0a56192c63b8833115633fc46a8853106a213449f855513ba387609f83c70f5213b43fe882f0b4618c4075836102c60cd467d4e0f9152383c2d14e1b943628142f08a109c330cdc15685230ef6247448d892515fe22ac5d88e1791b6154c704c3f70c5d37ee4ba8a1503460cdc3bd8dfb12390fde1fb853d0a76018422f84c31c1138563258c769c270ab44554dff9bfe2502708c87f11ee087c3654e0f8aaa192c09c88ab01e20abc3ef88229c1b04cc022810f01e1382e1a387889c13107444086570fad381e1e38de89c0b205c4034e039b5a3806455893e9bff192c4184b9f826603ac0778163173e026a6fec1630fc620ba44ec163094222744174dfb855a2bfc42a88ab05be33ec327865100d201841ca87d70fee37e620c853a9bef1ddc6f7891c9beb24746f9cde50ef137c64fa89f30bc227c26f7c64b115537b64ad8de912b137ae41581629bd31494317863116da1ff44178163021e04542d1853d1166232a6f3c52b0aa937964b68337130d378e3bc8de19bc20cc419b89829bc3259c19689689bbf377c6f08a0f0bea280a6f0c5e50bd628026efca23141a178450c4ddd85660c326edc22b0dc137662a583fb0acd375e27a84ff091d375611c8d1e9ba711ec24087609ba302542ac4dcf935a1ba44d54dcd867600440f94dcb935e27146d68a349b9308e46c286de9b8f361436e4dc5806e13ec6e1c6e5118e08ea6e0c4ff09f6101a6dfc157017536f627f845a985f194c6174dbb9b6e26d26dcc3c5133d36de6d6899e9b6736cc6daca310dd228aa6d9ca311b5e28aa6d8c64b0dd219ba6d7c64d0cdd36b61e287ac996b28ac4c08cb5136536ae019862a9b531994313c2c10ee5188e31380350c45369e3a387510db9369633187729b47055c05b4da182ae02f264dc2f505f60b040e04aaf9356242c4c1493d92b202544d349318cca003a495c9210bb124a6213800e924304b42a5491981620c7a48bc25b0dbd245603f80e0920f0024161890692272e0c3ca45518aa20c42488c6df0d1a230e0c288c29217068c55f490780f223fe17b82f504d2070246ec2c70592003a468c4b3080d23362c288c98d4e1e32463c6dd04c21b92461c25d037d21f60d08ab4804b21f4012400790fa001a018c8d10061227e468889e8ffb241c3fe47e3920e1f8a3f0c9070fc12276483889c9017246440547df92321f7a41cc9191071205e48c88169023246440847f592321fd229ac92b0a6922b649588fe913724ac44d48479256211a407c92b101d209e494882690ef24a443b481592522052418c921106122ae4988aae901324c440448a992622322436c93110d921fe49e88c684b321fc12c480190fe2002426c8dd119920d646e88c28303242c0c0476f922e1dba419c9150edd20c6488876e9053244c3b74535915614d2413c8a90a69202e456853484b3213412c418190660602404c8310301200641a8180828b20a40a2411b904e046a018c80b00611ff64048030804b200401247fb8ff600923f1c7fd0049001e3f180068fc31f8400347df8fbe001a540c64d15012ebe3258bae80ab015464d4d9f8c9624326c5c65d1b152d6e3298b5a9abb0d3c6ae4b49857e2d22648c6a71921356e12e8d5a9a03132c6804d9d8d521e326cdc12f0bba366601583bc959712c4371490f9262243c5654d978a0613d43b24d958ebe13dc3b34d93802e123a6c8c4b10a09363e1958a7c91f7242c47d479b8f361dea47cc01701cd215e4908856900b24c447c47259af61c943fcc031100a24ac3fc87930de21bbc0124d8d84520a626c5c7050dba132c3434d8982a60e2a6c3c52b13e1361637f87010059360e38487a29b0308c41c44803900600c26bfc261047934962228d249afb18343dd4d7b87421e5a6bcc28305020c326bbc3cd1aeb17c43d64d7380c60e8416e47ff804a23443ff4d718bea35be29585529adb1da43374d6b8dce1a3226ac75f09aa1d926b4c2ab012a0cac1888c7b0ab1359e59888bc9acb10ec2b04d6381160c426b0c3f50d2d1f6e3ed800691e3248c48588f1123a24c4487864b0d2e1dbc6afc3f508952e5e5cb8388910b246444248839256220a6aec6b30b221e3a6adc1850389356600b80dc9aaf06340c583889aab2eec3ca4d538b221e326a8c25d0711353e1c682cb047935360e786570d31352e2f28c489a93143452cca590061351e118838c9a8b113c2b34d43857e0e226a0c4210d0d33861668ce09a7f113c2b04d3d8c2e1efa52dca5b0d35349669286969a771aa43c44d398d66324269bc6b30f1934d625784069a67194c4fc4d2d8a5627ca692c7690aad348621586869a3f0e441c4812114dd21163888844911324a44444cb399661a62477c92111de1a6268cc2b3078a0db2689ca57133d343e266802c87c705540ac8aac87c30f8c01983e098cb11143bb8c650ab1343649988d919d61e5a66fc5d10b9e00b260ec5cb0b9a00b2103c209040e12425f9c02900560ed258cc15907c924363bc8ae70d35239617b82f30256021245bc4d50a41217e3258bf28ceb1abc62a42e59a5a1f1c58c8d2d0f8e348c172873705121edc3068d190d5e1f1c6918d2d116e239454b82e50e6e0a241ed87b70c1a))) (q (ReplayFast.packedGroup 6 0xab40d18dfb160b0b7c29cc7690a7219ca12cc7ad078e0f2426f8de8800f276c0038e6904b1251e2be8e18905b0f1c3d5871d0e4e397c509425993a227643d4871d0f5a0f1c1e482ad06b62734292825909be394c2be895d1bda397c46c88d712be20c445486c50b41137e29282ad066a019c60688af117221fc42e85a306c20b7212cc1a304b215f42bc829d1bda254c46c8417116614ea14ec335043d09663c58327043e38a46dd421f80ce2c146064007928a236c49f88a9128222cc156835b194627ec50a85250bca20c460685a30b42192407580ef01da124c0038a27043e28b472f87030f461b8c097825f0522175411d84d7030a1a3210fc3f9127e22a44a3821f0cb6125c24d86bf0fb61f5c3fb8a4f072a067c14e8258800f0fe432686510fb6001c41688a102c618cc25e84df0941328e7348ca313a13a1629385290fad328e4a088b319463a144e68525181a394c2be895f12ba1a8472b4e539c52394c4cf4e85855a27342928acc994725044598ca3064e0cd43c5857d0af2255462f89529947068c4a0885719f60e4c325894111c6328c33841818302274a740c71f0f5506060c08986910314cc3ef4827878a30e20c0c9dd0302381c413896d1102275419b82ad0ef2247474089da9d0719cc52784c70fb93a060d1833710aa0b6c1c989d71ce71e8c2e88708910327544408e698bca2742440c9db13b2192c0d182ad0ade385c3c583271432210449f87ad17160f241e38db90d5a38a44e58011100607cc4278cdf04860a7a413c96d13ba060470382ad104e22042ef85e51422285432681a30ade15843c5843b064e28644768c3c9c2f15bc3c34881910224fc624488193aa068c3268b630ce21bac33982ad115621b429b871f0f5225046418c2f0392274438f87a9128a236c4a08c8307de14cc3eb88811ce6106a413c2ad0a6e153419b8e170bca284432681a30ef224745b18855115619c433982db05be010c37586ed07de0e5c41387f69c3b068c50c4e17866e24ea50ccb6310aa19cc64e82de830338747348a19144628844bb8a0f143e264470b83370bf217ec0c08a1c9cff15c473ec0ab0ac9286673485df1c3a381c50c85e50be217bc4ba898f142e285419b8e17142639f42b6871f0ca61de44918a871aca1a5a73ece1714260cdc4f1877b123a248c4928a87103a2154156871f0ca630bc34b88ab0396072421d843f100e1f7c02480430ac20b7c2b881e70192256250cce691c3a28d44c08a371432266c70b83370bc6179c51881818ef224740c089229cf7196473cc531115539de0b1863683032a1c1568653115614cc2988e750d321c8c40387df044206640c04e75839607245284e6993ba387473489da9ce714c429986530e3e0ab461786970396072422187df1c3e1f5c40383c906da0e5c1ca8e719cd61fda734ce691cdf25045ac8e6d8eee2762735c50b0c5d39a63d4871f1c2e275a733c68b0d0e09ac0df4e658e1a1d72731c0ab063d39861ca819f05b5387670e8e069cb7274472cc5e513a5385e70b8cde9c3f14cc29880ed14a138762b78e198d421e1a70bc7190cba1e8c134825f0d1a1b7c371842709fa2fa2703ce1f1c3a381c4ed4e098a4625044a288b3117e385c4184e078cd2377c72c8e07146a288c4c08a0d13fe38644cd4e079cb2377c70489f1141225cc500898d1406149419b877b123a246c4928aff11522bb446d853d0b461eb403380ed1c0d38266ef8e591c1226444cb898f1c92324c4ca871d1cbd38261568e610a56382472d8a1e9cc327cc50a85231cb71ddc48e891b11562ec457685530d221ea2704c2ad0cd214ac70487ad0f520f241e3871d159a397c72d8e61145938262958941128a22cc45f8b591062236c2a987771c1227ea730c777124a300446d8de89cbf19743818e5d8dba1e8c2668e549cb3377c72c8a23141a27fc4cd8523055a1a8472b8a310ca633fc4558c770876111445e88d7115e27bc2aa862f0c6214f429d850701821024243859112c939666ef8e5913e228044c68525055a1a8472b8acd140d39663508e59130d396e4f989f90a562b3272cce571bbe396415689f31426148c5664e59855a395c6ef852b159a275a72bc65d0e061e8c34384d71cab04bc2ea4e31959e1ea270ece1f1c6238744ed4e539b5a0f1419481cd1ca538764ee8e1d130d394e6438ddc9ca3194c6674e1d9c3a274a727c6a10d1138766ef89cf1c3a2742726c0f300da20444114e4b878a0c3a70ece1d12d92b36329871f1599387670e86491c96194c70e4e4b8a561a8438686870812392c2228553118220d444a894508c61ea4283871d0eb9392e4e589d7085a1a9c38186869c3b14ac1568cff115631dc41988bd11ae24fc429884d0aaa1eb43d48e1d032e1c7c38686a11a361a24222842d0cba27a2718ce31130d392638f8c929c63277471889ce9c8b1c7c5034e3192da377c7188e45128238be5ac8e2e9c8f109c2034e4593b20cdc3d487690ef6246c5d886910aa5390e2958e4191562f4271fc52b13a138f638f8a129c7713cc2904e1f9c3e275271cc653144938de38f8a249c6338c44e84e3587920f1c5354e31855a14ac63b891b1c621ddc4be4e338ee20c7a718c2ad0a5631dc48d8e2f93b238b619b87789c3f377c70f89ce9c5703043184e1f9c3e2742714c78b068e254270fce1f13a5) (q (ReplayFast.packedGroup 6 0xb740cc8061081e3a2e2f78e8a881f200c2078a4e800f001c4c34e8f9d1e1e8a02fc803149e3a6c5ff853b083210443fb805f0fb53a964018a4f1d4a3a6c5ff4ea580ca0174207c7f7081e1f6a751c6510c9e1f6a750c5eb1c79001e4e9800713b53a6e29385290fb5311e32e86889647218449f830f0f5a022c591409f8ef6247442a8a130a6a249446d891b15da06643f08e9b07920f1c3d38162800f311c003809f13b93a762918a0c96eb15f4711409f813e2dd474e8de512f93a7e5bb87ac9d3b2dd404f8e189d3310ec5bf4e918c962ada0b1ce9102c618c20f5c2ad0ef6247442a82df00ce01845098535124a236c48d8aed12461fac43687ab0f5a17c42f782771d32200c52787f31056213c3fb882102c603cc31b83730a1605ec00a829f03d509de13b828103d93a663bd891d15fe3a623f0c77b12362bb43d685ef0be21eac48e88550a6a21b457f8199055a3a4c3f085270a760fc61f888aa8fc31f843ef8825100e03cc13e83729d371dec48e88550a6a246c5768aff0f521eac2f885ef078e3a6640188070fee103c74987de96eb027c2ce896d1bf62dd42ef85f10bde17ac4ec89cf1d2e1e9c730877b123a215429a886d055a1e8c1c9836d06d63a4c5a74e978ef6247442a8a130a6a249446d8aff055a1eac68983c71006201c41587f7081e3a4c3ef819905be019c74ac95102c602ac31b85650a1615ec4e54e938a5201845ff440f8a4e103c29d4e77861e35e4702809c96eb37ec15687ad07920f1c4ec877b123a24945b1885511b614d450986311d22058c73b8b749d2320ac4018e8b96da18ba5bac06705be06645ba4e098ef6276204fc96d013e0c9c1948335133e25447458e290b221e244e789cb0bd631c4593409f92da027c7048e910bbe1e9c730835b0e3a0ab43d1839317e6170c67d83b510a60994435836d01d21d7c3b186ad0a4213c42d84e9192da3824730871d06b61e8c1c985c319f60ed442d826511b618bc28387629c1339847044e8f8e3229c2730c5c316c138260d1871d06b61e8c2e183b504ca2754350875e96eb1e8c1c9806705ba216c58688db181a150c318862f1d0a058426187f6813f25b45ba85f10bde17ac7048e61013d3a1e3268a06853b019c20b8542813f1eac1e38a57055a344c4e787fd149e3a2c40c806714e20b7c14e824310b614a4586881d013e150c06380c902c200443ee89cb083215e44ea86a70f0d39864a088e310ae3a1a704cb750bd617bc2f8896d034606647048e609d13071c6174e618f560f1c1568d1313aa273c4038a710e321e8c1c98e8b00ce0b7442d8b0d181a149c29487de9c1325b45ba85eb0bde17c44a088570a6a24fc43688e3033e0664156859d1c120f1c4038a4f1cee1e8c1c982dd00c2395c73087de9c1325044718e771282215c29a893f10da218c156859d0f460e4c16e836d00c2019c0798823102e027418789cf12a23a244cf4b7592da1ea44a088e310ae2dd474383c90f52068c4a088e31cee24fc436894110c60ab43d18e090726267c1b68139061d2dd64b68b750f52250442b88e3055a36e47478e8799f60e4c7434e8f834627543868e099282215c3d1839305ba38240338e8d939e3a2e4a88e898afa38a25bac59d0f52250449f886d10ae14d41568e8907260b741b6806100ce03cc40f882b02c62dd2744c96d0f5225044718e879cee1e8a741c579092139de37385c314e21c2438c89d713aa19340d186709cc3149c32c88309cbf199411786de9c7b148c2aa4dcd812a2522447c523106114d6156839700d20b720c0c9fd12fe28cc44785eb0bde17c42ef83370ef2246c52f82ad03021e9c29a4d6185ba04441b6453592fe28cc19b85350e3a1c7c517865d0ee60b1c164800f09661bec36e453594f626c20c0ca0b12fe28cc4fe83370ef2247442a8de912362bb44918a8710da167415687ab14ae0f1c4d88a4f1cfe258c0c082db05ba066402d80631cae1f6c32c8d61115506065058a57136227f473f89630f560f1c527897f146621546f48805066e0ab42ce839706be1f746e682df00b60604517865d0ee60b1c164800f07d21f6c29a86571155060647886590301373652b89b1032e3734517865d0ee60b1c164800f084e1bec3464dcd900a194c478c6cb09821b32447c5eb0bde17c42ef897f14660cdc3bc891d10aa37a45b182ad1452068c70383971c7a282c48d8aed12461fac3d58a57078e26c440187e5109e223c73f829f12c637344784e579042211c1128371007e03ca729c847149d393632e87070d1938f60d1864b19321cac7414e19866e2762703c1a3158a33ea6fdc9411bdb2d5c4ec4ca39bca2d5a623c00713b616f44e64b4f84fa2d3a416cc4713f10e5601f8e4c800f001c4c342598caa195c52841818cb61f6c52783c70e4e1eaa003c9d313ba0604703896d000e0cdc12c85e50be217bc4f98a17194628443bd891d1246246c4928aff10aa20143f58aed11b620b45278807100620ac42783951bd2303429d853d00d21f742618e769bd30cdc509c2ad1cc10e563fa89f3066e0ab43b485270a521f7c0cc82df19f601a4033839502c61f7431b85070a1612f44f18015053e1a8c0f58e571cca05ec509871d0d9909664b68337139a1dec48d892515da236c3d482591946284450b871d1cbe38f2651c3370ef6247442a8b630eea) (ReplayFast.packedGroup 6 0x1dca546c2c71525285e07585a2813f2764003809f0fa90e5e38f8a2e86c30044232418182a6015a04fc96d013e06041b087ad066e0f1c1e48e2d123a249442a88db072e058a1b0c3370f5a0f1c6048ac5123a249442a88a911b6304c2de89d11716392c3ee862f097a16842d283611c3e066467d489d8966003a415c11f009e020a1cbc7ad078e0f241568397022a0b720c0c09f1056179450b8537030120ae2f284df013d1f8607c800e89bf16f44e841eb933e254473f89ce813f274c04f8e6912da20ac4e687ad09be28543d683c707922e2c546411b880213e422a409f86b6046c04f8dad1b9625a44d18e8d03d5027e15685f10bde17ac04f897d12e225a46f0877b078a295c749891d12362bfc42a8a5f1cee37746bc8067181a293c16f81771d35027e3f0809f13f6268c19b889c9c5f1de448d8a5f1871027e2ce89d91b72027a08dc11b1c5e25b4746c9cd0f5a0f1c1e48e8d13b13a560cc82de9d1b3024546892511b63a2a717c96d0fc31f844e64c13855a0e5c60947e18b3a38bc4ec8067066a0ab4604891d10aa1f8416f4e2f878e17bc2f889d9151b019c19a82ad18122b1448e8aff10aa0b7c0cc8ea4823725b408d882b939a27640f5c7ad078e0f245468e2d124a236c0b1411b939a046c2ce89d9013f0cdc04f81ea823738bc41585eb151a258408d8a08951b0cdc3bd8a8d0a69046e0348397077e177c05585650af6007474680ab0ad2043418f82c70592021c06e815d023603a42d88401001d20ae46c882b13b22b1619b8ac4905717ac41589ce9d1b0c9c3d385ef0be2177c74b89d890570f1c2f785f10bbe392c40187dd10563a52725c3c9078e293a6f5c2b31c95001e003898694c31eb41e383c90f2e1e4c3178e8b07361314535489d8566208e1e286c5839a2982264c4c90a4112560d086f51569001e4ee896d092a208c0038329066e0cd43628deb1352287c44e895a9bd73a8c4d38a1512b222766f58eda8d8b274c24a83351046001c3628edf1c321252362ccb9126624b449b887f15da236c4e885e50f5227342f288b307920ab429288310b42168c27486c507f203ac29d86310c5e130c44e4deb96ea377a24ac96d092a274a4a3c6550fbd12564118007092a3a8c7568779142a24e47518d61121628444a389591dc63b6a4a3cea3197224b45768b79128e280224ac4951273217449c8cb8892b3a3476983c707920ab41cc8cfb14260b740cc84950bca32e4496893710fe2bb446d8ee7197224dc46d892d15da04567458631100604546f54495878a269c76a8e25092a2562773cee500b63aee2f28e8b0c5e293c3ee87db097a14c42d04ea78252039a746c2ad07323a3475189f3197224b44358aed06d61eac3d68af904fa17c475d4ea38bca3b6a746cea71399395e09c804501e5208e41189dc84eb09fc13a81f0969f142422084669047274c751859d000e395c4118971169e3a3476d4ed98b121e2a746c3270bd625cc7468b2b12f93a366f083391db225225a7cedb1ac20ab41cc85f10bde32e4499892d10ae21ac57682dd06da0dac3d5803f169d208e4e68823064e0ca419b83351d1a3b6e76487ac9d1b17ac7468edb0f153a364d78e8d12c1208e4118d61855a0e646b048238b3a0ab41cc8cb9126624b442b886b15da0b741b687ad007e17c4079882310223b8c0364d619af624cc496885710d63582772cd7b170635ca771c5ef0be20ab41cc8cb9126624b442b886b15da0b741b6836b0f56016c5a74e579cae25b2770c5590aa6012404d4ed98bbe17ac73f89729caf3a8c0038e571db2273419a8edf9b7238a42c489509dbb1f747458a4e9db3001c7518e191cad3a362ef85eb1cfe282272bced30b3a3b54746849587320ab442b82dd00b635cc67d8199142632e449a892d126e23ec4358aed11b612543d483c707920ab41cc8e8b149e1c7c72b4495878e0f2415683990bde1e9c4038a4f0fbe1f7472b84950dde19643644e8d90ae0e6415682dd0b3a32e449b88db1db2045431885eb1d193b6e2b7858912ad3b6665c893711b624b4576886b078e0f24745839910ae33ec0cc82ad05ba284c3fe8a4f1026395c03680431daf194c41846c18d82089276ac93319713b4e65c8ded9bda24ca768c42d0d1d3b3e46e87729d9b33ec509819914c93b2e29780450aa937a641280f2958b2b146f44ea39d462772760c1350c613a8e0038ea31d82274a363c2ad126624b442b883110d60db41b5817f0d8e089400f819f01e601841704ec99d5624fa763c81f0fed3aee1cc87fd104a32e41568933125a215c4358ebb06d93b1675e89ce9d871b1c1124ec1997224b457687ad0bde17c43d58399055a21ac1b5827d06da24cc42b88b30b3a3aa43fe8a4f104a03cc03482e10a7a05e474d4ebf80d20b8275ec57d1cf93aee156853505ba01840794eb985c214f40cc8e9a9d5314a4030853c9d47001c7548ea313a53ade5438828969b17f45a64eb589da154a5d9c5fd17662e2a751c96d197224dc46d892d15da24cc42b83c707920ab41cc8ea7066a36e44a88eb503460b8403088e31d163a8a75acb271c153a8e5278ea30a7220c2746ce8d1b713aa6754897d1d672f4c65c4ea99d52287c758c3371d5f1de4756c91d1d572cc465c4ea99c323a9e65c893711b624b4576893310ae22cc1e383c9055a0e6467d85351426)))) (q (q (ReplayFast.packedGroup 6 0x3eae20887de9f5317846314fa78d5e0d42580c0671602303a630c525181e17d46304afb80ce2bea40dc0c910360c427d2ce9b149d3e8e1e6830f02821eb27d0c6f30f253e7e1e68091061d21ce074838a874b0e943f188729f3b192c67f4f45882e3d127cdc3ed093d3e6643483109d8317b47604f978efa246c52f83109f2b1f8c43983a29f2715a42b684549f230e4c3cd4b4396861de26bac3c91ae93e3e292853c9f1b04646294f8b8af615927c4c37b04753e1e30387ba9f0b2f4c3ca4f83879635e43d54f81846e1b7a7bfc52b14913df6598879315fe22ac335853a989b0cdc0d1864d18993dee0d18c4c9ef305640a9838c9eef18445484f759d0a20dc0d34cc58c9607346ee886110ca2d8c3f58895150e19bc0f884690d321b9c14d850719893dce054816e9ee3193c32887d69deb068c20b8ab705be1da477a4f6f8afa3db61a7878a9ed700d422a491392260b727b4c833106a306a7b3c0e701c605240b74f658dfa1b726f7cc051bde22f27b1c1510b613d8620c841114c93d7e63b892c94eb148c6318a7518193d7622a85688e0f05340b747058e0e1c140164f5b839a195418880970fbd3d6603f82f49eaf00a4013871a9eab155c56e869a97371114008869b1736119a7a9c6ad09213d46223844914a10ece1d883b300592ae63d183b107662ae27a7c7a30d1204bc5e44f4d91da1a6a7a5c5571e9322ac45e4f4792661e527a2c52300ce2c0429f4f4387f6116a7a0c5e91ba13cfe45588609e7b048c1c74f3b8716097c1c8427984f205ec1114f3996a20e3c1478d7e9e6f06ec3444f3591c6215c3388f338ed60b6a798c3d507113bc6778866e9e5f04ac0164a63833a298a796c39f1e571bd43ca4f298ca20abc4554f2786820c72792c7dd1e3d3c8e52f8c77061e0c3432a808d0122294a581c39905ba2c0c29e4f21829e02d278fc4eb0286293a78ec30f04fe0c4221ec52d087a155a78dc54b025e2d0278cc6ab1e2f005c2464dc38ee2370a785c5f917152c1e2958b0685c33c2c1704f0f8ace13fc5c84b078bea3012170c1990a720b844ed4af58bfa2e2a170c2ad15ea0e4c78b8f190b1e15d42c58951139e272c03382e10a46214c42d8c77161a192429f8409082e275438686a10d0d2bd61568f0f1e32163c2ba858b12a2273c4e5833500ce148c57a89d503462c1a57ac7d315e93c663e982ad1b7238a43c3833500ce1a8435689d513962bee0d1841715f53c5e2e389cc905b1b9c37e882c9e1f1f445f789cc9c0f17d4502453983323c3c4ec853913b60cdc1c98e0713aa0ab419b835b0e1a16dc09789d1076a149412f82690ef2247448788ab13ae192472686e30dbe13f478ac3fd17d13c4e2928af7921e2c4a29cc9db15ee0cdc15681a30ef224745b1885505be14e46f74af795ee2752788c5250b453c3e4e681990b8e276a651cca3126508960bc824704492dbe2918b6e9e1b16cc4e84f0b9d622762784c92d10fe1682783cb0d10653c1629189709e073bfc4e74f018a4a303277fc5f513a13bf623783fb0865203640686009df717346c14ef9990622fc7624b07882e2c1a77bc5c508653bd6581853e9de7183c30580389de329fc4144b398e2e2ce2777c7f3002909ce0f981ef04e60a7a776c025114d3b96209853a9dc715dc73e4edf8b6e2742766cdf313b13b162228ebf8d2e1da42a94eb9873a1e5a442c8850ff539c646c8d0d1ce13a8e65487929cdf09543ca4d6183e207bc126829e993b1bc43ca4bfd8af639f25c1c65703921a62509c3fd099610ca0ccc199130d1b1e2c28ec88d83148c60243959dbe118a13ec5250a75066600389dc82ff10f47784007800e274a08ac17f0d81027e2c888c8800f25b47378399013e0ab400381151d46273465c892d10d62bb41b687ad15f21eac09e82ad125a21ac1b5827d06da24cc42b80310ffa293c42588250d8e14a474d80f303323afa08ac399055a0f241e389cd1b7232e4499892d126e22cc42b8aed11b60b844a88e8b1c963ae408a85df0bd63b12170c33517f907ae5c182dc800f39bc1cc809f055a001c29b82e10bbe17942f885eb142632740f58d61197224cc496885710d60b741ca836c83d70ca40f54c9d855a0cd477285e51dc5284e6dc89d1139e15bc73f8561155a254405883350b7e32e404189330a96215c1fd890b157e003c4ea81970cc21a8455542e194263b6c1cc82ad1b7225442c483470f1a1a844ea81a30c9632e449988e310ae19cc64e82e09d771ca42218ccb1715284e76d82ad066a3b941cc83c9078e284c4e88ebb19713b26216854a94270cd47768a131d921ea2509c2ad066a3b941cc8eef0f1a15bc2c289cf139632e4499893710ae22fc46d82dd142639ac02d8e351d9a13b4778c52d0aa53bbe1cc82ad164e216437a87290de638d2776c78112722afc485819713aa16fc65c8aab125a1974775caed1dd331244eb4ee7997232a43174ebb926624b449b885710fe2bb446d82dd157e284c02d81991d753b7e5d888909dab038c072812502dd3b4e325852b11553a962be878c9d2f148c2a94ca7815615f46534e939d3622aa737ce6f13b53a362228a0a98270cd46098a130fb939be00387cd013d2b263248ac89cd316f44ed4e2d8df61a1a04fc007013e1e443ea4dcb91861b8a67dc2c90ee5027e737809f13a52b161638a938cca) (q (ReplayFast.packedGroup 6 0x154c3c98797200a106408c84490dea3bb2751c7650ebe141c3738ea30c5d08367a1820d003144ee27884c8a2730f141598314a26f0284007513583322612899c75f2263096c153512f8a4614944c68617131d44b62bc811aa25710ec61e51298aea1582655ccab1805449e1348388a24b447c4cd51238bfe1eb409f855aa243111438f8baea23f1c7c4ca511d882e11145d7511b930a0acc4c15119899a12da88bc5231ebe1e4a88ac9c1034625aa557caaf12d1444e0aa83dea22316c40918104a21f009c2ee510d80a2041287dc7bb21f61eda533c527033a299a885c3b90b62048c26b85dca213076418e417182de05c4092801701c5441e09583bca20b0d141c8818b03b933562918cff0ede1124223886919a943fe1ed90fea207187c880c7390f6d43fe39d87b8a1fb123424784d1086d43ee0aa8aa6a0cb0a5401c4b038166159229cc2d10a710fde3b483f685c30b441704afb866a2bea48cc5251605001e16880068baf0b2448c45d38ba600a42eb4e0f8a56383a29cc7a50a7121de1d0887685c307941704b03855a2c0a003c7a5000d3dee19b8f7a9b8b140c6e24c3d8ca630f2828c66520a13cc61628f30822b092c08a4e478cbe391a33ec67d20c93e260c88f88a02306148084f2180a23c8287cc48d09e6124277ac0511de943de0398056a1eb06fc34650f3868e027a878c2b3062143be159890ea1db0f146ee50eb81623fea874c009036a2392873c2cb0ee5439675c8e34a1c71e5c318825721c33f5481450df8bca18ba86ecaff18b9436e5e28594a1b30b141ea831ca1af15645678b78a1ab0af4055833f0641434e0048082965300445948c8ea1a30af4472908100123fea867c39912254336033832b05b9432e03f90c986920bda863c3990f2943161628ba4a1873e6447a4bf98c962fe2860c52310bd42fe0c681e2a17b06140e050bb80b20bea85cc2390dbd42de03f82f89adb2bfc5b18d6ca16b075c18e4f4188923d026b6cd6d0a7542ce1558310a16319440bb8670a15f17bc5c550ad8e5642ae3d5827f1fc13cae1cd8f2a91c31ddc470891c9b1f0aac6c750a98016020a3d7cc850f5d429e65787aa9e873d4c7a1848ea14b131431b4f27857a3c9a851c6e90c9a308433883932143065c179509f928222fc71e48ef839a23ba84ec21b0432060c0e2509b8bd629f463d8dd0a1331eb409f8554a12f0d1c3c650958a462f2a849cf7d083942460c58390a11f024c2ff85549d6b13bc75a4b4d97622bb45a6508d836a0be2845c72b0f5542262048686a10f250449f88b3166214ec5e7c79308122f3a5c0cb811f1d42163258c0aa107194c365508185ee0134472507f82be18c283ec40308a941ee201845a83ff0c940ff831ea0f31ddc5478672a0ef040c1c748b1916214f283ac6e90ce141ce408806aa0e30e6416e506f966235ea776ceed0a19333e2918ccea0db17ac3f4506b87fe10da834c1e30429419e1ff8432a0cb0ffc80c4e018a5638047ef506380a61dca74ac2af1d29418607380e5009a02f282fc6e70ec14176395869d04fe1eaa82dc48f1e86124241ec031107a074a82cc2bd133d415e35783450f11350e1d58d428aa31db42a85055933a272467489c29ff73fec190505380160212828c2390dc5412617b82f302564122827c2bf05e641361d383a90059412e160866105ee0bcc344868b02561364824c26d005924263f28908a08f0b2c822c2cd001d410e1eb873b0f7d410611b8389052e1b7a81fc10100713afe55d8bb11d7d40f61a5834d003140ee2ca8019091540e64268944a06f136c097802c910314c44405035857e3d62819c5e50eee247448d892519262f2c4548aed11b6106420b8f110f5a3a2c317813b05063522818c5cd183a2d84817c3ad0f4540b62928a48a057238c42b8f330ce530b63798c2c90ef0e641cf83cf10ee1fda814ce6b0c5e18c4284811714d5409e32f90258cc2003a811c2c10586003a810c02512061bda7cec2ab1f39407e61c89baa03b12045f2501b825e048c1c6501989b210ca80bc777121e247280ac5f50f51404e2c380de9f13097c7c4501184ba08ea807c4171795403638a87a2a017048c0835009865a0aac58d500785ea0be41a581c0a00b17ac3174a638832104453150038c9640047ff827720053ffe55a887d1ffd400e73a8a4f03da09443ee4277839609dc34c500183423ffe0cd8a649ffb067415782de9ff73f3418f4ff980ce2c2a7fbc0b3063d3fd63578ac0927324e455f4ff38f861ee277ac14f016d2c2e20b8b0b1de93fc62c587869fdf11147f6c52b0bc2154a7f5c445082e0d827f2c0111fc90b8e2fd87ac80c70e8403182e29fd314ac7f44ef583463bd43b58ab68c9f10343278672977f022c5df4fe98bea15527f3c7f300253f9621f84649fc70f543dc4fe18c961a627efc5f50f593f763e187ba9fb714ac2f085549fb3140c36e4fd78e72186c3df4fd5826a04dc3d64fd38f7e1d1c3dd4fd1815615dc5b34fcf82da191a7e6c29303b93f2e15888aa9f930c7419280ab06b13f1e0a18bac9f8b0adc29488aa9f87192c33744e38c6e138c2864fc1881629927dfc0951c793ef61d582f8983f297c1558c1e9f7715c42a54fb9846e0e427dbc4eb0d2d3ed611b86e49f670a5c1f34fb1846e0f5c1c84faf847a0e3a220c5fd0882154a7d6c1490179) (ReplayFast.packedGroup 6 0x4ade1fe800e9bf70c9c4ee8dfb0f594ad615e82f6a22b44544c252af8ad64aba890ca27145a28cc4f58a090dd24482959c9b3065a266a958c6150071496e4a088e316b21ddc92d52af8aca158401c92ad8162114c00752ab80f2003a954c0b1001d4a9e38f89d69cdb248c7364c4d8332270c4e089c7138a25ac4c286e918994a961a482f4a54711f42688520a5431d6435881c3076e09ba94fc60500714a7638f8ccea537040c00752998cce338a94bc3830ee54a561538762a52728f44ec51cf888a473a93cc04f24f1492600783ff0ee536d651589ff13de28dc6da8bf89b6736cc51b4b8d971a38e46f292490ef2247448d8b6315da1eac71b926313b54a4623e84d108714a3e83c928288df00a401583ba886b11bc1fd8434a51b08cc0ca528b87b200e2944c9d9250f46e43bc52858bbe0efc92e528392f228944d58e8125033214674527f92921b144a6527d852e0a3c36f4b8d971a28d293dc2b3133d49e608f8104a4ef06644e3527595da3a02618ca0d186227ba5cec2ad173906360c68772a4e7194c34c52719376148c4dc526f88de1582936c777145949ae32989d6a4d3177c92e526793de26045188a37145628344d98965088a36c40e68095065e460446f526591c6320c93092639c72497a930ca25140a279c2228c3ca4bf19cc6d88995034625ea92eca8f1d3e2e3292dca2d144e36c45195259a4ae1dfa5c6ca2d144e28cc7408b8d1b61495e48d925595da494e74089d6951f28d451b8777151e36ca928ca35179627fa926d24d133549269248a36a49f41e4515524d946a260451581a320f1492e3ea8762a49328d44c08a2b1b6a3dec4cd5247839a46c2922c34b05e5490e514897f13622664127c2ab049d490651b8a0b0bd62882918d231140948fe2a9923d888a272a91dd1b1144938e63258e38a47306243b95235a46a283291bc66121cd48d662e89fea46728242f58a1ea46317ac50d522f85561b12916c861123a1ddc4d789611b1e2822791c47b09a210c212ccf2318ee0f2c12c522b898a4662914c6190071489e01684ab1b8d489615f86df0dfe36148a5d04d2295488e0aa814f0721488614983e6a43f053c02880bca43b19347784463888a148c2318897106523ae4758fe0a4370b341c8521987820f0c52752178ace159427f907ca42b057c31881410195484e0e587230d31299e55b8ea90a86299c29d500d876240327dec2bf1f7948463b1875d050a096c35282a6a41f317429d852514012f7e28f8bdea41b1a948c1520b857631da904d0230ee5481e02c80e6a40b1dc417b52039c4201fc26b8cdf076648060db82fa9c4301fc7dd40eb81d638828ffc7c3236947f60a982c507222dac12f823c954f02ac2bb85631afa1edc1ee8aa6903f207c0784ff38e6e3fca8fdc56d229147e60ec8324a3ef0f7401c51f58a96248404151f383b20c8a8ebc03908a6475a8f8c3dd015a0c928f7c3dd014e0c8a48cc067136a24644ed51ed8686007406f51eb943224728f4c2890ec52a8628181591541479e0588568a3cb1d943ae8267054d20e641c87faa3c712cc8b251e187260bea8efc2bd067a44225afc8e5010a009c0e040c9867600443bf8b5f0191477619d801115b5476e00e859301c547660de90490d19475e6938568a3ab0f543df51d38e660a8c3b051d18582003a8e7c52319fd394638f8e50a39b34bc3dc91c98e6a00e23d0c7a12391472e03d82f4a3930bd403d8b60a38f1d643a8826ea38b14945ff51c3868e0d1400c51c18ade15826c0c3ad1b0146fe3e28d7ca37b1acc2c283450f1946ee19e82bd209146e64a883338666267a8dacbef11a7234c8da51b78b0a1ab467951b58f4646ce2e783b286df0dcc1b782b905760e741cd8a64a3631c7c3f48c2ea03f269480f8972846b08d401c51af871e054408351ad9d02281a1d7c3af075a00b28d5c7c323532fbc8d3c3ad19bd46961ea90d90f7e0c941a18da2993f0bcc64f82f8a0631f4481851a3888a33fa8d0c5030071467e1c2915ea33b1cc43998038a3371cc401c519984ae3e52805c38f0712054480551978a4e14a45295195834a2ad412b82da98fb0d0c63e51938dfa1b828c8c5bf0b7600b28c7c07f22f941d63269074a31b09a40e2518b8686398a8c4c7cb1af9461e1d987a304d60be28c2c61d0071460e0dd8f370d161364824455f8abe36fa8c0cabb14be309c3b58310a2ff1f4c691517d9eb20bdc8bdc26922f304bc1dd517784da09ac17d51758e121b7a8b9c4fd22e316c4571916f824644328b6c5651b13013405a4b6b82b2362213bc4430a12119a127c329039a192c0d1867311be23a455d8a5f0fde21747f0869b061a0c4413b81ed05b60b7c276813f049e04644018b6a872b0e542ab516b8c9641e28b4c5c50b9200b28b3cc851fc1459637186dd052208ea8b0c6dd22c21b828b1c72f1b8e1b843dc91618cca457e147823aa2bb17042e1915b8766360a8acc12d05e9455e21691558d0e1a2c49084db04d600b256ecadd0ab106063b881570301454e27c8401096945460588324a29f0b2c007514d801602da819c525206544360a7910ca29703ec1c7514988a215828a3c3dd1a29451639a87b6a2870874137514185421d8a89fc0af001d44f60aa8056a00b1b9c283875c9e8717ac6388523128224fc4a288b3117e2cc446d8c5d18a6))) (q (ReplayFast.packedGroup 6 0x1dcc36f874b06e92e361df83d3171a08c498e531f9b8a1b8a98ec039233a12c4370531ba6360f9c0aa81590ac54c6e1e992b10ac14c668c89317857e4134968825d03624c1a96ed2dd041e4c5633c9313a08e1dca96ed26f0b66083c2df83d902de0f541eb91910b7a152471784d7077e102477e843309064b5c989826904ba1ac496e82bf05ea0e3c1ab921f20254c4e1ea83d907ae0efc96892dca62300e46c8c61b0e723642983d29b071d4b761ad86b124864b74118872f25df371437052e18e5e1b7a96ece0913b21ddc48e8b6324c626ac4bc922f13254b5e30b8560a5a30afc968526fa5422f8a80fd095139d407611c800e9d9f29c41d68e8e9b8b12c401c437587020dd41374af1845a003a18dc2bf0ee5083e18d867915e249f41078dc51d9e0f826e2c00d1b8a47a2717c5452039083e578831b0cf238bc350820e9c5f16a43da86dc9597271465c8996841f2bc48f48acb063619e493e901f085a15242a285bd24de3b3c96b83bf07be444c717814b01be083c07052d795e20c6c33c927d077e007471783532226038a937caf123d20c6c33c922ca03f2b2c578831b0cf22f94355922d1d9e0efc20489cd1c12407c6f189d89bf70cc43624acb95e20c6c33c927d0ee647a46fd8545232215940aa80531596003a8f4c00b09664b726fdcbe5203a49ba578c31b0d424b5c18d91e9084e108497081590d0a10246fd8af10b6e4bba578c00b02b20efc35283e1260e2bc4987c6050c7a18ec9795307857a4c149834dfba5c2180c96b831b077e37ec3528af09bf70c6c8f4842725c2056430a8b7325ae1a146fd52ff8b7200b296bd2e102b2181c96b52dfa546313280fc91d12362bfc52f8c5d203d47a618d86a125fe4b7c2d992e102b24bbc97f92df0b6616f49708615254605648f452ffa5be16cc97f92e0a5e7313401c52e1a5e64b82986c9f91d0227fa96cc8b316b24b62985c2f905e60cfc042530993f627145168a09132e148c62e8653055a3c1a983d2bd260e021419f82f317a631b44fe909514154c1e95a82f9064e1de448e891b16622bb46368a2f1d0228da982c12d025e0be2981c33d25692bc60cc89c3138a25ac4e489850e3e0cdc57852f9852e1eda970c31b0cf24b7c7678685232216f42df92f107be00dc14782891a0209bc2d883b719b2041296fc31b25431a8c5f2527f833226e49388bcaa4d32d64766525b857a0be258acb1518b910d619f92b486370c6c21a85a9259a05641f281590c36451c1ef44358636496c23e92e10a92107c21a9268959708bc01c8665159549a62de85b30d5a49a41f0516b833227044e2911522d549a68f48ac502aa054400782c900ad497666c800ea45b33646d4800e9c5f276c4da8c390f2e4be4598922d132d30e61cc8986955f015c00744358636496c23e8483090210d426b8efd08121cbc52384370a9216f48c88d911cbe1cbc54f86b1077e451c61c83df2226052c0a880df06ae003c02b8907055238245578e2e9c1337944ec4aaf93aa2764325877920f249fc48e891b222a215452f8aaf14fa407a61cc6b10e5e0efc147828924fa1d8c32487710cca003c9508907064e30e44998e091c5f271c4d88a331c5e25fa704c79707260be40cb89d50ce629fc4918e089873218c5ac8779138a25f461c89ae886b0c6c21a81590b521854547d2cd007110d626b8efd086a12042b0443589ae10e450985bf0a8a4c0218dc4350b6649a4547815925de135c77e84350a8a49742b392690d5a419c18d8772a4bb2a3c2ef9269086a16f492e51e987ca1f54626c29723d12a3e54786ad24b52a3e21a925b08fa49a420485bd0b6646442a486b1151e0efc1f087d5171a0af4626525b89ae284c96f8432989b496c3b1826304ca0a9417c8c4ca4b71c7492d87aaa603158c88685b0a4d310d42d9926925ff056496bc7b30f6a186c95192d6a5fb037c1a85269a4d24bce00583fd25b949a621a92f1232216f426b8409086649a497986ad07be3b3c39a86670f6e064c0c4875904de0e4c97c92fb944e28b45198e6d9cda29fc6d852f98eee4bde48e8b3125eb1e5c4ed52f380724bc601a815125d734042d85269886a16fc01b80331a0216c402a8104886b135c1dc843517c641ac21c800b09024b5493492eb0b614bbe31592ed806e0f9218dc31b07c14bae975815907ca16dc1f08159006e18ac3b9831b0acd4bae006800b0f66186c8a387a325d30ecc16752e7a12a289a972c8e714fe2c3449192d98eee27ec62e8a08a4d3135c21c8be325220ee41df840925b24b843569268a5c70acc77852e187722f8c96fc00b25bb4b542d852db93fa282c84a8a32a5b3002c96a85b102b21ecc3da861b25af47a401c52d58246054408252d387021dca968d04d05f137160ac8dc500714b3e9678a27132e19cc5b1922ca59f41e44ea52cd852e376c8b052cb99c60f9a964c77724ea246a959ca3525661de2963c2c319412b6651a89ef1302266c5068965088a30240088ad886c33a044f4897b140e0d844af52c5945e26c4674897ea58715a42b0857d1e4139462918e50a0ab41544b544cb89960ff421852ad8aca4ab42b052c1833226d21b0c44506c137ee2ef83e121aa37ec95fc2bd21020c826fdc3bf1bf54af651a8a2d13d628247408445190a30f295dc0df0632039a95cc03707bd49761df840924b9) (q (ReplayFast.packedGroup 6 0x4f2614c8038a78f07344b653c5a64a28da9e1c6790ee54f063dc861d0c362c5a9dfc2bd06824ad43b9818911fd4ef66d492aaa7771a8423e52a18a4633e28e8c2f905e60d340424f878f923e1a23ec47d23a216f495051d188fa1a1435186a517ca15248e889d8a77330bc51653b7923a4ed659893a6a5ef4bdc3bc51d18eee247459889db274e31b417c82fb05860af48e853b38eee4ec648e93af96624eb69d389da90f327945018a1d12ee26443298878a757282c4f68ba9145d4ea616191d0a74f4de43cb501fa03e27329d2c52313994e8e73a869aa64b4b146429324a71306649c48de2a7432714516897d135e1c7c6748c8514ad4e7e6608823938625ec41189aca73b2714516897d13f626bc50482b319d2194c2918eb6a7370af473190d095d72bb4467c9d70e3e4cfa43cc337088a2baa300c71f0ca630f461787a904fe13ac0a187fd119e21e430083cf174e25bc1708988a7330c74067832495cf1c7c5738ba6a72f4e543bb8a2d13d627ec7288a08a72b247448d8aff15da1ea438f8a0718ba27e29c9c4ff08a94e4668989b4a71f0c9c17d538d8bbe1ddc5778dbaa71701440074c31930226cc0e68c30a7132b9c82a4c31946a28c43bb865312462a1c61852519d3a4942919d23314693a7674e89fea70f0e6452b8982a70b3c842b4482385660cc44114fd989623f629c1c9bf0bd626ea9c0c2bd067a0bca9bfcaed26fb36ec4ee536ba6d627329bdc01b06aa08429a9d35300594de661c89b4a3a347441a95377888a309a9bac36d06e20f041e1822114a14dce60289a0a6e327c460289dea6df282c63289eca6db019c5ea536b98ba273a41cc73b0071069e41c81a6a6d30acc455536792364a1a9b2c35711fd4d8e36e82910dc54d864e08a5713554d7e370803704754d768c8935b8b5200e49acc73b1bb54d5e6c8800ea6ab05bc80953538e7608ac36f535180724d3e07f800ea69b06dc179534b8c0615829a4d32d13b14cd617a820905f1340627e8d00a53f097c17c4a778c124a7a23eca7708f94cbe2b392ef809a003a6c8c665046a1b7a23ecd91265e102426b8be30a92464427b843325ba11f497793350e3a4d2436a922d22d54d2699b800f01fe16c42ef815726920b0c02b53378cca08bc3715335a5de1f5407a8e5f0ec6003c12d826304ca1b7c3b8932305f202b40cc89db266e2712977c7d5233a1d8c12d82a125dd03d607a80ff26694d260cc89c513924d1e6f28b68a68b17ac5b453438eee4d0648d8aed267f277499ec9cf1876274a99cc22b00714cd699a802c9263159c3b980b11261364699784d71dfa10cc23e8d910e5e2f8c8c89339041e3f4a99dc72f1fa64ce630e85a91bb600e299bcde11bc624745b18855266e270488a8adea66f27544b6890b130d4cd672f800e80ef01dc0075333941630144f6511b9a22446a998c3c513454cbe53b931a8f5f27b45058fad0f5e2e9a996d3290ef14cae3bb93299dd6246a7d6c9c7078a26c26d9c0e7120e3eb40714a4b945628c451b8db31496300a992c9c7145e26c4990c71f14ad4c7e4e089c3222a1934339531b93b24c3e3bb92eb923a4b7e598836113b546860d1899894ef16f45f144f78b662f8a1bac4d708650d864ea8c0313ad083e1b086a1041e0d8496f83ff261e338c8c891a11ed60fec1fe84f707ce1abc144877323360dd227bc3d725d629dc54f84f700714c3e1b084d725e31ab421c52e78c0a141296fc361259f135c7d752cb87a64ac61e88038972b2e540075297a56247028cdc2bf26493ebe35086ad08650d861b0820f23423dac8cd86851f5e29c41d6924f07fe3104965524f851e0a241374fafa3361a14107836123423dac1fd83fd09ae3ebc2dc802d261e16c41c2837904de1d6c9784fafa336135c107836107fa0fec8d08f6b084e493c00685dd004e03ec097929707a20b147d7524f87ae4bac01c84f50a2e16c409185dca3430ffc1fe86e324fa291c1c285b102b24682924c9f725ce281253bc3d714ed466e1b083ff07fa083c8cd9191251e466c8c88361083e102410783fd07f616cc2df85490a8a16f47b5924f001a002c94b82c524914a5e3ea92df07cd493e00583bf07ae0f5496b92eb007205bc05e875b09ea16c435a8e39070a0de41378197041606dc06f92cea3370d841ff83fd041e466c538924f251f08c4371524fa336083c53884d708721ac4948836107fe0fec1fe84091ed60eb497592cb077e0a3c14483d104de065c4ec8e39251e493a8cdc20f06c20ff41ff919b252e16c2978d1c704de31343a592858a0a00e292ad25511bd466e107836107fa0fec94892eb07fe10240ac928524fa466c52352eb87ae0f6401c861b0e6a14121b0c4d706c24b7635286b108654aee50385eb143949be1f38f6b82b24bc2743ce87140938be6f08de312362bb45c6c7ab223e3a0456cc97b245e26b21b0d26f0b7a135c1078549171a1a14968842d0cf216cc96e91910b7e38bc20487d525be3dac1b083e7006a04040ac932125d50d8600e83bf07a605bc95d8ad906c208c498f4361a57a1ddc491891b112a2bb41b04f6b99c64c6c7b583e6a5bf00dc96f5327923a4c665b19262971b135c219847d25ba49bc8c885bd0a9216cc10784090faa313498c8b8d07ce0554080815925e24c8c3b99321264b0b2c0e153238ee2199455753218462) (ReplayFast.packedGroup 6 0x4a1223ec961041e3f4c23e896109ae1a8477e91c10d5a1abc8338a130b6616f48c885490b7e151410784090b622eec815910d13ba4f3442192a7149540ae00e835b19c6040490f816f01be44848159266a2434b4415f825d27fd40ae4ea89cf24864994a0489330bd6300c50e4bbb88fa1a84356896109ae3bf48e08faf0b66291c38e933f1282320c4e789cb19ae2752525d277274e2eec99f447d841e11f44b08fd288fb15144b084d708fa40ac77e8560947308a4942447d8b7a40ac2d991910a92102423e841f0d6a28e45258ae722423f663bb8ef9a83a247251cc3ff07fa291c534928f0e3a097c12e8a3926060bec19383491df248cc9a092869473506c9a1923288fb16f4815919112c2135c107840908fa28e496e8fd922d6040c00782cb045a46841c4516b8b62505479d82cd256d3f668c882311fb21dc4332929b1e7540ae213931508f93f668c886e30b5a505a736c6a125e131a612f86e295bb2ea42228adc92c325842d585a90bbe135c10784090d421ab43578faf1dfa419c21c801d001615142df8549232216f42d98fd91cda186494b8dd90ee64d8c815916b277e02d43838c68a2d74c7c525502b86b6338c11482bf24860e341c989d50f2e30dc9fa893312f626b419481a320553f663e393c09cdb258435084d70d5a10e42d985bd232215247d7800b0d5e419c2d585df041e10247368fd9280e4efc6d0940e9fb3177c1ad8ce31e760afca048a4a9cdb258435084d70d5a10e42d98faf0bbe291c38e933f128222fc64189cf1d8a272a4b0cfd922d6083c73692d909ae258421c86b113b2177c4ee8e390812497c4ea8ee91282238c5ac86730ef2065c19393f12736267a4b0c9d912c21a943428fd9041e16ac5388e6d24522a6496c85df273e45ac4ee4a99875a2a62736d16b12c2170c53892d91fb250642d584d7041e39b28b5c9610b6e29c430d861d0f864a8c01c8737228139b600585df081239b421c86b11c7245ac92589fb141228d49848a2725424e741d98197057a4c2a925c77712362bb47748a0d212a27fa8b5ce390f220d6c1d68f3b16a20b14926925f13aa25f44cb824f135d39b62ef939692c3135c96c92fb0bba04bc094812d004e3f64a0c83fb001a002c2d585df041e10244b086170c3239b421c8a4b0902120c35881c1249645ac9c79348a4970d6c5a8838b0ace0b1405a924301ce0c9c9258a2d144e32ae38f8caaa497378c5b4891d263238da736d2fb12c218549518fd90c2e48a426b92d90bba04bc09685ab0bbe083c34286a52806185c1c682850522492a4b0c4d725b24bec2ee812f025204b47ec94190b5610244b092db1cda49224b0c5df24a20ffc00584090d0a10843528593003a4b6c4b0939519860bec6d0942181be0d5a9cad30924db2f4c9d34961803a164c2ef92d116f636841a980e3203e265c4fd8a09135e29d44b052518812494496d939724924b946d8939524d94e5e2048421272d4bee26b85b9005a18ec31e8a7725b23f6420482a10ec61c7497d86070c06177c96d8a4b0f5224fca0ecb3106c14beea0c8a770c7a18ec26b85b9005a0a843b182911fb2181c30192d90bbe1024342842104de4b6ca02892d18d94b667ec85bd2832109c204930f25f53f66a0c83ff0b5210245238fd926c61c749148039283a4b62a0fcda70f454b6630e85df24a21ea496c8940a83b50642d483ff26c63f6401c861d0b7a29a48c8825d04be08c4914841f084e1524523871d0bbe1ad4a0d82fb064e4c0c77cc9dd1b762da44a089eb1df22822a0dc9db274e24cc4968b5915da1ddc3d48a34a833083c23e84d728324c5421b54198b564644a0bd415208a3ceaa0ac2cb045a0e42a09c08511fd48a630a9228a82327a44bd8a07132a27e44af85231ff14c7e77481991282238c98f540f93ba4f34421940793ba501c4ed519b86fa466c137540d92e633a44d2540b93ce27dc8e78a04a813490ca03d26512823ba28eec9e912f647744af4ecd950e248c766539f9dd225045ac8df3273e1de4193939aa80b2bb45d88ee913de283474e8c049833268c60c89549cdb39b44eb540393ba2764774894116b237cc92d939ea803262c0d18970a7db4fb44ee53f7a7ee27a29fed3fd238d4ffe8268388a7fb466c1c453fb83b20a629fcc9e914ba4fde4fc86c1140d4fd64c98999186e26529f9c99f27e30cc44b653ef89ea140c3b153eda5264cb29f5d3470f5228b44f58a0927d3250432993e799062e9a9f2c7c71a5d4f8e0c98772a7c30e1c3714ce78dc60e1c3b945af8ee216bc6734d51859635429efc72f0f7d497e6f9891d16c638e49a389d5223e19cc0d1871f12f546861c989d5234228b461b8a32a34337cc48e8b631c72275492f91a10ce54e5e9cb9250a34346844bf53dd9752272a9edd3731349354611c8390947311f410782bf1472135c2a49191209a354496853d9a7aa27529ebc42f25a14f5637489d695e32bc41c44a3988fa083c26b8be317ca41345a8810314712b9e5198a37141628bc4f687770ca62b9a61bcc371b614a3601c81db25194f4e8568a6aa51b4a3401c53d1950e33a2913c72f244d4f3e33c831a94731a1415f842b209a4b441c48b5115e228e2967c9d30bd6273a23ed2cf08f936ae01b8daaa79b233c992894111c6320c82a89d71b624a0a9e5d2ef1ff54a0e4d583c52505))))) (q (q (q (ReplayFast.packedGroup 6 0x454221bc43712fa28b48d881c7039a26bc1628ce3204e4ac48a84437886e1ddc48e891b124a2cc457688db0f521c7c51789e91016287243cc39f0f2d202e3d687a9050646443cb86310486438221bc47d13f625f44f58a33145a265c50f871f23621ea40e48941127e25144598c831662236c75484370f2635ec735843f0de2299223ec777123a246c4928b3115da236c3d4871f0f5a1ea41418a2f13d22874871879284ef2774728847d0d461a940668277101621e44f58a2d1412287c38f93e9187521e643c8ae6994b04fc3b4852f274521e63bb892511b6246c576891d16622d648c88793048632944f48a07143a2de42f588791d822bd47388ce18e56200a652c77712362bb44918a87123a2cc438f8c3d185e3a0437788790f5209fc4c68d7b1e4909de23e80cd04ee202e40588f3857e00240818079235a16ec44bc1bd25a1202e8c881bd19c109de351847d194a153472885370d4a167413b897d13d628b44cb8a1f135e194c19482ab039a33a48d888ed11e623d42f785f11156225c43490b3061a01241e58807102e202c04e83ef1fc909de351847d1ca21a940668277194b338c32f8661194a37868f3902684ef1ddc48d8aed04ee3a0472983bf059a040c240cf3b232109de3bb8923150e12046f0891b14be2bb444a87eb12f626b44ca8ad9055607346bb83cb0622022c13b85710ac909de4bd89e912be4774008819f04ee07c4766c803109e0a7a729c91b15da248c5438c3d1d0210ec1df90270d1a230c72993850ae21582729c38d04d24642728c5b308f925860819026894f00ac887448192ee287467489a888fb277423e84a70d4612044fd89eb145a28249198e5089031a94351847d094e1ddc48e8b3109020afc57380cd0f2e0e4c61882bf0012040c2d891a1099a2582240c9dd0902394c51692330e3e4faa729cdf312362bb44e788790f4e1c7c9fc4879987621e2670d0270d19092e4ee89d91bca37cc766891d12462014543932d0f4e050c4eb8653139630f461786cd0d92110c13f817b0496394c11144a788fa1a8c35280cd094e0afc3b9865f0cc219ec98285dd00564a6c8d644a793ba1f542538ce1077e2764766d2571be533861628d9b07160e2409185dd0056134c9088291047a355c7e444a7894e25f451689af1d9a33a2253cd9b1bca37cc48e892312362cc45438aed258a494c99689d70f260efc3d381430ca6272c61e86ef185e10ec221843f04fe15a46709027249a0b2c823868d037e101c253910ea49b20142ce8389043a1b3424f92498fca22828d6c5b1099a41348d0cb51071e0a3c11e506b880e003a300c6011d0130c681387728c8709a41de447d93b6033435286a30b6a16e4016864312c2273c23e8c3115e3115c16284030ee5258682682bf037a413c17c868d064e016432f866112c20efc95e8779123a246c57f8aed261a314c8d68a0c92c34a6c5a8447d939e258449989410f2e275c1c98c31058a11f45784c3193ae30c4766871f27b92bc679d81030b5a2bc432f840692c32d644b08df3088a27aa321c6a30b6a16e40168643209a0afc0de877305f2197c33092ef0ad2329608d8b948c87033435286a30b6a16e401686430876046c4b0894113ae329423ec3bf08f93296815843b12c224cc3cb839313ae16c408183890ee20b2c162868d001e077c766826308a6083c14c871d194940ae2d88103045a08a40078453041d25866418b591be610dc51a46438b6a16e401686a5019a15842b486430c8215dc4b08155189a0f9c0588a4ba04e338a4b0c9610ee20b143468f21118628e6134838c92c30d6479d81030b5a3c8418e81c7204e101c007902b1aad120695e8df313ae246c576847d9d02277221bcc3d14590ee661e89d6841f00e408085b0819b033423e92a0819b11f48d084d70872120477e840924a211f48d083b909ae10dc4b080cd0b62002c2e1820f020a00cc2db8efd087212049808a7120d628e4534825f283d28e621c86b1086e00342048e3904824b9451c8ab90766471c0cb8673249128e693f9308841f11f48d083b909ae258406685b1020229c41d6843925223bf410786b10f461d1c51c93fc819b11f426b8e6d09ae11f48d08961221616e41dc843909023bf420480cd26024932066c47d24ce135c23e91a120d60ee421b8961221616e4016928f0872120477e820f0812338c2b185b11e420d6c00686b103be27644ea8a4b0e8e2f7c066912124864c9c6f152a189ae39b28d0c4d708fa39b48d05277824616c2934cdb913b9499e204924ca4bf25cc50389a5039a49ca8d0d1a127760ff44b0847d07f616c4204924d024644342b45251a5ae493680f89d8a497413415f91d0a343258410786a11fa61a1423e896109ae1a8c265843107f616c40918101005a4f3c8d083ad1d1e1d5c3a38a39238d468623e84d70d46132c4b084310b62048c2ee8679005a4a3c08083fb001a1a94342820f0812167467181df14961c743a589db24961e5c1c991a104dd492e9348932a3433b3412183e9043a08a48d084dd007146868d08a3512fa28b467489aea343378c48e8aff166220143cb89d70ca649cc47886cd093e22646c6854302321fda6c6c971039a268a525c5b10202292c5dd8d8d007145ae939869d088a27a2815c3930f2e24cc6418b591be64ee451a4bbb8a2e4b9a525c75b0542) (q (ReplayFast.packedGroup 6 0x3ba44e985df0bd621dc4e74823936a36e49648822935f03242db870d04ee1a8c3528681146a26bc0cc89c5130a25ac4db89c3137e37946f9871f0ca62474491891b16d2215454385df0bd617c42f78c3d1706484c4dd8a4f087610fc8f390270fb61a34158819718ee010c16f4a358e1a19743468c6f1d1e09a453849afa71226ba4bec5b102461c12488c587148123c6051800e90ef330c5648de08d0701ec17d43f58caa1a5a185c56908ee1592125d0c7130d04de222830b1a49032612586810192197437d81370d061a340de83f48d0728dc4e486a50df61974340899b055a0e643468a351302266c19b8197163504de340813701921bec32e868d037a092c1fac1b507e914e632e8cc287eb4594259925c826f092c06486fb0d4a1a0429c813714650b863f288a707e904de4cb89c512fa197417081370f5624fc5988aca8a73092c35285388197050406546018cae3d6a29ccbed0a7104de38e8910819704dc06543f588ca119c261850e819327744ed860104961a8c3528681019227643bb86a307e9127e15e8cc30cbe198433d93cb24090fd6341891b15da248c543891d13ae2cc42ce871f187a3a043d4879709d6194c38f880506ba0d7c48786cd11e20fd424f889b1c951a0e48d8aed12462a1c4db89c30e3e30f45d487a9087626ec2ef8de1198503269d08777123a248c48d8a8715da4154341882319d21c7c61e8c2f1d0226845d48443087e0f244d28e750576243c2948043009236340648e2112991a0634080cc8d0725ec99089688c03092c35286a30c0228d44e48a3713023ac44cd46018c0214e64e3897f0a722662300c601145a2b2c4be8997138a24b417092748c031a0c17e859d0eee24743f3891d1246246c5988a8715da1e5c43b8985132a0664316860090ef0e644b589c3066e1c7c30086530dde484c7408b690be221da5f6cca3274d26be88d8a2d12fa265c4d789c5065233a40e683c519ed1a0e34189c9146e266c75692b28d074c943418de3145a265c4d78bed13891a0e48e892312362cc45438aed0f2e41549c38399223d19de48e8b310f26276a125c2770d0619dc37d86a50d461c3c422824b1ace4b44827807b19c60d5a6b3c5df13b237044ee424b84960afc982424b81f60d6c2d88493049527ae7e986a3245e198432f87710c921a944f58fd30c2e177c5a285ab072641341d383910b7608f41468325011649fc51989fb14121e5c6b38e3ca4ff1ddc48e8b310f2e4dba4f5c6170bbe003c0818f3b07160e4c4f55257965e23b2746c445180a1a6c2918d8c93d746447468a3312fa27ac4d78a090f2e11144998c83184d3a369fc8777123a495c59887971d1948be330865f0c921a8c35292a3077e0f5454b861b001e040c2d8811b256e27646f2877d245e248c4b3898d13062a1c93f86c4a56f2b8c0458e0913b21df4917891b12ce260c52f81cd06254a8e3b8902702064a8679d838b025e0ef293fc2ab13124ddc4b352679a5e00e2917c96d245e267a83bc61b22892d165a2838a927709dc066868d12760c6c83b4e8d9d1a27b292bc923150e2474598879712fe26c43298c26a0ef1a9483b90e7037d41de35288c304d206cc83b8fc90f660f5c1ec800f0ee600e41c184ad0b61494639a87bc92770334346831b0d4a09dc461893b24a206fc8c88d9b05960e3c1c480fb07ae2a5c01682a70e6a144c3b152518d4a230c13b826304d206cc2538fc920ee0f5c1ec800f00721cd4256876309e6391a83bca39168b16ac7e9493b8c0e32741318fd307ae0f645a2803884ef033413b893b0cba1a347178ecf18df19743528747171b230c36f493b93ba276449d867b0ee209dc81886a30d4a2e341d58fbd05e60c9c3bf891b15da41dc2ef85ab18de2d2283bc6610cbe003c0818071169216c41ab83bf0236479c5a54b8d927609dc81886a30d4a2e342ef8dc19bca4cb25c6c6610cbe1dc45c685c1197e409a5c6c035006e003c08185b114e2046c79d83bf07ce37cc8f38b8c927727744ec923712752e3648d8b4b95da2d2c74092ba95b30b2c1c88299207d24ee3528277019a1a347178de5118606fc1348fc9171a003c2ef8f790b56370401c8a3907a20efc49d8ad89f930b3483b4e2f837a29c25c6c0cd04ee1a3435281bf04d23a3c3ab8747001e37cc4918a87037e09a446192511f920efc5c685ad071e0b147174b8d9be6246c57683bf1bca083c1e88b8c95b32b644ca4fc9837e09a413188c3071228e416281011f914946256850508760ee25decbbd0f55493600791ad857e040c8d651dd889e101a8a8d2ef0a95449e7e88950a21f040c79d838b0b62464464e812f21c713342ee50e18cbe003a7f2c0fb0c853f260ef93c89f0303343464a39918628e40df427784ee1a940668cdd0cba10dc72880390d1a040432e88c314d21b8c25588c31f0206fc01682cb025e0e3a7c0c269036641141c74e538a46308a728c7331f0132961e58802993b16d497f4ae7a24e06fa3f4c11b0ad110de25887310db909de4ee843704ee177c35186a515ce27ac5168a090e3e1fa45d44ae78bbe1ddc491891b150e2bb45d887a90f5a2e2c38f89e9140e25ec0bf844518ca3294602447d873e327221bc6a50d4609dc2ef86030c2a186421b82bf08fa25f45168a1f0e3e46c43d481c7039a25144d788db0c5e30c43ea850725e6) (ReplayFast.packedGroup 6 0x1bcc8ec925d15f1068616181a0972b032400a86b1172a1b9c38091910eee24745b18b312566421451452b38dce1e4a842c9ed210a27f25cac0c9172a2752828c4ab20a1443e096802c972b00543588b950b66464493a82312566177c8c89275054a08c401592c5001e040c166910f1f9216c413484b10faa14843b18c4d233a44f41e9807303c64dea93fcd7b27a52e5693f8b94a56f0efc1c84b958bbe4b1495b8239046e4b5c5ca85dca5af04b407d85b10962003c89ec2cd221e44f401c52b78bbe4b1496b92b70bb94b5e07d812f071e453e7e4914ea59f452c25586e2a58b198c25984371ca2083a95ec02d209a04b417d52bba2b200b25cac4ab17294ade25590511729452e15f914b005949fe00a8c9d054a49fa959c66503560b2c72f81950e3a071c0eb929311d549fe1188a6924fe276a951c013098a11a293fcc1104de3f240d5800ea4eb0e9c1528231036e09ba8eeccab1459449e08182cd221e2cf41c88619046e00e26eac66505963752628c2cd221d229e01287dd114e3142801c72908921a5a628ca4f0a1a314200ac01513b13e6e7f081c706392fde24a86f517ed33063798bf71bc521ee33184b323b9005606489d5002a16f443d488b8e02464243dc0c90d6a330400a85bb111616cc4b6845d1f3637cc9a3891d12362494394872b16622bb446d89d3130e276c6bd8fa11e5a21ea7cdc777123a246c5b18b3115da2e2c3d683bf13b6008c758849521ca26d2445c96d0eee248c5438fd1123a2d8c49288db1662032435a80150b6611744ed89d3092a3ac49514307a09a0afc1df801e80bf01cc0074015802a032435a805f060e2752362c19913810c1e2db89cd08ba1ddc48d8aed0f521cac3bb891d124a2d8c46d8b8b0c96274c04dc6310c5e3f5440188a30a1a1064262866e80bf03244ea896d00be005406486b508ba026c4fe89f50eee2474491891b124a2d645b18eb1150e2bb446d8d0d092a3f445c5887a84a32e2c71a87ac81371ddc00a809b066e017c4ed891b15da247449288db16622d6475890a313a5026e02f801501921ad422e809a8343013c17c40cba1ca26fa04dc64b0ef2246c5d8891d16d21cac3948aed0f5a0c1c49288db16622d644ed89d31d62222c851405f802a017c198833b0c961ddc48e892312362a1c5768bb11fa227345c587ad0d8a273c71e8523027e22ac4038047102e026a02fc01500be180c4e6877912462a1c7e8864b12362ec45768b8b01961eb202fc0c919821ad400a89cd0ef2248c5438fd10c96246c5d88aed17161eb44ed805f01970c1c4e7405f92362bb43d683bf171616d422e854d1f36222c6dd89870047413415f801f87160e2407d8e26802b032435a8ca3019625b42db801f002a1de200fc33106764aca00ac9cd12462a1c7e8891d16c61fac57f85b708ba017c00f802310fa06841288adf03e610444e985ef0be2400c40185290fe6005402e853c80bf16dc02f40cb819625b27cdc57316ce02cc8ce91271dbb1c0464e40cb8eee032c65185df01921ad493a833106763e6c76e924113622ff44b14edd92462a1c7e8891d16c6125476e4f9b8bbe27d44d189550bd62ff44f84edd923a3ac449288db12362bb45988aff0bbe11742ce8edd24ba4adc57c8f9b14053b762f785f1100649fc76e52b793522ff44ad52b38bbe274c4cf89510bd62ff44e7527593b624745b184951d62248c5438fd1124a236c598845d24ea27d4951c5ef0be2293c40187dd24ff228c2868797022e18da93ac91d16c6125402fc45d00be274a468c66311a1449e2b08565218f114422780b126ad017e4918a871fa2192c48e8aff0bd617bc2f8805f218e201a065c77701921ad46518cc10196276a7e8c1cb0e563f82065c9cd123a3ac448d8aed12462a1c8568b63092a2cc457f862d0b3a49743d58af90e3a3e6c8ec80cb06620cec4e786c5a24e267a065c91d16c6125448d8a5f15fe1b1406589ce9c4f08c401640cb8262249440e8923150e24745b1864b0bbe15cc4cf8fd10ac22d9c4a8843b08a2113c058869b001e032c6c881e71c4d3f2e1188e5f14d2003a758cb311f41222e325891d16c6378c24a8923150e2cc40d18d7b0ce61f743fb87fb0822222c7588e851f961f7a92ec64b123a2d8c6f1891b15da248c54390ad16622bfc3d381430d2e13ac8eccf9b101946ee2638792a18f2234758487b804a1f744538a4f0a1a3f5431a43cf84ba42f2183ce3d1896148c09f80470aa60c1c0188f5110f60ae41e750a38f2634345309055a3321e5a660ccc113ad3e6e2ff8dc1949e3d6c3ee405f8be2017a362c6c5039a0ad46e04f5b9f1a1e5a758c0050392112c34d4de388321bcc3374dc18626050402f4d6789ce3e6a660c0c90d6a328c660896c99ef2c6c48e4cc199822f4471c845d0eee248c48d8a8715da33dc6174d5f96c62cc48514cf7987a3a0438f814309d620140e681cb0062201c43d888d079e357c67b88aa9abf13ac2a78d5e99ef0aec1b38e7507e62a72651c0c913a931be0a3811d02d92fb60d1907496372cc46014acb8162113c0074ac98056476251ad1bb08de4e02064c0c913b926be2e083b290ef267c9f8877884ef23ec4a140c981921a0438689af04ee1974717868c84ef09dc4ec4823a59e3ba213bc0c90e1a09dc4d785b70d4a208c3bb89d70e3e248c48d8a8715da))) (q (ReplayFast.packedGroup 6 0x17ac4fa8417212905de3bb89cb0bbe192c0d08923150e246c57684690f561a5c7f0814304fe13ac4e6841718b22f2c0bb8fa488d329c4152864b0dfa1adc2ce87a709de1cac67085f114e2090c3c887fd0fca293c4098903139a030e3258777124624745b1892511b6225457f841718b2302c5e585430df214a474d80210a1642940ce8469018601aa670c777123a21b44df89f5101a105c62c813d1796065c3b6836d06e60e4c8a141a18dfa4b1453883ad054a06820bdcfc9001d032e064817b0196338451391dd146537a665589e899c3032c0bd932a903311148c882431032250449f8945117e320c59888db1d8a15643cb86310e5604cc8144819888a192c75d87a90f5a36b46ba872b10161ff445e88d7103239ac3188ee102c238d2480c2c72169202e5b18b31185a3382065c9d916ee24040bd8b9501961ddc49288db123a2cc44ed880b13a535b675689b497b7369400749018b66032a128c4451ba1032e06589d8834b076401c40cb82f6032400a86b103ca032c48081a5145227047598992834b1adc32581a504a22f6c4dc8eb313152f6e3258ebb082e31643bb891d12362d8c57f8b311d622bb460587ad0dea2f6c872898484a326dc4c48777123a246c5988eb115da3cac6bd825099ef30b43b48ee492031ac448089e7145227dc3bb891d12362cc45768bb10f521eb438e83bf1baa1b045029127001e198c25992b30db9240635b86b103ca192c67b81a593da27f44cc8c59034a240267bc6b10eee247448d89cb139a2d8c7588b3115fe192c20b8c59181609544c38bdb9af606743fb8e8518ee0c1e16b853e8197276c06489d5060e0b440bd864b172a3aec5ed8777123a246c4928b5916623ac457688db0f5a032c4dc8ce19e564392065c7ad1d622cc45b1864b18161bd485180ca97b72e54183817b0b6a2f6c016810d16ee192c75d87ad139a192c3bb891d16c63ac460586f51c6a26d25edcb770486192c75d87ad136a1ddc48e8b311d6243925cac0150d62272a183c0c9002a1ac45ed89ed13fa1ddc49288db12362bb45148b950c96316412a86b702f63aec3d483070e56288473586f911fa200c651cfd50c612f6e0bd80c917b60b443bb891d123624945ac8b3115da236c3d683bf004612ec2da90a314352f6e0bd8bda860f1ddc48d8aed0f5a16d41834bdb85a21ddc48e891b124a2d645988eb115da236c3d683bf0046428c2da89d294cf105c3258cc117f21bd45ed81ab126624b447188b3190621ac5334bdb882e192c4a0893f11c622cc641886d14cf2adc29d8f750a4e05dc0bc8fe10f4e13bc1b7813d1bd105ee0bd89d89077105c32585ef0be233045fc883b0dea24cc47188b314cd20ee3258f2d1af61fdc401872b060223b449f90aa8603105c5b18aff14cd09e61558b2283a71c0493a41ab8bde17c475c90e50fee33843d541a184623f240d5417b8192005435881e50b3a068471c8bdb1c6e279c5128a290eee2474491891b100a2a1c5768c2f187a3a0413f84eb1e3e10fc0a18807108e226c41d8c1502f6074c1e2830104f21bc4124879a97b706840648e39002a1ac40f2859d17b628bc4f683970eee091e48e892312362d8c4028a8715da30bc61e8e8104fe13ac78f843f0286201c423889b107630540bd81d3078a09e437682470ce12f6e0d0877719ee275a5cacbdb2109068606481a10dce2e545fa8a28972b068438086e7002a1ac48c88777123a2d8c59887932109068665181a1172a1adc00a86b103ca46446b689ed13fa192c62c8777123a2d8c842825524ba0b44480525d93fa27b43258c590eee24745b1908504aa248c543886d082e271c2ce925d144217bc2f88bcb1bd31db42948f7502ee05e47f087a70e560dcc1b587fd022637a292ec9fd13da192c62c82550b3a18b492e4d6d8eee2e540d0891d1246246c5988a8715da4a8c64e8d6ca5af3cb43fb4d6d8f2e1e4c12b8d6c95d3199421b8ae8a54700545ca81a1123a2cc48f185df25461e5c161839325ae12ac0168209825a082498252d7858616c402793348413082417a50bb832e42ea8f1c00d0cc6478a951cb95123a2cc43cb80150d620b440d08c9d0f264a8c1ce86f304ae4b5c2f785f112362bb44918a8727a54b5e4f289f5001e105c3fb81751d0a2f2a951c6f3123a2bfc4db89b9082e150c08c9198a03f407c4e5927f882e2732574c0390e6636420d0c0c913aa276c5ca81a10b66090c00a8ae90eee2474491891b16622a1c5768d6d8f2e1e4c379927f0bde17c46b6839d27a549fe4df8cb9132135b693f898495d306dc3bb891d166231b496381b7054a009c06686b118da35b49c086630966101c21b8dc70876116438e8e2115d24a1a0d0c1a1094d35b663681ab801e06ac117826e8343090c5ca86b7002a1ac40f281a124da24064f689fd1332192c20b8c590eee2f2c0ce891d124614a429387df1d0a2bfc6b6889512021fcc2a186f900ce4a8a0d0cbd30341476633184b3118d06862ce801503ca1ac45ca82430c5a0b4492e81b7054a31b40d0826f0cc608ac21b91d8a4bb27b44fe89c70c96105c62c8777212a2f2c48e89230eda21b45438f7502ee05e47f087a709de1cac1b9813d101906860db862d054a090c2ef859d18da09bc117822b001e06842d884b123b300e40988777139a248c543891b15da42b448e8aff0f26) (q (ReplayFast.packedGroup 6 0x1ef27e5ca71201a41dc3db8fd30e6e170401c815107ba16c425b8ced8016003420282ce986b0f6c3dc4b4593b6007c7ec4b3b8c2e439483b8fd30e6e00e459ac61702aa054410285b0901f007c00a87c3261d081618587e8803f005400f8751040a34bc3978a790f6d165e1eb880e840b007c37e86e7040a165a3acc24b13b5165e3bb89db04772474598824b1369007e00a801f0b2e005455f823b040a00543bb891d0f864eba2cbc61d0c364d7211dc015003e1cbc11d87b3232216ac118847684771cbc8c8904304621b849ef84b1251508d653885c1054a14843b1401f802a1cbc2cb801f046a1ac43ac8abf0c36187401c82a30ec64974290822b005208ea55fc72f0f6d1d6600a872f25fe165e00f82350d62081400a87c30eee247448d8b311762272c2cb8fd30bbe185c4e793a70d8227f22cbc205046a1ac400a87cb003e1f0c3ac87b30b2d2a3e5148ab713f9241e55f89868b2f0efc3bb891b14be1cbc253859723d2003c0e2916122be12ac25885ad0dbe00b43b8812d00ae022c0aa931d16e60f6c949911b26f60c3c052901f13552276628800e8913040c6768fc8846b08d453884888b2f199436f81910ee512261028df3123a2cc49d6801f846a29c41028235003d11de36f87710721007e00a872f193a366c00f9077152e1ee200fc0150e5e007c01484ab20a2489c3708771233e2d1200fc015005a03ec23b87b30b52007c3b88da688ef00547e98b3b152d08d600a872f046a11dc3e190770f6e1ee430e85a9151d11de00a9309094d08d600a872f04621b7c37084b1152e08262d78fd2840b08144458205046a1ddc10482e9804e4642104c6b1002a16ec01682a5036e074c3978e5f1236297c10482e90726097c5348a6f0dc2003c3b885a90b5a01e402b93df21924c0c04583bf23722cd44d88c35138d0ba60db8e5f270209bc11581e305d20be4161889d1b850ba603f80790036003c10882e91b4908d61029191002a08142dd872f046a11dc3db9077091111de3ab80150e5e397c06684771fae4cea244c61d26b511de35a8911002a1ecc7e691e9001e241c03c83570a960b0c8f883db08ee4c4211ad04d25e23f2a102c015040a1d4437f8d850912165c3808d850ea21cbc95e87b90f6e41dc30e85a90dca08d48af4597857e03ec0118fb107b2165a244c015040a1c046c286e70911457631889d289130824096812f0912326a872c6170f6d122619386770ef108ee872802c840b005410282098f864572102c9cd2616129c00a84890d6a081494a91e3047604bc98a82c104114c56097800f0586082295ec12f0ee2082211dc4a723c61ddc48e8aff0e5e489c2ee87710cca12ac8b086e11fa634f411d85ab23be003c6df805700b2314c80f8a04a52b0afc94a812f04114a56253872f244e177433284ab0dc208dc98a83d9233e165e83b8038840b129c1a4820523c6165c096812f02520bec0d6820b01ce03742c99163814a003a2cbc4a723c6489c1dd87710cca4c7c9524205857e0814096812f2549081615f8349094e1cbc91385dd0cca198c25584d30dc2081498f90c8840b08140fd820b0ec643648cf8fd31a7a1874383859320c1122698584a7002a1cbc35893190b2e1224096812f264a10dc36f86dd217a16a417d8357228e3f4a244c4a7002a177424490e58956458a2cbc6b1094e00548729295091200a4091812f257a2dec1ab44898eae1ac400c84a7019a005439792270bba199433184ab0dc2467c7e98d3d1b7a165c24453198d624c2c00a9319094e478c3979321025a04bc64d833f264a1b7c85e93a905f14c963b8866503824c12990c4a723c6489c1dd87710cca070417c931f80e2003a98cc01526161ac425390e526324a5615f9305094e1cbc2ee851b1a5e4a5298cc6b12616129c87282bf002a1cbc98292270bba199425586e1046e467c98acfd7230a3f4a8cfc7b3233e16c2985c01526131f2c980c72f25ff181c3db4a638a46273a030c06114c54bce32592f2a5f7170c38452f3956a298c33752f184623f22973c5c1075e1e8a972c76d0a794b763bb891b25b72bb441152d9857a39f486a8e630c2a18645b948c7918e46428f0c05923c14b3e8bb9190a547175c480800e982f0cb460b41958472065293ac665032934fe092812705e901b669f90228087010c036525d8ec61324370520b9d0a482c3eb51dd88762df28a1c6ff20a143960e08189030a4b3a85ac22d0362471a00ac01513b942ae0e388eaa14b16c409690e2a1470b2c1c750858556192c0d1832919d2032c4764f75851e0e2a759c2ad18ed2f0e2088e74972b2c2464c431390d20c4a582c2290711091e0d1833701962c4a0d0c523134505de6c287331bb5032e5b18855160a22aa064cbc31239030e63a82cd0ee500564ec80c913aa030c06480151c7207945ca80cb0b3a1ddc38f891b15da091c62440cb93ae030e4ec81770196005406481a101862752756ca710b5216ac67040c38d621bf453885bd0b5216ac3bb891b15da030c670c3ad04624a3c3b8838e834305dc06580150192275435885bd03410b5e16b8bd4901f375400741a18eee246c57681a1018716dc53882430d6e1e443d68b8b139626d472589d3139a203c45680c282ef276406480cb002a27542de81768fcb26ec156898c88d327842f589e482ef16dc35881771396) (ReplayFast.packedGroup 6 0x1ebc3c292c108d336a4234811b0b62048c2538d850776070457291648f5f4d042b243b986820ee2180cbf70c96330420b883b06022adc67c8ebb11ae23b449f88e30eda18c47e887ad1a1a2bec09a8cc688d336a4885856911a245bc97784ab094e17740978c9a835706ac5304415964e00521dccda9057a4efc3b98ffb0cc64bba1cbc9db072e00543e993250d424dbc4ee83b906c22bac49643b9a38210ec1b0893319060ee21cbd37b1b624c9400a86a11c721abc3568469138e28dc51789ed145225fc5108397190a490450587af088a2e9c7128ebf15ba2a1c4b188531122022c4a180110f6211945a783bf1c9610544218c131331321651b856f155a47043c5808b08760c9c61e88f510d237ac4d88b71033111a6992846913b9206658d88ec8fe32ab499d91c088d3005435686a10d5e4c946d8937b190a1fc423492311386281c50e85eb103148c600a86ad1b621a84357932526f6321471c87f108d21c7c99f894127ce273a234c4691bd11fc68e0843b13ae1ba43f88c3c990b28ac51289c1250606645b8856f246249846428c48a6f7276c9b7c0150d421ab49aec9cd26b727549abc9cb17f6275a662c011078a0cbc66253498bd631c26d8c5b3002a1a8499286ad16ce38e44e68db1141628dc4f68a29088a0e5c20b869721ba23b26d8c9cb13aa27344eb89cf082e36c446f8abb088a30f44ee4cb5939627544eb84170dd236c45d788df0e3e2aec65a5263882e498a9a3c00b01694d0e7aa8557038e22f418e82a911554cc699889b896cf15d45b393418ac24cee08d916e9c8b3914506533593d21c7c4f7532d9c6e28aa993c9f90e3e27fa992c0150d5e1a8435687c70f762cec83b87b70e3a1cdc01c83dd02a216c4249932714164c9492f53279c72276c96a893306c14b5664192d4a64b23b440289d7154627526e7c9cd056626c44d589a11b9e447296acba7139545be8b785b080c301a403052b98e3206cc34652ad936a275c32992679d66261a917c9cd130e323c4a851c789fa12da8b9c1bb26050b3e006865f059d438e62589cea0870f6c3df4d17806a002c25681050b6121261348d1681e721240794f638c9627527a6c9a3130630344a64e8d861e267a622d07d0ad12a5613682f8847708ec3bc49eb8a0245ca028c051175231124bec4a7096625f48f1493b806a4ae2479c7bb0ea30a5c8fb42eb96fe2752104c14b02aa0392102c9c713fa282c4d8852305d5007e0e68653121e3d3200ac9d9003e00541028e8d11e6186c30e8751041200e23a8c75124ce00523a8c0151d1a1d443d989eb127523ce00f8205002a410c4798a951ec624ec39f8a970f793d8e54a80150cbe19846978f62952b00543a8893b0cbe19844f5889d152923ce00a801f040a410c83b88f3002a1d443e5893b0cbe19849179227001d410e32e872f0df6410c96286df18b608e47b1c039113b0f6444e48f3802a23cc746c7c31d9d23ce72388f31275391e388919091e70054723865f0cc248bc479800e9c8f197439786fb0dbe3286118919098b7197421b4205803e1a8c00a82050c3618743038c5b0e1a1f0c6208a710b8209942908b170ec5316e00a8205003e1a8c30b85df0d02316c4ed86170eee2474598861b08b249b417487570b52211434687971c8e1dc433083931942003a62dc77712362ec44e589cf0d822732102c01f0d461a0400a82050e1a16dc3e18abf18822a4453885c104ca09a4290868d0ec6197c39b8fd3007212dc7b14205802a08147e94c19828e00e23abc1bd2321081600a82050eae007a5d4c4cd0b612cd64dc8d8d1bba268a3abc681093e2cec35189cb139e1ddc4918a8713ae316c5d445ed9b1a306224fc72f0df64c82102c9db238e005400f86810d4a1d443e587470d464c849368777123a2cc44e5891b1762248c5438aff13a61e5c3c9825713ae1bbc329849f006e09c41ed8205139e11145d38e8d0d361c842f690e31b1908161c987771236297c1df87570ee60aa4161905925aa4fc418785b1011608123abc7710cbe198433d907d001e310c17c449f803e1a8c00a87cb238e1ddc4918a870ca624744e58aff0e8e1d5c352849f139e11145d3869b0e461c8459a83df1b1a04c4871cf8d14d52cd61ee82bd0ee6197c33d845700724c148718504893f005459a83df0072330c24f8661067e166c95651c793b6007c8c88751238e49b40de8c11249d471e00f86810ea21d1c9908bd30ea246449d38797037a0e4c34691c70cc20902990c65d24fa1b7c808868ca63329c438a902e841308243a88d2e841308dc39b83d71ca20824370530b859a4a5293bc4b124ee4c2a463c4b1118d42d61d390b4a62b0a3c2d49192957f1f0c55f53118a5e17b4529530b9b0a10da00fc01f13b14c268068a70a5ff300c5054b4587aa473200fc01f168a005495eca710e2a0eb462051f1a3e2279a94ac5ab0901489e25391ac9f971a6c1848c76901f14bc5294247a5d61de211acc0313a9007e5a285b7002a203c5a2801f046a1ac47e586170b7a38e4538900d1bca26d44c382ad048e27dc6258a04848f37941569227055a27c41238972846b00544078b450d6a3f2c30d861d162e08d2913cc4b139947c64fb86c11409467e4dd89b724e2301211aca710e2a08d27e5c015101e2d1400f8fcaa0a327c466b89dea03f00d401b873507be)))) (q (q (ReplayFast.packedGroup 6 0x2704938898512d6253c75b8ff1136d08364ea80f30fa6021c3c38c4301b603cc2c58341068e27341938c39130d036e4da89d501e6310c6d889cf0c9627343e980870a4608341a6911b115623b406d84691395036e3e9851f17be036c7a9848f07f613da106c64b064e1f4c0438cf3041a330465a420d8fa6147c3238129193a05b401a8033041a373e3b387650e021cf26d8c0f31886273404389cf0fa6162c2c78cb50c960c9c6e78cc1998236e47a2911b05660d2c4d08db112d1373e19387d31f0e2ee454f83bf0e3a373c7a2c5230c9622ac43088ed14fa11a44d04f058a463ade19a8ff8862711141894cb5929a0acc65a4cc19d3a27bc5068965136611147824cb58c96254c4ab852319373adc2344c39855a30e44e789511e8a272a621c0f3010e1f4c3c44b3586562542447c5b1094e13348bc91590bb903ce4ed80f30f8e1eec83b8a9f0e6e021c67987e90f120c9c1df871d1772223c1a0834b1c720d84499892d10c6320c4e78b350a4631dc93d899d191a25aa447c0f30f8e1eec83b8a9f0e6e021c67987e90e3a2ee471c888f06c11fa62bc803902a205543f485b0911f47dc88d83df111e054424985b0911f24cc49a883111f6223c2918a051546281a447c9f7154627e2424c88f128106ae6dc89d5133e25b43258bf7039a33046ee886110ce218c59888db12823ae40d5475588b60bd417b846f109111a6291864b105229fc20b8cd708c619bc38e900488b7013c08f808481e703cc4e9436d869e1e32079c08708d21e34079845b010e11a43c68561094e0db48bc834b207a0d043d7806d089e2f8c7a987550e9a134c2ee812d260a401c0cb90bd03121b7c9e283611266238c56ec9d720ea2752234c45b094e0db48bc87830af215f423489b9138e27044db8bfb17f2270c3738add222a261256ed1e31b52003c16182f50ee64bbc3f4933e88d3116c2be857908d2275488a898688d327744ea89db06da129c8bc845b0f0615e42be8add139a11a40f28a6697130aa43b68a85950a0bd2533c64b05a216744e58bfb17f2299c4eb86e71b6e36a48f18941001e238c16190a1156d11a61b684a722f21e0c2bc857d15ba11a464d8cb5025a021421d8c4295bb0af417a812d010a002c8f380b10bae11545618293006a0f9222dc36d08b6021c9ca939b0f19116e043878315ba26d42ca89cd271e116c4ea864b15cb261c1568b8888b7129c8bc82bd05ea0bcc09680850bba0024005804d09ae134c0e08ac3108607e4149848b07ca00d422d4add8b222b742c889cd271e2b94154876d055a4c944c6899313364d244c453258b22129c8bc82f505e60164068812d00e214f456185dd115e22cc0c184d7176224cc007936f264a0d82079c59d136a27341938199068a275432580f2a22b27344ed93a7126622cc14ec9cb053a25425c4c9db274e24cc531883095cb2734572935e8a6b31c44f6436d810e1e249cb8d230f0e15f42ce89b513a644541938b890696275432589cd01e727744ed8db922364e9c61c8933125a215c4188aed10d614a47408d750f560dac1b68987120e1cac112853501e52e264e689dd13aa272c4cf896d1712254288ac341068a44529cbd39727370d041a292c0a6bf28ac74e89ef0c964d7a572c9cb15ca27529cbc9d3272b26d49c7c9cd13b627746dc89cf16f24e267a189d495bb272456e89c0a70f26cc4d089a5269226aa9c2c4db09a61d9a9b7d2412665021e1cb85bd072e16dc00a86af010d4d7e20b9360a5fb262c4c9898d2182262202ac05526f5021e9af8397002a4dbc67a87c10f760a5c35682e5157e2a4400e85c10b86451c1ef9113029605449bd8087270a1e1497e53858f1603742ca537b8016471c2d849af935e3a3a9b7c3970b6e0054357935f2581445688a86c4a6c33c1c29d51158c96066489a89b912d626dc88a894f082e2bec3b68cf89a3b266c4f789811d3a34729afc015072e4d0e3e69308a6830a4c0f1533f8cca45bc2b4907d0a024d7a99dc9ff141a2c044b252d599064b5492f46278cc2189a8bbc1bd240a45dc346532591a2345c22c52e3a58e003a941d361145548c622285230627073418950e98cba25f491650bb858243a27b4d2ef11fd36ce20b89ee9827098c13282f89017210c04593428fe3105c971441597f2445c15989a0872f00541cb8bb913ba276c1cb801517721ab435084150b661fc44ea86af0d421ab44da801d03320ee45b389cf139625b42228db912a2202c4cf832f2136274a5b3c07f069a16246d94a19943223b2405c4450c961db41598bb3135217ac5759373101622f220ac0150d4210544ea43139836025419783131189105600a86ad082a2d9c7b489b50d5a272c4e6864b139e148c6098feba23632164188933274d304e32587d30d5e148c7118c13190a25b2711c58f1c453da64da80150d421abc1cb84150d5a2d9c1dc89cb139e192c3e98445139a4e945e38db112d22524782c2b31ed136c620b8951198a267a5e3c58f178d321620b8feb21ba224a609c94b12920ab40d18c77176b237c55b4b89882e33125a7c417169e0aa463b88df115e2adc85d853e969f105c17a82f300b2065c5c448918306003a20ac0150d5a105444889cb15ca274a575c44517692b964e69349139d2b764dd89b9136e4d244df49439e0a25ca448c0150d420e5c5dc86af0d5a) (q (ReplayFast.packedGroup 6 0x3d7c94652b9981e2592946c7c70e6e1ee2167c2cf136949de32e8f5f8df649f2167ce8f139a3d7c2ef9277055a0b444ed81990f9a415c4ee82cf1b7549de7478f5f139a49dc93589cf0bbe0ab44e685232347468c4e552778c3a186c2ef89db139e00e44a885231fe60f6c639899e911f1f34350888f0f0d40163e686af200949ae356859119e548c675492f29ebf26d44e68a631ebd484e357875e9b2714b42238cfe8e4f163428f8d9280d301a429e47258e4e1c92901c01726a943ae00490eaa30305648c04ce18e1633828fec663264547b61a49202a3c714942d351a18fa2403460e519f85664dd289ec10322792ca619a8b28976711245d94f4f8b6e3d3a875c2c921d5461e15f91a0a30300cc8fe51778056461a8b8c1cd23013ce615f8f38a2b3186c93b512180564482896c2c7251944563299212a1d347b407050e38c2e45c2867c2ad219d436e19f92d882ef009c0bb45978e76165a85ec56b26952a9e3068aa69d2b0cdc74a4dc98cca37226b3c661257112fe25f8d66a12f0b44949503784da40da7afc2ad1ebe32e2623c703188d3a3e06d89d89abb1c8c0e8927298b71bec62d4b01a1c62762565c65d0e0638bc344497d9c7222aa424c565225a15a2242c5790aca2b2c2b042cf9092273a06dc2cf01b6021c3e6934312fa16dc0c69057258106363e685b71e9e06342c88786831b1f3437e87a314e24d0c2db8f4f04ca1d7c399876704d21e243c38351090a08540f18665031925f606d85b701b61f340438787111e25f46918f4e911f1f34747870d111e197c538826904ca346c791876692fb0b3c06d87cd010e25f43c483271c16415c9a185c10b8629c45b087a3072609943af8d950e7a01540198297052a02dc19282a9033226e44dd89851602253a4bec0db26861f34167808712fa3d3c6ae89b49e9f17042e18a7116c21e8c1328cf49abb35740cc497d81b64d0c3e6808712fa348c3c483510b82170c53882a516c233d63b38d950a4125f606d934322360b3c3e68087136a49a44be8e8f0e1a29c43c3826504d216543b3847b1a3525f69a187cd0332273471c85c314e22d8415287a30ebe36541c982690e3a1cf414a8213064e261c99d87ab1282215c41882dd0a46019c4ab42cf81b633d43e087bb052e41dc8fb80db26861f0467a87bb052e0f7c0a882ce911f17043868f4e859f41dc55f85b1059e17042e18055096e2d84006840525d2310206dc087111e036c3aac5751581061e544869c81b7021c06d888f0eaa42f43c181870f8e1594045909706820c9c6dc418792fa061a6dcc9b513ba36e44cf9253190e37aa85ec08701b6425c3aa8341111e1e1c2bc8f530fd226d41a688ef13b9425e85e80db010e272486d87c7212d436e04380db217a2724447859d0f0e1fa4825d04b13b51fa63db87bb20ee1cdc3f450bd911e15e42b0844f01b6021c3c387c7030e425e84b89da830f159432e86fb0ee61a240298187001d425e2ce904ba12e27323aac9b5010e036c447878d0afa324485e8f5320961d54477c01b1f0e275c6dc86530e3e3a044a0899f11de25b2825d04b13b942f644780db010e32442ce89cd209627244ed909793a627749d38935125a24dc47d8aed11b63a2c77489d70be2194c38f8987136a2bb43d58eb3078e149c527889b1d36088460a504b810e1f1c3c44b8998da2e2276bc1bb270130a62978c2899df06d48254a2389ae1a1a447c88f13b5272685e8a22919f163c4e4488f81b6223c76b8cef010e1f4c4678db1136a3fe6234801b1f0e27746dc8ff1939a273c4cf8951139648c44b64f8783760d2c7a2d04b1b97086c10b82a303c536c62c7834d0f1d33be0438f870f921edc234829718720f7a621c58f212d288e32e86fb0d0e1a242658dca93930d3c3c748cf8fa63fc2447c9db1b62310c7fc80db010e3d4c44789bf137627242f588cf159e467a447c08701b63fe46d88f531886288c1a082bd0f1a16544e689cf010e3d1432f8661111e33bc3cb90db001d33be4998cef11662e2462e8c5308de0484204805922ee00b27a2c523210e233c4ee4a239ea627347a28a031352148c1598a229ea7197437d86870d12132c0de81b522c93d165e687710cba197c3308f451ea61e5c007834d21b70e4c03882f49b633fe46218db1137e26ec4e493a70bd624cc45f919e9447288c4678a1d121e24fa85ec65d0df61a1c34484cb037206bc8b250a199e61f1c86d4aa9836a2aa283ad36320221b8a802c34f0f113fe64da80871dae3fe42c8834d0f193fe676b8ff906821d5615e8755111d2f364e7899f13ba148c8438bcc9ff3036c6218ed7139a274c8748f5392a2273c29189d7133e277432985eb18e53d164968cef15da0acc46789b29daf26d46d8c0db010e2b92677c933125a2bb44678e9d1dae28c2572c9cd1b622b9432e86fb0ed21a1c2048cee9b6349ac572409f869a027a677ccef274d330649d87be996b49ac4184c9b869e027a621c7c70f762a7c39a873723ee1f1c3dd80db153e1cd439b8bb907be05441678c398f8e1eec0438789153e1cd45dc81511ed616c426684b70cbe1dcc173868a859f16c426684b726f60b3a06dc0db13b513de291864b193511a61a08788841b1f243c340f38876141c24340db81e61f4c04380db0aea1e1a06dc0f3188627343e9808701b60d041a28347041a) (ReplayFast.packedGroup 6 0x16c427a919d0d5e40dc98e876106ee07d4793512f87a602b44215105939a43ce62988b312664bd2850c10307ce00e41c59037086d348608182bf006a02846df82f11f922dac6904dbf8206015c6df913c814301c40508056a0bf1ccc11b92249d9f4bc40074d2589564132690c103057e31442d8837709564aea051c77507ee37a40514b278e1e34824d7c77507ee0c6c04d41958cba0afc0da819481471dd41fb809b135e349435080a3164e3b3c82f8661204e129c15f91ad020636fc8c382ef00ad417e15f905f036a4c14555505fa076288c78c503b804e06f45554f19a09a00b407d91869d9f2c9c04d8d250d421dd41fb8cef1e3200ac511865f0f1a1654767842b0a3606ec81d8dbd24993c6615f904d209e0bd40de845b230d288e3878a22964f27343ba83f701362c9c38786a1069a349405189af0a463c6451b8a311366194c40588ed09ae1a3c0dd809f13024ddc4f74f198eea0fdc04d8b270e1e1a846928a230c92027c78c89d2a03b202c49f4f198bd6275c94e89ca81471a843ba83f7057e0d04677878d19c6197c05185951d9e06ec0de867f00323fec77a9027230e46b48268dbd0a36122a767d04f1c5b1c3c2158d1a81471a841a08cef19c6197c15f8e2d0376028c7fd4e2d8d420d04677931f0869349604d877519ba0fda593c34d15970afc826904f05ea06f403d802c935f0afc4d783ab1d9e2b2c593879d0b82170c5388e2f23a2413c0818fc90f022d24114926f0d1d2c9e1d582bf068238bc1794acb8cba2b2a348c68d019a1a2204dc09b139d03662d6838c8137274c3ba83f70136036444789cd13b6261c6f4871d0a4619a44ee85eb0e561c7c59389d70cba1bec62d8ff91ca21b7436f8bcf0072102445e81311c5a31742a9803b115e1a447a882af18ed2426484872c81b31dd41fb80d91282274c61d8de913b92a2e01c861d0f7517a679d823c87eb0b1418e40d9939a026c3ba83f71166218c45f8c8313a6261c29180d913ba17ac7508c050aa6272c21d83f512da2e0c607895121e6267c15583290132073404b830d07963d421fac9cb181e25442c88f1908124daa06cc9d3130e4dac2048c0f12a203641fa8c9b069e272c22286c11a4a1a742f481c7151643644cf43f5888e0fd2051c0a3204d3fe6350841481b31a8467987c720ee1e247fc87710cbe1984007810301b13fe634586871cce230c4228a97059603ec1c84fb18c3a0f643dd4ecf8f823b3a0b0c1610c6133ee63a8cfa9e8b00e444ec3d91139165e2cb82cd02063ec244ec1011aa200cc30e820f11390db62c886b306d9083e259820e8b2f1cec11b85970cc63d0e25986e49d830e14370409b8eea0fdc04d8b798f9a4c6204dc98713b6273c7a289dd139a27543ba83f706b6026c4e94aa189621cc46d28aa5001d026e04d8f4316f23b0409f8aa111b13fae162831f220a0c9204dc52317663d0c5bc8c3b0506026c5d64f81863e0c941a281dc9ebf1eb43d483bf0e3a375204dcb790bd631c42918bb30c960aac4188c770796236446f809a9aa71ab46a94f458eea0fdc6f4d3e50f8e41dc8c28de89c5b12cc80e4de98f8e4f945dad28b0f7516de4da8987176a16da66ac9cb0d82273a5dac0db0c0e18143e986a11b623fe43e9858b0a3e1e3c81e905a8b6f261c2db89cf1ec6273406d86070bbe1f4c66a834108d2388c82b86ad077243440cb89dd13aa276ca028bb51bd1380e1598e02979f2bfc5988bcf18b90fde1fb89d8979b06ec7a24acb8e0638bc7c08aca97131f0c98444158cba38b21fbc9b5082a0fdc325864901b62e246d58b19130e4d0c4e689d50d422f341a082bd1e4e33bc8c181dc979b192c4ea86a10c92274c5e689da9713036c30d861d0ca63d8c32489d71ebe00e220ac41513692a8645f8ea0882b0fdc20a89cc8a7314e41dc480b95fe2cc45c488aa882b036c20a8aa11b562c642ef89871fd6210c0ab803909ea140c4ed88431e4e0af41a089cf0a46417c4e584451015417e291808b0d5a1e342c88555210222f40c18b3103ba1e4c0fa905e9fd7177c4e78cd58a4627746db912f1281105620a8aa1a686261a20ac0db0c3a186c2ef8feb19aa10545508b2721412a8606d86ad13b6186c30e8cd50f8e2a84946803895432a841ef828914c61b9c3af4cd5807232d61ed928c882b1f1c65a89db26ae1cbc3dc83df05120a3c92e86e717f210544f04cb58f8e1ab43c48327196a1cbc3dc83bf07be0a243af86e714c6282c4d882b319a9298e3c98a63126644be93d8830996b276c33483611266273c291927b19693fae897803913324a348a38feaa42707740dd90809d1f477c1dc49c9868647ca1fbc18d13b1092e98a8ff2831b3a3c0c6824b05a2192c32983f713912f6636089ec9393275435089c913ad0fde30286090ca63d8c1fb86fb13ad0fde1fb8038849726d40c685b704952b9636089ca84973a3c0c686050c12177c4e689cf0a460ab416889db106631dc41a892d0d82092c01c86e713960fde3e986ad0a3e2f62167c2a32425063674782cf136a0fdc32582d115ca223c3e68e390d8a415c357818c95cb0b440cc86af05a2275457289da87ef187430d83f70f82194c32586490072275c4ea87030e7649f43dc43f7939a177c4da89cf13b6192c4e9876905a24e9c7738933116622fc1fb8552916f1d9445b875e9ebf))) (q (ReplayFast.packedGroup 6 0x36940f1c485001e3eac91440b193ba2de4178809b015e02c40f182bf0ee6276c180935c85171d9c3ae828b054d0c0618085df1e0d0c063309227204d0bc604d80b1057e2de422f8a931b4a20ec30a861913b627344e589d5001e00e45fc919d046e1b9c7e48d250dc1078e15f877319120d0487590d10312003c32f93bf079e116c17840b193ba078c18080b1139a02bc4cf896d13ae2bec350928119cd02c60f18b7919c6273404d89db1396275c5fd89d50cbe19840078dbf020602c442485b08603078c057809b0afa32244cf896d13ae261c38f865305560ca40e68c8d1d1e23d42ef88691ac615920f1c0af0602273404d845f03c60f9457dc99f139625444b689d5130e0aac57d43e581360b146d28a9307ca36fe30c8615058a00e47d5800e87cb0b146d28ce31526366c244800e8603078c04d845f015e0d6c644829d13a627344e5896d13aa261c0d18300853b27f451489ed082e490a0f1c7cd187502be4ee80af03c6026c357829d0af2493469183e50f9a353c2ef89db17c7275465589d6815f026c357829d0af22bf49268be31526348c3e689db015e177c30a86191a8a36ae89382cd020600e41df828f071e1eb41c98cae9a8b003c05a8d44815f366c2b28dbf001e02bc89382cd091242841478fc8853b27743578f8703c6026c6d5829d057e2bf41a5924d0ee639c406188e5036e06b478c866700521014201808505ea0e4c4ed90a50bbe3bae3cb8eeb1259429696185b09ce3006c15f8da91b4a372c41d86150c32157415f800f0072040c02b823705e120ee15f8da51b521dcc405800e853b36ac0f189cd01361abc9268f8713a6276c41d89411166275414e89869077267c4e589d5130e35dc5fc829d10761bd445987ad171632947384a9385962a4a7c3c7cd1e9d36ae04d8be303c6223c4e6935b13b5223e3e6905683c7277404d86af249a223c85281e308ba15e45aa8d3b1a9e177c7748669128a236c49f8b31128222cc4e989cd13b625444eb89870f261e5c0b08c0d00ce0e7c37785270a860094443841c9a9f15842b28dbf08a2446269dcff9174a108482341e381361abc926888f214a006c7c381e319ce250449f88b310ae2cc4193888f139a267c4ed8951130e1e4c15580670dce323c2a181970812346a673c09b08be34ea34fc5610aca046c6d5445f8cba3fe437d84cb1ca2339c91485b083c7274c447809b214a078c357924d00363e1c69d8941128a22cc64188db254e117c2f885ef139a267c4a889d71a9e261a22fc6310c5e27344cf89cb12a2275c4c38509181a057c3298067232e150c22f869e9a7734ec7744d4f981a465c9394d3b8bbe223c04d84a71b36494c1df8c51204e353c3b9856910920b2c00785b107f603ec422868683c734ec357924d003619747fc86fb174a132c72882cb0dba078c3a78218a14b0b141a28ce30cbe198400781030162175c02b92cb0c2a429294ec34d1d4949be4cf8deb136949361a78ea4a48f4ed449f52458d523e1a69bcd37158548965878d3796e6210a1f2c3451a6d06962ae81a506420c8c3b882c705920f9414782971e86003a6a7cf21204e02d43b9803302aa353a8a1c23d071944be1a28d3aa2333c8488bd1190b6144260c78324a20b12341ff90fca1e746c44eb509f858a0f448845085933e40764c3896d210a275a7d5c103191202c41e88057071604ac0444f07933e3a3e4b6924713ad36fe2b08565080236ae79085b09a430f4c01c4cbb84da0ef2644c2c51d7a0d1c7318615259530ee97d92e697c70b1467183451b4a199400785d7020602c41e98b3d16e60c825b5c57d1d7a02ac671861520fa159a06cc0d9251d26be64487aa83d707ac3cb47819e0e303229ac3cf07110ade84f8c48814716c407d85dc8137026c4e740a1916620c429d82b7056a3eaa04dc9cd0eea0fdc6f487810146026c9a180a10eea0fdc15f89db0a4638e44e98535069a27549ea91170f2624cc49688e311662bb462e8df918a6104402089af130225940328ffe935f315c4eb478181361fb43c089cc8fdb1f1c33a478181364d0c050834b01461dd41fb82bf0a6b38e429a878113b61e4c49988e31166314c02c8cbb05ed1e0629a93d513b514d62918e39143628ac514932d203a30ea178c2f1071d02863ba83f7013606046f480a083030afc332823920be4894398803902020e3c8a1904c8143026c3ba83f7057e26bc5ed880b1b561dd41fb809b057e028c9a189af01420ee45ed8181233a202c2ef810307ce00e479d838b09ea40dc15383930ec61d844e686ad0f0214d447f80590fda314a0c0c80b057e2dac88281809017040c2448d250b61028604d877507ee0afc0e98bdb020602846d582370b6212ac8a540a18eea0fdc04d82bf01464d0c4d78e8f17b6040c1a586af0cc602848ce83e70072008c628838b17c640dc28985df1b7a0e4c3b089cd1016481402c90f290171924178820300ae122c04585231c7a22f440585358a6a28a2050c77507ee026c15f80a3268626bc7478bdb02060d2c0e98035014234846df9245220b01641c991049d1f198c3ba83f7001e44bc1e88e8ea25f44bc8ce834b0cc60afc01c84b1249a4914902903725de1b841bb8842a49b44bc01c8103096216c427a919d0d5e0d2c33182bf249a3f2417a86d125de1d840fa8ac2a49b44bc01c81030962) (q (ReplayFast.packedGroup 6 0x11a404283e7006a04044f6873d041e060400785b5193a413497849ed857e479428e904d071e44cc1308c9c810b026c3e986051b620afc16785b72062314427b89ed072a00e46ca87311eae3274042912093db0afc26a875f209a008c38d8f5704d64742302c2cf01361f4c3028c8f013640c42db82cf0c0a23bc3e982e70f120c9c01c851723ca1c7439889d528221ba446748ef941627f451489ed133225fc7828962919f27344e789cb223a2752302cbfb013513de153825b04ca0e221cac0350abe1cf2167c09b0fa61abc467801b059e1814304803905460e541a5878f043218fc14a8764872b026c3e990570d5e233c16786050c1200e4151801b0b6e23bc7d987650a0e27344cf89cf0a460e544e584f713a923be15186090c0a1abc81887d30f0e18fc3b2876720ca292c10a82cb04d60712167c09b0fa61abc467801b11de0a8c167834b16f2086a167c8ef054600cc04d87d30d5e233c00d905717ae3ecc9108c89059d2f5e47782a3006600dc04d87d30d5e233c00d85b720621e1c3c4832717ae2f648328c89842a2f8e1358c9c97b319043b24bd7854600cc01b809b0fa61abc467801b059e1ccc8328a4b042a0aa40cb8e39139e27345c2c52318ee214c9174a4b806600dc148906507220e247f2821491df026c3e986af119e415c81888ef057e0d2c3c78a4b07ce31444728b79836e3272525c035193a19041528dce91df026c3e986af119e006c82b903111de0f9c01c85b9193a0a946ca826104d632ec10a90bf071123be357809b0fa600d4477873d1fea19044a5c75d0eca099c64e48ef81363b7404d87d30d5e1e1c47782a5193923be04d87d30c821d9a1cac2ab129626244c98095088a105c1ca45b781361f4c35085b711de18143048a4b16f200e46738bd71f660a241478b850ebe1c448a54bd797b203ec22d8845224200b428e8bd717092f6615f8b51072241341428b8496f3322404d4a4b813623bc304860517b123be2db86a1013640c43e98a4b16f200dc1f38c5117c632242da85b9193a23bc6474be38d421f4c2dc8c9d108a0a946ca4b798136292c5bc85b717c6348c2da85b9193a32fc4774d239912339e35087d3191f0d443c44c898d422fee3e9858f0f0d2f8e04d8bd98d421f4c467801b00720a8c5c285b905461a84422802d059e06e4832821496f33fe437d92c517c9292e350809b0fa600d4019878714961cf42dc8641108a1d72525cff9041e2f922dbc6a101361f4c3c3863901361f4c35085b70a2e16d42dc8c9d108a1d9c1318d1b15560ffc21845b7813640c417392b118a2292a0c6c18d0b6d2bee32e82310e0a1b8a55ed23b23625042547cbd913f929b63f48a6d0d0d06860d089a494cf0aac86648ef837a492a464c5231a0521ee91e89ce9017163c7f847e98d1609ac343455f841e04046288d51001d083e0198035041d15761a78d9c85cf040416283d301473cec64e409b8136028c30b87c716761fa43c341ab91fe1dcc63a8b5e834b26644d882ab133226c44b1832b191d02be15181d90431028e05180db0bbe026c0579343034a15740d586a105ce4a7440583270abe15e46dc808b0ace10ec4ee8dbb1282320c4eb8b5b278e267a424cc871b75202e648855f936a277435088ee8357157c356801d13ba272c0d5857d069a36ec4a288db128222cc4e689d522ba105c0ae92070a85157e94e89dd035727344ed89b513a6267c4a8896d065e06aa173c6a10cba1bec7a987730d1215e417388c88abb069405793430136028c06d85df0d5e2bf40f1834b0af2006c5e689dd1b76157496f893e8abb273400d8bcd1b76272c4a088e31b52372c0db81970aba274c6dd893f166207944da89d50f2e0e4c533455d9d2228a20d2c0af2686026c05180db0c3218542ef8341034a157c4058e39109243440cb8d370aba1e34356887b1dd236d243dc941127e238c5988361151e272a424c57d21b5202e15e83410d4233bc3c6855d1ff5157e04d80a301b6185430c8539034b1abc57e855d244902be04d80a301b6177c05781a50f9a348c7a786af2581078e357924c834b27744ed80b1a48e36ea057c0a30b3a02bc82580a3111e4b02057c09b0146036c96086190c2a1abc1a281a50f19028e05886ad013615e45bc878d03c6028c15f903d069a1dcc057910508a2113c1788d4f0186276c33385df0c3200e40c4855f0726413428d8e8308123bac5188c371455157e15f91d101f6117a178c2bf0ee62a4c0078103101618642af803900ae0356177845e815f0d3415f85790cba189c32f8d4f001e185430c81030072117c82682ed1c59028e0f180b1013615e4356878d16f202bc1a882f11092276c4ee80a30bbe2f8a051c5790d5a1e345bc910b0aca158406a8451089e3a0c28d84b7014521265bc86ad0af20f9430a8619109248dc007865f0842399a424c2cd020600e441dcd9b08bf3dd41c743e58aca1584052844f204e439c00742f1813602c42bc86ad0f1a078c057835116f234ec54982f10bbe185430c8301001e0b3408180a50ee6159c02b8649087601641f28981133626cc55e8a2a87cb36ac4ed43018cc612cc91487331f690bc6885856510f6458a0f1c09b016215e4356878d16f20b14671834123860bc40f1910501861144227800f2596064c6cd838883c70b1432f866103c50bc6162809b1526) (ReplayFast.packedGroup 6 0x1b9c71c8361126624dc47188bf1906236c4e780851366272c337840d088a274c4eb8b7d180a1c84858852f0ab218c43ef8133100d26ce96a893292cb19f406649438d4e2b4a477c8d1088a1da460d48d1888a073419780952186309a464cb5f11fd20662599110901726e493889b71382270c20b921c8ecb16c40918d168eb704041ec80330bd20afc6cd84a722851d4e69f816e8e9729c46cd473f87ce17a2398c033001e0b342f4471b995e1ea231fc3cf071d17a62f483908c0b163c2ae45b7941a266c4d98d8f12c914d64ff92b91419136611887010dbd133e08184ce89ab00a46cc44cf975232fa23bc9ff13de266c4c089651d6e28aa06dc64d1a3903662e083af14e2170c384823101b1015604d80550c0e37a406d4463869a2ac221cc5b102060e0c6184395888a3e72173c039059f0d1484f40d389f2121a02ac09b00aa180c06d86030aea159489487d322fe1e1c3c5811b0d421abc64e85b120560b3c34f80d30c8e145c3a9875b20fa466c3b942cf8c0644a48bf811b0b621f4c2ba8ce316d641f463785170c8d015604d8055053b162c3e98b5c8357052c32341a199760e220c6d14f08bd030e4a088bf01850606549800e82f72734061c9cf133e3efc4a84089859a2e3a02ac09b0eea01540c64085940a279c4d5937712f1015604d8055010a0afc0448291052e0e242da904c8113026c3e985b7059e021402a8089077e0a2414780c302f6060428e8753209a452c927819713ba38e44ea89cb139a495455b4181813640c402a80850b6e0b3c3e98089051e05ec6268f57051e0afc81b8fc917c647420bdd05f030216d4331904d02f5030e26a875f209a452c7e480270341022604d8089209a14741734089857e2d441c480fb02060f3c8e8408580aa0b3c04d90310b6e0d6c3e980850e3a1ccc1488297052a06ac14e89cb139a27544e793d92239021604485df010a0efc4ee89cd0f5a250445f8cd481470e4c6aa87ac810b02242ef8055006e1164167809b206216dc1ad87d3010a141c31f878701460e542db8e390bbe0b3c04d87d3058a388c3c583270186368c19281c7157a28344f7898117362592042c0890bbe015401b8459059e026c81885b706b61f4c21c80a3010a0e5614e89dd1396273477485351281021681887d3058a388c0618da3064a0a341438389072202143b140a3846e16d41ca8e6d08ee040c05144398eca1d7414282a1072a3d5c38d8cbb099e13641c48fc90ee20b2c83543958dfe361421c80fb2436028a0d5c2c51c460c940c4cef50721022602a82cf013616dc3e98089072a0f4414789dd03561d4c4cf81890a0e1b7c32489cd1396275420b89cf08c6261a0d5c3d113ba06ac62643958112015401b8459059e026c81885b718a20b9c94880a3072a27744e6908513a90e5604d90310b6e38e4628805500660b3c3e982c51c4623bc05b8325038e0a341c483930c0a0e543cb8933190614d4930932720a114d64718c8324c649821cac9e1266a27a44f3881922d50b9e3e98c9d04520a843b18299206e355c1c482c503bd022604480548357267c76e8189939a40744ea4089813602243e986410f0d028e6ea88d1001d02263e9876505423272042c0fb1975015616785b7013640c43e98a77010a015415f8089014606241f38c510b6a16e482685352495062639f80cd006a116439e81810b6a2344826800f25e23272051c09b0fa616dc1678055011229dc04280a30a3a145c01c904d057e04041c785b9193a0f3c1188cbf23a1028e15f90310fa6062405183e718a213dc3b185b50b7232740d0c26b2495028e15f87d3006a028c0a586470b6a16e464e858f0f0a32fc92581b12825028e08082bf014506260c085b51dba41343b192c51d9e0a9a044c2bf0136388c1dc834121a2338c0c481aa80ab026c8188a77010a1f4c0d083950e9201541f3803502961cf4323820f0b72163c0448a93227a003a02ac09b206216dc1678a77010a0e5439f874b0e921c740d083bf0fa60b1471182e711de00e43988e390b6a16e464e805502da02dc323878506423fec0c1818b04de0e4c853860593fe3474515439583420efc04d85b7059e29dc3e9839507ce052c302880b0c8d18161ad82cf0b6e026c8188a77010a0e5414e89dd03420f9c0aa8101077e1f4c3a98c9d0c8218144e589cd13aa105c932894124a5181611886df23fa1e2c02c8327139a272c4ea89cf12da261c2918b0a872b026c3e982c505ce00e428b86050ec60a9c132825b0729181681882e7058a3b747ab89ed19760e561c785ad15e22eea0d0c09b206216dc1678a7706b61f4c62881a10e3a0e54302829d00721cc44e589cd13aa105c93188df11ce2aec5868c5d24bd18161628e2319c602dc192818f03b9068604d90310b6e0b3c53b835b0c0a0a744ee88c912860a9c133826509ee096c1548b97071a272c4e693d90341250e04d89430a2e00e2231c2ab08c5250e1ad829d01361f4c3b186e71dba272c4e68f57197627b41c4838d0552068671c85ad00722eec21d88cf1c6e498c20b88df1de22aec4a18c27034127b66bf8a9b001a00e422b8bba919316dc04d8a7713ba272c4e6809b2062157c0808c9d1e760aa471c89d70e3e23244e74605813640c462887d3058a388c17384f7007202dc28b83250ec6077481b8d56810b0b3c04d87d30c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d74066c0cd01c208b40ed842d18ea3362070c085045a03340ed82e9085a16f40708cd485d308b42168cfa81c316fc38385bd019a002430d861d0072002c55e81db0a921514116842d0e6e0214333906301c1089e235876083d7005c10a40e1885200b4150842d20260384901848308fe0c9c3b08e390dce276411d897e83b7033411681db0d4607ac1618079232219f459d41eb810a08b406681db0d46186c30e80390e6e002c00485df0b7a16fc8c88abd108a0a8434787610372141c0f58df3123a249459888db274e1d920f5ca1f132e27147738a3283b703342de822d010a322467d8cd4819b187430d8039045a0ba420f842d03d6185c2de80850e6e003c16085490b7e464415082270cfa076c06687610e0e368423f901319a90ba630e861b05d200e259dc1bd0d1d0ba6174822d1676409c4228b86967707ac11689110c2e368c042861b0bbe16f400a8cd5057a330c1ed831f189a41ec19380190916141c59d877b143e28cc3178ca906c12cee48e89251662236c1b0876483d7187430d8039045a07ac20f842d010a16f430b8737001e16fc8c885490542089c0ed87071676335696f891d2511076e1ed81db05312f661ed81db058e0c9259dc5871b4211ce0709013002e0d4a0f5ca79045a07ac35190270fd246420f5c22d0b52021400a8617232216fc2de861b0e0e07ac4ec82a10e6e32fc23983db1536076465d8da31ab6089c1308c4d042a003c3b0877108ea101a239c47325d64a1a54dc343002e02ba489d20306a60382239c587197e005c2468dbd20f634120f5d191054216a42d587370c2e16f4116808507ae2f641149295167636841c682990ee20aa42038393206e071c00a843b0ec211cc23a91f50a96039402c832703d6367c4cb8a331536244a0f5c99303d628a265fd2df1be932ee15193fa993b005c82d4c898b0e2902637c03509624442628c355042530e642a8c38989b0f6c8fc4c39a23628f44c389b520e2276a618c4f90802445a582c3d716092fee1ec81011e752f661ea87b295e341345784b3b8b564644a0a8abc9563130c3174999938e3acc4cc48c7945e193451447658c5e2882116c08513b216cc11680850e5e00545ec8765006a16fc8c885bb1b0a397c290876104b609941318a6925c51d965ec88c7045a1cbc59d85bf232236145588e5f006e12c43b2800f0dc2370c03c9011253d2f665ec88c724d92ac60428015007208b43978b3b0f7e0a242df85bb1b0a2ac25f1c5b12322132438082a50ec12f661168b3b157e276a463c22d16761cbc4638a970f7d2f5e0de8e4c97a7165c46385bd1e892eee32e87e8918f1ce42588aa5118d2ea683e8b910d0d2e6e32a8d92971f071c5be4b3b845a186c303872f010a00542df91910b7616a46c285210d3f1b8412d8760899f0cfc18f422d8b6608b404289d8845b2cec1168087171e2e6a116c22d17360afc3b985bb209a464459d8085002a1d5c26790671c421a7c2a392d105ea06dc1ab4b9b8b7a4ecc04285bb23222cec00a87571cd22e6c267ce47246e133c007865f084e1fa25cdca3d16bf3be43bd475787aa2d7a116c757167608b40438b8f9cd22f4c5b54b79854a06dc10d4b6ba3220d843cb903b037a198432f839325c51d5e2de93b3045b16ec8c885bf010a08b42a285490eae0afc826912115164b4417a83d907aa487c0db816f003a50823abc22d010a16f42dd9191167600543ab83d5046a391c21381b3001e133e08184cf26f616c4278876104b609947e44757810a005459d8c5116be08d472384270366003a116c0850b7a16ec8c885bf002a08b41ea8b6b209a2de472387570d1d2de6975877b250e0c9c81a4b6b810a005411a8e470fd21a3c32f864304ba3f248124235947a091a116c085002a2cec6288b5f046a0afc8269121071201fc114825d04b608b400d9069193d2d7e16291d51e761cdc39a903e846b28f43bd87bf0e3a08d43f4923721c108d64918a87123a2cc49d58235140e27a466b8a24836719840d9868896bb1cdc1eb87be96ab0f5c3dd4b3b810a276404280150c0e186c2dd8521232216fc2de8a790e6e0a843b08845261d2c2e152821b04d61d82578c2cb007208cc54b838892ff28a44cc8f7b12fd2b4e07f9116957b0f5c985800e956314843b04a9b945a289c3748a32920f215c48389b4952b45bc25b911700524432545c2bf25a20e9c12e838e810b1f1c04247b3858a4a52164c61b0c3a1ecc01c81d906460c741648da28abb16242ae48c78c361ce425888c70b62198c94d4a77825205ba50cc64b0556309c0d18a18949719748ab4a4180e6152a4f6c07f069a4b3c2c4834d148203343c649b38b0a2d52445cfd700710f7e50983df0dc119f61358a94810b37a4042872f0f722ee430e90771a2a02145dc8607236e1cbc3dc907713da0a3c144888b24b90f7e509867d0dc9021683b8084872f16247b640859bd226cc1ef858919e616f40429185072d26ce59d8e1687bf02141ef87b5a3ee2a2a1efcde9010a27b44d987ed15160f7c3da81510b6233b488b49b3810a27b44d986a10f120d4454583df0f6a30e24d9c08513da1c742de91b71c72276c4d9836093db2a7c3dc861d07bd02162d991b7196a1cdc872928d051222dc54f85df010910364a889cf139625b4468899e810b16f435786a113b609c42dd8521189a) (q (ReplayFast.packedGroup 6 0x276c3c986e70ec20acc6fd896d274e06ec79b868f042a409c23f805120fa1ebc2cd80a515c5120e0198819001d08d611583d70e6e34f44e7422b93b20144039822b010e08d44e685230e6e410c4da8777123a2bfc1748c5d08e71bec32e908885d3275c877899e85932f3c5e8424b937e287487789a8846b01cc11580d3019a1cdc82189db0a461ddc48e89d5136a08b64cf82b31ef904960928776845701cc5ae42058dde4662093caab037200b2092c91d12362cc41b088c70409034e03980d2820b0acc4be40898eee022448d40d38e6e00543e180d3051239843af40d38e6e1f0c3de407380e629e2042c91d123624945ac8aff1762236c6868c531d2e38f4317863109c20492039c0510c2e01cc2cb82710bbe0fdc06980cd0eee276c4e989cf123a246c4928b59020a2bfc5d888db1a1a11240428c5281a7034c039411d864e47cc6f240d38e76092a042ce3d024a18c2039c05100aa185c4e7861700a202141fb85df01a601cc4e68777123a246c4928b59020a2ec446d8e3d13ae112457f852304e2194c45589d3023a18c46868c53024b04cc0608cc6823b011c154808b04e2271c10282b907b63d4418f8093067e258a039c05101a6185c04283f700e6005439b89cd0a4603d46f9877b064e28f454d82c9186903d648e891b166203d44e18995197228ba07ac653274e2662069c61700a202141fb87370f862e2461a8a3d0ef6275c028808517122734291891b0ca6022693389b4810b276430b89cf010a01cc00a80d3261e022430e861b204e2c9c81d8af11e31034e0398617002a18740698df30ef60c9c51e8b4515360b22069c0510bbe2734039845d04e2247448d892515fe2ec446d8e971c7a274c62e862f0c622ac4270850d02662962039c617139e01442ef861700e60fdc4e685230eee246c5d8923e80e7276430b89cf019a03d415f83d706b601445c482d10c2e005430e85df0a460474039877b064e034c2d5839081a70f5c146828521b24a1c57980d280e7148c48e891b124a2d6457f8b311762236c039933318ba34343cb87931562466208ec777123a246c5988bb127ee4ccc60191f081eb185c02880f507ee4ecc00a87370c361f0c45b82891fe503d64ec8617139e03d430b8737024a37cc3bd811d14790496092822b00a202144e68015123a246c5d88126845703d481341278c2e177c2918bcf266504964ec8051010a177c30b8737046a33ec08e8df3123a246c5988bb127ee47c458d8a8f25fd047616281d92349041648d8bb11d2e273a044c73707ae040c0448b51050a413428d90370ec103d602883d702060b347f9883a81a700742c9906102de0474092812723b6034c1c5408587ae0212069c0531b41033602889cc810b29c42d58a9880e727d44f286c1140501462d9919100a21cbc2df8d851cbe476406985bb00e6041400780f5058601e402b81550f7d01ce8c880510e5e16fc6c28e5f23b203340698085045a16f45e98105001e27643df814b07ba444c03981c393b64edc94340738b0e01cc239410580a202141168015019a1cbc8c885bf1b0a00e428a84b10d3d03360698085045a005402885bb0e5e16f40198597208616fc8c88d8502de03348ec817704560a8457486490ee219742d68761001e1efc1df82e9020a01e402b80bb1222463c20489db064e27643bc891d16c62cc44ea8673032e31b49634105876e09bc0cb810503850ba62b685610aca11ac8a84105820a161c03990f711f2022c19382e90ef2265c4e2893914650ba688d891d12362cc452f830f1362260c65c899c820b276405d928700ae247402c8c3881a7187430d803900a246442d48176819b36149a9405180a20334042822d002a46442dd80d3085a107c2a49317020a0af4661867d18260ba468087350cce45bc8a3910885d308b482187bf0ec23dac28a8038820b08b406980850b7a10b466a80cd00a246442dd822d01a6107c2a49317010a16f42a28015020a340439b87350b6245bc60c8915064e276c6f68b6a820b033402891910b7608b4069841f0a924c5c66080cd00a246442dd822d01a6107c2a49317010a00540828f6b0f7d041620f8a95222e15248c885bf02de339401c90130cfa0a8423f876081a746442df8051010a005406988451675034e174822d00a224448c880cd010a00543ab8cc301a61cdc39a803907ba1eec3a68105090641ea082c4870916151c00c81b72605034e11690430f7e0f7401c8cfb0b7e345c28a891123224444082800f1862034c0d8848b0a8e4c0c00c4757810a16f4116805112223352174c22d00a224442dd9191019a021400a85bd057e41343ab8bfb160a00e439a82bf209a2c1401c851505d24b4433e82630ec10ba62a3849100320a943b086e70cee4a22028c22d00a210b4174405180a20334042822d002a16fc8c882e9108a06cc3f4868f0cbe098c00787650e6a14543b0476595a600e2241c56d16050ba604285bd2635076e61885b081c30f643df40d38a2a034a028c0850b7a03341168015006e00cc39b85bf2322038482181db0016014488b927905d23354422868f032e06e470489db274e241c49942e982de161c48941db81c216ec2df8033006e03340428015222212dc2028a6d010a08b400a87370066033407091110b7e041461890430b7a076c66a85871e2d076e65f89d881c3) (ReplayFast.packedGroup 6 0xc3c045808d155a159c3eb84ff07d211523dac2ab133d0e664ee8dbb1282215c4ed911b130e0b741cc89b48f5f218c93747538ade1d4a3b2d34d00591d6e2e78efc8eb3238c7e147578ade1d5a3a9c74b0ea61d5e7878aac8ea71d4c01a8157172247023a9c0b50016173c219474d8d5e1f3470b474b8a9647d4026800b0e832ab49c985668e0b1624520469f8e16307233ec1bd0059110e21f844314a111e623c801c8ce71e8c1d68c1c8cb33dc432c86f68cb73ca415786f70c57196c45541fb857a0d1c03f858921961e340fd820b063a039c10487528c4b055c30e44078ee2101a30ec62500a218aa30dc4db0ba9185e29285231401075600681ad19de075401c861708a243f230bc00f017a181e0d681d7042d16b6040834d0b123a9a2d5c7cf0f46157e2e583b28a1b14dc02a44cf8a563ea2256c65d0e0a1a340de81b51a1e4592253c0170d562f3221cc13502660c3a0d2c05113b9015e4ff8db314550146028805500ad04964cf89d512a20acc0664057824a0694980805685931c0448b875e846b06f4344412593b2069483b81a5024a015c30382c91afa08d401c42c993ae0b244e7433b90aa247460442c9859204940d2833a87ef06e4555433b80a21ed44e68523136a267c15990168593069416481a5024a3ec401c42c980ae005428b87351295081637786f10ff507d61ea87ba838725b419d8950824b015c30381a5038607d409289d883eb4be46be412583ea014409241f580ae181c0d28b54838700dc4799042834b1f2c02b4125939e27344cf852313ae1ddc48e810d921e0acc4da41038e6e30d2070c6a30a41015e028805500ad034e98291d0819b273c4eb8a7d0c9a3cfa02bc05713b101ce080911680af015c03980cd01c2040c4f58d3d021a04940698ae31bc2336a07cc7110ec1034e03989eb010e00d4069805108a213e422984f3222216c48b788dd094e2f9407c88450ec21a3c153820103ea0c82092c10300e6015c06689eb1a7a0384267930e821b01cc02b80cd021a040e066810318b6015c08180e1019a049439a8d3c824b01cc21c9237095a0492081c0cd00ae069439c84b1167a3f5c55280fb02060e140078d8514d10696070930e824b034c0398051001e129c11e91ad0e963f22086c9eb127634f2070c0cd00e62a42066c0d300e600e407080cd07ba4f7a066c0e1019a197403980d300ae00e4092889d27be47a40aa8ae308aa482407f81c2819b038403980d300ae00e4092889d27be47a40aa8ae30876115407f928712462a1c066871d05d5033609280d30072038444e89b500ae01cc069803901c204949ef8155113a47a4571845501fe01449438151123a2cc42d884ab0bba04b408680cd094e06940ba8b3113b627543c9927b0c9622ac37a86f3184906960a8815523fa47a48af86df245a1b9c3ac4125824a038207fc0a91f15038603980d300ae00e410282351a7a1eec043874101c202cc5718565034a2ea4227846d222e237434780ff11220c920d2c05700e6034c01c80e101662b8c21d82351a7a1c7416440e180ae01cc0698039046a34f43dd874d0e82081404380e100a227341fb90e3163a158468080a9152a166c94384050916247400c8b3110aa4c3c3478f37032e4e9c0d243f780e6015c0698039046a03843dd8d3d040a1d04043871d08760b241fb844f152a445c2b280ff0af6003c943862727610fde21d8ba9059338e4668423582aa05440ed8ae2840b034c039805125160814070c0731fb9015e02880e107ee038402b8073046a0b247eb84cf89621ce40288c6f0b62129c07c8d8522c10b2602b84cf0cba014411a80e100e6273c4e680870592276a267c07301a6015c26791f727bd133e02880e10913273c4e68523133e27544da82b31bed08d602b812580e62afa070c05700e6038425891590b621dc40818aa081c32a5c070807300ae157c069888a81c3038402b40f584621b82070c0d300e6038439c8a970072083c0808d511876003c3cf848901b1038603980d301c21efc3db8039096216c43ce8ec080af27644e780570eed01c6038917280af0334291850d046a01cc04384cf024a247407a85ab00a22cc41b082bd15fe034c0398c530f2e1e4c39a805907261b9c5e787bf22e60bd48138319094e015c15380f90ec2144c2ee45ab96620d840698073179e197c3309351222d143626789da846b049402884cf01a601cc8ea8735040b00e43ad8101001a445a092c051099e005410289d7139e2734291812513b6194c4cf89b5046a0acc3738b0126c232149f88409094706ec3474205939e267c02884cf002a0334987835b01a601cc4ed89d70ca608141938a3d237233bc15f875b00722b2c251850c840b1dec580891d05562bfc59887970f263e3410244cf899e034c0398fdd0b2f2a448fb450d8ee625842d844e184ba08f2267c9d913ae273c95e80cd099e194c5c4911b1895133e5c48a3c89930af405384ce890f105c5ea448393ea295450d40d380a20154069423594c6276a069c0d313b108ae5438b7c81a71ddc48d8a5f123a2cc4039823501a6121c39d90430456273c69e83bf010e0a240198037136a276c3c986e715d24b343b0848309922f8404580a5237249ec74644878eee01cc39b9043133e08d403980870e6e08ac06989cf1a7a0a2401b83bf136a24745988293261e))) (q (ReplayFast.packedGroup 6 0x2c9e3518b2698f30a0c67e4c758cae22ac0be869a94db29b44aa468386921a0a30dc61b0f4516ae77d90370b5531be88190ff1a1531b603d8ea698d329ec4ba4aa9801a19845544c5ba072168262ac6a918a9314672a87a28b9b19840df455f8abe1f142e64ab980f60cfc17a44ad938a1c0c56a8ab9025e12b22e6c5cd0f45312e03a800e98771c6411a46138c22184a61cc5030c3930c63508468984b17ac04590d69833197437d8e4e8c27184c01c418d831a117c0c890449253161452542cd8cba2a4c5d28e67059a24a2606c6ad0f192a3e01a8a8e976f0ca41558c99176e29ea53cc2bf071d0bc61598c7884d70f4c4da41818dbe13f4371411f823e0afc01b823708be0e241e882971e42060417c82f515261dcc17881c104d6198c2b7802b1bb6015425a42f1806e0afc54987730ace0704135866305e200ac25a8dda83030afc22f804f1b4a060208fc2bf14f20bcc17a83cf07120e3c0a8811f007129e615f834118320f3c11c82f90ee6198c00792ef009e0e2c606803902b229e45904c0d806a30341f34c1987120e3c53381511e4200e4606c61f22061e0c2b2411f809e047c22d81070ade18541dc916c941f01544fa8a0f0a4a3ada49ec5530aae178449e42efa09a0bbc3f14bfb87a23ee25f2c589069a01fc0714be3806a4bb25e7cd3900350c1e47188b310620c1c55b488f80aa174c3e6888e94cf0e3c1c4815107cd223e4e680550ba6034c5e788b9111e299c53ac9cf130e267c53a895094cf015480285d2917327347b7888f130e27444cf89510556149478088af117231dc42e8a6707261e8c37e870d1c712f565b18aff24612f3e2ef80550ba62f3c3db87bb052e0f64548803897a714944e84bd1981a25425e7c9dd00aa396a5e6c2ab0f011b064c486c113192ea62f28cac974f16fc02a4b8997021e4a068c2bd06823fec019815503ba3c9a026ccef057a4ad47fd80d1009a4bbc8409027084e1a2a5c2c5251f1e14ec772806500ba3f025b5c23921452d7639583c70f552d5678487928cab195473c4b3d8d121a1c0de8b4084d709ac0e04b3b8f2628da590c1591a0d015e02b9234960b3bcc2b44b018c2e1e946ef89d51a2237fc6dd4af392ae25cc4f089f11d6e28120f5c1eb18a12bc64dd82b313492ba619f8e6295c72c8430685c901663f3a569c7cb0c1a1ef24c1c58d002e260a55fd01f17212a267ef8acf1fd1029622780a48d3f33a4544869e957b277429fc05113a10fae3ed8e9b07d614fa253c349094d05c600b8e7d015631f40a6817095631afc2d04aa58b660152141c7a905061eb2550c0390c2244022e6c5cd16712a664e7896d05a227544e681a3170929be3708a6f0ec6101428b84b4952b3d8c418493b92761ee428187ba951f00dc1f34a798aca15e483e4a6d882e254a531c34105e9034e3e680d294ab197c3b940d394aa034c52cc5bd00a929561d587a309b6271415f80091482360c0168f39009e45da520c027025a401a069c3ab0f46136c4e282bf2016098466f802d01a604b40c2900693d70afc1d591af1a85271615f83ab0f462b5459c871902464c140da918693331bbc3c943a585be0b6c08c82570749265e558853a904f0044170469f8662209a275cb8b0e5213ac34e42758eda1da464687a71bf504de48d8a5f039a0cc44918a870d321dac188830d027e195434e8b8317621fac09b8095012e3d443eb8eef04e919ce34f86729307147c358848e92ff177c66649639fd217d4718496185563d22477c1cd06520aac04a88ef18f642ca481c6af0f19204e2b085670c321854790803917d6117a3f1c4d70a9507565ac9286814b15ec00b8349015202940ea800e8d930af48c140e78ade0d342d6807f01c63dcc073465b89ae0be498285490ba905b6323812902d9126e24d87210d9101ae81b812f0cc601aa32cd037025e198c346806b89ae0ff4634802c807f109c81b868c80072cc457f85250f2e1e4c29d82570232131c3fb87e3004a204c4438903007e000c03582d50cb61964455400380060104849403f95fe149429d84c71152105c20586f70cb601ac020803f11561afc8f1465b95fe14ec2638ea90cb61f5a4a5c54b085e176248bd06d174d245626b85d892273cd47a34907804e176247cc8ff009a2322241c9f5090614ea31fc2bf0f9a0eac3d18b61260a048c31f47f1940a26944f08e870fe123ce74e80510c2d03364a880cd13a9231e1c7838902a23eca445c3bf0712227230bc88b0c2e27c244ed2691369224628e828a9117185c696485ba4d2377241dc037054d20663578afc8f9f433c4da47af9e76441c1c5466d8f261e5c2608113233109e605885df155a022c13c93a6861f26a42f289a684f31ebc49940838ade020c2a584d70866002c1fd8dd9016a055c2b040838ade09e42ef91c1155a01348fa808307f600a421942798e9a276c18788571266216c46d885314be2bb442a89dd0ade1e341938987133e09e44cf83cb13aa3cb44cf89cb13a60aac7d18399a0521e5a187c74d0ade1e341938059073220ac4ee898713b625444cf89d513a60aac7fe82df05ba35cc129830f11b2235c46a8b3115da1e4c3d687a927b21bcc33683bf0e3a1fec41887cf110227423e7ca93167a2f8c8938301001d0c3e4e58e6b0c621fdc0af830f079640a2187c56f0f1a0c9c3d6894110c6) (q (ReplayFast.packedGroup 6 0x26d46628950849f04e410e846101a6119429b80cd0d5a1f341278b708273087423080d30f9a325409c8465933e27744e789b50566192c2fa91ce82731f3410e8c95017e11842a78a5905fa388c6ef89dd0272273a230c20113a9093e8d08594843b08044ea80cd0d5e25b42a785370f9a093c2308b7504391186127854f14b2033435782010f9a119423089dc88cb28445008975131e105c75b81a312b22b7c71188df1bbe301a230c0cd0a9e296435686af040211848188ddf13aa105c29d88af116a2ec453f86c118e231ac4c64139882e14ec457887f1e222ec457684411fd23b2c09c8c7888c303342a786af0402273c2fa821f93aa079e60288c1150e225445e8b63088a105c3258def16fa119455b81e7043d093e06686af04021e444ea896d133e261c20b81cd0652118442d824e8a9f29645e989cd0a9e1d9c2b787cd040203343568e2516e21d2c2f6878b062f1d5c18b8bef0ee62fcc833476fa362281a3b3ca591c7e273a2a7ca59019a1ab4357801d04021d9c2c4875b139e2d9c2958395142225d44c789a70a9e0ca450c475b8b12033410087cd192a1e2c1ca85df155a1584067875b0a951d9e3e680cd0d5a08043578a590e8a273c8da87528e8b1db43b4852b13c625d44ac88d1134d1d0e4d2852b134d1c5699889fe8d8325bc6028972872b08044ea80cd0d5e1ab41ca82e513961e44360898712da267c0e6832910b626d412785ed24fd1b064c380cd0d5e1ab44e5846190ca2a1c3f5886116c6192c4b6899f039a309c0d1832903de118456f4395819a1ab44e5820113aa273c4cf80cd0d5e296436085ed0e2a11143258c2712ea259c29583948e2b38fc543864b223620a2360c0cd14b21ab435782010c2e1b044f889f713be25c44d19371039a1114115c22b11811b0606686ad139608044ea8715019a1ab41ad8a590c2e1abc3c88417241e22bc5d893db180a1b0412789728e2b296406686ad0402272c30b89d5223637bc4e747138c9610322f6c7cd235114d6579898c88f700d4019873c861f3ddc092810323ed087e4b582ad12cd08764a889871d6e2732092cff30c263f7206dc1251369033623d87150dfa08043e68be719be03343a280db05ca1ee43db827705121874153888f20ae24ea06dc47b0e2a337c53882010dfa2f9c3e6821d01b6223c82b830f0a6908763e6830f08f61c5466f8a7111721f343c3857d061e1e2410e8350819b11ec38a8cdf14e2080437e8be70f9a1e24187821f111e0d1406688b90a6b261c58089dc819b11ec37e871519be08045f3821f111e0c3c3e68789068a446c80283270f4a0b944798e39115620cc45e8b0d1e9a05ec2ef87bb077e033213bc7b902b21eda10fc30f0f9a1e24100847b0dfa1c545f380db05ca14d410f926b04ee11de01c861d0e6e2a7a13bc71519be1e9437e8e39064e2d840918a71206e1b9c1a88b7b07ba3f743dc85df0e3a1d0c13b84770bda26e213bc99304ee27022f6c477130a25ac4de894f19322c247804477803223cc4e78277132a263c7088ccd11be10ec3ec8dae84ef0ab454c421f8f9a036c29a82e5061e1e1c3c4847b0e2a337c10086fd17ce40dc5b086e70b2a0d1c45b87370072087c4d589a3134a43044d0421f85ca080466f92fd14e21f341558277043e27dc5db8970843f1e944798e39043e1eec1ec847726c234ac70d421f8bbe056410f84768a6b365c54844779c7222ac40588bd15ca1fc213bccdf077e1ee438e88ce843f048c80d838b032208f206dc47b0dfa080471c830f0f9a1e1c38a8cdf14e22f9c373821d043e323c2be8ddf01b64bf44e6827705564214a054277a70e26a210fc7cd0f0e1e242c88350843b11ec37e82011c720c3c3e687870f120c9c38a8cdf16c2048c5388be7206e1b9c705821d0af2261c10f89d50c2e25b46ef8c9911be2aec5d8887f18ee3f4415782b1139e154c2aa8f51211e04e42d18958843f266c4c08a2b172a14d210ec21d0eda087c4ea421d88ee17b4162838b071e0efc10e89d504ee26444bb89e5141e256a13bc7130bca09da389c9e310be27ca13bc71304ee27e2389c85f13951b164a8896d1d6e272a2f6c6c5033226dc42f89b8897305643dc40ad815a003a10fc96d043e12e44c3421f8ed2193410f89f88973068c33888e910ba48ba10fc21f132a263c5408988843f087c4bd89490c9a1e0210fc1a3043e25644af8a8112a5036e51589ff01b628c2187c7cd0f0e1e24193847b0e2a337c53882010dfa2f9c81b8b610e260d040698675178a0c3c3d282e5127623cc52084b905820b0c0078e3905521dbc4198869161a20d44e989cf0bda483c49e84090876101a187ce3918e615e4241830f05524c140cb8e39139a27546958cf889072f4c4e6430f9c722274419876f161a21a424189dd0ece1794634830e8ecf38e43b34c739bbe185c52082a90ecd29069829239148109de38f87b104ee420a3b3c83112824df2320c34b05e9172e7038a1088f71f343d1812f0f0e11ec01682650ece190467a85850136314223dc7cd025e00ac2e585cf09a60a2c4478675076908063e686a10e1a11ec3c487a3025e099401684d709a6346c100828a913f26e44f889a31a6631ca23dc70d0d421f343b387870f4619049c2812f19ea00b423d82691a35139e14a82870ebd12fe27382231096227c01885fb097d) (ReplayFast.packedGroup 6 0x2b024c2d2a90ead26066248941117e320c2ac8bbf16b525fe364917319de25e632f92aa92eb1d5c2a548bb8bc222ec7f748d391a639ca4b8c345120509e62b781e3103204e413c4691a0ea1a424adc5890f19254e4f68054929323745d240cb833a032c794493d8d6234a2498d0d51dc60764779492980ca2ffa48cc77b123a2cc48dd8b1491df3ac49e948e58be2328a468d379166d233e2f8907e80072bfc0018f8e82e30d0c2bd817081971da43b680ca91931f1445cc7d921fe184c3dd485b8ada455a398c7c10f71189e46e89308c430bf442d45d7a0463da224dc6530935047608e8a3c842703f4398410b857a2ae2083c2c517f503de15e8ae8801f03dc00740fd81fa003a037c06f001d014e029800e809f013c007403b8076003a005c00b021502e60058106816f002c05c40098012041a05ac009016901d600480b680e301c4310861f16e6084a038c07100ea084e2eb9027198501d61ee8b7280e301c485d82bd006e01d422891e70426239203ac03700e242ec15e921300e9084e0dd81dc80eb01c401b8035038e42ec15e831f23ae15942b483d508763fec3f682bd03760bcc1c990bb001e45cc03a805900a2166c2af846f077610c4564864914b628544fd8a3317021e5a038c2bd15d202ac86a83dd07b6475c31381dd00e2003a108c1af0422084c355801a916b005c522488f8bee026471e483f92a2133c4e748398d5224a241ac0591f1d03fe07f8038906714944e6482d9a4e1582414c6a71251202e83180b880fb01f42c480de8fe34dcc2aa8c05012a254a3ecd0ff07ba2a823e6c95112da0cbc4cf47678f921eec3dc873b0c250c4e4e7895112da267c18989ca8eb733645ed47539fd2273a382d047174918062918b4c80f304b466f85bd00f209744f5426784ce00b2198c7710642063c7fd408592360214576828285871df409bc3311246246c09b8a8714be2ec48b88c2701321da43b586011d6a35e440340e7811642ca05ec07f069a162400e85ad19622f940a4870501ce02f45b382c3085e3d645e482f681cf039c64a470597ca0d342c48cb102921c1471080bc8ea301fc21a47398556192c1948e1c89d70734420886111da24fc0f68fa31fa213ac7664479990e29ea0b7c0ab068e0b14521816f08f23a92322d1a71ce505be18f80e501c6082403e816e81cf0d342be80e70c8a32c238cc6a10f191c5603f8f668d831614606463f8ade20622f6cc49187a177c2cbc43b2381153e2b78902827304e44cf45358aca1c1c06f44c9871e117c11e446599be1c648174461852607821cac6a119e50cd630687b6862f25444c3833512d90bc63c38fa70f150b9630f9144843f2f444e6421d939a25444c3891913a1080639c883883cf00340058d390af2113c1a285610ace055c6a24139966a261a092c6a9249a49141a58bce81a701544e840cd81a604e43e68125019a2dc42b789cc819b079c3e680d3024a2dd409c80cd0d5a08044e6856f0f160c5c3a541e7827217b44e6412581a604e42a78a59019a1ab435782010f9a0494818863f0bda27d44c589f713be27cc4b889f10bc23fbc0d1864b088a333445e871d16c620b4628802b099a134c3b182a7050a32d43709326824b26d409c89cd0402153c230821d139e1f3406981e70206049410f84771522177c602883513aa192c4c382ad1065087e222827707ba1c743978fdd1c7225fa092cf7723ee04920f3c0cd0d5e08742e3819881a7087c0f380d3139d093e4ba85f51301034e52c89d1043e033435782010d5a007406981e716ce0e542f085c713a5087e09c89cc83cf1d6c069c1e70f9a46d4069421d8f9a46d2069c1e701a604e42a780cd0d5a1abc10089f713be25c44d1895513723634325832f0566234417889f105ca1c520f3c1390a9e033435686af03ce08742f689df12e2268c4aa898b28023634325833500220aac41f421da236079c09c854f019a1ab4357864b043e277c4b88955131650046c683350439087e06686ad04021d4c0f3864b22361abc206421d802220fa0f3c139019a1ab43578201132625e44f389f7135625743a988ef140904e629b854f04021f3409c82e508c208740f3893b09924684360847713aa09dc20b871d08c9079e09c80cd0f9a040c2cb81390f9a040c10e81e708c20b9429b854f019a1ab435782010bbe184c2ca8b71043e14d210ec1e708c204e417285370a9e033435686af04021f34818863f0b2a1b0429a878b06a207d41ea85df0f721c7466741e782720b9406686af04021f340f390310c7e08741ca85df1fa62a441ec847683cf118409c82e50a6e153c06686af04021f3412784c91c461b040f389ce8d83296410087cd0c9238e437e872f1cb9079e08184450d821c743db85df19fe079c4c982ad13811b0666785df0b2f165c7e944c985ca153c10083952236177c54f8bb90e3a38e468189ce849f118409c82e50a6e153c10087cd08c6093c49d847704ee1c743978e3913aa105c232c53b26c22bc44578abb19ad118606686ad1395093e3e6900d069a118c1728a59019a1abc15e81030f420a9c62884d30ec61cd423b8751099108760fa8347058a0f5418f8157239904e606686ad139629644e88537043a033435782010272093c2308341057a43448759239119111864ee81390f9a0874230841701a60334357896d133e)))) (q (q (ReplayFast.packedGroup 6 0xaac0d489d90cc2197c324854b1242016402f92ef009e04e40f582610d1e1aa43539217081909863b886e7206e136c59c802d13b609841c787ce83d706a44ec865f0cc2152c02f8139009e24844c3865d0ee2065c33d878d06a206e466f89db077a24e426489b48353267c3ba82dd130e0aac51d86610cbe19240d486210a96248402c805f25de254490b87c9038e07344b681eb032e0cec16f41eb8d5607ac34784db04cd18864cf877505ba28ec4c386610cbe10b433f8679242e022c8b1895106aa006c6048dcb1236307c4b642dd8ee2196c38b82f70a960c9c33f873105f106a64e7865d13ae19244cf898714760aac0d4842d139611143be8923150e30f44ee80510c4106a64cf8987055628ec330865f0cba1dc432486690a96248402c805f009e25443e481cf039a1df448e891b10aa297c16f82dd14fa0e4c12983bf03520e2c41b8c2925591f264cf89870556254409c87c9139e02547cb47c98272119c21d890c85ef00fc0de8f1b0a960bd42139022807f0bdc01f82fa8f7b17842f58abc8c433dfc4e8402380aa1614011899f0aa31ab45c9402380aa161402889dd05fa008c4a08863190615444e789ed13661f344b681cd0c4226d4356878d05de204c21d8b5b13ae292c08f402380a2277401180548aa301444ee805510c622fc3e485b313a617ac3de891112a2374463189b305fa25b43e681cd0aa11f2645f88e305fa01444ee8055081215242d985bd13a6276c2f587bd085a107c4ea9023004624fc598879707260be40cb8ade8f7b272c128895312a1008e7748dbb0f5a0efc2dd80228e870af453146c7825e40dc363868d0e862d02363c03f05ee0c9c4ed86c70e631cc44ec476787262cda363c65d13ae192401f82f70d8e0d2c1a68341133e1ef482689b5056610342b7854b0cf21d9c67989dc8f7b40dc01584d71e361e1434747678682267c1a5896d0726495c6744743825e40dc59e87430d4227623a1c1bd007e0bdc193873187264bda01fc771007e408a32dccdf0762196a38bc66112f1196e2e88cdf167206f432d82f90ee2408c389c4270d19196e66f81bd0ba22ce42a4871288cb119415f8cdf0b7a1e740de865b05f21c4e3468d6712f118e62f08e2b1fb516ae015871721e9143e3098bb483ab07544a044e58cbe4aa2233d0a921a64cba231c5752252159c307820d9b124d1c219854a8357413408f40db84c20e3200fc01f1316036c00f87c9041a118c3dd82970e6a1d240d5803888c7036c39b861281b71f2419a80da87b74d1c22a40db93aa18e43e4801f07b62dc406d89b100a22694231894d0ece26843c5834b12d200443a18a7f136a18b43db864b088a177c67f8553199a0aec15c88bd11822d8c44a8c2d1856119c3ed84e5114a143a06dc0510f92007c1ed8b710c72118c3a1878b069629fc39885ab077e036a31cc76707b61f2400f878b06962dc42318a7f13aa26d4159871287b7261c00f820d0d5e27543b387c9003e1e2c19383db0c7229fc1a887bd00a21f2453f89d1003e1e2c292852b139e183458f8561203e033c5c8854b13991ef632580cd13b626d463b8853121625b23b3c01f0d5a08321edc6390f92007c0288767041a388c3fa83db0f7a177c30686ad139e27442958e3923451fd63098a3d07ba00e428b816c8c731f2453f911b0f92162e3db8c350c25036e3e680da803f15d44e78639003e0f6c1ee8b02803f267c2c589cb088a15d43d2858111e6163c00f8c1b12a1007e31c801f0aea16043d288f30b1e0efc2c587c9118a21a44a88d8f062631544c3401f93aa15d458489b50f4a1604479858b0b1e0144316864b003e2bfc3fa88931346105c90748938c5a15d42c0858f0b162c244da801f0c961e9447982b3161a2c544be47f5a6d2268200fc0cd0f4a23cc0288893117a23b43f885df1772257c4e587f10c9611142ab828115a2050440382e10fea007c4d18a431361007e22282b3003e306c0094b159772177c3f84b0d917a2c244da87a50aea16044799368961318e41ec83d7160700e43e4861322892c061cd879892bf27a44af8cd3135918e63e486390f75290e20b86e9241e2c246d74a1b9c724cb44f38a2b1486286a3c7c7d30b021e3a579c16f133d290638f891682df16241a38e250f1a354c3e387d31c721abc00e8a4113962bcc4eb89d313ba1c7c0038917136a05bc4e74af38b1244944c891351336245c0b7898c95e314ac2fb80930aa903fe69391fb01fd181e1a4871481c7005c303851f0b1a1c9c24883fb263e23c40714aef8c1e2c0a574c4d720cd0a0634d82810d2d2b9619f8f5895931f1c9f282e51a112b062b7834706821d2a041c6af0c7e078c041481f8556068c39c84ea860b017c0714133860a22aa023c5e1123a246c4928b311762236c3cb8257115214ac2aa8ceb0c6222ac2d18133008e1fdc1b2881e95731bc46248e811e4a30f2550cb4710c92a6694d8aae95031f2c53fcd2f0c261eda439c39310e5296e0b480e48c570ad43154a458bfe4262521c9171409290603f85891c4a16b43e98f66947b184c3de4a3195de2c9250cca19029e002250cd38b029e02e2508cb8b0e523eda507c777166635ea4f9c577148527ae19682ab1f4527063948ae0937b0b4c3ca49a7827e1eb24c9c341057a0c74561815522991f660aa80748ecf1f643b3498b8d42) (q (ReplayFast.packedGroup 6 0x3ce45988bf01e50d3e1a7895a985715bc4954c29a2ce1eaa354c65d0d521bec343842726252f4e3308bd295cf230c57348b7851222da5a2c3d5196a2d140ab8c2782a63faa610c407208d1db601b80330c391ce63b68abb17621ce260fc32f14f5306e3e38c30863b16043e98b70858f0b1c18e41898312210a60cc8dd25523fea068d2ab01a24532606c42d091a1244279907b22ad301e2c4834d05ed2fee92484a097d73de43144ac197d6109c5604beb95822a344c24be580fe337c3cf8bce97b7187c8fd4bd38cbe23c419849078056241a348c6fb0d212f4615e8ae4979f0d249004bc986a22cb25e2d137155d2efe30e803925f21eea01fc07f069206ec01f483b851633d441d8520833f10bc0cf4207885a136c26982071da12eee922897f8d4a0cf44bf4ae38ad62b8a5dbc6a31da12c760ab8bea880b197c330931e841f0b145dd8038833f1c3c34740db833e0e7c804407380660404039800d041e036c15f85e902b216c4202877281b716f40198101041e2c740ed85b301b6276c1b0892d15da2cf402886d483b748a40ed91c0963b083c06d8073020200cc5db92290b62076c2028ce3163a02a466a420f80e6083c2598663232208c4947826d1ef12ede039800d020200cc5db82c517770f4c2f44bb780a216cc06d89d925262edc5af9240976f4fb44ec46d59dd2277206bc0d7019e152a109c101254101ce08082130b7a16cc823919100a22edc3ea807304622c7c13290370b621dcc36a80150ebd2ede08085bd232201448238f3b00e608c458f83930b660efc4ee83e313b61e5c4968aed144f2cf43d64213a08e056494a4073a08e00d4039815902020e449f182128fd328cc6108a2681b7036c5db87e914712ed66508a688fd3109c32f80db232200543f440db81b6464251cd2370e0a084a06dc10101b6109c82387051ed63cea06dd23702022ed479d8771057e1fa43548a390d1a09b406d4bb582b21a845da4bb782b246445dd8bb7020246440aa86811ed6109c37d904703662aba5ddc159232215245dbc015176b00d43f48bbb0cbe01ca566c65f0cc24c1a50ac23924e9280612e8a6911ba09a438a930709624cda4f1d13f155d263e37886ef0fed256650f8a09246617840288a149037246c5d88923150e1ce67e5855681e7236c07944cf93a2318c45f89d3099e0952337c4cf130d19b629580950cda3f6a195c32b0556250449f894510c62cc446d8f9f10f21e5c81483cb1af207444d745f98e722182267c2ab0a562b3426785f9117a192c59888a91669058e46c81628bf314ac70088ab10620f3445e88d7127e133c0b14259931a14ac4c7424f839a079430b85f9049e28044f0898d12ae17ec15580670022206c29e808d04b222ba336c8bf04a9093e2fa824f13c62ed44ac424d849a3b3212ac8cb126625042d185a11b5a19b20d3c417156e19bc12a81a6931326344c78b0713112ed622281cd012a0cbc60d8f55118a1dac7cc478f8d5e0d2c3c74b9594f625b2011cb3d0045203e7a0880e967b274c3de89ce8fb31a844228b3c863b0c843ec831c858711149f882c294af2b0c7938e230fb10f765618f2707ba01d21b9c3ab1e7a186a082c1051239092650c85668093472c016404590da0acc52b8dad078a37ac7c18fa309de39dc0188049008a212c4558d1906e609247614163850634340b1436b86d60dcc0898e568bfb408c2c3807f0bf92e063dc87b724fa349a5bac1031a4d2dce30f92508d171a2c34787710cc2197c4228c4b05f12d9e861869a968f48dc4c24b418fa6197437d8ff90eba145c78a86dc966b1e4c3cb85a10b46095c26081132041220e330865f11491ba61f688831136107437484a096671f845574b1f806600d438a8a668feb01543fa4b158ada10b4490450f8f962a0469787350a1d2c3619e86ab12fd29de86581b722d11f3e73f8ca7029a29da026c341009a2e4a381cc471c5e30ec381868720ea1f3c66f84ca9613097c60e45fd883e152a2fcc5fd0bf2280211ac65d0469112e5c181c916fa13b422544e389c618c248ac34f00fe3d644f6854b025e245221ec445012a0cac52f8bb12166306c21e82511e824c42581c71122d12ba69c58568957b4aa45574ab9921e275a53fc52b139d298e32e92e0830f29ec0e6818694a316044c54981888a26021f8c19718310fbe1f783f0949700ac01385da94870af486a8fcd1cc525f68c892951e763c845564979883e42a42a543f7a32216fc1fb495fa08e0e3a064c3b305e60be4193805901921dea16ac2d525c925768b18aae92731944488c2b918ed24362a5806b0865229602f854a8e630034332873091271bbc55c483784d23cba0bdc9cf1dfe05ea3facf030f51172e2e5895d13563efc50245198df619743fa442b8a3210ac248481388e2037a3fac6890d0e230c21584210e6103ce62e84090c5e03cc74b47cf8cba311c38190750d0e3c542158421006e404439847c9858a152c248882b0a2a1ebc0838d208eeb109c38242f780fe0bda106c56f2382159c0ab820c8e631b7c37184fd09691c5696583888cf700ac26d828a8cf30aac56640938126023c52846219d2e437445e45ad868e256a206d2ab05e90cee2b78ae90a950b7e1a685890b5a1c5216ec5752252159c307934684cf312c5574261873e39bc79941eb90561eba0d4c99f130e) (ReplayFast.packedGroup 6 0x15d44c540f1843a14344e8852508c2027c00f89dd1316163c12785f50fe222f445f8b3111522504078424f8d42027c3e98789064e262c2c7853708c2087428689d1062e007c4ee898d134a27844b98957055607341278b2907e21dba18bc09f003e277430284b8843b1a8410e8755013d087604f8c4305fa08743e9912e843b143418b898713a2149404f801f13ba08744a889cf0bea303c26788ae843b14dc3c8835b043912e64c38951139e31844cf4461853a027a0f0c1df03c2118414a8dd4813f1e4404f80510a6e174a23bc7c7127612e423b43f985662ae4420436990fe3c4210fc4e519c507d63e381f481df0b143d48ba5223d027e29b80d313a6277429285e5043e0d6c04f8aed10fe1eb43d482831aea16842d184e901de0da45278c7707f2195c3ed409f813e22bc4968797274e0e4c15e8518843f274c4ee85e50a4a027c17e89b5099e0b14457892d0f2e0e4c10f89870a330d04542421f93a6277449687930a6e1e5c12b88d5115e1794292809f1e02087c6bd83471aa6272c77280030c6224fc7ea8dfc899f2bb443f87ad099e1ea2275c5e515da21fc3d68283215e168c09d8bac899f0a0c2d085a3027613a45d642358f2e21cc2d14125919e200a04fc53701a6274c4ee8125127e2cc43c985e50a4a22a42d084c10f2e095c2d18113128a236c4a08c83013e19a411a83ed004a221c20e8b65187a2cd211ac125128222cc13e412593a627742f28525013e049429d84091ff23ba2092c9dd0bca149445788b310fe24cc078c7930f2e095c2d181130b4213043d687a9050604ec2748a6a813f027c4e989dd0a1a274429285e5024a26844d580f10c962fe445788b31a1a3aec37986f515da21fc3ee87ad0506168c09d8a4e824b274c4ee85e50a4a04944a0893f166222a43c983610f2e16842d184c10d6e044c12b90210ffe192c43a88311c060aac1d1412593a627742f285250f5a1ea46d683bf0e3a26d409288af116621fc49985a10b461e4c2678360824b27744e985e51b5a26d43d4871d0f5a0efc2928125046a232c49985a10b461e4c267c797092603a43738393196d08d64e989dd0bca1ea409286b71aee0a0c292823513ce3b94857853b149e102c44d88ad094216845aa884d0dee24dc12b8796846b35dc2f282830a4a192c8578234824b4cd462f8e3681e3268462f89aa818724fc598879712820d9454a409f93a6277429b805513a21794267809f018636dc9c489ce8187027c4e989dd0a6e01544e885e50a4a11744da80c3126624b449b8aed10fe236c3d487ad050627542d085a309d204ec3258a4f1062208402580f10042043c5b686328187027c092853700aa27442928797018627744ea81e3130e0d346a940c38a6e01544e889d313ba1e5c1c9809f06c2133c2f28a750186261c3d68f5f057e0efc445838b0462116c80342358142201a079c0670005027e26789d3024a1ab44ee853700aa27442f2809f0d72261c07980c31b761ea43d68ee9057e1c741df8ff90df6197411a8d1f1ba608dc15340f38a6e1ab44ee805513a2179427580f3139d13ae6dd8cdd1dd1027e35689dd0a6e01544e885e50b22027c4e780f30a31133e4e981250d5a277429b805513a21794267866909d64a742bc85198a323ba22bcc5e50a4a24fc59888a9133e261c33c8b3489d7267c2678c91024a0d444e986b913ba14dc02a89d10bca13ac4da8dbb113a0acc4a0895112da218c60f44eb8bca0d6c15f84eb127e2cc43c98797128222cc2928a150a76131c8cc44eb974a3ba2267c9d513a6049426789dd0a6e01544e885e50a4a192c27582d1133e25444b6825517ee22cc6fc853d014201943fd44eb8c9614dc02a89d10af2261a267c6ad13ba14dc02a89d1253a27543258525130e078c3cb89330f6a20c20f1c64b073e267c4b682ab0652068c45584ea824b0494267836d14e9049629b805513a2133c09289d50c96078c2bcc52512a22f344cf44cf8a6e01544c389d313ba27442f2836d0d662bf42bc8951133e19b44e7412599361ae44ee853712a2267c4c38055024a185c59e84cf139d1ae633489d313ba14dc04d89d10a4a17944a8821f133e019c45788b305562e24576887f12661e043d486b9166929d61688b3d14e907d65a281f4953303344ed40f3928203cc4a24a15927e22a44a088b30a7a04442d1499383ae28522ebcd8504624a6c37081071b890b1e4c985d684330b142b786ad172625c400c84850f923694562854925522a6210bc74b1b4a26120e2c3450a9a0b1c10c8217038a2b0c79383bf18492db65b68d488bf30aac2fc8a7a98e7003c5574c71a2e63fea636ca871d312efe00f8b45177d31ae0c181dc98d3197c18d4c558cbe0ff434342c18582423261dc771187531460908a189877197c94d8480986b200c4c74bbf8f761edc1ec8735177d0c0e7a588ed06062df2618cd5d1ea1114e2298d348e6310b44418b86845f173c66f85bd045e1cc2616c6b10a361242303c017069231b43034c27a3d61de2288c147029e0392182c0170686144401690f9083e08640eb88f10609086610b8263043114462148511092105366eb86250c3a053407240e38d62038a5a7c64b169d21661a087d3063a2f1c86842db83460aac19482db10b2215437a84ea890b16141628da50c4e2b142288485255218a401983d3184d))) (q (ReplayFast.packedGroup 6 0x30e1628073152646746d28ba70bae4642058c0a113ba001c4da896d00ea273416880c3018a275416d839f0161031635082cc818725b40e6832913ba02844eb8e8f19d2177c59e88f50aca21a407340b18652207a041c075139a1abc67980a1018627444b882d1010602c40d483f68107267c15589d3139601d44e686af069e25444ee82d102722754041864b167a273c48b8445087a1cac84d892d11aa0f347968398816301d44e6899f055602844e989cb0d5e0d3c4a889dd05a204e421380c5167a273c0588445087a35a4382909b125a23540e889d7079a1e5c23e9028818b109c357834f0036277413c8757208e1c141fb91911e4225f433f82a503b60a4c10a40c380ea273405086af19e625c44cf89dd069e25444e589d305a2179433780b10656273c77480830eea1d2a050c0c3003e277404f858114a21f4c82b829d13aa38a44b689cb0346004406280a113ae2b7438f88df15da2aec3d88cd7187a177c6b289ce814316043e9878b064e068c325829d14a2007c4ee82d10b6602844e889b51d560ab4485884111da214c0f789c11fa221ac63b81c91c3e2e72062c5810fa61e2c193905712da29444ea81a3053a007c4ee82d101a6031438f891313ae02849bc40d38fa6415c14e89cb12da160471480110f160c9c52889d50346192c00f89dd05a24f6437a80a1136a3aac1e383c9108223b40f989c11d9903163e99057053a272c4b685811c5200443c5832714a227540d1864b05fa007c4ee82d11932237c47388e9157623dc40e87ef10ba335c4e08b830d2e3f440f9890b00c6273c21d843f175a26d485e813f026a02844e880c513ae016c55190830fae125c12287f68187007c4ee809f0b02267c061896d065229444ea82db073e207a061c09f016b16047fa40a1858a16cc3e98e230b02338c2e285c922d2419c6c282310a9620ac1c8838f07a609948ce8a6e813f273403ac537013e007c4ee805513a2149403a898b0d4215d405090870fea1c745a08ee90bea3912050c0d3013e1f4c03a86a108d21e2429b84611552262c5e38675003e1dc432e865f014202d40618149023e0354557411f88b6003c422811f0cfa4b420a4c03907ce1cfc27b800f108a3652061c03308f6479428e8f23209a299c07e868b04ba461a05ac09f003e034c03a898b0aea1f4c35084690a6e01544e88525178e19d42308148814301d432e8771013e007c069898b0aea1f4c35084690a6e1184554805513a214945e38675243e02ec01981550bd2052203ac09f01a61f4c5e3846100ea02842ba8b7101e2030c05a80350c1e41f489440f18ace1594305907c8187034c04f801f0fa602842ba8b7100ea1dc429b8bc708c21e444ee8f2102f6030c01b803320fa36249a3856105f2199c2ef83930f2e24b4576937f0f5a08dc95b40c38aea1f4c061851701e105ee3e9867500aa292c0e040f1a0fa00e416e913e814301d43b8809f01a61f4c5e386750a6e02840bd834111f20cc2050c4610a6e01544e885250cca078a03ac075013e034c3e98bc70cea14dc050857501e2216415e834118d62b0c52b88f881e3027c00f80d30aea14dc02a89d10a4a1f4c5e3867508c227740f1824f0dce0c1c08f80f102932274189411f80562242078c2bf0cea14dc4ee904d14ce0f3c11892d1054e01643af8f8f0e3a22bc57687f4814301d423080d3013e1f4c33a8bc716e203c428e8517007204c40bd811f11c602840a481ab1c72275460589ca8293027c00f89dd0a6e034c02a89d10fa62dc4078851d00ea145c01c813102f6047c47180a10f262cc449688b30f160c9c5e3867508c226d444e89cb029214944d5894d12d224e424a8b8482930acc59140a181a6027c29b805513a214943e98bc70cea4f640d589b5014224fc11689d48143027c00f889d13ba2be49c8809f003e2774395811f100e14dc02a89d10a4a27544cf864b0141047e069809f003e1f4c5e3867513ba24cc4a087930f2e0d841c98257023e26d444e89d527220e7457c86f30e5629aa078c0750292034c04f801f0fa62dc429b805513a214945e3867508c2277406181e3049e1b9c078414981a6027c00f87d316e21e1c29b805513a22f1c33a846113ba1c743a480c30fea093c15a89408187030c307864702921592061c0390c1605b203ac033006e034c04f87d3178e118403a857516e2030c2ef912907b61592061c09f003e034c4ee80c3063636ea061c53700aa274429280d3127e22a42d1831b018626d203ac033006e027c06987d3178e19d429b817b057a0d0469b807511f105ee04f801f01a611843e9853700aa2f1c4ee89d51396105c90788af176205ea183c09f01a611843e9853700aa27445e38785056a24cc3cb839313aa14945a789ca856b274429284610a6e027c00f89dd116622fc29e853b0b9629b433584170dea0174032883113420ad47b0424f8a4a14dc3c98b891266238c45988bf0a76172c53684110832105c02e80651ffe25ba0f1d3d91396217c4ea40f18dbe44c43b140e582d2029c07240d381e227544c3850d01a6027c3e9905703c6274429284610d89078e069809f0fa6388a069c537013e007c4ee87d301a6027c3e9898701e2118429b801f13ba163c7b6805513aa2744325852503c61e5c4e58933082e0c1a069c2f10aea12e4069421d8fa60bc2078c09f01e2) (q (ReplayFast.packedGroup 6 0x2bb429885330fb62774305c5e5164a1ea43948e4b1369181e1d6823104dd13f682086e30dbe299c27e871484df0a9413746058df6197436f8b870dba44ec90845f98cca42e22d5cd8b0d4a16aa2f6c0351889175e2b481c723b9011657c82b3008a000473b45d38e2e19fc9eb45cb8ada3b222dbc661080a23c419f8c708b2331a49c5410b857e0cfc1ea810b16f6286418f458f85021cb45bf457f80fe4a922bcc65f0e251476322879d0a332e5c1188cde842f1cbc3e182170f71143615887de89ef246c52f8c17011615a2274c27f17590b3614182cc89cb0f2c84544b984ae21bc45188fd0746008408c811709721bda271c6650cc61b6c27d84f915d229e225cc543082e138a01ec03d0fb5129e377891e892f1bc41cd879a892b3cc48ea82371a4d0026090800882db147c2b9816c891b200c7f382e085ef160c19f82f681ab1aac06a447f80be4aac1ac447b846e197468f4475867e2d2422d8fbc88d30b1438a846198a20e4221fcdeb1f3e0234529443d85563e0a1fbd1150ca628446748e811f8e31221f8c81b0ef9059621c816487b7304417943d78eee2474491891b16622a1c5768eb91e560f1e6ba83998c96284447743738b0e181a0a4c5870d6205221a7c6ab0376070436484a686570244401432982323e5218bcc5107110c4e7ee8a91228d07ce1ea82c50e6a30e4312815303e50c1e3bd891b169a24645354305926624b44318aed0f5a16da16dc82b106e0e3a166c92511b604947458bac82c72d640928162856b485461a4191923a22a459887931562011a029c7730f7e1b7c1c086df0dba4c840c8811b084e014c2b442798c962df4140883c8033006435388cd0b0a10b4606848d06a2113c90487171d91093e357834e848b236449989411a1a18bc3c9879714c248aa116c5870e6108669f78a90842f0f641eb80390e6a1bf454884fb0dc20ddc3d141f3a302424419241e785ca34c20f1c051138a0eac15f8c410c361e841b9930506920f3a0e0c405240906fe39d8d26835706fc76841a98cc21dc446181bf159a241a0bdc6a3085a15fc28f9169092206e400c4149860a2a6c01c413980f610145554125924a236c48d8aed11c9015602a8af30b120d1c38c411f83d6047c2a540d583723b42069c1e7208e25c441c8a93024a4d0454783e300724674151823702721acc8c69037042a1d8423a847f265e152a057c0a1010602bc4e780d306da0352069c075139a020c2c280af139e0284069899f236e02c206ac2d100ea27342c286ad01a6039c4cf82ab0f2246dc360832713ba274c1a881e704f2411c06a8a93024a0efc54783e3164600e459882370f2e0e4c09cd30708be2fac9c58564824b07ac2a5897d023f135c2ec8123150503564cf82ab00ea27344eb80d506c1039e21681a910b503564ee892d16622bb45918d4b077e25f44e840d380ea27348db89dd0f221b042c282d112e20d1c8e18199136a08644eb80d316620312069c2c50b0a1ab4168879106c21e4c21686e70a96248487c92371da220ac107864308bd02be03a89cd0142020c8db86c1064e2774356858508ba274c2a687bd015e034c4b88347238625b44a88c0d13aa192c0d180d5128224fc4a288e310ae320c59888db092a018c7e890031f42229a06ac2fd136a1ef45c582830f5a31245d689d70186274429588cf09d62352069c0a100ea27340418585236e27744e986c1064e267c058899f05561ef41b68951012a2e6c069894110c622fc7cf90b3101e318a069c075139a0db44a8899f0f7a2e2c14187a91dd235dc401883913aa034c5988d7b1f424b5a069c09510c222f485986951ba102be4ee82d106b606647558971127e36ea041c075139a028416889cb010616242b7801b167a273c22280d313ba03544e880e7136a066475586af117a24fc2ac8dbb0f5a4cf4774808b068a0efc38e80af12020c7c46e84b31b85039e06980a113a603544e889dd139601d44e680830ade273c2228b3d0b1225440738251180a267c3b480c31482275a073c95105a2231445f886912822e2c62487a913ae030c4cf813905563e8c6b48b9b0d26294c2978cfe81ab034c4ee80a100ea2734041856f139e2cf42c489511396274c168852b1fde22ec3378aeb176622f445f815f1d5625041418bac81a701d44e680830ade273c0508b3d0b12272c4e982d100a21f1c4e8852b1fde035445e89d51d561a844da8789177e267c1a882ab0d522ae2041c9cb00ea273405089d3010625b406980510f8e0e544e8878b13aa0c9c0d180e715ba237c4748bb110ba3fbc48589cf159226d2073c7c70f160c9c1ca89d517721cbc2ef87b9077e035463785f9133d0356325805113a2273c29584451f3a33fc4cf82ad03ea26d2069c083003a25b44e580a113a6277406989d10bca035435b80e7139e14ac7f788bb15d622f446088bf026a2cc44548a8711b221e43cb8b351fa240a2073c0830142277400389b51396007406989d101aa01d44e682d101622a4c4cf82c50f9e085a06ac0a113a617944b68075139a275c74790f31a96194c38f899f039624fc4a28ebb122e1c6c59888db139e0e843c987cf131e04944a840d3810602844ee8007136a272c4b6801d00ea27344e982d10162267c67186490186275c38f8917139e03143e78b630e962fb41ff8b4713a90316476893f0bd9) (ReplayFast.packedGroup 6 0x1762039c05500e60e141c18da515264a6c0078151018636143708be9151e13ec54f4073815a01cc02a81931b4a198c1c080a10ade0f8c06186e507fa100425789210a9647042b38467152e18a431e80cf0f15028606680a081eb29fc2d040a1832636941c08663077e01544ed80a10dca1b8c38e80c30dce0f645de89dc8143276c0c98da50702198c056807313a20efc25483fd095e2a5c4ee80f51256124c4e880a1131a09642fa8c5b1fbd03d602a89dd13b60d6c2c08589167a0c143c986e713a61b7c4c3871d139e21e407a4193a08e4c4c0d486db071e064c3cf864484371f0432241a98326338466f4193815a276c0c6c0af130d05be2c0821d053a3bdc45240bb81a602ec2c487e281a715bc3f140ad857e369402a8a93063633749de8aaf02aa02b406180d304620ddc80340d394f21b8426d904c818708047d940ad8db629e4266904c80e70154028807307ce02b41478a790b764132056c07300a20efc02a83e71f6601444ee8a930b7a276c02a85b3232247640c68393206e1e5c6ed892d0b522bb43d68b3d0ade2ab42b091630236034c1a886c080ab19ac05680c3015a19ac162821b090202b452c89db058a19ac3b98193035205bc1a38341043607ac19d85b3167a015477a8325031e4a6c1ff81dd0a96274c14382950f061e14751421b82de0d040568a5913b606a40c98347058a19ac3b9805113ba0efc1e88223105616cc19d821a844729644ed805113ba076c2d9821a835302b4162866b0ee606a43308c3a835302b40288a5913b619ac2d982c50ee601540c9816f06822b0432f8661253627741df831916962abc496854900ee21143cb8d1b072606a20c9c16f23860d1c1a080ad14b20b1433587730b0a464401389790326198476486a7253607ac60683d103b5064e0c986ad0661064e0568a5913b601440b7866b06820d1c2c29191004e0b3c86985b3058a1dcc1b0893511f6152c2048193031e05d49ec82430c922774039835b07224a5419283891dea15841c9826523f60b6c21d8ad900721c74138871b0be217bc527884704461b2c5d78a24866302b452c89db00a205bc33585850b660d844968aed238627741df92cb0632375c2b28a26859f05bc1a083470cd616140569191004e25e494c416f8cd61b0402a82c5015a19ac3b9816f0ade2cb459589650a9624848c882cf080641f427f8c191d7a42d486942cf8cd602b4039929723820f443d9416f8cd602b416287730b6601540b786610cbe0cc438c92ef0a8a02b4162866b0ee6198432f929b00aa29642dd85bf23222a2c4228d1b0c8606a20b7c055015a0b14335877300e60cc416783bf07ea063c333816f22990b3e0568a5913b601444ee821b969624b41b04055815a29644ed805113ba19ac16291bd068a01541df86af0b5a1e34596801b0b022cf45a5892d2322273c15289d70436300c0dc89e71302289202ac2cf068a02b4162866b0ee601cc17e8901063e17a494d8403252e015477a41f59bce273a056c1f501590b9e0c584611aad03d62f2852b202a251442685a10b46236c4b186310c5e043c70684bd1d8d02b60568a9881df0b146d28a93255102b6077866f13ba2744335835b015a03d416d85e513ba4f643f3893f0f524cb44eb8cab13b90b6e9ec8679143903d64e88b3d27b2277417e8793099e24b2056c0ef0cde1e4433582c51b4a0b9c671866501ea13540568429142613444c2862308ae0b6c1c4838b046e4e2c7c042db87a60f4416d40ad81ea19ac173879119c619941628da50cde129405688a5023e1d2c26984cd07a60f44311845705b502b63c8866f05ce129407a866b06f2338c33282c51b4a03bc2b785890c46115c00d866b0b1215bc01582c51b4a134c2668547015a2abc24283450f0a1e0c1454485858a3fec18f90570d5e42741c2874f0dc102b677a80ad020e0b6e8ce928481eb19ac173879106f2338c33282c51b4a19bc4ee89d1090a2cf407a84a51256144c2c4801b05b61764091812f155e0e2c04583bf15121eb43548a0285b719ac1628da500ee4bbc0168ffb04620a9435782db0435144e335892b068a1e143c189071075129633586c10b0a1ab41a391c30f9103d633582e70f220de41628da501de19bc2198faf0d8246f42c285ad2386047c1e983d1233a00e428a848f0ec2454c07a82a6890b19ac1628da50cde1e44242898518550de6077866b058a36943c8866f0dce1bfc6c28793125a2bb41bc8485203230aa1bcc2c51b4a277459e8f5f0f5a1dcc00783bf0da20e42173c0ef0cd60d043608ce30cd60b146d2866f0cca4ef41dc833b0c82188c22b904d06f202b4173919d094a144c2824379858a210c0c4c379155d03be86287910cde19ac0c480ef13a50626350842d119a16148e18c0d1d06146c61540ef93ba27442f286a10cd606244bf8345165a03ba0c4c66b0d4206242b78b930753020c4c3418993ba27442f2866b0d4216b41628695068233bc7fd808b01a23bd417a83a9209a211426986a90f521eb438e83bf0ec2062414285e88d53250445f8fdb139d1a564ee89d10bca03be04180ef159e2622349c933117e1d4a267c9cf0a56133a345c963139d19f62fa90f28cf31f9c062466f8fa619ac2c08b710cdb02844c34135826a2eb2335c0cd0c65195e30b93708c67027c4ed461b8ef6067448d8e151236))))) (q (q (q (ReplayFast.packedGroup 6 0x73460f8011135e2194433872b0e521fac46d81ef03e2233c12640238046273c2b78cf30d5e25b2011c0550046177c4e7856f155a4704045843b039a00644da82b30f8e0e545e08e3916cd015617e802880470bf40118029803e00645dc87c70e5e11dc88186050f7215bc693828f05120f7c92e89211b09008e54c801f13a6273c01181e505fa02bc4a880bd130d008e0e6805113a200644da832f0046272c00889d7005215bc0e6805113a200644da80550e420e544018807109e27546b0884107f22d8c440819b15b9015600f879100a20bf448381cd03ca00644da82b324e623d43f7886903e20c4453d829b01160efc556805f1a4e00340ef823f0e6e0a62014c019136a0acc13887230782349c2cb818680470acc0af8091078603b418888630289006600c80cd00f9006600c8023153201d44e6878f130d00660118019139e007c4ee80550052267c4b681cd016219f44e840b1954a008e00c80cd13b62cf403a802900aa267c4e78987139a02c4028802313ba27b44e58ee912a2250445f82508163274c4c3802913ae00644e780cd13b62cf41ad89d10a5602c44e58fef117622f459888a90fce168c377810f20a902c606689db00ea27344e9802913ae00648db86ad0b0a2774360871f175240f460693d8815b0614270409781021c5c3ec40198cd600a400c80cd13b64f6456489dd0cf2275a03ec0af13b5006600c866a80e7458c90b40198032003432f842700e6301c2ae86a11ccd01ce2b78019084e152c490865f063642a200cd2370031017e2b78740803301cc82380290032009c09784c88033006497780d3005a225c00c92ef01a600b402f856f0a96458c823805500fa4f0c5e4407d8ade1d344ed866d1295017e00c916325de172c00d856f0a96034c039904700520154340871912fa076c3b98a8b26820a2433f821506a1006603990470ade01545568567155e13fc955807700be11544a188cd0d4e033431e807d2322006438880d480fb241c2ec820709b606aa039c56f246e013c9c585cb12e900a606689db00ea2734014807d0e3a01cc02a8a93012e02b482387052626003c027929b01fa1b5c1008389016245a4890816e81630e4c4ee8ddf0162173c38d89da81630ebc2ec40ad812e01cc6d283872036025c6d283870cc602b437184a909262ed407480b113a200a403e871d0bb2086c4ee8ddf0b4a40e43d440ad80e6025c6d2838720361c2426d86e7005201f438e80ad13b62cf42ec8cad0349025e03e8073012e1b3c81b838c8143152c21185d8812f2a4c039807d019e2ed44e880a11b4a0afc154866307d200a402a80b101ae2cf405d815104621b6401684bb08463084539872f08761c744ee899f0a56276c3d48941127e32b438d88bf106222a412b89d50ab6168c3288097022629920a8c66315660e3206bc6450f3e351c66f40bb8052273a058cda5015b064c54c40a180e601f405086d920350286039807d019e198c3718ca1004e00a48b4812901421cbc311815b233902864e8802900fa022c397871d0d162772014c07d00e6015454980ad014200a400780ce805315bc49080270052198c20f842707fa0fec10693630ace15842df9169105a02a42818628814302b4549807d00e6028401680d3016202ec067d047192e4c4a05dca93015a028401680d300fa1c746d28663084612a415f8c2108a629cc9b190a9087600e40548aad0bbe06fc4ee87a91282320c17540b1809e369433184a927c10286039856f015a02c41d68231005601540508f3b0ee2411c9478a6900d610042ec85670ac20b7406b863d0f150286039856f015a02c41d683a7046200ac549805506fa36945d280cf014102c61188389071a1dc4823928f14d2100412440ad80fa01cc367901b1b0901f6056823101761dc4823807d0ade02c437384db005a24842138cdf0812276c3c989330eb22752058c6dd148e12a4490802c80fb02b405d8387208e1dc40398ca1046e08c402a807d0dba291c25484af005a00e449085810b12202c10e86230252056a03ec0ad01760dec039851d0176411c03e83fb015a06a43b88ca1046245a40a8858508b101f60568237035200e436980bb070e411c15f877100e632841188055080e107c211802d0446276c8b48545025201f440582f102b61f1c311407d933e093c00e807d02ae1efc0588986844702ec056837b00e614720d4c0bb208e0afc05682310352113466f83a913b506a605686d300e632841188a9922d206a410ec7c70f7106a64ee89d10dce188c28287930a0e24dc46d90df13a5054649584db099a1b7205dc07302a20e2c1c98dd51b4a02b465089d1046204bc66f9169005a276c05d81a9155e034c04586250f7e27743498796835302b4039823119be05446d281a8817701cc6ea80ad0462337c0a8838b025e00b46d28055006a02ec0d4d3bd0f5d02ee05d8aae82a302b402a80731baa1dcc3248ba51b4a32844e88231133e003c027837f005a401c069916909ae2cf42a585850b12273c4c3852b12c21fc2056c0731baa02b406787711e86411a067cda525360e42056c0ad00e6406c067802d02a209b4384838913b617640c9c2bf0cd905466ea8b970dbe41341d787710cc6013c3d740ad815a033e26d84cd0dc102b6039901b005a1364039802d2242375402a87710cc619746c080a182de) (q (ReplayFast.packedGroup 6 0x21c514400980320b141ea831f064e0c940e3804b00a2077471c818b1aae00241c8839302a6475438e804f145a32cc3f4404f9c722d0a025c04b058a0f54192804f1aae3cc41468d7f047a00ac013825b058a0f5419281dd03fe049c32f8a3900721cd48ea80af89ea1d82027c2c507aa012c192804f03160a341bf85e8809f0b141ea83910242012c19289db00a2211405780b1009e0774693800d030600247e9868f006a15a42b2846d08a9013e00c89db009602bc09088450a1e03a41c982c507aa0c7c1928051006e00cc5ec8295050e02e48ea804f0bbe02d405986a308aa159c05e833f0d8e166a05ec01900a227441ac8bdd0f2e2934496836913f502ce3b0868f09a202cc290846b0acd02d61768ae6816713446e985208163143c16283d5064a02c40ee82950eda4752058c2c507aa0e4419280510cc2060c00481531fa61a22057c0190242211428780e907260b141ea831f064a0144626833d03fe0d0c0fb868f077a102405780b101aa166408f40b180a227443d288f30f2e24cc49688b310fe14ec6f885a2815f349c2b291d50ad211b439a8b9080970f541628051009611841c4404b80960f541628051013e0a448ea8a81043e1db2050c01913b1027e2f4823d004e2862025c3d5058a014404d82330095026e9118008812f2dec22d82c08097143c04b91d5009602cc8e4404b93b6025c8ea82c500a20f5417390d9064e05d4045804b0ef62474598879707262dec39a814f0071012e00c805113a228b45048959143e14ac6f388bd117e22a43f385a30b421bc435f88ab1a1a012c5f8409780320b1402883d505ce4364193808b0bbe349c4ec805113a21dec48d8bb103e900261c480090721021e00c871d14660c7c19283272155020e0378aae80fb08dc1e88cba80eb2b4c5b98b1680bf005c358834300a2147c2c6861301ca191c248812909ae05242ed40559c42135c2bf90cb23da41348bd404d80324a22014cce3058a00a4557929b01fa00e41e8831f064a47e41468715009a3e4c2b2404d803218a42b582ef06b100a6162818f25960c92011c3ab08c9007e07585a4803303344ed818d00320d340668d5313b6027c00c834d003e0b7c4ad858900fe27b400e820b017a245417d9023025e028200cc0230032033431f86328047006403a801b0052007c01189dd01a23ba44a088bf1906206435785951776035c4e740238fda006600f802900ea03344ed805500be00644da899f009a014404f8b3d00461d143f882e91179017e01480cd13b6013460d93d900ea021c02889d1003e015404f834100fa017c0c18c3307261e64496887f165e235c00c92b501020eec1218175167a26d44e789d50c5e14ac4eb8c37098616842d183ed01d501360148075019a276c02a89dd003e02d405782bd00322cf4774893f1282320c4eb8083018a026c6af8a1b012e01348bd874281071a846af926080eb02c44e8808300ea2a62058c029003e00644da8051013627744d986c1064e0d044cf889d0566275c38f93c7135d020e04189cd0b0a1542041c59d0052007c00c8083069626cc69c89550c2e37c444f40838b3a03343198145010603b2014c66b01a600a405889b3021e05168db80af803e2cf4057410f805216144d980b1003226d4069899f0f9a01b404189dd113a03b46d293bd2322152c3808c13028a2504431810e828b1ab400c89b51b76344c2ef871d044e4702087c2b3172903b600c889d13ba26d44cf82b30f9a021c4e885e51b7611e44b640d3805220a44d983b880db408c036844f163a2b1a068c01f167900a606887ed0052306c1dc40d181da034c33a80d081db034c595834b00a9034e05887c7016a034c2a7805481a7273c3e389dd003e2cf4058801b01a22eec0698941190622fc35780d78036021c4a889cb13aa0944222899f171e0712069c0191b761eb44e789cb13aa0efc22288431e4e022c0e3822b0ab1034600f8b3d016214e405740c5810e27444a088bf0177273c7f789ca815f277400c889d0f9a02ba05ac9dd0032007c193834b0682015444e8b3d015f212405740b1803e00641a680b10cd60b7c4ad858900fe301c76c87c1016a007410582fb08de243205ac07f069a00642fe917c816302c4603866a816300644ee80870162254c4e885e5016a36ec4a088bf019a02ea05ecbe5072d02ee04389dd12a627442f2836d069a276c48180750afa162432b40b5803e07ec33540b187720d3406689db00ea354c05e89cc810f007c4e94083a36e015203ec2bd11fe03447fd405f95860f741634055819a276c04f805f0d4200644da856f072a2cb400f81990682015202fc0cd13b601d44e680cd00be01f459587c713ba020c04380c50a72275a043c9db07725072041c07d16561f1c00f805580aa267a03ec05f0a9a007c1a0899f0046015202fc987019a020c4ed401f953201d44e68019136a007c4ee85810fa602d43c3878b064e01f418e834d133e227402f80af10c625046db85df010e3c0a057c019136a267c1598a7b1bd637344e7407d8cda2a6202fc0b514a245fc00c89b51532007c4ee857505fa0acc1e28b23166217149d380bd08c610ec00c89b5056627544a8896d0c9607345508c1e80ab0bf400c89b500aa017c3e64055803226d44ee82fd00aa017e05e819880ab254400c89b5078a0acc4e989cb12da) (ReplayFast.packedGroup 6 0x5c405ec08b014e00e428a8a5d167a273c71e80bd0b0e273206cc15909fe00e2037cde502a2076405585691a4e48a43bb89dd14622742026c5b113a100ce0a8833912a2029c01a8327006601444e8804d0f86451c8f7852b13ae09dc18f81c70ca61c741548c8a8067054419c8951014e153459e89d3026200cc6f282fd064e277409089cb01ca161c4e6852300de275432587772066247448d89d11c262bb44da8c5707a6275c71980d882431ddc222891b17623afc77087290e563812037c53716ee1a944e9854d18ae275c32e8a230d4a311c0d784150cba029c093816700de048409690e880df10840378d5881cb1ac454d801701ca274c0b889cf029a2cf43bb891b124a2ec446d80bd0a0e145431a803902ba029c104851102b502f600b86b1017a123c01a843b197a3b52072c6b11536005c072851f0e4e1f4401c85010eba399458586fd17cd036637e843700720f4c06c416f81563b8c4f98ef303b22724066828f052e1dc446e84010dc9017e3588a9b0f96017a0afc22d085a161c490884482af1404832873d052e0c92068c56909e62f8422a40cd81560d0c19040c58cbe198495440b3816626d49148301208e03146c280fb046e40dc1c740c5818a48a4399860300a2005406680d11ca216bc144816e81a302cc4da40cda4521ccc05986e1046e26d2062c0b3019a26d2059d2290e6602cc37e80d0816702cc06280a08107458c04140c58dce0312059d2290e66186430a8d9100a2180c0ab87710cc6197400a815f01ea1d7c14282a305421b840cc84ab005a02cc6259163029d05be07a875e82bf4aa407a84e70ebe0a241924157a4521ccc36f8015050a1d7c028860301e9006600c847e82a30064949414f80324d9200ac0190029052600c8c9e828b006470c41218032164a08fc01906ad045e00c8354821f00641a940f580321f52076c0190b31035e00c859a81a7006435a40d194e216a46ed40cd8dfa3ab2062c6770eed02ce8118c4b166502be95583750a95026e228857b0ac1014e98f8d58805f0064026802f13b1013637e8c410f86013437e82170e5e014409783b504ca097c10c91750cc62fa48c9404d8dfa1f0c10b872f201a1e8c1d987b9099a4582017c05300a2274435b802f015e27544ed804d05a2192c04d80c5139e013c3bb8a4d05a602cc47040c58e5e475424a8d27072601f46f28b3681370064325805113a21e944cf909705562cdc48f877907420e7c379891d1246246c3fb87fb11562a1c52f89051102073c6a68b7d09da35e4396404d815e013402989d5005e1cbc4ed835b013603146088494818b276c4cf8bf500a227441ad89db0136261c15f86e70de61bd42fc8a4d0eee0e4c7ca891d1246249408c8117018a2d8c57f8a8711b6177c2f185e71f1e18dc3df89cd0a0e2a5c6d2875b17b600ec9de84e313960be428281970876193c5298b7c818b1ddc5ac8d0c81372cf43bb891d16b22cc43f38d0d01361e5a059c6f3008d02be02689d281371bcc8cc402f80a601444da89db13aa2744017899f013614ac2998531090602bc3bc8b37123e248c1c99379073a0e6c82c86f30fd62a1c5728da50fee1f744a893bd11121f5c42882f505f20cf40cb896d08960044139409b8c9626d402889d10f4a1adc04d89cd015e1de459b891f123a248c48d839d07361bcc45488ab150e24e43fb82bb06ca24143eb85a707e612642c740af864e29341c9937920b236949de82f48137192c3bb8bcb149a390448e841908220d8c1b2835d10da0dba017c9d50c9626d402889d10f4a0acc72089d50c9626d4159804f0a9a276c35b85310a660acc17e8a4d0eee0e741cd891d1246246c5988a8714be1e4c37987f70fba205448287d7039e35345be84ed0e5a48640178d79062a0ccc04e404f9c86273a026c01900a61cbc02889d1009e1f2c19a804d0a1e28f44ec89b513aa267c4e782b30c9614ac45580af123a272c28f893d10ed013600c89d901362a5c4da872f0f960cd44e7872f00a6013c3e583bf01362a5c059833500a22744295851f133e0acc4ea864b1156218448e804d0b1a02f49f98b94817b1ac464e40b58d62005c2c6905a81670cd402889d10142267c4da89cf13aa0acc4e580af8c9614ac7bf8445015d02c622283f0815f22ac181409f803246e44ec409b8e5e1f2c30887b680a7014c3e5865d0e5e1bec36e809b00a2484428b8f15013e49dc01c83d9093d027e02987cb0e5e1ee2029c72f0cba1bec36e80530142124c59e805113a21ddc48e88a901e9014e397865d0136027c3df92d30e5e027c3df92770df6197436e809b20221a2434686a300a6132a04fc6fb0e5e19745c087c301421b7402889d10d6e177c30f8f15013e1a8c20a409f89261ddc48e8925166222a446d89db0cd229343c985a513a6095c089862f1396142c810409b8df6298a027c7cb117100de162939903d5002602583d5058a01440048033006e0c945ec828d07120e4461f8121017100de004803700960f540288469051a4364193824701410026162805107aa002402793e30135021e71c8779123a2014365897b144a3dec4ca404f8bd2027c18b400980120b141ea804b063e0cf419281d7010e07f40ff850f009e460469381f3015e1872043cf571afe0682027c2c507aa0c7c193804b23aa013c9ec879312662d643bc80a0809f))) (q (ReplayFast.packedGroup 6 0x88c107817d035e06ac3cf802d037208a4137420f8d4a087c10580fb03ba197c34384d70215082e352804d035e06ac62a84b7238e00b427882a501f1046e1628ce3246e082c22f820f02fa378402684510235088e3d181ab075d087e3308ad6843b197c213868684371a940dd8bab0ba61a3a10cc1af03f1008e01183ab05ea0bcc22d81e2842f10bc9688685037a20ea10ac07f0ee6174c7dd41f38f860c4c0f98fe2842715e4955420d8bca0912105ca5503b907e60d5802c83c729e422f80ac8353293c44d864d153a30541f98c3c82fb06a40c3803882a71934110819d039e200200fc8a9100a054c2cf801e82a722a443683710d861692081c153021103ae44087fa803f1b342d082210a62007a06ed3d91c721b9c29f87a501ba281c5058a050dd61bb48ff8313188223cc4f885df07561ddc5e580eb137503764ea93d91c7205f406e8009020627f429f93d91442178400489c7145e1bb4375852b0eee4254075c91d082203aa081cbd122f61d4206ec53f0a5647fc18987c30bbe078c06e89f913721bb43bb8e41123a0ae415d88a90b42285c5f840dd8dce3104189812f0e0e1f0c2ef81030a7e14ac06e87768367111c208862081d722a44558f11057203aa06ec33f057a247448d8aff1762314c2aa8059011610d419080dd03f231aa0bec95113a61ddc49288db12362ec44918a87123a14fc7ed8fed011e275c37586ed0bc205843fb852b1fde1124223890f114e1c8c3eb817d1fc1064602e8f6082f71f0c5ba831282df14ac058416b8ca61c8457041518d4a0a940d9875f02a206e41374151852209020a2c1450b922114116414582f645a43888bb6823b14ac48e81910dde1f9a072c5731de6452401c405fa1aa0a4c07b4001930e00540a88de5067225441058001139e05bc77180ab0412275c2ef860d023a194c4ee83bf0e3e332c3d84001802a05446f2898706722544105814514760c9c2a6820d13961ac400b89830b1a147c248905b0a020394585840900be277400091690c422732000c4dd12a2260c27c85010bea3c344e685230bfe25442c6820b0eee248c48d8a87176230f42ab89d70116000445a864902d6371a106c01502a237944c3833912a2082c0a2862d0eee248c48d8895150e2bb45d8820d13ba084c3b48a11050212342ff89a718c9084e6028c230882050482e848c80031a6c140883d000233f2106c53f005e14ac28792ac841710ec4f9898310f508267798ee2840f1dac39c40858bd6021209bc445026d08065538ae280db15b403641218cbe04820ffc02715f507f62ce85d883f7167431441f78b3a176a0fac59d0ba9002e2ce800a8173167405c41ef8b3a12d2084c59d021107ae2ce862283bf4d3c4e841dda53627420edc7e113a107162dd89d0837f16fc4e841af8b86274207dc0fb13a1040608089d0835717044e841a98c3227420d2c60913a1068630189d0832716e44e8418f8b6a27420c6c4b113a1061e30a89d0830b12cc4e84183895627420bac0050895059e2bd83e4824f0cb421e40e78ada039a036c5fd00d9042e352812680a30144085415d898e1ba20acc33f14850536269867a81c70cfc071413580562a2a096cef3255d026e30f809a8243408c2db40d98596264a066c65d0e0502f6162871481670cf4364406f8d622a6a01ac349069d00ce3e1830e802b261c19c895102a21ddc48e891b11522bb400a80350066273c0558bdd00de15a43b882c5017a124c066805101661b52066c9d109061682019c01513a600cc4e5877712362ec44918a871fde3b1406c89d10e520692037c987067225444e98de502a2462c06683bf00dd036600a898713a600cc4e5877712362ec45768923150e0ce40a882fd088a31947f78c0513a21da42978051050227744d38cfc806b00544c380330eee246c576891d067225446f28151064e046c01a84ff08b241f405e82c5213e03648c540bd936a3aac4ed80bd13ba1f0c5ba40bd9dd21ea438e8f64806b00544c389d30066272c3bb891b15da0ce44a88de502a20bf4193803513b60c4c4ee8c4913ae1bf405e89b50f5a35d43d483bf02421c744e786dd0ee2398a05ec9d30eee246c5768c4913ae1bf449288db05fa0d6c31786310a1202f44e88a711402181a05ecc93164a1cac09a4035802a261c4e9877712362bb448e833902a21e4475589b5006a058c4ee4035805e002200ac9870eee248c543891d16622bfc19c895102a20c9c2ef8b3d1cfe02ac4e68569087600544ed8a4d274e0b64162853d06421da467840158066177c4c38b3d02a20ce44a880ab1bca15a408d843b13a61ddc4918a870626277461e85e513ae274437e80150b6229c42e082a51c761d8438e919d0a022dfc080907d0d222752019cde50d6237940a88987067225440b88327025a076405e8033130e37940a88515067225440b889cf002e2cf43bb8327006a3b542c3814c806704b46f2815103b200e46f28151130e0ce44a88171167a273c01989db0eee2474755826b13b6054459888a91d5626d4162821313a214ac11a412d930e37940a8833912a205c459e89cf064e2a6c0968323077e05648a3803913ba00cc1e989db1db626d20acc32702a237944c3833912a204b400b8171167a273c01a85151daa161c3bb814d939a148c48e891b15fe2ec42a9843b0916102462e412d9536) (q (ReplayFast.packedGroup 6 0x56e0ad805f02f905fe294852712462a1c48e8b630fee40044448e85156e05d20b9c91d1156248c543891b040e3f143158c30818305cc995403d95da0a0c5d88aff0a4629147508e97115637e45278bad05760ae401e8cfd07d62db4060863482e7022472c800702a617bc2f88e39139a275c4ea871f0eee334448e8923123620145438aed24e6494c13f8f1f02662eb40d4836704423a4a099d1970265056e86a80ab0bad054e04489d2829f06bc0d5915a828f0eac3d14103844606bc59c4089814202240058103234240c44ea89b5130e0004325877d123a384c2928ede8133104c2058098828305042464089a0623b7c00389cd0a4a275c32991a10111050e037820880d3149403441039dbe468437e87d12062197456a814317e6040c60e41438fa22c2477d410384d20604371865903dd04061558af6818f050c27440bd8342158204cc2350fed00f65d8852302fe38f42438939007902362928df8803f17fc04c8b6e80172734003c0a1003e001c05e85c713a6002c003853f002a007c4e5877b12362ec47f789cf0e1a023205eccc90e1a337c1348bb6811b1f0c66482e519be173c13482650a4215e43b184550e6e349c01c8b211fb9001e2e3800b130e277404689b5000e274c00a801f0ef6246c57684df0bca36ec05e870d0d4a08744a4408d8b8e007c38689d313ba002c00a877712362bb426f8287164a352c38e83bf13ae375428c865d075e10bc2d5405b80b60234063404f855e143200fc0a113aa002c0818101130e14fc00f89b5055a192c0bd804e803f0404017800b0b8e005408089870206446c3bc891d16c621548ca8923150e26d432588ab0a7e1954402886d124e267c4e989d702a635743e18bef0726051c2f1872109361bac00f41478a66387c8cf4109833a41e2081d1ab0203028408081030016171c00a810909be261c4ea89b5055a274c2b6864b0c36309a084c00b0b8e0054080877b123a137c4c389d5136a273c1568ed2816f02dc3bd410393ba028426f81010016171c3c880151cb2274c4c389d5136a272c14782ad123a246c4928b6310aa2bb446d8e6b26521adc305861b115a192c8ca86f9189d04064ee80a10016171c00a81030c8a1bf43bd891b15da04043d687a9077e1c743cf85188207028400585c7002a2c4477481018b8e396426f40ff84da04048ce40b792362ec491e8d7081370f4c0ad40798ad6183414c400ba366002a036d3831dd1002e050828b001606dc469806d00fe161c2fe82f900f214fc2e38cdf0b9e1e740d8854b083e02dc04d80ff03de4d6205bc53f0efe247448d88a91762274c4e78fdb01162abc0748b9880f301b400585fd0afe06dc03f865b05f20f3c2c38bd101420a2c0b985c709be337c2e885cf0362152c03c841f016e458c55781030212158c0a3881280db47fc14580a10b8e06dc03682bd19be1de448d8aed123a22a4469879d045e174426f800b0052273c4ee852b0bea03b42d0871d09261b8412e829a80db171c32d8cdf09be002c050828b052e053c036899f0efe246c5d881ea852f06dc469879d045e171c26f800b01424aac331829700da1dca14bd3671762274c41f899e852329fc45541eb907e274a0b9c3bf1a862272076d0150f52179450140bd8542274a005d1ff19be06dc32d85cf0ba2137c2e380a10516002c03f8bd10522007403c80bd1c4215c421982a9015214d205ec89d016f1dfc48d8aed053a277203cc2bf1b0208c409a8b1f151e02e40f78296801706dc66f870b045e174426f80b7001601e415e82f90eb6369412e92a9155e02f408185ed021102f615e8b1f017a138c14b400b99be1c2c117865b0b9e171c076854b015e419c509800b251e41d492d40b7836e337c385822f2556198c6618079836e171c32d84df01420a2c03c82a28017171c26f81eb19be174415481730cb601e405b83e10016056a154c663233a371c8ba84af267106de8ff81b68547274c3bc889d12362bb459289dc829f0be40d8814e836f0a2c05085c709be1dec48d8aed13a61b542f289dc829f0be40db814e85431794774429d964a3f7c5014029857a15b46d293bd0c4e4aa42288029155e040c2b2429b9b4a4ef417c40798dfa08bc469879f19be0afc0e9814900f2053a14cc56521f61582145c5cf05150a5e8ce9192852b2cf44e78a5d1bcd0a2e050828b057a0c9c1d98bd105ea0bcc040802d036e070a148c3b1179d0a2e14591ff13b90a2e04f828b23da171c193829101421e94149c89d167a3a7a148c3ab20690a3e3bb80a085174fcc05042878bca2da213bc5e7149d09ce35284a284e31dc43328663081909be0c186e284db03ec1358dc903b9027652988072272205c04e426b830a198c36e41d187961cac0e88c2884bf1dc433181dd071d096e6a689471a9a1a6434b81d1088509666a684430d3907fe0c681ff0459094636e84d9030600b20b1c91b15da17940b1424f8a4a22c2124c9b10012271a122c1bb067a4afa120c7cb0f76162c39a9146847f2eac28f86a320760a2a11ec33f159508d6488920a805700ac01381f6846711545c885790a9606f4854422d831e08ae0c9802c8453004419781f083fb096c1508a668033237400c93ca822314942d08f11093a10740888884836b388421390231c42135c0fe9305024606d4041422785ea0be40dd811e841f) (ReplayFast.packedGroup 6 0x21545988a0f06724db4047840b0fae024c3fb82610501032e4ea89870002032c06ec00713b5032e3bb891d0196192c3bb891d16623cb45b18a0f1bc61fdc7428e4105623d8416b9078813b02743bb40d7939e030e5d88a5f15da148c48c8601148a1f745278127133d03063bd809d8006247204bc1a10ac9023604a8fe880d31a1c2e6868e80c3017c63590d4807b0acc3258b5d1c823f14293809c80672bc45d64023830a0132005c5251b0d001e050803d0046261c29f8007000200bc005899f139a275c1558f128017002c01e8cc9025e00bc011853f000e00cc0bd81f503e62fca00ac5e7087218c2005c0a100c2008c04b80150ef6247448d8bb10016275401e8023130e2bfc29f80690a4a00bc0bd83130c9607cc2ef88ab055a0ac43f281b31c1d01860118097007a001c3c88015130e14fc4ea877b123a2bfc4e680690a4a215448d808d133e471429d82ab0c962f540308eb30749025e050802300021df401e8023130e025c4649031136a0ab471c853f000e247441988aa812f008c01e80010f8a14fc3d28007012e1df448e8923150e030488d80d7237e0cd4061871d1ec622ac2928b211d3227da06bc77d11e624747b188aa81831f143394097804600f44c380010f8a14fc0038e39018218348df8335077e1c7404b911b205a268c4fb8c81124631b406b4097807a025c06040d789ee268a060ce39004600f400087a5000e23cc818911b149102b64fc81011345025e3e181e68113178c13b40718c22184c8a391de8047028404480dd057a2e9401e80dd02f6008a028c33d037601c486a92be80471ddc49288db12362ec448e88a915fe002c003803d0f4a23cc04480dd00460bf42af853f01ae14f406089b480470af401e855f000e0eac1ea80511e622dec04b802308ea02b414685910649037601e802f0eee037401e853f001624744eb8525021a267a06ec03d01120eac66440d7807a02242af89d2819b223c329817281832cf44e782950c623c4431c8b9e81130224017803c811327548d08089007a002c0bd853f13a6273c06e877711c2093c48d8925032e01645d888db086a18e44a8408993aa00f43e180890a7e001c06089f9135a270c3bb85250209030601e853f0c9a002c292899f136a0acc720408987560afc0a38b61260a048c0f1403d8142277401e80c10d6e022400389cd13a61ddc064c5e50a4a247448d8925024a2bfc4548aed11b6265c29d85a105063c2c1f68bfa807b030401e80c9174a067432e86fd11ba09ac0c287330dc641d47c48c470e8e2b52064c007018200f406480cd011226d40cc86a5188e06e410c40cd8cba12b406686a31b4e060c2658bd702a500f601e80a0819306ac06086fd01fe0ebc5b580c901ae2d4c11b825f24f9035e1d7819b0719032637e80ff075e08640268231030a257a01ec0c10112001c081819d139a27744e989d5136a1ddc48d8aed1aea2d7401e8015130e0ab40ba403d800e0224060864b0eee248c54389dd12362bb4508892511b624744e989cd05fa1bf415e80c9064e035c1df811b0f5200f438e89cf04d6056c95181c282370efc3d38f9a81af032419382bd0182053c044877712462a1c4ee8e9f167a056c0d781ab0f3e1d940e140c9857a03040ce89b513ba02244e980070eee246c5768d7516ba192c4918a871422201c4468a4f124a236c48e8aff139a0bf437e80c9077e035c3d4803d0e3a273c135815b1b5225449548161063e0cf44b6811b1d36064206bc3bf057a2cf43d381b681930af40038089018206744da864b0eee248c54389dd12362bb450889d31aea273437e87ab1d3e1c742ef8b3d04d6056c0d781ab1b5200b4954803b0ad21594068843b01ae367c18581c70ec22c3c131896d178603220dec4ef121106de47581c71b521dcc19286632551067637e80ff03560b141d7838f033708c40a9c1af0059040e4ee8089000e040c00a877b12362bb452f8153113a446c4e689d313aa267c4c389b50c960c347598d75215e465a0a9c0070112040c00a877b12362bb406089cd13a627544cf89870556054c1e583cd02eb192c3bd891b15da247485780cb1f4a39020a9c6fd0f561c742fc81af035600b412883af0462097a081c0c10112001c08189cd113a274c4ea899f136a1ddc32582b303a23a7c720891b0bde17ac2f885270a52297c8cb809d066643b208dc17503363162081c6fd01fe0eac53c81af0356389a060c0a113ba03040a98e4913ad03064eb865313ba06740608089036e06f400a877b12362bb40818ee90bbe4b04060870d0d4a046c3b888dd0d0e10940d7810a82370304386820b0d4a2a343b9865f018a378406881db03be055c3b082a503f1040e081879f023506f60608089000e0af46618121018a06f42ef817d1dd225045ac877b064e070c0ec8320837b330c06281210e1a15a42b280d70d4611b434781bd043106de04492dc833b277400580c10e1a02240ce81b7002a1dec48e892312362a1c5768ee9133e261c92982ab113a22ac107827512d906de04480c100160674386899f0e3e06dc4da93910d3e25044b68b59175606ec9438771080a43220dbc99f01821c3415f83ab041e28fc4b681a98ef64f44491419d967a267c4e78ee90a460adc4a0893f11560bfc5ab40c1818202820c8c1af035614ec29e802d04860642060c0c113b9)))) (q (q (ReplayFast.packedGroup 6 0x2a1c57682fd0137031c4eb406d92362bb4774891d166235ec52f8923150e267c4eb92530556049c4cc847d121e3c9403687f6811f008c00981b50372066406e81ff0126273405a877b123a248c48d8a870136029c4e589cf12a21114291860118ea023a04dc91d166235ec48d81ff01261a940e5809b045a090c06b40b583fe273404986a3016a1de40e580a78ef2026c48e8b311af6246c4e7896d133e036c061409b820e00e40d28169014e026a05ac6a303fe02d43bd81cb923a2bfc4e7895108e62cfa05ac51f016906e637d80930cba06840268193045a06141288231208e1c7427e839107260efc85380dc818f194c50880c6836b033c05041999e1a008a084c085139d03264c7879280cf1dec0848bfe805714946008002804702844ee89d30046033c4e680dd0ef6004c334891f130e247459887970726095c48d8aed124a236c745812515fe20141ad906f05aa02144e7806713ae494c329871f1a9600aa033c92511b6247457f86b70192408404984c5098e2dac31785430bbe0164033804d12a20614823895c819f1dec48e8b31274e0372036ce85039e2d6a015c90f005601b45d68527113209ec60a402380460282036cd7b133206d2015c91d12362cc45768d7b0055008e4ee89d300da06644da80130ef203d448d8aed0046037448d8aed1dd2275c48e8b311332246c5768923150e194c38f8e810d2e261c9398d7b08fa09fc79240238c0a1c743d487ab0bbe17941df80930046033a023c0470f2504fe0df802c80ef0ad43c9402b88fa266401587f680db004c07a807700da266c4c8898d268a1c74302911e80db277406e80770ef6246c576891d01ea004c755806d1046035635286fb174a0874823406da67a01b4041c71d0c0901de4c380dd13ba004c07a81cb023606e44e980d5085e109c03b80830dce21140df85e50fce24fc774408381aa10bc2138077208e1a9410f8cf5054a00b40df800f0bca020c0ea8ee880ef411c352865d0df604fc085821f233a003c03b89e283731a9420a81b7250e246c57689d31dd217940dc81db837e21120dcc68f0372071a0e5c9dd002603d406a877b123a2cc475789b513a6072c217842725660b14352821f19ea4aa4152802d00ee31ca0e5c6a50ef624745988eaf05fa4acc3bd891b15da1a3c0dc81c7164a179416640d58d4a10b42b68b15108a0354768802d185a080c9c241c9892e129c3ee40158f26005461a40738d4a2114085821f00e5071e0df81c5005906de2b8888322a906d623e87f6818f3a0462480c7185d004e00980a0805735dc39287a90f5617bc6524007800e00aa0d9c007036906be00381f68013001c004404b800e012a0d5c00722f5068e0038b3a833b001c8bc419b800e28d20c8c0071f5905f6003846e82f7001c51740f5800e03d20bac007136105ce00389fc82c3001c5104153800e28da09dc007141504b600385dc820b001c1db40cb800e0eea027c007145100de00389c68027004c4ea402594a6096c3d3830c8027001c009802f048d004e01b80cb13ba261c00389db0ef2246c5768923150e192c508892511b624745988b630a6e053c758810107323f5401280130be218d44e781051dd9009608089d3000e1de448e8b310c962d8c0a78eb1004a22843fd891b14be2bb44918a87073227ac7558a11115217c43d68c4913ae26d44cf83bf02763d7c162804f025a024c950404f800e3aac4da899f058a22ac275804f01260fa43d78abc825b14c425085a48027004c501407d82fa01e60c6804c806f00dc01787cb00f24f6403e81e70475040e8a38517040101f64c3853f1626192c5b18b31156a26f41484079806e1f2c065898700f2001c017864b0a7e282c29581470ef9004e0808779123a3ac45988f2d002500de06e803701962774786877912362bb44918a870c96284448e8b631662053c5d88a5f01fe261c4da8b1b020635ec4eb89cf11de04c42fd89eb233a3d7c4cf807d0259053e37a879504a619c207fc77912362bb44918a87123a021c075c39d166d021e5988f2b0c96284475888ef1c6a0b8a031c855121e35cc075403793ba03744c380870ef2247448d8a5f15da248c54387eb0196018c4b680070ad63ac48568b311e5a3aac5b181a319322b7c3738409136a04041cc87dd026227ac428919d133e0a7c2fc81ed025a071c1e880370a95018e7588b311e5a18b429b906f139e004e325801301fe018a081c64b0a5622ac1588102806700cc7ef408781ba021c9ec8e390ef23dec48e8b1b12f5021e9ec899b132a259c88f877911d62da4043891d1236072c0e48b63166220145768fc310fa1e5455187ab06be12fa0a3c007123a246c4558eb30556092209fc75d22761b7208dcd6d0ef5043636f82c90ebe0a14153410981e62472065c0cb0141004e3bb8923150e246c57690ad142224745988f2d112a1114031852d0a5e2df408288ef10060b8473a81010fe60ce400941058bfe3a7c09f8c648197032c4e641039e522cc47968eb1115217d46bd87f711de16843eb83f3224503fe296852f01fd04061d08b3681ff00943fb88870fae106c08440638eee248c543891b15da42b4508891d16623cb45d888551c823ca452282ab05623d44477855704f233f40d1833700c5024e07d8d8501fd023e3bb891d15fe148c772891b1762394c2228923150e) (q (ReplayFast.packedGroup 6 0x92003c2b3000d02a6009802f0a7e02543be892511b6246c52f8923150e2474598809d13f2268c4fa89df05663ae4003402b8c1a1f2c0154095813a26e2048c001011e160c3e5860d1c422afc2b0408f80021d445e8826922d1022e009802f16bd00de01b899e80ef26744dd816f136d01c60008071048100de4e7803712a1011648d8bb1133a270c06689b8802703744ee8001008a227400989b5133e0acc6fd896d17464962036c0011dae45cc0be812b025901160098045136a030c4eb40458cba0112034c00110b61c5c2e5404f82420112025c063041901166618000802703744ee89d50ef2246c576864b12462a1c48e8b631662053c00989b5139e009c0758398806f0acc04a877d123a248c48d88ab150e297c5d8852f0a5a29f48788f1d0786073c5298f510d2e374439081bc802727544ee8069006e26d42a68779123a248c48d8b31150e2bb452f8f2b008a004c03b899e806f01a4025854d006e054c027806d02e605d4325862d05661de448e891b1156149403bc3c505662bb452f8dad1f062be403b408780c61e5c1948f8e80ef3e8c406406980d2037203ac07703263612034c9d513ba01a402589b5123e4f6407f89cd0ef22474758891f0dce2d8c3258b31029e153403a8077166e25b44e5839d02fe403a03bc57315de02f404b919d218d01d60008779123a2bfc325833d00ea272c20b8c590a86065c8f08b3680eb15cc358851f15de474c07240738dce4f648ce876280d303743bc89d513ba247459887930dea246c5768923150e26d400989d2809701a406e4045809603fc78589ab25060acc1e290ed008a195421f4069936a01a44ee80ff13a901a6786806880db00dc0a9804f02c205d40c8864b056607443bc891d123621b45768a5f164a1eac57c8e811aea43b46f580310ffa011421f884b104a0fbc1b5822520f101a606e806793aa26d44ee83d713a5018e168800080970f24171403b846208b2013c5ff07921eb200ad0c50011001e6ae816b0029000600380010141008e75c80868037075c108401396623ae41e340078142006c0038987005e004c013877a8027006c0038987005e14fc00980230016046c02580670159008e01180070a1e00ea021c9cf133e272c161896c8077008c009801b000e1f2c4c3802f0a7e04149bc814500761dec3cd891d1246246c5988eab150e2ec46bd89c3136e26ec4b5898f088a17cc6b791150bee200a01dcb0302a245a2015c51f02da031c0a591888047001c4c3802f0026006c3bd8023004f14fc09d817b0a56194c0a340238ef62474598853f0cd200ac0118d7b0096267c06482ab004e14cc4874027855639ec3eb8a7f0c55006e06e8007130e14fc0608007130e00bc29f853700da006c4eb877b123a248c48d8a8714be2cc44cf82ab0f2635ec4c786ef0de2010c6ae8063039e353418887210655006e0138013000e00bc0368117130e14fc35280690036275c3bd891d1246246c59893b5150e297c3c98d7b133e1b9c10282ab246e08746e5803b032e272c4a886530caa1f7c0e78809061a0c4435e827b01220962034c0130d4a039a013c0dd000e261c29f80c1004e01a405f8007130e00bc29f853713ae010e6f9891d166221543c98d7b133e0aac102890f102222040218e9512d9009e06e8007130e14fc06080130d4a001c017815f0ae206dc217842700e6009c097812311a2411c91b84c880db00244684069800e00bc00480ce80b7281c4d689e912f604dc3be402b943a281c2f0852b0ef624745ac8b3111521f9c68688790b4213048104025802201da011c91d1d5626fc4e189bb0bc2047200ec0750ad62bba00bc3d31fed001e050808f000e005c4ee80b7139d005e04780230026261c06e81450181001e4ee8987000e023c06080dc800f261c011802b0ad62bbc003808f002e0374087877912362bb478587791236297c57689230fd6007409889cb133e25b406d81cd09ca3b3485982290116296c4a84017804600ac2b58aef000e06d4047862d002602d401280dc800f03744c3802300260514351802b011e15cc30789cd0a4a31fc4a881690152158c003805b002e11c4497806880b710ac88780de805727744c3805b036a023c011801301ba01b43bc891d01aa00ac4e640d586b60354079c95112da035c63382fd1246246c5438aed0135035606a916880db02fc03680f1813a2732036d16900da035406bc96d133e06a44eb40d58cba467426c406da2d22c0c1628bdd1cfe02ac5d281571de618ec31e914080b701b40da808f0046037402d80c18ef6247406b89cc80b70304316801301e2009600989511396267c60482ab123a248c48d8925020219545438aed14be207478584e513d6201c3fe882f02ca016c01280d51dd103c62b585c50b92042c06280f08183004c05f80b50182273205ac5770d4a06dc2e285c9084e01ca036c9870046004c047806d016a149463f8950816b05144e6406d81ba004c011806d036a1de41ad891d1246246c5988a8715da1e4c4b686e707ee275c32e80b5233a2e32036c1450d46147c0a1898308a200e407980dd0ef601b44e640f38df6474a06bcaff01e63e3a063c60f0ae6191a061c779123e2cdc491891b073a2a1c5768b5d112502d63518ba0814f09940fe408f814227744c380dd011e06d41ad8199139a1dec491891b00da) (ReplayFast.packedGroup 6 0x68c7ad86f51efa314c6fc87fb008241ca00dc77712362bb4608882300170004002809316a20efc1e98e9f0072177c03c400795fe2cc404340058002001c1938005004e070c04f8023037645cc76b819b0256032c132801b006e00048b98ed70256414c0be81bb03361a94139800b086100de1098000804f0014013853f01ba00c64e680bf0139009e0038027018e4fca013c0dd0002008c01f81bb139a0004002853f000e0c9c52687770726247417d8aff1069008e002802f1fb20372006c267000100160008007064e00349f9809f113a27740028023004e00c42444027800203744ee809f27e629dc01f807f0b06408c8b4854b179e10241c9806b214e275c61b932c80470a4c4ee40058002001c04f93f3064e00c4000800700464fcc04f80dd004e15dc0f28333139a027400289830d62029404b4027800215dc53b803f00fe3884811916907f615841528bcf0bbe183c31e863b00e6028a011c54d0046009c0008007013e4fcc19380318d4a06ec0e0903b0272067417d4027939a001c19989b513aa274c4cf87771d3e247448d81250bde2bb452f803c80470004003809f27e600dc2b88e2120460fec9c68560801b001c00680230386277402289cf011e0374003877712362bb457a8bb112462a1c44a891d10da2cc457f83270386011c5e980bf0c5a0bf44da89cd12da2d74013809d0a463d6c01887fd149e212c4128049139611147298ee505c233f472b87dd03d20aec1cd869b0f2a04541b8404980021a8c593903b0455011e3bb891d12362bb457a8b3115fe26d44ea89cd1e562d740138eb11b810116000805f0411008e06e80450046011c4ee8001000e0c9c3bb891d1246246c5438aed00922e8c0dd89d71d124afa024caff166226d44ea89cf139a3cac0138f5b0731011e0008023008a07940068007064e02fc071804700020af409080c0808f1ddc48d8bb112462a1c44a862d000a283451589ef11e627fc2228e530c96301456882810281008e0008045001a0af400383271262008c35280c11dae06ec8b982450cbe03140be819b025607649518b05005a09cc5f1907d08e22de2011c00d13ba011401181e50eee248c5438047000b272c031877712362bb44918a87123a21b45988aff16c626d44ea89cd0c962adc67b8f2b1d7227041cc81a71c6a00140bc8e9f027a0dba023c0750ae6275c89580bc808b000400689dd12fe3c34011c777123a248c48d8b31150e2bb44da802313a9003606e804513ba0034023804880a31b7436f810d0306063407092108093273c3bb89d3010a2732023c001000e030c0e1400d8002001c0e1815900be03dc0068be3163202ac5fe8f5c808b0374022806d00cd0116000897f00cd00de02a800080571ddc48d8bb1013a27c458389de804b1a8c6a0401d900612e2009c18717f9001e00380dc8017000415e81bb161a02cc8b98ed7067a42040be812b1c6600b48a382a50e6a145407c4007802600bc29f87a50092001c00e800b005601c401289c30ca601da015c049000e002c009802f003a18b429f877d12362ec44918a87112a275c4b689cf1396254488a84450be62bc4413400b802600bc0248007003a022c29f87a5028a1df40058071008a00964eb8653006d002e009853f004a1df448e8aff12362ec44918a871662002c4e6853d13ae25b44e78951121e44542f98af100ca017415c80b6804b1df448e891b1762248c5438b31002614fc00589c3129e26ec4b589b90be62bc488a89290ff10076009853f0ef2247459889d713a6273c2538653008d001e024808b0026001c3e5860d005600942b58561003a172480f8845046645a2012c0130092001c015802f0a7e26d43be891d15fe246c05a89d7139a272c32984970a4a24a404c853a803b1f2c081801c800f01240458013005e1de448e8923124a2cc4543881d11b601a40038051136a25444e98eb913ae25b401289ca80a300044bf8050800f004c29f8779123a2cc449288db1236297c4918a87136a274c75c899f13ae001c4e540698ef2248c543891d11522cc457f8669005e14fc22e86a300d21e4c37380b5012226d44e685250a7a24a43cb89d30a76095c4eb896d098e072488a808902210246000853f04e6102413e89cc8093022c009802f009202b4048809500b602fc009853f0ca601dc3be892312362a1c5d889cf139614ac22285f3180a3dfc0588c23050217dc15d8cfc812b00040dd86a5069207045558f370d061b9c7c84091815a02a402480bf002600bc29f8091012a004c29f877d1236275c4e686530a4a49ec63b40ad8002004c05480bf011614fc17b80f08153000402480bf0116004c017853f0ef2247448d8bb1019202a40d980bb0159032605f853f01e2031e00080c38ea206ac5e840c1a41a0002024c0010116004c01786a3006a03043e581450092030c009853f00161df402282e91239030e3e5853f0c1a2f7c0a68129035d012600086a3057a048419f823f164e40ec82481ab009103060458013005e14fc3bc891d1246246c59888a9150e2ec406080c313a6273c3c9852b0bc23f6c4cf89d7121e168418486bb24e5030e00086a3057a048419f8b272076067402440c18002004c29f8779123a02fc0d980038006273205bc803081e263c58040b5813a2552022c00b008a26ea056ca030a56092a012c16b222a))) (q (ReplayFast.packedGroup 6 0x7427281cd03e2093456d400381ba006c7ec800d002e2774001800b004d00360028003001a008401881c50126010402683cf00c100360028007001a15ac2e4800f000a00040188ac50052369402b400d80060034007c0030002047c0e180050062247c59b86e70726017c8208a67079e010a006c0f5000a001c0008031158a03bc6d28019155e003c07e8d8500524674069875d01a213d40fd4007838a024c020804d046204fa001c00d0a7e001c00189cc801b3f6400980050042008c006800b13b9004e0018013002f001c4e64013800a024c0118013001b00344ee4013806200ac00b810700fa00e2003c777123a2cc43c98525000a0d6c3bb8a4d1796247412b84c7000d000e5fa93d9005e000c9ec801f002600863bb892312362a1c5768bb10041004e00080050026027a010c00113ba25444e7808d000200141ad89dd12a227544e78f0b215a00ca00fc003000a4f64023877916b22774025916913a500762fd83cd0f59004e018802b006e338c077866300be0c7c028818880074f640028047038d000606e8013000a143c0028013005e0024018801d003e4fcc29f80bf0ef62474001801d02be0014018801f002600bc00493f300421dec48d8bb10a7e0194000897714060b0c4f24001802614fc002802f00120084018801d003e4fcc3bd891d11522cc43cb839300aa00040748b99139d01964d089a91fde2692000c1e30001018e10d8000805300a400040618536000202fc2710001017676b800080b7089c0004057815e000202ad0b70001014e5d1800080a34ef4000404f8e2e0002026ca79000101268b98000808f074c0004045a5a20002021c149000101068268000807f4204000403da09e000201dc081000100c615f8000805b06ec000402b867a0002010c001002614fc002801d057e0854018401d81ba004c00dc02f1fb1004e06e89dd0002007400d8005057e004c00f802100564fcc3bc892312362a1c5768031005a00ec02d8ee90bea503201dc001057e19740f081950eb500b6000807f1c4245a4217889680570004010801d0036001415f8013003e02fc19f8121047a0bdc387802b02b2018486a8e63002e0bcc896818b077e0e4c0c08caf013a4c32010c001003a006c00282bf0026007c07a802127e61de448d8aed006206cc96d808301d900860008005057e007c05f8021008200aa010c001067e001415f806107b50076000801b000a0afc009801f003a00840168042806b3374000402d800200140c7823c804b00141ad809a8043000400e8013000a1ddc48d8cdd25b500760008005057e004c00f802127e61de448d8aed003a00943d5871d24a6197426c822c804b4fcc00283bf01ae000415f80931e7608b200ec001000a0afc009801f00424fcc3bc891b15da006c07a8025003a1eac38e92530df61974028401d939a018c9f98779124a236c48d8aed12462a1c48e8aff000a0d6c4e9899f12da0fdc48f81251d160f2c00e8b36804b000400282bf003e01fc71081db042d00860278000803f00041a481bb0382030200dc013017e057c00f803f0002004c01a800500364fcc00f815f08ba27343bc8063123a2cc43c9879704ae149457f891b15da22a45ac800506b6267c023825509ca3c2c01085fb149e21c41d1401f93ba00040098035000a006c9f9877912362bb4012851f0d460afc00f87ab0e3a064c4228761014e0a9c144847b24a5007e0008013006a057c002801b004a4fcc3bc89cd123a2bfc598802d139e3d6c4cf801f0a460f2c1838243045900b60d08166804b004c0af80050062000407a8035057e00b437d865d0046024c0128051263e2f148ce402d800203d43518035005a197c330840503ba04d48c3814d209900b600086a3164e40ec826802d01f601ec1609186803700040908b270479004e06e803d0036011400980310075011e0318257000a0d6c4e6899f1f2a14942728f0b04aa046408985fb0a82169c0ae8a4e807b006c022803d002600049f98005057e1de448e8b3122d217242e28361074e08c41c48a67163e0e3c5478177017207ba022c03d0026023c018403b80024fcc3bd891d1662001452683610726024c01d8a78802702fc01e80f10002006c00980d3008a4fcc07a8005057e2cdc1c990b7079e0e2453388c7151e22da01ec01b13ba009c01e89dc8027277400d8013008e4fcc05f877902c6274a023c031008b0004020cc1117a1004e00d8013004f4fcc0138b5e802700140208777139a004c08489d28027000419f82bf1cc6004c9654041800201fc2c3854b037e071420f802d25a206c40ee81348037006c06e403f813a27fa00dc01b006200041a48005057e30447ac401b81ba006c0028fd90002074c116401b803627747ec8027800a0034011c0010126008a006c0010eee246c576800501260afc6088a7908be2d441df8b5307ce1eac02681550e3a003200dc001003600140138777123a248c57f8a87007a28ac0ad8056807b002c7ec4037800206b406c400b800a024c0838c110015009e0008bd1038a4132006c6db030a1b4c006825080371ddc48e8b3106c2000400280930036008e11c8b6b0cca413437f826e80370004002809300360d2415f8c1108be2d445a983e7029601340aa818500a5006e000837302e201bc4e68063017e1ddc48e8aff1662006c5068a2b11e6) (q (ReplayFast.packedGroup 3 0x14003800f0012000404f8005000600c43b9804f0ece016a003c0dd0016001c4ee8003064e00140188001038600b401f809f0182014c71989d7077e4b22005c007064e000c00080050386027c016804900ba00f40278393085e35ac7c24007800e003c00589dd001a1de2005c00b001f000c01a8004801b246c5768923150e24744eb9253133e194c6178a11079a04ca003c007139a000c002800d13ba0004002835b01e5003601686a500c6067c422803b0089002e17e89dd0ef2246c5768923150e0092003c0030cba1bec029877912362bb449187eb000200144ee896d12a227345c38007218a272c785899f0022) (ReplayFast.packedGroup 1 0x28406e8009000a001c29f8003000200c40059287123a2bfc608805b00b23e3c4e6400b800e000c00a80048013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h51 h52 h58 h59 h61 h64 h96 h105 h110 h115 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z988,Z4123,Z988,Z988⟩,(R u65 Z1679 65),Z2404⟩,⟨⟨Z466,Z3632,Z466,Z466⟩,(R u7 Z1129 7),Z1839,Z2579⟩,⟨⟨Z622,Z3813,Z622,Z622⟩,Z1327,(R u71 Z2003 71),(R u120 Z2783 120)⟩,⟨⟨Z814,Z4047,Z814,Z814⟩,Z1465,Z2261,Z3096⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3443,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1022,Z4145,Z1022,Z1022⟩,Z1722,Z2427⟩,⟨⟨Z501,Z3670,Z501,Z501⟩,(R u120 Z1193 120),(R Z1875 u5 5),(R u120 Z2684 120)⟩,⟨⟨(R u70 Z667 70),Z3861,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1372 u123 123),(R Z2059 u72 72),(R u51 Z2818 51)⟩,⟨⟨Z858,Z4065,Z858,Z858⟩,Z1500,(R (R Z2297 u46 46) u61 61),(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3509,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1056 u69 69),Z1751,(R u110 Z2472 110)⟩,⟨⟨Z528,Z3721,Z528,Z528⟩,(R u121 Z1251 121),(R u6 Z1915 6),Z2707⟩,⟨⟨(R u7 Z704 7),Z3883,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1405,(R (R Z2142 u46 46) u58 58),(R u120 Z2887 120)⟩,⟨⟨(R Z894 u66 66),Z4083,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1545,(R u110 Z2363 110),Z3291⟩⟩,⟨⟨⟨Z431,Z3574,Z431,Z431⟩,(R u70 Z1093 70),Z1803,(R u121 Z2523 121)⟩,⟨⟨Z576,Z3776,Z576,Z576⟩,(R Z1294 u58 58),(R u7 Z1965 7),(R Z2750 u125 125)⟩,⟨⟨Z752,Z4029,Z752,Z752⟩,Z1431,(R (R Z2217 u105 105) u123 123),(R u120 Z2908 120)⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4103,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,(R Z1582 u96 96),Z2383,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z4129,Z992,Z992⟩,Z1693,Z2412⟩,⟨⟨(R Z473 u66 66),Z3642,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u71 Z1144 71),Z1847,(R Z2589 u122 122)⟩,⟨⟨(R Z630 u69 69),Z3825,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1336,Z2016,Z2787⟩,⟨⟨(R u65 Z828 65),Z4051,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1476 u125 125),Z2265,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3463,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z4151,Z1032,Z1032⟩,Z1730,Z2432⟩,⟨⟨Z507,Z3697,Z507,Z507⟩,Z1216,Z1884,Z2688⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3866,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1377,(R u57 Z2074 57),(R u51 Z2823 51)⟩,⟨⟨(R Z868 u2 2),Z4069,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1513,(R u110 Z2304 110),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3522,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1065 6),(R u51 Z1763 51),Z2488⟩,⟨⟨(R Z551 u44 44),Z3735,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1258 121),(R u70 Z1935 70),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z717 71),Z4015,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,(R u110 Z2161 110),(R u120 Z2891 120)⟩,⟨⟨(R u51 Z902 51),Z4089,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1550,(R u110 Z2368 110),Z3296⟩⟩,⟨⟨⟨Z440,Z3579,Z440,Z440⟩,(R u70 Z1100 70),(R (R Z1825 u44 44) u52 52),Z2541⟩,⟨⟨Z580,Z3783,Z580,Z580⟩,Z1298,(R u7 Z1974 7),Z2758⟩,⟨⟨Z772,Z4033,Z772,Z772⟩,Z1440,(R (R Z2222 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨⟨Z959,Z4108,Z959,Z959⟩,Z1640,Z2387,Z3333⟩⟩⟩,⟨⟨⟨⟨Z161,Z3415,Z161,Z161⟩,⟨Z998,Z4133,Z998,Z998⟩,Z1701,Z2416⟩,⟨⟨Z480,Z3652,Z480,Z480⟩,(R u71 Z1152 71),Z1851,(R u51 Z2606 51)⟩,⟨⟨(R u6 Z638 6),Z3837,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1346 u59 59),Z2038,(R u120 Z2792 120)⟩,⟨⟨(R u65 Z835 65),Z4055,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1480 u125 125),Z2269,Z3158⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3479,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1039,Z4161,Z1039,Z1039⟩,(R Z1741 u66 66),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z516,Z3708,Z516,Z516⟩,(R u57 Z1226 57),Z1892,(R u120 Z2692 120)⟩,⟨⟨Z686,Z3875,Z686,Z686⟩,Z1384,(R u57 Z2081 57),(R u120 Z2835 120)⟩,⟨⟨Z876,Z4075,Z876,Z876⟩,Z1525,(R (R Z2328 u105 105) u125 125),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3546,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1073 6),Z1777,(R u57 Z2497 57)⟩,⟨⟨Z557,Z3756,Z557,Z557⟩,Z1269,(R u70 Z1944 70),Z2733⟩,⟨⟨(R u71 Z726 71),(R (R Z4019 u32 32) u96 96),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1422 u96 96),Z2185,(R u120 Z2896 120)⟩,⟨⟨(R u51 Z916 51),(R (R Z4093 u32 32) u96 96),(R u51 Z916 51),(R u51 Z916 51)⟩,Z1571,(R u110 Z2374 110),(R u120 Z3304 120)⟩⟩,⟨⟨⟨Z450,Z3599,Z450,Z450⟩,Z1110,Z1829,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3789,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1312,(R u71 Z1988 71),Z2762⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4037,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R Z1453 u61 61),Z2253,(R u121 Z2943 121)⟩,⟨⟨(R Z976 u52 52),Z4113,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1650 1),Z2392,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3427,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1002,Z4139,Z1002,Z1002⟩,Z1710,Z2421⟩,⟨⟨Z493,Z3661,Z493,Z493⟩,Z1158,Z1863,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3854,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1354,Z2048,Z2797⟩,⟨⟨Z847,Z4061,Z847,Z847⟩,Z1488,Z2274,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3491,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1048,(R Z1745 u66 66),(R u110 Z2462 110)⟩,⟨⟨(R Z524 u67 67),Z3715,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u57 Z1234 57),(R Z1902 u69 69),Z2701⟩,⟨⟨(R u7 Z697 7),Z3879,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1391,Z2126,Z2846⟩,⟨⟨Z884,Z4079,Z884,Z884⟩,(R Z1530 u96 96),(R u110 Z2359 110),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z421,Z3568,Z421,Z421⟩,Z1079,(R (R Z1797 u67 67) u115 115),(R u57 Z2505 57)⟩,⟨⟨Z569,Z3760,Z569,Z569⟩,Z1281,(R u70 Z1950 70),Z2742⟩,⟨⟨(R u71 Z732 71),Z4023,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1427 u96 96),(R (R Z2195 u44 44) u59 59),(R u120 Z2903 120)⟩,⟨⟨Z929,(R (R Z4099 u32 32) u96 96),Z929,Z929⟩,Z1576,(R u110 Z2379 110),Z3318⟩⟩,⟨⟨⟨Z457,Z3610,Z457,Z457⟩,(R u7 Z1122 7),Z1835,Z2570⟩,⟨⟨Z613,Z3803,Z613,Z613⟩,(R Z1320 u122 122),(R u71 Z1997 71),(R Z2777 u56 56)⟩,⟨⟨(R u1 Z798 1),Z4041,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1457,Z2257,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z980,Z4118,Z980,Z980⟩,(R u1 Z1659 1),Z2396,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,Z4124,Z989,Z989⟩,(R u65 Z1682 65),Z2409⟩,⟨⟨(R Z468 u66 66),Z3633,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u7 Z1130 7),Z1841,Z2580⟩,⟨⟨Z625,Z3817,Z625,Z625⟩,Z1330,(R u71 Z2004 71),Z2784⟩,⟨⟨(R u65 Z821 65),Z4048,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1466,Z2262,Z3097⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3445,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1025 u5 5),Z4146,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1724,Z2429⟩,⟨⟨Z503,Z3689,Z503,Z503⟩,(R u120 Z1196 120),Z1880,(R u120 Z2685 120)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3862,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R Z1373 u123 123),(R u57 Z2067 57),(R u51 Z2819 51)⟩,⟨⟨Z860,Z4066,Z860,Z860⟩,(R Z1502 u32 32),(R (R Z2299 u46 46) u61 61),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3512,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1057,(R u51 Z1752 51),(R u110 Z2473 110)⟩,⟨⟨Z538,Z3722,Z538,Z538⟩,(R u121 Z1252 121),(R u6 Z1918 6),Z2710⟩,⟨⟨(R u7 Z706 7),Z3884,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z2888 120)⟩,⟨⟨(R Z895 u66 66),Z4085,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1546,(R u110 Z2365 110),(R u120 Z3292 120)⟩⟩,⟨⟨⟨Z433,Z3575,Z433,Z433⟩,(R u70 Z1095 70),(R (R Z1820 u44 44) u52 52),(R u121 Z2531 121)⟩,⟨⟨Z577,Z3778,Z577,Z577⟩,(R Z1295 u58 58),(R u7 Z1967 7),(R Z2751 u125 125)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4030,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1433,(R Z2218 u105 105),(R u120 Z2909 120)⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4104,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,(R Z1583 u96 96),Z2384,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z993,Z4130,Z993,Z993⟩,Z1695,Z2413⟩,⟨⟨Z474,Z3644,Z474,Z474⟩,(R u71 Z1146 71),Z1848,(R Z2591 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3830,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1339,Z2022,Z2788⟩,⟨⟨(R u65 Z830 65),Z4052,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1477 u125 125),Z2266,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3469,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z4152,Z1034,Z1034⟩,Z1731,Z2433⟩,⟨⟨Z510,Z3699,Z510,Z510⟩,(R u57 Z1220 57),Z1886,Z2689⟩,⟨⟨(R u70 Z676 70),Z3868,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1378,(R u57 Z2076 57),(R u51 Z2824 51)⟩,⟨⟨Z872,Z4070,Z872,Z872⟩,Z1514,(R u110 Z2306 110),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3524,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1067 6),(R Z1768 u3 3),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z552 u44 44),Z3737,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1260 121),(R u70 Z1938 70),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z720 71),Z4016,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1416,(R (R Z2167 u105 105) u122 122),(R u120 Z2892 120)⟩,⟨⟨(R u51 Z905 51),(R (R Z4090 u32 32) u96 96),(R u51 Z905 51),(R u51 Z905 51)⟩,Z1552,(R u110 Z2369 110),(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3589,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u70 Z1102 70),Z1826,Z2547⟩,⟨⟨Z590,Z3784,Z590,Z590⟩,Z1300,(R u7 Z1976 7),Z2759⟩,⟨⟨Z778,Z4034,Z778,Z778⟩,(R Z1450 u61 61),Z2250,(R u57 Z2927 57)⟩,⟨⟨Z972,Z4110,Z972,Z972⟩,(R u1 Z1644 1),Z2388,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3417,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z999,Z4135,Z999,Z999⟩,Z1704,Z2418⟩,⟨⟨Z481,Z3653,Z481,Z481⟩,(R u71 Z1153 71),Z1852,(R u51 Z2607 51)⟩,⟨⟨(R u6 Z641 6),Z3839,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1347 u59 59),(R u120 Z2040 120),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z837 65),Z4056,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1481,Z2270,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3483,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4165,Z1041,Z1041⟩,(R Z1742 u66 66),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z519,Z3710,Z519,Z519⟩,(R u57 Z1229 57),Z1895,Z2693⟩,⟨⟨(R u7 Z691 7),Z3876,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1385,(R u57 Z2083 57),(R u120 Z2836 120)⟩,⟨⟨Z878,Z4076,Z878,Z878⟩,Z1526,(R u110 Z2356 110),Z3247⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3563,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u6 Z1074 6),Z1783,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z559,Z3757,Z559,Z559⟩,Z1274,(R u110 (R u70 Z1946 70) 110),Z2736⟩,⟨⟨(R u71 Z727 71),Z4020,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1423 u96 96),(R (R Z2191 u44 44) u59 59),(R u120 Z2897 120)⟩,⟨⟨(R Z919 u3 3),(R (R Z4094 u32 32) u96 96),(R Z919 u3 3),(R Z919 u3 3)⟩,Z1572,(R u110 Z2376 110),(R u120 Z3307 120)⟩⟩,⟨⟨⟨Z451,Z3602,Z451,Z451⟩,(R u7 Z1116 7),Z1830,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z602 u5 5),Z3791,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1317 u122 122),(R u71 Z1991 71),Z2770⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4038,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,(R Z1454 u61 61),Z2254,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z977 u52 52),Z4114,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1653 1),Z2393,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3432,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1003,Z4140,Z1003,Z1003⟩,(R Z1715 u2 2),Z2422⟩,⟨⟨(R Z495 u3 3),Z3663,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1163,Z1866,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R Z656 u46 46),Z3858,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1360,(R u120 Z2049 120),Z2804⟩,⟨⟨Z849,Z4062,Z849,Z849⟩,Z1490,Z2275,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨Z368,Z3501,Z368,Z368⟩,(R Z1051 u69 69),Z1746,(R u110 Z2463 110)⟩,⟨⟨(R Z525 u67 67),Z3716,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u57 Z1235 57),Z1905,Z2703⟩,⟨⟨(R u7 Z700 7),Z3880,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1395,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2847⟩,⟨⟨Z886,Z4080,Z886,Z886⟩,(R Z1531 u96 96),(R u110 Z2360 110),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z424,Z3569,Z424,Z424⟩,(R u70 Z1086 70),(R (R Z1798 u67 67) u115 115),(R u57 Z2506 57)⟩,⟨⟨Z570,Z3762,Z570,Z570⟩,(R Z1291 u58 58),(R u110 (R u70 Z1951 70) 110),Z2745⟩,⟨⟨Z735,Z4024,Z735,Z735⟩,Z1428,(R Z2196 u59 59),(R u120 Z2904 120)⟩,⟨⟨Z935,(R (R Z4100 u32 32) u96 96),Z935,Z935⟩,Z1578,(R u110 Z2380 110),Z3319⟩⟩,⟨⟨⟨Z459,Z3611,Z459,Z459⟩,(R u7 Z1124 7),Z1836,Z2571⟩,⟨⟨Z616,Z3806,Z616,Z616⟩,(R Z1321 u122 122),(R u71 Z1999 71),(R u120 Z2780 120)⟩,⟨⟨(R u1 Z804 1),Z4043,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1459,Z2258,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z981,Z4120,Z981,Z981⟩,(R u65 Z1670 65),Z2398,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3384,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z990,Z4125,Z990,Z990⟩,(R u65 Z1685 65),Z2410⟩,⟨⟨(R Z469 u66 66),Z3635,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1139 71),Z1843,Z2583⟩,⟨⟨(R Z627 u69 69),Z3818,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1333,Z2005,Z2785⟩,⟨⟨(R u65 Z824 65),Z4049,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1468,Z2263,Z3098⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3446,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1027 u5 5),Z4148,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1725,Z2430⟩,⟨⟨Z504,Z3690,Z504,Z504⟩,(R u120 Z1202 120),Z1881,(R u120 Z2686 120)⟩,⟨⟨(R u70 Z670 70),Z3863,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1374 u123 123),(R u57 Z2070 57),Z2820⟩,⟨⟨Z863,Z4067,Z863,Z863⟩,(R Z1505 u32 32),(R (R Z2300 u46 46) u61 61),Z3211⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3515,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1060 6),(R u51 Z1754 51),(R u110 Z2477 110)⟩,⟨⟨Z548,Z3724,Z548,Z548⟩,(R u121 Z1255 121),(R u6 Z1921 6),Z2712⟩,⟨⟨Z709,Z3885,Z709,Z709⟩,Z1410,(R u110 Z2154 110),(R u120 Z2889 120)⟩,⟨⟨(R Z896 u66 66),Z4087,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1547,(R u110 Z2366 110),Z3293⟩⟩,⟨⟨⟨Z434,Z3577,Z434,Z434⟩,(R u70 Z1097 70),(R (R Z1823 u44 44) u52 52),(R u121 Z2532 121)⟩,⟨⟨Z578,Z3780,Z578,Z578⟩,Z1296,(R u7 Z1968 7),(R Z2752 u125 125)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4031,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1434,(R (R Z2219 u105 105) u123 123),(R u120 Z2910 120)⟩,⟨⟨Z951,Z4105,Z951,Z951⟩,(R Z1584 u96 96),Z2385,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z994,Z4131,Z994,Z994⟩,Z1696,Z2414⟩,⟨⟨Z477,Z3645,Z477,Z477⟩,(R u71 Z1148 71),Z1849,(R Z2592 u122 122)⟩,⟨⟨Z633,Z3833,Z633,Z633⟩,(R Z1344 u59 59),(R (R Z2034 u8 8) u56 56),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z832 65),Z4053,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1478 u125 125),Z2267,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3470,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1035,Z4159,Z1035,Z1035⟩,Z1733,Z2435⟩,⟨⟨Z512,Z3701,Z512,Z512⟩,(R u57 Z1223 57),Z1889,(R u120 Z2690 120)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3873,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1379,(R u57 Z2078 57),(R Z2830 u56 56)⟩,⟨⟨Z873,Z4072,Z873,Z873⟩,Z1516,(R u110 Z2311 110),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3534,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1069 6),Z1773,(R u57 Z2493 57)⟩,⟨⟨Z554,Z3739,Z554,Z554⟩,(R u121 Z1261 121),(R u110 (R u70 Z1940 70) 110),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z721 71),Z4017,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1417,Z2170,(R u120 Z2893 120)⟩,⟨⟨(R u51 Z907 51),(R (R Z4091 u32 32) u96 96),(R u51 Z907 51),(R u51 Z907 51)⟩,Z1553,(R u110 Z2371 110),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3591,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u70 Z1103 70),Z1827,Z2548⟩,⟨⟨Z596,Z3786,Z596,Z596⟩,Z1306,(R u7 Z1977 7),Z2760⟩,⟨⟨(R (R Z786 u72 72) u96 96),(R (R Z4035 u32 32) u96 96),(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R Z1451 u61 61),Z2251,(R u57 Z2928 57)⟩,⟨⟨(R Z973 u52 52),Z4111,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1647 1),Z2389,Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3422,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1000,Z4137,Z1000,Z1000⟩,Z1705,Z2419⟩,⟨⟨Z484,Z3656,Z484,Z484⟩,(R u71 Z1155 71),Z1858,(R u51 Z2613 51)⟩,⟨⟨(R u6 Z644 6),Z3840,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1348 u59 59),(R u120 Z2043 120),(R u120 Z2794 120)⟩,⟨⟨Z840,Z4058,Z840,Z840⟩,Z1486,Z2271,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3486,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4166,Z1043,Z1043⟩,(R Z1743 u66 66),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z521 u67 67),Z3712,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1231 57),(R Z1900 u69 69),(R Z2697 u115 115)⟩,⟨⟨(R u7 Z694 7),Z3877,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1389,Z2086,(R u120 Z2840 120)⟩,⟨⟨Z880,(R (R Z4077 u32 32) u96 96),Z880,Z880⟩,(R Z1528 u96 96),(R u110 Z2357 110),Z3257⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3564,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u6 Z1076 6),(R (R Z1795 u67 67) u115 115),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z561,Z3758,Z561,Z561⟩,Z1275,(R u70 Z1947 70),Z2738⟩,⟨⟨(R u71 Z729 71),Z4021,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1424 u96 96),(R (R Z2193 u44 44) u59 59),(R u120 Z2899 120)⟩,⟨⟨Z925,(R (R Z4095 u32 32) u96 96),Z925,Z925⟩,Z1573,(R u110 Z2377 110),(R Z3313 u96 96)⟩⟩,⟨⟨⟨Z453,Z3603,Z453,Z453⟩,(R u7 Z1118 7),Z1832,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z610,Z3792,Z610,Z610⟩,(R Z1318 u122 122),(R u71 Z1993 71),Z2771⟩,⟨⟨Z792,Z4039,Z792,Z792⟩,Z1455,Z2255,Z3052⟩,⟨⟨Z978,Z4115,Z978,Z978⟩,(R u1 Z1655 1),Z2394,Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3437,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1004,Z4142,Z1004,Z1004⟩,(R Z1716 u2 2),Z2424⟩,⟨⟨(R Z496 u3 3),Z3666,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1164,Z1869,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3859,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1370 u123 123),(R u120 Z2051 120),Z2806⟩,⟨⟨Z854,Z4063,Z854,Z854⟩,Z1491,Z2276,(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3505,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1053 u69 69),Z1748,(R u110 Z2464 110)⟩,⟨⟨(R Z526 u67 67),Z3718,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u121 Z1246 121),(R u6 Z1909 6),Z2704⟩,⟨⟨(R u7 Z701 7),Z3881,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1403,(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z2858 u115 115)⟩,⟨⟨Z889,Z4081,Z889,Z889⟩,(R Z1533 u96 96),(R u110 Z2361 110),(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z425,Z3570,Z425,Z425⟩,(R u70 Z1089 70),Z1799,(R u121 Z2519 121)⟩,⟨⟨Z574,Z3763,Z574,Z574⟩,(R Z1292 u58 58),Z1958,(R Z2747 u125 125)⟩,⟨⟨Z739,Z4025,Z739,Z739⟩,Z1429,Z2203,(R u120 Z2906 120)⟩,⟨⟨(R (R Z947 u67 67) u115 115),(R (R Z4101 u32 32) u96 96),(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1579,(R u110 Z2381 110),Z3320⟩⟩,⟨⟨⟨Z460,Z3613,Z460,Z460⟩,(R u7 Z1126 7),Z1837,Z2573⟩,⟨⟨Z618,Z3810,Z618,Z618⟩,Z1322,(R u71 Z2000 71),(R u120 Z2781 120)⟩,⟨⟨(R u1 Z806 1),Z4045,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1460,Z2259,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z982,Z4121,Z982,Z982⟩,(R u65 Z1673 65),Z2399,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3385,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z991,Z4127,Z991,Z991⟩,(R Z1687 u105 105),Z2411⟩,⟨⟨(R Z472 u66 66),Z3641,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u71 Z1142 71),Z1846,(R Z2588 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3823,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1334,Z2011,Z2786⟩,⟨⟨(R u65 Z826 65),(R (R Z4050 u32 32) u96 96),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1471,Z2264,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3454,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1031,Z4150,Z1031,Z1031⟩,Z1727,Z2431⟩,⟨⟨Z506,Z3696,Z506,Z506⟩,(R (R Z1210 u72 72) u96 96),Z1883,Z2687⟩,⟨⟨(R u70 Z673 70),Z3864,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1375,(R u57 Z2072 57),Z2821⟩,⟨⟨(R Z866 u2 2),Z4068,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1512,(R (R Z2301 u46 46) u61 61),Z3231⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3519,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1063 6),(R u51 Z1760 51),Z2486⟩,⟨⟨(R Z550 u44 44),Z3733,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1257 121),(R u6 Z1924 6),Z2713⟩,⟨⟨(R u71 Z714 71),Z3886,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1411,(R u110 Z2156 110),(R u120 Z2890 120)⟩,⟨⟨Z898,Z4088,Z898,Z898⟩,Z1549,(R u110 Z2367 110),(R u120 Z3295 120)⟩⟩,⟨⟨⟨Z437,Z3578,Z437,Z437⟩,(R u70 Z1099 70),(R (R Z1824 u44 44) u52 52),(R Z2537 u115 115)⟩,⟨⟨Z579,Z3782,Z579,Z579⟩,Z1297,(R u7 Z1973 7),Z2753⟩,⟨⟨Z766,Z4032,Z766,Z766⟩,Z1439,(R (R Z2220 u105 105) u123 123),(R u120 Z2911 120)⟩,⟨⟨Z954,Z4106,Z954,Z954⟩,(R Z1585 u96 96),Z2386,Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3413,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z997,Z4132,Z997,Z997⟩,Z1698,Z2415⟩,⟨⟨Z478,Z3651,Z478,Z478⟩,(R u71 Z1150 71),Z1850,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3835,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1345 u59 59),(R (R Z2035 u8 8) u56 56),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z834 65),Z4054,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1479 u125 125),Z2268,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3472,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z4160,Z1037,Z1037⟩,Z1736,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z513,Z3707,Z513,Z513⟩,(R u57 Z1225 57),Z1890,(R u120 Z2691 120)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3874,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1383,(R u57 Z2080 57),(R u120 Z2834 120)⟩,⟨⟨Z875,Z4074,Z875,Z875⟩,Z1517,Z2317,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1071 6),Z1774,(R u57 Z2496 57)⟩,⟨⟨Z556,Z3754,Z556,Z556⟩,Z1263,(R u70 Z1941 70),Z2730⟩,⟨⟨(R u71 Z723 71),Z4018,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,Z2181,(R u120 Z2894 120)⟩,⟨⟨(R u51 Z913 51),(R (R Z4092 u32 32) u96 96),(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1555 u32 32),(R u110 Z2372 110),Z3302⟩⟩,⟨⟨⟨Z448,Z3598,Z448,Z448⟩,Z1105,Z1828,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z599,Z3787,Z599,Z599⟩,Z1307,(R u7 Z1978 7),Z2761⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4036,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R Z1452 u61 61),Z2252,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z975 u52 52),Z4112,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1649 1),Z2390,Z3339⟩⟩⟩,⟨⟨⟨⟨Z187,Z3425,Z187,Z187⟩,⟨Z1001,Z4138,Z1001,Z1001⟩,Z1707,Z2420⟩,⟨⟨Z490,Z3658,Z490,Z490⟩,(R u71 Z1156 71),Z1860,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3841,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1351,(R u120 Z2045 120),Z2796⟩,⟨⟨Z845,Z4060,Z845,Z845⟩,Z1487,Z2272,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3488,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z4167,Z1045,Z1045⟩,(R Z1744 u66 66),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z522 u67 67),Z3713,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1232 57),(R Z1901 u69 69),Z2700⟩,⟨⟨(R u7 Z695 7),Z3878,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1390,Z2117,(R u120 Z2841 120)⟩,⟨⟨Z882,Z4078,Z882,Z882⟩,(R Z1529 u96 96),(R u110 Z2358 110),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3566,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u6 Z1077 6),(R (R Z1796 u67 67) u115 115),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z563,Z3759,Z563,Z563⟩,Z1277,(R u110 (R u70 Z1949 70) 110),Z2739⟩,⟨⟨(R u71 Z730 71),Z4022,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1426 u96 96),(R (R Z2194 u44 44) u59 59),(R u120 Z2902 120)⟩,⟨⟨Z926,(R (R Z4097 u32 32) u96 96),Z926,Z926⟩,Z1575,(R u110 Z2378 110),Z3317⟩⟩,⟨⟨⟨Z454,Z3606,Z454,Z454⟩,(R u7 Z1120 7),Z1833,Z2568⟩,⟨⟨Z612,Z3801,Z612,Z612⟩,(R Z1319 u122 122),(R u71 Z1994 71),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z795 1),Z4040,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1456,Z2256,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z979,Z4116,Z979,Z979⟩,(R u1 Z1656 1),Z2395,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3441,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1013,Z4144,Z1013,Z1013⟩,Z1721,Z2425⟩,⟨⟨(R Z500 u3 3),Z3668,(R Z500 u3 3),(R Z500 u3 3)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R Z1874 u5 5),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3860,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1371 u123 123),(R u120 Z2054 120),(R u51 Z2817 51)⟩,⟨⟨Z856,(R (R Z4064 u32 32) u96 96),Z856,Z856⟩,Z1499,Z2294,(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3508,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1055 u69 69),(R u51 Z1749 51),Z2466⟩,⟨⟨Z527,Z3719,Z527,Z527⟩,(R u121 Z1249 121),(R u6 Z1912 6),Z2706⟩,⟨⟨(R u7 Z703 7),Z3882,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1404,(R (R Z2141 u44 44) u58 58),(R u120 Z2886 120)⟩,⟨⟨(R Z892 u66 66),Z4082,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1534,(R u110 Z2362 110),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z428,Z3572,Z428,Z428⟩,(R u70 Z1091 70),Z1800,(R u121 Z2522 121)⟩,⟨⟨Z575,Z3775,Z575,Z575⟩,(R Z1293 u58 58),(R u7 Z1962 7),(R Z2748 u125 125)⟩,⟨⟨Z746,Z4027,Z746,Z746⟩,Z1430,Z2214,(R u120 Z2907 120)⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4102,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,(R Z1581 u96 96),Z2382,Z3321⟩⟩,⟨⟨⟨Z463,Z3620,Z463,Z463⟩,(R u7 Z1127 7),Z1838,Z2577⟩,⟨⟨Z619,Z3811,Z619,Z619⟩,Z1325,(R u71 Z2002 71),(R u120 Z2782 120)⟩,⟨⟨(R u1 Z811 1),Z4046,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1462,Z2260,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z986,Z4122,Z986,Z986⟩,(R u65 Z1676 65),Z2401,Z3378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
