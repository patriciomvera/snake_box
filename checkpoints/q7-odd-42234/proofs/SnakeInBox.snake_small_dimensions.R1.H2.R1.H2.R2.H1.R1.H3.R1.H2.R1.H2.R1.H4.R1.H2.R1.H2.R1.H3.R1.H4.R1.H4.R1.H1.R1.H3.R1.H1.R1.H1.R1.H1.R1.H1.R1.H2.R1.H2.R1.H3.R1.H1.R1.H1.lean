import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2458207 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140754468700348) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 15704342533) (lf 125906229436579) (lf 125906229436579)) (lf 9445602263833815416992) (lf 68725718605901)) (node (node (lf 1302673) (lf 3260687) (lf 1302673) (lf 1302673)) (node (lf 1053944579064422562) (lf 2031761) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 57729796874309) (lf 123710025212113)) (node (node (lf 10268893331) (lf 3195197) (lf 10268893331) (lf 10268893331)) (node (lf 3959840787) (lf 17047224446) (lf 3959840787) (lf 3959840787)) (lf 5436465223) (lf 130857387704518)) (node (node (lf 2214846491) (lf 3506535) (lf 2214846491) (lf 2214846491)) (lf 855786745484361882) (lf 990910679573217428) (lf 69826438324327))) (node (node (node (lf 1089541) (lf 140203706269886) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 12482723847) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14161633475) (lf 121510733455517)) (node (node (lf 1319057) (lf 3244315) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 16644243480) (lf 11879686309) (lf 11879686309)) (lf 972888033719779464) (lf 1859683)) (node (node (lf 119307817394325) (lf 3457353) (lf 119307817394325) (lf 119307817394325)) (node (lf 103916265447603) (lf 138552693194836) (lf 103916265447603) (lf 103916265447603)) (lf 16040714443) (lf 59930565173323)) (node (node (lf 12819095703) (lf 3391859) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 15101272277) (lf 17114718383))) (node (node (node (lf 1630343) (lf 141304224555201) (lf 1630343) (lf 1630343)) (node (lf 92919941079177) (lf 15704342535) (lf 92919941079177) (lf 92919941079177)) (lf 117111478853827) (lf 1826911)) (node (node (lf 12013723795) (lf 3375401) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 102266661453876) (lf 7449600047) (lf 7449600047)) (lf 129206509461699) (lf 15504007331)) (node (node (lf 102814874558611) (lf 3195219) (lf 102814874558611) (lf 102814874558611)) (node (lf 170428463366166) (lf 128658162139236) (lf 170428463366166) (lf 170428463366166)) (lf 15101206729) (lf 1071986469458690250)) (node (node (lf 8264866511433774596240) (lf 3359103) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8523341883) (lf 136904298930377) (lf 140753462198480))) (node (node (node (lf 1679505) (lf 3449251) (lf 1679505) (lf 1679505)) (node (lf 58827831861283) (lf 1572881) (lf 58827831861283) (lf 58827831861283)) (lf 12027628456416746422278) (lf 14967070927)) (node (node (lf 117108525670547) (lf 3424565) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702697) (lf 123157785346106) (lf 11879702697) (lf 11879702697)) (lf 7315497029) (lf 125909316706469)) (node (node (lf 4093911069) (lf 3342687) (lf 4093911069) (lf 4093911069)) (lf 34638576115755) (lf 14698569923) (lf 15906726093)) (node (node (lf 12013887651) (lf 12080685108) (lf 12013887651) (lf 12013887651)) (lf 1144019321196232862) (lf 122610379350219) (lf 17181909176)))) (node (node (node (node (lf 548899) (lf 69826438225983) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 16912449541) (lf 125906229502117) (lf 125906229502117)) (lf 5570601027) (lf 53332555767837)) (node (node (lf 1433735) (lf 3277077) (lf 1433735) (lf 1433735)) (node (lf 7315234859) (lf 17046839422) (lf 7315234859) (lf 7315234859)) (lf 12101424440460528091144) (lf 123710025113761)) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 125357748158536) (lf 12550824099) (lf 12550824099)) (lf 6375989323) (lf 1071983720075411622)) (node (node (lf 4228112411) (lf 3359083) (lf 4228112411) (lf 4228112411)) (lf 68723570860085) (lf 14967054547) (lf 69826438324271))) (node (node (node (lf 565253) (lf 141304359002305) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 13422362631) (lf 127005338427555) (lf 127005338427555)) (lf 46734143692867) (lf 139103322218709)) (node (node (lf 1812111379) (lf 3277089) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 102265856147496) (lf 15906218149) (lf 15906218149)) (lf 58829174317131) (lf 6778806307)) (node (node (lf 7969822190145161576596) (lf 3244363) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447589) (lf 126458467762266) (lf 103916265447589) (lf 103916265447589)) (lf 8781650092566125297862) (lf 13355938164705535475786)) (node (node (lf 1318945) (lf 3539315) (lf 1318945) (lf 1318945)) (lf 106115557138605) (lf 15101272265) (lf 140203773485263))) (node (node (node (lf 110512261243017) (lf 17248821441) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 16912449543) (lf 97318121808009) (lf 97318121808009)) (lf 125908377182403) (lf 69825364451407)) (node (node (lf 29138736029715) (lf 3522857) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 119858847760436) (lf 16040468655) (lf 16040468655)) (lf 1053955576194228418) (lf 1876069)) (node (node (lf 120407194820755) (lf 3375445) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184565) (lf 128658296356966) (lf 136902151184565) (lf 136902151184565)) (lf 5704933443) (lf 1071985919098699946)) (node (node (lf 3422855203) (lf 3473791) (lf 3422855203) (lf 3422855203)) (lf 8523341855) (lf 9150593986187708924056) (lf 140753461969072))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 14227767313) (lf 102816082665643) (lf 102816082665643)) (lf 13893181639) (lf 140202699612319)) (node (node (lf 117110136316053) (lf 3359031) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460909) (lf 16644522042) (lf 12953460909) (lf 12953460909)) (lf 13758980293) (lf 1062975421309026468)) (node (node (lf 10805813403) (lf 3490145) (lf 10805813403) (lf 10805813403)) (lf 11584825526706189451290) (lf 51132995624981) (lf 130307900350637)) (node (node (lf 29139809902627) (lf 1572997) (lf 29139809902627) (lf 29139809902627)) (lf 106115691389105) (lf 999920078253867162) (lf 2072701)))) (node (node (node (node (lf 1597573) (lf 1720444884026638398) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1187847) (lf 1368103) (lf 1368103)) (lf 6644359235) (lf 68725718556701)) (node (node (lf 1695919) (lf 3293463) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 12886147096) (lf 4094009381) (lf 4094009381)) (lf 114912455614661) (lf 123709890896033)) (node (node (lf 1261025489527685128) (lf 3342661) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 33538661834789) (lf 138551887888456) (lf 33538661834789) (lf 33538661834789)) (lf 7449862223) (lf 57731139051561)) (node (node (lf 6375858207) (lf 3178861) (lf 6375858207) (lf 6375858207)) (lf 68723570810909) (lf 14564253847) (lf 16040943847))) (node (node (node (lf 1613957) (lf 17249067233) (lf 1613957) (lf 1613957)) (node (lf 1035923583015338118) (lf 14630469639) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55531042021443) (lf 139103053717709)) (node (node (lf 5570224147) (lf 3457315) (lf 5570224147) (lf 5570224147)) (node (lf 3288719399) (lf 119858042454056) (lf 3288719399) (lf 3288719399)) (lf 12175256455500821782594) (lf 7181459523)) (node (node (lf 1269787) (lf 3457357) (lf 1269787) (lf 1269787)) (node (lf 846777897163571348) (lf 139652607492186) (lf 846777897163571348) (lf 846777897163571348)) (lf 12396576851988690042896) (lf 131407546245347)) (node (node (lf 10625756950164884652048) (lf 3219847) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 139101174472861) (lf 14564270233) (lf 9372022478413690945710))) (node (node (node (lf 237585) (lf 3195139) (lf 237585) (lf 237585)) (node (lf 792726454291169416) (lf 10200743953) (lf 792726454291169416) (lf 792726454291169416)) (lf 125908377247941) (lf 123710025195727)) (node (node (lf 46731190542357) (lf 3260715) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 128654940913716) (lf 12819226791) (lf 12819226791)) (lf 1679437) (lf 57731139018789)) (node (node (lf 981871590655615122) (lf 3490133) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288604825) (lf 16644915306) (lf 106115288604825) (lf 106115288604825)) (lf 12470404363979179180050) (lf 59930565189677)) (node (node (lf 87650737709102135901454371) (lf 1106053) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200686117039) (lf 51133398278219) (lf 679987))) (node (node (node (lf 253969) (lf 3195149) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 15033171985) (lf 129205167038635) (lf 129205167038635)) (lf 127007486173379) (lf 1843297)) (node (node (lf 7822230218758660702340) (lf 3506487) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 434227) (lf 14228652116) (lf 434227) (lf 434227)) (lf 14832771277) (lf 13208364209916567371846)) (node (node (lf 10805813397) (lf 3424613) (lf 10805813397) (lf 10805813397)) (lf 105015911276715) (lf 1531270608053633044) (lf 15906676941)) (node (node (lf 55528357437477) (lf 14228168788) (lf 55528357437477) (lf 55528357437477)) (lf 106115557171377) (lf 1810525) (lf 208915598639164)))) (node (node (node (node (lf 1335443) (lf 140754603065566) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 11274616839) (lf 56628003282983) (lf 56628003282983)) (lf 13624713411) (lf 139103322218715)) (node (node (lf 270353) (lf 3490073) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 123155503644696) (lf 11879686315) (lf 11879686315)) (lf 114912455598217) (lf 9445746397716005191840)) (node (node (lf 101715094462601) (lf 3342663) (lf 101715094462601) (lf 101715094462601)) (node (lf 1387141674136125460) (lf 125358553464916) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 14966989007) (lf 1925227)) (node (node (lf 14966595743) (lf 3285391) (lf 14966595743) (lf 14966595743)) (lf 106115557187757) (lf 122060287918230) (lf 17114718439))) (node (node (node (lf 581639) (lf 141304224751841) (lf 581639) (lf 581639)) (node (lf 10920940888539839889416) (lf 15301640199) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 55531042086981) (lf 9298167940976811344028)) (node (node (lf 10403094675) (lf 3227941) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 128654135607336) (lf 4228243499) (lf 4228243499)) (lf 120410282221763) (lf 15369789635)) (node (node (lf 10404224882845128286226) (lf 3211601) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4228177943) (lf 16644833376) (lf 4228177943) (lf 4228177943)) (lf 15101206735) (lf 130307900334251)) (node (node (lf 123708011454623) (lf 3441021) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808194401632412) (lf 123709622493337) (lf 17248936145))) (node (node (node (lf 630813) (lf 3293443) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 12080021521) (lf 1400875) (lf 1400875)) (lf 8412670172896167501956) (lf 17114603743)) (node (node (lf 83418980732527781374738436) (lf 3211569) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 12886425658) (lf 1450033) (lf 1450033)) (lf 7315497035) (lf 13134550210374361710628)) (node (node (lf 1946378261) (lf 3440987) (lf 1946378261) (lf 1946378261)) (node (lf 864792845361676440) (lf 17047683198) (lf 864792845361676440) (lf 864792845361676440)) (lf 14295916691) (lf 68726792429613)) (node (node (lf 15235063971) (lf 10201636888) (lf 15235063971) (lf 15235063971)) (lf 864796144299262110) (lf 12765570287955625000986) (lf 1728691))) (node (node (node (lf 385055) (lf 3326221) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 15436226662) (lf 129205167022243) (lf 129205167022243)) (lf 1646665) (lf 1585320401457348640)) (node (node (lf 1677910035) (lf 3440955) (lf 1677910035) (lf 1677910035)) (node (lf 483379) (lf 15436611686) (lf 483379) (lf 483379)) (lf 15906611405) (lf 13208364209366475784230)) (node (node (lf 14832345237) (lf 3359079) (lf 14832345237) (lf 14832345237)) (lf 855787295844221098) (lf 121510599237781) (lf 139104127590605)) (node (node (lf 88255274378863047984037892) (lf 15033475168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9445602264933595545776) (lf 53332555816989) (lf 141304224522429))))) (node (node (node (node (node (lf 548871) (lf 139104060407996) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 15704563818) (lf 99517413531813) (lf 99517413531813)) (lf 1597507) (lf 68725718605853)) (node (node (lf 1433745) (lf 3293455) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 16912449553) (lf 1417261) (lf 1417261)) (lf 44535120437257) (lf 141302345490653)) (node (node (lf 10671562903) (lf 3277117) (lf 10671562903) (lf 10671562903)) (node (lf 12550840499) (lf 116561655005256) (lf 12550840499) (lf 12550840499)) (lf 6376005711) (lf 130857387704486)) (node (node (lf 4228128799) (lf 3539303) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 972894631594852500) (lf 61030076833871))) (node (node (node (lf 73733) (lf 141304359002361) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 12483354682) (lf 96218610196643) (lf 96218610196643)) (lf 15235375299) (lf 139103053766861)) (node (node (lf 1450129) (lf 3277083) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 138548666662936) (lf 12685025453) (lf 12685025453)) (lf 972891882211819656) (lf 6913040483)) (node (node (lf 119309428007061) (lf 3490121) (lf 119309428007061) (lf 119309428007061)) (node (lf 101716973740197) (lf 139652204838996) (lf 101716973740197) (lf 101716973740197)) (lf 14966972615) (lf 59930565173291)) (node (node (lf 14966579351) (lf 3424627) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 14564368585) (lf 140203773485287))) (node (node (node (lf 40134926082057) (lf 17249018081) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222823) (lf 15704580202) (lf 101716705222823) (lf 101716705222823)) (lf 125907571876035) (lf 69825498701915)) (node (node (lf 12013756563) (lf 3408169) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 12886376500) (lf 11879702699) (lf 11879702699)) (lf 129207314800843) (lf 15772442819)) (node (node (lf 120407060603027) (lf 3227987) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396149972701069334) (lf 16644866148) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 8265082710607389065360) (lf 1071986469458690218)) (node (node (lf 1335331) (lf 3383707) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 123709622395033) (lf 140753462198448))) (node (node (node (lf 1286277) (lf 3482023) (lf 1286277) (lf 1286277)) (node (lf 10994520702001000833058) (lf 1573009) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12027736546106338197510) (lf 17114587355)) (node (node (lf 117110136283283) (lf 3473717) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460911) (lf 125356808634426) (lf 12953460911) (lf 12953460911)) (lf 7315628109) (lf 129757741859012)) (node (node (lf 4093878293) (lf 3375457) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051498) (lf 14698569875) (lf 15906726061)) (node (node (lf 15235113123) (lf 12482723845) (lf 15235113123) (lf 15235113123)) (lf 106115691421881) (lf 122610379350171) (lf 140754200232120)))) (node (node (node (node (lf 9518817198302440767492) (lf 210015244632158) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 16912523388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6644342851) (lf 68725987057741)) (node (node (lf 1695879) (lf 3211543) (lf 1695879) (lf 1695879)) (node (lf 3288703013) (lf 92369177608216) (lf 3288703013) (lf 3288703013)) (lf 12101532526851584983048) (lf 141302345490593)) (node (node (lf 18143619768341) (lf 3178821) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824083) (lf 126457259802696) (lf 12550824083) (lf 12550824083)) (lf 7449731147) (lf 57731273498697)) (node (node (lf 6375596059) (lf 3391851) (lf 6375596059) (lf 6375596059)) (lf 68723570860077) (lf 14564352199) (lf 69826438291535))) (node (node (node (lf 1122437) (lf 17249067257) (lf 1122437) (lf 1122437)) (node (lf 783718705347707014) (lf 13422878792) (lf 783718705347707014) (lf 783718705347707014)) (lf 55530236715075) (lf 123709890928797)) (node (node (lf 3422724115) (lf 3359011) (lf 3422724115) (lf 3422724115)) (node (lf 15906349229) (lf 12886278184) (lf 15906349229) (lf 15906349229)) (lf 58829979623499) (lf 7181492323)) (node (node (lf 7969822186296669536392) (lf 3260747) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447573) (lf 128657491050586) (lf 103916265447573) (lf 103916265447573)) (lf 1712209) (lf 13355938164705535475754)) (node (node (lf 53328528793625) (lf 3252619) (lf 53328528793625) (lf 53328528793625)) (lf 106115557138589) (lf 16711950553) (lf 140203773485231))) (node (node (node (lf 6198790635083801870468) (lf 9482770506747171569856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 16912539772) (lf 101716168319113) (lf 101716168319113)) (lf 117111747322053) (lf 69825364451359)) (node (node (lf 46730922074131) (lf 3162411) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 123157382692916) (lf 11745452199) (lf 11745452199)) (lf 1053962173398221003) (lf 59930162520133)) (node (node (lf 120409073901723) (lf 3391829) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973658265) (lf 16644882534) (lf 101716973658265) (lf 101716973658265)) (lf 5704933395) (lf 1941613)) (node (node (lf 6644080675) (lf 3506559) (lf 6644080675) (lf 6644080675)) (lf 106115691405487) (lf 1794139) (lf 140753327751344))) (node (node (node (lf 1679517) (lf 3211529) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 14228267092) (lf 129204361732267) (lf 129204361732267)) (lf 127007486189767) (lf 17114587343)) (node (node (lf 117110136348821) (lf 3408183) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460905) (lf 138550948364346) (lf 12953460905) (lf 12953460905)) (lf 14832738507) (lf 129757741613220)) (node (node (lf 10537361557) (lf 3514795) (lf 10537361557) (lf 10537361557)) (lf 11584834533905444192282) (lf 46734814781461) (lf 139104127639757)) (node (node (lf 55528088969251) (lf 13422362629) (lf 55528088969251) (lf 55528088969251)) (lf 106115691389089) (lf 999920078253801626) (lf 68726792364093)))) (node (node (node (node (lf 1204359) (lf 141304358887647) (lf 1204359) (lf 1204359)) (node (lf 2751782947) (lf 1187975) (lf 2751782947) (lf 2751782947)) (lf 5570650179) (lf 105180088500219139439820828)) (node (node (lf 927837191354318982) (lf 3375385) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 109961363914776) (lf 7315234853) (lf 7315234853)) (lf 119310502125765) (lf 123709622460577)) (node (node (lf 1261025489527668744) (lf 3162439) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 33538661834773) (lf 139651399532616) (lf 33538661834773) (lf 33538661834773)) (lf 100949364644900102929465414) (lf 1621353597059760200)) (node (node (lf 10805829787) (lf 3195245) (lf 10805829787) (lf 10805829787)) (lf 11658617006051033448476) (lf 14161600663) (lf 17114718443))) (node (node (node (lf 73735) (lf 17249067201) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 14630838362) (lf 1384489) (lf 1384489)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 3422773267) (lf 3522851) (lf 3422773267) (lf 3422773267)) (node (lf 4228259887) (lf 123156577386536) (lf 4228259887) (lf 4228259887)) (lf 12175328513094859710530) (lf 7181459491)) (node (node (lf 50031738724379) (lf 3490125) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 125359358771296) (lf 828761849185206420) (lf 828761849185206420)) (lf 12396644407632502292496) (lf 131407546245323)) (node (node (lf 106113677910173) (lf 3375485) (lf 106113677910173) (lf 106113677910173)) (lf 139100905971885) (lf 16711884953) (lf 17248936173))) (node (node (node (lf 368657) (lf 3219847) (lf 368657) (lf 368657)) (node (lf 828755251310133384) (lf 10201735192) (lf 828755251310133384) (lf 828755251310133384)) (lf 7822338331541218279556) (lf 140202833862875)) (node (node (lf 46732801155093) (lf 3309867) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 16644472884) (lf 16040452263) (lf 16040452263)) (lf 5436448843) (lf 59930162274341)) (node (node (lf 981886983818403986) (lf 3539285) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136902151184553) (lf 138554169589866) (lf 136902151184553) (lf 136902151184553)) (lf 1745107) (lf 68726792478797)) (node (node (lf 11208532131) (lf 1187845) (lf 11208532131) (lf 11208532131)) (lf 140200686117023) (lf 51133398278171) (lf 203416228479026))) (node (node (node (lf 385041) (lf 3244301) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 15033573472) (lf 102816082649251) (lf 102816082649251)) (lf 15503777987) (lf 53332690051105)) (node (node (lf 7822230220957683957892) (lf 3522871) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 14631305306) (lf 3959857203) (lf 3959857203)) (lf 15906513101) (lf 13208364209916567371814)) (node (node (lf 12684894365) (lf 3457381) (lf 12684894365) (lf 12684894365)) (lf 105015911276699) (lf 12544200348022960848916) (lf 15906676909)) (node (node (lf 55528894308389) (lf 14630469637) (lf 55528894308389) (lf 55528894308389)) (lf 106115557105825) (lf 53332555817045) (lf 1711436585126035516)))) (node (node (node (node (lf 1597587) (lf 140754603065534) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 11275395112) (lf 6912548903) (lf 6912548903)) (lf 15235326147) (lf 123709890977949)) (node (node (lf 401425) (lf 3522841) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 125354526933016) (lf 11611234469) (lf 11611234469)) (lf 972891882211819716) (lf 9445746397716005126304)) (node (node (lf 119309428007063) (lf 3375433) (lf 119309428007063) (lf 119309428007063)) (node (lf 1387137825643986964) (lf 126458065109076) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16040730831) (lf 61030211084387)) (node (node (lf 10671579287) (lf 3309935) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 118761350283414) (lf 16040911055))) (node (node (node (lf 1122439) (lf 141304224751809) (lf 1122439) (lf 1122439)) (node (lf 10920940892388331929608) (lf 15301927012) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 97926090784102505085681668) (lf 9298167940976811278492)) (node (node (lf 12013707411) (lf 3309861) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 16644374568) (lf 7449468971) (lf 7449468971)) (lf 129206375243971) (lf 15369789603)) (node (node (lf 10404368998033204142098) (lf 3244369) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 170428463464486) (lf 138553498501216) (lf 170428463464486) (lf 170428463464486)) (lf 123709085556937) (lf 131407411962059)) (node (node (lf 106113677893785) (lf 3473789) (lf 106113677893785) (lf 106113677893785)) (lf 9298010295745849426076) (lf 136903762026697) (lf 17248936113))) (node (node (node (lf 9887797121271134814212) (lf 3326211) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831877675) (lf 12080783412) (lf 58827831877675) (lf 58827831877675)) (lf 1630279) (lf 15101321375)) (node (node (lf 86321931657363) (lf 3309873) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941189365801) (lf 109963645616186) (lf 26941189365801) (lf 26941189365801)) (lf 5436448837) (lf 13134568224772871192612)) (node (node (lf 4093878299) (lf 3490139) (lf 4093878299) (lf 4093878299)) (node (lf 1116994424494424216) (lf 139654889193596) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1794259) (lf 13429720636300764741676)) (node (node (lf 11476983971) (lf 11274616837) (lf 11476983971) (lf 11476983971)) (lf 1144019871287689390) (lf 12765570287955624935450) (lf 15168323762))) (node (node (node (lf 647199) (lf 3162383) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 15704342545) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120453701) (lf 12986944728738600452128)) (node (node (lf 2080579607) (lf 3506491) (lf 2080579607) (lf 2080579607)) (node (lf 417827) (lf 15705047146) (lf 417827) (lf 417827)) (lf 8707854109071898132676) (lf 131407143526599)) (node (node (lf 14832607389) (lf 3408231) (lf 14832607389) (lf 14832607389)) (lf 855787295844221082) (lf 119311307415701) (lf 139104127590573)) (node (node (lf 99517145063587) (lf 15301640197) (lf 99517145063587) (lf 99517145063587)) (lf 9445602264933595545760) (lf 51133398294605) (lf 139104127525053))))) (node (node (node (node (node (lf 286739) (lf 1153060608667254972) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 2031621) (lf 125905692598437) (lf 125905692598437)) (lf 4765294659) (lf 53332555767885)) (node (node (lf 1695889) (lf 3326223) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 16912621692) (lf 3020251173) (lf 3020251173)) (lf 57729259970569) (lf 123710025212065)) (node (node (lf 10671546515) (lf 3309885) (lf 10671546515) (lf 10671546515)) (node (lf 12148170915) (lf 119860189937736) (lf 12148170915) (lf 12148170915)) (lf 7449747535) (lf 127008761233574)) (node (node (lf 6375612447) (lf 3178857) (lf 6375612447) (lf 6375612447)) (lf 33539064504365) (lf 990909030104334484) (lf 61030076833839))) (node (node (node (lf 172037) (lf 17249067261) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 1572871) (lf 127004935774371) (lf 127004935774371)) (lf 8338874188302428700867) (lf 139103053766813)) (node (node (lf 1712273) (lf 3178785) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 139648178307096) (lf 15906250925) (lf 15906250925)) (lf 972891882211803272) (lf 7181475939)) (node (node (lf 6789122479188201341064) (lf 3162443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996995749) (lf 123159932829786) (lf 103915996995749) (lf 103915996995749)) (lf 16040714439) (lf 61030076801099)) (node (node (lf 14966841503) (lf 3473779) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 16711885013) (lf 131407411994831))) (node (node (node (lf 79791760533807327459983364) (lf 17249018049) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168335497) (lf 2031623) (lf 101716168335497) (lf 101716168335497)) (lf 117111747289283) (lf 69825498701903)) (node (node (lf 7748434236364146507923) (lf 3424553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 109963242962996) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 15772442787)) (node (node (lf 120409073885339) (lf 3277139) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288703145) (lf 138553766936676) (lf 106115288703145) (lf 106115288703145)) (lf 1728595) (lf 1071986469458493610)) (node (node (lf 2617548835) (lf 3408255) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 136904298930329) (lf 130857723101360))) (node (node (node (lf 1417349) (lf 3514795) (lf 1417349) (lf 1417349)) (node (lf 10994736874783114616866) (lf 13422362641) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13490512067) (lf 14967070879)) (node (node (lf 99516339658901) (lf 3506485) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766697) (lf 126456320278586) (lf 106114751766697) (lf 106114751766697)) (lf 100344827939109294114947140) (lf 129757741858980)) (node (node (lf 6241361941) (lf 3408225) (lf 6241361941) (lf 6241361941)) (lf 11584834534455804051482) (lf 1744981) (lf 139104127639781)) (node (node (lf 8338730055520019054755) (lf 12483338298) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691421873) (lf 121510733373595) (lf 16711876792)))) (node (node (node (node (lf 1204357) (lf 210015244632126) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 17046683653) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5033746499) (lf 68725987057693)) (node (node (lf 1433759) (lf 3227927) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 98966247473176) (lf 4094042157) (lf 4094042157)) (lf 12101532530700077023240) (lf 123709890961617)) (node (node (lf 1261025489527685140) (lf 3195205) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 837768498751226002) (lf 128656283091016) (lf 837768498751226002) (lf 837768498751226002)) (lf 6375989319) (lf 57731273498665)) (node (node (lf 4228112407) (lf 3441003) (lf 4228112407) (lf 4228112407)) (lf 68723570860061) (lf 14967054535) (lf 69826438291503))) (node (node (node (lf 1220741) (lf 141304358969569) (lf 1220741) (lf 1220741)) (node (lf 1035920284480454790) (lf 14227767303) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 46734412128323) (lf 139103322218701)) (node (node (lf 5570207763) (lf 3391779) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 109962437656616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979639883) (lf 6913024067)) (node (node (lf 7969822190145161576584) (lf 3293515) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996881045) (lf 16644784218) (lf 103915996881045) (lf 103915996881045)) (lf 53331750412361) (lf 13355929156955920744490)) (node (node (lf 53328528777241) (lf 3449251) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472885) (lf 15101272217) (lf 140203773452495))) (node (node (node (lf 7379382255801213173892) (lf 3162371) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 17046683655) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840344261) (lf 12913153249393756454942)) (node (node (lf 46732801122323) (lf 3195179) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 125356405981236) (lf 12819226795) (lf 12819226795)) (lf 1053962173263995074) (lf 59930162520101)) (node (node (lf 120409073868947) (lf 3424597) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614280873) (lf 138553901154406) (lf 136901614280873) (lf 136901614280873)) (lf 6107586627) (lf 68726792478821)) (node (node (lf 2886000675) (lf 3539327) (lf 2886000675) (lf 2886000675)) (lf 106115691405471) (lf 52233044189267) (lf 811091))) (node (node (node (lf 1679533) (lf 3227913) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 14630469649) (lf 102815948431523) (lf 102815948431523)) (lf 15503794375) (lf 17114587295)) (node (node (lf 6641530511650192507012) (lf 3424567) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7084346957107568115856) (lf 139650460008506) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906480331) (lf 1892455)) (node (node (lf 12684861595) (lf 3375461) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 1531274456545771588) (lf 139104127639725)) (node (node (lf 55528894275619) (lf 13422862408) (lf 55528894275619) (lf 55528894275619)) (lf 141300197744825) (lf 990912328639266970) (lf 208915598770268)))) (node (node (node (node (lf 1335431) (lf 141304358756543) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 10200743943) (lf 56627600613411) (lf 56627600613411)) (lf 6644392003) (lf 123709890978005)) (node (node (lf 1187857) (lf 3408153) (lf 1187857) (lf 1187857)) (node (lf 7315365933) (lf 116558433779736) (lf 7315365933) (lf 7315365933)) (lf 114912455614601) (lf 9445746397716005191888)) (node (node (lf 88520954929301) (lf 3211591) (lf 88520954929301) (lf 88520954929301)) (node (lf 29140480991253) (lf 119860995244116) (lf 29140480991253) (lf 29140480991253)) (lf 14027448523) (lf 1621353597059530792)) (node (node (lf 10805829783) (lf 3309933) (lf 10805829783) (lf 10805829783)) (lf 11658900734477227884572) (lf 14966907031) (lf 16040943823))) (node (node (node (lf 188423) (lf 141304358772929) (lf 188423) (lf 188423)) (node (lf 10920688686960707141640) (lf 15033171975) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55530505183301) (lf 9298167940976811344076)) (node (node (lf 5570256915) (lf 3178789) (lf 5570256915) (lf 5570256915)) (node (lf 7449485359) (lf 125355600674856) (lf 7449485359) (lf 7449485359)) (lf 120410416455883) (lf 15504023779)) (node (node (lf 50031738740763) (lf 3457359) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 126458870415456) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027448525) (lf 131407546245291)) (node (node (lf 106113677910169) (lf 3391869) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971869) (lf 123709622493385) (lf 16040960209))) (node (node (node (lf 630801) (lf 3227907) (lf 630801) (lf 630801)) (node (lf 828759099802173576) (lf 11274616849) (lf 828759099802173576) (lf 828759099802173576)) (lf 8412634141899923931268) (lf 123710025195679)) (node (node (lf 46732801187861) (lf 3522861) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 138550545711156) (lf 16040583343) (lf 16040583343)) (lf 5167996997) (lf 13134568226422340206660)) (node (node (lf 1286173) (lf 3359067) (lf 1286173) (lf 1286173)) (node (lf 136902151184537) (lf 139653681234026) (lf 136902151184537) (lf 136902151184537)) (lf 14698586323) (lf 68726792478765)) (node (node (lf 11476967587) (lf 1089553) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 52232909905995) (lf 1859795))) (node (node (node (lf 647185) (lf 3260685) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 15301640209) (lf 129204361715875) (lf 129204361715875)) (lf 15503843527) (lf 53332555735073)) (node (node (lf 7822230220957885309060) (lf 3359035) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557187619) (lf 15033958496) (lf 3557187619) (lf 3557187619)) (lf 14832738501) (lf 13208337187768711561254)) (node (node (lf 14832378013) (lf 3506533) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 1531274456545656852) (lf 16980484301)) (node (node (lf 55528894341157) (lf 14630821978) (lf 55528894341157) (lf 55528894341157)) (lf 106115288670369) (lf 53332555817037) (lf 141304224653533)))) (node (node (node (node (lf 1597603) (lf 140754602934462) (lf 1597603) (lf 1597603)) (node (lf 6912532515) (lf 12080021511) (lf 6912532515) (lf 6912532515)) (lf 13624729795) (lf 121510733455565)) (node (node (lf 663569) (lf 3162395) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 126454038577176) (lf 12684992683) (lf 12684992683)) (lf 7969930299079227113608) (lf 9445746397715736690848)) (node (node (lf 88520954912905) (lf 3408201) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464594523139899412) (lf 128657088397396) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13893198023) (lf 61030211084363)) (node (node (lf 12819095707) (lf 3482023) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 122060287819926) (lf 16040911023))) (node (node (node (lf 1237127) (lf 17249050849) (lf 1237127) (lf 1237127)) (node (lf 10920940892388331913224) (lf 15435874311) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 97926681079912863791333380) (lf 9298154428528259072156)) (node (node (lf 14161191059) (lf 3211559) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 138549740404776) (lf 4228243495) (lf 4228243495)) (lf 129207314784459) (lf 15772475619)) (node (node (lf 102815008792731) (lf 3342673) (lf 102815008792731) (lf 102815008792731)) (node (lf 170428463464470) (lf 139653010145376) (lf 170428463464470) (lf 170428463464470)) (lf 14027432137) (lf 131407411962027)) (node (node (lf 123708011454621) (lf 3506557) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808193998979228) (lf 119311307448473) (lf 17248919761))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 58827026554915) (lf 12482723857) (lf 58827026554915) (lf 58827026554915)) (lf 56629748359235) (lf 140202833862863)) (node (node (lf 99516071190675) (lf 3375413) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369121227842879504) (lf 116560715481146) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 7315529805) (lf 13134568226422339960868)) (node (node (lf 6241361947) (lf 3277149) (lf 6241361947) (lf 6241361947)) (lf 1531963) (lf 1728707) (lf 15906726117)) (node (node (lf 12013854883) (lf 11275378728) (lf 12013854883) (lf 12013854883)) (lf 1144019871287689374) (lf 12765561280206010400794) (lf 141303956054201))) (node (node (node (lf 647215) (lf 3211535) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 15704662122) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 57729259987013) (lf 1585320401457250336)) (node (node (lf 10256524826167014998022) (lf 3522875) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 417811) (lf 2031808) (lf 417811) (lf 417811)) (lf 1695823) (lf 131407143526567)) (node (node (lf 8117414157133615939732) (lf 3424615) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 121510330671253) (lf 9298226494919463764140)) (node (node (lf 125905424130211) (lf 15301910628) (lf 125905424130211) (lf 125905424130211)) (lf 9445602264933595480224) (lf 68725718605909) (lf 140754468831452))))) (node (node (node (node (node (lf 548883) (lf 2089087) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 2031749) (lf 125906229469349) (lf 125906229469349)) (lf 5033730115) (lf 68725987057749)) (node (node (lf 1302663) (lf 3227925) (lf 1302663) (lf 1302663)) (node (lf 4094009387) (lf 17046683665) (lf 4094009387) (lf 4094009387)) (lf 12101532530700077023300) (lf 141302345490649)) (node (node (lf 711652314142883974) (lf 3350935) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170899) (lf 123158724870216) (lf 12148170899) (lf 12148170899)) (lf 5302214727) (lf 130857387475110)) (node (node (lf 2080595991) (lf 3228009) (lf 2080595991) (lf 2080595991)) (lf 33539064504349) (lf 990910679573102740) (lf 69826438324303))) (node (node (node (lf 303109) (lf 141304359002337) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 1572999) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 123709890928845)) (node (node (lf 1204243) (lf 3211553) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 98967321215016) (lf 12684992677) (lf 12684992677)) (lf 1663051) (lf 6778806339)) (node (node (lf 7969714099905612644488) (lf 3195211) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99517816152213) (lf 125358956118106) (lf 99517816152213) (lf 99517816152213)) (lf 16040845519) (lf 61030076801067)) (node (node (lf 8191210140627843104918) (lf 3506547) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 14564368537) (lf 131407411994799))) (node (node (node (lf 79791760605864921497911300) (lf 141303956119745) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222821) (lf 2031751) (lf 101716705222821) (lf 101716705222821)) (lf 125907840311491) (lf 69825498701855)) (node (node (lf 1220629) (lf 3457321) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 116560312827956) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 8634112179769926238370)) (node (node (lf 102815008776339) (lf 3342675) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288703129) (lf 139653278580836) (lf 106115288703129) (lf 106115288703129)) (lf 6107603027) (lf 1062978719843958954)) (node (node (lf 2885984291) (lf 3441023) (lf 2885984291) (lf 2885984291)) (lf 8523341871) (lf 136903761928345) (lf 1153052362329948336))) (node (node (node (lf 1679493) (lf 3547567) (lf 1679493) (lf 1679493)) (node (lf 10994736881380318609451) (lf 13422960712) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127007083520195) (lf 140202699612367)) (node (node (lf 117108525703317) (lf 3522869) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686313) (lf 128655343566906) (lf 11879686313) (lf 11879686313)) (lf 14027432139) (lf 125909249589412)) (node (node (lf 6241624093) (lf 3440993) (lf 6241624093) (lf 6241624093)) (lf 11584834534455803985946) (lf 51132995625029) (lf 130307900350669)) (node (node (lf 1351717) (lf 1572869) (lf 1351717) (lf 1351717)) (lf 141300197744829) (lf 999920078253867210) (lf 140754200232120)))) (node (node (node (node (lf 1335429) (lf 210015244501054) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 17046741118) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5570617411) (lf 68725718556749)) (node (node (lf 1695903) (lf 3277079) (lf 1695903) (lf 1695903)) (node (lf 7315267629) (lf 102264782405656) (lf 7315267629) (lf 7315267629)) (lf 12101532530700077006856) (lf 141302345474265)) (node (node (lf 1261021641035644936) (lf 3227973) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1482805) (lf 16644636744) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 57731273269289)) (node (node (lf 6375596055) (lf 3457387) (lf 6375596055) (lf 6375596055)) (lf 68723570810925) (lf 14967054487) (lf 13503516619794991923246))) (node (node (node (lf 1351813) (lf 141304358969537) (lf 1351813) (lf 1351813)) (node (lf 1035923583082487942) (lf 14228185172) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 55530505150531) (lf 139103322218653)) (node (node (lf 1812127763) (lf 3424547) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 116559507521576) (lf 1433647) (lf 1433647)) (lf 58829979607107) (lf 6913024035)) (node (node (lf 7969822190145161560200) (lf 3342667) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 846777897163571364) (lf 138553095848026) (lf 846777897163571364) (lf 846777897163571364)) (lf 53331750395977) (lf 13355938164155175485482)) (node (node (lf 10625473221738958618640) (lf 3187075) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139101174472877) (lf 16711885001) (lf 140203773452463))) (node (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 828759099802173604) (lf 17046757502) (lf 828759099802173604) (lf 828759099802173604)) (lf 125908377215173) (lf 15101321435)) (node (node (lf 29139004497941) (lf 3244331) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 126455917625396) (lf 16040452267) (lf 16040452267)) (lf 1053962173398212802) (lf 59930430971941)) (node (node (lf 837756402579759250) (lf 3473749) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614280857) (lf 139653412798566) (lf 136901614280857) (lf 136901614280857)) (lf 6107586579) (lf 59930565189709)) (node (node (lf 6644129827) (lf 1089543) (lf 6644129827) (lf 6644129827)) (lf 140200686117051) (lf 52233044189211) (lf 811059))) (node (node (node (lf 918828892453732484) (lf 3178765) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 14630920282) (lf 129204227498147) (lf 129204227498147)) (lf 13893165251) (lf 9371954918371161129118)) (node (node (lf 7822122132367603810436) (lf 3473719) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 13423345736) (lf 1466419) (lf 1466419)) (lf 14027432133) (lf 61029942616103)) (node (node (lf 14832345243) (lf 3391845) (lf 14832345243) (lf 14832345243)) (lf 103916399648923) (lf 1531274456545771540) (lf 16980484325)) (node (node (lf 29140078370853) (lf 14227767301) (lf 29140078370853) (lf 29140078370853)) (lf 106115691323553) (lf 999919527894007962) (lf 208915598770236)))) (node (node (node (node (lf 1597575) (lf 140203773386943) (lf 1597575) (lf 1597575)) (node (lf 3154452519) (lf 10201653272) (lf 3154452519) (lf 3154452519)) (lf 13356277955) (lf 123709890977997)) (node (node (lf 139273) (lf 3424537) (lf 139273) (lf 139273)) (node (lf 90673421238059478307651620) (lf 119856968712216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119311039013061) (lf 8302034753247350751392)) (node (node (lf 101715094462613) (lf 3227975) (lf 101715094462613) (lf 101715094462613)) (node (lf 1387141674136125476) (lf 123159530176596) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 14027448519) (lf 1621353596925313064)) (node (node (lf 12819112095) (lf 3342701) (lf 12819112095) (lf 12819112095)) (lf 106115557187765) (lf 122060287918278) (lf 16040943791))) (node (node (node (lf 319495) (lf 17249050873) (lf 319495) (lf 319495)) (node (lf 10920940892388331929636) (lf 15033491552) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 55531042054213) (lf 8265136760400524181660)) (node (node (lf 10134659219) (lf 3195173) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 126455112319016) (lf 3154468903) (lf 3154468903)) (lf 129206509478091) (lf 15772459235)) (node (node (lf 50031738707987) (lf 3178833) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 128657893703776) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448521) (lf 130307900334283)) (node (node (lf 123705863954585) (lf 3416479) (lf 123705863954585) (lf 123705863954585)) (lf 7084401006900703232156) (lf 136904298930389) (lf 16040960177))) (node (node (node (lf 368669) (lf 3260675) (lf 368669) (lf 368669)) (node (lf 828759099802157192) (lf 11275477032) (lf 828759099802157192) (lf 828759099802157192)) (lf 8412670172895966150788) (lf 15101321423)) (node (node (lf 83417800140907063963435012) (lf 3178801) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651750) (lf 139650057355316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241755211) (lf 13134568226422340206628)) (node (node (lf 2214830107) (lf 3391835) (lf 2214830107) (lf 2214830107)) (node (lf 136901614182553) (lf 16913465468) (lf 136901614182553) (lf 136901614182553)) (lf 14295916739) (lf 68726792429645)) (node (node (lf 12013838499) (lf 1187973) (lf 12013838499) (lf 12013838499)) (lf 140200551866527) (lf 12765570287955625001034) (lf 1859763))) (node (node (node (lf 253959) (lf 3293453) (lf 253959) (lf 253959)) (node (lf 129205167055019) (lf 15302008932) (lf 129205167055019) (lf 129205167055019)) (lf 8486430125394151096454) (lf 1585320401457348688)) (node (node (lf 1237015) (lf 3391803) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 15302393956) (lf 3557187603) (lf 3557187603)) (lf 15906480325) (lf 13208364209916567142438)) (node (node (lf 12684861589) (lf 3539301) (lf 12684861589) (lf 12684861589)) (lf 102816351084699) (lf 121510599237829) (lf 16980484269)) (node (node (lf 88253503491431971867082756) (lf 15033171973) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7121298999747529801888) (lf 68725987057755) (lf 141304224653501)))) (node (node (node (node (lf 873787397950718084) (lf 1153061708313116862) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912598055) (lf 12080701492) (lf 6912598055) (lf 6912598055)) (lf 15235342531) (lf 139103053766869)) (node (node (lf 1187977) (lf 3195163) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 128653061865496) (lf 15906218155) (lf 15906218155)) (lf 936859236700815496) (lf 9445746396616225063072)) (node (node (lf 101715631349909) (lf 3424585) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387141674136010772) (lf 16644735060) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14966972619) (lf 61030211084331)) (node (node (lf 14966579355) (lf 3359091) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 122059885166742) (lf 17114718415))) (node (node (node (lf 1368199) (lf 17249050817) (lf 1368199) (lf 1368199)) (node (lf 101716168335525) (lf 15436144742) (lf 101716168335525) (lf 101716168335525)) (lf 112713432342723) (lf 9298167940976408625308)) (node (node (lf 10403111059) (lf 3309863) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 139649252048936) (lf 7449468967) (lf 7449468967)) (lf 120410416439491) (lf 15504007363)) (node (node (lf 120407194837147) (lf 3162451) (lf 120407194837147) (lf 120407194837147)) (node (lf 170427658059798) (lf 126459138850916) (lf 170427658059798) (lf 170427658059798)) (lf 15101206733) (lf 129207851638955)) (node (node (lf 123708011454617) (lf 3539325) (lf 123708011454617) (lf 123708011454617)) (lf 1564735) (lf 136903762026649) (lf 15906513073))) (node (node (node (lf 1417361) (lf 3416479) (lf 1417361) (lf 1417361)) (node (lf 58827831894059) (lf 12483436602) (lf 58827831894059) (lf 58827831894059)) (lf 56630151028807) (lf 140202833862815)) (node (node (lf 117108257235091) (lf 3391797) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783081) (lf 119859250413626) (lf 106114751783081) (lf 106114751783081)) (lf 6241755205) (lf 130307497681093)) (node (node (lf 2214830101) (lf 3318163) (lf 2214830101) (lf 2214830101)) (lf 33539064487963) (lf 1728659) (lf 16980484331)) (node (node (lf 15235080355) (lf 12080021509) (lf 15235080355) (lf 15235080355)) (lf 1144019871287591070) (lf 12765570287405265141786) (lf 17181909208))) (node (node (node (lf 9961593105864873607174) (lf 3244303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064430763) (lf 2031633) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 57729796874311) (lf 1585320401323032608)) (node (node (lf 87421443301523) (lf 3178813) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959840803) (lf 16913006716) (lf 3959840803) (lf 3959840803)) (lf 5436465227) (lf 131407143297191)) (node (node (lf 1302559) (lf 3457383) (lf 1302559) (lf 1302559)) (lf 846779546229620890) (lf 990910679573217476) (lf 1957999)) (node (node (lf 125905692565667) (lf 15436128358) (lf 125905692565667) (lf 125905692565667)) (lf 9445602264933327044768) (lf 51133398294557) (lf 140754468831420))))))
set_option maxRecDepth 524288 in
private def p2458207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96c13085d90bae04cc09b84af09562dda693c41909d2115a692c5550bd1314641f8d23183a1dd46284d2390021ffc3198c929a431a8c3528b4b0f222d4268fc7f1136621a44e08b6e992b14fc64a4d1d8182041a60ec3b11839346e27984ef0dc534662ad85530c79345e3ce82290e05344e6898d158c5a1de43fe4d1398b61ff43ff862f183934465d584c699b311d466c4d0f89f201bc317877c9a1b13d42294d0b803a11cc38087050f3a08aa684c5ab1665341e2d785ab160d341627a84569a071e743e44d018142029453985ab0d3933fe01e80410b3d33d602f8061014a1df43e54cf199e21de43bd8cf499fb33ec67b80a3014a299c3e587110ede29da67dc02f006227b4387871113fe27f467cc6b50dcd33de67887770eea33d65c5806f19e70ec44004cf18ffa1ffc1d78b8a99df010c0894ced8b4a2c8a675cce916161c4455b4ce98e161c345564ce7832a06841fe4b8b8c4a2e2a4c4c5210a2a1f222eac7f3136621a44c4899f0e5217543e94ce58b861a72671c6570d2931e60ba84f918f1338622186e699bf1f2c16487c099bb0b9412b4cdb8446094a490c99d124133663cd870099af1d2c3714cd5889e161a669ca010e9a27ea668c2a700dd333e1a787e0999b1fb4665cc05136533263c98bae998f16cc3ef4cc593721fb2661c9c312d933061a78cbf8b661f9265ecbc512d932ee10386e4920326c44804cb98eee32de1d987fe99570ed41d98caa996b1adc3ed4cb38d6e32c63ae86e48a0b140c282486390c62812657c345189d32b61a28c2899571dd40374c598052009462c4ca786060e5c1974885868a0bac1fb485d80fe21744424c7f87120d9248dc9791386246a61cc7d70e852fbe460823890cb156c63f48639872329c2d585a513ee27bc4f3886513a600a40138025004215d42f88607141220043fe8383075a0ec41d7874b13be01bc18f87790ae2238c4fd87cd10c625cc36d486592a2219447287e117de0d24654c2f113bd329e61c87de994b105c23b4ca38f16202a650c3a31005327e0a6838091931dc4037486790ce2322462c9ad11893276602896c993732443f84c99889e1b8a64bc7750f9532563b887ca99271dd463c4c9190c22382647c8611299323635186f099171a8c37a4c8998f6230a643c66b190b1eb440c4c8388da1c02610c81b184220725c6c2d1012523fe5c689c08a0b1414405439591fe0e52640c3490fc5237e4db88de97df009c0128bee98ff193c2cc4c7d923a31ee4db896e98f31ddc0374c778eda230244cc96b11312fa65f4880c98eb1e0437c489d935e2272639c80f0a222032638c5f107062002637c55b0cc617a2636c659103931ae181837a98d301fc09d887d113f26c444f4c6788a201ba632c8e30472231e43188c698c71f4c630c8dd1386267a62fc661098617ba62ec4450afd316e3bd806e98b3181c2ba4c57905e31561a987e098a71e6440d4c518c621ff2627c2eb07fd31364db89b4989716ac42387de9893301446e4c478b4a1f8a5efc029004a2f7a622c5a50fbd310e2d5882d0fbd31062d287e4987f0d243f04c3d8b4a154c2cd4c3b8b5e1f7a61cc84513cd30de3b688dc986b0f3c5b84c3390be25ea618c6410b3130be2a985a10cb21662616c6650b3d30ae1d187fe98530bac2004c27898a17ba612c86711cd308e1a98bfc984319b43d08092983f1dbc3e54c1d875e01ba60dc86512a130662b88c1792e626744a74c158636304e4a88c1192d62392607c35317c9303648e8c0b936e252a604c34d0fc9301e5cb88e2980b270c4e04c0385d6093a600c7d7065d2ffe2fb87f097fb0bac12a4bfb88be1bc25f7cbef0fc12fe61b188f590d223d25fbc027004a0c6a5fac46d17b92fce22d8bdc97e3113c2524bef86920c6c4ef492390ca248a5f6c7650ffd2fae2dd87de97d326b44e34be786922f9642287e097c711b438249179356245a5f0c6ab0fa52f7e2a3857097bb154c2d1859a97b71e643e448d780fe21ec42788d705b92f662a389ee97af0eb42004bd58b562f4e42187de97a30eb43ff4bcf88da16bc38287d50b352f3645188d1933223425e5c2f307120c5a5e4c2f104360c6c37a8bc791ba2f164e18978978710dc36c4bc18d461b5a5dfc5470fa52eae2758baa924b154c2d28598921724944d7890a977b1b9c37284f70ee601ba5ddc6e70dca13dc2294bb18a4a2ec25dcc2790e912ede3c88748976b1a943a687289767270c4c44bb185aa024a5d7c82b10312eb6360801e975713b43fe4ba987ae0f540494ba78f3e209440c4ba586761bcc5d1c8ef174326744bf4b9f843a087c5b4cb6900152e760bd837a97370dec0d285e8973305342f44b9790c625ca5cac4370ad92e4e10d833a972319a43338092971f217c46f8318971b21a44a44b75801607d45ba4b8b8c4601ba5c4c3a70ed52e1e184830b003d2e163a18749055613b40374b838b62166a5c0c87d16ff016c429c85310e12136426800a96fb1b0c262874696f71b0c362801e96f303545bbc00b16eb016c42689af10dd2dce4d7884c8edb270c474476b8eda1dac0374b7186060e5c1bd4b6f878220325b6c46d0b2d2dae21b8b0696d301fc42889b110f92d9e43e807e90c321844dc4b65883610643a04b638aba157c00f4b61844a1c125afc14f001a01ba5aec02d017205ac0a7808100dd) (ReplayFast.packedGroup 6 0x29405183350ff21f2a474c96d12e6270c4ce88e9129e15b43e8833c9a83156c2cf85b30102284c04280611bf52eb60428061175a1af46bc47f595022fc42d7873b142602146a0841f0fe93506680855b012a1f6c6a085ef1bea0dcc1b78a810e76028c050883707fa298a6a0c73b15022fc42d78a13010a10743fac7f508ed225e4d6889697e32a0439d88371b4526d66fe89c891db20ec3ef473b8e762a0402e80610b4a16ac31f473b950a2a04680855b012a17c42cc80f71bc2383452d873b136a297c6df89b9135a23b45f88a891a820efc40e882f14c52fc652f8dbf137226b447682f1170f0f0419e49b59a0202542ad85990b2e028c05089d714262e1c20e84170bde160c1b783731b7a0fdc531473b8be234045408a85012a156c2cc8de11c1a165c05280a30106017c4eb8a13010a018439d81010fb62eb45bd841f08ee2fc43be89b50f621f124daca811b8e1f7a479c8450fbd1cee52d82f10ab6166407b80a3013e020c040805f13ae284c0428061020e02fc39d8a891c120cf447588f3136e24244da89cd1b7e1fb43f8880d14be1d2c1c1877f1b9637e46ed4e09810a0184704473b8ab6166405f80190fb635e42f786b70d7a1cec10782311032094441783590fc938367068a809c130efc1e08e0914bd38365318e0b908a3202704cdcb07021f6c703c73f0bdd378604a8a81014a028402e80611bc218fa4e0c6a30e1a270248fc9ad123d37362d18dcc9c0b058433c4e038d561e046af4e0181c60cc26ffc90911e5376e3ed87410e8613140f08dda8feb34042ad80950106017c4eb8a13010a018423987f50fb62e1c6fa85ef09921d7c3c8874303c209ea3fac6fb0fe937f65d086f09bf7041c6bcc01b017e35e26fcc5ef0e7e0dfa6fbc7d71a02020c02f89d714260efc6fb8a890782297c531839d06f60de40a681e316f609f26fbc3bf012a371c40e4df581020174061c0c3029d37ce1a883f69a0334045404df1904a1e6440c4def88ee006c00e841f1bbb0c343ed4d019bba34043ef4ded8efe217a6aec0a3014235726eec8371bb937ae6cd880a9bbb02540528d0101420174030863b1bba1a726f4c0a501461d2c3a687c50f2229f26f3c2250e05379652b821b1bc7010c11c4de190861a726efc303196937764218a8097e3029404f8bf09bb72e1c13d4d718ede02940518d709a73154c2cb4d01812a34e4338868f1a022a026c3c3ad1b0d376635a82070dcd30464a88c110631375e213856c97af028c050834917ad37563b689489ba71a9436b487f90fe01fa69cc05d00c234e431b4dd18efe1f1a6e7cd1d0fb525a64b589689b9b154c5b64dcb803605346bc4dc981ee0cf26e3c82b150137162a287da9b871d2c3724dc1814602841fb8815080136fe1c487f09b771d043eb837a96e7002c5b988a4812b36ec04a8c451501352e3518d4a9b7b02045098117016e041a6ddca811b7321145314db781d204ba6dacccb0fe136ce3f68db19996202a6d7cc4d12c936b617883169987031c661497991d225e419d8d938de60efc3bf881a9af723144b34cc3884e160a60fc1f3178121a666188e8812b018402e80950cb2198c31b40959b2619044348094938307cc36c473d8e7a0e02434c75f014a028c6bd87ca812b29f4544809510161dfc42f8a808feb029405187c90fea1f1242fc0a5014620dc3e44095814a028c4e089c510d2217c4b68a81106e025460f8a76812b1a9438c8d730fbe02546a286da9b57029404f8da988da16bc2514da78b5e1f926d2c0d30635368e3ef8a809b430bc4619c21b0fa61bcc61989a09b3f271c6cec9ad11d9366e4e38d99935a25f26cbc1f3062e301c5e14d958d7a1d026c9c06100ba18fc327863c9b23017c4eb81d70415363e6a4833b134226dc4754d8d90d2267c3e94d8b8032006c3634bad9426275c35f8bac9b130bc418c4d8787460f626c2c0a501461e4c3af87c69b071dfc3e24d8183b21f6a64ecc9d0dad35fe1a687e09a5b029404f87111a5935f630c88009af720dc5404d79899217ba6bbc8250ffd35d641287fc9ae70294051874b0e9a2a146b8c8370f9535be3d887c89adb1e043784d639ac6298a6b5cc8f0fe535a64a48d6790d2267c6a44d658b5629ca6b1ca811ac60d4c1a48a5703e6296a6b1cbe51501358617c833c9abf086c379486190c225c26aec3bf07820ff41ce8a5e9ab71e043794d59886a1b526abc83d0ff9025604a8a809aab181c3f64d53907a20126a8c83f1009353e3a687ee9a97086c37a4d4781f2043a4a5c5490a962dda04acd4714ae07ac0f8896f129629f43528d450b5e16cc2d28a6714a629ac38886d50e961d343a78a851a9617c42ba856d0a9202526a6c8370fc1224e47489c31125025650889d3012a032c0688b769a9720dc3fe4d4985f21f4a6a3c1e70146027c540825706a6298a6a2c5af0b4a299c21b8a6a97d30cec5f488ec90a326c44284b81970201fa5edc0a50146018402f879917b6350e3be87c49a830bc419e4d3f8e5e1cac26c84b09a7b0d3412b4d3b8b5e299a69cc5a5150134de0648b9e97b70294051882517b534d632085e890df21bc02d4d318c82190c6984d3381a615ba698c5e714dd213e60c86d4909b213c4264d2f81a60c62696c49f14cd34ae21b8c5f8daa305c2b6499b8ab6317a3c7c07f0f1e220c4af899a9a53)) (q (ReplayFast.packedGroup 6 0x1d2c3fd87750c6e05e419a81e7175a1b5c21b896d1ace2b6a556cceb1baa20ac6ba880119561d2c3f08359076a324c4f689e513ea0be46c24973905617c46ba880119561f841ac83b5192627e42f989f4864320ac3368819034224946648d45174e2ea41df85771a0230ec69b85990b3e16cc22d8477083e1f6c17789731aee0c843f0497f8ada303424549738efe1d2c3b787e1069a25fc6ea8ceb155a25cc58d8b0b153a10dc02186d518fa122a556cceb155925fe59f8b0916822ad4355870f12e7086c5bd86f08aef2e9c6a2882b0cc6156c40e8819199233fc3d08093033a06842f485ef0b3e188c4bf43e59a022e9c4158c3b1a8a0c3c1f286630ab6207440c8cff17521e8404981a11a6d0f961878d01105630ec1f289731a22005400b89d114761dbc3f087df0ffa35dc2d285ab02f634342bb83a50c6e1bac278820b048e1f2a688cba71a8a20ac6108d0107ca25cc5d3882b187635145d489710aee16942d988011aee17c43b78b3f164e2d045718b191536151c35582f312a3034c4a8856e9a032e9c6a2882b0f3237c43ef881b0cda16343838b8d807e2e321f2cba71a8a20ac3af87931aee206c1f2836d17521d1400b8d1092e720ac6228dd5174e20ac61d8d4512e61d2c3fe8d770be215dc6fe82f11a0228ac5198a2f086e31be2a3856d12a325445df896b134d25ce5d3882b187635144b98c6f1bfb1e841ea881a98df0bc46fc8d0092e720ac61d89710aee31bc2d988010be21f841a98972974f19ac5d3497395e225cc577870b15f125ce6ea89731bf710dc57749738daa25cc4ce894f0ada15d42a380d3152d37e66ea8a3f145628cc5178df78e163612637c9710b4a20ac61d85771aee1dbc3af874b100217c46a28c6f0f3237c440d858d0e021c1c3608df5807e0b441154c6f9baa33ac6fa8df9103a2e9c1788df719d60f4c6374df58f4237d440d4df98cda19ac6758dd505e237de0498a2b146636145174df587a20bc457b8c6f9baa31ba6f7c02d0062160a637caad03e61b5c4b9899d129e30f65798af116bf2bbc412c547172915de1f287a10f3e1e4c6a2882b104a15dc331855b0c46207467f8093033a06842f7859f12ff10742644577904a1fec0bd897f105635141f2879f0f420bc43c9879907062d7c0368065054e31bc00b8a3f14861aac61e8a3b0dd61f7c2bb8d0c987b33a461e4c6f812619b440e81a11886249431b4c3d807a01045158c3d14352d7e41287fb02f617c44bf83e50f421e7c3c98799061e35141db8b5f0cda024c00a89d1147e28ac5198a1b1486082c60e8c510e1e1aac27a8a2f0a8e1bac51d81f318c310dc5d64b5f905620741f187e0904b20ac6a283e505e235d4155876f0eea1f7c2d985ab104a198c2ad881d0bd206740b68b5e92ff20ac6a283e50f3e0bc418787e10fbe0d4c1ab85af0b5635e46f782ab0ff61dbc1db816d18de2092473c55b0bd120963f4897f0f261e641c188e7104a2cfc5938a9b1682034c3558bbf18c20c62412c799070610dc4128b29166a2a742a385f301a630442b64def8ffa1f2c0bd82a3076d35e63da8d7887cb3514415881910361964335866d07ca1f7c2d783d9058e37963e187c90eea150a61ecd97187a28ba556cdd5155a2ac46c28aae9bb7154c2d285809b0b10dc5df86d5172e26926bcc54309e21ff21f2c3d1075e0ec41f2809313a2324c03787fd09e21f1a6a2c82b0146029439b8d711b0a35d44008a77070635e452f87c90e9629f4352882b0f3229e43f087df0b6616bc6a28d6314a6299c38586db12de25cc4db899d1186238c5f88a5b069a37926bcc82b0e6e20041c18d750e9635c453b8d8514fa1a941d18a5b0fbe16942d98d451ac629ac52986db01a60bc44bb8c25063134060498ba9172319b440e4825904a35d43ef87b70e961e643c98dd50706239c38584371b2e1b544b68973138626744718319062e034c0f38a1713b22a2c0268251042225e2473cd750eea0e0c3d0879f0f2627b46838a2b1526324c069816d06322e444738b051212151c2f989530add25fe68087a10f3e1e646bc897f1aea368c6228dda9bc307cc6e38c1e9bb7291c04985530b02376c2c24ddd948e024a6edc0870b4619b4652881d1a9306842cf497f8f321e4c6ea8383061e1e843cf877f163e28bc4f88a69145a27bc58d80931aea05fc336874b192620743ef83a7034216cc2d78add152a2c0c179897f1a92151469bcdef0b3d267e00d801d1bb925fe38589a5133e26744e1897312fe237436a86f10de60c64215845f1a6d2e465c884218bd217ac21084c89bab1a8c3528b489b9f05b42f64c89991208e243dc9af10f5371e60383169b7b10642644cbd8de232f436a4da3805a05dc6494d799a022d0c6228b189a0320944158b56995735d44008cab0aa634046498d41805a00c42c24d018aa605dc1da85810b4a2b4a655cac713e232aa5f8c2f3062d2eb62b68c170db12dee5d1833a92e320ac3ef494d8e9a1fb2474c9ad12991fd61bb87da8e7726b44b847379a0202540408a130ab62a045f885b30fea167c6e78095150234043fa8bf11a820254680855b0e762a043fa859f175a29e43eb86a101ee2fc42d78a670b66294c30f8a6b13ae284c2f88b7b0d6e02fc05b8a770bde35143858df70e6e23a45e181e71af2296c17880d3067a37542ba4d798e76) (q (ReplayFast.packedGroup 6 0x286c00f49579446007a4aaca33003d241e509801e8113022400f4087810e007a020c041003d00fe01f801e807700ec00f408b8116007a01ec03d003d016e483805a8017241c005407f92be01fa42cc95f10b124b64af892c9123257c4484875933221d242dc99910b5215e4cc88569257266449548af935622ba42ac9ab10a9251e4d58986917326ac45c488d93562232443c9ab110d21b64d5886c91ab26c446a49459362264a493c9b1124d23364d888cc916f26c445b48b3935e22ca465c9af119524ce4d68932910726b44414943936e25ca455c9b7115525064db895691ef26dc47b4879938621e2484c9c312a90a5e48482969103242444048fd921223f244dc909113522b64b588ac927f25ac4ad4513933a144a272c99d09c907464ce81d08fa726a43e94935934e1f4a499c9a30fa524c64d287d28aa325142a848d592821542459c93f0aa122c64a38550915f250c2a84513926a144a272c93109c922b649984e4852f235414b41d191620742455c8ad03a1220e45781d0910322cc0e848799156074203fc88300fd21d6440807e80b721e402d487390e6016a42dc87500b5002e42d800a90b32164005485790ae002a42ac85500152ee63628bb89c9f1a946c24d978e22365a65ec6a319790c8638583209a17005c6854cfd907e33f25cfc037173d31e60508c789b97158c6e54cf7907e33da67ac0a319e931d63558c74983f1c3460f4d178d82345a07ec03501f90b7604d82dc976f1af45db41af813206ba0d8c0990361036601280d883ef009c0fb41f9804e07e2110c0370441118601c846088c700e4231443d805210f221dc029087539363608b60808b008c0224533813a14ca298c09d0a61011e011804681af009406b4e1185363842725c83b1c2539261a48ca69acf0d146b34bd790762f5a1f2c0a507c932960208ca49a1b00c46864d058062341268ec03d1a3911de0208476809f00ec0274543814a150a076c02d01d903c601680f081df00b407740f3805a03ca176c0a305d9012e01d804a809b00ec02641c1814207025d8c0411761041e01e8106845f00fc117422b807e08aa229c03108a503d601680f4845b00fc1164231807e08c222bc03108ad1156018845488b300c422c420f805e083a106c02f0419082e017820a9a5702846954dbd89d236f2693c0311a4d391e0bd863f1c8b01b41de4e43809204b25f0c4750e1126864db89a117c1390632b869c9c7f1d7c3ff4e3d8376100271dc5270a321f2271cc7c30a361f2a4c7c99d131d38de23685a9093538961e3880c9317012409748e1935a238243ec9b7131521c6714878700fe21f44d888711c4a1d543a9805a9c6b064c1bd4c798ffe31e44004e338ec21d8c0374e3184e20de2294c4750a5121ee43d807e9c5f12dc3a04e2d853e09f2715cc0f163d38a63068e2787221fc2712c7ef0fda0e441c7860b00b5388e16082bf067538861e48e1f8c8e203a70ec0cf07220c6270dc165063121de02d895f10ed38662fb8b148d271a4c3e544f38f8613cc3e443398672043270bc0f7067d38560de83fc90a32144005485380b6214c46c4c3998720de2487c9ab121d24364d8890c9c270e743ff4e1183aa083a707c049024938360ee81db06f138263eb86b70d7609f41bc4e058bee1fb26fcc5c70fc937c61be830904f9379610e86af0de5361e43285990abe05426bcc781101535a6232859a9acf081c6534d4588ca165a69bc55b0fb534ae0c981690381344626084249a0321242a087c899ff11343714cab87020de40b68b8491931dcc4644913935e244a4bec9ad12fa1bca63ec2f907820d9262fc5550c3e20046928c218bce0aac0b68bab00dd0f760d081a512490f6e1ee808d07b530364dc89670c1a38143f84bef859e09f25dfc6330c6201ba5ddc62d0c5e01ba125c24b09492ea6035806d076d2e9e199832f02ee03ba4b7cbbb0aef00c437343e589e6150a190c6a31a5509fe4158d45187634041f2857704fe021c04489d1143e35fc1908d87100235dc691874b0ebe1ddc64981790ede274400a8a3b041a0cd41778df8864320ac40d877f1a0209fc51f83e5143e30ec5158d7f14361c3c3c98a430d56086c379897b136e26844b78d45174e207432c8d790112005c00a85770fc21f7c1a485a50b1231f4517874b0ede28ec363832105de1f6a13fcba71a8a20ac6108ba7105630ec6a2827f0f420b1c40c86591bc92e962a38c5e92e726843e94321977e1b5421b8b0484ff35145d38ba91a0220ac61d80930cda0f4c0d08819188635e4190855d08ee16742d9897304fd2d8e10d89798d562e9213fcd0110560f94606822f0fb21f545d38d45012619b46648c3b0fc20d6463e876f0eee27f459f8b0916822b8c54d8ab504fe2d8c17c821b00861aac38781e512f2079c4e18bee981b1f543f0834d13c22b345b1876f155b07f43724973974e351404981a10cda20ac61d8d01064215144928c4319922ea42bb83e51baa25cc3f0834d158a2b045648acb158e10dc2f98d690ad925ce5d38d45012619b46648d011baa06844158c3b0642157423b859d0b6620643bf892518860f4c5d483bf19d625cc56e8b1b155e0be410d8ba492e735144158c3b1a020f942bb8ba7012619b440c8cc9155a25cc3ec85451af233ac41587e106b2303463ecd770f960ecc1764c0d9baa) (ReplayFast.packedGroup 6 0x144e3ef85b30b5e271c47489c505e63b844e58969128223845fb85130a8e17cc49985d91a6619e43598133026e04d450a8b73035d144e4e388e105e62fdc4e589691d3227147708d9d13922c645168a951606144c4998eaf0d421acc7598b1a8a2728b44e589691d32271447b89c71b3236744e482f30a9e3b5458d86b507820cf42898e7290a7214c75d4b958a8e17cc5ca4ebb83e6271c47089c505e62fc41c18ebb12863b8c2a387110fbe16bc5814ebb938e23845f88385070e0bcc18d8bf7139625a447489c50f9a1aa435387df0b6616bc74c8ebb1dda034c7744eed9d3229ac4f88a2d163a2a545818e8f019217c442a86770a5e21ca774ca151cfd3b8e4e3873b1dc61b5a429c1f3138e1cec4e282f30d4a250c2a389ef14d21f7c2d985af152a2c0c38880430dae1d3c47088c517e20e1c1c2885293b72af455d8ab10c862abc2f985471432276c52a82f31dd22ae45558eed129224246028d8d0bb2175c407880b026e04d420a83c30efe142c75e887f156a1aa442a4eed9dde1f8c1aa8eec9ddf16cc776c56f01a62a2a775c0fd06793ba650c89db14aa0bcc6a589c7138a24cc47b89411dc21acc69485d90bae04cc09b8135095612b442a887310fe0e141e183629987330c6228b389dcf190407b89249987330c6228ad29d43153c42a4cc399863a82771c74b0ffd3a867738c451d41330e6618ecd988a2aea661cee31d9a330c773cc4516ad330e6618643188a2cb2661ccc3188a2d0c3888ee7161d330e6618e809dcf154c2d18def1dd1330e77381f30d4a0bcc63d88df12861b64204831b015a330a774ca8118a22bf2661c1f30d4a31ec36c80290dae1d443a788df05e6154c6618bf10b4a0e1c5228a7f10e62154130821311553b9e6228b429dcb07cc661cc7b11be1b64661831a9d9b311459c8ecd188a3b8c3218b2c9dc731145ac4ee18d623b7e2a689429dbb06bc33f4edb843208545b44ecd988a3b345ac4ed98a561f1a76bc5a70afd3b366228ecd16ad3b562a6854f0d561e04179870f1ab61bc410c821508be2154762884d10fe0f141b28387070a21bc2fa8ed29d9b3b3475b8aba9da714bc33b4ed197e2079c3724ecd96961ad47668ecf9b9a2fd46418527034619ba766ca8115fa1ad42bb876f19b21b8c76484510f9630741748bbf10093b2e37386e30552082a764cd1b0a853a867508afc9d8f0e140f783169d8b153c2a6813516d13af635b87650e821ff43ff8bab1d793b0e47c89591a520d8a760c3c11ce53afe35b87650ffa1ffc37184f51d7b05ec31b4ebb95222bc475cc0d30be615ba75bcd4b0782086c6cf8e729d6b0f045c9451381f6084410985129d670f0419e833b01f603e41088513842e2154381870510fe1dfc22d84ad0a5a144a758c13b01b2221c4504eaf8d561e044a189c510153ab635a87009d57232c42686b104c93aa62ab844908493a9e35a86e29d4b145c2a14ea3878a0f0c5c04ea1940e2a0474b8b5090a708e411e82b110a60b7274fc13716ed3a762df8e909d37221c4394e99813a026433e4e979d1e18cc318876b183a1ffa74aca6f002e004c00a89549d270bcc4a14e9186aa1f8a742cb3b156607cc7424e759cea04e2747c7fd10020ec43b54e8d980a352a745c88d10fd3a266a58e8792862712742ca7113ee28d41798c0b11be250c35386a905e60c6c5f880d5019a0e0c1c28855100221cc2f88e7c9d0706bc42d88a89d0327146a54e7f85e6302c46f894306362fc435386a901aa03341c2884d10de181473ec4390ad939ee2598855125139e645281ae9cef31244074e75913e2d9a739c2f9067509ae13587449ce3160c20b859a9cdf2ce42fb8b2c9cdb19ac33680169cd7146429184a29cd3395c20f859a995709e46554e67892e1f12732c0eb07560cc2731cb3d0bee2cc2730c8c900de11443744e5f84521c2272ec2791c661d0a72dce330e8139663a48a0b04f5395e020803d0b35356e3558d5a9cab352c56c4e5396aa1d345a34e51833e053a708cdd50e9a1b526f0c6a50da915de01785769a970f044074d13968e2afc6a58b4e9a171b145e0c3050fb5293e2ab86c30fb5292e35f8700948f0c143ed81d9065d290e1988337060a0832027c09f009d28ce0e888ee9387270c51987ec947f28ec31d857e9477160c0bc857e946f0c1c2ac87da94671fbc1c48acb0bee2b22517c2990e8528ae017802d066d289e020803f0e1127460ea89d094471adc3a186e503c2274250fc1f31795286e1998331054e08324e1c9c30fd9285e2628424942716ec3f24a0b8e820a7c3a449d18536082a4e1cae10bee2b7a4dbc1f1178126c63868de0935f1afc68549ad9082344a00fc9f1003d26a64f489a8934f282c4d349a593f226924d1ca0713452676507899c9333280c4cc499393da264a4c3c9e1130d25ce4ec897292d727fc4b5495f93fa257a4adc9dd12b5255e4f2895692ab27d44aa409393ae024a483c9d7120d00ee015803a935700bc708404f8056013a025c02b00950136015804c808b025c0224047812e011a022c0330089011e0198046812727440494017802e024a00ac0150125004e0098092803f28bc00f49a9944e007a4d3ca4b003d269651b801e9347291c00f499d949e007a4ccca43003d264e515801e930f287c00f4973942e007a4b5ca3f003d257e51d801e92b7)))) (q (q (ReplayFast.packedGroup 6 0x271c47084891ca20bcc5fb89cb12d2271447b81e91dfa3bec77b880107060c641b28363019a060433c86050ad221bc75589329def07cc39b8ef69df70f1477d4efd83e62bdc3b78efb938a23dc4e38d9d05e61ffc1c183651df3061c19e4ef587823bd277bcef710020ec47794ef78c4a3bca77ac5cb18be202c4e389c511ee238472882f317ee3bdc1c18bf106320d940f981e9019a034c09d88a11146227445281af1df20ebc1d88ef514221cdc53b88550ffa3ba43b28a7c9deb3bec0f481f303ce271c47082f317ee00c44e789fd10aa15244998ef50d421ba277dcc9317161ff277cc9cb12d2298442d86050cf13bde62f880b138e238472882f317ee20043ff85f10e6e18947768ef50636034c77b8cfd99fa33dc4ec85c70fbd3bde069874b139625a44e3873b1de61b7421c8e991d0619e277ac1f31de7324c778c76f13f93bbe2d784a49ddb18944f48c929dd31524358893298bf277452b8c5e9ca30bcc1c380d50631173e14b85cf1ca22d5a771c19907f93b5600b8013007d3b1e18c815906c93af6021823a9d77227c466826506d202a409d4cb18d6a32c2758c043091d39de35a86e49ca32c7c1ae8e510aaa187c6a08a8119ed394630f88010ffa0aac2aa8d4114c60edc610816d02ee17b42c2851f0ebe36f26e7c1f30db9317e67b8aaa8b9f0a5c2e78c451641173e1ae85cf1512293459145cf8b9e317a69ac2bb18d1308640087fd184217a2661c0a91d61317e4f88a6b19ee2bc25aec76b0ffd173e179835d0aaa187c40087fd055629340308ddb0b9e2d7469a4a4d8c3e20043fe82ab0aaa350462f8a4d0eca1de4037816d02ee17b42c2851f1b79293630f88010ffa0aac2aa8d4118be29340bb806f175617b405c8e50949b0aac2aa861f1a8216042c285bb09ee115403784191b9d173e15583831a8216946ed857f018e05dc27b83b700de0c646ae8e76852f330c14b8ad715aa2b1c5658ac90be6151c2e78acd1d0a0be45264e8595962b243218d4a949b271c47489330ada1a8452645cf85f2173a73dc437158927d649b85308b9f190c50e89df1a9617cc2a389c7138a272c4748933128225a42b686a70d521a942ec85d70cee10e409b84ff1cf50a5e14b85cf1671276e3c887008b9f330c14b8b17164a151c5598b3b167a0bcc4ed89f51666331c54c80d30b9e23744728d8d18361a842b88a4d884e1dbc37145cf8a8e0bcc18d81e70b9e15bc4a48d8d0d421dbc37245cf85e60c641c3864b0c9217ec2e78a7113ee28d4179831b063207bc1c18b7f17da2d9c59b83c304be1e241b5880d11fa27324facab305e6293446e88e51b1a306c3528b37182a17c469989f4982b1d7c3fe4a4d83e60bcc18d8a0d81a627d657a8eb31531276e59d82f313b62ccc6638a9901a6352c4e388e911c215bc2f8831907061dbc40249db9d0a3a0214bccc3052e2cc45ac8b230be6151c55f8a87149a283417989db168e331c55280d305b634cc4fa81e71292254c3208d8d11361a843ef85af1626010c08780f70dce25bc2ae84170b3d27d62f9854705e60b6c69981e903de252460589091b1a25942ec85d70cee04cc09b841509a62dda4edc2f303e60b6c486ccc715490a5e661829713b515ae304860516fd12261798ec688230c6c3e6856b0db10a5e14b8b21165e2d5c3218d4b0be6151c4e388e91a66331c551429785e60a5c6a586430c8e191458a89f3146229b459689f5164e3aec5b3887f10f6243448b8cc7152e034c60a8ebd05b634cc0f78949129e254c6c68921184a0c641c3886f0fbe16bc5828043086614bc24784890e1e10442314ebd81a60bcc33986090c0a21bc1c281ef063e23744728d8d183622642b88cef081610f260ac6470c860bcc2a4854b182a28c44f9885103d2227c53682f301a60c6c3ef88dd11ca16bc47a8c1b11322c142ba8cef086606b45bf813b070a31f275dc3c3101a1dfc3c48ebd165530565368a3113e619cc2b486090c0a29bc60a8ed494df07a40f7894a93eb190c17981f313ea29bc16d8ed494df27d432186731daa07cc5368a3113e6034c73f889514dd27d632182f31d763b540f980d30636239460d8575086e27d275dc6730ad23aec76accc7152d3afe603831a9d7707cc60ac31b11ca2264537ccef13eb30ec5824513982615d216dc0d3182a34ca14bc9cb12d227144a089c711d20bcc1ae8513163e28145228a7f165a151c2f98643126634cc2ec85d70d4204cc09b8135094e27d45a1829716a23af43b287ff0ffa1d1c0bd829d059e18dc13d84f503aa1ba214bc415138a25044e68d290d6612ac256872110a221344378b67070a07bc16d829693eb105435286a910a2002c453892f035e19ec26984ff0965144e4e385130c862c545368a3113e6238444b88e905e61f7c2d985af152e2c14069831b063233bc0f481ef070e19cc699857516e610cc43745138a262c544fa8b2714de3afc5954a6f94da28c44f989cb12d2271c47088e905e61f7c2d985af152e2c14069831b0632079c0f481ef070e29bc4378b731d5e15c4594842719f12dce2a4854b109929be3028ed293eb29bc4fa89c711d22bcc5b987cd0d4a2cac74785f11a662a5c759c5b31d212dce0f989c70e761f7c2d78b0510a71c445e14513938e23a4429851316e6151c2f98d330fbe16cc54f8ebf15352dce58c8ebf1639) (ReplayFast.packedGroup 6 0x1baa78bc78704c93c56227857e9e272fc42448f1183d22dda787c4490afd3c3617984890632216c0548f09914604ea779c00500121542447c077111e243659e86071b7e26e447082f307120c645ac80d31219223e03b83c1111e2ce477982f307123c2440785cf138d3c26179838903160d9447c85cf91c2173a779cab30b963c2453889f705e60e246e18ef31019370e17983890f121e3415d8b37166a0d8c35e88f911fa23844df8bf1143e1fbc0f38dc316653c2655985cb146a27dc5388f089e170bcc4dc89b311c224cc47a836506c6073c393826500ae07bc09d80cd06393c2617983891e0631cc779c9c7138a238462688f71ca212246df83650c1e3bcc44e886e9e070bcc1c4887510f6228c7818dbf0fde183c308886f1e0f12241448bf997f22372781c2f3137226cc47088f51de60d92447c2f30712181c6df89b311ea30141b1880d101e0aec32686071b7e26cc602880f0c8a191c406838905e623d41b182bb06ca26f44b489b911c223a462685cb18b233c44478a55143221d45b388a30276035418e856f038e19ca77ec0d50639223e4748cf1101e191c40682bb11c20bcc5f88e5109120c640f480d31dda223a326c6470c9a2aea779c2f31ca20c64066813a99e3152c066856e8c9b181c6df89b911d231644de89691366301447082f307122fc472884890632291453f81e9019a1932506c7590eae2dda447ca51142a193614b842d8c8a223a14bc87b085a2d9a03bc29700ee193456a4a098d4a2b424b0c8010ffe1dec5c5464d8c9a2b0a216c86f085a2142326ca5b13c233da086c6a90d4e214203bc29700ee2cec0868af48b9f283418c456b90ba2584326410d94e627e467b4077852e173c03b8abd16b63bcc5518b5701a628245418a4905e6172c678831911ba239447a8c05183604340f481ef1a96191c322856b16ce0f0c1b182bb101915ae2b58d330ce715242a58850821b034c17985cb16ae33c418c88e51132237460288f5150629241e0836506c6203c406818b05761904322855b16ce227c3398cef021a2c4407b85af0b3119ce0c581ad0ce604ec2a582da8ceb239444c8c1b11c624845cb80d3008610dc7458cef0cea123a678c0d3070e3bf41e081f3168a079c5048a831492159417987df0b5e2c446788f03101a271c47489330ae21a84782c4270dcd3c0e3bf8eff169a1e046598b529dff1ad4756847312dd33c617985490a9629bc6788605086625242ba4efd81a60bcc18d88e518362374602876d070a0e1c5048a8314920f04407880d0c8e191419e833b1c4603e4109887b16ce21fc42a886f0ad610b277ac1db04f53bce6638b569ddb156c76cc5b31bdb23ac4e2833d101e30c607b8c3099e31db447a8c050676203c4068e21042619146f640778b9e0a5c03b8cf09d1b36344b686d699e32c045448a0f19ed317e2d8846d0b3501de03b8e8d18bd280e5f68a0319e21cdc4004eab812e026c11e4e8d9502281c67b4e8b886e1c442b687cd178539fe15a82bf046d102e20589429bdb215c42a88a310fe04ec15d836a99fb21ec5b3886f0ad610e42ba4c5f80ee2bf2216c549085a15b2473c33d1c463a2c07e488f8a0a19da03bcc5f00ee3aac76c8cfd0c82191c3228809111e37b41798e7f10020e0c5f888dd11ea239a73fceb70e9617c467b8eb313b2034c16d831b0f9a238c5cb86d7187633ea447c2f30ffe1ff477a8383075e17c439b88dd17161db447a8021139e27541b28363057621d443f888f067a0cec05780fd042621542a482da99fb3a3475b8cfd0e6e3574400880f0706271c4708bf099fb317c7468d4b0e963bfc17989c7138a272c39d88e112d22fdc18d80d319fa1b5c3e686a51d3239fc4e7876b14813a363ff838317e23a3446e4ed998be01dc75582f306ba3c0c76c864110123bcc77e88f91dda20041c188e786ca04c44734ed986ba3c0c62f8eab1db23bf44e38d4a9dfb23845f883831dda200276cc77f06ba1ffc3fe83830be218945f883b711ca0a8c4b48ed90ced3aae0f381f31d563adc3ff87fd075e1cdc5c580310dd627f2755ceab03e60d746a586411e063bf47794f0380ba017c39b83b710013bf6778855b184218946494ef38efe0d743ff87fd0c4a0edc15187c29d5707cc1798ef31d560f1477e4ef3938e238477a8eb79de237b467b4eab9d6e19043228eaa9d6f07cc57b876f03e62bdc0f38eb70dca1ad457c407798be01dc7798b6e9e03034c77bc4370ae93bce4e388e117e20e0c40087ff0e6e189477989c711c22fc41c187ff0e96200439b873b1dda0bcc18d8bf7138a33dc4e789d51ded01de5b78c5f03e601dc32286470c820bcc4e389c511c223dc7558ef51de23bfc64987371002156c1c185e9026235741b24eff8c4a33ca77ac7ff0ffa0e0c1d7873706322e2c775c0d31d773acc4ec4eab938e238472889c511ee07bc0f4802705e6172c75583c313d2298c5308a2510fe2d9c2ad8c211dda1ffc1c18319019a3aec77488549d573aac4f48a631dda156c6104eab938e238472889c511ee367417985cb0ffe0e0c18c8365019a034c09d88a1111a3baa03bcc5f05e6202c4e389c50e7623845fb84891dea01c403b8eab17e20c6c1c180d310021ffc39b874b1dda3bdc77d8cf1198e276277dceb315353bde0698cfd0dae1f3473f4eab878a202c03c807700e2)) (q (ReplayFast.packedGroup 6 0x1de03b8f1b1e5621145614f378c1a3cd61c687f09e67259c6068ed310dd36be6d787ec857f0ad415f823a9e630e2c3f74f2f847608e414582dc9e5b1d543f74f2b9e362b4a794c6af042a1bca793c41909d2115278dc07700063c6a78ec6bb03fe1b9278dcb01108a2d62785c86d10e53c1e2a3856c9ddb04c41b44c69889e134e2a985a30afd01ee2d38580800701dc001807b108a2bd20e7c1cf1e3901ee001807b00ee2114555407b89a60e2400182f300ee01ec1e08bf7108a3bb43038dbf137226cc6ce88f5180a0d944078c73101a062c6348a611e0d3bb65fb8eed16293c1e17989b311ea0d8c15d83651372238478d807f10ea2d9c46988a31e16152c339813b03d23bf2661cc911b7d19f6648831880f7134c1c4800305e615947838f2b0c86191c1e085531e4e01ec33e89b91366238447a831919860d92793c67d05e63ca432183891372238478d8a61144a3c9a795c3c117ee203c4e28c4d15e6155433e49b58f16117c4da8ca29e3f113c2c14f1b804a009c18e4f0d8b5e2db2783c003108a01da73cc90912c5134e03b84d300052e1e6ed8e1b1a49193628e84c889a7211441b8afe891339e42f3400380062e1a0afc75d0dc5000e59c838905e6000c1e08b1f0c0e36fc4d988f5180a0d8c406864d101d000e53f8a45140a2ce455d838905e6000c5968e6f0c862fdc6df83c5078626e44d989bd11c22424602896917960c6424481e909a6057a326c2bb0c99000e1e0807b0aca0f040014f0393a21d1a763c5f91d8d3b765a886a516852fce5f986f09d9b1b143ed4ec782661762742c043091539e60cf85ec835f06bc43a88a89c3705ac05c80ec9c330bcc70c4d3585e60c641b28363019a062c69a4e19870e386a5c3cb8700ed31a601a803706852e1e5ab883f15f913fe1c587ef05120d8a0b2c78b1bc9042e1e283c316cd01de0b2807715ae042c5638c4509fd26de3ac89b6944703dc4e1c2f9170d13fe0b28ad2882b203c1e183c50fe21fb433b842d071613745c0410b94b2277c565835d0c0e042c56486430a8e3a144e389c5139631344a0896913861fc42ec85d7052a13641c6835f00b624cc49784150e4212cc27f8676852f139c2a1410b9596181c52c8a1d13be2a9c56983c1021626e44d98c4d11d23674602880d101e31cc323855b052e2a3417c833d1ce637b471180f9042616bc5b3887f0ce6215456284290ad90a5e2ad85b305f237b2085cacb154e2b4c1e0860714b228744ef87f10fda0e2c1c68c69052e203c4e389cb11d236744b486790cee137443782f9067a39cc085821316e615ba4aeca5b0026005c00a8986852f2b2c5538ad318d2181c3f8838d07161fb41e08a59143a277c323864505f2257440689c711d2367419e8e7301f2084c10b829692bb2b2c2ad86450c8e1d2c52c8a1d13be1dfc4ae8b6716fe1d5c3a98acd15a21adc51187da92bb1dfc3c68789159e2b4435e895c98d32a347598ac292bb1d043e08cd919063c6a486c6bd19052296216887b1e3e229426e8edc82cb01dc0b2890d12b9173e3038e1882cb059403b85cf15662ac44cac3c117ed173e0b28077132a2ce42e78c45162d173e59282f3071217f46df85cf137126560b28077078201ec5fb89f3146229b45968c6911ba309460289bf132a203a634cbf714da28c44f9807b18d20bcc1c4835d17e212240f48cc7152e3c9c40789c7138a313447b89c31b7e19f41b2836309c6151443b8f0d1266234c03c8f1c82bf3a64216867910f6057c73c44d39e5203242694dc38aa6160a269c643085a19dc5b38b7f10a2134c2a685d698d30bcc1c483c117ee27cc5188a6d162a181c6df89b311ea30141b1880d101e31cc15d86471e052fde2fb86431b7e332c40749f78a1610545b4488f830e02bc09d4165911e05944aecb5919da1f7a393c6a30e1a1b620b2c88f0b9601dc3938ab3078229c44fb8a3505e60e240b289b91366238447a8c0506320d94406880f18e605640548dc3031631a20b2c2f3071236fc3f784e31e0e184c0ae816506ca0c6447088f88c27184c42d895c8e4f223c03b83c10e4e3b345574b8f802a256a457c01513451c9e795807b188a000a33ecdbf0be20bcc1c485a51bb637b40638b8e80f70bcc1c48ec68007172c179838900f626e44d988e111ea30145fb8bf109120c641b28363101a203c0f480a90576191c09d88a11146221c46880d904ca1c9c49988af000629fc793407b8b960bcc1c48dbf0fde182c7838a7f00f62814796407b901e271c4e289cb112e238447b896917ee0c641b28b7f10b602a47868939111201ec0c3818101b219f408880430a613cb652289949e572c7c776c2f307123bb4763ce29137226cc47088f51d8d3bb653489ef0b960bcc1c48eed101e271c4e288e11b3a313447b833d1b7e0d940c3860b1e193bb65168a6913de172c17989951e4e31347768a949e5338a46488e1c9e4f191432382f3071226544dc89b311c223d4602831906ca0d8c40680c91a692656322864705e60e246df87ef0c163c1c5bf887716ce2654793880d138e271447088f71e1a0d92793c2f307121e2415d83630eb623e44708a1e9e0f0bcc7834e9b9d360362769c60b1da53c7e5bf8f1f16cd3c9617487ca9e471e045a54f21818e376a78fc645085a14143058e830cf93c7639182649e3712f42a14f19889e) (q (ReplayFast.packedGroup 6 0x340f9821b0e1a307c5e48bc306361d643ab845b1326238c46e88e511c22e843b68d8d12d21284379833b1f76341c3c58fb891db09dc3c8822b0e05215e3c3887a89cb20fc3ff418f87920cf40c7880e89530f2407d833c8577190c40785d9077e04c41bd41cb83960044007800d1345072e006800f00220aec4d389e50126283c7e489871a3e27e425484e50396007c2d285531bdd072e32183c105f227544e780210be6151c69982db129230143b689091b1a204419e85d70396388c07d80f913ed1396006800f00220aec4d3883b1d7512a6006800f00220aec4d3883b0126347c4eb8955149a27c47e4898713ca139477584a889cb003c0068011057623b44d344a9907627e45078ebb1076003c00680111f92261c4aa83c105f215dc5018319070620043ff85f10e9612a469989491b1a1a8469b44a985f20c641c2831b1ca216bc4f684a911d6302c2ba84331f6e31544ee44a98a96152417c89d5139e008419e833b01f607143398b7310ae216443788a311a610cc297888f0aea25244a788f509ca0dac15b8f5109522d9a501c83b001e00340088fc9130e25541e082f90aee27544e7802111c62374472898f180a1db447a8c1b067a0cec07d80f90b5e156c4f687db0d4236342a48d4107060e141c388010ffe17c43a58575086610dc43989fd1d6e215450181cd0e5535062a489d5139e00841b28363039a0adc339885710b22d9c45188d30c8a223c40880571e2d347e2d588ec97ef0d545fb42bb85760044007800d1896268a5fbc02d00563db215dc093141e27941e082f913aa273c008800f001a27e47d6898717ee0e244aa8d411b7e347c4dc89b311c2367460288f51c4231cc1b2836305762d9c44f8319067a05644474d418022003c00686071a82155400f4fad8022003c0068fc71345024e7e78fad01253f4620384b0812720cc049881a9f9f024c41988189f97151c7e5490390b6240c1c94fcd8cbe20727e5c0d31f053f1e2bb802d005e3f1a049c0930cda0f4c419881c9f9315dc016802f075a0cd27e3c34906653f161cb83789c3f0f1470f4fc3844e0b7c16b46538ca620722bbc011001e00342bb89a29f8307d418b4fb993aa273c0108809058230347dc86789f7f09dc3a14d418022003c00685f10c0e350400f4b9187a62e427dec76d17251b2e62686cb0fd93eee3e689d5139e008430786110ace1b5436c875903d6252a365cc0b12861b2c2b64fb983062e0279dc79b0e0528ae015802f1f5127860d2819f06f9024e3d0879f012515de2bb89e106063cec5158fb900ca018c41b884507713ee679d87e09f5f16ac4238c80916b2dcc45a81f69f571c046e8c7050f3a08aa247c6a3043639cc47588ef18f6231c4908ba10daa08ec24786f30e960b642958dd09e7715dc4f0834913d131c635386a9109919d60f98675063515de008800f001a3eac4d38837001a003c0088fab134e3cec4f887d70aee1f7c3f089fd0b5e16cc4f68973086e034c6388fb91f5e27727dcc9ed05de07cc67d8f389f6f27544e78021063639445374f39886e2f0c18d87cd1e713046608857498e30bbc4ba89771836309418c8c710ae93ed62d98fb386ae1f8a6e3cdc71b9d3eb6336866b07a2024a7d5c7d70aee27f479d89f1006200ac008800f001a3eac2d784a10fca116c236896b1f66034c7d689d89f671a8c008800f001a3ebc4ad8fb183e61c345e44faf86a627a27d5c7d70aee27f479d89f113da10dc7d588e311ca2e5c60d8faf1f6227747d987e50b5615d430389f89f673cec4f887d90022003c00683570aea17c42fe860712aa27e432785e90b563de42cc4fb18fae15dc4fe8f3b13e227b421b81f319f61b643e685709f5f3cec7d789f09f573cec4f88fab1f5f034c4ec85b30fca3eb61aa89e89f571f5c2bb89fd05de00ac008800f001a00bc18d81f3135227741a98fa985d6095a7d3c3cf105e20727d2c43908622dda7d1cd8d13653e8628f85ec9e771f642d28dee9ba7168479d476983ea374a3b3c7690ece01ba7cfc0e906613e7603580690ef9246e48d848c876b0ecc1da806e99a31ffc3fe86e502f633427cdc5471d713e660a285ec9f2f26e43f74f958a82128a7c9c37b053a0e027c8c2b7039a098a716cc6b06fe0b347164f8f8e76238436b87cf062d3e3626a843a9f173cfc36a4f8994e6005400989a496eb07b45ba49db8d7a276a7c3c38f0eb21fba7c2c6a905ea250a7c1c3890bfa3e0618c8c130add3dfe1a38ca69efb20bc7594f7b906a31b27bcc19b020d3dde286819116cd3dd619e82bd067d319e2c0858302f6319a7b9c049094139663eb8e589ee3112c2694f6f802a005c01e4f6d837e04ba7b5c64919453da63c887029ecf00b401885869ecb0ba41054ce38a72338a7b1c59b0a4632927b0c4510dc53d7e3b787fc9ebb14fc34f4f5b85d20ff27acc5470bb13d5e05b80ec9eab0ba43e34f53907a20027a8c1c7050a09927a7c1cb03f13d36069810e9e971ab44994f49936624242eb4f478ae23d1660d89349e8706fc34c4f418c5e200279ccc130ae13a3e747862f1e713cfe5cb89309e7b00cc01b8a3903e608e2795c0d319dd316e3bc8c5a812b3cac05080a5012a1a7a79dc5530b013ce67478b5d075e2eea795c0a1014a1a72158c23d04720ac416e4efd85e60e1c77e4f1b8d6a320a5b6c5a916d9) (ReplayFast.packedGroup 6 0x1bee698880a876b1b247f680610df616ec5338dc10e160ed453c46fb8d923fb40308feb076a29e43858d3a876b1b247f680a3013e1af4360885f0dfa1bec6968a57076a1f7412a485f814a028c02f806110be350a7f6cdb90fbd3fae20d84569a631f546984fe9829a17b27f3c6071fcb10dc36a8fe3972e26ec3f64dc18836115252dc41b19f50ed602f8d7f041e0ed204ac5ab0129205e40b8c3f14b5205e53c8fe10fd2028c050805f00ba0c3c1788c3b14ce3f8c40b8dc107fe0f3c1dd48179876299c7be8a530fd23f8418782f11fc61cdc35080a301420d4c52b870f102e0ff440d83830efe1bcc4bd88df1a5e0c647908a6a902f029405188170f913f8e35080a30142017c02e8819103a1dfc1df83cf06760eec477840117420d4c379870f14ad3f86051809f0422086c52b835304a93f7e706822a9e1f155c7874cd7884e335c3f64fdd81d216023e7c6d90f9e0c6a7edc41d0e813f6617587c29faf09e43a34fcf86660cbc0bb8fce9fab0c0c19783a1873e0e840374fd3860a1aec199832f0dca1b9c0bb84f71f9f0aac0374fc9869a0d3c0254fc7927e272a7dcc5531f713eee35d86e89f7316942bf4fb789f205ec0374ea18a9a3a827d6c46d17ea320c3838a4b02021b0401f4fa19ede18bc5dd8c931ceb0e943ff415d8bbe175c0c4815d1ce93dbe40087fd074e324a7b6c5410b6a1a527b3c2270e0535663ab8d589e733b4c33b86790a5a05845c04f1787a62072788c8291de31ebc775c3d110353b666e68bf50346041a76ac83f05d61f2a60cc305060e306275dc3070d7a0c1451383031cb210743804eb78a82212434f4e978052009c36e4e8f80b6265c3ad4e698aaa3e846924e6194a6005400b801312e503c605e80f0909f10dc42743b58146027c128400d801a0ed272ec00d1edd316e0068c5a8ecf00343b34b5d801a2d7272dc00d1d2d33460068cd098cf00346334c21801a30824b0c00d12c1395e0068ed49c6700347304def801a3972655c00d1955022600680889b87003472d4087801a021a01ec00d0079022e006808a807f003401f4d57801a395a020c00d0081289e0068a269a8300347344c79801a31e25dfc00d177d232600688c8977700345dd4d23801a38ca5d3c00d174d347e0068d229a1f00346874c93801a324a628c00d18a126b600689ac983b003460e4cf7801a33da5c5c00d17152ef60068bbc80df00340374b85801a2e123b5c00d0ed52e260068b889a0f05ec0b7837c99f713dc22a4c19801a1f6460c4cc389d2131a60cc5a51cad2fde3148d5697930a6c13d4b7582ea0702526c16f02a128ae1988335069a0832503c00d140d209e41387fc941f10e42188b74941b086473f86f2940f21047474a0383e207ac5bb49ff83da0bd418d49fd81a627a24fcccc3179527de35e87a71f7d27c63d1881a8a03010c7588501091527b63da869a93d31c4421b8c1910c9277623b859e92ab010c4aa49d985e626c24ebc64b101d27561c880cf063d21960f988650f9e2f0a4e7c7811019268e29c87c092ab1174245428f851e08f2449c5e70a4e1d020c2c183030a203a41cc2fd0a96250a280c5010a65140e33f85030a6119d62148b768aef067c1c04339905620720f7c5fd0fe1072e2a385fd0add024e3038dbe80cf169c6e140658a1a1bc2031c2770e9100c616a83de805f07bc788402188622152006c00d13d1004641b87de801f16ac41c87de801b0044007800d140e00844d38d1f0396003400780110042269c503883b0fbe27e441d8e4b001e0034008802f1c92261c1788ebb0b4a16bc4f889ed0fc20d4c4ad8cfb1de200b606986748043003c0068011140e1fa4010801f00ca16940318031005a019c2c18f670aaa18ea032c031005a16dc6e14021940e008462589f88057043c449833e8043003c0068011005e072c5038e49130e268c4b980d3067227f42b287e90126283c03180310056019c338863f00ca00844c985af0dd612943de87de80cb024c50785770022003c033800d0c82190c4aa855b0bce32d42f484c91ef214742cf40218c0e003c0068011005e39244c382f10aee27544e7802113ae30143b68e211016203c711877f077e01944b3896511d231342b788710a8a32d44cc406588f215940328011005e19dc29588450f9225bc3f083f105c638224ebc607006200bc4d987ed0e961baa4d1ca07114b21147594339801e0034008802f0396281c72489870126283c17889d5139e008419c896d12ea25dc5cb8c7b180a306c4b48c251376275c4ad81f306360c5c06a80d3071e276447689ed086e27dc4fc86071c4215b43f688a50a8a0f1c76c4339801e0034008802f0396281c7248987067227641aa88ed13da268c51589dc93ef17145fb49a3886e0bc44ea89cf004207cc3888bc310ca373c35486a701aa033450648ed86aa171c454c8450fcd0ce6007800d002200bc0e58a071c92261c0498a0f134627fc4eb895b06721d2c3a689990f221af4476874290cb07cc3888f3886730bc406981f3063623743b684a911c226e44728899180a27544e7802110ca3e1c4f287ed042e0e44303860f10b62dfc4548b6703620ce463948658022003c00688dd11c21db44dc833f0fda03dc30385fd13f225542d5886493cb19f43f749a3934627744ebc3531455268e35180d305e200c40158011001e))))) (q (q (q (ReplayFast.packedGroup 6 0x405628a8296a02727145b7434387820be41a1501181fe021a807c0771581403602e8689037a348c3e340b3816604e2805c2590e553fc62d78a569fdb08941294fe78b56165a7c6c4371f193f961e08fd7928627144084db19b6225327e5c2a706f11e3e6028909101e202c2eb82c10a161e3a7c6c70b19793e0e17c8f609ef30be45604f7789d613227b0cfa30fd93c1657181f315513bfe0d083d89deb01a431f4edb817e053a708c05d103a384440c4ea995ba034c5474e5d80ba004c72e45cf8b9e2c5c2fe8b2496f315240f68b789a4f349c2f785e702de13d431f4e7182ee0ef272fc66b0f52206272bc7ab1035269e02e8015002e004c4d344578942128c27784569c2306845d84dc58092095a6c8c04904a935b616983b580ba0ed2662c70b198935063858fe698cb151c6324003861e000a69ec7191c211da63a887688c7301740b5806e8c6b18d40358638998b1a8c7f248658e222192016c7110059280e0138a02941f009c5074c6585e63e0a537c02714dd000e4038002979300dc76d4b8d85e63f2a0d7c099035d2a1678d8efe9503155c7384a798ee23d8253bc6ab1ad929ce3ea8d40936f1c344db4a6b8f3a3d9a533c0391eed298e3608e5e880f1b147eb4289880e3e320e7c289039d297e35c8ea894b70b2c77a4a578a3a3fc236fc6df14b5294e0ea8bc8942302fc7bc49d38942145c252490780ba0054009801712d5216602e80150026005c4d445c780ba004c00b8015144d144e02e8b8c876b005472b42b39136254a0f4c39d1001029630382da80bb017453140a386121f6a02ec05d1502211405280a30f9504be2a987da81430eb427240958c8617dc33b40858b161f7a02fc01901d9017602e8a770e961dbc02f4083808631946d2405f950a298c02f8be71501017e02f8fed14d602545398607010323a4662405f810a020c040895d00be3fb4535809514e6181c1da80a11b8a34ca050ca811fda04bc529405f80be2a0204fc38913c9017e1778fed14d6025453986070106020404281e90032006c05d830b01820c1c52f895d07121fcc4dc88e100be34bc529405f80ba29dc1da80a1013e017c092812706ae171c105896e83d307a45f38a6283d334f404a8a731fda29ac303805d14ee0ed40418081010a25746c8900b14a6034c37384270a260ed469e8d9100ba29dc52b900b14a63fb45358085010602044ae86e7012a29cc17780d30c0e28444e98d2f201a0e241c781e914be0c24483822b08063c144a4894f12a61db4463889b0886105c5338705008629e4087870f043603e419d823b10b20acc46d82dc9e0b034c02e8a77076a3c142ba500b9fda04be5318355025d34f67f68a6b012a29cc30380a3013e020c04080851a7a2574531835304ae079c3f689b911c240348058a52a01b0bbc6d2500b9a7a0d5c097c5b3025d34f602e8a770146027c69e50098c8a328a69ec2071a79401e1c487eea00b16fc801c3570fc93fb67f68a8083bb0774115500183a608aa7f6c5a51fd93ff64228e909fcf1a8c7f34ff583aa08327f0c2790e8537a618187da99eb1e4c4198a89879e206a02eccf51502017413f8a8899eb01745448a811056017454486c9014a028c3e4879319e936e6178833e9b5726e46ce833e81f703ec0884d518d52071436b405d80ba2a0263bc39d1aa12f5e3c68b7b901a0af47fd4737884e1b52030c33f18ee08e202ecbd716f629ac53186c91b721cdc02e80611bb616947dc8eb3190211546aec01b01d92f5e5318bc7908a30ea5bdca63012a29cc5bd8a79178e2a146f486070fda26e439d88e91b56028c04f84370ada1f3436d86d503ce1c4452b835304ad2f1e5bd8a7914c6020c040808510762f5c62a895d14ae1f847fa809514e60d5452982f1005a36aa5bdc085010602045318bc7150a2f5c4ae883b1aba3ff440380a301422dec1ff8401073a0f825bdc35314ae3f84178870d16f63fea5e3cffd14c60254539808301020214303884520020d241a9835512ba295c52982f103e63f843868da5178e3fea800c0a301420ffc20083bf07063ffe6da880c9ffb298c05280a30efe21143e44ffb8d461bca7fcc1e7065d3fde0e9820c9feb1c446d5cdab14cd25f610d897c9fe7095c12a81d3041d3fc620e84769fdf18443f84feb8c1e10cc2b6412f8142027c02e812f025a02dc0794d738bae1fb4253874b0e8135c6365843c9adf15843ed4b998ac62e626b2c2010669358e3c6880c812b2a04421809499af271c4e288e9189a335c2b64d43991e072a69dc1e7047134c626285e69a5b0ccc05b8ba697b706ac33c4a7d883e11da42fc5a10afd205e0a6837e8e631d3436b41238eae1fb207ac12301e90ed61da8a808a6324e429843b59fda0ed46b246fb8bfa1fb21dac3b514ee1ad435b87310e9635c45428fed0b4a29ac30387ed1366301437d8a891056205c53146fb80c202141da8a770d6e1ae42648a7d0d6a29e439b87810df51cc605280a3010602143e287cb10561ec21dacfed0b4a3fb45358d3b076a3fb435080a5014616ac539885f0e621f143a5875f1fce2a12398c0a501461cc46dc87ca90bf3fb42d58a7310be0ed435080a50146020c0428a7d1ae63f9c542883704fe35ba42fc3b50d923fb439b86a1010a018435e86bf14fa358c5ed885f099235cc544877f0dae25b42d58c0514e6) (ReplayFast.packedGroup 6 0xcca8a3c741059e1d1a13dc745012209ea8a2c149010d450e101832ea28306e475b513f87120da289ec59b016e355a89dc2750e853de61788f78829f067c0a7513987822baa89bc2e30f8d44d669583fca2672bdc4a68afaa2630d24198512f84e21d1a88ac1a5222944b63ed912b86160c246ab51299422167288cc7d70d8a4462888c3032221449e0d08e5ca24b11dc2ce512395d236fc56951218c3601ba88fc305060e355a88ec17902f60cd2889c08f2225446e1c48ac2a2330314043511787520cc2851c2d521454456047819d1b7a17ba889c09107c144461d08334a0670b541359032a21f004c28f8fe98ac63fa2886cddb0b4a02dc2cd510b8b3e165c2d98a10a21313a420c8452a20f0ea419a510595d22b4c17983649d0f1aac74389cea20701dc576510195f6273c57c50ff8f02204287ec5550fb543ee6de841901153c167828ac0a04b409456750f98ac2158c04550f7907e1f1a0a7c0b9029d43d62b08563011143ce5a38b2316262d6c5a78e531a822cf2878c06b00da0ee2877c73b0da943b60de806ea1d70f541eb8014a1d3366c70150e785aa0b343a150e590921f1a0a7c16b029d31fe1798c7ea1c704ac096817101e5438635586f2a09f413c55950d7a1ae2c6286fc091011e0f7a86ec3ed07d21f1a7cfc3471f3d3c8e7918b50a1b72d043c08b3e9493086c6f5428d968a29245418b4d157a2b54178828ca1b31b043ed4dd59baa2d043558b3ea1af181c59950d58fda434e578860715e9434624b90cf89de114a457c013115d4336035806d0775408642490209a6315846984f41840e0d1419b49ad90823d044d650cb8faa1ad42cd85990a4629f2850c01521413d764248f5c96f32f0c678857516f215b2864c5551cd236f42f6507b80de0ea483d4fed83f63fb20a9c55b0abe05bc68c815309f213ac20350c7871a1fca862c4f5075133962a08ce4a1870c046c648218f462082860c7db060a0c1c02050bf8fae0cca85ec6b503fa25ba85dc5530b4e3f7285cc203066d42de0748066a16b1ad43814e9f82663a7a859c46d0e0d42c68548700a04f168c81350af8b0628ec07646878d0e1a0c2bf50ad85be0932855c0d315b2319457f50a988e60102853cd6d0e0942962398708a1470b1c3e350a18026005c4ce509f8f361e7472e509d8f921f0415282eca13722e443950998f3220cc40f5097898a40da84ad00b06f1424e239847500260102848c04b0945423e03784510afd423636086bf0079422e6268e04a113226c4df50878b7240f42c0508584020cca841c4690b3942063cb82e10f8941fe27c883b20fe0ff41fc817506aa01bc14f837d06f234ac0c9830b0c32054283fc4f9054a01bc0b78d0706f60b0c184875f04f941f63a2874103c609ea42bc78910ad41ee0728330a0f317f42ee43a987560ea403750779bb63ee40bb84f700dd38c62aa8d250bce051425e806e9a73169469c438b874a38c21b3c5bb12e10bfe1b5836705fe0c041c6838b16ed41d60fe86e69bd71e046f58d5aa0e720ec72d50718c56348a837c1fb065d41b640087fd20d71dd4006506984021ba27e6c83320d21e843cf801507a63f3213ac275002941a640c881b034a19741e88014a0cf0e6c1cc806e874f0e9c1d2806ea0cb12ac5c04fa1907a3e82831c7950f2e004a7dbcb390be62cb202ec05d1f6d3f2602e8fc89fab01747ea4fa180ba3e827b7c05d1edd3f4e02e8fd2940f0174503400d80ba003262dc05d18b51d9e02e876696bb01745ae4e5b80ba396a668c05d19a1319e02e8c6698430174610496180ba2582719c05d1c6537be02e8dee995701746554dc380ba370a00ac05d0029004e02e8012802f017400b4e6d80ba39b25dfc05d177d232602e88c8977701745dd4d2380ba348a6d1c05d1b45347e02e8d1e9a1f01746874c9380ba324a628c05d18a126b602e89ac983b017460e4cf780ba33da5c5c05d17152ef602e8bbc80970174025404d80ba01325d8c05d176101be02e806e970b01745c2476b80ba1daa5c4c05d1711418614a8902949b0dfc1bc819d1499417e2a4854b173d417602e83b50026005c00a80410e0d416e02e86210c3a01ba398c6a50e614166153820ea0af017400687ff05520cd2457c05d002e22ba6eec05d0cce19a46ee50558e9a3312829c7d520a313dc27c85849f9f01741038cbb0dce13dc7e7504f84362cd2826c05d0cb231b440c83d71762165c2ce855f020d412e4218c3a874301741d0504982f60ee2823c2ab05520cda822c0e5068e290a821c607129927b63d989ec971f017400b8b8ea08305bc76d4c8992ee16642a9855f01dd25de05b8106872b3224393428d84361c3435181f30db225b44bb8bc50eda219c6128ffb0dea0cec19f8a0d046e0c5c18d850f031a0a340b1887b072940fe3eb870514960b4c115503d80ba189c315806ea077366c7fd50398c3a17b281bc7470e820b3c13d503580ba0054009801712ad40ce3a087450d8a0b3413d503180ba1dbc67f8cd0a05f01742278f150dc61b9c51d84f9055201ba816c21b0e1e1bd2454c353115140ae28e841d098d40a600e84c104f93b6e0cd8eda8d2f1a643de8696a04f11a42cb50258f022b42811c8491fb140860df869ca03f1e7c40c501d85d2100280dc05d0f861f04174853f177630744025019820a021a80bc1a10189)) (q (ReplayFast.packedGroup 6 0x156c6858d270b3e442c50b90410bd2452c25e8ef50c7e05ec5214ea39d461052689d04310c23782247c0430782123a65ecaef15ee2bec21b874d1a7a32f44b68781178a344a92ec01b020d496e1e08adca4b3165c52b9040a04b409456b5257961a1e045895255a1b62d1a929cb1d0f022c8a928c2a1054e0ff23bcc7790c461ff2820c5e7208217ba927c3d107a622ba0ffc77b03fe1ba2926c2090dd1492e29084c8a4930a9c8f1c16d00dd2f365e6813aa397137c8f14f17906a3c5a698cd311dea131469891cb212d491e52e8902a48b130c5055243832e06840965117868a445a920c2e507ed0f66048808f07b148fe1eb808723db158c8f6523d89d617ba73acb8b0eee39d291dcd232375486e35186070fe226e439d8439136623d44748437178635042b685750eb21f442a4836506c605640e3921aa36b005400b895e8bc7178c8da51af9dea46ba8b3d16716a548e689990d722ce2bc48218af4a46f06f434d523586a20ffa449c6c3098a224a919cbcb1585381e3ea814d1c0e205a918c6631031285e2b08a16a45f040401e522d8ed618945c48800a457386c86452298c0a15d2913c623074e1ffa912c2cb03b608c2911c14d011548766cc8d5aa23f12f41d348038ed6200a862c5b1216e4314220911ea18b42dc90e90c51f3d42b611190ac849b26ac12641e584f20792910c17102e60cc26a2cd45223d482e3bb920aa43f368c3fe40d9815a036290ec5bd1fb9486e861886e8a1f08547948c8b0a1e1182861cb732186213290cc5a90d39485e184837e9dc70694771521585e21a8c0f98e03082225ea909c2cd06f548461798d8ca01b0b8c3cb900c9f13005c7c4520fa0ce0f2c1fe441198f6237c2088942a2eb0d14101824c9b17362c8ba520d91963e42905c3a504e244bc3eb837ea4132b841798aca9ff7027404c867e9e1307b41324b7b9ab21f347f54315862a15c245ac2eb068a21241d483f890131da44308f8685ff10dc35191eb0c0e35043ac88091d4626e44d9873b11d2366447a82fe901310dc35189c7138a1cec4748d9911ee0bfe5e1856d116a15240e281c71ff6202428882ff03163c225bcc4370d46191432391eb0c0e35045bd875913721cec4748b7896f71a8c7c38fef10de21ec3c6920712f627145bd5207886e31ec6058b78929715d42b680d5129546de1788dec9d4719143238f371d4621bc8db880c9e631d6479852058fda401c0b44f098fa2152c45a81c5038e3fec404878d06d60d8c43a815b1e11425e00e86c3212d480e4248caca4031dfc5b751ff86a206fc20051218d86131450550178616448480b8012a3fb1b0c26291bb1f7e468a8fdc1450bdd47e610182aca3ef060c33d51f592f6380a8f9c2f1126547c62ad814d061644844cd83810cca09dc0094cab8d8a0c2465551ef830a19ea8f6c30b224125f64be89c6a3d326dc3ac91e8a3d71d5c21c91e990c23552718d05b1c61470e36184c523852e3e0098b8e9d473cdc7514f358c223cd28f3c79705c60f2c80683fc942f1b0c50b51e584321e347fd51e389c61b528f0c7631ea9477e01c80370de93fbe1c88fee8247182c0914ff585363fd221cc4390eae1b528eec5091fa1476e286840f08c1339642481bf19c947662a085a90d29475e7c8872ea3ab07cc39851d388ca01028e8cae50f022b9a8e7c4a70e5147364c789c8a39717bc0b78766a273039419b448b90ba24f424544dba2722e4a246c38905e60d8a245c48b091a136c29951c989a201ba8e3d05b1a4947162648fe8a21f443c5cc46678cce407a25fc01706e612fc2f747c78f3e1f1a40bc30b102d3336666880ca35f0c0c0a691af1731470e2328424a24305345cc8f9306f617bc82d912102f613ac31f507b868e41ea7dfc7971f7d47061e3887aa243185c89051bf8b5a40827e5cfcb041546f652b859e93bb005c72e89dca377130c3ca8740a30b0f2c8c24f2d871e3cb28dcc38f0fe146de3c6887aa36b3e4c82d4ef580da3bd28d9cab31c062cda704c6b90d76022470451b1a34a167a8d7c5ef09d60e848d6cc6b06fe0b3413e51ab9422167a8d4c2f10436020a8d3c2a70779469635c86bb0079468e2b08017029617ba8d0c3c11601467e10d90e0a33b1a441fe519b84362aba8ccc041007a16728cbc2e920ce0ab214ec29d0e8d4656833837ca3271e046d8519190c21cc28c6d18d15a9463e3308665002d46365888b21157a2d1459d802d1545459e8b38b36a3170c0c1cb834923130de416183f8a30f09a4037518585c60ff28c1c80b23031e0457d517f818e441a8bec3fd05c6005a8add15b101545ee56381f3155d45ce1159172912715842448893228e005a8bcc82b1bf945de1bb87468feb1fd43a3516f861245ba89bc7a1106644da8bac30b0fb545ce29185270e1108a61148014a2e321f4395516f84f20e028b6c303072e3e7a8b5caf70e9a2bea8b4c4512221459e3038b1ca2cb34f44308d4ea2c7271c6ce89c2a2c3357c553482d866a0cbc1a780ee8ca720b4329515f8fe2457688d8ad89b37380c6cd8b6ea2b72bec3c08af8a2b3148c23b515796de2b6205fc0bf007930b62ad8c2c82d32bac570860715b9030e0b480c2a2ab039c84348938986224a8a9c16d018509961b48365057209928a8ce9914e1453e84d81f6a29b171c5318a26a29702dc01e5149868a) (q (ReplayFast.packedGroup 6 0x46b23fdc7fb20fd41160369056a01b01a482249558e1e2552716c3031c591a2e345900ca2330f2c8c5510d8e1a4792881c06d232d44063ea9118a17b007485e503f803a40fa80dc8492035027e179809e9a8b1f646a250c58aa6431278bc65f1e2d43461729174a10b15848e150778faa46c281cc559221940a6179913ea04f0aac83b4ff18aa6409a7e8c555207137be3628dee83ff1aec0ff4f0389aa47726e2c305210935f60489028998713547e84a798d6a29e2610c36f22a5030e0c980c2982b1064661405d855601725e6c3511b8925862cc8ff10b3d0d5e9348b46818303041ab8515906e305430c851486af030467b9267106e0d5c30c8d7d0ffa2ea49368c928ef320dc4b0876f0ef21ff435c8b8b054e0a8c37590d10f950d5e0608837179a0d5c28acc3b1b010d5e67b88370ffa30844008c930eea15840b687e10bd610841ab924b0122145484e4d818c4618945c58c930ffe0a8c5d14d31a4f62cd25e6c0c119ee499c41b855b18761f8461083590c4618945c582e719262e8e3e58e390a851de63bc876f19a109ee44e813a81832f5406088f324fa030413d8bcd06aa0d4c1a485af09b749ac7bc8f031a622d6c55e8b5316221c3c26d8ba31c0534c69358f79201e440c03b8a5d15ba28845708169151e2b9c56d91d11552034c355821b0e1e020c6af897b181631344d085751c5210cc5374bcd905e3602060c27b24fa2f343ee80c11056156c2cc80f718b103062ad8d310181316656c8b010782458c8804bcd84f6316493e87df0b5e446c5e68ad9069e2be4941d28316013166943827b1e063164415928498b309ec9438f030b961f7c5e68c5915fd2f3640c881d0cce1e845e652878ab616bc2cb846504f61f7c41580c1250b4a1457f40c18ab6166435b875d0fb61b9406081d723314a162e58c5998b22bc293ec7e1108a49f293fcfd3040e095c12982df046149f656c8af904f61f942d98da724fa446c93f9283809a48cc57d83c10d561e044e789c715de2aac6cc92818e1e357a93fd273160149f63f0884504f6369c2e58af124e63c0c57f8c5995f22bd4580860722be26e44dd89b3137a23a44c78c0512d23164216915b15f6191c355878115862b64602880d24220f0c5308a250a922d9c493867324eb098469f527390561f827e9c2011fa5496616a87b0a1e31aac6c64f03a1e23c0a924c5c51f6548ce103834d24373f4c8dec25704a60b841184f038d6e1d7437186e522123c0a88dc6b70eba1b8c37291090412080481b50f18d6e1d7437186e5221208140fe9036a12f08044b75055a28e294c3a34e919366301472a4df986ae37e2423c8470b8a3a4213dcbd504f51a4e175825504ae074c82c820f08020aa4349427b84f63fe64158d81975e207433387a112e22f362ad85af13ba06740d091bd0bdd09ee6c08af915ea360457f8ff91b0209ec82a8af10c0e2f3282ac55b069e498c2f485af14221662751c3c10c0e2bdc4f38a61144a2aac35191e90e1a086c8f58e7311d623c46ce8c4d12d2271c79b8ea29ff309ec7fc504995de415457d50039a0a0cc419990f124913fe63f285af24c536064228be717ca0d4c1aa926b1b022cec5998ae1167a2b2c559904f143e0f0461b8e729b033de43ef92730b5e463430392749a0b02e40b580ee84f7446c4228af904f62bd265ec5b3200509ee88d88450be22f3413d87e50ab6165c77a911b108a41247e492591a8a119468284a509e218fc0bc911d1b0228aa1dcc70d0e6109ee77a911b108a41242f887dd0b5e16cc1dc8add15d62b8c56d90551a822b9c3a5827b24662b0213dd0970ab6342c4ab830706621f6c8a591bd04f50ee62d985af223621142f883b915ee48cc56143b9a2362114580911b108a2bdc88d884515fe446c4228ef520921f742d7927d0ab617c41dc823305fd290e385921a85ff1a8c18785cb13ce29845128aef0e1641546a082ff15f61d2c6a58d0b212e271c4d4873b060e3fe45e143b9a236211477a90490fba16bc2d9855b077233a45218cbd02f203bc22d80b70b3d49f688d884515e12f362e58bcd15b148ce5788aff22be26e44748f0195de3c04548511ba4fa2be42f887e118761f7c2d985cb15b22bd493f834d179b2bdc3518af116022bfc1e08f7922be446c4dc89b311c224cc60288f50a96273c70f880d06c60d9456192330f1a3d447288bcca4ff2bc45808af719d22bbc5558c01152149be351926ea4fb17c43f0834906a60d549358c3b24e949ee5998b17167a2b2c5598b3724f31c3490a527789f213c43e5527580ee3c165718ce91e0949ce03b8adca4e31c3c55a526f886e4992936c16d02e610842f585150d3549ae03b8ae4a4d32b5c5898abf005a2a92932cf450ad93c163518077201e2b745548adb1e0a2b845478437005a1f445d650478552411c932832ea4cf20dc65c8b8b20d941ae8358800a4cb02ec07752638ab617a42f38a5722154106168823084f71b142ad90410b3e29f4292827a97831aec5e0491b92361bc2930c4371625497e15082a3066946d600991b49b3f367c1a0502d92f640b2600c437091d285e0e9803e8773156c6858a1714ae17bc2f3816f1dea348c1dc820d180240da92cc55b24b21662903d1e90d4647ac21b8b79240e2f0c5d689b512ca25ec4e2873b0fa219e48f2880f181a00b40c181ae942f) (ReplayFast.packedGroup 6 0x3bbc29e84c92519381e73a85af0ab6381c33086651f62028c6ab86b908863b2a051c6bb01453ec62ad830b029a040400980c501b6232470b8e47234e3fa46de86ea9c2f484c1bf4e078b32165c0808465234a028c6ab4779887a16bc3f280ef06b239d42ad912b1d9a1de432086610cca018c6ab830b029a04043ed859b018a1a8422d80c71c0e2d3c55f8ad71f622d1a703caff1c0e2bd2031c6c3098a463c3cb80628ef3156c6938599210a48ba21ecb011cea385c077843d0ab60c0c3ed8aff20c62bc457c877915e946363e587c105920bb220fc423083e48c2831d0630c822be45778aab0e1e4a5a874cb3515661c3c8d950638d761ae48d7804120ed385e21e855b060639d43fa8ecd1ade4704330866515fe2bc457c8af515de2bdc4d488591a82418c13b874b102e4a143a24df1869e1f9221ecb01087a385c57a8af101de2be45778aab15f6463438790e91be1385e21e80ef0ab616cc57c8aef15562bec56187810d560bc4387821b1abe4a5c4c186411bfe385c2cc518d95de2a445558af7158633a6178802c96f32c84551918d15aa2d1455e8b110fa227f221ec43d0fea03bc1ae828d15ea2bc43038af913ce28945308aef15562bdc5618ce903e6481a146cb21168a2c4421b828c887b20dc8f240ef96022de421e80ef0b5e32f461d883723022bd43208aff22a32bc43038af915ee464c57d510f8e9a2b425bcc0ef0b5e30242ad8cbd1d9a30ec41b8af515fe2de432086610cca2e9c703d1f10616053400983bf059a0dfc4078383138a31343f88d698c0e2bc25d3cd57020e35a25bcd29323322e64723855b0b324a4c8cc810523e20c2c703910f059a205a077cb0122a210f42ad8b79060630241a68cbd0fb648b46c58ba7040607ec93686c700d6108c20f80ef06620e0c57f92310c8248ce8b389b3180a456a8b3c7f10fde459c3a690d6a463156c88585eea45b01342ad83031a1635bc8de91c10cc219942c78303135221640a680c504ee4a1a8e1c70b178547061818d6f0ab6342c3ed91bb2386022404389dca3070b8412a4b79887a2de2799cafb20862bda5bccaf915e232f48a88af515fe181c5bc89c711d22bdc7808ac296f3279c5128a6115de2bdc5618e210e1633147808b790eb223a44078ca323823cca766c3091d99454641b9230a093218436d477995ee181c824443d887a2c0223dcc09246616bc026443d997a1de42ad847b08f216bc604912b230219048ad86c9139625a44e28c4d138e23a457a915110c62bc457f8a9115f62b0c30387ed0fe247cc69980d3071e1d4c2a4857500b6244421e51818ab6165c2cc929308d24a7a895c5af02be32d4221912a88f72be465e8779009a48cc3fa8df1138e27144e588e911c231344b491810c823664474847b15e946063bc92630be22bc457f8a9115861fb417880d30e9636942ba81e7084e1baa704c55b1c1137c63fa8df09c13165c2cc8a5724591fd62ad86b702be1d748848fbf0fea17bc2f6918f1a1911ee296918108f514b6578860715fd11ee8a886790cee2bc44f38aef15222bec561852d1a6606ac35580d320be15d423d86f89be3460c32087790ab6498c77a8e47254a0efc8f68e091be21f6c2cf8961061201042f78417028a4a9e46486e2a54b273c57d52a393862b628d7c55b235e498a6f8ca11234a041c3ed808d034237c2950c27d06f94a7e5088f778bde3ddc2f4529da31e1b1a20dc4a10836115a94dc2050dd54a66069802aa52f2be45558a4915f54a5610286e4a527156c2cb8599083a48b650885ee88b313dc22c51e5a45a4792948c4470dc519f633e87f09e8b3d1469950f9898643e42f6528f85e23aba946c5e70bde051431f402191d224cc2b682fd05f60082945c82b1afd4a2617e8854a50f0cb41bf51bb829a1f5470392850bdd443e0a683df0026443c1bd805d23754a1625e83a0a47f19a491f527d8ee233fa0f2c6b7060608040f2527b80d208245de526d874201bc0a29056a4d31dc422686ea9fab0c0c1d08fd506620824072806ea49f3e4c13e524786b21f82918cd811edd489e334921b87ae20728f9c609035a19e28f2d2270ff9477626291a2a3a313143a44e75906e39d47b751c389861e546b78bb9011546c6407880b077e1dfc6554d6f8d8635ba8c4d1f31371405e046814b0bd217bc2758e471dea18fc1bf8179202e4624264801d04f946262628279010d3a2617c8e889bbb20cc8d886671bba493c8c451b190662074333924ea0d7081c90d4d75a0d635d20afc6b702bd337e42482e30eba1e5c3e147e78b82210c3f3854119be1f2c37280150542091c105469386a61a4c4544cdf9086150466f51ad9a5e2a6a1f2c7c907ca1f0a72bc3d11cad465e1e8918aa2c7004c00b9162a31720ac8c4c7a1103545d60098017002a264a8b1c015003d439e35b875d21cd1de641b87790fbd454e41b8fb4a203263c4985079889a01ba64bc53d192d409e06a86090add21c63c488708ff71fec725500d8756403274cc6c3220134562a39078990f017481349f18f4648c435e89f1190e206433685c7059a1d2487384ed0a2640ac3844cb9907a32e45dd906c935b21044d68d151839105674c84149a6b144469a4f399d323ce2349c8490d25405e0a69016872b1c341ca4d818c32360289fc9e3248d235e04d88d6a0ff0f2c8c450578606)))) (q (q (ReplayFast.packedGroup 6 0xc3635a86c10d7e1f54846803f179e0c324c9cc591cea277469886bd0d821afc3eb87d506463a8c0a68e4501221e7470b8e471dde1c1c28989929ddf16542c680c506561f92723cc211c8e471208cc6b50faa11b42d7841b0b361f9408c804a9d471b044d4c6bf135139161ef8d2a93270b2c4c94e07811a021c1858d2a9b97345c00a4db58d12483a6d6cdb5101536067fa837e9a630c8c4ee8d371a62345c33280149a63277419186651a6e1de46988a2700262e644c94d319a6e006c6984d378a46149c3804d31a1522922695d24f070131663278322985b0b24162870297330b2c167870286472f54191481796322c4c8d644b584e21d8c3a144718ab633aa191c9dd1cea0c8c3ea86c10d7a30b40a68b9908e217bc77a8091096a205a616c7d518b111c60a68d3117310c8e4ee8cd913ba11c41848e751a560c8a613c6ff0f8910867238421184301ac722447193ba3084613879b148e1c042f784712445309e73a832313ba1de41e681a10296309c2f7830b010e107461648178c7e09f40bd88169a6348f46e54d2b8ef20f342ad8c279bd2405a610c5610ac6289a3bcca490a262ec438145c78e524734406432393ba39d48f6855b18b233646758c21108a39d48f689dd0b8e289c2b087791dea0c8c524801708ce0b8c3ce83e4984339d48f689dd0b8e289c2b087791a5610748d185ef0f3a0514381863f058a13e427887c4944f00fc02087048ef3179c2f4814b1492107402045c7a3da1de461087911a46171c513814521ea309a695ce751dea27743828701007e1e746b6856104fa052c6f48e4706f9349e4ad8a9899d70c2486c4c9f802e00543fa4c598d7e1b043fa4b1385e22b3255fcb2316262b5c55f8aa513fa2d1a610d1ed0ef227dc00b801500822ea6853914c9703119c81f4a498e0a35b43804a478a4214743804a01a4ae2c2a4eecbd503c52696355872a933b385c40b83090111264e1858c9e930f33ac4c38b088d27210c34992490099261e9388b3e92e70aa410747678d6e09c43b3874692d723746d64961809a095a4adc2f11a5d1fee37382a90dc51de6363814b23da45bc04346c7811a023c8ee44db84120cd225fc82b1c21078e0f186631ff1078e0608bc703c603044228cf7181e3acc25f80c1108a3acc6078cf703c62f9c26d44bf97ce49ac03b81691e0900b68ba8f8922c62e3c730895d005a46d217fc2d30e91078e0f18bc701810a369298b1a83c7030417f81e3108a156c3fd828d06060e5c1a491190fb6291c94e428d81821b1c3bc82ff03c619044228eb30cca156c3fd8d8b0cc20d741468961097e463c17183e507961dfc167895b070644d41be4961861200543ed83cb05c609cc0ef82d706f21dfc1c1895ba1e634c440547fb81821b1c17f81e30c82211475986650cc2156c0518be70fc21f7c2c780f5097e463c35c83cb05c63b2c76487c9088e0b3c9078d2b232903d6185814d0026031470b817701e912fe4ce899312b626644b5870f1491108e5008a4114f62e0220fc9fb147229d45c041e3818221143bc92631dea0bfc2ad8eb30846362c20f801d06121f6c0f184bf079a0f2c08389dd12c2167c28b85ef1762051431f84f90f8112fe42283790702419c02e910b09e211dc29287c0883f2114759855b0fea107c3ed87fb079a0f2c25f47fb8ab61fd4422832316ea041c4b0859f0bde11bc610917c8847211475992630ab61f8421183e9079a0f2c93b89dd0c7e26248fd47f5808200f42cf42ff81822f1c3bc86c70182156c3fa884505fe018c3fd8972861b355c2d9830c92e73b34759801f12b6264c4af896b12e60c3410d8437008639240f383948ff7199433091f10796004a186c01f12b6264c4af89a512e633a44c342ff8ab60c3476682fe861b156c18642ff85fe12f43b0923123fa010217fc55b05fe498a3bcccf701811b1e60780c0887b08c412a44238ab6028c77a91ed0646041c4b0859f0bde01040a2841f082e18fc27c86e28647023c046814b010e468c13e84eb23290c368f8814d079a0f2c4cd89dc85ff18fc0a285ef12c2131401e40ef90761fec0f440c181de0304320855b061a499c17f84230646330457c843d0b5e316407b859b08b62c0472a89c71b322bec63a851584362aaa21ed28315b1108e5808af915e22bfc56c8ea315e90c8e2ad86b70eba446c3ed86e50b5e0c8c3f242ff861a499c07780c10c82156c6048cbd069a16bc026906b1602395417f89c5189a48e457f42ff95e201348358e5515de271c39d8d0b237a080c0f3832915f22bd472a89c5189a08cc3038ad915ee1fc41c182fe86532d345a286a323850c3607780c10cc2190419488370a2a30ec6c0855b10021ff45d48c9302da17b4264801b003a108c1868d3686532c0457f8af51caa27146268d6922bd03be21e85af01de156c73a87e50ef20c0c7e4834f0fb60ca420d846908ca2f048c08d8b15fe1b1c3208665002a07646938383074214f4777842724662d3c55f8b55168e1c348b24d319996459a693c303105a051470b4bc18ab60c0c3ed8ecd008205348dd86650b2a004c062832b1c2d0ca61a783030b5e156c35b8bc10d7246046ab86610cca05340098e1707420ca49344779887a16bc3f28e7501de0d643bc8e0715fe34c45808d270c824542693c5af0fca39d42ad8d270b32165c08c846908ca) (q (ReplayFast.packedGroup 6 0x2caa841c1cb0ae22a0658884371689124e2498ead15021ad400e82011cee1ecc738cc45187625ba249ce710d6a2a0410086e7003a1f7c2498c4512dd39c654082011cee1ad45de8305223a1ecc54280eb1bb52a0673884730d6a3ab45408dd0a0bb46847394c2d985a340a6e8c6b51ba23ab2769cead0f36429a738c6b5144e157c3344c378566044a540cd7f0f6632ea40bc09f15b11eee7c98e7106f50a5e3f687f109b203b60ad9060816f02dc320892501ee03b48af85f11bb6031c9518c37215903b684189b8816f16942a9912b018e16042f88cca80c716942a980630b02160c27a84550036105c54081070346165a031c5a50aa6018c3208d39124a02dc85780ed082e01ac22a40638b4a1f941a98cff15fe018c47089b911ca25a446e876d180a237c2d287e506a62c0470d85a50fca0d4c2a98ac3236e0f1c57b8f87144a279c5778af505e2063c40b8f390fe1018e67f85a50fca0d4c06391431c3601345808ac314c228944f38aff15222bdc57a82f113fe0c6c18c8e1d03ce0a4440b87bb12ce25944b18c4d180a1fb4407880b22d61d5c36683bf0efe21cc49980631d422bca031c5531d9a266c14b91f100c6355a3ddc5a50fca0d4c5778cff15fe279c5128a611da619e443781ab0f760f1c79c48178aa6205a3ddc5a50fca0d4c4f38a25188a154c40789c71b3a0cf419d80f701f20844492859b18e2213412885231266100c3dd82e10a9a11dc82e866515e5205e2f885f71f72205c5795143960244ae72a89c711c22bfc856cf7915860c641c48ad89c1f383c4bb50839b3a4a8a7b1ce1707bd3a8e2f88fb89cd7450c0374e438b4a154c7b189249c1f023c0d18ca51a7133fe41b8c4499b7154c2c190af016e006c49291590b35309e4528b00948f1dbc64c498b8b9e2cbc59d85f316411fd632b90828f7b1ffc3fe83a51775198e63886b10eb5164e7c282f50eb6146e359894288af107421fca4709910bfe52d82fe887b119c221849e883701bc62d8cfe853701241a891c105d62ff45e683b5036a106c154829b054e3a8c2d892428837012401f82eb06a22ff45e68225083606d4037820f087a285c2338443093e10fc3318401034205dc092443f8f7a3a9a21ec35101b6383a20dc06b00da14f4107844d1192309c24f42df8fae1f64212403f8b6200fa07fc351009244ac12a403f81fe0d44024812b1c8603740da803f05be106c2ce846523310b7e01f80ff210500fe0248e6b01fe390c0da804906a204ac06e841b23a601241a880ff1c8606d420d82df007d106e0fd90ad002900fe024835101fe04ac06e80e914e600fc5f1927f08ad0b7e2ae859a822b434403740ff820616c407f91bd022a11a472e41158b6246f416f8bcd03f6040423285930b2a1fd207fc0ff0b620d4402480e901ca045421e914b08361194250443d803a07ec7e98cdb002a11a422b441ba29610fc1d4806f05ca10f207fc5b106a201247f691c101fe397423591bd09461284074914b0a36110c20d8c8281ff0d440248fed0b6203fc0d081b5010e262c23380e50946128427783a9248201ba8e0c22705be095221ec43d0122023416f82550a260fda8dec3510092262c25184a1037613bc85cc3a9217201ba707c0ff036a383a3b4cc7b0e6207b43b48c4d0d4a25346a791cb06220e444a188731d42184a8ddc1e720aa1a8436c51b38a36149c34e4b778156058c5bb51af97ce2c028d3d1ad0dc6024416491a70f8146b63718e390f96469e24b8ec8a34b151c59851a3820242348548708993f16640818c9e99973954665915ea3272ba404f8ad2a31f2c8c9308b46a233446458f4a2f8ec628bc3e15181854a0aac1fe517d951e256c5605165840a2ef28b1c7530eaa21ca4ccc017002600544cc4c6d98da0b5440c47af8f5e20628a8c6b5218137763528af68cc706d491a44bf8cc6377425f899313b920b688e882c9eef052c7bb514d8ee61f1264fc013193d44d60ed822aa2572f340e9823094371b0450d511b853609f288ccb0f086e2d0a5b5cb1716d62cca87acbbd21e7081403750a78d6a2922842c6bd0ccd0eee1fc83ff20ce0ea415581730775418e303915e9227244c230411f87fa047c1fc4b7596ea0ff27fccff90bdd3dce2de8f72a07f12443e25017840a093a7fcc51d083a3dda721c3511c853eee1008fba99871ad43ed490b8512242c6614fe98606178a7d8c46708493e9e025849e852f15542f791c7052e1d8c17387c49f131adc3fd4f438b723d0a7b3c2e70406095a6c1c52b1b053c1607483369ddf0d2c7e744bf897e37720a4c1491eed3a8e17283f7047e0ab26eecddd15f939d635a844901461f6c1858a269be706d46f94e4796a22d0c3a68b56897f198c49284bf1a7137c6113870698b30c0c888839f05360dfa4c9c799175d208e35b902e904316fc6f847378e6e160a40bcf270bd91e9e2dd8c088dbf3c9c3a28f270dbe1d22334c3070fb5199e3d38f668ca725bc765820b00da114a2c7ca47083a2922238c7a70e9110864ee80f50b1e19a41eb92271f4e2084329882308e2052c1eb8669011a023c91f8d2b0ac20c0c2f484211dea4a822c7c0f513ba20ac8bc866706471e6482e430d902e2b3207ac9dd064634c435f86c10d7a03d40a581a51c0d03d64ee8d310faa0c8c62c8993108a303c5f387e10fbe0c34330858f01e9) (ReplayFast.packedGroup 6 0x1436307848b8ea61fb21dac04309150c8e651878b0a1a1bda020c013115d00ee2f9854705b500b61758d00803f0bc46d2401791d23e6a00ac4530dc5004e42c8015002e004c01d83b5108a308c01684bf06463a544838be712ba0bc4622827f003e269c2a385fd178e45d493791b50ca63acc3508f451cc100b61da8017002a004c01d8c23005a2f9c4ae402d8b8245d400a80170026255c00f802d01ea3a542a38b8f061e00ec72e804112be27f473083550b66438a020c015002e004c0208653189629ca2e0c02d12ae03d400a80170026010401d85c10cde16bc8cc4957802e00540098bce8fcf16ec479402d802a005c0098bcf002a005c0098957061e21143f387e106aa00b23f3c015002e004c00f90a107822e3c178830f108a241c4ee821b1d2a0cec2a388eb1d261a8435186ab236a26643ae87df0ca61b943f38f6523592f3e2d28fe894e719bc83b402d971e25747308015002e004c00f80d3008239741da8ed3179e257c8ba8a7313d216ac3e8802c8b8317047ca4fe98aa6355a7edc6290b013f262a0849c94e729cc3824e3f907e38fa704c52308d238227cbc58309ea376a76ccc0f15fd3ab64228c449d2316a4236859c9b5313bc27a869a9b2b2c8c3038b5a9b032a047838b2e807b040c0808dcb007916562ca81a3149135c669b8a490346166a61ec0d10add2a1e1c181ee950b25fc0084997869a33b2444c04b0949198e62f8c830206427a272c3ad0ede139214ec05d02f61b0c27a8419053a01ba2c9c5570892161402e86e8815729b425f8a86800f3134605854703de1fb42b6829502c61384437885b00b622244888997150a001c06b83130b26198c4a14007800e02ac6b84a859816151c2b684e1128210dc214875b0b26035c05580a912861c8468a4593981615b42708cf10b2621324f8c5531bb6160c228863a93533e3c7cb47379d5a11cc78d86b5150a074c11f86528a5b2f545f38af50e6e19044c9852d235d1cde2968be7160225fc2498be7097e20ac39b89a9164e27c44a68b2a93532f9c249897f0e6e1e644158e050e961f04295867712ca25044d4854713e231148a149a98bae129c6ca91328e6f20ac25f89b911d230ec6228c3d15ed19a6034863a8a5b33b41a687e9100e14b439b85bb0fbe3f241a78bd517ce154c6d48dcd08da2fd476c85370f721c1c0d190390a2619bc7f486688e6f2f9c249897f19da0d343f488070a5a360439b89a90d82154c6f4473781c6156439b8e638d7a37a239bcaf715f62bbc555916b1bba253438889b90e76169439b49a997ce33b41a687e9100e14b44d48a270aae2f9c6c089a91bd13606676834d0fd2201c2968be71b021554334c6691cc62b62334c97f09262f9c3f691330e96276c35e87911fb619a2731c807215a313417c85a51bd936065f3897f17aa124c57a8d4d1d22201c89986bd0f221c0c72a8211138e367482e8ad899db2f545f392731b022bd46768b011a9b190c5794ced97ce49cc5808be71a9a2bfc676900317ce25fc62084930fca33042d7804d15e244cc4dc89b30e7623a46028af715de2bec21b8ef70d4a1d346f080c70db61c448ab81e715561dfc85f83331fda398a801c55b2005398e18390b099db36046208d4d24e61f944bf8bd509260c0c21085af1cc633b459d910b162d33b689f91a10fda26e439d88e9236e190c676918f1e0d46de58a8b05164e2cac77b84370d4a031c36d81e7066546865ad8643165d44fe7298643214d36066208be715e22f545f38d8115e9442e5ea8493166631043f2897f0842398c5928b370a8e25346478b6a9b032f9c9398b0117ce25fc6a68aff061e36044a48c0b11d230144b289b9181a19dc3f687f109ba0a548858a2513ce105489f510b97ce124c4bf87e51a9a2bfc47489b92266398e4ed86bd0b1637a26c0cbe7092625fc3f28d4d18822bfc2d78e630aea360406389c5189a1fc41c18331060a0c1c89990a913b5398e6fd8af69b0315b42a38e5508422bca6bac9591372271c2eb85d9082a0a5a6b4ce6316b525fe5ea849317ce25fc1a6928b1812353465e85a50b5e262c026855b08423fb40b48d751b0235a491c900393b611cc3344d69936630146a58d69167936064c584210ab617c432085e92006442c18390a89aeb25fc1a68d4d236d30664158c4496f71afc5bd497f8be225fc6ba89af1832376c2a980e321b2355a6bac5a512fd2dee20b8faa92ff17c45ea897f0a5a20dc836497f8be212fc4158d751315004629680110b5e124c6c0926719822f9c5488af715562bc45798ad915de151c17c843712fe49944ed86a515f514b65f391a10a5a2bfc5808bd51316124c6608be714c228944f38a9115ee2aac5788af30c86151c4bf89db15f61a948218db10f1226e44d9878700423014710887e92ff116c2368aef00861c4421b897e8a5b2f9c2498cc1135e156c210852d0cd22dec4dc913315fd2dee57f8b7b15b119a64ed86bd1a1619a40204b7b95e23674474873b215a29845128a9115ee2aac17c905d067a084407b80f9179e2bbc38884371dee3a2c5bd856d01a21524501452d97ce14b48d051b797ce2bfa8d0cbe722b32f5457a4b6b962e2dac2b651439632253458e4d81860620dc7b783a30ffe324c88e816f1b0137766ee8afaa25708ac38350ada3422b62729ce5316b5429e5938b2f0e9a))) (q (ReplayFast.packedGroup 6 0x1bc15187cb0d1a16bc5d143b7906e1f840bd806d24ee18b431884f107e2463431b8d7f076d125e41b876f092e1f843fe87ff02f60a8c1f8806f09ea13c437582472319125e3b788370f961f7c3fe87ff0d1a49dc0bd8ba300de125c15386ea858b0b4c16287c2a14346b485086e4a2e716bc2368f0d0a4e3e528a4c82f151124b6284826311a624b403f864b1e05450e40e83d3008144fe0df884908011df627c82a91a4623243be4ab595721d3455a513988921ba280ecbbb075e4072899c1bf107e0d1c1d68cad080240341748c931776442a6f1caaf22f6378a416c82d1529354e3148d52a22f0d2c89c48fb86d623ec2ee510b875a438e4208804a19f11cc8a84fc79f8e1762858cb931561425e00e86bb212d42868d382a105d9427e1828307010d209e5dd882697a71244867465d8cba2f4a7dacddd1bd12f4e32f804091f724fc47d499d933a385c0f0830b8616021a2dbc5b717a5208e2dd882293371d7413c86b70dc6266c60a84069cbf1adc7668cb51d960c2c22480869c1339d47654d8f803a006450b86e49aaf1e543cb804099bb37746614c899e921fb260fc851085e2dfa434c2f1183e21a45c94be186060dfa5e0c2f91b1d266e3ea87430a421d1a483c7a517c113b64cd830309da241c35e87db0aa6377482882791a0a382419844ed8606024413b8e1706f20b545088c89066a0cc42768ecd0fb62f041068cdd0d861694036826b0842131a276c7d50aba156c3a1874909da131a5e0c09106063b343ed859b041a33743618bc100da131c1354c898606385c05c8d050aa616945278ecd1aad241e1818907065e0cc47fa837906fe06746448040920f266c1818e091fea09e419a8ddd0fb61b0c043914b01720dec72f8041034a241c0454e5f811e0f7c3358e5f0fba1662704c37906fe30a40ce8a11008219ac3d48e5f0fba16642ce87d50a3a1d22644c0b902d634140a885a50cc232224cdc3031c920e5c1a48ff506620de42b0837f0796010405c816b1a0a28440a885530b4a166c4cd8e08872b21147598a99181e2acc5e38b0715960e54725c421162e2c942a389fc872b21147598a99181e2acc56581f3178e2c1c0218b350b4a336c8278427072937762af855d010d360640c881b1bfa0694020432b8faa0e84195858109ea160a69bc4751a6e34e253ac34d1b4d03b62a3896712ca23a462689411b0220945ef8feb0fda07bc2ec8a7501d918de2108635106e18da614c37f06f206741ef46378c6e108431a817912a32bc47da8af515862bcc54882f10a8e3e6c4a489531b1a30944ad83830ffe1d7c3b78ddc90771aac17889508c6f108431a8353073a392c41d84f90c6e05d4614508f85e23d1283bc6431b6541ae0b7806e81c30384043505da0ce0dea6a1ce55160119d66a186fa838348840e040cb8a8e072c2b68feb01a2032c33a505184f2485a822c5f71e92381276fc849246d1ab63568edea0730f4c1e88040a00715642ab80870faa113c83a4fed88ce110424d4fe98d7e11cc7d8c5970cae3e562cd85950b2d3aee81e908e9cd71b94371820908a201ba6ecc0eb0c5616026b5d1730081352635a8b4699bb0aa41064b479a6e292237fc6bd09da40ac37f4a278c862c5a399cb471666190c5934667839617f46b54561879a0de227bc3cd00810c9e2b18561010d0b962cf859908da1722045c1a51a910226045825309ee13e417280890d8204ba172c0e30ab21612044c08b04a613dc27680870d7e155c3994087810e0222129c3451cca0ea4735408b868a1f5c1828307144e094c628808b089213dc7ce90b901d20c9c333408b860e0c143eb8a270fb20d14175808b09da13e47d8858501d20c9c4b0408b98a2094c6ec82eb1f3a0c1c18287d7144e1f641a283a9217201bc0748f67009a119c7d887010b1e1ecc1724089811602240204733a1521092172c401032e0eea129cf95064e0c143ec80eb01d2038c35e8345144e199c129806f05ca095c02684671f621bfe39987008ccf13dc220806f009a3372129c6bd0cce1f642768ebb084a3ec437f804d04a53e5635e8fe90cce41447ca4fe98fb215642ab914903f6289a7cad1170f223aea486c79112193da63c886bd0ec21f1427387409ecb04fc2f64ef1a0ce0f341fe4c0781a607cc1788da5180e2192777cbe715ad17162e28bd29da72c7c2fe8b2c9d371e743cd80409337266c26186610ab6179c0b786bd24753a5635e8f689cc31af46e14e5d96ae36b45ac4e57906a3bc2716c0eb00dd31b63218e2105823ce20aec2fb05fa2154257815c986330c44e14c4f8a8e3d825f6c4f5179f05ec31d4b9183da00144ff831702c63a6a5c7c909136529f61a58049040e3bbc7e9906b19f20c1c2218a2694e717dc3e68c4d12821fb439085d6949b19b43358040934f00d401b8db88583202c160880e93330d44627495f919a214409b82648ecb1adc3b2895d8ffa1b8c27a8cd092af13dc2bf49078b3216bc53e482d886e2a4a0bcc83702f11dee2bf858109ee18e20bcc3a3100205e441684bf0c3e03d20bcc3a30ffe200427c877b060600640bc8b5d00de38b405c904482f301a40bc8a2a905b0e8c3ff880109f21dec1818a4d053e2efc037882d02f20754515477b86060e8c3ff880117da316c3bd816f223a080482b48af905e395c72f88599722004a2e0c65918d9) (q (ReplayFast.packedGroup 6 0x262c2a2833915460b6c59043398ab6154c0428bd501da21142ae87d51ce2079c1ca88f30b16157c50b8705181e003c4c58ddd0a8a09fc1ec833919ae0b6c54b8a9d151e190c6bc91b1153d0f665818b1b04422b748cd8aaf0e1e37ac4cd8b1c85b70bc416d4395967a2c8c598873315490ce659a8a99160e2acc827870f05e2020a13fcc0f00ed041655989fd166503b62a98bd5001e303c5bc8545010a2afc2ad898b02e6041452c8a1d13be2a345658ac7158a2b343218077104a03b447491f31ae904162ad8c0f0aa62f540078545010a262c082855b181e154c0b98bd5001e2de42a28085157e23cc2c5898b0abe15746ee87d90faa0ce413f8cd913b62ea438283cd03b638341c0838302620e543219167171e17621caca99160e2acc7258b328673156c607855302e62f54007898b010a37742a286ed072a1bb44c38abf0c860ce44e388e9118a0f6454a8b032336378c58c43d99a6615b44168a9a867309fc55f91b107b2202a082cb7906720e240828a8e84ff09fc58d4395872a2cca1eccabf140249543c092531572301c54f43399ef2403c03b8ea90cf902162ae8631010a0ce441585890b56170432c904d1dfe0f648924589801e15146ee855b0aa618c40428339105622dc87587df0b12332457f8891153a2ca458d8acf171a2b9245bc66b203d20de5788d3315210ce641b866b0671125e24b8b369123262c7bc8aff22be26e44d988e915ea43c424b4837906e0ce241dcaf115222b0c8558af2906f19b48c580408f531ea43d580408f7f20ac6294085905618c404283590fc616244c940859bba021472646318c6219b4335919700811cce178803a8c6f2a5c5948b15160a2b248d48ab08b1f0bc42c74631905e164640e83d307a2407c0204497892e2c722c7c9431b1a25ec4a48d5f22c22a2c7cd8ab08a53157400e801b0b5e11942cb859b03462e9a266cb2316622a945b58b5515ae17cc41d447b997a11ea264c6431af1125e54f8b2b1f362b421edca9d16522cd475c8ace861b08945f14307860e42a47d542b795fe2bc48318af4854712b4832427f967e2c2c5678ab713fa2a72110ca27162907de59385471631061e68f8629243e3f6a0bac98716622c9c5828ab1152e2b7c58a8c01165105ce5938b0515622b2454b8c07162904165608add15c62aa44fe8ada81df023c04687b0801f20dc3f087df001e0a8c64980ef10020ec483685b306b102be35f858e801f20dc15180ef1002368c8368f6f0eea125c0578545001e2fac266400f906e03bc7b7906d0546324c40083b104fe003c057875f0eea05b42a2810512a103160628086820b03042f685e90a3e132435f899e815f20dc3ef85ab106e1f7c2d782a3192620dc077880107623dbc13f90ad07b61d7c3ef915320da3de4119817302da0e0c0aa874b092e33fc05786a11baa33645358041020a23743b6833d067603dc10881a70b1a1c12082c105061a1a9454f8d2f163902be7bc87d3184a0c342c886ed215a3de449987d3126a24c447c8c251bfe306c5cb8af502ea0cf419d836506c602bc0c381cd056e088445e88bf113e22dc448888f01fa2bc42948f9b050a07da2c8cf7913ba2bd45788aef126a306c21b856d1f1617cc3858b288a531b6c5f88e7a899b161467d8dc1133d05d68be8adc81df09fc077410594122b32077c2a30c621efc3db8c9302ea05bc3bb8bbf1716125c3af8d0f0be21dd43a5883718761f843ef86370b6623fc60782e307d203bc7bc8357099a04142c681df8e0e1c040ef822a899b3de42668ac724b61cca266c987099a2b345688ac91c9e2b12266c9871baa13342a38f45193a2a6a266cb2b164e2ca490a8ab0820b26bc26685290082069c2c88105211a1c0247fc8370c6e0a8c3bb8bbf1716125c3af8d0f12a220dc3ef85b30c6e491a318c2a30eee2efc5c584970ebe343c41b86370c62303c4a8463184fe18c2434c3d307f91cce58d8b1910d22aba0f0c16f1a0e0dec0f0827c8c630a8c3af849711fe18dc41b87df0eee2efc649817502de2e2c687805d0be21dd43a58d090b6618c45b58abe8c631f841ac83fd1762444c1df86310e660e543218ac9165221a45584bb1a4b20f92318c3fd077e483c77880411c7618c42a28d8b020e167c28b8bb10f9118c66ea8cc705de0dfc12c863110220bc481246318c622712684c8371875331e55f89871baa250c4e28c9d24aa1ccc4084c9d92622e5c36b90b122f523fe31b88370fc21f7c1518c9302ea1ddc5df8b8b092e1d7c687805d0be21d2c663835907fa0efc2d7827f1a861dfc74d83cd1ef223fc59b8b2515662c1c6848dfb162d23fe1ab88ff162a2c6458e8aaf22f62c0c32186a50e22327440848ff91fe151c5648b27152e2c146038ab091ff42c456687331df6204447f8d32a16342c45688aa7159237ec56250b1a1622ae454586a51e8942c60f982db152e2a7c5498dfb8d4a1c446c24357967a0d5c5914d4387ca024423a8cd90e0e1b041154637906e1f7c1518777177e2e2c24b875f1a1e324c5f381791afe09fc2f88a850b5e350c31b82ef223a079c4c38dd515e22bdc6fd8bac9a872bc42a38af296d7469459146379baa42b449a87d3183637fc5b58b010c6e190c8588b288c6f375449989c71a8518c643e82f115a2409439543b7878243fa151c8370ffa1ffc0bd87df076e) (ReplayFast.packedGroup 6 0x27740a9842101ea342603b803a99ab0ba481e49a390923a6c4d18cd487a70f4c84c4cfb8fd2312c7234cd79092195c32d8cd59d36010417187c28a370bec28d4cc783f6300a080cb610b36165c0818101168d2d863ea8b611bb932762788542807b11cc23a803c966f3a6c3e2425d84ba34fa599cb37166530a65fd8b410eb2108a5fdc7550e9a107a59bc74d166d2e9e2258582961b170c75b4ae7963a1d3458c4ae3961a1d345844acda21e2b3254dca9f0e9a2a6a544c8330f322a22570cae103360062570c0bf0336054256ec5a108ea165a434c1b910d12b6e27a845480cb328c3c5806495b307b436c4ac18f162fea554ce95145e296a547c2eb1fb21f14424901490cb06fc42489988e6f099c0e8403b95b223cc2d785b30b562a3c01d8ada82d31cdc381403b95b232744dc8ba715ba00ec5f38ac101a62114570800f15d648143a58169129e254c5cb8c2518522b8c8218ae70f223f644328aa8985300ec5f38ac1174e2b7435a8c290dc905a65d38add02d200ec2ba8ef7084e3a9c5714c9d974e2b7401d8be71582034c0b488e911c215d477b842715c630a467c4c9ba00640ba61bc8451d392b9681e858693c7342c043416982d22e9c56e41698aca278c338800f02d12b7e2ad858893c72f545704341837a3b6a01dcad918962b941a08ba713ba2b7c56e800f15d617f42a38ae1114a2a3c5f38ac11ef2278c01d86ab03ce32cc5734c2983ce007a5d3cead15b1228635c808686830d0460c88a095db390c2c1434195c6003c5758aed11422b9405b8aa90e1a0d0205bc5a5001e302460780b686832b9457188a115da086c2d285530fbe211485683411916116c69c859b0c8203dc6cf8e548683260c5d08dff13920d047738e549143277456f8ba715da30a45718add151e228461b8faf15b130de57285470d46278c2fe800f15d5278e64d8ac091432b842f9864315b22b942a386a313c6297451088a11c423dac160887f001e008457589671372303461b8d7519373de47a248a18c8617cc2a389c7138a272c0108941107225a44508f5923e62ea409c4c29914a2b625d3cba7178e2b625d3cae313ba2b7c56e800f15d617f44158adb086e151c57283210ada1d2c3a6894915ce242466487930c82206c2eb84a7206630a2288c1ed174e3e1215ac511056a21ea61bc5fd0a8e0c3c4f18a5d0fe21fb44a6875715ce41840b1815b0ade25244848f590c82332457686431f5e2b82614c66b0cda40d260fc2eb0a8200b43e5875f0ede1ddc6498d0f18033b7c0de85271dc60ff416a804097e332543b78c1d1cee20141028bba9763196c0818e909753191c5ed40079816001c0e54ba78f9a1f44208410d821a1b5c36a81ed183d2e9635f86c122952e3e0c5819122092e2e2d1902e96f716e42c08f0f01bd2de607187da96ef30dc2b74b6b9ca234d2247c70b091d2d760128b76932f00745bd4011932e004255fc55d157d2d560a38e06950b377489e4a178aaa285a2acc7911cc1155e2ae8fe882a7265c54240c1897e0302079c1531bb9038e2ab80f2810f038c04341418282021a0a3c147010d036e06d808681bf037c04340dd81ba021a0a6c14d010d02ee05d8086817b02f404340f38ab2021a05cc0b9010d029e05380868037006c07941518036054200cc01902a1041e00c8106966b039c3158cd495af0c2465a4823a006208a1edc3db16352b3e6478836957f39b42cb42d784ee0b5a55cca4d2436004a51bca37149e021a55bcd951679050e0a18086861716642cf85a908ed0c26184830a951b16a43fa4a4b81ee36e2513c6ab134240b250bc0e70c421602504c5f720ed27f617886a30e1a3b92191c70d0436230c475897b138a08dc0c7910d0646235a4efc08d1851267e4cf83a517122efc3fe499f900218cc5ae499b982e373a4b5cd8d12d5254617881f31d190406080908c91ff326c18b48bf9a6234dc89684731f2922f600e84731ba120b62f984370e222e9231cc55520b615fc2c090c9089618e23d7c5a5181117066bc8a770c82116c69c43d98fae38041ec424581ea169412245639d361c1a107c973041e01b45d14245848a17043ce879b0ac5170607a87af0b8105262aa81490bde43ec85747af81ea09142aa9172848b03d43f285550f5e20b412285630b1109162358707048a224629b84a28ac70f642b18040905b1ebc11390b28f5f03d42e0cc09200a12fc031864f0c2a2e1a07accbd01e916268b98c8281eb303c4ee855b01ea162478690b30cca3a6a2c4c589001e2f5457b8aff247226e44748af515862bc43038f0081eb12fc07a8589215a3de4007821117aa2bfc91c89b90b17367419d45638cca05262b1801b011e05222c4c99713b9157e048912a860f1f5c182830687b31afc3608086867311cc52542db903a32143d7817d87ae0102078c37f1c2e09f2076c2d1045d02165ea80850aa603c46ee855b0fb215143ea80ed15ea2bc40078b0115fe35340078ac313162bcc41b800f0c6a262c4a48c0b11d224244b289b90bae176433c915f21aa1fc4253813103521d2c1c1840702fa0dfc79981d5177903b65ea855b0aa6003c4c580850abe15746ee85450faa211460788f30b1603b47388a170e0a0b6c5648acb158e2b5c56a8acf0c86335c8078d7923622b4216dc84501da15743ea8e7103ce2f542ad8553001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc446f838905e617146978a909d53237c6268ea9162a2bcc772884712fe2a5a772c7e91d73262c6df4ea99d522bc44ca8c4b162d3aa6626838903dd319e35e8c66839f29840e78a691d5a29fa4b0c8a906a60bac2df85bb12c13a8e18c80c71ba5073e62681cf1b7d23463668f4e839f31342fe80ab200e01cc038805111ee237c1c482f307820c642468c7f019a15a409d8943114623440e7440b8812102a26fc4e109be1fca74ec2e3109206fc89f83ff00ba428a748d05b0bc63e4c50889249d1b05341bf4e7b9cf612fc5804e7b897e2d6460780f49ce3416c31091649cdb1f646b28ddc9cc30e1c13241079b9a2fd40d181068767038c2d190b709a6160c51d804b010e01bc23283b29ca731347f74d699ad21fc45ad4e4d864e05ec0bb8f65098a03120b0c16102c6044a725c0df0b05389e153817700dd309e193814d0bda447c5cd4b818eae3f8c21c47478eba1adc37287470dc52d3e29d844d09491d1e4e8844d08861d1a59ec0e10b012ade18487da954b154c2c444cd9702427a07acb01178e03d21d9c4f109390e562248ad686af03a41d940f5984e003c07a8e4b061e2f54178835716462a940698ab716b62cf4713842116620e547cd81e711d232cc4dc87ed0e9639dc2668b4e9c4f389c01d4e4b9dde2c02713c3890cf938360a989dc99a7154c2d28d390b36068c66940f58b4a03d462088f306b103d607a8b009c0f037c2c04e0183723bc200cc19d00310cae18186c50656021c19a47478e861d1c29084c69573021c198484f8aa616946ed8ab90b0511d6069884e84531f546ee87010e0611d41144dfb8a8e26822c5c9b905f20f042c54de38d7e1b040434d9f95e617dc57f455d8b5615747f3859b0cb649724bfc38912b5173e2d285ab0b9e078c4bf8d9f181e434a633c7910e852e6e5cd8e170bd217b428f80409737052c5cd48a19c361eea40bcac30d761ae43ea857f0b0628ec06380b911421bac3eb874b00ba13e462d806f15fe0a7c1bf881691432bf435c86bb0faa160c06f80b90afe17c451d8ac30d6e1f5c0f387e506b208145df8aff077a27e4078803a87670ecc1048c670b060cc4224909e87670ccc1d983368b2743f421043b38fae164c84f41ff977e0ecc0ff46338d7622820ffc633177e316c10481ff066a1f5c89c909e83ff2efc104863318b615f437481ff114135262fb91b898bf317c2d881031a92165a6e7ccc3135e0c226d1c81910360f54526417d8cba05f26cfc077084200ea6c5c359188133ee37386eb0d761ae4464877307360504078405f9aba017c54240bb81761f6a669c97724ba11542c14c298d7a44b2568c17706f9209e1d78826958b0b548934aa783720102545caa715622abc5c68a8a95272c145628b03171a2a4a54fcb2b163a2a7c5c68ad0819717f40654b41952e034c58a4b339372271c710887082fb05f440e4ae798f6313436a87ed084e3a8a566d1d718e92ae627a8dc0800f001c8b54a7b905645e445b8ab880c71ebc65e8062800f1fa47238ead000d03d62d28e0a800f1fa47238be70fd2391c00386311ca5001e5668cfb16662d043f48e4701ea27748538ae7185221146ea8cd30e96362c3bf87810f82290453d852b0bfa02544b3896511d23e6c0034d8b8a8e17f44058dad138e23a44998313039530a63f48e4701ea362c7298c2913ba429c3218cfb166527f617881f30646250c2a289fc9b171fa43188e469aeb11942208f729a9b21241758c629a1f40f47b64c638a821f2a5a4c6031c4d2d0607a8b48956b3d5481e4a9ba07a3d0a3e3c5390f8d21668cb88b710b107de1788c6312b503d63f48e47168245ac42280f51536211c6ca8d0e81eb1fa4723916b17ce2b3417880f5138e23845a08245156a30a457381f703e63692614c7e91d5a391a07acb410fd203d43cc8e530efe391c5b7803b22d63ab42104b418fd203d43cc8e531d3605fc3bf8e471682429c8b58be7108a2b346a68a9b1aea26e44e3880b101a19241e38c29188a3fbc5734d758fd2391c4228c4511c223a43f48e4717ce2b341788ae703ee034c2fe85471b4a1b4c2b94d4d8fd2391c452916a81eb1fa472380f5108a45aa07ac7e91a9a391c3a587c10a5603d401d8d8b1aea1fa472387e106aa45aa6cac5bf0fbd35d63f48e531c8e35d454d8b330fd2391c6ca90a7188a10826cac7e91c8e02544b388e91f36311457340f581ea2ccc6c5c7e917aa391a07ac7e91c8e03d46bac52d159935363f48e470e9620ac3e08d4d16660b6c6ba803a85b720ac16d85191b0135d63f48e4701ea2b345f3916a9a9b1fa46218e468cbf20c46fe865d10310f4e32f83d29a8714dc0204d3782962dc25a0c7570ea62d0269ac5230a3a179a698c6570cb60102636ce9b0a261c1a3e3c8330f8d2c4e332866100812b8e3e18e390f6103d68b588450fd203d4187867118da2a6c58984bf214e31145714c6d9efa01da5a4cb3f0e9a2d22589c0f5061e19c403b40f58fd20d746368e531626429c05b80f498db1fa425f90a716271fa41ae8cbd15362e3457385a512e202dc7294ae3971a2b9a0fbc1f7114a2a6a0fbccfb16662b9c3f48bc715c62f9c58981f721ae2b345a0875513f628e40698d331292254c6058c05184a259418c838900762a242108e5318da429a0fbcd0f03ed2dde0218b769a3f17f40034d0f897e) (ReplayFast.packedGroup 6 0x151c3af8bd115a60bcc21b8b4b0d4614fc7db9264875f0144007839d15d2307467b85cf107e396c58f85470ebe2f4456982f309a20e0c5a5870b086e1a8c38c8a05148a0ebc87b8b590efe3a4c6c687d312f625b447e8ac10de21bcc36c845d038a07d474f895f02160d92161cc1d107e1d7c007853d0cbe2d0c1618ed51575197e35b9030875f0ebc60e839d107e1d7c3c99137175641f2161c1f30586003c41f8e5b163e33dc2e78547073a2ba4179838312d50b0e41f800f1a421a8c3528b4b16a21d7c7ec82c28b9f003c596441f8d2603d2176c60f1cf9008e02880231e16011a028ca6100a229546078a7e813b21241fe87c903720272159c46d18bd073e3b78c1d1aa505f62d1844f200628ea055c7d51b1e377204ec5390081026e3138f5c813320c432f8dfd0f3e05f204bd0031e2901c6175807080eb081c19787d719c2427a039cd4d183e1dd460e407186a2364202ac14100dd014653f86ff14c22114028809900aa29645e38a651d663ab45288a6913ba034c5368cef0566072a02acbe714c1014e220857e80a329fc176805300aa01c4039807500a2025c20f81cf03ce108c04d871114ca412c0078a7115062fec04e884514c102765f5884714d1026e029807500aa01cc028807108463aac4618c7b0e621bfa04bca7f17aa29fc0e781e714ba025c2498a59001e2a0c53280990136173c2d285b312ce29a452888971e55026e4798a60812f003c54186b50136025c04c809d100e310c3cc80ab14e21c0c2fb8211145e19fa52ec233039e11b435a87010e0a1e748004a2f9af608d20e7ca7f039e1bfe0078a82839f0bb437f8a5900a601d402a807300a201c42118097013228bc53081cf14e221147598c4514a229a40698607022642243f641cf839e2982423c6071b5e3fea0e7c0970132211c2db8a5114d2034c08988951816073c0e58a5d084229b2517c07500e601c402a80510e9639dc5fd46ff94fe003c2968a828b9f29c42e78ffa85db29fc1768a830a5a1bfc35e82331d2a2e6489a46ff8f2229641768a830d7a01d4039807100aa014402984e7083e2c0437f8b23145e2da61088e949647230c0e78a5d170a0e6c5304b0180a60154038807300ea0144273841f05da2a0c4ed8e95176e10741088309145e297403c88c28dff014c02a807100e601d402884e7083e1e4452c82ed15061af474a8211145e230c0e78a5d06fe2edc3a18d23028a1bfa517c1f30136025c11a44e78eba319a176c00f14fd0b0e35e87910ebe1d0c3a087c30f8228bc16184e705da234660e8e3e8c2711042c145d38b0a109c8dd45c5a13e094a281c5030cf1138e0dc86911aae43921b4c347227d0ade138837e85270d14653420fa456160207ac353108a0bac6118d7f04ae074c10740b5816a03d209dc4c5061102d66078b00812723243b9915480f30adc0498b59012629142e28027039e23dc6268389200e1fc414984e3016a0f0424681c700f208cc0f98e8f0e4617140138c4d200e0e243f884e30526073c43782b705e60c3c1b4894300ee2dcc3094079989a401c1c487f109c617141498027039e21cc0498a4505e623442e98079128502d646f8e1880f31714626900705260e243f884e3039e009c43b88d310e622e442d88a311ee0bcc0fc8d4f04ca02d409d807903122c8a598c0bf0b3d2aa60df913f0a7238e43e48e3b00ba27b2309c6710c25174e62683890fe2180c80384e3039e23dc17985d315512c8e7a8848c955323444a14369839e31341c490070fe2180c8b184e3039e23dc1c482f306d2174c4a142b7989a0e243f885f1056e12fc04988df05e63a8c76943698d661d541b448439f9a038a40ec8310f42197440e4819948a28145b443ef9062207c81c87c70a720ba41f7903d0d350f4640d881907a219721e9c3d313450da647b8ee10e460da22e9c5d31d42071c81443699d3e0da215bc4bf012631341c48e6f0fe1024e04982b7189a401c00388f711760e243f885f110852346149909b11a1210e41583670f26206c1df848d04b21b7c7dc40939176210c0498c4d07121fa42db8d689177210c0498c4d071222ec59881ef164522ee4218c4d0fd2310c75c4843812639ea15bc2b7108612fc2e788ba92c311445d148438712024c15b884318861fa445d85a5131522ee6268dbe908731343f485ab1ad10ade46f8c4d07121fa417987df200e1fc45e583190e9617c40f380c70dca1f5435a858113ba210c4c54093856e16dc04942b7856e2bd44228c4501250ade04981cf11ee31341c487e905e638a480387f10e96138c2f882b70d9217140f3802705261bac65988771176000c119896103f2367c0e38eed21910ade62683890fe2401c2718e29039e23dc17980070e320adc4fd8e8f078213fa15bcc4d07122ffc04982b715e617140f381f312c22ac22e2c8df17950ade6269007000e0e243f885f10126237c17982b71e420c7215bcc4d200e0e243f885f1012615547c3871909c638a45ff81cf11ee0bcc01381ed0d9a21dc42d88d31146099409885e90c820f04744848d016a3d4403c813a8127237c6268389056e17145548093108a1f841aa8d269553171415b8ea913ba31341c487e906ba401c3a58d2f0d92459c35e8791108a2aa43a14d2f989a0e24803874b13ba237c58c86b51da1171662582b7989a1fa4187835d056e)) (q (ReplayFast.packedGroup 6 0x13c41258f18854301a48a682a117792f460758633249a01ba4d5c7d520d2038a363c1a31a39178e35c86bb01b912263b886ea853307ec14941498532052c046814907ef15545898ff91a7105260a48afc8533178c2aa86c7098a1b0c244905b04e244bc15589e084fb1f5c23387008293052c2aa8bd10cca3fe40a481950b3d05261e68d3704fa052c3328d250c3a46544d591c705322f4430f808f0aaa17bc6de83990be2178c00e808d1a560bbc0d38ef107ee03dc08d81490b461f74026835b04a208445ab8dab0ff5046e08d81170b052f461e685e30296155426284891fa2416c13891948ff7001c3f645e38296178c6928309238e3e4c5e881a10aaa3b3406285790b31178e5e883090aaa06940d185e30ff612225e8c555011e19947bb4bc996ae353c5a1427d8aaa2f2413e8bd08ff7052c1bd8f93097a45bc726806e84fb09f43ae8b7d112609c482d427d88921ae400e8bc90296023469583030ff6471c00e808d0aaa416c13e84890b0a278425c83a702ee419c1de4bd181462b5c5aa4bc9829606948e3855517a22f240a581a5238e06842aa911508921d741848f1d01892f460a581a51a4a471c2aa857d1793023c3fd8f890d723dda5dbc6b90d763a325cfc327029a17b25cdca151b1917e63aa875310dd177e2ef85db14ba17e44394b91a45e16625c2c55517352dfe1008f7e84f709ec4374b7398f232b25b5c2f1138e27144e58d9d189a25a42548d490fe229641e38e23043e2fa2137c26f00dd2d9e7fa874285170a2c46b4b5d9a0a2dc214bc9591372271c2ec85d71a960a5a40cc84d10dd197e43d886e806700cc32f405180a22062599c0511d1d2c8e0288e82961b00cc0288d1e93fb00cc4fe4b018066014459942a380a200cc151410d80a200cc08642b580a200cc15a432380660c8a496c03300a224b20aec05100660572570c051172100be0288033005d032e019805101952a0e019805116b929fe01980511f490a5e02882968ed301440198768876b00cc02883b494e301448a74a6f80a2458a010c033004129b601990c2920701444814a4380a200cc52148d78066235a2b5c051006615aa4a5c0510066252a534c03300a23a7a533c03318e1215e019805110ad2996028906094c3014482f478f806601443c74a5d80663a8252cc0331e71280e01980511405283e0198051141d29560288a668ce700cc3394a5180662dca522c05100663c4a520c05100662daa51ec051006633f2085c03300a2042a51cc03300a229ba0d7c033035d1056019841491cf00cc02888e6801700cc00548518066214251ac05100663b0a518c03300a23b1242ac03310a92136019884c945f00cc0288b6690ff00cc028887e90f70144019887a90bb00cc028885c90eb00cc028887480ff00cc028807e90b7014442d487780a221da02dc05100b521ce0288872945b01445bf486f80a221ba514c051179121c6028803310e1289601980511a5128860288b9e943b0e5c2b045c38b863e9a50cd03d1ba5285617c8ae8940b2d645748b4b16861a8c74449c18d7e1b0480c46ffa13e1bfa4d3c1b5020604a24b5c3cb06f9211e570859a8cc716c4331846d135e166c360922e9063076406e86b904191bfe06e83308de716f43798f9e8c27427c3ec85bd0c2513362e181bf099a3ada379d09f0fb2184e0748612899b15048108e9d1a61107e0df8b0c848f3b8c34e411d974620141748bbe806700cc522406185d62fc201cc6b5099a49f493d907a806f11b45b08b6c806b11b42d88100806728943798c3b0066013408e80351afe107a01ac033142a00e451e86f3187628a408e8a39143200d42d585a5146a28b46748a1d069233b201ac6f31902287408e86f3187628a451c87111e7a211c46040338de630ec514811d147200dc01980350b66333c50e82f11f66286438881f300c1047637f8a1d05e2047437987de823b047401b8033006a16942d987dd145a285401580d3143a30fc512411d807228f408e8c41048e28c42108a21197e285451680d305e600dc01980350055091e3f285ab146a32fc50a8c41145a00cc01a824712a6226c37f8f4d14391bfe01c84931479091e01c8a3d1f3604762498a1c807329144188039188a28b401b8033006a30ec3ef8a290b661c3c50a8a191afe2874178929880732914418803700721bfc35086ab0d46290451c875d023a1bdc3bf8cb317aa1f0c3f087df048e42845f38c3b188a1b8c372910913a21d1237fd1df023b260c6ff8867148a20c401b8033006a1bfc50e8d7f143208e40f3833f05f200ec7248a2480eb081c1a282eb1fa6095c12783ab1e8201d4820804d023a22121d5c345040e0bac12b8fd307520eac3b88bbd0dd61ae485f844d01ba01324afc5a31e3d225e22786330b05211e3b689a690631bcc52246ff930637fc4d346f3908a2892378cf19040a2efa36cc0510bee38143f885d70bb20a5426c815b1d1d1a4e35d86b91c95197e17d9288875f09e41388147027a12ec03742c38ebe003c41f8bd115a6197c34983af05861ffa349c75f107e1ffc3c8875f0d7a1d0441f8bab1839197e41f800f0eca2d0a1d7c00f0ebe20fc58787ff001e20fc72d8b1f086e2d2c351875f17a22b4c1ce8ae919ee0bcc2e785470cbe0ebc1758d8d157625b44e0465f801e0e745748c1d19ee173c41f8e5b163e) (q (ReplayFast.packedGroup 6 0x405411581db0e8905ce2b2842100760464706827e823303d405a8565018206040088421215a046440791570c0e05cc4d988f51372238401d89dd02a6457423dca411585060608c80b50c0e151c3218af715de20944a48c0b11d224244b289b90bb219e43f687f103020a5416089e714b1046630389c5189a05cc08c850c82e715943f889dd0842054c8ae41198c0e02d44e28c4d0ff61c643f887ed052a25044e388e90a8e190c2eb85d909b2056c5af810593f62cca010c02110fd030607a8105023202d42b289dd0a1a190c2d7847b0d9223cc0608cc102e61d1c8ad41738c86151c4e28c4d12822be44f38ac3251e1b62060c5af08f623cc6d3810506b203d408c80c1016a15944ee850d0c8605cc01d8e55215a16ae57c82f9095b271c5558d9d172505ce321860706ba0c0c25689c5189a1fb40f789c711d2151c0b9856d17be138453244ada2b646c46ee8cb488f711ec5e38af68577301448482ba88f704642d7847b11e62be223dc0f5020a046423d85af016a15944ee850d0c86151c30386a3095a0c3c70589e715222aac14b91e911d20bb42b7802101a221ca256c6a301ea04642b289dd0a1a2f1c3368ac288f702d42b289dd0a1a23b46608af915ee1a8c2a38ac308f646240f7447b8d460e3c55582f103e6250c1914119820a046435a8c3b08da3c6c6e887050f66363a08cc10501ea02d42b2811908da2b7c64189db0a1a1dfc0038a08820b16ac07a8565095a1084286847b020a16bc4548af715f21a8c65e866d8a8e181c8478a908b57159425684210a1a151c23d810501ea181c01a890d181e2b3c79944ad88f6041407a80b50aca00ec45d89c50b56190c25680108b5716bc05a88a91ca912b64ee82450d7a2b7a23dc47b06a6369a23dca75158504166fc8c0f0182303c2b28ac302a611ea060c6c901ea02d42b28607018214342a38643152220dc4f380d3129223a41788675180a24244dc8f4510161c6c36c40f581ea2f1c57a40f581ea229457a40f595ea03d45f38aca81eb01342b28a9915ea2c1c08280b501ea1434210803b071222ec44a88eb061e15942868421241200ec069895b0952270c1e08e7311ba084447a8c2318fa2acc6778157111e06c444f88a681eb041405a8af5108a2a640698565160e151c0e580f51292254c62a8bc5184a0bc400f8d8d03ce1a8465986e712de265c87441058c622bd207ac04d15322c1c07a8104860315940a9425b8e521cac25684af0956097c130825b060236344a485ab145a17fc61e45ab821628bc3258fd686030c041b088511022192c51745898a8e11d21a4c00f01050ca642a88ce81072bfc5e3808283af051c1bd4173938a25044e388e90bfe15bc0ac85d8810716242d985890b56020c5a28b1103ae2c843ef8abd1546301c56a866d1c1a020c5a28b1103ae2c843ef8abd1546301c56a8a810cda2d6c0b98aff13160d24412894f172e054c4228b4d0652123c0f38ca715d51f7e04187df009a22dc07a8afe916f16ac2c447df8b66162657f8ffd0b111efe5b48ec08b132a8c57f8b1103ae2c840418b451152382c55e8c0715a9124e28289f483af3ab457f40838f7e3b6404186b5092616240428aff11e622f42d2896f0ca6075c6614083810616262d98ffd15fd020e3df8b111db22af45a6870f0cda2f5459d8aa315fe21145f38c4515aa086c59089dd13160bc404180110a8e079c7a28cb30d562d4a060c55b01821ad42c447bf8b5e23cc57f42cb859644d2336c63115fd163641587990fbe1efc5d788b70cda16346364b278d7210643714305860a3592592cceb0d6a3822582c8cd145d2bce06680d510312b2643d85f895630d1c782413b8aaa187c40181451f3204ec5c2446f88de344254bc0df245e04aa523cdcd08da19945a349f3889e3264349c7d50d2526c63ea8580923714f4252489181c61602118c231244a1e5c3a1446b88d622420cdc193033604b22e7cb2d0a1b05cc3188af289db07cc17883171362237c3ac832282eb439429c853f1c0201020b9c02b17aa2c92015caf300223ab458a40118b9e2bcc3388b2f0aca262c286802b164e2f1c4228b051d6605cc0088b2902ea35041cb84ed000d18de7dc8c5f1bb5163e81d880c8a1b303c579402b8056211457940a593a23f2a015caf310b230ec622802b014a2ca2015cb2d1d662f9c5968c4b165a315459285cf13162cbc5828b1515621c3c56482f104361bb405a8a97168218dc021802b0cfa079c07b8391010a1434320859f08b632cc59587810d56163c48d852f147114366f58cb3165502965968c55187e312c03b803b0b9e30ec6228b2f18aa30fc3f0835518962c9456482f1152e1ad44f98b1513162d0433e8085117a0e441c78ad70ca625bc59581c303ce02946d28a5111c221bc4dc850c85bf0b7c18441b786063f12093c1b72022049a08ec6b5148e0472634cc1d21c516566418dcd17ea1e6c2ca411d8ede20fc53c8c1d039e0472633c25f04b60a8a62fce0f1c85316e047808d08ee00741184c438c1a19e21a7c5bf069e0d5a4f0c9e10cdd1bc6634817d18b61bc2335c66b1fe101ee2a9807a93eb21ec4fa466980da19a260fc30521b12ffe043858086af03a41ab8dc501c5077604887db03ba3cea52fc47314bd1226228848897f72bbc5618aab0e1e124c57c4bf18d6e1d02125c44f09f2) (ReplayFast.packedGroup 6 0xf4641a8e571e2e0f443d680408f27038c62e84de865b07ec19688908de706fc2dc809b1b6e0ea490186f3009d1b9e175913e88f7081c23d8a7c8ceb354417d833a82c7058c481466d8d6e326a30fc5a10cb230bc70885968bf71ad42e0c553171516be74d90b489170d14245450d8f221f12285c0e30afe160422580e100dd137e0718bfe8277267c30f813b0612309a26cc2eb0f223da4129827d0b89065e17583f9195a3f640cb8e9a8967427c51b44a5884e3a12250c04b142616ec22788f309420d642a98465112e430209dc61f02761fdc449441592ce26e44e38c0d0cee1fb43f8841509ba299224ccc4d128235ca24bc5bd13e512566fd8b1e89232f6452e41158a7214fc42488b5075232b40cb81bd0a260452245c2071f9e1b9c84f8443009a3ea223dc5e3217d10de3d58a4c8853082c78c442385d23bc21edc2f11ee90d7e35d87d713a2082c5db86688603113c2da8541012e1294102804a812f113c2da8541207a025c44442d1895617ec2eb429586a238f213fc5ad1eb908be17591fe841f081478c41d9808219bc2cc8977142216042c18bed1c2d0606294830910463b3413f904121be0f740208d5705c209dc14a9059190e09443e2849509322a142c1402b97aa0c3c06087e915ea2bc457c81d90b760d9c05a8553030237e429480b7005617c46cf820f09a616045c38ecd150a038458984911a4642020c0c30f01822bc40ec85bb15f208bc57b855306ce2aac386818080570c3c0608af10b7608bc17885530fd20d9c50980b515ea0d6429480b7061200ac766827f077e437c1ee8ded0082313413b87f107060a567468e1713c202fc2cc427f8aa622842c085831d2213d431d816f173900ae17880c115e20c3c57d802b0ff508be2a9844f102e2e2a015c553016a26cc6268c051bda35e426483bf0c8200ac7488b86841f154c2f88d9f041e134a116c60b091507660608af10b4a25c40ec8af915de2aac38780c115e2154c0c041db92f627142e0418197aa2be405a800300762aac0608af1061e076c72f818083b72aac57c821b016a2bec94b8e030c82260c2cc8dff149507660608af112e22f5457a81d900561554187822d03b6205c738857e845b03040318af083b7030457884490aaa401402680b5016e18dc721830915ae39c482d8a111d221b8417383f705a209420ecc0c115e22f544b88af9016a40145488aef13ce2bd418785f70c86332c5b5915b00c6154c1ca8cda83032bdc35184ed071e27f20b9c855125105a636086bf01ba286a09cc0410a72195c8df4119886e1c446f040c197aa0302082c1f3003d03b6116822f01da0b4c65540f58d6e3ed413c81e50e860b4c11740c1802220ac61d8011020a4a2c41580c1097e143453d803b01ea22bc6648793149a206c1df90e715562be42a3821b17821a8c57b40f5802229ec01d80c1097e14342a380f50c0e04646ea80071f05046608280c117ce2be4008810525162f9c53d803b061e12fc286854702321a8441582f9155624c410d8ba117f6364c5e04119820a2f9c008882b199e29ec01d928b097e14342a380f50c0e0be408c81e70dce109c93286ab15f504662a3813915560464577413985f2230c4d08afa82331c3c10d823900862a42082c011020a20ac42c8ac2820b004408c8c571efa20bc61d80f50aca22bc08284bf0a1a151c30382f114f6218c01d838918ca2a2c5498a9f01aa03343559211144e49944d988dd08ba137c5224119802212fc2b287e912e229ec2d9883a820b030457c80c1002212fc2868f7d153a2e3453d803a8183163400840218d6a05a2008c56501ea008400884210076277405a860702a601dc6078ccb22be45741e089b913663ffc47088f508f5008606089cb12d2271c47489c50a8e008407a86070ada181c05a8c4d0fda190c2a389410bae13643f882950bb2056c3a586c90052109c43786d90dd61b8c44e8a7303b21ae449980a706be04e45ed8b0c818303d405a86430a8e172c01085650c0e0304082856d084e057c8ad8be717ca0d541ed8d79092d041607a80210182151c30381050e96375c7534105816a190c160880b101e151c3038e05208a26cc28589090bb20624517889f1a9615bc05481590271030605a86430a8e181c4a488e9121226e43f687f1052a17640ad874b0bae1364253880f10160b040c4877f0e3a142c5f88422804303040b9850d023203d405a86430a8e181c01089c7138a23a462689410fda1fec3f885d70bb2136438c815b052a041441289eb161621dc351890512663a241788392804303d405a86430a8e181c407880b1a960efc3bf803b0042252447489091372175c2ec87ed03b61fea010c0b501ea190c6a5803b10161dfc40783bf0a8e181c0c0802112b226e42eb85d90fda076e3f884a702621d2c1c18dba804303d430380b50c86202c0c087191c420b042a3802116122cfc7f590090ada28bc2148927128a12cc2eb9045127e1d6c4de82950fe1008671086430582151c41289eb16161a8c80480208303280441290da823303d405a81730a1a190c2a381190182181c3768301030226e44d98c051212175c25381db000e38846a58a09101e0b043c7850b0e4a21fc4998ca902b9076e42286bd181e1e444ed8e950e821d847528c2d04562ee46844181908a1fb43fd874b181e1e4474a87c1058a)))) (q (q (ReplayFast.packedGroup 6 0x250c39381230a9e21bc02d88cb109a24444558ae10876099c5b582c080bb003c04180c10062045c71580530dda1d7407a8421114a01743a38085014501760078083018200c408b8e2b00a61bb43ae86b70dc61b946ee80f5196a02f410540538062108400780830182045c58d805d016a088458b85cf0f22014c44991b10e96422c4e2405d8f464522029c031001e020c0608b1b022e38ac029808d04561af46ee8ab70f224292029c6bd001e020c0608031022e38ac21088af1bba1f6c55b847300ba014c0488d6a8033003c04180c10062045c715842106060e5c72491311fea2f841bc8a1d1a0a05ac0a8801901b9045e0078083018200c4578407b859637d41be405d8fb219bc029c5970b3e16cc68e403180a600c42a98ecd00ba01ec08b81410275045e2a985a5147601a403586c30882112420c841719a6451c2cd8597142e039c8438abf0206149c337407b80ba154c7668053006201ec0378181022e046c09dc3090e7a2ada08dc55300ba01ec03781810b4a014c3bf8a4f0d86111425d830305be11bc37191471aba116c23284730082040c4928641086e066405a880b197a271c02789871b3204b41aa8af7191a2be208bc0b9149e1b0c25d917680f701742a98ecd0b4a00c4138807b0afe376c09d80bd8fae0c2420c912e80f700c42a985a500ba01ec1d2827100da02f47c987d7061244bc5be829d083a18ec2cd85970aba046c34187e2817b00c42a985a500ba01ec1d2827100da3b341b78117017901ee138837906fa1f5c184912f16fa1074423405d8aa6169402980310e6a321c1be8d2300d2341c3bd4053806232ac071805d04e209dc0ec85cf00a61f5c18485a5059a1d2c1b6806f1476110422484170b36165c66981a301ce01ec4798bbf1a62109c0418cbd115235ac57c89b915ee261c35190ee86db13e44ab42cd8e822d9425d8a3b00dd014e0188cab00ba09c45278b790d7a0b3445b85a500a618da166c031059a0dec65580e300ba09c40bd806f030201740188cab04e22efc166837b02f601bc27a8b790d7a038c52789e301be15e43dd87e719b50b3602e80311956038c5278271028202e40c0806e83b309dc13881491c62416c020851f1cd22e7c1bb8d6e80bb00c4655805d022e1f5c8e88308822f293c0a6838080bb00c4655805d022e04ee52780b90701045e08b805d006232ac07187d706060c243a484190afe16fc6ae8e1b15a1045e02e80311a0e04ec6918cab18721d0c1d083a720ce1f5c36180b90f75017608b805d027713e4275874480bb00c408b8d0700b9045e0188cab01c616042c285bb072a1b7a02ec06f096a00c40378cab01c61f5c35b838b00ba02f65ea863a80bb26c42c285bb0dbd00c608b805d06ea0dcc52780bd01c6053405c8141033a00c469187450276131c60a84eb0b0904ee86f851f175d045e02e8373017a2de4527814d01c632d40a080bf017241cc27b85a51bb6213c0c087f50c75017602e80bd8aa63b3202ec0bd00ba038c09d81d9149e1b0c1b885a507ba00c43a48419083a13047dc8a3b0b0634e42cd805f059a19bc34181170fc50b361eb83d50025076618480e3156e0b3439f837f03b2267c1d387f909d23ee20ecc5a50612038c55b82cd0e7e0dfc09d80bd00ba076461083d5149a40ac2cb42cd81c62adc56b82cd07ae0f54020836d102a0ef48a58924877b19ac427436d859a0f7c6d142cd87be038c55b83090276437c0ec920b177e0b3402081a11d3203843b5880306da1d12166c2cd1c2e2e243a241d98276437c0718309017a01745ea83bd0b4a0f740ec43bd8612038c06f88b7018a19a40d083bd1ec50f7e09d83dd006104ee1ef813b07ce0f8c62343df89ee293c36184c106e21e543a4413b89ee038c1848ad7156e0dfc13887390e7e04ec3f3884e84d7038c0c0c5a51f2d04ee070914b00de249428c8523027615e4542413b89f615ec54240bd8606293c09d83972262414405e89e28277154c1818a4f1d9a37a46ef89e3018a068409d8031030209c41b68a2a83032f843a29053074100c63d4803082771cfc5f083a109d613a42c2405d897e15540a48ecd02760f7c02e82cd17c20e8425e8fd08277155427b90f90986187482d85ef20ce09c43fb837f0fae491202ec5551d9a052425f83df006201742f684c5156e22dc35e8bd50aaa3b3409d84bf0c6e16940c0405d897e1554766813b0c2a416c8908ab7133a1af402e826b0bc216944928597245e295c0c0c18106b2284a1dec17b077922de07185bf1c0d076e38681da9153381457a41db95ce076a450ce2f00dd227e01d8ae8912f02d45ac4819895e12ac40c42e785ce0ab2298ca2d0a61224e3628fe09123152c473488f8c661b848b44889801622c242cc6b9227105ce0b984b090770bdc42a483780f23a02419ce21145d20a67888a4c904b20a47888c85228507e60e281f8841b0e5c181833506620d14106451d8d8a1b0c39f851f0a3a2cc45f047a190ae2dba2c8c8330b2229343d08eea8b2320cc2c843ad907e0eb45b94823840233e240dc3ad1c7d142e5298e7680a7038c029850a902f038c02984de8c5f1ed43db88490eea324c60e862f18011fde16a81a50a4e010225bc2eb19290ebe2a087c080ab09dc13883af008212dc6be805489ef0f2c27b47df85d60d141fc47ad82820dea3d5c7571459) (ReplayFast.packedGroup 6 0x94579438b8ac2277a017c5c30935009e013802e86ff210480e4029805229fa1bbc6b514350dd60138a7086e701b462c4371868e1bca1b7c6bf21490d9e1818a1c86b720d443443598aa62b721aac5bd166901ce420807286a71af4483434f868a42e21a6c6bb20e90d2e35e84708693154c4af4323869611ea186c6c106190b96649877c85bf1ad465d42db882e2f4a166c5e70b9d0b1e2f585ce853b17bc2e741698f8a1f041718168851b48bc5c140bb81760312008d22f0021003e0078f228517003c24a426b801e2f22125c00f173509160078a148487003c1724051801e014211cc00f140908ae0078edc8443003c5c741e3801e39720eec00f2325076e007911883b3003c72341d7801e44120e9c00f224507060078d208347003c55d418b801e2ce20c0c00f15f905e60078b5082d7003c1ad4169801e212a0a9c00f16ad05460078b0e8293003c2e4413b801e2c7a097c00f15a504860078aa08237003c5a540f5801e2d0a06dc25106a20132059c5d70bba062c05940c181c6021c26f8adb0b0502e63868950816f003c2c88afc816b31343fd40838a76127a02ac4ef1cce150a029c2f7103100ee18481d680631d0c02a87408023036c062400f80622f9c5ea80310c6202dc0078083018200c44228ac7016a1f84018801100a600ea05bcead0061018e414882480a70d4c0014031801e020c0608af11832004401d803117aa01dc007808301822bc405a8011001e02dc041403180a6003c3d7803080bb12fc2e7405380ba018c029405d80c62be402e80b90b9d017602e806317aa004401d84bf03c602d43d390ad05f22bec3c0851517d102e653a85cb00c6003c01880b90235017602e80f50b761e9c6608063002200ec2a98117017202d4856811b1ade342c26f89e320b6160c3b1925f0b56004401d8e5516de19043bf903f1a71046e00890ad016a00ec17c91590b9e190c57c84ad1ca9045e84f8d4508ca1b1c5ee40f59882018c1a6805281e3177c2fa85da81c3165c363859a81bb1cac6338728817b1f5c0b44063801e018a05cc3670b1a014e007808301822bc40298af8810b19144da405397aa3064008803b016a014c410807680a718dc2f88a91002200ec1e082f915ea2bbc555870f04362e4c0218be911de23c43c6878b118e25a411c823b17520a2a015c0431e5d00860ea911a803304840e04013960a098a008c01100a62bdc029802b003200440078083000e29ec05a8021002637540428afb03b62aaa042c05300262be2029cead00570064008800f0106001c060801314f602d40108dd508420a3458a89ef163a2c6c5578b1914121c346af8af1162e25ec7d78769158d008601580210b4a303c6048ac28057008467f80830026303c015402180a638ac57840118042021400880531c55004604280210842004c00c8bd5001e29ec5e38083016a00441108b1d16362abc581919b0e1e37aa042c02100bb003c018c08301822bc2010c021003a1ae42248031069e401476540318b4a00842a984490b0628ec35c8de91ab900862a980a300420c242d28553003200c48a5858100ba01a40bd80f080bb154c018914b030201bc02e85a519fe2f544f8405d806248bc2a9914b12be01342d285810b0606040108309002600643f28e9107ee2de462c8c4520820fb416386e104a20d62018c021061216942a98013003224942cd80c50a46021c07080df08ee2fac509844f001e1a1c018863909421dcc10740319e2a19a431d824b06da10a2010c5a50aa6004c01080b9017e257c57640218aa6028a009c0130e9600c435a80211d4e1124184812e8063006400980070691004e0098021010a01742a98b248027008406e85cf1882017405e89af00ba004c0428359004203d43ee8149003200c42aa8ceb022e010474d800f061205344ce8e4b0b2630847d68dc0822f02440ee87d70d7e053472240f59b2a491a009c02102923a6c2aa8ceb00ba1f9c42280130f920f9428b855e802700845f281490aaa017417182e907d20fc47ef801320b634d42b14031951200c206ec0211d5a021406e805d1b16008206ec019010a003c04180dd0fda26e439d80bd00ba00842df8c3712e202d457d8af715ea2aac5618a0923aa1dfc3888fad15dd037605e800f010617dc0108ead15e902f62db8020810b05e4031c52d01050176010805d06a6310202ec021200a006402e8c450062018c55281070bf637345fa85290fae27041228ba5017e09ac7228ddb1c2e1a0c5e74063804216dc01085a50aa6018c35a8a79117e39d451f405d99fe0086010805381820d22018c799132620ac8bc8d8105b6427493987c90a46090c383402195e2006458e89ef0842173c7158aaf178e2c0c01880b5001e054c4d78083158e0bc45ea8b170442262c029871116321ad45f280210ca61dfc0e18a091b5a202c3aa8753072227144398a730922250a029c031001e020c5ea8421131602d41108bc7108a3acc58b8a9502a62b1c71589af16062abc00c8b1d13de173c0298b190d6a2f94010865312de1dfc0e98a0910161c143a589c708b63a9c48f84a480a736c48ea873b160100c61e7882f18a500665ea80310842173c38c835d001e020c4c580c113de2c5c08b8e2b155e014c8cd805d163200643518ac722f60bc467a80b5044213b41c8838f064631ec62688df0d5a)) (q (ReplayFast.packedGroup 6 0x273c80486410c8e004c3978d3f094e24bc166805b04da38a409740138572004a06fc6ab0aa2222446a892b042a3ca46f5897b0c8e191443e825d145d031608d86ab02a603d40c5874b0bee13244e389c51b3231343f889a10d5a0e0c2a2854f018a068c06f928102a1037e2278c991e32168c0ff835f0afd031608d84c9138a31344e38d990d5603d4431874b00ea04bc71485f914de21344a381c3040a14ec184855b0aba11e425c84d302421b8c2d380df08a2160483580c48abb08cc0a8871717e5156e2fb86430236218c8a5922f069204845b581508a771ae422486e2897317dc321811b10c62daa102c075025e17dc321811b10c601b4034820f040a43d40a8885909a648bc25c44d382a217dc321811b10c6432c2d384b996d60482238c6b5252911162a98ed6880b081c65d888f0dd5100e23884448767341428b41ff8aa6168c22784d31f7628ec0ff83b300da12fa1c0c14d07010be61eb8cc28143060412282f1025e09ec07a80a11efe08241a3839705de0cc46b388310e962dfc37f92911fa906b6178812e81430bbc13d80f50e960914178812f072e02840d685f104da0be4100851701c6156a17cc74b04f603d412282f1025e02840d681ff04da0bbc88e84bf0e9609ec07a824505e204bc05081ad04da17c41cb806d09ea26ac7dd855b20ad09b623d847700de0824881826d2222216404341ad814209ec07a824505e204bc1cb82fd05f60484177818b02f2218c3a58ca102a6101402e83d5112e0be40d6860d0bf2213420184b906f6126c24a851f09ed12e60a2814d0d760804719826d22050be61ea8641092a0b340a28b271cd61aec0a641ad82f21d4c13d82f105f20bbc07a818b10c6330c08d800f1af236b44e58a6512d206b462144058b2205e413d80f5048a0bc409780a10e9632840a9818b0bee1d4c17c82ef10c6225c3218553198614ec0078dad02b62992050c13b03160bc409782450e96028465081530c0e09ec07a8d6703460e5c177855f080a12e419a85170ab704c429dc2ef031616446618897001e14ea202c13b03160bc4097874b1942054c30381790ea61d5413d82fd05f60be409082ef01ea218c02e88971986046c007821b0ab6101432086470c8a273c24a83c70ab9157e1eb82f1025e0e5c73684b98276062c0a98607025e1f4443180c71a0a15bc61a88e9112e1056321841481430bc4097874b0abe028425c83d68abf09ec07a824505e204bc6b381a3072e1d2c2af80a102a5157e2f8813b04f60bc409782fd05f60be409082ef01ea062c0bc88630fd21d543a984b900ba225c661811b001e086c2ad86470c8a10144e783bf078e31ac2aec0511a0a100c182814c880b1f444e389c511d23664626856f0ada31d43f884051505156e3a98d791b5a272c532896923e5155625382cc8a771f443218fc7101514a63208242888b1114037451797c2385c010438b811a00841c5427b8d92076413d874b113e060441f8e1289bf062c32185471d5d0ede41f839d0a463b54402879b193909ee36480b7112e07640c5874b04f6190c294427b82f21b240ec80b709be145c13d83b68a5b10dc1f180408a53060428cc83f0a1f1ffc3fe8445183909ee44b87510e9e1a94431874b0782143c097827b0a321c7c7eb881114a2271c43788e11ca1146613d812f07821a9443181810a3220443bf87870f12148c0d181f30a520e1c5fc8efc8a5328b44378a2f14a224cc3e988f91bfe3be41b54519938e271477488f7107221341b1838710dd09ee09783c10d4a218c002826103da3a242a3827b0a320604291c83f1fb114660d18213146639ca13dc77f1d3620440bf89c7138a238447b8efd04f60daa287c74b0a1d0ede3a581790d92076405b84df0a2e225c08d800f076e143e0508180876f1a941db89c71dd223841e08fd7139a1d443a78863025e1464528802510de0e1c28745198d4a09840f6821d1101145e1ae824489bf1b2426f81d88a2b09147f2414f859a053c24d450f9b1204ba277c6c1225913a652e887289bf04ec1aacc5103010c061678280812f025c1aa88c9092d025e18080970ee63c62267c9410a36268417e8819016512662fe8547093105de2a38fa303dd04a61a8840102ee04a2265c5130b5d131e6ee8322817b1ad405e44c5844e158a0aec2f902b90f3e38683ce80030bd400040b38fa202ca195c6c30655130e2a39082822f168c08b417b80d205ea1d2c069074900c6449803086ef1f5c1bb43598cae0d62260c0690ecd12fe2e5863a897b172c33744bb8b9618f225cc5cb0c6912b62e584ca894b172c26344a18b96133a24dc5ed0b9d12562f485ce892345142e7414d829a173a0a1c1430b9d11ee30e85ce88ef18842e744718c4a173a237c5e50b9d04fe09f85ce828b05142e7414b8296173a232c4b90b9d111631185ce886f19942e744298caa173a210c6510b9d106632785ce882f186c2e743f78c32173a1f4c6170b9d0f9e30a85ce87cb130c2e743e38cc2173a1efc4c50b9d0f7625e85ce864f0c9c2e743d78ab6173a1eac5550b9d05763e8815c879f0024287400180022b820cbc345032d0ef60af8cfa821b3a5c08641178c26045a1d3ca471d9d0c8e01a866283c321245544039864600e20bdc17b03c1061e41e8186874b0aac82343958e9a344a008cddd00210b462a382d0804b) (q (ReplayFast.packedGroup 6 0x68c17881e7037e1114033903d018e494418d83bf1f7a237210ac1090aa6160c51d8bd11eae432c37141cf8b420012093c0050b4207fc228800503fa1d2c0e78127112e085442482e905c640f4037865d037a1a6210ac8490f8e0d6c81c8041103a0ff440f8689226d049e0938151100e085422884490dca1f5435d823705d240f459e806e846f21243e18ae305aa0b3c1fe82ad21d908d6424822f05d63f640268ae305a6094210ac80708a22124370821505d63f6487a8ae305aa385210ac6e103ce201c08d884902f2068c387821b1c06260c43382150f862b8c16a83fd07f206f40df8e6b02d5085616c8236824f114422488490d6a268c0dc82150c5640f42be90f51cd60ba478e804f0802049c0b54215934606e44248cd70d31073e00281ff03fa1d2c0e788970cb20f4c4218597194a1e7c1f741cf88a2073c0a983a9025e419c44f8079138a23ac6a586410aa6270c07b859883ff00143a581fe83fb00143a581fd03ff2fdc0ec41fd812e00120fcc5f30a8e3d12092cc9905d6258437140c5826604d45644005800a02dc44b401b8bae39e433c4015884e4992002c27b01ea1d2c0628005025e006c00a82011ced006e13d80c5000a04bc07a801b0e96427c050c6b5132e1b8a00ac27b018a337407a4005818a09ec07a86b502f20284002801b024a227c00a8545135e2ada0c1c29d092a13ac21f4027861201046e58b990701005607a86b50316005432189af07ae2ada00ac13b031607e44a489631182060c4e389c51dd224cc4a086b30e4207f407a81a30d6a04ec0c58d330bae04841eb82b3135e054400a90270ada33c42b786770906009c0128481051d060e0fc8963129204ec405880f05821e1c81381fd1a6619e40c181ae83fb1d2c2f8860702a631dc0c041f9980a363438d880a824b006c001401581ea1d2c268801481570c243d6401b84f603d406281810e960014050817903f20efc0e386b519b201041e0889f03fa1b8c372801b24fa110c83380a6803702ac11281c70d6a336402082eb05be08fc1208b5508e63e540a48df3036a040c1cd801b024907f635a8be30e0a11cc06d81fd16a9036e17580db180507e63a580f5038e04ec0ff818b0c0e0bac07a874b05be04bc35a8cd9008207e43bf87c51e363b220fcc7550466218c4068fff138e0e0c1c4839111c2227c53783cd117237cc090801f03f22fa20ffc0f50d6a054c41f895c838f1ad43ce822705c21c1c3e282db0dc50316062818082d31f2c57187c305aa0b3c1be8379028a1f5c68d90f4818b1d2c050800502f2046c09d81ff04f603d40508005018a05a40bc813b023608546b3812f0466003c0c581530d56218c11a89c5139e402471083c710ba21ec517892f0bf23fbc1c880d5137226ec4708ee91266263c18e8673038e34fa11ac6070ea61d544318c0b189a26847f785f914de28b45288947046a09764e790091c420f1c5174235843a218c4e389cb1b3225a46f28c750e2e11fc23e85750cee19fc06986471645085613d80f5014200140628169001e04ec0c5889f03022dbc4e28c4d042a054c303807503a508563a5851882ef2174028892f24e905a60bc811b09be04ea062c181018a227c0d1817902361aac0078005027602840c5821b03aa0efc1e483c702d230cc6f58d5b0a8e152c2a4864512f6260c517887f00a2237c43e8dff124e223469f8259038e06dc0978db9003e03f20b4c0c50236068c3878151014207541e383c9077e086c002813b02f2062c431874b02d204bc0ff81530c0e05dc10a80d5072219f210ac7530eaa17e4537887710f621b446d86452012011416e8eaf138e28e4462823483ff137c28c417781a61aac3a986070cfa3d141c8854b0a9217e4013887b1b4a31248044169913e05e408d86ab100e001409d80a104f603d4431874b061e0e5c18181ff042a0c1419a8209036e31ac272802117de054c0b487530a7a01bc0aa814514ca05da10ac34716b907fe44f8303072e001413d80f5194e0cc41d98fd50bc649f20eac1a30236086c0078be8818b068c08d800f01420752002c0a104f603d43a5818106aa001444f80c5001e046c0a981ff00ea04bc102c079202507fe0d181d58782086c5f440df87822d8a062c89f02a617ec53c853b018a1714175812f00f2271435a8cd91d9248043e240c59cee227c40380c5040201da062c89f100e1ad4071853b1f56454403b400586aa060413d80f5100e1d2c00286b50bf629e473b90670a76336427b8ec9014e031473b8f1d03aa372c037813d06f903167d580c5011a051c010837c818b3a6c0b49092814f0c2435a90f500121eb2002c355030209ec07a80a1031605e400780c50236054c3a987550e9600140d180df02a2125c2278c991e32168c1a4804b13a61f5c35d8633014b13dc052400582361aac1ae856510c61d2c03a812f0a760c240028009014e053410289c7138a07fc499420587aa202c4e78641077e12541bd847b20cd07fe35587530eaa313443e8e290bf2216c46585510826103c56640098d762ab2002c12f0ea61d542b288630e9625ec62689a11c5207fc2fc8005001222ca06fc6ab02a61c3c8cf8ba11262159443181ff000a002406f41ff9742272440586472012273c4bd887d0d560d740ff801308261cba0ffc3d50d560d74431897b1742313443e89c91016) (ReplayFast.packedGroup 6 0x256c4718ba1131e07144d1811b0d5607dc2a28419092a020c5088c7508b6167a0e2c14b08520f5c24a4111909206fc0d881c5008210a4088869b0a7e419a0e2c1bf10920b8c13f920e836314e4210869a81a3008402e889701320f241e383bf025e060400280a9007226b40a9884900ce05e4431874b07060e442fc887b09fa03440df9185008204460a5842906f61f6424a40d19092034402081270372037e0b583fa81a3017417183f902d6071c0b440998e9600140548181007200844d68153025e0bc402e889702b605e43aa80670276218c06880df07060e444068be90bf2271c6ce8ee9067a03dc04c8121003e03e40e2884c8133212402e8897037e08bc0ea89a3029610a404c40df85e221244d681530eaa1d2c068895b024206fc2d684190d31034602e889706ba218c47188dd131e30143b6881106760cf432080f701063634355811b1346052c0dc8099879a069a041c5450f9a152c2a482cd094e1cbc7c881cd065100e60c08021015200143a581d907ee31da017c2af04c50086054802102a63e84002402180ce04ec2a380a906ba00140bc88630e96001c3aa85fd0132225c06f81a30302212404185f9113a00840de81b91346046c10d84cf12f6356c63a870f08b605442a087cb005e0ba483c402182f2019c054813b0a8e001c3aa8099112e037c04188630bf222740c0815b000a1d2c06880391816146c010812113461fa466b81fc804304ec43180210196054201cc0050ce2020c0c081790ea6218c3aa8a2d114e019c054813b000e026444b80df034617e444e874b02b603444d1817f03620f343f48895118600e40a889af19ae07f409080431e56044409780f7212e051c0d341fd879a023442491bf0b5a14fc34c817b097503161e3887a80730604002817900ce02a409d8547000e1d542fe8099112e037c0d1808310c617e444e874b02b603444d1817f0dda29bc4a3886d10921d3423c85410e261f2c16c80210242011401c8ce5047604bc320821705e20a8c06285d6804321242a087cb05d2268c084804b087a0c2401083cd20ce01bc09e837a81a305e41ae85470bfa225c0d1884910c6046c068821b099e419c4bd91851ab61c3c0a883af0f6216a48d940838132225c0c0815b000a037c0d18067027617f40bc8755000e151c054874b02aa07f411a806f0106034629f817902361aac42481a3112e151c43187cb0f820b8c07780410a4e14946d4802f02a21c3c6198e0305f625ec8df8c0b01960482041c53f1092068c09d81a9037206fc090804b01a2085422683af0f96020c1718525008108d6424813b0a8e01b417481ff035206fc09080d118c60856090813b16ee05420ffc849241e2b8a0fec155000a060442480a90e96268c0dc81fd084601ba0fec181000a001c3a580a90043268c1e681b9011a212473b8ea70042111c6d483090aed056e002884902f2218c3a5877f001e268c3e187c102fe0ba429f885700de05542fc40df800e019c05480050e96037c35a81c719b201040c0812790920bac0dc8c951de1037e0038099015200143a5818110920bac6a68c9515c6419c8c28235037a43ca062c13b0bfa1d4c3aa85470e9625644748ee912661acc0128126813302a404c80048153019c09d800502f2218c3a5889f048a060411b81d902a602a402e83d30bfa151c08d86ab0516363449a897b11ba24fc06280df05d601d43e3812f207225fc432812081bf04ec02e85470346086c61986f90e1e116c0a88541002a00ba062c7830f0a1c740628d14815305e411b81530ea61d54122889f00ce04ec4318897078202a42fe81ff138e07f41c68b6f1a9631cc2fc87890c9621ea054c897046e054c0ec8181048a227c033800502f21d2c06f823f1346085435886b30e361c8c35a83c101522dba093c13b024e15ca054c13b10c61d2c4e389c511d223dc1b5836302b61fac37185f9084e21340548572842b05fc43187d3126623f44e3821507820dac1b1815b0f4217e211fc0df113e225c1e08179048a3a1c08d416d875214fc8df40df800a019c09d8897046e054c0ec8181048a1d2c0b684190a8a212406f829d092a0fa420b806f04da0ba42cf859719ce16b4346925d24963d5206fc4190a8a212412280df00d606f420b8699059a16b413691aa81bf227c1e08179047e3b6c097859f0b32433c03a85a90236003c0d181510e1e037a0b6c13b0832151444f83c102a60e0c147813102da3b6c1b288f91b3a167c11f812f219e0eac08d8b9303450a3e20c889f0782054c14e849507d20ea4136812f00f223ac13dcdc90b3d09b620e864c847f227c0988edb18fe166447c85ad11c225fc0904237830200144248245113e019c09d81790e9608dc07a822b0a1e1d2c1368547047d09b61e08897104e35da11fc933138e1f4c47e87510e9e218c3a5823f06d60d8c0ad8135070621bc6bb87a1112d08fe10a8591112d085649989c7042908de00289ad0301085638f8b6e83ff151c77489330d661c8c3908a6911f507f647c89c706ca0d8c09a81330e3e097c43788110c9221ea0e7c00f12f1019e0338180824f109c753406783fe00143a58849024e073c033806b00da14fc3138ebb0d2a13ec78783d50a3e1282033c1cf0e9607fc09381fd000a019c37582a71c4e2b92033cea70236212410a81210d260dc411786e9025e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e443af8fd883d30604420812f00ba018c4d684b71ef60ec408d80f5000a05e41df90390276120c17881e911d6054419e80f715190ca635b832907ca13021fac3d70a5a0fd215dc5470be60aea261c5531bc61f6a1fac3f5092a052c02044b987ae0b3424a8a57225103863ed847301c112de503818089432e944d84497a2021caa1edc851111628bc07e83da8907046c178828a8903087413388aa88ff28448a5837320ad0e8e83683a3060630ac649911d02de145a0e3c4e7038e294a23ec791216911be10890b487f310641fc444d829610a424a44498c92141c2eb444787ae10642cb444587ae2db2221c46d1be234c401b431598f6302c4a18315178510fe21480408287050c24a427984f200ea21ec3d70599056e193815a88470bd441d441d85e6297453488cf1cc221ca20dc791067230a2207c5970b3211cc277922e87ef0f7424d835f86be052c6ab43c58b0a3c9c24d43b18aa6187a0c3c5530b42061a1a6c79300dd0cd652789e3066909262328086841f06fc2dc809a82fb168c2a98f15089e0d24378866d02fa0d342f880050b82054c46486b91e32083c8a5806f0b3214f448d8641049249dc3e2877f102636cc44b437f90c621fc0288a29122e3ca437c870f08c10c8609d85470e320014431893112663f5c4c78959078a1cac06e85ff14490a3628a889e84ff11b42d4879d0a820ce46f88a630452128c146804a84b704ec190815083ab096c08d8bbb0eee18b441e81d50d6a33420eac27f04b6046c1fb862917761ddc41e81d50276151c12287190456363446e8933131a227c00288631ca20dfc3bf8e9b02fe03721bfc7772036060213fcbbb0eee20f43de425b8dda00340c041e98e16393a0eaccb7025d003608d87810e320014355886304fe04841bf815103aa17c41fb86290c5a2eec09d8547064203d47d0889f001a096c4c682451265075641e81d503d209120eac9ad02a203d438587810e32001435583b118a204ec0ed8d851bc225b420c8bb3239e07521d8c15101ea1c2c38c80050d563e2c21381db0aa6217a1bfc11b06fe1c64002840f19260ec47a9440f80e6068c41e910b100a31dc4d6812f0706227c4ec80f486ff150441e837e84ff20f413f8151083e15041bfcbbb05d21ddc3e5427f907a1aac13f8c1d045e068c628813b0f021c3c1bf88050ede03d48999279025d0dfe628813b037e0fdc1bf8547068e3684097427f837e18b413f43f98ffa200415582cd092a2eac8f143f587ca0b32035c01d1bde2ee403584a487df0484399812e87a735c42cb43b3800e062c07a817923223552040c5fd0102130a1c0c3e900ce0ea4174876309c610021b5d09f20de021a1b4c7d70d8a1b0c55c43658bfa313a1b1c03116e10d7e0a2821f1bde05320dac1b505d61f2c5d1899909e206940ce82c686b72a3c3a042758b5a219437382eb1aae1e54562865b079a269c2ce90cd1c4e316c127421f87be1b0c3a041e3878e1e3410f858e80af1a8c042815305e2218c2fb8643132a09d402b83911692078c4dc89b30f1a24cc602854f0a9a38840288a2f144207b443c88cd04cd09d632186a30696021413a89b9138e352471082c10cbd09d6351834b0e7609d43ac81f50dad09d617886a31266265443b887304ea234c52e878d04ce07b410e88828697048c4308d5884eb190c504880b138e3664351870b0eae24cc6f284e883c30bac0f0825f93b63da4752850c846f1b046f341e185d606fc373884910ca408c0f08e9b158a196c11b424d8a12097c2b54215a44a09320cfc21507ba40dc24d82cd033e09d2194c271225e13dc2379194863b29747a5885485bb16b416e42ef8b5a34c46ee823f17210a3e1f284c1080e0a3a157c9f70d7a224c3a083e507be0f7427b80410537419c01d42158d7a1e94157408f8536023c10a42e18e8212d41ee806e85bb34c464f42d3842e3f62167c80b1b0619da14ac2eb192620fc14a42a980923fcc154825684eb010413a834a859307b4496413f827e1252159c1af0cf50a561d88294855f0f943a042ad8d6a3362153c06f028a1252147c067064e09b61f284210599039e75d80e71431098e1cc839b1d7508fe2d6855684770f74166423785d646fc2d6853f0b321a640948c1d1a3108d61d8841a8337040c0da9243033610dc0d3421780e20bac16980ff0f360a6a10ac2eb012214dc59b80fe83ff20fc1758ed50eea324c60e829483fb0e0c47f41f789ee0dea0ecc855127507562a285470599056e0a6849482233e8444f406980da01a425d40d18e223a12054c01d0d7e11cc6ee8424801b04ec4e389c511d224cc749856f05de04bc063800d09b5019e1f4841700dd008642484b6800b00143a580a90042017444b8181007226b40a9815b00ce0e5c04c811101a102661f4841701310346090884900ba07144d180d10a820ebc3e582c9008210840d8852107ea0b347e9832681a3359c0d1811b043621240bc81510e1e43844c089831132219c75e82d9192a0342088c397109206fc1a381b109ee0fea068c1511ace068c1cb830306d207fc09081a9037a010c0378113041245fa033c181000a02a4010874b00ce0fa420b9067013301bc041c2e9109238e43e584f72339019e097802100ba225c0c08005015200e44d6815302b605e43aa835d00ce04ec431874b01320efc06881110242) (ReplayFast.packedGroup 6 0x6340fa81e90c1e21ca0c6c3910c22304207ecebf17850356006867110c6054c44b809f0a92152c3858569198a009606980d50eb21d5c51680251116144410e88eb1b720cec0c680fc813f1c2c351831524de07446c68f8b1e8e24744bd860f12da1d640668ac1178607b40e24047816e003400a80f502361a8c09d812f02a606b40238759071e07d418b88e311ba23845cb8d8d13721b6c2b387f2808f06b400a80f50276027c023419185d60d44154409f82361c340d188970d4604ec09781cd0a8e0604006841902a621246a6802d19ca47643a5877f024217c403380d30fda33343b1809f137226ec0bc88e1131e36c45da89a513fe06442848012839b003409d8153030221246a6874b06ca3d8420c85f123b1016617a87d100b23fbc30880d5039a0752023c897023603d40d6804683d3152c528802910de15d460b8438808f0034097815303d200340a9812f03fe011c0c042298c1e2e020ffc3910c22035433e4047801a21242d4854108f21a8c0a9886303fe151c2a5854908324764672869d0be204840d48b8101a628b4439886b122a2154288889512f6044c1e7804683ff0034351815310c6250c6c688eb12f627144b6806517ae10e4516818f145d07361c88611039a15ba0f4c75903bf0e3c0fa89a883ab323c4a541d18722184406a8f80839b254c4748c2513720c7c36987f2838b016c437893d109a14cc215845d090d06d60a28d2306bd061e1c1811c826f16a42a091d90d3e1a2c6984015827604bc00a808103b60bc400685ad02a6061c0d18101026e00f411581110bfa31ba0c3c00d010205442d6812f01ea054c0b985450f9a151c6cb84190712103c44f41738e2205cc0f989e9036a1aa43538186836b3cfc4294187804a1d5c4cd82ec82e707cc3ac838f1b8d04de3c89085046e0bba088c41907ae1662040cbb106463a6c1144015801a054c07a812f0276048406980150d7a1e444868151180e06040d18849046e3f6419c8ddd0e962adc0ee4015801a048409d80f5000a04bc0a9822b05e200540a88c070346034c0c081790102077420c83d7022217c44a68c8f1ded04461758849059a12540e28989015e372c0a6401588da16a42a084471c6e151c2fe801481530abc55b845907be02a205cc4190889008e1cd83f8801b008c0c089ad001902860508d0d1d4d00360118cb9030231440c08023140e03d41158187000a04ec0978547001a044444b400d801a068c011818107a202e408d411182f2151c00681a30302008c0ea811103e60bcc908896d11ba214c6d28151083e048208ec4f7008206e41fd407381f2280a031c70d0e22046c2ca815080470d54031818109ca008a031c181058602dc115817901ea225c09d818b001a068c4318023030e018c2f985470c86091444f828d126624c43c4878712b20b447638a250bae17642578137026a0144501821303a1018e0c0881b107e0e8a011c355016e00340118077113d018603181788047008c0c0883f0ede0182011c0b703020b0c44b80f5027604bc0c5800d0346218c0bc822b0046227c0c383c105e217cc2a3864324ca24d44998bc1146a306c1098387070a33c4014402381ea05e411580050316061c09d812f001a068c93c811b03e60fbc4168151030220fc0068323098e11b43ea87d91a2e077c0308cd90f6e008a031c11b001e1aac19040619c26060201ac8770086236c1584017802e2562011c181073a0ff427b8e35008100360c0883f05d602dc011800d0ede1d9476a803500c60b4c03081e880c7060441f876f174613c47af4061816e008c00680350ede00246ee81811daa20fc1758e391fb2047435a8e9b08e23b2411a81b4806b060441f87650ede3f64030806280470eb40c0400d8302314401a80730046060441f829505a6003400281790316046c09d80f503020a5441f815103b61c2c6f0897518362e542874023816e00d40068173039a07a43bb818105d620fc64b8c1d0046100c40041f985e2034c60588df12b60c6c4ff82910da22944914886e83d30604175883f192e30747ec8ae3100a03bc16a8b74804705cc0e6800d004507360c082eb107e325c4684173816e225c01a807303d2375443180f5025e054409d81db000a05e4090811b001e1c2c6f0847501a63e344b689750a96152422f8bc51766306c6ad872b0e523bdc0e684d702e507a603980351baa03d4097815102760014090811b0e161622039c2c30301003600681e9112d003601a84b70019018e0c082eb107e18bc5718ed505aa14fc60e919d18d100360c0800d02f100d60c08c5100e60604175883f00c600d4186846d192e377460e81b51d361f246f88d42836b339c7718242804704bc09d822b0316048417881f8803f034c17889350fa63d1460d8899184a18143048571003e07d450780231a8d061e0c0883f030d018e0c08073067a018c41f80f5025e225c09d81db000a08ac17884c1052a07fc1db8523202a227c74d83c10906151c0da44c183020bc40c5813b107e04840fc81878a1e1ddc649840319e501ce0c3807287fb06041ce83f989ee0ff21d8c94912a61db46128ec1003e08441d84073830201cc19e80f50276076c115818100c6225c19e817903aa00140978073107e0bc47b7889f0782120c2a2854707f1120e4988bc1172e084436d83b183ce036a19ec181107e)) (q (ReplayFast.packedGroup 6 0x15c08d8897031604bc064890d051201c42fb86430562381484589b91366271400f873b02a2046c3c887190192218c40782c30f9a1b5c15e81f302aa068c2ac8d23151d0b0e484878f0312176215ec73b1ab21b5c36a887303da10ac52e842312650ac60c580c90bee1e4448686bd01ea1d2c034889313ee00c43a081a3094e07cc01d838311fe1fc43e88f4880771af403d870906a60dbc84984f700750a2600180f500ae046c44b812f0192227c03c88eb0f7d06a61088ec080d30bac0d4400d801a01a213ac00d04e909ae00684ba844700341354159801a0eea0a9c00d1de903ce00680f281e300347ce40c9801a054a059c00d0c7d015e0068553112e062c097815310c61bb43518057000a05e40078809040a02cc4dc89bb13661cec6cc898f180a34f436b8bb5134a2f5c164880a8167282440486a30246253471485f110ee28b446980b30c82191432382cd145e129c2e38bb5057a48744c640b39af237ac4e28f9122e1015e00688970d46062c09781530aca1c6406480710c8602cc8458e05141225944e289b90f161e34407873b003e1b5c36a81ed00ae00340a98e051366242443184d5085e4114078854f03120142059c00d0316225c38c81530eae02cc4dc89b3137a3664602896917ae015e7108057001a054c2498094821b30141558832816700340a987570eb2062c2fb835d0e32225c4318e290fe20aac02b885b114621cc32186a3016625944bd89c500ca2f5c06cc80f0a6247dc51740b3921e1a8c63d80b30d5a250c21d8ad914b902ce4a088df18f602cc189831105121f3a038c55300e206d427b83e30445032600686a3025e054c431889f05e601e41c4897b138a01945eb8e1f10fe01fc517888711a6032408687ef03ba26a44dc89b31ea224cc47a902902b20362086c38905e61d641558e290c1a26cc33e88ff11ea056478440c9801a054c097889f0712218c15482ab0fde07744d489b9019207d439d810c85571d643d542a987120bcc30680cf0cf908560038c4d10fa2d243fd8f2d0e52180443984af0ba2108c4a140ff90920852038c295036a419c8ca837b04e20c2403783df08ee126a024c5a305d601241a880711aea03fa152c2f10d4621cc43b8a5d11a607b4240429588f61d841fb4291836a0dec70b84f70a5a088e1f2829c81ff03fc1118a9684bf14b414e42478eb21fbc14886d6846b1684691862b037a0e6c07e8696842f2124117820f20cd08562d083e708323d0c7b684b883f3212409b90711a9900964248d570f821f0c29c802483d3212409b90710a822ad409b40a98422036a014c5b50a8200a4054903d05560a943e48e9b0372091a0f0c76d180a0f04618880e83ab08440588db8835716840d541d18b2a37342368bf51382131429641cd83da004a0e2c6951e861a64239853f037a11547ab8586835b168c0068553121a0e9c6e68bf513822e944d885831d3612f427a8537097e3e743e2409d8d4a21241758bb50e5a1dfc12c84f31f86419c04e41ab8aae1e444ed9085046e424c69890190b3106a63a5825f000d06463a580070f22408a0c6c03b008101662da85411fda0c3402c844282e716545fa85a30941041642481bf230a0b7207ec84923ce34c2054c84900521504792903c811f2dbc3958287120501665fa90191d3501160de8022805316d420f914100963a6c2358d01004b0b8c020401f871e07d47c7401583da0142001c181016e003400a818b0276007c0a881530c0e04bc07a88630006046c3858d4105e249bc2a58549004a0112001c00d002a225c0c5813b003e076c0a98607025e0bc400180290a8a1f342a5854900b204241a8808f0d7a1e4474a81e1067208443a58ab70fda162c44f408f801a03d40a98863000a1fec4dc89b3137a1cec6ce8c0512d21b6c710842d03da0f6a02cc00d112e05440a9813b0316181c07a81210292034c77b88e9076226e444f841b0ff500a600680f502a615b493288e90d4207044dc82370672074c6ee8ab68007003409d815305e207fc44b815103b603d40d180030e2205cc44f81050a8a151c35e87910151007e09d8015016e0034047811b08f2054c0c58607025e03d443188970052068c175801f0242085c0c8804900e20d4407f8bcd0f8a3fcc10a82232082079c82c852b248227e40d4889f0cfe30e405a8964803f00340a982f103fe225c07a86a30316181c43180d3003e19f42a58549071e01140fc88eb12ca2714254842d14c20cec1e38051147a304c4ff4045801a054c0c5860705e219f41c7838903fe225c07a86a310c647ac0f1810503d221bc38c81ed13fe0874465873711c500a6351860723d207cc38691eb005207fc2088873145a230c4b2897b138a21b446c8939141a10b41588503145e06ac02240298fa20bd417b805900522eb2047c00d0dda11e40a9818b0c0e04bc07a886301fa068c17881ff011e0484069890d000a08ac3fd81051ec226e438a854b0a9223844c289ff1099023e0c8808e820b00340a9818b0c0e03d4002817904560ecc1ca8f610a96283a07ec00d02a6062c30380f505e22434002822b0ff60d944dc83d711c20c8c082812081ab0de48ca8d1d1b0d027e18c8c910fe5011e0c88d4c802b03d400a813b025e011c0a881db05e202dc006811b0e161a8c0a988630ce2225c04f854b0a92035407e81ed10aa) (q (ReplayFast.packedGroup 6 0x273c32083bf00c6343c313806a800300040c04065896a228202cc00306b213dc2d0855300b2085c2ab806500c61664313862b08aa3d5c2c1406585d634c40328d0281070324097807911d6000c00f85a10aa601644e18ec101ee08442cc80db1a62335c68b897280d70a7c1cc91810d0a0352032c53f1b69018e67186990d2a06f40dc853f0082419c037826901a9015e1be8e1b1ba50126048879502e900d6001804901fd00560d480da8003225c00080030aca04bc431801f0ce203d406481790ed2230c00281df0456154c424801506b2012402b889f00c6068c01481f323aa05444d48b9707060e444dd8105129a0484300803480c7000c00f835900ae227c27b80490aca04bc431867101ea03243b489c511d6077c2d08553042e0164090815105e237b40c783c700c60e4406789e480c70a8c15e898d0139015e001801f0b42154c09780c9200e07844d940499092000c2d083e7083202e422381c5022100562b2812f10c619c406481790ed227144bd8005023603fc00789cf1ab6019453b8bd71af2192c52a887f119a0bc41e08de51f22297424b4001912e0004001801f0b42154c09780f51092015c024889f046a00541ac81ab0d7a1e44035401581ea012406481df02361a8c17881e300c61fb47b089b91366153c2a6873b1b3a366460286d7031e019400a4063913e1c6406488630be218043018063013e0482024c7190aa603244318389009226a408d81f30356068a031c849041e3d0c83380fc80931a8c17980790712401c4bd89c5135226e44d9806517ae07d40f6873b126623d402491cb01590006001801f0b42154c09780f50192218c3a5884900ae00041ac81ab0d7a1e440d18063113e01ae4fb806b006212d46988175007640f41f9869880c707cc03c89f90782230c4e28603101e203463982ab0c9639fc51740018006007c06480f500ae1d5c3ac874b0e3204bc431856502361a8c03180af05e2078c04189b9136623846ce8d9912663014032854f0a9a063c43d805110de07b44ea8000810721241ae811b0e3203d4064886316921fc41c180fd013e04847a180831535027e43781e305e21a8c05482a511d625ec04f40af825e0324431889f03a60bcc4fc89b9136607b449988f5015b153420e406381ea046c35180c90eae1d6438c88630fd6180c155886f00c6227c17881e309da068c10b812101520a942e688eb138a328c2548a2e81531f4c49889431bfe2e8404fc9c50952019443d40638d4601e44bd89c500ca2f5c1e089d7145d015e42485a10aa60f9c20c80710d3212541a0859880930bcc7b08a5d1462233c132401f816e060444b818b025e03d40648003003e012408d80570152227c04f81a303e61c4403181510d821afc5fa846d02e6406405f85630be20bc40fe807a813f000c07a801f0092046c0c5889700ae02a444f80d9045605e409780c910c60bac178810d02a2027c2fb86431c0a28247b0908b13721e243c3854f0a9a23ac4b289c511c2063c02881ed062e0e3c52c409f82a20bc40648863015a26e44d989bd0e7623846ce8933180a063c0aa809f015e0e3c7e0409f81920e443068e1d013e23fc09080c703ce0d442d380db134e04041138225212502be057886f0c8a03120aac60b086a14bc36d88ad03ce07b420981d4818b215c712887a815f203c40583bf0efe215c19c823710de0c240a684d120b902b617880c910c615947c38123129a38a42f8886f015e03144e389c50e76238449986db063602b420588b2818b3884438880b101a1914062410d835a074206cc6bd0f22276c0388cd900c60ce427b806b03460bac8428f690536424a054c12f01ea0324001807911d6401c4dc88e11796287c0f381a3132a3b040e880a880af03d406480050d7a243403180690345012644b818b025e03242b286ed0d461c2c38681510346012402b800502f2003c06c8a0906ba04344dc89bb13661cec4c78c05134a2ed48048d79139e242c32386db03ea0732086c35d0192218c7c381231c5221dc02d8a2d11a6246412e89c7138a366443e89a5176a3e4463a8507081a118202bc1210d4604bc06488630e32015c06c835d00e23814504908b13721e2c3c686ef11d6271447082f1031e0cfc43f8a2f01f20c7446681ed11060c5c143826681b304bc064889f012b01e447582050dde3b0203ec8370191015e38c870b0192218c3678057113e01c403e89b91366238460289d5021901f632180c90bee218c02b87570eb21a8c71482ab01b204344e289cb12d2025403e82f1054a24ca04ac863019214c404a410d8556190c2fb87570eb240241608531021a28bc4b191ee81b3259c4e390090582036202bc0790552271415590091c3e0f046b18a2e803f225c0c580f50006015c08d801f000a05e41158155025e03d4064886300060a244dc89b30e76367460291d50e6237840d181e703da0bc40c78d8d081207543218a090a9e0b043c3805083ab15940e8888903aa036a144c0f5025e032440488630006048c4a68e291c0a016c2f8892f015e1cc44b6873b180a2ecc1788b011b1a202c5da8645082612c2057c55303ce07cc0d181d101b6089c112852d092a0b340ad814b015d055644b818b025e03d406488630006159444f81dd05e60e2480389a9137207b439d89331bc202b4204800b132a22c200fc00301ea) (ReplayFast.packedGroup 6 0x3c00a81a3002600140bc813b08320f5c011805f02a2048438791f501a61aac60588df10fa26943948259094e0b342f8841700ce15bc46491030fa2011a038c70f0d5647d4626887d0fda1ca42f8855480271adc3ae81b5051e13dc009916f1aae0c9c22683e90652019a00ac021002a419c20b88c90131017e20c8849037e46fc2d686990a7e14e4033906709ee3d6a02dc897003e000c0c080c9025e227c03c89c511d60e24179813b023619c4000805b02f2001400786ab0782204402f812101a60c6447188dd131e23d439587290442093202fc419109206fc2d6869900ce2e4c76082e9034608441a8901680b704ec1eb8419000204bc44f802302a2032403c897b11d622541c482f30236218c36487190d6e1d741e0805b0242034c18c88dd11ca238447a8c1b1372075c246813104b212543a185f100ce1dfc7c085750fe60a0c3e6854908662ccc3ad81571322044c53684851bc9016e000875d1092046c5c981a31fb20d4413a404783ce3692011c8490832476401184171191008e424841923b2318c1748066803f000c00083e7012e0f542d08dd30832011c00f80231e3a039a023c3e70b42106425c4023919205c434b401f87ce168420c83d516f612e200ac2eb004221248338169119206f40d8802280131d7401240038302002400a813b0a8e062c44b8643019217dc09780030002011c00d8179000a007c6aa8a092116411417a82f713661e1c3c489c5095e0144484880f03123d62023c015027600240c58897025e218c064800100061ad417582f1003e1d74038401f8a8e190c0648179000a28241b287252089005600480010006060453c818b112e190c064801500ee006c44f800520ce2824845877f138a203c1df85fb14f21ad466c8339216a150c150806f05960df40a0813d1b9500560c5812f01922654023889e8013060400f88970002000c35a800900ee017c44f40098192062c09d860700021ad400480051aaa26e46ce801705d604bc064889f03ba27e406981e702422f3400a401f8002000c02d8077003e227a023ca7920ce1ad487a82eb19b2011c53584ad09ee010452f807d0366029c3d98ef080fb29e435a90f5067208dc055405f8036016200bca6b0a5a005a02dc3d5000229e435a90f508ee3364535852d027e010202cccd9135e13dc013808d086e005a00fc3d51b9d006e27389d11961005e66c83d709ee01040a5829d092a05ec27580b280131e443ae82af038e32c2001c0010006016403b812f112e060409d818b0192181c0d1811b001205e4002800f0d56355466689b9137626cc4748d99131e301467889a5201235e415c864706fe0bc4774400983160324303889f10c61b2400489c7138a272c4748c4d1ca625a46aa87f107060e3c00f4009913e1d7435b818b0192181c08d900905e238840ff80090a8e190c40582c10efe1d04253801b0bae005c0d7400987ae06d4004839b20ce0b841ee879704bd00261eb805b00120b8c29640598006225c0c0813b03160324303811b025e000402c805f02f2001400786ab1aaa333450489b9137626cc4c78c050e561ca48048d790572129c3208647145e0f5c14e82cd05e2249c0a281531dd201bc26884b080bf0bac0c580c90c0e218c35b875d05e2017c038c071138e27144748f9b161901c6321860710160b3c3bf849912c9017e3ae86b707ae016c1c1906711fe0fdc0f384f50dd5016e1eb81b5001241441f1852d046213dc3cb82d680b3062c0648607023604bc000889f03a60bcc1c4807913f226e44dd867d138a079c4c780cd1c3e40246598179001e1aac26489cf1dd20f0c0bb401f8e322ccc26e84e10cee15b432085450a8e0022009c1b522de1d0c3a082e1043e09dc1f2839b031900260da829d07be0f9418481f680070604000812f000601dc44b889f0346046c0c5812f10c60324000805902a21c3c0048179000a003c3558013138e27146cc8c4d10fa4384796801f241a1caa009c18b019204bc4318565002500260d1800100b20544387812f10c60324364871900e2190c2fb82f10012271c4e289cb16d636746cc8c4d1282422c4b48b931c52352436c83c9078e2ccc3e684dd15820aca004c75d0d6e202c02f880e8007060444b800906ba046c0c58863019215940be800305e205e4002800f0d56282400989c7138a36744998c4d10fa38a41168f2d003e1cac394805b1196104c7c888b101620cfa009ca090d560bc48048e21139e03141e38875003e26e44dd88e11266263c779872b00260a141c78316803f38a4116801e8013062c44f80c90012003c10240098aa61adc3ae815f001214ec228807d21ea190432184770285018e23b806e80bf46c41df877f096a00c410588591c660c241cd837a80b3154c22785a3069200442e08a3b0146017c3eb8469014a0ef2023c75d008e14ec18440478eba32d400480e2806b11dc23d806e8023154c2d3869314764a9a001c2eb0d6e1d740af8003001214ec22882310612419c87a814100220dec02683ed04a9007e796886e80071adc3ae8124800306042c880350002225c0c0801f01ea000c42480470106016444f40479092068c014871102a100d60c080c9025e225c000811b012a227c00f800301ea1c2c0a885b50e1a068c3518863109200b46a680470efe07e40bc803501de03c410a89c51016)))) (q (q (ReplayFast.packedGroup 6 0x167c04581991109021e00080891bba0bac057825300aa1bf43ed4055800203346ee83390f8a021c06084f100aa1612066c79b0a6a1f1204dc001044a331a03bc421087d018600083a9116a480c88982d5154d007600082eb1092154c2d08dd900ee018412791132082144c00e81b901361712063c0010b5a06fc43286e7018e06941f083a90a7e3a747ae40c7800205b437340bf800221241c0826c817700041eb804f012a169c7ee90b7201a066c2f8847b1e4e370403787fb1aae282a05cc29d059a05bc6e140b38002427c1ef87d705d6396450582ff04a9020608b8000800702040014029909200a2058c001015e1ad46ee90cf1f5502be00086b505be122c10383ab222e2322056c603218d02ae70f87a110dd01b600086bd00da1d0c10f8ff5213e441c075826f010d02a600087910d7a02241ad40a780020f5c3c886bd14d608dc4ed83392126427c80c84910175029600083d70f221af46858339096501b61ea86bd00da11ec0cf40a180021ad493d400380b6000c13f8d308053000401480891a99027e000875d0d6e087c84f87db064e0804372409d800206fc1a385ad0259026627d82490b09002602d8008812f00042a985a11bb23aec03682091192216484f91070c662ef201ec03b0079025600083470b4e0d5a049c00107aa11ec1ee814f0ba60cca046c21d1d81020e01d81ef02c6072a03ec1eb12aa076428040798002106442481bf068e16b41c0869880ef000410181fb207a0d32030c00105d60d142d08553116a1f7c657853f0c4e0db419681b919c643946b6824e80af11ec7b84053800203a485d847708f60d3a022c001068a0da417587db1a16427c11883df20aa093a008c47b0a5a004201ec5f7082900ee1878000806f0f5c20c806700220a9a013c03b04ee25aa00fc18501f5006e70286fb162d004e07b852880230f5c11d4001830216440008180800715042d4846d006e4242000c00100220ab400980031092007c013808d007a04ec09080c9025e17f45c680d3113e072c09388e9003626e4002816b030e1fca01ec03d0ee2196c02d808d0d6a08fc2d6902105de114c3da8cf90e0608dc800403d8cb6016c0dc808d109216b41778699217a0282013c01f10920ab435a80411492372c6168a6b05b63b2a00fc849055a1ad453c8553003e3a6c02087790e060b8c53582c5012605ac0ac401f8b42154c42486b50372196c34c8599207a009c0d092508023060400188490236225c09780c9003e004c3388001002a0544008813b0bfa00f409080d3039625244a78953178a242446389211136011435b875d1f7e0024698817f0372049c1e680770d36068c006870f0086043c07b81a7026204f40798f591a2a01bc32484a71b5201e4203845b084a051a022c0c9039625245d985470236218c0bc8005001e1aac3338d8d0e520e3c1c882f500a500f609d854705e200f4145894302f21a843ae8fbf02720f34030403d92f623ac00a815105e200f40d18b930e1e380c1df817900c21adc3ae8fbf0271004600080030026007c00a8849004200442d0855304c600844248dd319c615fc02084f708a20b8c08f8045230e015a03cc3b50086086415f86f680ef0f340dc88490a7e419c06f40618cb606e442485ad020646fc34c81a70a7e05bc13540218cb606e442485a101361a6466a8ef0802b016c42480150042018402584cd00be419c1f8927680c300542d480970a8221242518b4f08d209ac02082e30089017e4248ce5037e46146984021802a16a404b884900420bac016826b037a46cc022401f8302227c097801f0026000c00081b91092032403c88eb05e6046c44b865b00ee017c2d691bf0206018434c853f05d604a413540778cb606e4424811b112e02342d0809b0d3218ac81e8eb505d201dc0d1405b8372212402d4077919243d435b8ae280b7150432d9218803f227c0c080010006004c09780c907120bcc08d8897003e04ec2fe805a80c33ad40d1405f827603245c68120803f000c4248001002604bc02f8897002216842a980c907120bcc08d8dd30afe3c3c67180c708a2129418c801f11c623744708179000a003c4c789b90d56484439485d10fe5017e064838905e6046c44b8097027617f40c0805b801205e4002800f00c21aac2ea40118b4240f4174862b119200243e587c31c722b8c00886911ada0b5402683ff24a209440b54011a07a004478e853b0f9638e49178681194a1672013c62b1779007e02086b70eba451a00ac5a90a82212475b8695037a34c446482e318c5004e00180010026009c44b812f0002000c44f8015082e232403380c900f223ac02f868f0d1a1f2c1748180802b004c44b801f0242000c02d8429019204bc44f807911d60e2417980010d6a0f5c02f85a10276034c18c818111ba212400a81b911ea1a6c63e853f078204c413d8457058d017e511811080b7227c0098e9b019204bc03c88eb112e00042378ec0803f004c00086b5003e000a023c227230500f6424802120ce08ba013c6b508320f5c66c803d135e009c0a5844d0306105c3c8875d05c1009e35a84cb004d00f601e86b519b20f5c20c80b914d601040a5844d053a105c033910911924a6a01ec3d707ce168473a857e803f0f5c2d68fb1007a044200ac4e70eba337c28540138302007c08d8897025e016c00180010026) (q (ReplayFast.packedGroup 6 0x3d4005818b112e190c08d82390782352c2a7854d138e27146ce8c4d02463cdc798886f109a087473940118192225c0bc800f1b61002e0648863023603d435188970022006409d8063006e05e4002800f0076068c3868e0312f62e8463d887d107227241dc8d3d0e521cac0f5843104b2002c0bd892f077e3c0c408403b806e003c002817901b6038c42480d5045e41fc03b80c9023603d4351803b02a2076c026870b1a7a25b45e28bb31ab61ca410884a7025e019c067403b81aa21246a6803b23b1018e00c8011112e227c12280630346046c10d80f50e1a0f0403c81cf02f101e607a870d07822124351807902422e4c4778ba11abe1dfc040815103b6123a040c8490a8204dc8f0806680c70324431889700c6003c002817901aa091400c813b0022046c07a86a3018e1064040815103b601343858f8d022a3e2c69e845f08ba152c4b68bc51766356c6f2872904222154097892900ce12c476f91c881031064424802d23b20fa403040638022212406a81ab018e0f5c20c80cf017e12541ef8a11061500ee0a78066803303fc008c0c9112e062c00880190276181c01d89c5189a03343fd403b81b6033406480e3023605e4002800f0ff6273c4dd83bf131e0de412c89a4803300440c580f5112e046c00c81a30e1a018c0bc8e031b32271c43180c901ea26e4091898d02361a8c0bc8005001e1fec111860d0075006600883d501b6038c06a817f02e6054c073847b052a066c0d0838b0032051406f40118316046c07a86a3112e227c12280110276021423c808b03461c3410d8081138e27146cc8933189a357c37a854901261e2c48940858192218c09d8607078203d4351815103b61c2c6a08085069649bc52181e30eb2152c1c68a2d10e628bc4438e21138e272c47489690aea2ea406b408b90c6062c09d80f50d4611e401f8121011602cc4e389c51b3a24cc6268093011a2942059c3c11c3e4024406878d0dde21ec2c58093819203d4091804481170324431860701ea1a8c0f182290102271c4e289cb1b3224cc6268969008a2ea4528816510f50206064886301ea1a8c11481e30782387c804880f10f6217448c8045137236644998a6123b6322a022c0c910c603d479a8f3110dd0046122889f0316225c08d8011008a068a02bc0c901d2034c44f813f0b4e02ec027812b137203dc04540458192218c07a870d03c6086c1e08b9317d223ac6ce878b18f631344e389b702463cdc70f865e8023032443182330aca225c44f83c1023603d4351805702a21c2c0088179000a003c4e78ccd028e2712008c11b01ea015c0a8870b00a6013406a83d5008a05a408783df0166355c3cb843700220a7408f80c3033a0412022c0d507aa227c07a815308f60f743b0849b008a024c098838312da23d463e40578102015c0a9412781d605bc4648158821b055c66e40df88f6119416640a387aa063405186b902b5036606c81ad091223240758126806f00dc06f81b0802f036c07180d5002e026c35f810d029a06ba024c84902ce036c06a80488363038c0da82b7006d065e071817f02a6189c0cd4155896a045c0c780eb1a4500c6139817a804f1af406d80311126009a01ac55301c606340d8817d0d7e053401a4117896a069c44984f7031e03ac03240a9832e02a2031c55301c60a540da81171c2e05541fa827100c5009611a802482e3036c0b883cd04f10096010802480930404175811d037a348c0244167879609dc0bd4147989a1fbc0b38c7b0dae091c8e5814710b63bcc0e48942828b04141f184f6806b051401a83d50789063607183d50fb5023e0c68cdc800311fc000403b8076023a0d8c4c3000106be28b8000835b101400041ab870200020d4c3350001069e1b18000834b0da400041a186d6000205ec0bd00010306060800080330064000419f8a3a00020cdc793000106663ef8000822b0454000419789b200020cac8170001063e1068000831b208c00041899cc600020c3cddf000106161b88000830700ec14b417f853200020becc1f000105ee0db800082ef0c1400041759562000203ac075000105ce149800082e30d9c000416f8c6600020b6c32b000105ae183800082d3427c00041639bb200020acce6b0001055e84b800082ab2f840004089811200020a9c253000100fe01f8000829f0e94000414b86ee00020a3c03b06e905161b9800082873d9c000414183ca000209fd0c5000104f601d8902825f4344000412da4060002094d16d0001049e8888000824b42fc000411f8752000208bc3a10001044e696800082233994000410f9a160002086cca7000104164428000820332b400040eb81d60002074c0e900010396072800081f72dc400040f3865e0002078c03b072503be19b800081cf0cc400040e38606000206bc03b01ad037e1cf800081b70e5c00040d9840e000206ac3450001034e1a38000819f106421e40cd80020f5c1cb830305210266000846d16c2168c04083a71bc62e9c129409180020ea417587c50a8602448898281110a06ec8fc806e800f000404d82eb015e022426c800701320ea412985c507b2065c233827d08821ee4382849f060209041738e2d066d026600080e30a7a112c3e2877f141211ec04c408b9b3a0d0a043c0010116021c1928d1d03420654442408b8002377404387d7213e0c9466c84730082) (ReplayFast.packedGroup 6 0x27144848e21101e21fc1df815d1266297400681a303d6084c440825902f5003606488630012002c00380db0002154c0c48179112e00140c58a090f0e1e24321908b138a388443f822b1c0a26e440789b3121205744998a5d03861dfc071815305d6022404c80548003154c0c48035031a05f45fa86bf0001001e0c08007001200a400585530b4205f406086bf01c1001e0c080070346062c44f88970016048407a8245001a032443183c10c86352c4e389c51b3a313419d8d6102463cc479b821301f221bc4398a5d14ce3a22006c0c910c6002c09081a3113e0f0412280f50aca002400680a502f208ac00781510e220d2c00889b90e7636744998de11ac219d420480f91111004606483c11e623cdc00889c70e76367449987311bc2358420480728023218c055400f8192154c2d18107032a37b42f880b4800f002c0c080c90012062c44b80d505d6026c003804d008e2ff40438256801706042c880c90252227c0c2818b01a603a400488970016052c00785f70c86352c4e28c4d21161fc43fd874b07061e445b38174801f002c44b83d501d20024069814b025216542d389a700ae013c095817d1d3608448d1400d80121d2c01c879100d9002e06481850012225c094818b01a60bac04d800701520224002805314121dfc02a8090801306042c881810192225c0068019000a003c504818b023605e4355800b00ea068c008813b0bfa151c004801502a21c3c6198e0305f625ec6058c4d10fa1fcc3958729050e12ac2578a8303950066005800900ea03b40a08ddd030d00460c080c90016003444b8011000a003c504809703150046004800b01b2068c09481210d6e1d7464c81510086046c387800d112e025c0c58643043600443bf8d57101605c44e38859118a34ea008c0e30e82069c80a84f721ba0444032400983020324431800d002204ec2a3889f112e046c0048179000a003c355824504960a3449989b30c96263405680dc8013002c03a81a3001a004409d889f112e046c00c8009048a054402788630192086c1e08547004604845c98bc111d61abc6058c4d11ee13fc06540238192212406981bf013a03dc0818343027223ac1718c4d150e100200cc8970016003400880c910c6062c09d85fd02be109c01b8f068023060444f800b012e0254122818b00220482006c18101920034005807503460f5c44b811b0032036c0668179000a003c355801d03161064011807102a1007606480e30276181c6aa8ccd13760efc4c790948033003400580750346225c08d889f003205e4002800f003a062c01181510e1e366a00ec86301921aac09d86071aaa33344dd89b3131e3014395900904c20d8408586731ec1006644f800b00ea068c44b811b048a086c1e08be900161dfc04f400d801603fc04a818b001a0482008c00b00ea068c08d821b112e0f047398be911de3674007878b0f1a231c4e386b70eba387c64c807f02a2236c387802a801b03240058897023600340668179000a003c3558011199a1fb41df89bb02f6263c80540118192218c355835d0be218343058011138a313443e87ef0e560a1c09e40119af21904051400d8192002c03a81a30236086c44b889f048a0f047398be911d623bc6ce800f0f161e3462688f7118e271c35b875d09fe387c64c88d702a21c3c75e400b8302032400580250276151c2fe811b01ea004400c801d112e0034016800504b500b6064886303b6054409d85470bfa046c07a81a30e1a19c4351802f0242096c01e8c611e0e1d5c17e802d129d00be06d80fd02ce212406991bf0a720472006c0c910c604ec2a3811b01ea068c38680db06ba1a8c2a0805b00be16a4025800d02f200140078e03186625ec17d8c7b10fa26dc69e872b084e10c424e803308d2233c0178040801b16a402d854101b621240b380fd026e010434e800d08d206f403784f51f91009607a800b0022006400e88970192061408d80f503461c3406d80e310921a8c01285a10042154c0bc8005001e058c701897b18f621f41dc8d3d0e56079c213825901e615fc81e8627220601ac27b83eb0a72390200ec0c901b6038c424811b009204b41178199000a06f427b801d027617f42a3825b0cae03544248d4d151a47641728112803b16840cb4019803a068c00580190276151c44f811b01ea1a8c44b83c104362f02016c92100f9007600580190022046c064813b0a8e17f442480f5112e091400e8641007a00b46a691d909f2018201ec13b24de054200ec0c910c6151c07a86a3048a24cc4ac85fd113e0a347ac877f0f161e340998135005a28bc0a882ab1bed006600881850242227c424811b01ea1a8c44b85a10aa609140b183c10032068c386821b172623bc4638ba11c06357c0bc877f1a4607a40a88ebd05b21f0a00cc0d5003900460648863001603d444b811b031617dc321801100320d7407180db007a04ec15d8949136635540918759010500f60c5864301ea1a8c03181a30e1a086c040877f0192218c03c8063034604a409080db01c6154c03b85a3007a05440d488c5008634ea040c97d101501e606486430e96348c3b1908b01d627148d8818e80ef154c03180db02ce045c36181a502da05c47fa8041033e1d12031c0db01aa05fc0d281551aae0f3407d8193020900ee064886301ea2e5401bc8e9007900660648863113e))) (q (ReplayFast.packedGroup 5 0x225c0088121008603440b0845b08921c242318211122a3b0448080f080230024001800f009e2124069913f037e027401782e307f6040c1f0400f9092002406a82eb0dce040402681b9022a3a6c3e4400b8192003400380f5000204ec0c5800f00160542007c0c903160034000813b000e17f42a380f5001224342c881790456225c82183650c8628244d982fd05f632243c48787180a12bc7108050801b218c06480f5001200e43c8874b001a21241d781510322068c388800103b602dc44b87570276001c2fe8547004e227c122800f0242010c78392650d9623a436688c311d627144dc8183047a12a45b782b50089003e0648039001200340c887910e96009c44f8849075e013c05b88970d7a001c000813b013a008c081821106a644ec8d1400d807202dc44b80010276001c004818b007624340a8400b8036323c5ca4007830203240038009000605440058121001a068c02180f50e2200040ed867100ba225c09d800f02f200141158119045225b44ba8c051132248c00f8eb10a0214140628936801f00241eb84190d7a1e4405c83df02d21f6a006c0090006002c026841910920354175811502861f2c3e480671d3606e44f6400b8832212406981bf0b5a46fc34c853f00ce047c174913e800f032443180070002002c0a4818b027605440ed860700ba225c07a83d7001a068c388839502f2033444f8245078207846f6896d129226cc3658e8b012615242a581eb1099003606480070016013400081db031603d409d800901aa0bac03480a704ae355411581e72091002e06480d30212000400381db02a2062c07a813b0012002c0d180bd0e220e540bc87910e0600243c880d3017a0b2c3a4874307ba348c3b1811f01ca3fdc077400b8192062c000813b000e181c02e8897001201a40538d550456005c4dc89b3137a227c1228d9d180a25a41e08b6f1ec238842168890800f03240038009000204ec0c5860700ba225c1eb846d121a05e4002822b0ff626e44d98d9d180a002c4d7800d113e036c02c801d0d821dfc0a6807b0e0d003600080091a96004c4e1400b8192017444b80010276062c3038009121a1fec4d98c051c4205e400389bd12d210b4062898508da0f5c23c86ed0466035400b8715113e0ecc6a58b6f03ce19043bf82430e022e9409240078012034c01f80bd0b620f5c23683d2800306040048001024e29e408f8177016100060c08591030200040048029000e002c1ac85530b42008427b8041001a00c4060400d88e649742cd40018302218c064800701b6062c44b800b01ea00242a9818902f2001411580010c863814504908b137226cc4df87870f12) (q (ReplayFast.packedGroup 2 0x3c1c213808e800b002400380af01421d2c00284e70f2211f40138a5a8017002400380af02d60be2003c1810012002c1e880c901ea000409d80070bfa0024005800303b63c1c4a78b97001a054447489b90fe60e0c00781a30e221b5435381c10d421b740f8811902f2254c44d8921129224243b685470dda) (ReplayFast.packedGroup 1 0x6040028009000e02bc000800302d60432002c0c9000204ec0c586070012001c057816b001600146aa89b911d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458207 : (runProg 6 (evenMask 217) (s2458207,get4 s2458207 0) p2458207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h56 h58 h59 h61 h64 h91 h107 h116 h120 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458207 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3207 u122 122) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z880,Z3929,Z880,Z880⟩,Z1639,Z2337⟩,⟨⟨(R u71 Z301 71),Z3386,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1056 u69 69),(R Z4010 u60 60),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1811,Z2463⟩,⟨⟨(R u107 Z504 107),Z3599,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u57 Z1235 57),(R Z4101 u32 32),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1965 7),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3791,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1480 u125 125),(R Z2166 u122 122),Z2817⟩⟩,⟨⟨⟨Z35,(R (R Z3263 u123 123) u125 125),Z35,Z35⟩,⟨Z921,Z3951,Z921,Z921⟩,(R u65 Z1684 65),Z2362⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3445,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),(R Z4029 u60 60),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1849 u116 116),Z2488⟩,⟨⟨Z566,Z3656,Z566,Z566⟩,⟨Z1296,Z4121,Z1296,Z1296⟩,(R u71 Z2000 71),Z2706⟩,⟨⟨(R u71 Z729 71),Z3835,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,(R u107 Z2250 107),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3306,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,Z3969,Z980,Z980⟩,Z1721,Z2382⟩,⟨⟨(R u65 Z408 65),Z3508,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1130 7),Z4049,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1890,(R u121 Z2529 121)⟩,⟨⟨Z612,Z3699,Z612,Z612⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4148,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R u120 Z2054 120),(R Z2747 u125 125)⟩,⟨⟨Z787,Z3880,Z787,Z787⟩,(R u27 Z1547 27),Z2266,(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3333,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1022,(R Z3989 u32 32),Z1022,Z1022⟩,(R Z1768 u43 43),(R u107 Z2419 107)⟩,⟨⟨Z454,Z3566,Z454,Z454⟩,⟨(R u120 Z1196 120),Z4082,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1924 6),Z2577⟩,⟨⟨(R u6 Z647 6),Z3757,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1439,(R u121 Z2107 121),(R u120 Z2782 120)⟩,⟨⟨(R u65 Z835 65),Z3908,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1586 u91 91),Z2304,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3231,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,Z3935,Z889,Z889⟩,(R u1 Z1649 1),Z2342⟩,⟨⟨(R u71 Z309 71),Z3417,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1067 6),Z4014,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1821 u44 44),Z2470⟩,⟨⟨Z527,Z3620,Z527,Z527⟩,⟨(R u121 Z1260 121),Z4106,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1973 7),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3801,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1488,(R u107 Z2197 107),Z2821⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3294,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3955,Z937,Z937⟩,Z1695,Z2367⟩,⟨⟨(R u1 Z373 1),Z3472,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z4034,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1855,(R u57 Z2497 57)⟩,⟨⟨Z576,Z3665,Z576,Z576⟩,⟨Z1306,Z4134,Z1306,Z1306⟩,Z2005,(R Z2721 u61 61)⟩,⟨⟨Z739,Z3841,Z739,Z739⟩,Z1518,(R u107 Z2254 107),Z2846⟩⟩,⟨⟨⟨Z187,(R u120 Z3310 120),Z187,Z187⟩,⟨Z989,Z3975,Z989,Z989⟩,Z1727,Z2396⟩,⟨⟨Z424,Z3515,Z424,Z424⟩,⟨(R u71 Z1146 71),Z4054,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1901 u69 69),Z2541⟩,⟨⟨Z619,Z3707,Z619,Z619⟩,⟨Z1414,Z4153,Z1414,Z1414⟩,(R u57 Z2072 57),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z800 1),Z3884,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1553 27),Z2275,(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3341,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z3993,Z1032,Z1032⟩,(R u107 Z1777 107),Z2424⟩,⟨⟨Z463,Z3572,Z463,Z463⟩,⟨(R u120 Z1204 120),(R Z4087 u60 60),(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u70 Z1938 70),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3762,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1453 u61 61),Z2124,Z2786⟩,⟨⟨Z847,(R Z3914 u32 32),Z847,Z847⟩,Z1618,(R Z2325 u125 125),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3237 u59 59) u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3940,Z898,Z898⟩,(R u1 Z1656 1),Z2348⟩,⟨⟨(R u71 Z313 71),Z3428,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),(R Z4019 u32 32),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1826,Z2476⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3641,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1274,Z4111,Z1274,Z1274⟩,(R u7 Z1978 7),Z2663⟩,⟨⟨(R u7 Z706 7),Z3810,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1500,(R u107 Z2205 107),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z3298 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z950 u91 91),Z3961,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1701,Z2372⟩,⟨⟨(R u1 Z383 1),Z3483,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1116 7),Z4039,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1874 u5 5),(R u57 Z2505 57)⟩,⟨⟨Z580,Z3675,Z580,Z580⟩,⟨(R Z1318 u122 122),Z4139,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z2034 u56 56),Z2727⟩,⟨⟨(R Z763 u32 32),Z3868,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1523,(R u107 Z2258 107),Z2858⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3319,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1000 u116 116),Z3979,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1736,Z2410⟩,⟨⟨Z434,Z3522,Z434,Z434⟩,⟨(R u71 Z1153 71),Z4058,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1905,Z2557⟩,⟨⟨(R Z628 u69 69),Z3713,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1418,(R Z4159 u60 60),Z1418,Z1418⟩,(R Z2086 u43 43),Z2760⟩,⟨⟨Z814,Z3898,Z814,Z814⟩,Z1569,Z2281,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3373,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z3999,Z1039,Z1039⟩,Z1784,Z2435⟩,⟨⟨Z471,Z3578,Z471,Z471⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4091 u32 32),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1946 70),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3778,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1465,(R (R Z2141 u44 44) u58 58),(R u120 Z2791 120)⟩,⟨⟨Z858,Z3918,Z858,Z858⟩,Z1624,Z2329,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3258 u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3945,Z905,Z905⟩,(R u65 Z1673 65),Z2358⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3437,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z4024,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1838,Z2484⟩,⟨⟨Z561,Z3651,Z561,Z561⟩,⟨(R (R Z1292 u28 28) u58 58),Z4116,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z1993 71),Z2700⟩,⟨⟨(R u71 Z721 71),Z3823,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1509,(R (R u107 Z2219 107) u123 123),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3302,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z975 u28 28),Z3965,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1710,Z2378⟩,⟨⟨(R u65 Z399 65),Z3491,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),Z4043,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1883,(R u121 Z2522 121)⟩,⟨⟨(R Z601 u5 5),Z3690,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u27 Z1339 27),(R Z4144 u60 60),(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u120 Z2045 120),Z2733⟩,⟨⟨Z775,Z3876,Z775,Z775⟩,Z1531,Z2262,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3325,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z3983,Z1004,Z1004⟩,Z1745,(R u107 Z2414 107)⟩,⟨⟨Z443,Z3546,Z443,Z443⟩,⟨Z1163,(R Z4077 u32 32),Z1163,Z1163⟩,(R u6 Z1915 6),(R Z2565 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3737,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1422 u91 91),(R Z4166 u60 60),(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u121 Z2100 121),Z2771⟩,⟨⟨(R u65 Z828 65),Z3904,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1581 u91 91),(R Z2299 u61 61),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3380,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z4004,Z1048,Z1048⟩,Z1799,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u27 Z477 27),Z3593,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4096 u32 32),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1951 70),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3784,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1476 u125 125),Z2156,Z2796⟩,⟨⟨Z868,Z3924,Z868,Z868⟩,Z1635,Z2333,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3209 u122 122) u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,Z3930,Z882,Z882⟩,Z1640,Z2339⟩,⟨⟨(R u71 Z302 71),Z3388,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z4011,Z1057,Z1057⟩,Z1812,Z2464⟩,⟨⟨(R u107 Z507 107),Z3602,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u121 Z1249 121),Z4102,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1967 7),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3792,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1481,(R Z2167 u122 122),Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3291,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3952,Z925,Z925⟩,(R u65 Z1685 65),Z2363⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3446,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z4030,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1850 u116 116),(R u57 Z2490 57)⟩,⟨⟨Z569,Z3658,Z569,Z569⟩,⟨Z1297,Z4122,Z1297,Z1297⟩,(R u71 Z2002 71),Z2707⟩,⟨⟨(R u71 Z730 71),Z3837,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,(R u107 Z2251 107),Z2843⟩⟩,⟨⟨⟨Z161,(R u120 Z3307 120),Z161,Z161⟩,⟨Z982,Z3970,Z982,Z982⟩,Z1722,Z2385⟩,⟨⟨(R u65 Z411 65),Z3509,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1139 71),(R Z4050 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1892,(R u121 Z2531 121)⟩,⟨⟨Z613,Z3701,Z613,Z613⟩,⟨(R (R u27 Z1348 27) u59 59),(R Z4150 u60 60),(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2059,(R Z2748 u125 125)⟩,⟨⟨Z792,Z3881,Z792,Z792⟩,Z1549,Z2267,(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3335,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1025 u5 5),(R Z3990 u32 32),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1772 u43 43),(R u107 Z2420 107)⟩,⟨⟨Z457,Z3568,Z457,Z457⟩,⟨(R u120 Z1198 120),Z4083,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u6 Z1925 6),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3758,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1450 u61 61),(R u121 Z2109 121),(R u120 Z2783 120)⟩,⟨⟨(R u65 Z837 65),Z3911,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1614,Z2306,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z3936,Z892,Z892⟩,(R u1 Z1650 1),Z2343⟩,⟨⟨(R u71 Z310 71),Z3424,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1069 6),Z4015,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1823 u44 44),Z2471⟩,⟨⟨Z528,Z3632,Z528,Z528⟩,⟨(R u121 Z1261 121),Z4107,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1974 7),Z2650⟩,⟨⟨(R u7 Z701 7),Z3803,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1490,(R u107 Z2198 107),Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z3295 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z945 u91 91),Z3956,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1696,Z2368⟩,⟨⟨(R u1 Z376 1),Z3477,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1103 70),(R Z4035 u32 32),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1860,(R u57 Z2499 57)⟩,⟨⟨Z577,Z3666,Z577,Z577⟩,⟨Z1307,Z4135,Z1307,Z1307⟩,Z2011,(R Z2722 u61 61)⟩,⟨⟨Z746,Z3854,Z746,Z746⟩,Z1519,(R u107 Z2255 107),Z2847⟩⟩,⟨⟨⟨Z188,Z3313,Z188,Z188⟩,⟨Z991,Z3976,Z991,Z991⟩,Z1730,Z2398⟩,⟨⟨Z425,Z3517,Z425,Z425⟩,⟨(R u71 Z1148 71),Z4055,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1902 u69 69),Z2547⟩,⟨⟨Z622,Z3708,Z622,Z622⟩,⟨Z1415,(R Z4155 u60 60),Z1415,Z1415⟩,(R u57 Z2074 57),Z2753⟩,⟨⟨(R u1 Z802 1),Z3885,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1562,Z2276,(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3352,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z3994,Z1034,Z1034⟩,Z1778,(R u107 Z2425 107)⟩,⟨⟨Z466,Z3574,Z466,Z466⟩,⟨(R u120 Z1207 120),Z4088,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u70 Z1940 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3763,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1454 u61 61),Z2126,Z2787⟩,⟨⟨Z849,Z3915,Z849,Z849⟩,Z1619,(R Z2326 u125 125),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3245,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z900 27),Z3942,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1658 1),Z2351⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3432,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z4020,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1827,Z2479⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3642,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1275,Z4112,Z1275,Z1275⟩,Z1979,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u71 Z714 71),Z3811,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1502 u32 32),(R u107 Z2211 107),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z3299 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z3962,Z951,Z951⟩,Z1704,Z2374⟩,⟨⟨(R u1 Z385 1),Z3486,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1118 7),Z4040,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1875 u5 5),(R u57 Z2506 57)⟩,⟨⟨Z590,Z3677,Z590,Z590⟩,⟨(R Z1319 u122 122),Z4140,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z2035 u56 56),Z2729⟩,⟨⟨Z768,Z3873,Z768,Z768⟩,Z1525,(R u107 Z2259 107),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3320,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1001 u116 116),Z3980,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1741,Z2411⟩,⟨⟨Z437,Z3524,Z437,Z437⟩,⟨(R u71 Z1155 71),(R Z4060 u60 60),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1909 6),Z2560⟩,⟨⟨(R Z631 u69 69),Z3715,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1419,Z4160,Z1419,Z1419⟩,(R u121 (R u107 Z2093 107) 121),Z2761⟩,⟨⟨(R u65 Z821 65),Z3900,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1570,Z2283,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3375,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z4000,Z1041,Z1041⟩,(R u107 Z1786 107),Z2439⟩,⟨⟨Z472,Z3579,Z472,Z472⟩,⟨(R u57 Z1223 57),(R Z4093 u32 32),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1947 70),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3780,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1466,(R Z2142 u58 58),(R u120 Z2792 120)⟩,⟨⟨Z860,Z3921,Z860,Z860⟩,Z1627,Z2330,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3259 u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z907 27),Z3946,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1676 65),Z2359⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3439,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z4025,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1846 u116 116),Z2485⟩,⟨⟨Z563,Z3652,Z563,Z563⟩,⟨(R (R Z1293 u28 28) u58 58),Z4117,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u71 Z1994 71),Z2701⟩,⟨⟨(R u71 Z723 71),Z3824,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,(R (R u107 Z2220 107) u123 123),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3303,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z976 u28 28),Z3966,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1715,Z2379⟩,⟨⟨(R u65 Z402 65),Z3495,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1126 7),(R Z4045 u60 60),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1884,(R u121 Z2523 121)⟩,⟨⟨(R Z602 u5 5),Z3691,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4145,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,Z2048,Z2738⟩,⟨⟨Z777,Z3877,Z777,Z777⟩,Z1532,Z2263,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3327,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1013,Z3984,Z1013,Z1013⟩,Z1746,(R u107 Z2415 107)⟩,⟨⟨Z448,Z3550,Z448,Z448⟩,⟨Z1164,Z4078,Z1164,Z1164⟩,(R u6 Z1918 6),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z641 6),Z3739,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1425 u91 91),Z4167,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u121 (R u107 Z2102 107) 121),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z830 65),Z3905,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1582 u91 91),(R Z2300 u61 61),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3382,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),Z4005,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1800,(R Z2459 u64 64)⟩,⟨⟨(R u27 Z480 27),Z3595,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4097 u32 32),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1952,Z2632⟩,⟨⟨(R u70 Z679 70),Z3786,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1477 u125 125),Z2158,Z2797⟩,⟨⟨Z873,Z3925,Z873,Z873⟩,Z1636,Z2334,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3210 u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,(R Z3933 u60 60),Z884,Z884⟩,(R u1 Z1644 1),Z2340⟩,⟨⟨(R u71 Z303 71),Z3390,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z4012,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1815,Z2465⟩,⟨⟨(R u107 Z513 107),Z3603,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u121 Z1251 121),Z4104,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1968 7),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3793,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1486,(R Z2168 u122 122),Z2819⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z3292 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,(R Z3953 u32 32),Z928,Z928⟩,Z1687,Z2365⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3469,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),Z4031,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1851 u116 116),(R u57 Z2493 57)⟩,⟨⟨Z574,Z3661,Z574,Z574⟩,⟨Z1300,Z4132,Z1300,Z1300⟩,(R u71 Z2003 71),Z2712⟩,⟨⟨(R u71 Z732 71),Z3839,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,(R u107 Z2252 107),Z2844⟩⟩,⟨⟨⟨Z163,(R u120 Z3308 120),Z163,Z163⟩,⟨Z985,(R Z3973 u60 60),Z985,Z985⟩,Z1724,Z2390⟩,⟨⟨Z417,Z3510,Z417,Z417⟩,⟨(R u71 Z1142 71),Z4051,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,(R u121 Z2532 121)⟩,⟨⟨Z616,Z3703,Z616,Z616⟩,⟨Z1412,Z4151,Z1412,Z1412⟩,Z2064,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3882,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2268,(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3337,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1027 u5 5),Z3991,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u107 Z1774 107),(R u107 Z2421 107)⟩,⟨⟨Z459,Z3569,Z459,Z459⟩,⟨Z1200,Z4084,Z1200,Z1200⟩,Z1926,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3759,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1451 u61 61),Z2117,Z2784⟩,⟨⟨Z840,Z3912,Z840,Z840⟩,Z1615,Z2311,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z3937,Z894,Z894⟩,(R u1 Z1653 1),Z2345⟩,⟨⟨(R u71 Z311 71),Z3425,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),Z4016,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1824 u44 44),Z2472⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3633,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R Z1263 u91 91),Z4108,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1976 7),Z2651⟩,⟨⟨(R u7 Z703 7),Z3805,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1491,(R u107 Z2201 107),Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3296,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z948 u91 91),Z3957,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1698,Z2369⟩,⟨⟨(R u1 Z377 1),Z3479,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1105,Z4036,Z1105,Z1105⟩,Z1866,(R u57 Z2502 57)⟩,⟨⟨Z578,Z3668,Z578,Z578⟩,⟨Z1312,(R Z4137 u60 60),Z1312,Z1312⟩,Z2016,(R Z2725 u61 61)⟩,⟨⟨Z752,Z3861,Z752,Z752⟩,Z1520,(R u107 Z2256 107),Z2849⟩⟩,⟨⟨⟨Z189,Z3317,Z189,Z189⟩,⟨Z998,Z3977,Z998,Z998⟩,Z1731,(R Z2404 u43 43)⟩,⟨⟨Z431,Z3519,Z431,Z431⟩,⟨(R u71 Z1150 71),Z4056,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1903 u69 69),Z2548⟩,⟨⟨Z625,Z3710,Z625,Z625⟩,⟨Z1416,Z4156,Z1416,Z1416⟩,(R u57 Z2081 57),Z2758⟩,⟨⟨(R u1 Z804 1),Z3886,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1563,Z2277,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3353,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z3997,Z1035,Z1035⟩,(R u107 Z1780 107),(R u107 Z2427 107)⟩,⟨⟨Z468,Z3575,Z468,Z468⟩,⟨Z1210,Z4089,Z1210,Z1210⟩,(R u70 Z1941 70),Z2594⟩,⟨⟨(R u70 Z667 70),Z3775,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,(R (R Z2138 u44 44) u58 58),Z2788⟩,⟨⟨Z854,Z3916,Z854,Z854⟩,Z1620,(R Z2327 u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3247,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z3943,Z902,Z902⟩,(R u1 Z1659 1),Z2356⟩,⟨⟨Z315,Z3433,Z315,Z315⟩,⟨(R u6 Z1077 6),Z4021,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1832,Z2482⟩,⟨⟨Z554,Z3644,Z554,Z554⟩,⟨Z1277,Z4114,Z1277,Z1277⟩,(R u71 Z1988 71),(R (R Z2672 u56 56) u60 60)⟩,⟨⟨(R u71 Z717 71),Z3816,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1505 u32 32),(R u107 Z2214 107),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3300,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z972 u28 28),Z3963,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1705,Z2376⟩,⟨⟨(R u1 Z386 1),Z3488,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1120 7),Z4041,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1880,(R u121 Z2516 121)⟩,⟨⟨Z596,Z3684,Z596,Z596⟩,⟨(R Z1320 u122 122),Z4141,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u120 Z2040 120),Z2730⟩,⟨⟨Z771,Z3874,Z771,Z771⟩,Z1526,Z2260,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3321,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1002 u116 116),Z3981,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1742,Z2412⟩,⟨⟨Z440,Z3534,Z440,Z440⟩,⟨(R u71 Z1156 71),Z4061,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1912 6),(R Z2562 u58 58)⟩,⟨⟨Z633,Z3733,Z633,Z633⟩,⟨Z1420,Z4161,Z1420,Z1420⟩,(R u121 Z2096 121),Z2762⟩,⟨⟨(R u65 Z824 65),Z3901,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,Z2287,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3376,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z4001,Z1043,Z1043⟩,(R u107 Z1789 107),Z2450⟩,⟨⟨Z473,Z3589,Z473,Z473⟩,⟨(R u57 Z1225 57),(R Z4094 u32 32),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1949 70),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3782,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,(R (R Z2143 u44 44) u58 58),(R u120 Z2793 120)⟩,⟨⟨Z863,Z3922,Z863,Z863⟩,Z1630,Z2331,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3260 u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z913 27),Z3947,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1679 65),Z2360⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3441,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4026,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1847,Z2486⟩,⟨⟨Z564,Z3653,Z564,Z564⟩,⟨(R Z1294 u58 58),Z4118,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1997 71),Z2703⟩,⟨⟨(R u71 Z726 71),Z3830,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1511,(R (R u107 Z2221 107) u123 123),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z3304 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z977 u28 28),Z3967,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1716,Z2380⟩,⟨⟨(R u65 Z403 65),Z3500,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1127 7),Z4046,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1886,(R u121 Z2525 121)⟩,⟨⟨Z609,Z3696,Z609,Z609⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),Z4146,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,(R u120 Z2049 120),Z2739⟩,⟨⟨Z781,Z3878,Z781,Z781⟩,Z1533,Z2264,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3328,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1017,Z3987,Z1017,Z1017⟩,Z1749,Z2416⟩,⟨⟨Z450,Z3563,Z450,Z450⟩,⟨(R (R Z1187 u32 32) u56 56),Z4079,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u6 Z1921 6),(R Z2567 u58 58)⟩,⟨⟨(R u6 Z642 6),Z3746,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1428,(R u121 (R u107 Z2104 107) 121),(R u120 Z2780 120)⟩,⟨⟨(R u65 Z832 65),Z3906,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1583 u91 91),(R Z2301 u61 61),Z3097⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3384,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z4006,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1802,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z496 u43 43),Z3596,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u57 (R u27 Z1232 27) 57),(R (R Z4099 u32 32) u60 60),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1958,Z2633⟩,⟨⟨Z682,Z3787,Z682,Z682⟩,(R Z1478 u125 125),Z2161,Z2804⟩,⟨⟨Z875,Z3926,Z875,Z875⟩,Z1637,Z2335,(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3211,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,(R Z3934 u60 60),Z886,Z886⟩,(R u1 Z1647 1),Z2341⟩,⟨⟨(R u71 Z308 71),Z3415,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1065 6),Z4013,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1820 u44 44),Z2467⟩,⟨⟨(R Z521 u91 91),Z3613,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u121 Z1252 121),Z4105,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1971 7),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3795,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1487,(R Z2169 u122 122),Z2820⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3293,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,(R Z3954 u32 32),Z931,Z931⟩,Z1693,Z2366⟩,⟨⟨Z368,Z3470,Z368,Z368⟩,⟨(R u70 Z1100 70),Z4032,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1852,(R u57 Z2496 57)⟩,⟨⟨Z575,Z3663,Z575,Z575⟩,⟨Z1303,Z4133,Z1303,Z1303⟩,(R u71 Z2004 71),Z2713⟩,⟨⟨Z735,Z3840,Z735,Z735⟩,Z1517,(R u107 Z2253 107),Z2845⟩⟩,⟨⟨⟨Z164,Z3309,Z164,Z164⟩,⟨Z988,(R Z3974 u60 60),Z988,Z988⟩,Z1725,Z2392⟩,⟨⟨Z421,Z3512,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4052,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),Z2537⟩,⟨⟨Z618,Z3706,Z618,Z618⟩,⟨Z1413,Z4152,Z1413,Z1413⟩,(R u57 Z2070 57),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z798 1),Z3883,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1552 27),Z2269,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3339,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1028 u5 5),Z3992,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1775,Z2422⟩,⟨⟨Z460,Z3570,Z460,Z460⟩,⟨(R u120 Z1202 120),Z4085,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1935 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3760,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1452 u61 61),Z2122,Z2785⟩,⟨⟨Z845,(R Z3913 u32 32),Z845,Z845⟩,Z1617,(R Z2323 u125 125),(R (R Z3104 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z3938,Z896,Z896⟩,(R u1 Z1655 1),Z2346⟩,⟨⟨(R u71 Z312 71),Z3427,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1073 6),Z4018,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1825 u44 44),Z2473⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3635,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1269,(R Z4110 u60 60),Z1269,Z1269⟩,(R u7 Z1977 7),Z2657⟩,⟨⟨(R u7 Z704 7),Z3806,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1499,(R u107 Z2203 107),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3297,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z949 u91 91),Z3958,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1699,Z2371⟩,⟨⟨(R u1 Z379 1),Z3481,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z4037,Z1110,Z1110⟩,Z1869,(R u57 Z2503 57)⟩,⟨⟨Z579,Z3670,Z579,Z579⟩,⟨(R Z1317 u122 122),Z4138,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2022,(R Z2726 u61 61)⟩,⟨⟨(R Z760 u32 32),Z3866,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1522,(R u107 Z2257 107),Z2850⟩⟩,⟨⟨⟨Z190,Z3318,Z190,Z190⟩,⟨(R Z999 u116 116),Z3978,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1733,(R u107 Z2409 107)⟩,⟨⟨Z433,Z3521,Z433,Z433⟩,⟨(R u71 Z1152 71),Z4057,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1904 u69 69),Z2554⟩,⟨⟨(R Z627 u69 69),Z3712,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1417,Z4157,Z1417,Z1417⟩,(R u57 Z2083 57),Z2759⟩,⟨⟨(R u1 Z811 1),Z3897,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1564,Z2280,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3372,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z3998,Z1037,Z1037⟩,(R u107 Z1783 107),Z2432⟩,⟨⟨Z469,Z3577,Z469,Z469⟩,⟨Z1216,(R Z4090 u32 32),Z1216,Z1216⟩,(R u70 Z1944 70),Z2601⟩,⟨⟨(R u70 Z668 70),Z3776,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1460,(R (R Z2140 u44 44) u58 58),(R u120 Z2790 120)⟩,⟨⟨Z856,Z3917,Z856,Z856⟩,Z1621,(R Z2328 u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3257,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z903 27),Z3944,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1670 65),Z2357⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3434,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1079,Z4023,Z1079,Z1079⟩,Z1836,Z2483⟩,⟨⟨Z556,Z3645,Z556,Z556⟩,⟨(R (R Z1291 u28 28) u58 58),Z4115,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u71 Z1991 71),(R (R Z2673 u56 56) u60 60)⟩,⟨⟨(R u71 Z720 71),Z3817,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1508,(R (R u107 Z2217 107) u123 123),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z3301 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z973 u28 28),Z3964,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1707,Z2377⟩,⟨⟨(R u65 Z396 65),Z3489,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1122 7),Z4042,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1881,(R u121 Z2519 121)⟩,⟨⟨Z599,Z3689,Z599,Z599⟩,⟨(R Z1321 u122 122),Z4142,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u120 Z2043 120),Z2732⟩,⟨⟨Z772,Z3875,Z772,Z772⟩,Z1528,Z2261,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3323,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1003 u116 116),Z3982,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1744,(R u107 Z2413 107)⟩,⟨⟨Z442,Z3545,Z442,Z442⟩,⟨Z1158,Z4062,Z1158,Z1158⟩,(R u6 Z1914 6),(R Z2563 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3735,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1421,(R Z4165 u60 60),Z1421,Z1421⟩,(R u121 Z2098 121),Z2770⟩,⟨⟨(R u65 Z826 65),Z3902,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1576,(R Z2297 u61 61),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3378,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1045,Z4002,Z1045,Z1045⟩,Z1795,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z474,Z3591,Z474,Z474⟩,⟨(R u57 Z1226 57),(R Z4095 u32 32),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1950 70),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3783,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1471,Z2154,(R u120 Z2794 120)⟩,⟨⟨Z866,Z3923,Z866,Z866⟩,Z1634,Z2332,Z3199⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3261 u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z916 27),Z3948,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1682 65),Z2361⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3443,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z4027,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1848 u116 116),Z2487⟩,⟨⟨Z565,Z3654,Z565,Z565⟩,⟨(R (R Z1295 u28 28) u58 58),(R Z4120 u60 60),(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u71 Z1999 71),Z2704⟩,⟨⟨(R u71 Z727 71),Z3833,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,(R (R u107 Z2222 107) u123 123),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z3305 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z979,Z3968,Z979,Z979⟩,Z1720,Z2381⟩,⟨⟨(R u65 Z405 65),Z3505,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4047,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1889,(R u121 Z2528 121)⟩,⟨⟨Z610,Z3697,Z610,Z610⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z4147,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R u120 Z2051 120),Z2745⟩,⟨⟨Z784,Z3879,Z784,Z784⟩,Z1534,Z2265,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3331,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1019,Z3988,Z1019,Z1019⟩,Z1752,Z2418⟩,⟨⟨Z451,Z3564,Z451,Z451⟩,⟨Z1194,Z4081,Z1194,Z1194⟩,(R u6 Z1923 6),Z2573⟩,⟨⟨(R u6 Z644 6),Z3756,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1434,(R u121 (R u107 Z2106 107) 121),(R u120 Z2781 120)⟩,⟨⟨(R u65 Z834 65),Z3907,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1585 u91 91),(R Z2302 u61 61),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3385,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1054 u69 69),(R Z4009 u60 60),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1805,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z501,Z3598,Z501,Z501⟩,⟨(R u57 Z1234 57),(R Z4100 u32 32),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1962 7),Z2639⟩,⟨⟨Z686,Z3789,Z686,Z686⟩,(R Z1479 u125 125),(R Z2164 u122 122),Z2806⟩,⟨⟨Z878,Z3928,Z878,Z878⟩,Z1638,Z2336,(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458207 ok2458207)
