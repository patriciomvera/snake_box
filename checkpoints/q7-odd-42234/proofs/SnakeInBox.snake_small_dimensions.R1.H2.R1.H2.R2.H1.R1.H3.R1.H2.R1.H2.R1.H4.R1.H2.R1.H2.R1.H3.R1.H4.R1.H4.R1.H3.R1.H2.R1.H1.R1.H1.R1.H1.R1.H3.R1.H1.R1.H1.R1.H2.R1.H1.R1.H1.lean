import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16980353213) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 12482723857) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309471) (lf 120960977551514)) (node (node (lf 5570207763) (lf 3490077) (lf 5570207763) (lf 5570207763)) (node (lf 129205167055019) (lf 109963645616186) (lf 129205167055019) (lf 129205167055019)) (lf 56630687883331) (lf 6913040483)) (node (node (lf 18143619768329) (lf 3162443) (lf 18143619768329) (lf 18143619768329)) (lf 3959873587) (lf 6241755211) (lf 136905372803303)) (node (node (lf 4228128799) (lf 3506557) (lf 4228128799) (lf 4228128799)) (lf 1116994424628641944) (lf 12544200348022960848916) (lf 9298240007368016167116))) (node (node (node (lf 303109) (lf 17114800369) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 116558433779736) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969645944864) (lf 139103053766869)) (node (node (lf 46731190542357) (lf 3522857) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 16644636744) (lf 11879686315) (lf 11879686315)) (lf 8486466154191170060422) (lf 15772442819)) (node (node (lf 7969822190145161576584) (lf 3473751) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1482805) (lf 5436465223) (lf 9150666052579048063176)) (node (node (lf 14966579351) (lf 12483338298) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 1540282755446259734) (lf 132507192090831))) (node (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 125355600674856) (lf 26940786663461) (lf 26940786663461)) (lf 46734143692867) (lf 12913148743045081579550)) (node (node (lf 6641530511650192507012) (lf 3473717) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243499) (lf 16107880534) (lf 4228243499) (lf 4228243499)) (lf 119310502109321) (lf 130307766132933)) (node (node (lf 120409073885339) (lf 3539301) (lf 120409073885339) (lf 120409073885339)) (lf 828761849185206420) (lf 14966972615) (lf 131407546245347)) (node (node (lf 6644080675) (lf 16912523388) (lf 6644080675) (lf 6644080675)) (lf 4094074925) (lf 119311441666201) (lf 9372026984762097385646))) (node (node (node (lf 1695879) (lf 3326223) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 16107601972) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747322053) (lf 9371950412022486253726)) (node (node (lf 118207768879251) (lf 3440961) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450033) (lf 16108011622) (lf 1450033) (lf 1450033)) (lf 12175328519692063703115) (lf 13208364209366475784230)) (node (node (lf 6241361941) (lf 3482023) (lf 6241361941) (lf 6241361941)) (lf 828762948696850582) (lf 5839167571) (lf 68726792478797)) (node (node (lf 55528088969251) (lf 15301927012) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429913244) (lf 51133398278219) (lf 679987)))) (node (node (node (node (lf 1204357) (lf 210015244632158) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 15301640209) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551833775) (lf 51133398294557)) (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 125356808634426) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 113812943986883) (lf 7181492323)) (node (node (lf 1261025489527668744) (lf 3178833) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3959840787) (lf 6241755205) (lf 136904835915945)) (node (node (lf 6375596059) (lf 3408255) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051482) (lf 121510330671253) (lf 9298240007367613317292))) (node (node (node (lf 1351813) (lf 2072817) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 126454038577176) (lf 127005338443943) (lf 127005338443943)) (lf 5033730115) (lf 14832804045)) (node (node (lf 83418980732527781374738436) (lf 3309867) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 119860995244116) (lf 11879686309) (lf 11879686309)) (lf 1477224663142154308) (lf 59930162520133)) (node (node (lf 50029725442067) (lf 3391835) (lf 50029725442067) (lf 50029725442067)) (lf 1387141674136125476) (lf 6375989323) (lf 9150666052579047833768)) (node (node (lf 2214846489) (lf 14362001413) (lf 2214846489) (lf 2214846489)) (lf 855787295844155546) (lf 122060287959190) (lf 132507192058031))) (node (node (node (lf 9887797121271134814212) (lf 3383707) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1333091880732508168) (lf 16644374568) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 55531042021443) (lf 14967070879)) (node (node (lf 1237015) (lf 3408183) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 125358956118106) (lf 7449600047) (lf 7449600047)) (lf 8560226109437932765320) (lf 1062977070778040516)) (node (node (lf 120409073868947) (lf 3457383) (lf 120409073868947) (lf 120409073868947)) (lf 1396149973036711974) (lf 1712209) (lf 131407411962059)) (node (node (lf 6644129827) (lf 11275395112) (lf 6644129827) (lf 6644129827)) (lf 8389107741) (lf 14564368537) (lf 16175194321))) (node (node (node (lf 927837191354318982) (lf 3162391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831877675) (lf 102266795671606) (lf 58827831877675) (lf 58827831877675)) (lf 7822338331541218279556) (lf 14967054497)) (node (node (lf 100615985488019) (lf 3391811) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849709) (lf 16108044394) (lf 132503030849709) (lf 132503030849709)) (lf 120410282221763) (lf 128108608413863)) (node (node (lf 10537361557) (lf 3473779) (lf 10537361557) (lf 10537361557)) (lf 101717107974297) (lf 6107619411) (lf 13429720636300764741676)) (node (node (lf 55528894308389) (lf 1966087) (lf 55528894308389) (lf 55528894308389)) (lf 4228341815) (lf 52232909840411) (lf 16712016089)))) (node (node (node (node (lf 1335431) (lf 1720444884026638398) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 2031633) (lf 56627600613411) (lf 56627600613411)) (lf 1144019321196298398) (lf 68725718556701)) (node (node (lf 12013756563) (lf 3227941) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 16644522042) (lf 3020251173) (lf 3020251173)) (lf 127007486189767) (lf 7181459491)) (node (node (lf 88520954912905) (lf 3391829) (lf 88520954912905) (lf 88520954912905)) (lf 12148170915) (lf 14832738507) (lf 132506789388457)) (node (node (lf 86441664369572614550798358) (lf 3539327) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105016045559987) (lf 118761551593620) (lf 61030076833839))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 138548666662936) (lf 127005875298467) (lf 127005875298467)) (lf 13356277955) (lf 9298154428528259072156)) (node (node (lf 117108257235091) (lf 3309873) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 16107864148) (lf 15906218149) (lf 15906218149)) (lf 114912455614661) (lf 1603336999258325028)) (node (node (lf 50031738707987) (lf 3318163) (lf 50031738707987) (lf 50031738707987)) (lf 1387141674136010772) (lf 7449862223) (lf 61030211084331)) (node (node (lf 10805829789) (lf 15435874309) (lf 10805829789) (lf 10805829789)) (lf 4094124085) (lf 14564384981) (lf 131407411994799))) (node (node (node (lf 918828892453732484) (lf 3260685) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335497) (lf 102266661453876) (lf 101716168335497) (lf 101716168335497)) (lf 55531042086981) (lf 17114587343)) (node (node (lf 47832447000599) (lf 3522871) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 139652607492186) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 1062977070777794724)) (node (node (lf 1286173) (lf 3391851) (lf 1286173) (lf 1286173)) (lf 11437260579116744491030) (lf 14027448521) (lf 1071986469458690250)) (node (node (lf 15235063971) (lf 12482723847) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 16711885001) (lf 16175177937))) (node (node (node (lf 1187977) (lf 3408153) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 119858981978166) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412670172896167501956) (lf 1810649)) (node (node (lf 6715326495144419672198) (lf 3195205) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1080961229026328720) (lf 2031856) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 129206509461699) (lf 8781695141208057757862)) (node (node (lf 12684894365) (lf 3449251) (lf 12684894365) (lf 12684894365)) (lf 136901614297241) (lf 6107586579) (lf 139104127639781)) (node (node (lf 95119098552483) (lf 16912539772) (lf 95119098552483) (lf 95119098552483)) (lf 8523341871) (lf 12765570287405265141786) (lf 136904768684216)))) (node (node (node (node (lf 1597603) (lf 140203706269886) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 98966247473176) (lf 56628540137507) (lf 56628540137507)) (lf 4228259873) (lf 14832853197)) (node (node (lf 29138736029715) (lf 3309863) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 125357748158536) (lf 4094009381) (lf 4094009381)) (lf 127008023044291) (lf 15369789603)) (node (node (lf 6789122479188201341064) (lf 3539285) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12282388627) (lf 15906480325) (lf 136905372803273)) (node (node (lf 10671579287) (lf 12080685108) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 52232641470487) (lf 69826438291503))) (node (node (node (lf 1368199) (lf 3260675) (lf 1368199) (lf 1368199)) (node (lf 8486322021408760414342) (lf 102265856147496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 15235342531) (lf 69825364451407)) (node (node (lf 99516339658901) (lf 3277107) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 119861129461846) (lf 3288719399) (lf 3288719399)) (lf 128107668906183) (lf 128108474425541)) (node (node (lf 102815008792731) (lf 3391845) (lf 102815008792731) (lf 102815008792731)) (lf 101716973625493) (lf 16040730831) (lf 13355938164705535475786)) (node (node (lf 1335331) (lf 1966213) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 14564384969) (lf 140203773452463))) (node (node (node (lf 647215) (lf 3211535) (lf 647215) (lf 647215)) (node (lf 128105521225897) (lf 119858847760436) (lf 128105521225897) (lf 128105521225897)) (lf 125907571876035) (lf 140202699612367)) (node (node (lf 84022336846697872777953286) (lf 3522875) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 16644866148) (lf 12819226791) (lf 12819226791)) (lf 58829979639883) (lf 1612349146651181126)) (node (node (lf 6241361947) (lf 3342701) (lf 6241361947) (lf 6241361947)) (lf 105015642841239) (lf 132505178579145) (lf 1071985919098699946)) (node (node (lf 15235113123) (lf 14228185172) (lf 15235113123) (lf 15235113123)) (lf 139100905971885) (lf 9150562459341049888920) (lf 132506789224625))) (node (node (node (lf 1204243) (lf 3162395) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 16107618358) (lf 129204227498147) (lf 129204227498147)) (lf 47834058006599) (lf 1810593)) (node (node (lf 7896026205551422750854) (lf 3375433) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421747) (lf 17047683198) (lf 3691421747) (lf 3691421747)) (lf 1053955576194228418) (lf 132506789404901)) (node (node (lf 14832607389) (lf 3391869) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 51132995510293) (lf 139104127639725)) (node (node (lf 125905692565667) (lf 12080021521) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 122060556427466) (lf 208915598770236))))) (node (node (node (node (node (lf 548883) (lf 139104060407996) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 14227767313) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866551) (lf 122060489179290)) (node (node (lf 3422740499) (lf 3522845) (lf 3422740499) (lf 3422740499)) (node (lf 129205167022243) (lf 116560715481146) (lf 129205167022243) (lf 129205167022243)) (lf 56630687948871) (lf 7181475939)) (node (node (lf 10330320810210796666888) (lf 3195211) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3691405347) (lf 7315497035) (lf 132506789404873)) (node (node (lf 6375612447) (lf 3539325) (lf 6375612447) (lf 6375612447)) (lf 1116994424494424216) (lf 1531274456545656852) (lf 9298240007368016167084))) (node (node (node (lf 565253) (lf 2089209) (lf 565253) (lf 565253)) (node (lf 100616656707747) (lf 117657945423896) (lf 100616656707747) (lf 100616656707747)) (lf 175926021586976) (lf 121510733455517)) (node (node (lf 46732801155093) (lf 3162411) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 138551887888456) (lf 11611234469) (lf 11611234469)) (lf 8486466157489772093574) (lf 15772442787)) (node (node (lf 7969822190145161560200) (lf 3490135) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834789) (lf 6376005711) (lf 9150666052579048063144)) (node (node (lf 14966841503) (lf 13422862408) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 12617996332616565440534) (lf 132507192090799))) (node (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 126455112319016) (lf 26940786647049) (lf 26940786647049)) (lf 55530236715075) (lf 14967070935)) (node (node (lf 7822122132367603810436) (lf 3506485) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468971) (lf 16644751446) (lf 7449468971) (lf 7449468971)) (lf 128106595131529) (lf 130307766132901)) (node (node (lf 102815008776339) (lf 3359079) (lf 102815008776339) (lf 102815008776339)) (lf 846776247694688404) (lf 16040714439) (lf 131407546245323)) (node (node (lf 2886000675) (lf 17046741118) (lf 2886000675) (lf 2886000675)) (lf 4094074909) (lf 136903762043033) (lf 16175194349))) (node (node (node (lf 1433759) (lf 3178773) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 16644472884) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840344261) (lf 14967087313)) (node (node (lf 100615985504407) (lf 3522881) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288719401) (lf 16644882534) (lf 3288719401) (lf 3288719401)) (lf 113813212455107) (lf 128108608643271)) (node (node (lf 6241624093) (lf 3359091) (lf 6241624093) (lf 6241624093)) (lf 855785096552431766) (lf 6107603027) (lf 68726792478765)) (node (node (lf 55528894275619) (lf 15435874311) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429847708) (lf 51133398278171) (lf 203416228479026)))) (node (node (node (node (lf 1335429) (lf 210015244632126) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 15435874321) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551833759) (lf 68725718605901)) (node (node (lf 12013707411) (lf 3211553) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064422562) (lf 126456320278586) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118210990497987) (lf 6913024067)) (node (node (lf 88520954929301) (lf 3211601) (lf 88520954929301) (lf 88520954929301)) (lf 92484965266054652776169490) (lf 7315497029) (lf 128108608430249)) (node (node (lf 4228112407) (lf 3441023) (lf 4228112407) (lf 4228112407)) (lf 11584834534455803985946) (lf 120960776315076) (lf 1957999))) (node (node (node (lf 1613957) (lf 2040049) (lf 1613957) (lf 1613957)) (node (lf 127005875314855) (lf 128653061865496) (lf 127005875314855) (lf 127005875314855)) (lf 5570601027) (lf 16980353237)) (node (node (lf 83418980840616371454885892) (lf 3457325) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12685025453) (lf 125358553464916) (lf 12685025453) (lf 12685025453)) (lf 1477220814650114056) (lf 59930162520101)) (node (node (lf 50031738724379) (lf 3490139) (lf 50031738724379) (lf 50031738724379)) (lf 1387141674136125460) (lf 7449731147) (lf 1925227)) (node (node (lf 2214830105) (lf 14362386518) (lf 2214830105) (lf 2214830105)) (lf 846779546229620890) (lf 118761685827734) (lf 140203907735727))) (node (node (node (lf 1417373) (lf 3178765) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 138549740404776) (lf 101716168335525) (lf 101716168335525)) (lf 46734412161093) (lf 14967038159)) (node (node (lf 47830433718291) (lf 3424567) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702699) (lf 126458467762266) (lf 11879702699) (lf 11879702699)) (lf 8560262138234951729288) (lf 1062977070778040484)) (node (node (lf 837756402579759250) (lf 3506535) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149973036711958) (lf 1513254010252525584) (lf 131407411962027)) (node (node (lf 11208532131) (lf 12080701492) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 136903762026697) (lf 16175194289))) (node (node (node (lf 270353) (lf 3211543) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 109963377180726) (lf 58827831894059) (lf 58827831894059)) (lf 8412634141899923931268) (lf 1827025)) (node (node (lf 118208171532435) (lf 3424579) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 16644915306) (lf 132503030849705) (lf 132503030849705)) (lf 129206375243971) (lf 131407143526599)) (node (node (lf 12684861595) (lf 3506547) (lf 12684861595) (lf 12684861595)) (lf 136901614297269) (lf 5839151171) (lf 132507057873125)) (node (node (lf 55528894341157) (lf 1966215) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 12765570287955625001034) (lf 16712016057)))) (node (node (node (node (lf 1597575) (lf 17114718399) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 2031761) (lf 30239724216359) (lf 30239724216359)) (lf 1144019321196232862) (lf 12839352759550854397980)) (node (node (lf 801725406134829203) (lf 3309861) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315234859) (lf 138550948364346) (lf 7315234859) (lf 7315234859)) (lf 127008023060679) (lf 15504023779)) (node (node (lf 101715631349909) (lf 3424597) (lf 101715631349909) (lf 101715631349909)) (lf 12148170899) (lf 15906480331) (lf 136904835899593)) (node (node (lf 10805829787) (lf 10200743941) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 120960574849172) (lf 69826438324303))) (node (node (node (lf 581639) (lf 3195139) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 139648178307096) (lf 127005875364007) (lf 127005875364007)) (lf 13624713411) (lf 1826911)) (node (node (lf 99516339626131) (lf 3162419) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 16644735060) (lf 15906349229) (lf 15906349229)) (lf 128106595147973) (lf 13134568224772871192612)) (node (node (lf 10404224882845128286226) (lf 3342687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973740181) (lf 14027448523) (lf 59930565173323)) (node (node (lf 10805829785) (lf 15436128358) (lf 10805829785) (lf 10805829785)) (lf 4094124077) (lf 119311441764553) (lf 140203773485263))) (node (node (node (lf 253969) (lf 3293453) (lf 253969) (lf 253969)) (node (lf 128105521160359) (lf 109963242962996) (lf 128105521160359) (lf 128105521160359)) (lf 97926681079912863791333380) (lf 122610245099727)) (node (node (lf 47830836371475) (lf 3359035) (lf 47830836371475) (lf 47830836371475)) (node (lf 11745452199) (lf 126459138850916) (lf 11745452199) (lf 11745452199)) (lf 58829979623499) (lf 1892455)) (node (node (lf 2214830107) (lf 3441003) (lf 2214830107) (lf 2214830107)) (lf 101717107957911) (lf 132505178595529) (lf 1071986469458690218)) (node (node (lf 11476983971) (lf 12483354682) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 14564270233) (lf 16175177905))) (node (node (node (lf 1319057) (lf 3424537) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 125356540198966) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 14832836769)) (node (node (lf 7895918115861830975622) (lf 3342661) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961229026295952) (lf 16913399932) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 129207314800843) (lf 1044962122311188646)) (node (node (lf 14832378013) (lf 3187075) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 1744981) (lf 130307900350669)) (node (node (lf 99517145063587) (lf 17046757502) (lf 99517145063587) (lf 99517145063587)) (lf 8523341855) (lf 122610379350219) (lf 2072701)))) (node (node (node (node (lf 873787397950718084) (lf 17114833145) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 100065759117336) (lf 56628540203047) (lf 56628540203047)) (lf 4094042145) (lf 16980353243)) (node (node (lf 46730922074131) (lf 3375401) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 126457259802696) (lf 7315234853) (lf 7315234853)) (lf 127008023109831) (lf 15772475619)) (node (node (lf 7969714099905612644488) (lf 3359063) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824099) (lf 15906611405) (lf 136905372803241)) (node (node (lf 12819095707) (lf 12214255621) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 1540282755446358086) (lf 13503516619794991923246))) (node (node (node (lf 1630343) (lf 3293443) (lf 1630343) (lf 1630343)) (node (lf 8486322024707362447494) (lf 109962437656616) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 15235375299) (lf 69825364451359)) (node (node (lf 117108525703317) (lf 3375413) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 125358687682646) (lf 4228259887) (lf 4228259887)) (lf 128106595147913) (lf 128108474425509)) (node (node (lf 120407194837147) (lf 3424613) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 13893198023) (lf 13355938164705535475754)) (node (node (lf 2617548835) (lf 2031621) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 16711885015) (lf 9372026984762366017742))) (node (node (node (lf 9961593105864873607174) (lf 3244303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 125356405981236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747289283) (lf 140202699612319)) (node (node (lf 84023517438318590189256710) (lf 3350935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 138553766936676) (lf 16040452263) (lf 16040452263)) (lf 58829979607107) (lf 1612349146651181094)) (node (node (lf 2214830101) (lf 3285391) (lf 2214830101) (lf 2214830101)) (lf 105015642742935) (lf 16174948557) (lf 1941613)) (node (node (lf 8338730055520019054755) (lf 14362001415) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971869) (lf 1794139) (lf 8892402629997261095088))) (node (node (node (lf 1543675923) (lf 3195163) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 16644489270) (lf 129205167038635) (lf 129205167038635)) (lf 56630151028807) (lf 1712289)) (node (node (lf 1253401) (lf 3408201) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 139654889193596) (lf 3959857203) (lf 3959857203)) (lf 1053962173398221003) (lf 136904835916005)) (node (node (lf 8117414157133615939732) (lf 3416479) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 833265998702641304) (lf 1531274456545771588) (lf 132507057823949)) (node (node (lf 125906229436579) (lf 12080783412) (lf 125906229436579) (lf 125906229436579)) (lf 69823216672815) (lf 999920078253801626) (lf 208915598639164))))) (node (node (node (node (node (lf 548899) (lf 2089087) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 14362001425) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866543) (lf 1810525)) (node (node (lf 3422773267) (lf 3490079) (lf 3422773267) (lf 3422773267)) (node (lf 837765199746654370) (lf 117660227125306) (lf 837765199746654370) (lf 837765199746654370)) (lf 98530627489893313900199942) (lf 6778806339)) (node (node (lf 1261021641035644936) (lf 3293515) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3691405331) (lf 5436448837) (lf 132506789404841)) (node (node (lf 2080595991) (lf 3359103) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 121510599237829) (lf 9298240007368015970476))) (node (node (node (lf 1122437) (lf 2089201) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 119856968712216) (lf 127004935774371) (lf 127004935774371)) (lf 175925887369248) (lf 139103053766861)) (node (node (lf 46732801187861) (lf 3195179) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 139651399532616) (lf 12684992683) (lf 12684992683)) (lf 8486466157489704943750) (lf 8634112179769926238370)) (node (node (lf 1269787) (lf 3539287) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 7449747535) (lf 8855486620552901755048)) (node (node (lf 8191210140627843104918) (lf 14227767301) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221098) (lf 122609976533143) (lf 140203907735783))) (node (node (node (lf 7379454313395251101828) (lf 3514795) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1333091880732508196) (lf 128654135607336) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 46734412128323) (lf 14967070927)) (node (node (lf 7822230220957683957892) (lf 3522869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243495) (lf 138552827412566) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443769540) (lf 128108474179749)) (node (node (lf 120407194820755) (lf 3408231) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163456660) (lf 16040845519) (lf 131407546245291)) (node (node (lf 3422871587) (lf 10200743943) (lf 3422871587) (lf 3422871587)) (lf 8389107765) (lf 14564368585) (lf 16175194345))) (node (node (node (lf 1695903) (lf 3227925) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 138550545711156) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377215173) (lf 1827037)) (node (node (lf 118208171548823) (lf 3547567) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288703017) (lf 138553901154406) (lf 3288703017) (lf 3288703017)) (lf 120410416455883) (lf 128108608643239)) (node (node (lf 85837127663781805736280084) (lf 3391859) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855784546461073558) (lf 5704933443) (lf 68726792429645)) (node (node (lf 29140078370853) (lf 15436144742) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022027194524) (lf 52232909905995) (lf 1859763)))) (node (node (node (node (lf 1597573) (lf 210015244501054) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1966097) (lf 1368103) (lf 1368103)) (lf 860289795624386718) (lf 68725718605853)) (node (node (lf 10403111059) (lf 3277089) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 128655343566906) (lf 1417261) (lf 1417261)) (lf 127007083520195) (lf 6913024035)) (node (node (lf 101715094462613) (lf 3342673) (lf 101715094462613) (lf 101715094462613)) (lf 12282405043) (lf 7315628109) (lf 136905372803301)) (node (node (lf 6375596055) (lf 3473791) (lf 6375596055) (lf 6375596055)) (lf 11584825526706189451290) (lf 990910679573102740) (lf 69826438324327))) (node (node (node (lf 73735) (lf 139654890193136) (lf 73735) (lf 73735)) (node (lf 100617059360931) (lf 16107372568) (lf 100617059360931) (lf 100617059360931)) (lf 5033746499) (lf 14832803997)) (node (node (lf 86321931657363) (lf 3178801) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 126458065109076) (lf 15906250925) (lf 15906250925)) (lf 1477224663142154248) (lf 1603340847750594628)) (node (node (lf 50029859659795) (lf 3277149) (lf 50029859659795) (lf 50029859659795)) (lf 1387137825643986964) (lf 6375989319) (lf 61030211084387)) (node (node (lf 10625473221738958618640) (lf 15301640197) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855786745484361882) (lf 999917878962077846) (lf 140203773485287))) (node (node (node (lf 1679517) (lf 3195149) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (lf 55530505183301) (lf 17114587351)) (node (node (lf 30238650343447) (lf 3473719) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 16107913306) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443769480) (lf 1044961022799544484)) (node (node (lf 981871590655615122) (lf 3539303) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396146124410372118) (lf 114912858317001) (lf 131407411765419)) (node (node (lf 11476967587) (lf 12214255623) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 119311307448473) (lf 16175177961))) (node (node (node (lf 401425) (lf 3277079) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 116560447045686) (lf 58827831861283) (lf 58827831861283)) (lf 8412670170696942895236) (lf 1826977)) (node (node (lf 118209782145171) (lf 3457347) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030833321) (lf 138554169589866) (lf 132503030833321) (lf 132503030833321)) (lf 129207314784459) (lf 1071984270166999238)) (node (node (lf 14832345243) (lf 3539315) (lf 14832345243) (lf 14832345243)) (lf 101717107875993) (lf 5839151123) (lf 132507057873101)) (node (node (lf 88253503491431971867082756) (lf 2031623) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341883) (lf 12765570287955625000986) (lf 16711884985)))) (node (node (node (node (lf 1335443) (lf 17114587327) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 16912449553) (lf 56628003282983) (lf 56628003282983)) (lf 1144019320927797406) (lf 12839492372788972978204)) (node (node (lf 1220629) (lf 3162407) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 139650460008506) (lf 3288703013) (lf 3288703013)) (lf 118211393151171) (lf 15772459235)) (node (node (lf 119307280490633) (lf 3473749) (lf 119307280490633) (lf 119307280490633)) (lf 12550856883) (lf 14027432133) (lf 136904835899561)) (node (node (lf 10805829783) (lf 10201636888) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 990910679573102740) (lf 69826438324271))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 6715398561535624495238) (lf 98967321215016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15235326147) (lf 69825364451415)) (node (node (lf 117108525670547) (lf 3195187) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 138552693194836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 110514274869385) (lf 1603340847750348836)) (node (node (lf 10404368998033204142098) (lf 3514795) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447589) (lf 14027448519) (lf 59930565173291)) (node (node (lf 10805813401) (lf 15704563818) (lf 10805813401) (lf 10805813401)) (lf 8389107771) (lf 136903762043093) (lf 140203773485231))) (node (node (node (lf 385041) (lf 3326221) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 116560312827956) (lf 128105521160357) (lf 128105521160357)) (lf 112713432342723) (lf 140202699612375)) (node (node (lf 47832446984211) (lf 3391803) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226795) (lf 128658162139236) (lf 12819226795) (lf 12819226795)) (lf 50033081278531) (lf 61029808365607)) (node (node (lf 1946378261) (lf 3457387) (lf 1946378261) (lf 1946378261)) (lf 105015777091751) (lf 16174948559) (lf 1071986469458493610)) (node (node (lf 12013854883) (lf 13422878792) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 16711884953) (lf 16175145169))) (node (node (node (lf 1450129) (lf 3490073) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 126456051843126) (lf 129204361732267) (lf 129204361732267)) (lf 47833655337027) (lf 1810641)) (node (node (lf 7896026202252887867526) (lf 3227975) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1080961228892078224) (lf 17047617662) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 129207314768067) (lf 1071984270166769830)) (node (node (lf 12684861589) (lf 3219847) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 51132995624981) (lf 130307900350637)) (node (node (lf 125905424130211) (lf 10200743953) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705591) (lf 121510733373595) (lf 68726792364093)))) (node (node (node (node (lf 73733) (lf 17114833137) (lf 73733) (lf 73733)) (node (lf 88858040197222780681601030) (lf 102264782405656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 175926021685296) (lf 14832853149)) (node (node (lf 46732801122323) (lf 3408169) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315365933) (lf 128656283091016) (lf 7315365933) (lf 7315365933)) (lf 7896134315035445444742) (lf 15504007363)) (node (node (lf 7969822190145161576596) (lf 3408215) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550824083) (lf 8707854109071898132676) (lf 132506789159081)) (node (node (lf 14966579355) (lf 12214902838) (lf 14966579355) (lf 14966579355)) (lf 105015911276715) (lf 1540282755446358038) (lf 132507192090855))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 116559507521576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1017924579749298371) (lf 69825364418639)) (node (node (lf 117110136316053) (lf 3391797) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 126458199326806) (lf 7449485359) (lf 7449485359)) (lf 128107132035269) (lf 130307497681093)) (node (node (lf 102814874558611) (lf 3457381) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571364) (lf 14966972619) (lf 13355929156955920744490)) (node (node (lf 2885984291) (lf 2031749) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 14564384921) (lf 9372026984762366017710))) (node (node (node (lf 1302663) (lf 3260687) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 126455917625396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840311491) (lf 140202699579599)) (node (node (lf 87421443301523) (lf 3375425) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040583343) (lf 139653278580836) (lf 16040583343) (lf 16040583343)) (lf 12175256455500821782594) (lf 1612345298024710182)) (node (node (lf 6241394717) (lf 3309935) (lf 6241394717) (lf 6241394717)) (lf 855785096552530086) (lf 16174948553) (lf 68726792478821)) (node (node (lf 1351717) (lf 14362402902) (lf 1351717) (lf 1351717)) (lf 851282596235411612) (lf 52233044189259) (lf 811091))) (node (node (node (lf 1812111379) (lf 3277083) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 138550679928886) (lf 102816082649251) (lf 102816082649251)) (lf 56630687899719) (lf 999920078052524192)) (node (node (lf 18143619768341) (lf 3457353) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 1679437) (lf 128108608659657)) (node (node (lf 1302559) (lf 3441021) (lf 1302559) (lf 1302559)) (lf 1116994424628740264) (lf 1531274456545771540) (lf 132507057823917)) (node (node (lf 99517413531813) (lf 12214255633) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672799) (lf 122060556427418) (lf 1711436585126035516))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 69826438225983) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 14630469649) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866527) (lf 68725718605909)) (node (node (lf 10134659219) (lf 3522847) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 119859250413626) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98531217785703672605851654) (lf 6778806307)) (node (node (lf 1261025489527685128) (lf 3342667) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3959840803) (lf 7315529805) (lf 136904835915977)) (node (node (lf 4228112411) (lf 3383707) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051498) (lf 119311307415701) (lf 9298226494919463764140))) (node (node (node (lf 1220741) (lf 2072825) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 125354526933016) (lf 100617059377319) (lf 100617059377319)) (lf 1597507) (lf 139103053766813)) (node (node (lf 83417800140907063963435012) (lf 3260715) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218155) (lf 117661971955796) (lf 15906218155) (lf 15906218155)) (lf 1646665) (lf 1876069)) (node (node (lf 32437673631771) (lf 3359067) (lf 32437673631771) (lf 32437673631771)) (lf 29140480991253) (lf 5302214727) (lf 9150634525732254580904)) (node (node (lf 1318945) (lf 14228168788) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 122060287959238) (lf 132507192058063))) (node (node (node (lf 237585) (lf 3547567) (lf 237585) (lf 237585)) (node (lf 1333088032240467976) (lf 16107503656) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 55530505150531) (lf 17114587355)) (node (node (lf 7822230220957885309060) (lf 3359031) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468967) (lf 139652339056726) (lf 7449468967) (lf 7449468967)) (lf 7969930299079227113608) (lf 130307497435301)) (node (node (lf 120409073901723) (lf 3424615) (lf 120409073901723) (lf 120409073901723)) (lf 1499191) (lf 8781650092566125297862) (lf 130307900137643)) (node (node (lf 3422904355) (lf 10201653272) (lf 3422904355) (lf 3422904355)) (lf 8389107757) (lf 16711885013) (lf 132507192074417))) (node (node (node (lf 1695919) (lf 3277077) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 139650057355316) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 1827033)) (node (node (lf 118209782161559) (lf 3359043) (lf 118209782161559) (lf 118209782161559)) (node (lf 11215841098488869093392) (lf 139653412798566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129206509478091) (lf 131407277777095)) (node (node (lf 10805813403) (lf 3424627) (lf 10805813403) (lf 10805813403)) (lf 101717107974313) (lf 5704933395) (lf 68726792429613)) (node (node (lf 55528357437477) (lf 15704580202) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 52232909905947) (lf 1851570)))) (node (node (node (node (lf 1204359) (lf 1720444884026638398) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 1966225) (lf 30239321546787) (lf 30239321546787)) (lf 1144019321196298414) (lf 68725718556749)) (node (node (lf 12013723795) (lf 3178789) (lf 12013723795) (lf 12013723795)) (node (lf 3288703019) (lf 16107651130) (lf 3288703019) (lf 3288703019)) (lf 118211393167559) (lf 7181459523)) (node (node (lf 119307280507029) (lf 3375445) (lf 119307280507029) (lf 119307280507029)) (lf 12550840499) (lf 13758980293) (lf 132506789388489)) (node (node (lf 6375858207) (lf 3506559) (lf 6375858207) (lf 6375858207)) (lf 11584834533905444192282) (lf 120960776315028) (lf 61030076833871))) (node (node (node (lf 188423) (lf 3162371) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 16644243480) (lf 127005338427555) (lf 127005338427555)) (lf 97322144410151951708749891) (lf 139103053717709)) (node (node (lf 99516071190675) (lf 3244337) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 128657088397396) (lf 12684992677) (lf 12684992677)) (lf 1477224663142137864) (lf 1603340847750594596)) (node (node (lf 50031738740763) (lf 3342685) (lf 50031738740763) (lf 50031738740763)) (lf 11363464594523139899412) (lf 7449731143) (lf 61030211084363)) (node (node (lf 88521357631641) (lf 15301910628) (lf 88521357631641) (lf 88521357631641)) (lf 1548349) (lf 122060220711062) (lf 131407411994831))) (node (node (node (lf 1679533) (lf 3244301) (lf 1679533) (lf 1679533)) (node (lf 101716705222823) (lf 100067638165556) (lf 101716705222823) (lf 101716705222823)) (lf 55531042054213) (lf 14967038111)) (node (node (lf 47830836387863) (lf 3506487) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 16644784218) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443753096) (lf 1062975421309026468)) (node (node (lf 981886983952629915) (lf 3359083) (lf 981886983952629915) (lf 981886983952629915)) (lf 1396149973036613654) (lf 132505178595533) (lf 129207851638955)) (node (node (lf 12013838499) (lf 12214919222) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 136903762026649) (lf 132507057856689))) (node (node (node (lf 663569) (lf 3375385) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 117659958689846) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412670172895966150788) (lf 14832836817)) (node (node (lf 118209782210711) (lf 3490115) (lf 118209782210711) (lf 118209782210711)) (node (lf 797232803100295312) (lf 139653681234026) (lf 797232803100295312) (lf 797232803100295312)) (lf 120410416439491) (lf 1071984270166999206)) (node (node (lf 10805813397) (lf 3252619) (lf 10805813397) (lf 10805813397)) (lf 136901614297257) (lf 6107586627) (lf 132507057873069)) (node (node (lf 88255274378863047984037892) (lf 2031751) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341879) (lf 12765561280206010400794) (lf 136904835801273)))) (node (node (node (node (lf 1597587) (lf 140203773386943) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 17046683665) (lf 56628540153895) (lf 56628540153895)) (lf 4228358193) (lf 14832853205)) (node (node (lf 15944596496403) (lf 3227943) (lf 15944596496403) (lf 15944596496403)) (node (lf 7315267629) (lf 116561655005256) (lf 7315267629) (lf 7315267629)) (lf 127007486173379) (lf 15369789635)) (node (node (lf 119309428007061) (lf 3490133) (lf 119309428007061) (lf 119309428007061)) (lf 12282388643) (lf 14832738501) (lf 128108474212521)) (node (node (lf 12819112095) (lf 11275378728) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 1761367) (lf 69826438291535))) (node (node (node (lf 1237127) (lf 3227907) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 100066832859176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624729795) (lf 52232909938719)) (node (node (lf 117110136283283) (lf 3227955) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (lf 114912455614601) (lf 130307766132963)) (node (node (lf 87421711769747) (lf 3375461) (lf 87421711769747) (lf 87421711769747)) (lf 103916265447573) (lf 14966989007) (lf 61030076801067)) (node (node (lf 725166411895472272) (lf 1966085) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504365) (lf 119311441764505) (lf 140203773452495))) (node (node (node (lf 385055) (lf 3162383) (lf 385055) (lf 385055)) (node (lf 128104447385737) (lf 117659824472116) (lf 128104447385737) (lf 128104447385737)) (lf 117111478853827) (lf 122610245099679)) (node (node (lf 47832447049751) (lf 3440955) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452267) (lf 16107995236) (lf 16040452267) (lf 16040452267)) (lf 58829174300739) (lf 56631493189671)) (node (node (lf 4093878299) (lf 3309933) (lf 4093878299) (lf 4093878299)) (lf 105015777091735) (lf 14027432137) (lf 1062978719843958954)) (node (node (lf 15235080355) (lf 14227767303) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 136903761928345) (lf 16175145137))) (node (node (node (lf 1712273) (lf 3522841) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 128655075131446) (lf 102815948431523) (lf 102815948431523)) (lf 56629748359235) (lf 14832771233)) (node (node (lf 7896026205551489900678) (lf 3342663) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466419) (lf 16913465468) (lf 1466419) (lf 1466419)) (lf 981897982156300482) (lf 1071983720075411622)) (node (node (lf 14832345237) (lf 3375485) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 46734814781461) (lf 139104127639757)) (node (node (lf 99517413499043) (lf 10201735192) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 122610245001371) (lf 208915598770268)))) (node (node (node (node (lf 172037) (lf 2089213) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 109961363914776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 175926021685280) (lf 121510733455565)) (node (node (lf 29139004497941) (lf 3457321) (lf 29139004497941) (lf 29139004497941)) (node (lf 90673421238059478307651620) (lf 16107765832) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8486430125394151096454) (lf 15504007331)) (node (node (lf 7969822186296669536392) (lf 3424599) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 6863008549520194945170) (lf 1695823) (lf 136904835670185)) (node (node (lf 12819095703) (lf 12482723845) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 1540278906820018198) (lf 140203907735787))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 117659019165736) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 69825364418591)) (node (node (lf 117110136348821) (lf 3424565) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 128657222615126) (lf 3154468903) (lf 3154468903)) (lf 128107668906181) (lf 125909316706469)) (node (node (lf 120407060603027) (lf 3506533) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571348) (lf 16040714443) (lf 13355938164155175485482)) (node (node (lf 3422855203) (lf 16912449541) (lf 3422855203) (lf 3422855203)) (lf 68723570860061) (lf 136903762043081) (lf 9372026984762365821102))) (node (node (node (lf 1433735) (lf 3293455) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 128654940913716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377182403) (lf 140202699579551)) (node (node (lf 100615582834835) (lf 3408193) (lf 100615582834835) (lf 100615582834835)) (node (lf 8781505959783715651750) (lf 128658296356966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175328513094859710530) (lf 1612349146650951718)) (node (node (lf 4093878293) (lf 3342703) (lf 4093878293) (lf 4093878293)) (lf 855785096552530070) (lf 8855378520966094717072) (lf 59930565189677)) (node (node (lf 29139809902627) (lf 15301640199) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429913260) (lf 52233044189211) (lf 811059))) (node (node (node (lf 3422724115) (lf 3293467) (lf 3422724115) (lf 3422724115)) (node (lf 129204361715875) (lf 139650191573046) (lf 129204361715875) (lf 129204361715875)) (lf 56630151012419) (lf 1859683)) (node (node (lf 13745439023113) (lf 3490121) (lf 13745439023113) (lf 13745439023113)) (lf 3557187603) (lf 5167996997) (lf 128108608659625)) (node (node (lf 2214846491) (lf 3473789) (lf 2214846491) (lf 2214846491)) (lf 1116994424628740248) (lf 1531270608053633044) (lf 139104396091597)) (node (node (lf 125905692598437) (lf 12215001142) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309487) (lf 999920078253801626) (lf 16980484285))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32f6591890e99771a0c3574cb98fbe0d2242dc85b00b532de37c86c8996b31fc1a54cb38d2a32c618787e6995f237c20f4cad802e052462f4b5b96b61cea655c4f516560e8c3014ca98ad231ba5eecbdd0651329e1dd87fa994b0ebc3fd4ca38d022cda650c983118a0ca264fc7c10ea1327605e8122993730143fd4c99980a202264bc6890db1325617c832898d311cc6344c93816e0d0a648c0e71839323e1be80bd0701323663a87e6975f07a45b7474b8e960eb2424c84907ce2eba645c78b101121064a3884113162022644c6fb0f81321e3ad86ac930b21244c28bfe990b124c38385bf0999320e2df87f09903085c36d4c7f9316232e4b888ca98fb262c63dc971128d31e60f4832911822dc263bc69b0ea1233e4918935119d31d600a80170d4931ce48e897b12c92cce2b0847d089e166c599857a98e307a41984c6f81a21672633cc67065531b63c587da98d715842bd4c698f161b62633c91b117531962b0857c98c708c437b4c6184621bca62fc4f90c0530de61b844f171d238e4c8841f108f211c4714c5d88fa316e3c686d8941f20ac5074b09961224ea62cc36b061a0cf262bc47d0db931563c686da98a711343564c51888611d42554c4f8ad620ba626c0d118970fa41a54c498eba1fe259bc2170db9231e2b28567164d21be463898710dd20ce4ba8832906b20d42248b3690b3216402d4c4785320a5614a841c988b03442cf4c4381a20d32620c2f9069530fe39f873b0a06137261ec78d181d2ea60518ba898770ec420f484b9096012241fc83f12f230c261cc561014615f261bc44f0d5930d641f8979163120c65c786ac905f20c44174c3388fa166a618c3c50ff530be051832a985b113c356893d0af5257602d879b10be24c44ae490192e624021f0c4330a1e11ba1efc3e100960f7a615c7fb12ee21244c28b1a9853023c0784c278456098a612c7a9045e1bba60bc49b182d308e28b8468984312644a786ed0b5e1ea43d380ef00d1253e00c84990dda1bcc3d482348ffb145c23746278d261b32312c6270c4917963fe89771092253c4b187390bca1f8a60fc4910dd930762db85aa983708841304c1984460d8247ec96111f9305e3d386ec982b1d6c3644c1388ca1652608c473041a1bd2607c3ef10153036232859098171a6c3764c09841a0d82603c7f7180b2e244bb4c038b861fc245ec83f117a2dca600cbe10d652ffe1f7880c97fb2dfc2cd491f92e2247a48dc98712352fee4a1893697f3080438886ca97ef1a245fac47d0db124ce34a87e68a4b080438886950ed61b2a291c5230a492186499883d80b620f44304bf387760e225f8cbe110112fbe3f2875297db05243014beb8862127a5f4c79710112f9e1b587f097cb05241d64be38ef60142450c84711412f865c4893697bf0b642094bdd97aa1fea5edc985109224dc3584bd9971e2dc25ebc4650d912f5658488be97a72c244894bd18d021b725e7c22b0ddd2f3624986ec979708ac5c84bc985b201a25e3c6390f2620425e2cbc311bd14962928808978725ec45e4bc18c8616a249cc97b127121d649a8874977f1e343704bbd88c2162a5ddc8c7130e237243cc97310f12ee638f8b8a976f068c20a4bb5901a14c44054bb3861e0e9a43dc97510f52ec62cd852f10112ebe4c2880c975b008c00f8ba89757119c0284ba98ac215fa5d3c30d06d60d7a44fc3b50ff5210e421889e974b194c27986029747116c2c54ba1917621244c28808973f12642d74b9d92f625e25cdc5b50fe12e5e3848b9697332c8c45d4b978b762e2a5cac6330b512e4e30b85fc918b211c4624b91861a0d9c1b04845908a245a5c7c57f127b24f44b08914971b245c461c935118524464bd891097170dd43f848c1968223025c4c9871309195632a85ae970f11ec36c4b858d021ac244bc96f112d2e0e1c388d39092234a5c0c021003e0cb25bdc49316f52dde5bb89ba91ff211447f4b7f923e25c44c54b7d89261bca47ac96f11e92dee2d985aa96f30c341b5836096ef20ac4db4b7589061a243c786d8914f256c4534b7385f60eec1944943930e250a5b8c44f0d612dbe34086ae96db16d42d44b6b85f226144c58849108222ec46e88cb0656107c07e834a96d31b3436585190efa01425b3c6cd0d9614642344b578a862d5a5b2c2830eb12d8e11287090de52d863ce875896bf1a0c3ae873896bb1a0c3ae8b190e722d6e4bb8b59930e253a5abc2dd00d12d56289860096a70e642fe4b518d321f9a5a7c0d701aa2c425a6c3490db62d2e466894992c225225a4c0950af92d1e0ee86ce968b0e9c0d185fc968705242fe4b41908624f259fc0d106952cf6227857a9677085c1a44b339666246a59cc69b0fcd2cde4198006966b20fc488857c966721244874b25800e07ac59246258c4a0142598c3d70eed2cbe3a987590566144c0284b2d8b8216aa42cc859109b012441a884c905f20bc0034b2b8d4213d43ab4b29814a2c9e0038b25809220bc4b9884a9647261c463477990ae25cc48447778ef21ddc0284b2189e62c7e32c85f8963b1f945814b1b87ea202a58cc3c50ff12c5e24985a6962b1224589c4ef08792c4610c821b161f001c02d883312ea2162586c85900b52c2e3fb8b09908225f2583c43508661d42582c0e70b552c0e11586f2960302dc2c84aff83e60d0257ec0bd0b21) (ReplayFast.packedGroup 6 0x24a64d18934924f26644984923932a24aa46dc9b312511ff64d7892680eb265c49140359342236a012c025006900a601487fc80d30b2c03a4045804a0112020c0250081010e01280428027004c0344011802201a2007c00f00d1006e4f5801a92d7277400d496993b2006a4b3c9cf003525964f8801a92c727bc00d496193e6006a4adc9e7003524d64ea801a9263272c00d492b938e006a494c9e50035249e4f0801a9247272400d48db93a6006a02fc05f0035017602e801a807700ec00d40398072006a01ac03500350186030801a806f00dc00d404991b6012202dc93100b5001e4988006920b24c4482487f926221fa428c95b10a120ee4ad883a9073256c41c485f92de217a41bc96f106d22464b7889090cb25bc432488392ea220a481c975120522964ba88a4910325cc44048a392e6228a44ac973112921a64b98868917325c445c48ab92e222aa477c97b12c922ce4bd88b291db25ec49448d592f6235245bc987116d22164c3888491cb261c493419191ca06420b2c8e502c9236647288d890ef239443b4887926a221a42ec93510b9215649a885491d724d449548e9926a248a217c961085d0a7e4b0829e8fc725b43f148e792d61f8a45cc9670fc522de4b187e2916b25a43f1442f91da10ba459c8e9085d22ae475842e910f23bc217488591ce10ba185c8b90615220e45a830a910322cc185485f916e0c2a14fc8ab053d0646443819090bb22140c841659106059242ac88102c9016e42f805a90a3217402d404990aa0122427c84f009120ee4288048800f20ec00348399072001a41bc837000d2d963518b6499b31a046834c21802630824a7c013129d2d3e0178b4e962300c45884c8d80763492641c091191930a60098cd8977f1a245df4c258076348a611c3171a512d8e34f8c2481b700bc06d4b618d362d82173c06d05cd06b603581ac8153007c05440ab803e02aa0f6c02103d907be01081ee81b300bc06c421f8062087a10ec031043912160198484890f00cc24344538046114a2a5c69f16c501be037854a814f007c0534beb8e26320a3fec2a31a9d01d603a8d8c8abf00ec5f5402b8056308a252c02b0ff9128e01b8c28894300ec252449d8076127224fc03b094111b601d84a285eb00ec24f40c1805611b2022c035008901de03b855e804f009c06040c3804e030a062c02701890bbe03a82ee85e701d417941b780ea0bd2039c073036d010601a8040808700d40214b5780762d5a078c03701e103ce01b80f281ef00dc07b40f5806e03d211dc039047508d601c823481f300dc07c4469805611a2063c027018d0bc603a82f0847300e411c423d807208f211bc039046d11be015846e88d700ac2354471805611c2105c0290415081e0148206841300a41044205805208126a8c0271aa134262878d0887c300ac1f04d8f8e2a1fc26c6c2a105e1362e02783e49b1313cc2fc4d8789e61d5a6c2c49b0ded360e1a48c7f10153606279869b0f5e1d426bfc03f099935f6279854692ab25844aa4d7b807e048a6bcc7470c0135de19488bf92e222fa6bac56917f935ce31a8aa892a325ec4a84d7184e60b7a6b7c4630da135b63b6876f00a135ae13d83a490af215c02d4d6989ce1d426b3c2a7050d359628b86ce9ac70f343fd4d6185920b1c1a44d5f82c20caa429c0491262214a6aec6350ad2166a6adcb9d1239356623985a6906720cc0034bef97de0e926abc2810749355604a832a9aa71f8463748f192ea23c26a8c08902d203126a7c1cd041535360ea81d30749352e3f286950d320a1c1d24d4981a228826a3c03f099d351660287f89a870ebc4bcc97b12f21fe26a0c2a3074934fe10c868d0db534f63c688088ef31de402d4d3b85060e9269cc4590d9134de24585a69a6b0ebc3fc4d3389e210f2698c569155134be23186c897c70eb41d2816b165d1e0e3be8be28f031e0402787829a5b08ac1ae4d2b86020fd41c44d2984620d92208c19f03462db2207c41100c6103a693c63f1019318634f8c6099c71f7c670880a8dbf1b7c4a3cce3128d349624e85350a861f6a691c40116ad3486026804f07b9347e0d184129a3b0d0419e81750185346e1da8a8c96cf2d9c01586cc985b1a046164d1986020fa41a4496592ca1f8a5a6c6891699345e0fa86ca99ff085c67f86d8979300e45e44d158ac62cf2689c2fb05f229a2688c5b50b1d342e0f48d0b175d343e0cf85ae9a1b1a043418ade90af25cc42b4d0b91820ca2684c43309f1341e36c8bfb0d5931ce3f18c730b3521b602d80d910ba256c4364d0585f60ca2681c57b1a0324f43584cff96960d2267ec2f9167d33ee3ae87f699f3181444f4b0b8d5a24ee585893a922725c4489857a99ef25c44894cf59616244a679c3150fcd33c64b8893a90e725c44394ce199c22632676c3ef19d933be3a7860299db0be46728c3099d716cc58b4ce98d121e346404ce78ce216a2672c97d11960d2a468c8e511a1338e4b8898b101533864a486d898bf005c0468c5e99bf1d3c1d64cdd8122052a66dc69319ad336600b849901e216ba66bc30d0fcd33563c5875299a7113c2c14cd183d20cb2667c47d199b166c36c8ccb92922482664c2250ddd331e01e8246998b1e2c4054cc38d261f9a660c6fb0ddd245e18987e69187245c461832a997f0fb440548cf81a231bc1f788cf0695)) (q (ReplayFast.packedGroup 6 0xe1c1c4880b176a077c04e81890586216c02d8837115237da4d0c3bb05f6329c3fc860f0c222e0c429884d12ae34143b489a11176234c5c483870712202c5da818905862c32682c2fb1bde22fc6f8832b013a34126f7c8d713163aea2efcab1141a26dc4f483bb05f6177c4be8977117e234c5c48b7306560edc1c3838910162ed40ef809500fa0624161885b00b620dc43088a9159a09c42f38dee8bbf2ac450689b70776329c71b86350bbe2b026e6c3bb05f627a44db8a0d07da20344c58989173a235465387f907f20e1c1c481590a1a214c4ab884f117e0eec17d89a116e60cac3b481df00fa1cd441b8dcd1be238ca75ec63d15853aee1c3873110153ae64bb88e50bd5236646c89829d6f15fc75ac84511cd3ace2598eb1886211aa430c6170b1d190643086409d5f2bc4756c82715e53aae21b853b09393a6e63d891f1d353aa65c6857e9d4f193c3258de69d4b2d0445a4ea3806600bc2cf4ea18d1223ba74fc0491219357e3498d5e9d3b13b403b4b178b722c5a74dc47d1d331b643ee859a9d2f0efc3fd4e49862e392274ac2bd058e0922749c5c11b9d3a4610b8d9c9d1f1a3410886da9d1b162c745c4331d13143c2354d658d2a359434a86cf0d961f143878b0708d139f62b1857a88eb11d473e4e4f8b6e163a71ac6210b1d388e72781ac8393072471145df85f618142ef8d110712025471a4e87917e0caa742c5d712e13a0e5ce88c89d031b2c367871308d139fe5ea8ca699c31e5c23d8ce117d139f62b5859a9cf72e745ca4e79923623e273bc6fb0fe139d60648dea9ce711cc738c5610b3539be3838bcc930f175c4c34e6d8b7e2c5a735c9f10c0139a62e58e1e9ccf14ec27c4e519ca217e2732c76b0d91398e4b687569cc302946324e5f86321f9a72ecaeb0d062b62668c09519a1396e18b8e598d461f9a72bc31716a139562f685010be1394e01e84aa9ca306743004e4f90a22232726c2330ded392e26887509c9308b41ae4e4782d202240134e4591aa237a1dcc2fb0771390e10b8ae09abf1bf45e643b98772357a720c50d109938fe133875287f30ef43fc8293070d0fde1fc83f7161925a63b389689b6f0c046db4e3d870e0e2c18481349c770c045ca49fb93f6003c0098011124d38e6602880c9c6f0bec1dd8ca70ff214345c18e3302b205841c48e35865622fc46b4e338c2620ec4964e31802201d2717c01112692e0e17d8b829c5316dc7144e2d96121fe2715c78d15c538a6073835f183a0d8c18b83190b1610c401c4e27812a3442712c5b50b9e288a711c73504e1388623286d09c3f11942c54d059a0a0edc70ec1df164d386e22f858a9c3321f409a4b83876e0a4c5c188ba9c2f170c6e74e158ace02742be4e13929222d25d8c63d1761384631e8bfd17d1111642b84451619383e05081089c1b113c2554e0b8e062f32222c84b088a20ca704c6931b6212645b34e0783a60a125cac8c913120d2c40680c9172938162b08ac69c070fa453f4e01862e0c644984dff81ce37f62e084930b5537ee118849b1bcd37e61c481250bf911162b284450af537de6f882709beb02742bf4df3889e1ad26f8c5651bdf1a3c45c4ded8d4609e43a94deb8ac216726f4c5611171379e009800f0071377e349876b1bbd379634a87750d9d378e01e84ae9bc31a4c6efc6f90d9537760f486b49bb714f46844dd98f3a1bb21dbc2fb076d15de19687dd0aee1ac2460c8c10659375e2b28567105d375631980c916d937366e688ef1ba715c441b4dd18b6e373e07385a89b9b1a3c6e5c56f11dd372610a8211161d371e1d8832a9b8b1b3436482b10409370e073835e876f0edc6e0c1e5065136fe480884a9b7b2dfc4044dbb908e26426dcc689199d36de1fa834a9b6b1a243c688ef131220226d9c543093936c634986fb0dd936be05d85949b5b117c21e4dab8d261b221d9c3f907ee216214fc7e506bd09a60f383b305ca09a414f413182622c9a6d4c2fb11dd369e6cf8132853f1d7c14f4da593b2368e47789889b4311442bd4d9f90f62c326cec3010691366e13a87548a6f14dc2a084cc9b33315421c85aa9b2f0fa41da841c9b2b0a0c5f14d9394ee1d745394d918f06014423386ce9b1b0b5c16d81da9a9f08bc37b4d29850635b43a94d259ada1d42691c0670a7a1d644b782849a0f1c0c3764c55807600dc2d54c21834203da5ddc54109412dbe3448c5493cb2794512c3ed101927be4f789f395de1d7456e49f1833a052a4f7caef13c22b724f5cd0d13cf1d7435649e597fe29a24f0c6830d592776574875d15ad27661fa880c93ab1a8c18887e693a71f143e68750939f1a843f349cb8d3a1bb2038c3110fce074419e404580e201124e4c14b0c01271e53989a1149d270e51280d114e1270635089bd8d46006a4dcc59102ee162a4dac0ed06bd26ce219845b1345267600a8313133926be5ea87f8935701340a549a7807600e437b49a38ea225bc3c4496d839a25b24d0c1e916e5267605b899986820cfc1578206932f13d427685f308d6162a4cac5cb130f1c1c3f8497b87d210724bac4f5087925ce2e589718e261fc24b7c751054e1d624b6c2a3040925ae5dd841c92d3079c5b749678d3a30824a7c69d129d006e4dc801a92cb26ac4b54963934e25a24b0c99d12cd256e4e08964926b26f44b1493193862582495c9b512b5) (q (ReplayFast.packedGroup 6 0x2c2e2278b0a9fef10d42354ff5927224727f9c4351f513fc647788c9167d3fbe2b48da31ef13fb604787e69fd7186c416420f8606083c354483990720c2a7f4c1230242021c07c4fe7887e30543fb4fe5817a163a7f1c4cd1dde133a7f0c77308ba1d442a1843c9fbf0c3c1868fdd876a29a2744cb071d113f6e5348a9519d22a327ecc3611ee20d7a7ebc17700563f5600b80c29c8b0fa4180897b1c8a0e1a7e9c2830ead3f2e1a0833d02ea3f2a7e8c30f067a3f3e1e783d100a13f36188869906820cf436586cd02ea14647e5c2b300a13f2618d831d12c13f1e20287b510313c3e3848b8a9d33250c48d8e990b3616843cb87dd0ad615b47874e999286246c74c4fc586ea0ddc02048eb91d6263a7e1c6990d9d3f062da858a9ba7146c0bc80509b4f15bc6e941878be217ac0c381591b4d3b7e67888bf1dbe1ac27dfc5b10b4d3ef63828fbb84521bba629c76518a527fe4ff8011001e004c4b04fb990162ed40c082bd16193ede01180210d693ed67b58303106d3ece02489590ed13ec605b80bf02993c0e78185fc93ef27dc0088013001e248a7d7c2f906913eb60ba802687b312fc015400980120f62753c0091d4d3b160048ec49dff002477f4bab80122eaa714c0091c5137ee0048dfa9bcf00246f34d9180123642694c0091a5136560048d9480bf002402f4d258012349202ec00900b900de004803680c300240304039801200e262ac00918a900ee004803a934f00244d34d99801236623c1c0090f052f8e0048be29adb00246b64d1d80123472312c0090c492da60048b6880a300240284b2f80122cba3bbc0090eed2cc60048b309f5705e40b683a89f5314642354fa78c6a20227d0c0091f413e9628784f69f470aac1784fa18b6a31527cfc16b02953e7615182849f370cfc1a18375040d3e6634d86f6964b11442248b248de31a6c3ce86f09f2f157438184c89f2b167c296859c9f27079c0f08b269f23028c5c74f8f81de0d7a73fce7f16e53e3634d87b11e25378e4858521807a14846f14f8b8ece0f1c3fc4f89833203ca754c705179d2e3e2278b8f1d513e1e1e081eb066106460678f86825f04bc1f581909f0f18dc6f54f858ce217f27c1c0ef06c93e0631e8be89efb15a47be4ea983d23aa43ef8b709eff1e344054c09819230227bec6350b39148e291806e9ef70fcc42c4f798c6a2032763c7091d8d3dde2fc85450ea106060c0818310193dd616782f09ee71f1440c4f7185b208da6a1c67f0db60e946a189449edf2e7446f42b9858a0ae27b6c1c503760ca215cc2b908393dae182856711dd12be2578521895614840374f6980f62c9a7b3c441164d3d960688dea9ec703441a74f61889215ea7afc6070ff53d762b186070af937061e08dc0852b0f0414a83289eb708a437a4f598b6e16427abc28107593d5629686d89ea70b7420a4f51878a0fbc17c898b132222fc465884706520d247a7c2411e953d3630386351c7230c27a5c3c508393d2614383aa9c3b079470e4f478c7a11e42cd4c3b87d230ea7a2c19501f13d0e38487f09e83112441b4f3f901a2ed432048c38146230c61c4f3d87de2e5279dc32b117e25f46184ea983d23aa279cc2350ded3cde3c988569e6b01f40994b9997320caa799c42909b93cc6468834c9d9f158c7674f2f96460d32796c5af0b660bd2795c65b0bf13b3e0518ece9e533ca420f815d02b63192794c16302be3192793c3b50ff13c9604e832a9e270a043a946a987de0d22005cb9d00161fda006c79d1c15002e48888ef0d5215ea004c00d0016002478989349e47375c44781ec9e431bb437987a904693c7e3428687105d3c761308265059a0bc2754c44f16e20cb43ee8ea89e37230c2c14f198b761fc278bc7e90cf926be4d7832a9e2b25f43fc4f138012002c0068f119056006a633c5610146319c6374f0f8dba033c6e44f0d8e3e1fc2785c0a51e1311442248b269e0f22dc4bb4f058d123332781c53d0c013c062d8858e997707ac65d4eff8eea1dcc0284efd86ee332e05e833e9087167c20ccccb0db9092610b80d108fa00f46228921124a210c43b88d10492041c20c834e9df711f401e8c451cf212b277cc48109062c3a1ecc3d907b6014277bc8d10fc53bd60a086009de7158405188c30afd3bc62ae84cc9ddf10c42504eed874e0a941d64d0b85f20f146854eeb832619f20e1c2bf038609ba774cbb307560b546b34ee784021b2a772c3c503d23b8275dc67f1d761ab2672c3ef05f2339458c4ee3879206ac2124ee199e222fc3578edf8fbe0ca24cbc8610c2e391c2fe89970c013b761b58b7906ba021c20080f29d4b3a943564edb8d0e0bf445c4b2583c62c926ecc69b1bb13b661e58ed78ece1fe276ac68705fa23ba769c36b06b93b26019884d1d913b462d8858a9d9f0eec3038b8d86562e342be4ecd8f6e2062765c19901e13b26296818f16193b1e115836f04c1026604c82ff06552eae2c7859102f22eaa762c011002600da761c63917d13b063ce86ee9d7f16ac2a0855e9d7710fc2c54eaf88ce32da71bc639101137de31a8aba9b9b158c2f64d05810e009a5c1c3b7148d07060e081ee876f3abc1db8af09343056471945df923e167a1dbcdcd13d226dc50683ed0bbe171c1db8ab08bbf28344db89e90bbe0ede1dd82fb134225f44bb88bf11a62e245b9832b076e) (ReplayFast.packedGroup 6 0x1bbc6d986f2a17742ec4bb514384fe00428a0c6f70dde1bf424e513f90060f5e1eb83d500a144f62698858a2770fbc5375139887e165289bc33d191e0d0a766c72f030d2d6e3418c490eba2d6a328c6511d9944d613b83a4a0b71e843d1800e9ba702c482d4a0f941e374a7e2ca0f1f893f2e5078fca9fa3283c7e84fcd941e3f32004ca0f00113a9e5078ea69d8b283c7624eff941e3bfa5d5ca0f175537ee5078dfa9b23283c6c84d29941e34a26caca0f1b2934965078d248023283c008400f941e003a009ca0f00251e0e5078782984b283c6124be3941e2f8a6b6ca0f1ad9259e50789668c4b283c3124b69941e2da2020ca0f0081010e507804296af283c5ab4051941e0142597ca0f165d1dde50787769663283c59851338e061e9c24886f4a263283c6f3800f0026004401d86f4a25f283c311861f00a105ce05e81730b1d049e427812710b540163419004a25b0db46e1512b8d2e1a6449a512985620d0a717ca0f002638ba893c833109a0bf46e051258a32146c2c95123941e080477386cd0a323f2a890c3ef15e9447e2d28c20a23b0fbc1a54fcf941e3f3a88dc2b305620d1288ccf6f1e4d445e50787770ea538c650780131c613f8650783610de63f8437751158c0619542fc911382da426a888c5a9082f021c0784245842e1a040f486b1126e250459188a1118a0d2412284170651443e3f286f31396443616d8234a217163c2c985c508d5442650786290c5a0142883c319002a2de41b580871331441663e9044a207187c30051018eae1d4416b8284a1ff1d443aa86a321fb0b5414250fb941e119470f86c90d9a26e428d82b100a143e629d843709ed43de00c84f1050d43d650784ed00a21874879c13b0bf943c638486ee96fb1c2c5be50ef81da0d92876c1f51b1943ae18e831b124d43a624e801701e5439e3dc8818a137066484d47d18fa219f2872c16f00e5438e0d190daa1c31be437750df8d0631243ae8cfb0f2a1abc6298163053220ec426892d161a18ec30950dd876a294286dc19b0bf943660a083aaa1af123c2d350d58f1a297a869c03f1fd143462e2855d0cf9433e44a888e9e6b17bc2f581891e6903ae075805ca19b25f467b8c6aa197067c0494835861220d21a8c3f506020d4206ec0dd00b943268568a50a18f32643fb4985930a1fda862c2a105dd430e0428132a18332fc6028f26a17f089413050bd8b76169a85dcb89197d33662278cd8a17308cc37750b7993233ea85ac1c704e142ce31f880d0316168a858c47d215f1e3466c50ad9e4e42ae6028a24a1531e3481e495d9712239440688090bd60b24295895ca14f20ac53049e78d06279a852c44f214711f466c50a18ac230b284fca510602293a84ec51109f128de78387f6938f271c51b509b811a052a84cca0f001e3b1284bc56503c62ca284ac27d0749424e113835ca12305d41f24b9997322cfa4adca0f0022004c007895aa11f132c266851508dd3fce3ad875113b93f860cf8b569fa70b6c6f34fb581de16a26f3ca0f1bcd138e35084e298cf0be46334e098df638224f5c72b13d532ee3af8cba936b0c644da47bd941e05a402847bb8f76019c3de4f938fbe3ed2585c68116153be60108f92964b0084592403380663be26b2c76b1ac937260188dc889c7138c7f04ecf85f63b3a76ec3151db938266af8e08936710d44d94eaf8ef63aba691c5451a45316e3448c5a9f7b1ea47de4d4f8d3e353a149c6a31fa5072614981c89b5b1a5c6d64e0785a6381a509c53b14251af635e8ff29f3b07347ce4ecb811a3b2a846c4cb0a6a133a845ca0f0022003c00988da983f307c8444f89811a3e22844ca0f001e004c00889a69793283c5e44de78022379a843c877123142161b88e84a1070fd46ce5081878a325283fc31b0fcd41f64888c6aa0f71d8c3b08858a0f3170c83bc3770fe141d63ef86a8a0e70c34073836906c141c600a8026a0df0c3468e9013002a3f62836c3bb135d419638a9064a0d702f4834c373068132861e28ca0930b26144bb506787761fe2832c5cf20c70de43f85061862a24ca798c1d504692536798894ca0bf0734103505d87a6200a82dc5cd0b1d416604a8344a0af0a0c3a95055878a3b9478a505384460d72212c01501890aee20f842505760b9a828c71f099d413e00a81cb1a390d3617c834ca09b1e6440582c520893b5e1de8ed6a097005c01350499936202a823c3f31019411634086daa0870c3476950418eba1a0c62486af075e077419e503f8396081a81ec3ef0d02085c4a386da942710dc17a4a0f941e284a74dce9b131540ee1e282f9065540e62b48635186526ce22f89b2a06f1f043a95035901a062c2ce5033879240c630887fa8897183c225857aa05f10fc2c0502d9ea22ffa815c3710fe140a62f587f709a21d6c3a84cc587ce3312813c0a3078a0be45cc9018a04b028c1985023819e18fc2ce4bb192362e245d8502183f60d0a7f3c98b131233dc5ce8fe70af5305621f8c14a03f181c0518c31203b2f4c7ae501b878e107280cc3ef167d405e27a85f896071bfc581501589a217e2444c8890359404e1a080871a39404621c82f4a01f10e4250500d86ca094c1af500b8352107a804cb9d113d401e0a483aaa00b1d74357500381da16ba800c6070fed3ffe2b08cce9ffb3dbc20f4ffb886a11ba7fcc1490c01)))) (q (q (ReplayFast.packedGroup 6 0x18c00c801508d601340a591c4a4231a8c90949c98fc600644e492110d321b1490a92210022051c0d185ff1a1213b414184690ea61bf438787c0a4430c6c16c921f84fa076a90ac405080e0042908c9c90fc600641f3843f07c2030414985f90346004420283ff2422485438f8719242e4876319921b9a1a2bd4905880d131633c4356921993ba2bca90ac1a30022101490a921790060e54300521587ce0a4c8f852118e061c1c578520b94822b4c56a8a731efe39ae63e8ce89393006400a89c90d7211bc1f0804d1cd617e24e4c7e32416272436287170e261c3c9088d09242600440d1921321b60042909c2dd05aa1d4a908c5f9034600445e482d503b60c443238af914922a441db8a629393006423783e1009a2722907c9371712203457c520d902a17fa905c01908d2013428789c9939248260d1819b0bfd272600a89c8a40f0194033841296a305a40a547e380ca1f8c0338b510825480e5c48f7e98af2b1c5738c5715492d465a887e300ce019400a86590bf23c0c272814b02d2480c902c4bf0b1d2fce17d8bf2a4070064901846a96a31f8c033806516a2480e34c840d062e1f9a900c11f024205bc06251ff8d121b6a8fecab10ac22b028fdcaaf0d122ab28f9cba9145947965428561150517ee00c80150bf6052c02684691feb12fc62ec4b30b4d2d463f1806700ca006400a846f07c201340a584130cb217fa3f1c31b16a21f8c18d8019087e47cc38c846b0a1e2c7c8f285f90ca618cc1498f03072a200c18d907f03ae1c04686871b0e32019c03283e7082a1fac1b0833d01923fd4406898b19e231ec8fc91f515462b145768c5d15c947d668691f4a3f32b5455d8ad3153247de23e8c5aa3eb1ac44f58a5f03d229127facaa515f62b1c573847d13de3fd42d051f39e060e548f9853d0fc6209457c863307ce20344c58cf1100610fc14989e795d62b644f38af6a3e71f8c78183951006209400c83e7087e17e427284f308d61c0c8f8caf923df2bac56c8ae315ee3dfc5f089eaa3db47ac4054e2b9c562baa8f5cad50f1a2b4a8f4c6450bf11f8e18d8b510c8a1f8a8f3c217228d478e1ba833ca15f277457a8ae115d22b5c56091dd215d1f8e18d87e31e060e540a083a1003217e4272846b00a21c7c8f191e583a21f9a122cadb15ca292c53e8a6505f209128f1c06705e60ad28f0cac11e0b2bd45708ae923ba1e3478251df95ea2b848a38ae8a3bb2b8423e8a9ea3b708ec0ed4d0d9a1a2b543448ad2a27f20345f086ac8fc719143f1913f10591f8e32c913f0fc547661f085f8a27f4764272913ea3b317fc1ca8802a3af1a7c3f347e38fc63aee34c907e8fc71f8c1ca8f028fc719642fc865908060c6c032801907ce1394279853307c211ac78185c510c20e843f3867d21ca1ef405e81d1034e0ad41708a6115e6277433f91ab16823aec53987e30845475628a8468a3a72c441a451d180a213b469250d99f9e43628e7c199011a03e28e6c47d0ac212a447f88e6a397048c6c7804497af1c3c5eb51c98b5616a42a09010a38f08543c8c7910db5461e0089186a12f2dc470a8583212e15ea8e2cf031a1218028e1c7a10f46426285fc1f3217d46be2e291ae8f5b1eb440c51c18fce0c44189803aa37f025409151bd8fca0d028ddc6930dfe46e60fa8b668b6f16dc7f251b783fa0d12098c6930dfe1bba095c12b026146d605e8f58a367197c32e8de6a363037c1c151af8d261bf487d4f838cbe19748d782331f061f9418b915f0ded3e0e11983651f0616946a751af8632003c11990eea35b00e41b251ab92fe2c628d4c3bb20ce469e46c8388a34b0c5c02e51a38b66435a8d0c5911372009a8cfc66723392c76385848d16394676332858aa33744242c7916d004d46660718362a32f13d43a8515f893200ea7c1cf8306ca43bc8af916b231e00da7c1c40b1f0546561e2841ea3130db4022811aa30b46148c451939fa61bca581c6931605464634f86f70f4e1ea4008518f89321bda8c6cb7b01da45aa8c5c4d10bd546260d1854505ba461e0078013126146162a281a305ba0042707c1ab1c1d460e3d387a921314606448884ea2ff13d4880517d861a0d9c696517b8932126c007803a82e305c403951798026003c0088964a2ef08cc6fd85aea2eb098c13082a905e145ce1868367212545c602884670b1545b6026816f22d945be1f1804d02e205e48b6c0770cf945ae34f869d006d347668e80c30096081a8b4c6ef0466307a8b3c6670b1d459629a849c991b0bbc64651638b924586884858ea2bf1edc3dc9098a2bb080c7e586cea2b7123c2d650f58c9243d28acc7a322af0bac3ed515583aa073c12f4f378f2a3cda6dcc78d1b71454e05c833ea2a308ac1b0514f8c0e17ba8a6c7d70f9a0ad28a5cd111f8205d428c8050955717f42fc814109da01423f1c2f9078a238445f832b012a237c5ce8847186218143f1857515b22aac867c5c70b1d39061e282b9083a0ca414a8241043e433c0f7416187de1b543458160852f0f14470897d13163d2c20f8b1918620a5c7dc815d1c8145261b8836f00813da62da85a69ad70f546b543bf8e3e172c1b787f082c30f1417c880b131626244c888bf11962e744238349069630c458c829506563db40b0850d1ed10ef61c7838b060e0c241df83bd164d451e3c6884116dd451671f83869b67) (ReplayFast.packedGroup 6 0x36262fe839f1265322620188130d72484c12a87e31f42068c93b8c890e26116449a4c899f42068c12a840310261ae49098f050fc644fc6c48545002632244d54fa18806204c12a87e3202e2d0c2fc913f0e1e006a782c8130d7209542018f05102e1d4c1ce89329e0b0954203840310261ae490986c50fc6405c5a185f900c213b47408e2e902b3f3c1a14813902a3c148718255240a204c93b84030fc63e8422b923900c238ba7d0d0e324ee18cc1f38e8b1b1218043c58545230a0e840098757125226ac33f869b211620444c58c7b17ea3e848bc4815902a4812409d2050c663c1412a84030fc60f9c21f82dd080a0b541ff92131f1a204c6c487e5029213b474583ab097e3f3c2c780b500a20f5491d87190e3e091457a880d247f29e45238f5114c148ee416871d048a2be45318a49205a29ea902d0e304aa100c3f19017168617e402f806124763a2a782c25508061f8c1f092091ff217e44098d89102e151400980c100c224d4744c7190e0e1f026c4c75507421802409c2dd160e017a12ac25521c6100c35c92131026104a4d5c00f1269204e871840304aa1ae43f18815242617f44d5814b009643f43a98813082532263868c8893573624007425584aa438c20987e3080626ac87188151ba717e42fe8e8b245e481212ac7e3080626ac87182dd05aa0b3c9098f05160e3a243f284ed00be12fc6e9858f245e02dc2fe8633102a095438f8209104e48fa12ac58f016e025412a8803075e43fe5488af914c6289417d8e87131509562078087016e0b3c16a82d906c248fc12a838293570f849048f05135617e469185451ff6013c87f49ab87c226ac3004f0585ba366c87f4b1f98fa3dfa201c7e308061b1458f8f0524e6495c93a84149e0b019c16a82cf1a123fe4300805f072a050422e8f04a4ef003c29e8ff8a4eb1ae467952738c8e49c65a192550bf139067b68e4099270c4c649526f8e620e1a936caed14fa2b946748a4aa4d729845c18a8ea4d30bec8d452678b5e169c2e18eca9b7315846dc4fdb95163f6c51c52658f7e422289fc50f086611a258fd25708061ae489f840f0826019c6848b1f100618040b58e5f029549765488a6305f60e2258fd257227e104c3f1840f08061ae458f845f1cbe017a91fc0b7016a0f7c782c2b500a12c7e91f8633227e103c20186c507ce10fc58f870d0df61c54389864324ba3c12931ca9315f62e0c5324f0595622bd493085611e0949865428b8314ad49761b59251012a4974558525f958247742d1525d95ea20344c58cf723fa15fa58fd13f247e100c32186b924ae104c16e82d900ce2c7c37b83e724b61c3c416523fa4ae44fc91f8412a4b72be45758aa115862b8c92ccf7f08fa31f462d513f902a44fa92bc0651a124822919cab315222bac5618ae314c60bec2b08da38d12368c7bf513f88061ae43f189e78fce17f42fc809124a9100e4f387e3238a052492a85f9072a200c1cf90e3080644fc9198414a27f191c2fc44038c660f9c21f83ff080619148c3801312b624ac89f87fca4ab34242198060a4a7457c2d55251861a0d02927c5b1248d49364c58cf118f61ab48fc5249a49217fa86ad0d514b942c656c8aeb15ee2a845618ae30eba42c2925caed14fa29945628ae514621e3467e8c7f10214926917858ea27f1a0c3ae913e93e72b7457d8ac7154a27cc8518ae6a48f16a42d3909901da125401d4b1f8966486a4f3c9e721c62c7c209923f0cce49068e2922f10c148fe03392379a1217e290dc4310939485e04680f2a41b2bb43c68ae4963f205458f51d986e60cfa58fc9e7238a066c91785f90a1e10cc902846a93cf48341f09217246e48341f092090fc60f9c58f89e7247e4764920921b248b19140094f398e123ce290dc633087e486c0605243801e006a920c9e7062a483c06087070d4a33ca91fc7e3241a48dc4f383e10e32030421a8601247b0e7c3f349e7963e0f9c21f91d90c66279a58fc3e124122c7c009800f018248ee71792398e32006a91bd20d07c21f8c3008149073e48ce907805ea457232c6208a7aa41f10d43f349e7a41e279a906c3e1241248ac20983e124122c7c90689ab8026003c4d5846ea4570f84300922b00c648849198707190648d67cf8802a46748ac918c82915e148ae1f086010bf248c4915521b8e0e1c7c90d522f81122d42915c3e10c0217e440a80632442130c25f863305b20f9c21f840f105a1c1c38f8d0d15ea190c1a3880d13122e74579922d24560ebc7ef836b16f2441c19f80f3021648ba918c063244210fc381871907ce20548f8522f811a03cc5a88122a45b27743fc522593de2bea910c0c108e2005c4d55211897a14542384d0b809a013c1f149c9896610c406047e38fc6438c00889c92442484468552218d321b149104d0b93921f8c8718011080a47141ca88031a1217e4319831b07fe0f9c21f922523ae489c6868d0b0e362bcc915c9dd15ea20344c5898919e22e7435687f9078a296a685c2451a162034905898b19e247d2685cadd14ce29fc5268ae713e6342a914c1f70569489e3f58070a44b27248e2839510061f8c8718011080a0f9c21f91f11392488e18d91d6a42b2b6457c8aeb101a2f8480249c98fc62724871801105aa0b7490a86990ea6488c68486670bf1485690889c900c6485425f9223802a163c5a891c4a42b)) (q (ReplayFast.packedGroup 6 0xb7a4e3caf708de0f8402685f90c021d44319812519ba426c33f86a30b564a8457c909f13ca262c4c488b9138e47927a4c3d918ee12fc12a92ab08c2163c7a487c5253b19249524f4987b231dc25f8f4904aa4aac2c792ad09e6118495b92b1256a0f7c351874f253a08248a68050a56f1e8c82d8e2ea56b1d4c8a192b304ea4a9a959c051050a02d402f52b1817e02dc0288ded12694abe2d587e701da1a8c01b52ad8bf234843004c779d161c9c3ce8c76a55711bc1f0804d009e17e4300819d13e2337484d905b0eaa381c1b252a984aa3dca953c00f1c5d4a962fe8dd30f7a0224951cded00b94a8623783e1009e342c3008207245e0d0a94fc04d08de163c05a8934a53b0134237858f017602fc05a8383190549ce5628ae518662a8a84fcd13213d320e1af835d006e08b484c49f387ea29b21ecc9f3080649041ec84bf1c6a11bc1f08601009a27c43818c829c6b471471a8d21833a48ba1ecc9f30806490431983d904aa3a2c2358601009a200c09289f121360ebc6908089012249cc57c89e5131223545488d2b14f549ce762872706ce49ec12683629d8b1f9c372836493e70f6493989f30e062fc621f8af90c662b645758af715c627ac3c68bf093e70f64939929704aa10fc235804d009e27cc3198af917c32a4456c8aeb15ee29ec3ae89d917c227824f9c6430c8a3424324843f1d8a1c9c30089f10f560054175822705120b7c3c58efb13e53b16300909b19ba1eac11983649bcf003c7628de706c94a6e1fa8a7a9e8b048c4ce8f45023d489656e8aef15f648945848cfaa5332a4c5728aed14fa1e3458d4d9394e629dc6c989e0a4e74a5c920c5f9230a0f824e3c8d51786271c1da8d2a95130fb4544523d87da2a2a902ce8b08d6145c2fc4efb95220fb48f8481d87da2a321ecc81d07b1100e31084a487b3100c25f871d04aa0f623d5c00f02950f661ec8f730cb619643d58af7087e3bec920860507221f9c4be8cf1240a47d456c5205922e0c4449a51858bf2374c0328d088f571a940ec801103ae1eac3eb82de9e930c5c18c89349df7129423783e11e56180468dc04d2309100e12a83d91d1611ac060804d0a2e440c795918487b31c0c3d28e8b08d6030440c804d009e440c3eb865b0cb2052c66e8015001e0a2416f86e50fcd0e4690287fb19f6346a12ac2550a2e0f6494c8433086a49cc6c484030d8a0e423f1cae1153e291c5608a7923fa3bec516462595c21e34574440384aa185c1ec929924e6362421a84330806095428b843f08e21c6438f8707003248f4312860507ce33cc7a487e2991319142a347e395ea486464487e3128a49b27a4ccf307aa105494792390fcd18961f3862500a205040bc86031e92487294cc2550a2e100c94983d925321ae43f3831d0636006a94cc255252f145c30b846ea52b34344be8cf10d5a2b5a91cc30f24714a4e386871908d50e4630e80510fce0e7c1c88603248a4a3e16a82cf056948f6947923c9e930ffc18a8f48a4e710d4219875724262c1c1d08603034649ca201c3d90806095421a84330cca48f2948c6ad168225fc5798cfb15d14a3e2028659002548f691e8602a51b09ec3ab528b8a8e004a943c7110e3a11aa942c4151b13068c6c4527d8fce0c7418d8c54a4af3b2c2d65239863608227f5c7e50d4648e2201c2550c2e100a7d0cac514ca29f467e8a30902b0c3c40a440384aa1294015870f08063faa748d21304f61d4c3ab84f30f81361e1d086029a47067c84c4817973a204e6188a6088070954252802b0e1e1c5c36286b907b2101417985170c3a01443f3839d07220ad21ecc2550a2e204c35c86c51d22484c1ec8403102e3a042c4912f081e1c54386921324ae335c3f38d871c023e8418c8035170627ea201c0190806348c0d18012902f095430b825507b2204c015870f1fd517ce9308ac6881b17cc3a885450f810f6674888130d721b1412a8517081a100c1ec86171d0110362f988170ea10f6674888130d720954302843f0806185c30d802b07b2130c38b9213250e4a14206819f032e0df4090927d15ed4a265488ca714c51036909840ca50b484c942528799ae4a0c206528588161f9c7d083191c5d4a0e3f389d506260172201c01709ea100a62ec02b07b23172748ce910cca0952940c61d00a149fe55a8561158947b6188831318a93a4612a91ed1d2149f65488a6307762acc5488a2f14c6028c17d8f1a9d23095430b8e90a4f70d9c9284e9190261b1435c82550a2e00ac74086fd0e2e1c3c7488feaa4f3076c02f4f0595062adc5c18a549d23186c28b8e810a2e187402886051e0a3624579840d07ce0b5416782b5075e1fec748897c9e0b1024782527586d24942782cf051f421f9a939c5450025495e72d923a9b0f09e400886a31b0d48ee0cf819b00ba0c6404948d98776329c46c8386a473024c02e5205913e2a22748c8cb152229245718e9114f5204e12a8617102547b600b843308054616641814a9f430c5c18c80608fc748643f14f059b12342400784029b1301940cd8d090c05204e12a86651025322668687f712fa25dc6788b89244a1ab48f6481387c2095425280170807100c30147e3973a1fdc579440382da066c0a542558fc6100c12a88130d72484c644845f21c63e846c4927700c226ac38686fb0f823c127d0cd89102e3c163a9839d0fcd) (q (ReplayFast.packedGroup 6 0x171c43080b70a664a5c23092e1146a469479589d523d10f661ec80090a66030438f8719193d33764be897719e231ec5c48d9316363f6a1ecc0090a660304383871f0e3212fc237804f009a0f8490884a525c209546858cdd07b207441034cdd894a0f84237804f009a342c0db83d9040e07340e580150eae4b3495887bb0c8a0b7c961453399ba185c29980090e2a1c3464fd2e10bf528d695691c51a12019491747ef9706297451a92d9149d14ce66e80090df61c3435c92e10a66279c36291c51ca24ab497692410b1e1fbc1a249e7a5963ddc64f453380121ae4362870d19ba4bac68480650a7a14cc4f392ef0b0e1fbc1a052ef8b1e3f9405f80730cf94bb635c87e6a5d7245c974c9d500350f661ec92ad06854b9e0e787e6a5cb2c2435652e3861a0dac92887e703a22662970c8230011337600486c50d723a040268713005644fc1ec87e698bb0d0c19e837701850f663008e5119b90026004861b00120f6462e870f0c2e00aa96fcb7f186542ae855889ea5bb169c2398c5aa5b72a4485dd0bb113d317662e882ca5b3085c68c529b8ff60ed46188a50a4930ed41e28a5098bb002421f86170c8e317430b8ab315862bdc54890cd8c0a3816866889e98af038c84c496b913e2a3a142c6430bf100261ec800901231be4578400987b2024414280090e222bc2394c78b197d0026401800910521ca2004c71708c61c3c00485fba4d62bd2142c09107b20a1494d896b0e1e1be42fd8c572492381294cd26d18fa4a6296acb89197e3f6a702ce0515f133fe0688db698af17ec1ec896b0e221be43878285012233fc62b4e1395222bac5248ae314f61e346748c7d163533fe89f8469009a190c2ff909b0b5e11cc57c8a9115d629245718a7b0f1a1a241fa830119fd315e14283d912d61be438880910bf61c3c62b8a9115d629245718ab314f62b0c1808ce90d1215847094c57952a2bbc5738a4d14fe1eac18082170d12315c45a45fb87b20a1494d92d504aa25ac38786f90e2249243218469009a44fc2fd85ff213633742d7836505ea019c11b410d86ba04341b252d78b923f926dccaa1156636e456152d587b225ac38780910df20a14959d2b315f14b262a082f4a493190c2d892491a1214ec2d349e78622279a960cb8314c14ade0468036a5370a1494d4e039c062a52959ca9107da496a62bc94918ad4a6e0328d091ca126ae0d089aa9c0b2a4494d925a935706642ff47ab9c0a2ada142c3d90d724b044b586c525923ddc95b875323620a142fe86670b1e4acc4d54285850a364413a87aaa5a704fc2fe52c987b24b04233896b258f19242fe87c5138d4b061ec896b0e1e1ae489f89d2a57702ec8b14f7789e63dda954d143164149e6186836706790ee61dc8e32a48305ac66e5237a2c60e028f4c05f257d380670087e6a34b3cac32492bb0bf938067008317063200d45c189269e5713cc8f44b218ea63f4c93c87c092d720b4048c81f01211eb6451838c8cb7010c1bf825a8cab2af46378a28871b0e341c482c104e10246048865b0bfa04ec795850f00a209541ec8b21246e271c3a6819903261eb403286c50d721f9c94182f7234a490423282f500ee195433e83df0b920ad41708af715222b0c53d8a2f076a0fa44b58b3ea48344fc25f84bd0cf948de32d8065246d2c8632d92a881230f6435c82550c8e20949518b210bfa1f9c0489240a547191c95152b5878a2982920d2c1257d449e8938b0ca303252459b50ff94d630cc53a5089955a2a9c6198a96850b012c09f805f05093bae8c081ec9d8b0fa453c4e3587d229b26a7c30114f5100e18088ee87bb42246a789a687b34b2420183d91ca23a2c25f84bd0c923bac2fe43d9a592100c1ee92c707b2200c6e983af0cce18cc4308095255a13b400490fe87b30f7496392c908060f6412a846f01820f8495a804d097e130c2fc8601255a1c8c66e909b0c6619143218de70cda046c5488af915862acc53d8a2f0ac2233e18088ce9a37021c01b43dda592100c12a92410c8a342430092ad1c6a11bc1ee8d1a9c6b199c71a43dd88de0304026804f097e130c3858cdd0296426c00a88031d8a19b41ee811b25a30e044cc52cf98ce28ba966c64925614ace96584ed23621d4c13a92b2a5971d4416b8756a5930f6441692c7a52e191c90285f90bfa12fc25e83e10cfa064c6e949d994f2276454752c58442076a961c00f257d4b063da91b100bd4afe008801aa57b2b1455a8a65175228c295dc0630f82271a952c5f909e6163c6e992a500c61f0295cc14500b9469618c91a4a56b1a6c6c084a508de0f8402787571ca2450c88052b18bfe19f40c9814a9bcf379c113835d06ca0db490b52a390324a8c2fc52ab83fa0cf28c2c5611d4934868c291c51a42163a951c53f1a114a86152834287b320a41ec529f87de29a294ec5ab010e31528d8c6a322cf450c3a943d9a52e0f64943871d0a1e030490292ad22cd3d2672884ed138e323e32485fc938f04ec0a292a300a112ce1b2835d236200da1ecc3d918ee130c25f8f490966271c72883e10e92163c64786490bfa05a4044909b032604849418026938f12cc1ec8c77097e271c230929d0b1d271e1f08e5089670f6425987a320b61e8471744b387b231dc38188251e9212cc25f8255138e11842c792ad09e64ad4351874f253e4a9c11c805105d2) (ReplayFast.packedGroup 6 0x1bec7bb839712651c863cf825900121c3438c8e8b0e411e7e12c800904aa34ec3cf8927168617e4555805f00c209ec5f788230f823a2437d8e8a937b0e8c3ab49278f3e09540048d3b16421c8a3cfc255001234ec12c88031042096438680090e323a2c7fc87fd0e3601d438088db087e0f6449381e9170a24dc5c4806100be00dc01c92050c663944949804f009a09543cf87e506ca38c2391cff900351c86300839b0f8a1d5212cc9bd04aa002412c87210e46322e14985f70ca11c8e3918d810e9b1f942fb8cde8e471c8c2fb87c7075a0a043a689351e9249da4dec2590012095469d89bc8f3f1e7c8e88c8b230d34ee18d8d3a937b1c84004825513790e5e18e839718ef017c81b4b218bee4c041d349bd9b0217dc1d387c7863a24d2391c60107361d5a328c31b0ca11c8612c8c77001209545a185f90bfa2aac28784f3028e09ec39092870e460e9418d91e88e4709ec0a38b4316a60abc39189bd16411c8e0a38fc725851c86390825900122aac13d85fd028e17e42798c7704aa1c8c81683a517de48e43e382b4a05b2d0c5a982af126a1a8c6ca8d8d00211c8612c8009155609ec5a182550e420e9418d89348e432d4c499425984b220a439049ef84420b7a390c0090e42376c728902d06360954987825913de4a1c02783d900121c846ed93070c0147d656e8aef25d62bea4f7d30907b200243908ddb1ca231dc816831b04aa27bc1d28d4d12da076432290e693df10fc1d7930a8e43096463b92a3001240b418d930907b2095421f92050bf217f498284bf097a1c741f08147028209dc1d283af07aa2be433e807313de1c826f3cae523ea2b4a4f7c7e70b1e075c0864721935609149758aea84b331dc98492a3001240b412a92fd1bb639444f78803001209541ec8c77261240b495192fd1bb618040a087211ca227bc1ea805108c20e6c1d784c3097e1eec391831b002a031431986450c8600446f38221239e0b7c12c920100e64b3a4f7c633063610fc57989ef245a0ebc987c3a504fa191400849ef92fa25dc6788b8913de4c363128808a5fb0c6c97e9304a547095495152cfa39e298408d8ab314f64b3c561530b95d62bdc9758ad8a52b4a54916530980121ae483f902ca60f05041f253058bf217f4287814100a14bd61f78a76a05b00249388ddb1b033fe449a4c778012095497a8d811f1a40b463b930506360a0c0088147075931de381870518ed4c1697a80090d36006c981c31d0fcd40b697a8009205a0c6c499502da5ea002437c93029c6318cc93b89fb230e27fc4ad902d1c614c0e4999301863a006a97ac00925ea4c043818e8b1ff2488c49a5301801247140a4922300354bfe2a085450ded4bf613b83a507aa20b297dc31b25f31a7c873822f00214bd600482550d721be48e2814925464bd297bc27703b54bd63f392f386364b32526cae7149a2a945638a7f049228ca978caf715b2298c57583c525d54b3602f806100ba49926a0cbf71a81482e1f78a749a832a6c61e8a6a94e7254439d465185060eb21ecc00904aa0c3c1ec86510a2e16248978fcf1a8220524d5ca7307de482a328c00907b2194418785c710c202dc4d5870123ae006a4d5c3d90ca2171c43080b7017e09544118009256210fc4d58e8b050a3c4482e8293105642bc57949ab861e118438c89aa8ca30f6432884bf0012161c966866724094b3636289c988ce205243bca4915ee2a8456c8ac315d629ec517803d0d061d7406886ad020a21dc4a0465187b2163c05b800904aa194497889348ca3163c95880b71fca27243288e8b0e4e010c9028e510c8a24d4908c30f03e6004413e822105d60e9419b825a8ca3163c05b80bf061e11847e780510ca20e924e4d2b1016e02fc187872108c226ae7e78051074a09dc00d43d980120c3c12a83d90a2e12940158fcf0d8a1c4c1d28bb3068605243de865184ee24d208bc343022e0cf21ecc00904aa0f64966846f018248444e4804f0ca21c6438f87071ff241741878823243e006c1498d0d0f763224961827d074a0ebc57a81b70c4a2b8416f820d0db62bcc4a28b9d2459194696680c113561c0c004905d04aa0f64328870310594bc618791d6a5d727ac5848c4893574b34237804f00124174060825507b23fe4187843f050a487c578871d104a4bac97a92f30d4a17e40eb8af90c8a4bc4641836506d226aa97acd0d061e077410381cd074a0ebc56c8af90d6224dc5a08b8912fe17e4319880915d61e346248ae4a5e710fc004825507b241747fc92cd15e24bac412921f1ff20c3c57c85f90c8a24d400890e7045a4bc2854caad147a2abc8548a6ca5e347bc977c3ef14f54bae1498934a5c3448453c521f828e19242ff50e7a43e0042328cff90c8e19442ff90e7028e4afa966c00925630c3c97652a594f60fbc92d479f8f3e474294bc29300c246963a892cb0f810f66187850f07c23f3c36283a5176620540a487bd04f609dc92a40098012209c1ec49ab935603ca3f7d2ad0b1d0f6600483d90a664a5c2e388610fde1c1c64f4e0184660d723f7c009105600241ec85c710c214cc94b87ef193f3a2c95647ef8a6600241ec85c710c24a5c51a92e10a66002438f8c9f15ea0f6423085c710c24a5c12a92a5234a3cac31992c31c0227944c588cb0fde2a3a700c7eb1c0239243f28fdb9a363f6264fc00907b2))))) (q (q (q (ReplayFast.packedGroup 6 0x19de0048517051214cc7fd83e108de249c30e805108e23acc12a8cf315e2006438e82390f8a1f62299c0090c3619dc41185328a8f206411b45338012145c49382890d8a151c29984330cee322c38a8019002e1ae4302860302da426c0a5805100ca018c8d2823705160bcc15a83df16f22bd494c896b0c4a25f44bb8c7b25a919de004861b0ced1f561f68e028cef151c299843108660a2449380090c0a19dc88a843f15ee2acc5488e0515851c063fd8af68cef2bc42a385330866249c004828908b210c43628d650c064acc0b6909b0ce216b22a3c547104630f22a3c7d50d8a1ae414489270012145c12a8c3d0e2a1c4c740913f002e10c4679860302da051c028928d0a92186c2a3466f8f5629322a3c16d00a242f48e785468a933f3c1878c5c8a8f1eec00c8239002e181406285490a8e004c13982df05c22bcc53088131306211c1e287008a9301142a4866f0cee046c3f14c3d95e21f5649382550e1a3dcc3628289124e002428b870f227e11a4218860302da051c02892b1187a0f543ea87c51b02453261ec2890012145c387913f124e11a4301816d0d720144946843100321c44302825519e608e43ec878b1eee2bec9368c7d18793dde7d68f77186229727d6c97717122be4977880a9eef3ddc7cfc945173a30c45314f7795f229245758ce914f53d2651e821714d935c66188a5e8fb3180c0a387d91e9235c40094f498aaa32223ecc7d905d24a2a744c1fd068112fe40a830f054612fa718c68117e930f65728aed187a29f26c0c2732515348601d80370b5906de30181b71dda0c7492a4cdf8df61c1c2384c8b8e1a1c642384be1854a1d5a535ca4715c229e410b91de93e32a0451d8a9b25b229aa3cfc2d70f3d20661698818924f1994004439794c62bdc54883bb26150a2630b8008836f0c6c13b83ac8013002400b8433086a0a240db85f88513200c3008e510fce0e647cf41b7872e208c6458be1001210cc21a8245072e09546908ddd086610fc0db82890e3e1c1c31992ad19be249c98692e31b010a2603192210c0106de6ee84330032005c38a86fb0c661eec30089f100960a240db82df041a477a690c45f0b8e34826f3c5450f7d37763228649002536e65588ac114f2319c5164c8b801210cc21a824504aa0e5c411864317c218cc21f8c8b0e3e1c5438492191a1a2bd4926930c991710cc72886450026208c30081410c6610d421f8c8b0c6633cc3f3830f1b02364e1fe8af49b0348644c58cf115ae2fc65f889e114bd337e970921c991710d400c86fb08ba33cc3dd8af5047201441fe827305be0aac57983a5061e48fa621c2d1059a1bda5f8c9e11bba29125f0c82b072f002421983970bf120863ea867c872f00242198017072e20843008e5124692d665758db915c52c865598561158520863238820948329b46218a20904320b421f8009072e10cc7288435048a20842188bf115f218cc32280130f5239345f04927952a2bec1da91f4904320b422c84330df20a149594397872e002421a84330c022084401487787de293a1cbc647072d20861cc87e690330b3415a4397872e2bc225fcfcf07490ff6970880c872f00242198435048a39443008397086618041cc920e872f0e5c38287030df21f5c3e28141086a10c400c825507fa0c3c1d284bf009e0a1c3cfc2d30ded12fe21a843f00a211c41518273002633cc40a8653012a02f443b43fd8c6610d425f84fd08b62be467989bb13da28445318af715d62b645508ab3149229ec0f482f90d06401490a8c79126e0ff41e583cd1712212c79b8808897f00641048051097e0ad21cbc141087e0e5c1d7839925da4c2a1ecc22705bd0e5e12a839715f20c3c1d2826707b2343421f8af715d62b8c56c89eb0eba1e3449b8b590e750e5e1ec843f072e1c7457c864321611c6e86a878d078a2b9232cc56118650e5e1ec80190e4e082422a8396897f09cc92243d98d8a11741cbc64500a2004c139914c84b331ec5fa42459ca23ddc96580128013096400483d904aa10fc1cb871b075e19645a185f90bfa49c49828b530a1e34241cd91d707aa0abc94980670f3e48141f09219097e1c7c2c787491f5a075c086929504891e7e35c87150e91196612c88270cb11c06970841c8cb3002438d83971bb618041cd8399028239447fc825907b2095438091d70f3e196400892ed0fce075c41088191b1611ba40ccd0d24320ebc21f8819097e1c7c230858f00a23eb4155810d05be09143c5922d12fa33c463d86ad1bce364c6408a409033362c235479f8012096438d83971bb618041cc83af0e02475c319843f0f3e4bb48fa8625101226245ce922d15e51e7e1cb800907b2096438d8ddb0c0205046c592928e9333cc8ed47019bb63fe43cf8ddb0c661c043a4471b872e096400482550e3649c4982831b22691c6e6ed8ff91ca21c6c32c879f06364254008479f9042006a390cb4123551c6e390871b0e93376c39147219bb618cc380871b86360e940ec87e68e031c0438d870d1ff21a94495893111b601d467991e712c10e5e12c800904aa1e7c1cb8b430bf217f45558b53028e0abc39088190e921f9a390c50f252613cc00487210d464be495447218a1e4a4c00d43978e421e7c12c882304aa00246458723124e09540048c8b04b214f43a68e8b0e0e0e5c3f3492784aa002464582590d72) (ReplayFast.packedGroup 6 0x232c8fa92d914f63484561863f0ac22c3445b890306120c1c2708833006611244554e2f9f9e0c3c91c8b43202e17e449a84f30d460a0c64b83ab028e38ba91ccbed04f62cac74083ab126a17d41495235a25e2aaa914c279245148966b2805096a30c3c7e79214884701ac0368422938f17f480b91db0b26271c5a845598ab2488274bc6111d2d48561d383a502824852910c76d0012483a8e1d1f5109934862dc8bc101de470c3e68d2092eb1a844ba4d218b4e16a4247848b01da46c46904215842a1e64822521d8a1a1ab290ac27b00a1483e3b684ed2407186428e501b89da1472172c2e5203540c61e69030987b171461e4c87887e321c12a505f8546417a7bdd0331ef547d622887650d5936fe2948f32962b20244c48951173a262c67890b7200a27ac6248b5f0a120a640b185271b7e3cca441c939173a41023afc903114a1d7a0b3c19302ce01ca3afc8830006137439c873f0ebe070a263c951173a33ec58a8b5e82232e4c2ae85c50c2e20843e6819302ce002403984c7022216328f4c0ed091600ea8f3cae116de2ba28aec04f22b9477e57990c1151d476e05b859287230e4457851d197221a5c68d4e139c262a3a8d5c95513190e464148390a29b1a5427a8d81202e44d6301816d1dfd0e461c88af0a257173457e511581be00da86ac30d0d9e0d0434b86991fb51b0e36187731f9542c60648db6a12b1a2c36c4e13963629e225cc5af097216a25a3c75b03190e4657c8e130ed61a541c89015168e1b3c10181fb220213d448b8934a0f71a5466b4d65817e35925a3c3911c261dac80a8b4715ed335641e890d09592d1e5318a9105f60eec34a83ed031a22fc5a38b72831b235c4c583871016099c66a4183831a060a282c3bb05f60e1a0c1c183020d12b625584ad0a0a01ba709ce1315f140de0d588589c27384c57b50078c2e4b5a709d00707221c3c3888e1315422a445718aeb0f1a292450889bb205a335c1b4912b145e01e465f83b507da262c4c88c7b108e02445b7841f08f611dc0d48dc8a05b0c3466b86970d321aec7ed91bc87ef240c1fb50158d820952803c3910e1e2be457b900715c62bac5318a9107da0eec92d8f7f0c8626242fe88d5024a4972803caf915ee18145718aeb25122a444bb83ed240535e66bc83aa9ff718944054fc993122e745798fc7963229821c8c82d0f9a0e427d6d2ef15f13e7e89785fc9eef49dc5a1439187222bc27b9c4d10e7d3c4e20083ff00210e46414839099d3085c67482f916961aa277dc31b075a0b7c0a380109d030c748034e05a426068c9534d8189ea10f43a88543234935c6603880a9acb44bc2c94547861e05242a38b429aaf1a6434b801a9a8317f42fc814109d2014258ac60520291f1e0a48b431dda2fb233bcb1500c10e4641683910d2a325c5ac871100121f1c95381470346194465881a30d9e25b433b820499bb49fc93947c787221c440048cb30d2a2d6464b92a70d9e051c34a896d16561d5c3e384ed155625b43e3820500a20c6c0bc83aa8f8f0abc0fc87c70755333618a8fc8992f1e8c7894c8ba426355a5f6c61925012d6627987a10ea10e4657c8bed07221c3c5ac484190822fda5acc0090c662d6430b86670b1530f630b858a97db190c1c84a4d8406205238dd0030e350e461c880090c2e2e4c5a185f90b16164c2e48e4722561b3c10181fb0f7a13a449a49278f1a333240cc4ef00251c6e29985ae8a8f180c2888fcf093f2ecc1d582d5050d0e461c88b430e1e127c2a3830f22561f9a2a3caf9137627b45088ae315662a8457b8aeb14c6496c561856107e60fc4493847d12fa3844819907b163112ce29987e6893f0e442fe81470e1e0a145098b430b5e169c29985bd19e603c2237c2af07c90e4657b80090e221c3c30c861d00a2181440c84b3158611bc1c8849f062a10e43f344b39f9e0c3c10183430d9e1a5c34c8d1b0a8e12cc1f3925a89670c3c1b292a515f111be3028ac3124e25f44c587fb1ae20ebc1c8831508de12ca1c8c92712fa35c43fd898b15f23e7c38d83911a82482a259c6051dda0e940a485f5028e0a8c25986970879249e4938ae308fa2a82259c3a504ee09cc2a3892b11b60184494807509661a2423e89ff1f3e2cda40cc70f0c32187402888191f9e0c3c10187e706861a5c34c8d1b0b5e284c5f6803a90330024388870f0c3218740288605103211cc509892712fa262c3fd8d71149a11be1f3846e949b274c239892712fa1fec1d78d711316180c0a483a50fca0c6c18a86cf007608e47cf82a9092a0a2416f878b149a325c5734a4d98b6482c1c849d38c06052413b827300761254144492798f6024457c48198ce2169a33bc2af075114ce34b8699006d11be1c88c3114cd0e4638d880a81232b8c62d8aea8013095404880090a2e185c66f42898026051c301409185120244004851704aa11c43818af08123024412ac0090c3619dc41188190512002428b853308e219dc38f8c8b08de006400b8ffb07c2249c3028255087e180c30e909b0296019403191a5046e1fac91283632532189466e839090330a2400485170a6619dc6458ffb07c2181421f861d00a24a3490c8d0d25222b5a33bc6770fc7209457846778012145c144853308de249c30e83e10c06005c7fd8605087e19dc0a580650fc6274c8d247e39df648923ecc3c514c5)) (q (ReplayFast.packedGroup 6 0x25dc63d89551712024439c880b0a5a0fdc26e418f95d60e34571878d0d022a8450889ed13760e141c78945131202445b7880b0a5a0b140c7805b10ae22a413f438d99762c2476c427f8eba070c5ad873b079a254c4258cf118a509d6571878d15ee1d7413a90c1152109d6571878d15ee2a84319838f128a26245fb880b15860f9c9108275225e3e7c6a093050bf2164c0a38935236a1ef402184e5242109d61e781fd24f23eb2129cae315d61e3456c8af70eba28444f6844f19b247bc4f590a30a5a063c49b864112860b145b7415795ee0e4456c8ae30d0218cc088815704a6298c13a8a9105f60e348978f9f202e17e409284ed09e6014409d813f254e24d43d182eb04fe27bc89383e70eb646a21c6c3910c660e3213aca6315ee28444f689bb0c661c7491a876f05da00246908d7904ea29ec1d782af05f23eb414b922b117e232c45c859906563ebc5618095041a3d6432d425382ae18cc088871d0722094c89790170bf24814276922484a70444319815704a60e441c6c76f20b5094e380923482af2bdc1c88ad915c61a04088871d15422acc227825302ae298c1c68ed90ece4b921c6c9bb13da284454882fb0d020e344be8cf119ee22e46298b710ace15940f18837109e18440528cd2871b2a4417d83bb089e1a043fd860f071a1ac449b8941116e23142ba832e871b284481889bb1096228c43c82fb0776113c395868113da176c44281e3121e375c45c88d7071a06246fa813482af1f34129863302ae0ef686c800917da38620abc25315ee0a341908a9102221c74550839115b22acc2278ae30d0228444f689bb0c6608fc2ed814512fa25dc6788cf718f6234c6298b7102ae15ec45c8611060e3baa0abcf230aca06ec0de9045100e14c41de818902ad0516146832115221c745508ab3089e28444dd823f19f2405c0a28f27206624d43b28853037237b4449878b03da2f6c65f425395662bdc31987270f9a1d7c53181110e3a2a841c88ad9089e2b8c3408a1113da26ec1468253186225f46788cf718a6425a463c5830af6029446342539af218145a1825312691c9e3e6872702211c063b7870084eb09ec74082751269386658a805121e64b4c49a4885889e1a0481881e31096375c48088b705fe20bc23b88850a52138254dc3cf03fa0c3c19e438f973a24e42b986330eba131c7db878d0f26282c4f190df1535055e3f085671e4606ec0de9045100e1e641c7838710a2055c70c50f3a1e6449e3518b592197432c008505983ba416286cc0190d4245fa865c7a3236131a635084f5087a31a4692505b809e185c5c99017258e48bc885427583e209e415a42538f8a37b20a2c1fd05da17f47958089028a003c82d82750ea646f493d8253081e0b7a702c0af20d1365627682928e4f18cc0048b150fae1c9a3e3c31d0f8e432c0074d798d4213d45ac8c9705112e4618790d900a12c562ad920e8e030f3c17687008ebf2fb45554727861e2d447e7870100a22fb40a0901716860eac14182d521b600dc01c8b9108291c0613d81fd056904463e681108ab30c3c7e78d78822320a41c88ad90e4e176c57b85590e421c042ed87210c662bac571878d098e2514048847302211c865718aeb0f1a28444dd8b15101231f4048470195660e44524872707222b6457b8aeb0eba2b8c3c690c115221c043908bae8e030e4456c8af70c66176c1c2875f0e022b0a3afcae315b22bac3c6903d15ee25a43408a1113da26ec31e863f0ac21d7c1f88b0d114a36541378e8f038e3a844a24d958eba1cec5ad8953079233c48e1475f95c62bac3c68ad90d0228444f691f11efe11444c5898918f622e44a88b6f238e3a3c3af8b0c8e032b8c575878d0b72131c2d3894508e602422acc3910e4e1c042ac4d21862a34849108d870f421e8c95381471dda3e7a6c3cb29126a1a848cb4d2188020ffc95384f30f42361c3aa4701801230f22acc55907222b8c39391270e012e960a4831d0f8e2e941d686570502003a594c6a306363652380c39114922b6453181e915ee2b8c39387d912d238146908ab315ee1a0450889ed13762b0c2b087010d022ca44c58be921692ca645f8edf1db622e4198844905fe2ca2910c31d0f8d449e5248ad91566298c0f48af70d0228444f689bb0fb238146908ac30c7a18fc2b091270e03183c8fa8b090e01449e4b481e90d0242d445f8c7b1dbe22e4198821508920bfc0529126a16b25f414b8ebd87e23dea702ca1113da26ec53d8fad192a22fc14b4559872200243938c3d0ab122ae3cb84830db115661c88ad915c61c9c559872b15ee1a045248a1113da26ec2ed89690ab2381454890ad144a42ac3b2898b131218444658c7b0092213c96c890714f6348456188ab09c2149c3cb86d89a43190c69048ab8d0215844778309060e20dc2248481115538be20083ff254d38162ae92211f9e2d4471786490c8a4a9c70282810d461a8474089348ab3156457b8ab30c6625a43958a1113da26ec7178a9107da0ed491c86110c1e2134922898b1312232c63d92d9042a29ec85a8d211d7949161da83ed0c661cac50889ed13762ed44058799216a2c34464863f25b22b0c6908a7a92d325a45848f8aa16b24e446a896910a621344548b0d03120e2c85a8388a4732a441da86330e561a0450889ed1376176c3fd90bb12fa25dc298879919e2) (q (ReplayFast.packedGroup 6 0x1a5482d914d25061f9c2e191c1094616ba4e3c0912226093483d87150e2640544e38eff168e19bc04887130e2a41ec80a89c71dfe2d1c5478ac123fa291c8ee8a79145a085c1fa8284968f0ddc2ea80b9036a472a4e3c6950d9e360410181fb220213cc4e3891700bd271e3e089c6849b093425cc09109721c7c3f4905a8973024488987250b7e12e42d383971eb2123c24587e70fd620d43518d79244d20d668d89988ef30aa41558342849b09348898af2849b444c12692190f1a2a3c3bc8add20a643023c6c82301211de6126911301221de438f8ab1153e113c8574779a2262a3c1268d0d224e0244889878d15e90936126911315ad0936048882304990a965478ac123fa47745168a79188a100c48e424d812244ac38f868122262a3c5608af513d2283455891fd153e4774126844f1c2229e42018301123a25144c48ea5239a38c4859876500de1e643bc424da2262a3c048912b06ea1c7c3408ac115ea2ac48fe8a9f23ba113c82c83b507da426c63285d5049a27045a3830719c61e2c41a875b05490936186837501be02bc5bc824d06810a96685875316b20a948b74c65861a010c4ea87e70d4233e491d90db012a18146328bd312d533e61ba8413044e2de430a921719f1426e5d380c9213544ae0489113151e1a047699126906b1a045608af5136e27a45068ab123be42b479387990f2e18fc4be8b0d19e222e441a86aca24f291c53c840311924b623c6c78d15d1444e4158090968f3a9445c8b469e8b02f41bb85cf1e8931fe63f834e924b16d482d4285988a03441428924a0b3113c5ec82f7116e24dc4878b7120b215fa5ecc44f067e0cf404a81dd17b143ce0e580389da70dac4ea830d25c61f9c7ec86a11a351e363c6830d098e25144c48b6f1efe08341f38ed295ab2b545448f7ea1bf005c078509b9086167c106891d06ba0bdc47749f393e62a0a84bc5bb20b72f042d38a131eb1414e8f58adc9ef72abc3c68ab69eb317e48898602812302445784727814a1c9a791c301076a3c9c1f491a69bd337a45614ed184061b3a71fc53f09f138be5708e1994f24b645234df595be29dc96c8a449bdb080493d414b80ca005c277814b0c05374e157816b00a1361e284921c9af3342c27c4d658a8614fc21e80609a6f25f47934d21801e004c95f4cef8eea33ba67ccbed0bf92f6e5ed8bed0bf133be5f690f50bf1317e0da867c811b023462f86030a2217f2643c2a3165531a627a9017226a43624e3c695138d2f6e279896e96b313cc4d14b4f965e0a941f14b4b832e067c0904b258bfa19f484d81b51d95100e8fe840314f123466e988d0962b2ad45628c3914c9250e4a18ae296134b645a58b3693df1a545ac49eb82d60f8a468c8d10bf9271e3a98f9d0d9d0246412809092874b6453d4935876a2e7446a8f27070e1d6c71f492f81ae00ca471cb1914a923469178592918b09ec45842458d4213d412248b3829233bc74048b18ea61f941d64885809635923e6c0e1006d1c9e04e8b248e43238c7bf409181222bc2358ce472389196e13d8e808c2b0abc155825a8b3313b41eb4577817621822acccbf181e29a2296c777100513961f683b105f6063226ec5d306e602e40da8d7a8723446c8974255872202f48958255225d12b619386b087ef01244978614877b0a0c0ed43b98d46076a1cbcd3723d90e462e68fe484ab446c12a409181222be21c7c31b25ed0e3618d83aa858b0b541d342bb85f622da142c8d1069d09fe8e2859284eb1344133873e82af24e45e1857711dd051600a80c2822331d498140ff9ff2258a048c8290722176c04880ff15b21c8457b4101862e414a07fc1110e3a2a840488af715c60e4456c8681142226ec0a285730bb6055c1428ac301fe2a44512898b131233c445f8c7b173a321c6298bf50f163b5c1628a6307724a2207fc1110e3a2a845718391028a0a14561847d0c2e3cac0ab809115b21a046708a11137609fc13a80ff1316247c63d8bd117ea0e343c584750b422d3c53d8e2f1652162c49a8667244103fe531847d0c2e2bdc3408ce1142227b411f8809101a1e642c585c9145e1f647d683f3107a016c48688b1071e237c47d891d095a30cc2d0810101fe1f8415d8767135d0e3e57b8b9d16321d6c3338d20858b185c2c58593017e35b433389c6850b185c1428e8b05890e3627a8c690282188c30042c58c2e3b4213fc2551d163bd46b642758e0244bc5a88b9100a20e846b2855904a9051639580910722044438e85db137627b45088ae315b22a8457b8ab30d0233840a28a6304ea24744c48809101a1e2c13f8a25152109fe1f38ab3154219645618ba50f9a361a13ac44f0d0224e45ce8b7123ea3b6481881e31096213c4808dd709c223bc17f883708ee22ca0a2caf7156609d45488145131228920a2cab30d022a4438e8aa1089e24e45ce86ad0eb628944c5891f0cb22b0c3218145077909d657b871d154209d448e8989101220343c583e716a21db46c38659174a2b0a13ac7010e3a2a843408ce1089e24e45ce8b7123ea1ab414d82751316247c32c8ac30c861d7a13aca1113da26ec404880d0f323dea129cc530fba112a0c7c3270afd055e3b68009162902461c881110e3a176c4f68a1115c62b645508af70d02055c575875d0f1a094c559827514c6063c548839720ce1134221897d12fe) (ReplayFast.packedGroup 6 0x2a2c5348a3907de085c36f41cf92460a9401a85bb0fe216a40e7835301da12ca0e7c9230b7616a406482a5006a20ac41190bd13e61a5484b87e7011e0c7c0e786cd0d9612c43ba8bed164927ce84f8af5151e189465f898b192629e2142ca83155a2a9c55b8a2114da27cc54b8a3d1e92034423e8351050a23343ee91809457080493c456d8ada313a50dc1fb1f99142628b86c887ef14241fb4a0181462e624facc4d25b228c452585d51715248e4918506938b3b145154923806a248c4e2836b061a27443f889eb93d63e124e2c82b138a2a3a4e6c217197232024e2c035054a248c411882b139a27d457a8ae10d2a27143ef9126938b0fb44e2878b126a232470c49c5876a27124facc6913c717445dc49cda3fa267e5708af50c4a32fc860898b0eb629e418088b91bea19fc773492390562a3c1da8823006a0a944cf89d11b5220ac4e68a610d2a397c4e882fb13ae2e0c1b787f10fce19c418b901712c6305449149d785f62adc60a8a3293a3175481549cd876a2ac453091fd05f62b8457a8b830c4a0dbc65f87f1131626242ea88bf1d42328a4cfc82b10460a9484f89cd13c6267c5008a8b13a2479454a8a5114d20fbc4eb49e3806a278c4fa8ac093c70ed434a909f1362278c5058aad14ba2b9c53a8a1d247a2e0c51488d1052e17541bc80c9117e325419581dd012a1b2c08e81b51dfd27d65308ab10ac20ed434a909f006a30544c949c5997e42ec4c4860511aa37e24c9caf507da2e0c7978a1b132627144fa89d7852e232c45c81611f5d273684f8823139a267c5008a8b13a2479454a8a5114d22a341f78e34939b20ac41185fb158200d479789cd13ae26c44f18a0b14ba2b9c50e8a289b532a9c54289a9140a276c52b8ac7143a288a515c6950ed61b24365913f1cc528761f68eb4939b427c4e68a83152a29444feca69204e28724e6c3b513ae28ac4cd89fd139a29fc5278da9143528ae1f48561145631344648bc31d4230bc52f4a2b943228cc4c989c513ea28ac71ace85052d275e4d28a0313ae2adc52a8a6d1c6a288406888d098d31a546344ec58d2a1dac36486cb227e07fc0fa91009d3f44fc3644c1581463bcc60a906c9beb232c45c86891be93a260fd8b6698d308047738b670eea31a2743d2cb1f3a1d5a742c689117133e61bb8e84994730bc51542a5854a141e4158af2854b20ac5478ad7054a425c4158ae1054a42f42dd85a9019211cc415803510462ac474f8af5136e27a45068a791d8a141c51688d120ee2982468c30119f1141e50689e9136e3ad45308db717722334523894919450a964158ad710562a3c4158ae11d0e20ac01a82a510463a2428387f10ce2175446842a59d0e20ac01a82a51dee3cbe2ea90629d0f20ac5708e870ba200d48158e870ba220ac01a90631def1a048934e8790563a1c5704eb5876a0bec61e4c4d86023132743c5d1105600d474388231d3f1fc4744c36f06d617ea743c82b15821a042e88e13105600d44118e871716449a743caf5145a29e48138a609c2720ac5584dd3832a01ca6d4c3ed187926861fc89a1071135e61808ef725b1340e45c829699f30a5c649c8cb189530f60518b499d0e0a5a58ac30111de232480c4ad5944a36a44c449eb91860cfc1a08d0b1ba5271e157805091a30c342fe87e7118646f419f92e303fa27aa461c08902d2030a3fec5c320c51e3617b87e116920cfa0c9c681089e064a048c9c715c100d60488827006912f60768fd883273ad42bd414b889e340a01ad11315c202444119113006a02440a587150bf5052e048814b0f1a185c61e84bd1e2e2e4c0c988d08f1b052c048861716b223447458e5082971e340a5452395ea2ac454f862519b1052e3fe809102961c7c46185228ffb02440a5871f22261ff4686921915e62a3c793897d12ee33c45c48b1515aa2b7258ac6ad16132ac4442c44f153d1ff60a588c30ff9148e01a91130122148c2fe85f91426499a3fed01701221c7c01a91130ffa2c24291caf30a0f2a3c5608af5136e283455891fd15ae2a7c5308681089e0bec6d48ea5110a47344c487670a0e184474f85229613405c2fc87e714261a8c2d79003006d271e5608ab115ae428454f48c38296444c01a860501221c7c84b8ad70d02230a152c681054924962ea86790239230e5798885951e4a6c4be8a6105f647f445c47fd862e0c6400d47e9962a28c225cc51b0f11093655b8ac7118628ca0a5d1130bf600d6048824d006a40543f4824d225e00d480a80910406379438989250e2a271c8898a8f15822ba452391dd14f21a245844035812200d4126911319c602441ba871f2226052c7459205001217e422d87890b12446a0a5c0910e3e24941ba9113110a052c97491db062602dc744912e829725d40a5846c806b271c126809122261c9425c8ce313aa2d6421f800908c2115c261875b0f120acc1588f45192625943fe8075124600d44b086810d5a034418082171e5e24da4e3c24d01220dac18689c7202a1c5435b915d225e1fa63f4858a8d6f1aec35b90d4938f02441269113138e338e3c08c6580122d6630b8b478b8e162a4e3c30d06d6275476989cf0e3e481400d91db016e44bc0fe9250849b1e344e38091049a1c548898b4715ea18945748a4714f239ac7094b478122093438a836b2059271e048824d0e264054889907b138e)))) (q (q (ReplayFast.packedGroup 6 0xdc01c836093cf1a544f386011e5f050477f4f2599ee22e42bd830506063d0277bc88313113bbe18288369dd30cec1d54ee593562b72407c625101d3b160a488b30c062d562768fce89731e2425c8b549a5f1dec6974eb5809a012c3c24c218d2a0c3c0fd83bc8a8f0c3c2a381491842127c19b80929d5f012c1018b689d0b3f3c0288141093d39d61878fcf1fa20cfc10188c3093d03fe287845d0a2e03fa271c3771cc5103634a877309da4b2c8d289e7081a138c3018149252d399638a83752245398e1878fcf1fa20cfc10180b900a138e694286d09b831b3c00486ca9b4b037c2998cf29a073bb41434ca5862a0d7263ac48121292bbe0a083ac80630be4018878c957f31d472f49f59dca290a4f8c5d70e3e418a4cfc4f50511266e27a875890ff203440483e7103b1e2c594478d85f20fbc68146d79c722c62323c2f9146d131e2638988880727bc853878d104e26c40e7863315de100c344882b144a262c48f864706d62a245588a9f0cb241ec55f4647880620ac0e7863315de191c512898911aa2e743ef86450c921f5455886d7140a26a45629179113e3c9c1da903307f20adc307881d070d1b5e3198647144a262c48f88cb0d121f743228659133e21fc36b89f514f91b5e3ea8633144a26244c5891f11961b5a43fc7130e2a27c236bc8d5173a1f7c1fc87dd0cfe18cc2ed889f1e4e0ed481989350c0a183c3ad838707121f0412291a50d96049415b84ed040607ec0e4805100be22a445180b300f20c4c049887f019204d42d180530dae212c1a8899a933f2a745768713133d100e57781cf0c6620ac512898b123e100c1b58a8915622a7c32c8ac0880720ac0e7863308062bba60ac7151dcd100e2018a24975f1c545c54aef839e191c54cc82b15e92a262e889708f1b1e344d8c82b15c11e3685388270f1a20ac560478d839e191c70986330f1a1f7c340868915b62b7450489ad215642b41f68a250c1e18444c48b9d11aa0fe47d9478d9c26073c32386450c9218cc415878d15122bcc5128989173a262c48f836b1a420ed491689b105b239d45bc4a89839e191c57a4a0b860236924edc201143627161328261059a08f24d8d173061a0d7c72489cf1069268634a8e64932733dc2be478d95ea100c1fe432f92222e744778ca50f1906360c689db13de209c3ef86470c8a192431985db13420cbc4d88a0b21162b9c57282b7247a42ac856880d0c1e18444c48b9d11aa0fe4282881d90a622a40e4432f8bb618cc32389a10cfe191419086810d120cbc40e8af5144a2e0c544898b0e2a247c4c98ac50cb22a8a4c9ca2513122e74793875b0d9244fc8d28ae8903b264c544870d138a207455f8aef15392a265448abb15322bbe4068ad596fe19624c9cadd15de1c344e2432f8d02176c319864713420c841ef87df0fba19fc32286490ba220ac4c98a251706262c4c4871f117e2e7433686650cd6275c19783b1185e28c4842837921a50cbe1dd8f270eb61b2436584631dde11640ee81ff03ea13341978051004a025409f817a93af1a0456b4993958e2bec56e83b10e26275c60a9085132500c601886a893b7276c4f7c82b151d276e413818d0c8e18cc17d85db134227bc5028ac71352276c56290ab07da0ec43078611144a262c4c488bf11722e7446a85670aca15d41fc8387065e213c0de883693df15844158ad515e9268617d8a03134a2adc55a83b121560fb48568a250a1a26245ce88d51341258e5d78a468d1b003c009801112c506360c681cf246111164c48cbe831b073c0c6844515ed128630e8efe888b073c571868915d61a3434586810cfe2bc40e78ad915222b0c559856115c627b450889bb0ed6209457c8dbf09ca33dc45f84a1088a0294308857c888b0ec417d8c3d0c1e42ec70a90ab0f3218fc22244a18ed6073c5488035104a2be427288bf156628444dd89ed143a28bc4f782fb06420a346e090d9149212844e28d7f8ba615746bf4c3d90963c94417418d839e2bdc0e78a9107622acc561856105f622dc4bb87f9113e14343ad90331172262c571832115e230f456c87e315f20fb49198695031930f64f68a1113761d9c426882515f232fc51287990c7e36fc5864a01878a30f23a4c31b0e911ae617c8a00897b005425e46b78d721ada6d4c31d1b511ee620487b89c6b1a847f54e118ac6453a631c9f318c537ee18c90ee9bf30d2c06b80d523a5350e3f28d428e93475c3a448d187de23423e3c80507f905860a487c6806300c40b04df580da3ee246cc2fb11b136fe2418e10897b0c6425e46b78d261ada6d4c7e525e5127e187849e8f731ee47c14d4982ee45b2694c30f1dd112fe02784be946b162451a4cb98636439a651c0192375324e8c4811c990300648874c6985f641b2625c2f9189515de2e4857698c70acc8a54c4f8d3e318a5ccc69921d92c961198dfa952f1a8c69447d5870a1f5227fc4ff1b7d2a2e03390f694eb13fc7994a698b123f5a51ec6931d5d28e61cc924094430c3c8754a0f88663e924f9c2b3141d27be3b589ee839f209c0e7440388062622491ccfd14ed1b7e21d86a48cab195453a431f8b7e16a48f485a6849b093453342a59a922a9a0e7c035054a248c85e85bb104611cc3f885a9105603240e7836b06ea0c7c34a9097072e1f9a18fcaf50c4a0c7c65f898b119612ce6db8a78863f) (q (ReplayFast.packedGroup 6 0x203c35d81d10ac2262c18783af123e0b146378141029228b462e83770baa1fc4336872504ae3fa2060c0710c6603fc391882715622bd43fa8ac10ac229e41fe898b123e31bc51683770baa0c3c32489cf018219ac33687f11fd21c9412b91e31fa20ebc80d875b03a11fd653c8ab107fa2b044c5856114c20be445c89d715c11c8e07f80710c660c543918af5104e48645608af3261a1aec4c5898906d633c448f8c7b173a1fd482091f88e470c540388645139e3e94679874d0d461c8a3facaaf15be196454e41d187fa262c4c4891f173a1fe466e40ff904e01c431988b3008603fc40981d120a629aa0e8caf515e6074435d8a610fea36e235dc8db261903fe03888c51166199c07f836b20de1fc435d8cf281ff01c441390610c66231457a930d15e626245ce88b30c9219145308a2d16321d6c49887eb00e218cc4628af5261a262c5308cf7062a191475d87e70d2e03fc27c8ff9125222c207fc04f040a1b4421f913f01fe3fe45d4896492630c5475d87e71fb21a5c7c490990c020ffc16284f91dda425a462c36f0cce363a459c0710c66175440990a1008a29ac2ea83710cda36940904813926639644f3831d09ea006a36fc0c70d92144c02844e385f230ba236d01716861a5494b8f2f0bfd10ee101854883a3204c9708ffa81872b145728afb15462bb463b8a7c812313d480b8bed13e64a32038c82709c62bcc0388a790122486457a90af245a1fdc1d7860507de3f241878b430bfa17e40a08c5d0fce074436f409194f22bcc72c8091063a05249108b430fce0f9c30288b31d8a0ebc4628095012603243fd897d11963104530409180361a8427a90170c3211c44d189751aca11b2038c5f5104e138c57a862524322bcc0618cf301220f9c1ff8fc910160dac4c48b9d245a1fdc1d7860500e217e440c86a4812333cc2fa84e30222209c18a8091003607640eb83ad06ca24c46524091a43210ec2fc8605012124ae40588db93122e747e345f5862a273c72c801b0292488430184f31f49138e49586190bea030c4b084e3082a019c65683e717da209c75d88db0d2e1f9c187839f1496180c38a913f018d138e4b083e71256186430288270bea3aec27188131ff62bd2409c989173a204c57944e386d6138c73a496192562fb42fa882724423aec45889610d2e1f9c1878a4b0e2a07fc365875b15ea4b847e44a4b95ea4b8452590038c4a48fc4054fc98c4a3f24405493186e23e22495cb430bea3aec8018cf311621a5c494c3e711b724ac49488db12ca496449850038bea3aec93885fd028217e45a180c301f2258434b84ef09d235043f38077018e0c3c38a8f171aa2011403985d50fd6047a4b0c92b1252236c4b2893112c231de23e900291633aec18a8cf30d2e14cc8d645f58d2a31dc30e8bed1dfe4a3413d8e911d7613cc2fa84f51162488402f87c08303060420f4c77a02e2d0c34a8f2b0bfa2aac75d893307461dd463b40c78d9a0ac436440c3904e426c0a380c314f22bcc06389dd15ea42bc3fb86050bf942be4bb8b89181f18946074d89828e323a063c06500c6267c6c4909d0c3218745f68e5904f6006c74081611f9e031a6c4c82721a6267c579909b14f2019403185d51b1218145f68e5904f6006c7408161015e3a761d78095118936260cb806524123a7433e48c594c219be17c8f3a8187209c84d814700ca42bc46290e721d60f9c6c4866f0c4a030a6c4c14700ca1c5484e861917da07fc6c450eb828e488407a81a50ce617f2873c99f1cb2017486dc31d1265434e4cf81472442194402e499f80c601944cf48c5904e426c857814700ca2314869866f0c4a436c1f380c3901626245ce8af3191e181430c861d17da30c43fd8cad018629841d7830f04060d0a86dd09b21ab051c91080f5034a19e42fe50d3828e019438a909d0cf218645f68cad03fe03d40d28d898c06362427c86970d9942760a385fc918b019403187c1028e103484e81b1032e3bfc4628050a15f01942ea81b3213a428402290af1696067c1bb811b1a920314859cb430c3232b2857c1b3028e48846ab85d5214201142fe86030fce3aec30e913f061e03146e287eb024542861bc8d8ea13b019403187c1028e1a5420680770cfa18745f68eff04f63a44458509b828e0c542008eed17da323a84bc04d07c93dee7bd8aaca12b00ec01b85aea127039c1b88f411b85418e175822704c53ba618787e71cb200ec0a48ec50cae447c0078093066e0b1616283aa98ab16a42d380e1091614cc83f8c549c2f10ec21c906296ab2d543aa44bd861e1f9c70b836b097a41bc0e88f330d2e4b8c82f88c31dd1422e4058c7d16dd41de07085aaa0db03bc84c5063a4ce180a816c2eb04c5396618d8e589f73169c2d48fb9091e40b282dc2f9140138be7178a8ea0b31c7c3fe50538e2a0dd44ed4f0d96f22f245d34ce986de3c32525caed14ca2b945258ce914f940b6765902b8c0642742fe500387de2c7a7f5c31507fe424a58fcb1f18b53f5e56f903d14893f360ff86d0999b0be450c4a2182ea031a407c80f2416203c69e92f480eb0c7418d892b1442333403a893119d2236a7dcc5a70b5210dc76586029f4b0ffc2008d209f0b169c50985f89f07326c1fe4f4985660f9225cc2b3097130660738c189c2f0c5470b80e706e2370c3298f131fb13d065e483609e67) (ReplayFast.packedGroup 6 0xbe467683c519ee22fc4658847135e0ca40178c6b04fa108c39341d18eb61d4c3f28e351d3a0eaa0c6c0ff00ea0f9c2ed8827036e0fdc95a84a081ef03fc03a83e7104e03dc5798af520061a541f3818d05ba0b5490987590eb61dd477f84f517da05041e183af101e18cc555418d8d2a0bca07bc82700e21c4c07f807507ce176c0b881b703a20fdc1e086051b12105407b82d5031a0c740a48e811442024a1fbcab7158e29fc5338a33078a1ae21e0cffb102e26220e8c5db00ea0f9c07f882700e205c40db869507820b7416a92130eb21d6c3ba8eff09ea2fb40a085fd0c660f0c1d7880f03a10f0e1628e810636017a1e0c69500ea03fc179c4150c9233bc7488bed1b1106de56289bf15f6285453e8a65146211bc67e83c30782232448887e907ee4af20b8c5d1007e0de45a5841500ce05c207fc07507ce10041ff882701fe01c40db85d119d201d41ff840107ce1c4c8308af500823fec4c58cf714c234842a884cf087e2ac48f98ac0836f01c403a83ff08020f9c842882701ff348432285f501232bd490c8fc880eb03fc03a81b714f22ac404882b715ea2b042b082f31a1a28b41f780d11ff6262c4c48cf71196247c45c8f6b175a33f48118f950b3e3a8c1818ae113f22c34240883285e703fc0db8827156229e457a84a1075e2b042b0809105020bcc3198d3b1d020ff400d898b13122cac48f8b9d0eb631bc33b8a3085e706dc413922101220a0407f8a79158212841d78d3b074a006c17b9017195618143ad82f314621fa465e901889432b0453c8ab1145a0fbc35c8a60836f0244031806701fe01c44138a7902e22bcc57a83ef091218cc0db900289132bcc91f83fc84fb2b4c4d689df141200c452d41b7850248840db8d3b074a006c3f284f5202e32ac3ac86050eb61e2c6b841b7a4420a040db89f3165609f20dbd221202e2d4c02f89290d46363459441718ba21c7c01f83791fc619ec7f4409180e206dc41380ff00ea174404887bb0d8e348432285512442088400d831b02e20e9c1d2816704ee2fb433e4171a432343453c83af02e219f430284890f562bec3238a66891329e4312846f07de4122237c3ef0d1908862a8848910323222048c1b7104e11bc690864509e64884048801b1a7619443fa8292812313cc3228071104e03fc03a84890d42405c4ba80910c0a18645f6843f242a4a3417b875b04420bcc53383c504990bce53c8ac1145a0fbc3fb8e83167d08865728adb0fd21a0449e86ac836f03fc03a8071104e29e44f8823b15e62bd41f7900305e611bc6908645244206dc18d8d3b05061a8c49481da836f1544322801b0412122435090171afa02443028bed0f1609ec15a880b0eb6301a07fc07500e203fc0318221104e0e3c57a8625036e2afc07941b7871e486418a836519e6083416981b6871f0c5414089cf075a052413ece5900bd088618a8371104e0d741af8e49041a0b4c06f801b139e33cc90c8af50c4a06de5798d4315c103fe2e88ce9062a06dc84d8d210c8a488407980ff06c906de2e88ce9062a0dc41ae80ff846e072c0e981d70e9101d603885d10e26209c0db8221008201d40338fe30cea19ac5a1827c80eb08840db882700e21c4c1c784a104761b1c07f8645244201d2250d09b11624884322800e88db154433e438f836e209c34a8cf308d908860db882700e21c4c2e88ce9071e018c07b84a1031a0c740a4809314420b120c6c18d0d2e1a6402f418d80c6019c0c6805f044207d465c418d8bb6116436480c70eb62fb46a087850c6613f40c68afb11b7299c1e281d0831b0ff40c6898b1312247c5ce87f90fee058c33b89a514060f1c71946779632293c52b8f65143112861408677094223164ad805e89431a5427a84591b0212844f3467786362e64594438f80e2174467481b7104e1c4c23686c701fe191491089310cee236c0fa8eb5118a1b346a68463071e0142498c6970d32018246dcd170ced231675a8f488cef19dc22c80608d8f192486a446d88de03fc322846c88df192486941b7904e01c438988db036e11bc03386c704fa005c18e8149058a3bb41d683e5009a22ce5f684f9118909f66ab8931063609f41d283ad125205047a486ca8d8f019c34a82810d8e0b6c459893112b70c745f248b3916634ea498cdc508b2017a363c2810d2a2f8c18e86c691670c6c4948cb88d8f0a0434a8b290eb23714219805e88df421411d8713104e06dc6908645244201d4236c4f308da18740618bec80eb355c23780751166116423186c712620182459c6cd1b8a25b445940758d921b2c22c896d00ea0e92237c95b0d9a1b2475a846e92b71164231807500c224a43658931871e1e12494c96d15de11ba0dbc649028e434c9108d891aae2fb40db80c691b7421438985d1007e0de446d80631fd219b491080f92401236e8ba823d03ea35347d1826480e320ac03848c587361802459c31b0749204e1878bb3074a05040a4905f18b9203e6a2880c8feb05047a4454985621522391c2ef05420aac1d246bb8562082a346cac5156a299435c8a30880700646e241d1956e2b1c53f8a6718ce28ca0c6ca7d07de492a07fc95b22f21a348c389ff13ee409c4fd407180e203060c6840280e30304332807081871a5413d8eff0ead030603886450c9218cc07f872301822bd44138d211562486453c80c31582))) (q (ReplayFast.packedGroup 6 0x1d434d86930d3e1a74032806700c205249108b430c061054302853f0a76058438487070dca441c0e88a6082c31bd41aa86710fe101d641582f300e9031624d90bc80eb01c403a8289104e031437d8781001210340b041d195ae2ac490c8af30fee25f46788bf103b2113c0f48a3a818b209c03880751962019c03285db02e206342fc86030c322fb40a48d5100c2031424b843d0dda14e40e88cf304690746376878b087e1814106822b01f21f9c27e82f7036e094423881ff0d961d6c3fb897d19ee232c1ee8c6b158e074453743dd94822a9a128c5d1099a09443f8428989e61ebc5ed4075905601d2126c27b0ede1d4a03ad07f00e907665588ad7018f40141ee40c5a2be42f203ac82700e201d485992cd018a1c2437d8cb104121e0490c80c70fce0c5457981d9028e0e8c932824d0c0a2fb43fb82b513060b8442392e11e962982126cd410bf20ad421b8c4283b342cc96687090df632c410488270f02180c2fe843717da0764139928f0751031e4138071196201d437d92190e0e1c241d787e716a6181457987fb12fa33c425e40c580ea209c03883d3196242cc8af803b084610c421b861d17da0a2430180c500c6122427180c7104e1e0403886ef05a21e2c5f682730c0a32c42ed84c7074a0ad417b831503ba08248e784fd049a4ad40dbcafb14fa0fbc0db424d849a11bc3fd904912fa22fc194887688df11bc53e44fd86f22492263c063098d138e139806319620b341148dc50f02082415a84c794721f9a25ecad716122fc203ac07505e70c6c8eb807080eb01c417986fb104e01d43af84bd098e2d0c32d800f13e63e32263c4c70f62004c00d44c7934e13d44d142f3904e01c403a875f097a122491082f300721dd427a80130f62268a25ec99f26060172250c04d1b1512260e78bc916ae1bba22ac2dd0f7d10ee39c91ab101500e601c803b0de5108e2fc85fd028e073c21b803a881b125c58943f78026004484a43dd9be62a72179d22121a63e34009801100760bca1e9c6f30dda0b6c3df43c18e1208a437942f3a3260f7213ec48d190107663df8f3883a30fbc6c141cf8de63f4c37641118e1212742a58110831b14fc29d86ec82e31bbc2a186f282c336a43f34111893a00e43794071904601c2060c36f1fd501d60278619155501c60388643039e16ec2d490bd104e20ac03a830f0fce10e4060848f177212f40888a7915e6058457a8ee50c4a303c2638fd682c30c3c3f389d51d8a006a088c7e7126602346ab40c18c86073c18790bd0b763e1450986190c3a2fb43018fcf029231740fb803a812335b43aa407580e2190c0e788270b7616a485e807515622984060848f091605843dd811100760c6c3f381d903ae05c41f3809082e30c6c77d83a5075a0aac9834161819239642fa801b1a3629e45d2831d029203840b082f907ce0b141a583af11922f0c07bc4e3145903060388643039e209c03a8ab1217a11cc2dd8f850c0a03dc90c817107ce03041e081d082e301c432181cf104e42f423980750b763e1430280f7031a48645098603029229840b88ad715e61fdc4be852313e9063690c8ab114f203040c681d195ce148c56e418d87de0f02060cafb241a03020b8c31519e60dbc08084391e6503de0388643039e42f45098603029216ec7c28bed13a6209c03a8ab108e639642fa801b14f2385c59587590eb61e2c06080f715ce2a9466c8adc81ef0fbc49540c195462b9466c8ada80eb190c85e85bb1d7601d462a848b063e3ee486d803a80eb190c41390bd0b7616a47c28a130c0a18745f680c30c0605242998cf315e62bd497083c080e303044158075031a074407b817100e22bd453c8ee50c4a2b84110d03d148d01c603a81d101ee05c4038882704423ad413e8fcf0f0a10ec1538e8084fb01c403a81d101ee05c411086190a263fe413e42218e260c3c1fb86991aae33e454481490a8e0f3c10182c51c7105c6413822102e20bcc7e787890096196c2a442f38c3213b490f8ff91ea610545b282d500361a843ac4171861e05c435186a10036052476286450c9234847a982d516aa0b12110c695081a05c43ba8bed17220a043a3921f082903de0e8818d00ea088440983af07a63f3c1e78a7915e603dc91689771712303c57a40f78c322bcc2768ff905e61d6c57a8a7907de03dc3fc863312ee35045c4801b103a202a179c4ed1ff23654122801a8443074403a807104420bca1fbc6cb0d9207ec10184631d090e3e344873a85e70c3c67c8a8904fa00540a48eed0a8d09f61878d570fcd08862068b5083a3063403a80710ba2209c1b5909b12e207441f383ff1f4a19142a88ed30f7648641108af315ea0dac1878ffb13122e7491687f7075e181419e833f1eee19f48798edd02162de20e8c0710ba20dac3f88971104e0c3c1ae835f10263f3c1e786190aae40fc809834101be042c78b86451a42320c1c7845509d21e04901418d80ea278c0384171a4263a4420a8bed0c922aaa07fccf113c103de1f7880e80eb01d41f380f701fe209c04840ff80e201d407f818d02e203dc4138a7915622bcc57a8ac10ac212240e882f314c22c6417c83c512fa22fc46588b9192a09f434081e914850bce3ad92130cfe28344f489b70f1a29820e8c6330ac22bd41f3841500ca051c0cf87c1213a18145f6827b03a21fdc530897d1306) (q (ReplayFast.packedGroup 6 0x3c8255bcfdd14f929b62b08b14854b29b45538ab7054a2aa47be8b7f10152a0e5a88a83154d1f5670187d5253d2d8e465898b0ab12d567ae857f15472a8c2278ada96a70fbc5384b51950634c2546ca8d15892d263ea8d9c966f193c540c5bb0b5106be07181af01720462529ca5318d22a02589cad10abe019420b4b0986e2374471480e719220c5c2a084111e812bf61e289ae95df3bb484883a695db3f3c23091b495cf2ffc1f781d113152b960d085a695bf23745c488e1119627946ea911c804f01340278027002a082a563cac7082d2b769708a61188229e2569c6051f812b462da8ebf16d92b1e03281a10abe3da255fc5912342021c00b8b6d259216aa346c5cf0d192ae623b847b161d12ee25d80449557192c8ad468f9e3e1a3c3b44aa59daa0bf43b486918d2223ba54ec3c5169121264248976952b1a6c3848546951b29bc7918a8491ef063427c486d883a107c1719036890f20f447b85611bd6166c4368003090d1326246845909912a0e2b18561157129fe00c81f31436306c0088a7f091e423a53fc03701f229de0f9822304c10c8e49c900503c632ec5ce868319f631246c38323079a23bc4278da71c6528ce03f815f164d22ee05f86b98096171c8b04173817e0ddc2e7817302450fde2d480e507ed19be3378f4300e119be1b7866f0036380c1ba8a6714fe2adc1bc8a33152a0ec435c88bb158d19be1ba8a67156e0dbc53f83791466028c568882715f60f14303866e9177299c53f82f914662adc00d8a95076230bc45d8b23189603245e0499f8d261bec0b8899e94d70f141f78c31052e260c45f88cb108e0ca47a786a894a30fbc80c8a4b91960a5a0eac1d50fca05c437787b10e8639440084a43952231a45314a41990e43624ebc9d715651f8e41187e29473080c36545518aa2351a510c605201105fe37f8ee682a705fc0a98e22942b1d843b1884e941307ec36549ff8d2647024fec437093923a6474859e93f71df43ed49f98d261be437643f7801e0fda0e9c1d3046927de34f899893eb080436842a385460a1a459c30d1165279e11581309167038c45949e3951a0fa453b473d84de1cf24efc69f044a05c24ebcaa1089e2b624e9c69321c126fe68486de934f2da40ff8050933f1a4c8a0402f805e21b24c3c69b0e12152a3e9c70b1eb50b2e3e982cb0ea525964b2860292f308a401f825e87b30bac1ec4975807e3f8a4b8c9f32251259629d8437205525860fd8fc292b72bb43418ada929b010426449318d3a1a7c02f458d8b9a1632495c70b04b924a67ce92a0924b080c6f248e38ada23ba46dc7e10711231616587da91670da41af48b185da07f413248778d3207e4365481d85da099415887da90330dcc89148178d26063468486c91d6a1b7a409c69d0d3e01723fac6c100111fa6349845f1d761f9c18e80388f772bac56c875d15ed1eae24684c48ebf0c3c40a83cf05460eaa3a4c43713951c9e18b91d68e3f08ac8ba46e58fca10f2363c3c50cdd1af634a90fa8d1b02c42c843918b9e3f9405e83770722173c1bb8afd00121fc233bc3b512f2232232dc5cb1771194674587551d161af43ac464786ea2a6a2fac5f50fc209222fbc6bd001117d623e821701a2253459b454b8f623eea2a4c49d039d151e115836f1fc234b2128c17109221544128452394a227f45414513831a10dc0e744fd8e1208ac1b790f100721bcc5ab843706c6131c7ac416180e2058400444e39a3a2662263c6670fe112f63ad86c9243112e63d8875888e32a3c6ce8a7888df0ddc4c344239046006e038807501821a7434f869b0036051c0d1840c803720ac00d41d191963102012d1ab0e7d006e03880c1004a1b9438486930d361a743f280750c8a074400d8149001e0b140a4800f220e209c1ff84a112b63bb445941d180ea191403880c10fca006c0a4800f058a01d403880c10d261a6c31983af104e48640e8401b8d3e1a7400d402580e2030434d869f0d3a01d43218645004a12742118bc908aa1bd2211c42322621bd402f82d312b5108e6f382d7118900960388075018219ac33286450d261a6c34f869d0fca17443f88827004a1bac01d913102923fe41628ddb09f2133c7e284a0804b1334262802507c23fe2206c06300ba0c740db43c396c60042179cc9b101108263ad8de0818320ac06041d98a82151437640c1904e03020b0c51919bd0306038922300e2030437d816100ea07641048f8d0f620a043ac85f709ea12e41e142098c92377492141d980ea01c406086fb196218cc6798a6115e60bcc90c8b1883a32bcc17987f8836f340c1d640c180e232c40b080750bb6190c32481cf0912076410482890182256c458803b08623714364875b03a206dc1eec5d521410746319866721420742104c7b105021d644ad84f5007507663248ddd001e00e2060c07102c201d43248489039e32c4932828912b600ec218843706aa03041048cf30f02486403a863305e62bcc3fb922d0c0a0ebc30082b502820144335851c818301c403a864902c2499406081d886ab0b4416686ee85e725dc5c48d9285130b4c16b86ee83b301d490c8cb10c8618cc2ed86670fe20de40db81d191b61f1c4c58989123e2e7433b88e282c301d4038806725fe15042a286ed0e121f9c6798f3080eb20ac03880750d361a7c34e81612166006a0b0c82700e2) (ReplayFast.packedGroup 6 0xdbc7a14e3f95ea2bfe5478ac1145a29e48fe8b1490271a7434f805c8e930dd457f45138a261d2440988f6926312644e545138a7e1efc71f80631262144a75fc3ab058a0a1a75cc2d904753a764158a7894d70be45354b358e2a3a7240cc8190bd918267078609166a21c23dac6071cfd1ece3d987b519493a8e09c83ac9d3b1a648dc4de7844a2df2614cde70f7e01946144de7a366379a748c30d0626457c5524e6d89b244f26fbc69b05aa39344fe84b8883311f420c8c3294771a7428940e9948a28ec8fb8a3e8127024c02e403781d200da564cdf7159136662df8707092639b42a28d98920b14a413788a9120a016c31d84fe9a5f1c3c6974e89973a23b43fd85ed075e04941d44e8595ea2a3c5668ac10c6a2892552caa50dd93a0e0688c869d031a4c1ba820102fe099415682011e3939d624c89fe9cdf006434c8e889ca323ac2f54e4988ba014271dc2a905dd32de3498cb69c730bbc3ed49db86220c4c02e40b381660172258c4b123a924ae1bb85d51ced23a61bb915289831c544ed8d8f0d9a130402148e78e121ff218ec31d00b9207647488e68d7708ac3828d2d22a2067c7f0918322d61a7c37a80ed01be1aec8b28043103a082c13046bb84561c1437a9133194a0bac831892b096e1aec3ed4e3586da46626d9c0190d3e36ca35ec5cb0d79100e3b58af482131fa46e24107820e042403d80aa82e305c43798db32436100a3d1c7a10f463292714c197032a0d926cdceb90fed362e385836f0ba21fc26c2ca2d14f22b04681c0d117f933968248a718c0e2b324e1c0651a0520ce4e18ce514e1111e4198447109933f618783aa8dab1ebc6c24169861e05a459c86d482d30c3c0338281058a0e941ff82dd1d9605a41a1833f1cb21f9c67e82071b161a842da804f1b36108c27b4cfd80ce0c3c72c87e70b56081c6c586a11dd2013c27b8d9a82d30c3c1628281074a0ffc765840500c602240b488c319b2190c5b646d5861e1b5419e833f20be0e941d5819b1c52329236ac30f06d638e482f828306861f9c350805d1a3602241d38e35194a068c67e86d49c6b019471a84149c730e941d58dfb03363b2c6528e358cba1fb42d44e29811205a4461814d0b6a194c76991109c470f148124e1787fe3d5a70ac0bb02f2163a708c5cf06ee02f408f4e03893607647b44dfb87560e940cd84149be72dfc81c465f8cbe32926f5c5c71b2e163c70d80b5816a01725a1d017168601726f2d1dd17a1372e4158dcb261937564e7805c9b970c544e7880d10fe0f9c79980df06bd35466a88aee8a670c3493a833f133207dc1f1410fa03a4002043ca1b061a49446e58fd9021e021c68d90130a66117c3664dcb8d26189c36585191f953726186836b0d6e1f9a6dec5631eba15ec22580a101363d9a1c6c28307191a2e3458dca9b77123422b84c49b732bdc96d8af89b531a7424c8da58b4e192c6cc4b0188d62c0402e4d998b562b942d34d97a21245c26cac1950cf9364e36586c90406119c0284d8d817e18b42c744a38d26330c48b84a29b170ac41034d0f83b2073a030c6ff00c1128e2518d0e935b3edc4d64d81a2be1bdc36a8bc89afb1bbc0b887be9a1f0c4492946d58346343a030c6932245017e2b486d480bb0174030805f19492d2633b8b489aeb381c6a34d6584561c146a34d578f521e9c6524d539d4e16ba683c4911a0d351e34d8ec09a872bdc1798af89a830da46e140138ba600fc0094235839608d269dc563146d2ff67bc8b7f1ef91b5631a8bfd1ef100ee245803a86a30c0459183510daa08646d388b6903323944bb403986e600fc38b82011032286c4ed86270626116401c4d318c6a35d2164c80905922032493c635124d3486389897308ca3f1426786751cd134762058ca49a07019c20a4cfd8b5216fc8084cef86d60cfa676c5190b15337e2c5858f0a321ef266ec6970fcd3366187814d058a10545d94cbd861e1f9c6cc86a101ca053424f4cbb807e4142656c60f0ec21fda655c03d19a9329600792a6993703341a74c958fbe0bf417f88371b92216c3cc86da8de3171477842f1855a0bc2009c55d0e3a1332008c7050de1003e008800f00263c42648c80b1b763d2a643cf7d0c6a36f22facc87151109262fa87dd0491294617c8a5099130fbc17c8a9c990f1fac33584cc990702ec0da811a98ef164428b8d1094ff172470d4029805201a412d403b8b8200fc1b980e501c229fc01d4c67861a448a62ec0e501c20f0c01b4c5597a630c2572c5a50342073a251c30d0622128c8af8ae49897124c6428e6f0a720f4a5f0d1191b2d2e663498db1154b443437949599bfa382c072918291e72c0c24c822b0dfe1a4c0b889e71bf600e418b8c23173241b23c7c36f1b1d1a3e26c878f0e7111064f981790d42145c2198be100a1057e22f859313e61b3a005c7e3142d000e5ce89110ac63d7c3fb857b053a057c285884b1076012443388f312b2110400180a7064a2a9434788ee8007000c03f800b08a5110648885630af6142c476844f08821da455280a700fe01f447787331c212a96488857b0a163854552882e8feb1fd45ac4c438a2e163a620cee11e29306e2e38860980f2e7471d4be58d3632c25edd07d12392eb68999098974b0c448eb48138d3e204c49880612261138e4cc808709c52d4634e8b509723354c80c4b518862)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc4842831501be0e445308ad703d20f1462080c113b912ee785833087bb17b42f5815508522c9a1c8c01b1d5a08b41bc8ac106e2175c5f38255159a421456b831510462bd431a8dcb1312220c7698ae886f30c541b885d701ce35047ec8aab1e2508b6116824f90462bd2116cead151e0ed400d80fb049e2a3c5c18a6106ee175c00d8be7045a2b3412ac25500e108b675687f3210a175c5478b8314c22f9c1168ac106ee18d485586050c0e2ac405e85330b2a130c0b9422d9d5a2a3c5c18a6106ee20141da85d7003603ec83c824f01ce0c34839835f15563f641168d1f1e1a16b425d8b4a849f2a3c1f68a4715c228344f48a791c5e0c0410b8d831192232c3cb879911aa23841c48153083d048e01a8acc81bf005406f8fd881830c544e087e68037048c67b897d122a2d044878b8910462bd40608ac10da603ec50689e90baa209c579824f156247f45d8837906ee24ac7878ad7148e0e4400d830f159a410431a86071ef20fcc4ae439199ee25f456b8f8b20662464423890f171228344f489b7151e25ac1f683b5144a183c31f884b109a215c44582e3035a10821bccab112fa208c57a8a6116320f143ad8f5f159a006c1ee8a8f13ba1a6c272424f904e2bcc2ea824f14c219ec1bc8ad6849f0a2c091890f1236208c57a80c1158211bc1bb8391017a01145668a31023d048e4118af501822b041278a6108de0ddc2ea882712563d0c5798ad7008a048c1c880bd133a3d147088c9d159a204c1869275019219e477e81dd190e16541d7878b087e3a2c7f985228247093c530846f06ee17547a1804512562b5c4138af3153e208c0608ac1156247f42278c6b0afe181c04a8acd0246047c00d81b5036614cc07c801506262662518c0c91ef9093e190882315ea0304560824f15ae1bec1bc8ab107ba2b3441389d115e64b847a643dd90462bd400d83dd24d5278e2ea8d8e86f30c844118af501822b042e7828b1cee0dc497085fb104e2bcc91f83791ef22b322fdc8230bf5093e1278ab11d5a19ee1458a4703d2208c57a832124d6030456083c506f22b3431a867b14f248fc5ff467b8d4e31044ee84878d3633ca1bcc5cf10462bd450689e9136e218404a80b11912204c6798a78849f0c844118af501822b0436980fb141a27a44db8573049e10fc2278a9f0bae209c5798487159a006c93583791b1632ec01f8a790cf646fc6444487878a158431a8f4d1ebe0fbc1f983f112fa25dc48f8bb1090d093e0608ac10ac215ec75685730642208c57a8607159a175400d824f24d5239e0f489ea81831b9c41180c08dcf1c1c6fe824b0b8703848b540c18b86239c78780450b4a209c06045a586ee170c7f286791939030647390790df62bcc2e18a3115ea169453c8ab12242278c3038acd0c8603042d38a8f0dce0c041da8b95173a24d491649e395e632c45478c0712d5239e4f185c315ea169447387f124d6488c518930322be169c2d5863301922b9a518c8130dc641da4f1c5a514f2298489082f915ea28344f489b706f2291c4f1869315ae07a44f58eac93c70de42d285c313c527ae14b83c51aed278e3f58af524d61f9c93e84991901277e756895b986232243028e268b4b0dc42e18dcf160a126c2d281a312b61f9484945a5936a16924adc5c3160a126c6e781a321262d5c18b83191b0116968af85a51845248e0d184888f7f44bc2c5858f238a11843de46d790561ad604688270f02319435a466f9a7a19bc62d46b5904e023490c86b506ea0dbc5308a7905f2306c04a8afd15e51ad604685c70fe11ac61f786d68cdf18cc2398f68878302342e383c08a4738b435a45139aae1bd2088c70906de044227ec3ef14cd0f060468f0f0516306c5ac86170d610a2e2e7824f86f23d0a046c08d06f201c42ea8f42849736645e641119d8e309c154820a811b20ac4f580710fc6006c413808d0222362c12585d10cdd092e90c8a2d049e092c558424f92b62a4c93f8ac5162a29f2125d09f14c2028c57e4111811a0444413921913d601c43f1801b049e298456b8ab1145a028c529844f0146092c6348a848497028c2b08ba91062243c33f86831646092c4f18922849f486456d895b156a28c493f8a651546028c418408d822201c42dd864317820314046424b8e120c642a34111904e2bcc4f5882724321e0403887090222144c3f183c1003213f440987bf21e2006c4e5848d15ea08a46ee828b0496010c530824f04ca0b843ea8b191ede3d2a127ca61213e07746508b1884971f8c00d88270496093c1ef87d5056a2fb42ff8125151a148c9348a608f7f1f8c03881110782006427e801b13d6209c90c878b15ea1f542ac898b1312232c5ce8fa1245a2c6486e44fd80e2204c38487e3003613f45e7806500c61efa1e0c01910261c248af893107821bcc1158c28822301c44098827243227ac38487e300ba277c11286ef0f7e0b4422a806300e2017411288130e1204442dd8b7d1782010c078836f04c5044603887091026017411286ef0f16277c3f1801b022203cc2e88c230cde1f54405898b1312232c5ce8fa11e4e148c54249eb93d60dd40388f0f0e1220ac33385d10ce2010c85f805d0bf2144e3f184e90a2527ae1ba80711e1e1f8c00d88270626199c4f54ec5893a0f4a748c3111d212b9e57a8a7915ce29825efc7e3174e2de48718bde9d83) (ReplayFast.packedGroup 6 0x29645c18a868a6700542e3862d1e021b045848f69233605bc29a853291171b1434a876b19e6100c142875b0c6620069248d450f7b289454746c18b6a26e436087f08e931b143b88823050a1dac34a874919e6498a3a4c2850ed629843b58ab10ed61d243d5c01b14591d263ad876b00ea028c0878acc8807208c20147438b8e26e2362c77110461dac14292e115e62bd44db89e9141a2b845308a4714f2085c12a46c389fa293a346c9b713d228345798af5003629845168a792242416c558467b94b231a454346558e261af207acfed01e9167632a90ff0b3a30cc0688a1e850b208c142466d8c5a37aa2f8c1fb03b5175648b8dd48aef18d489d45338fda19f2260c53315e90a16659828511763bfa142c77100ea1dac3ad86950aee0c3414287150be10a16260866d1e321fc45448af30baa0a12260c3750402278c26045778ee201d43b5875b0d2a399433686c315e639943368a890fe2175478c8cd7050b0a1453885768cdb0dac2f8caf30aee175e5388ab08aef1fdc4be88cb1c5d14ce6c28acc8973397c72d805c81f3152c07c4351936a040402e413f827e017218eca1b01660cfa0eac1f5258901d63b8876b0fc620b43ba8bed00ea3bfc3b8869503aa04fc2fe89170fce022c33683df02f507563ba8bed0d2a075402e901709ea37746f580710df60a2425c41d583aa0c74188893283ab1dd45f687730d2a1ef460d80710df607543f3431d8eea2fb477f86010bfa3cac87a87430c66190c6528e5706a201c42bb831d18350d4600c822f133d0c7604a80750fc61dc43b5875b15320c748648a64863b276468987d513162bf44658fa080eb01d418e842280eb1f8c57c80751dfe05043ba8bed0c021dc43b5863315e61d6c27a8747045a0eb41d583e7075e203a18eceff02821dd4897860109ea095e116893280eb3bfc0a087e30ee21dac3ba8f9f00ea20b2116c31b0639048e22c87aa81f332943d78c1e81c316e455540c18be2395426f401b8baa209c4118af5003603040388acd15622bcc3038563045a2a7c570812314c20ddc12b8313158203e453c853301c20ff47c190ab13120ebc54788ed061e373419f88e9024a02bc67e838d04f632f402e40e1803608b454f80c1156201c4566856315e6181c12b80f914f214cc5708af506262b040918a61141a27a44db86330c7218ec2d480c901c227046588a8f21760d443cc885a86a3227c85d835112ed14ce57a8ae1141a27a44db8ae90c4a3fec58f8da3209235c44c4847707923e4c50a40f980362b841168a9f01822ac40388acd15ea095c1898ac10246298457980f9061a006c570822d153e03045588071159a2bd41898ac11a82181c8558a8f0802424c3258dce862718d456a8f7884af048c530837715ea0304558801b00e22b342b1822d153e2b841f383ed25c22e9c54780c901ce2b0423e86350b462dfc6e5412395ea006c0608071159a2ac457986070ac608b45708a0d13d226dc618897d1196247c0188a7906e2048c1f383ed151e0c541af8dc301922b0431a925e824726dc5068af313d22bd40608ab1003601c4566856315c2181c618897d119600c453c897717123d344068ac101f318cc6e740c18b9e030453c80f914c2048c56681738fc62bd450689e9136e218404a8c891d59048e07c8a61018229e400d8ae10b9e28344f489b710462bd40918ac10ad218d41fe898b1196209c0188af2824729e41f78a6105f228344f489b7172a2e744ef40f98b9e02f42c8822d0182037c07c80bd06ee173c00d843f02460c447f28b8b00ba145c0b98345075e20042208af315d24bac6c78ad682e707f412b817300a1048e05e83770b9e41ac665874903fa017422d8e1500a103e62e78015002e0c4c3468e051fca080428b8b0081bf02f41bb85cf008a05cc64e8e11032a037c2d280f91e8a0c4c2338ccb138e0d0206fce1106ee173c64e81950d1a46d407c40c18182173c06f85331581037e4118af5045a2a7c00d8ae108fa165c060882716b22b3431a80df131631ec62d85d715d1037e57a83710036372c74240c19046173c1b887f102461b144098a61003608b433d8ac1202a2b342b4871515ea18d45c18a8f062a037c06091e0902702f493a4123904e208c56b801b045a19ec560843f153e2b8457a8123243218948514123845a006c2e783710fe22bd45798e8b15ae19ec560881319e6048a33dc0e715a1048e33d86330c6a048a409c9c11fee02c4621467b953e2b8423e8a8f07da42ac33d86050fde2b3233dc5690d023de47f7898b05ee247c63d85a3181237922ebc82315ea2bcc2e78b590d1a2b344e08533158218d42c58605215633cc5474533a33e373a272ce8b13663ea43a843919d122622116c9f11046291c00d8ae1072229e410b8ead141a27a44db8af525c208b412a8cf914c109565258fae845b0e449708ead15ea291c00d8ae114f2085c1168a0d13d226dc56b8681207a1e5c3cc84c314c20c3c1bb853304aa2b342728ac10bae2ac433d83af067e0cf447480af20be33640318dfa8cf7181c2b18f830ff618ec4be8f2510b5175e1878aed199514ce4db89e9141a3ab4523839114f22bd49708ad70986298400d8ae1207a1e6410b8c0315821394566900700e113963408f791fde262c1818305119631ec1a7892f17a1130e17c88e6872308b45238ead0036)) (q (ReplayFast.packedGroup 6 0x346a014c45f08ca208c884866500523da21a0c15f04062eac2c8833f08be276a0afc34102be0d1228ac289218a1f6a263c30d19dd057e3f2815f13b5115634c89de882f117c3674353a14e298a168c22d0fcd08f64128a608417085c4a38bbe83a3175c6184029808603ac076808f03a22bd4064893308e600a43618a5f163e29720e8c6fb0d2639dc8bd835506f608a4034c1ff04bd00a69708ffb1316074453c4027803616ec11e80270cca18a43168b6d1ed234147588590804f08f4413801b008616ec4118fc11e0202547238029086211ac026804f004e12848388d1b16da2b4459b863322f6082c3848ec1130e08a490c825f1eea01a41d489ef213e0b443e3898b131222fc5ce8f271b8e2992168cafb18d2299a105cfc1005210c4780801b047a11ac02690711a362b4459b917b1046022c7d48e8b15ea29845b68b371f8210c4780809504160dec26386e305a216ec93e42d1a58227ba105c827164a0d941ff8b5705aa2bcc4f787550f7631a2014c01b047a3c047e08e8b104e16ec41190bd0b561854325864f009a012c0ba8ca5082e1e242358ff70032082c01487f106a61f9a014c09500861fac22a8feb044e096c53089ef00520b841688755243214546348afa8a2b0bec1d883ed06562f1420e44559c8e02543928e4d0f3e1ec422a83a915e6486428a89ee8c2b412c838929c8a2b31a453042f1882e437c2358590847b16ec6c6801b008608f485e85ab0c96193c332919f194a3c0420b836b061a2f9c1788725046638044938c030ded0bc61139173059e096c0fe81f300a2116c076423d904e16ec00d8823047a2f9c5c582f10a2a1814314861512323f3c0b44919904616ec5f3882714f20c8490c8b7d1a1a2bcc57a87c1981e2b4c4c4461594f227bc3ea8af515e60c048048b948a2b3f045898f0085e316ec11e8da913b614541788f008a2b16ec6d489db0c5211ac2c882f1a3ae017211ec5bb0036010c3f58515233e16442c59109047a2d441788a930e490bc618692ab0c2a089c111924e847b2d6431490f90b762db40649109104e208c3f5804322220194031891918321c9417a864703fa00644f7823d04b60b845b187c105e201a43aa4b6394f248645b18be115f52d8e3128b631b6d306624c8a328a2b006c75984310c5214544ed8c190c9624643f34c198b7636345b68dd31e2d304e17c83ef1cf62c62604c69b24f9301e0ba83a898070b746914627a436189a5f4c6071b792e1e3848bce96fb296c5c58be71dc92b4e49c8b9d0d5a1fdc21f8ad294ef00fc53b855d0ba635fc2678431015e445408f4b798c96468a5a8c64f1f692d2e28b8ff6858f1b7416386d883030fcc0c04b3586d2332a593cffd0ff5197e058811e8cbb197432f4b1d8c1a358a58acc4f01da0d6c34e86f69613192c3278ca4960b1c1411586f48f771fcc3dd4b019aae2f2437a4aed8e06124c6308b0101de2bb2580c4930b7216aa25bc22b226605343818d2d22a2067c6528d57059e418c3e984b70fb52bf632b86531949000e303800293bb1cbc2f547bb8f7620ac4ee4aed9aae24c4076469186061a422e1c5ab0b4e03942e18d0e95cf126424d8c5c95bf355c3ed41998c7e40d200bc7bb1056486200ac0170332005200bd2b70332005a56dc5b10936169a55fc51708d52ad65f487971ea92aae7f0835c95471e5c5c34a4b8c76411a520c3c51ebd151e03a84b914821b2a18bc7090a8e292c4e88317061a010c08844b98d3612e206fc46f01bd2a563658d93040607ec3364a8d86d60c341188a8c95270c3439387e70d3a0172546c35d16f2067c0794a87861a2ce2542c9d500b929f62e7904a94e3072c1024a53875e1082527c7070495292e0a68a949467276c3f34a318196026c2bf90870209287e05b87e693c7319c6f68a1b13bf1a5c02e49d995a216424e0ce871b81055e0f181571da926d649f884518d5267e29882bd10ad267683988e7044e3a9a4aec5bf1772010464284930cd642f2497c3f31a4d000e48880031eb90cb617f809d0659055e3ee87e102ad226644c821e924f1a7434f8d1a92331b8c80849179dfe364a489c635215504de01b8137012523a62e4858f1c3602c2473c5bd1b9d22ee2b1891287bb007c1ee488b868e2b7a41ac8051f05182605086088b3b165c2ce4833803e28ca400c689124d1ff605b92ae8ee300645a8474993b620d2362c01916691a3e344868e85970b4416546c1862e3062206c143081917c618885f08d7b0c5470b4319861a35020a6cb1d016f0c5c0a6405d816e017209ec13d00b904de09b805c8287050c02e40ed81da0172056c0ad00b902c6058805c815f02bc02e414982920172045c08b00b9023e047805c8113022402e414d8632017203cc07900b9005e00b814c802b00540a640f1802a03c2079c01501e519ee80e8f5e8a67069c33e43fd817618b4609438d88061c541428eff0a660e343fe85b5157e1e3c568862d158e3c021c6c40320ca100c299828500ea1dd477f87710ed61d6c31685c70cda163c66f878f104602540ba838d15e6427c54c8afd0cf60ff42b48a568cab2a7c2f9d03915810ff656083fd0c6a20cc52c43fd87fa262c48f859c8a671c5435e44038e9219543b5877115e61a543b58eff00ea208c362874919e6100c14287750eb617cc336888b0a6517ce2f988010c6a) (q (ReplayFast.packedGroup 6 0x2f9a065c0cf01962c3a238cbdb1ce1111e4ed8cc2866b16d46888b4b0b210cce5e68b7b19d6249c127c6651e01043e043824e812f158c75040879d5a00a60148ab10f56021c53080a3141a26dc4f48a1d078a2a3c211867b1599021e0148ab1100a2ba400d8625012e1e2c043810f0d26330410692e10666108c1878acd098239942b186071e32382419a823505120b647f383a9101a3b2c3198a80866729e440292e113de11c41808b49076a232c6f7410f8f56021c53c810f158203440148ab115ae1fcc90c821f08462b347be8d5b2001087e574868300362bfa087c625172e2b5c0148ab1003618944ae8a9f089e1eac57486830fe648640438a47007a1ab449b893f171223fc25584730f8e18cc85e4087812e2f9c2dd8029010e1fcc90c809717ce0dac1868ab1003618943c58a8d043e1bd411592e309c602540878acd084619c45ef421f80361894546802923fa021c3f99219043e2ba456b8683012e2f9c1b5830d1562174454f8043093a113c033871f13320254418421f95d22b5c341809706d60c3455886250f16006434e89cb126212345c391fd153e266404a8c36810f025c5f3836b00521fcc00d86250f1636c434989e7010e080c2398f191582087c21884bd0d923ad47ea84c7075e0f8c3fc842312fa2b3448f8d5c843f00a404b87f306d63c648fe8ac117ce174433886670c4a1e2c6d884731436205c558849d06662e9c68d86c3043d0cce312869300522ac4402809707ce481c2118acd0c0e3f9c7bc421f81924adc2cf85ff123a2b340b9cb9d1ebd00a600d8625012e1e2c0148a6102e62b04498895d13b6330c0134173900a00a453080970b8e2f9c9708a790c4a1eac3c580d102e62b342b486351ef2262c465891f069e30442d141738c4a025c2e387f10052298460d8333013f21143f340298b8e1eac1e28ae90f2a201450689b713d2189436980970fe200a411f836f14f24b845288c89052e0954560809f117e3db410f8c13112e2852014c0970c4a1fc42eb8173159a0e141e2832115d21e4c3ca801b141a26dc4f4878b06f6111c6d88693198211cc1188dc5005210c456080790ad218d46ae891d123e2e7447682971d9a2c62439c92f16fe408a422c69d0d3e0172419c3f303524652097c4731ab904a606483e717f9041e067812e812f209c4c386fb012e2b5c57487812432277c54f810713c2113c6328ab0820f24fc47f8097020e2b044c38709148e277c54f87ab007a1bec56b878118ca190c85e8ab108e63832083c987012e1bec3c08107151e3194211410795d21eac4ef8a9f130e1c24523803d012e1bec56b8af324321e046328597141a27a43418ab123fa113c41889e11d4a24fc5a08307108a23fc4bf844b18a21fe476b8832812f2bcc4c386fb10462b5c4ef870915d21a0c90c89e9136e28343d58a9f148e2b3457a803d20aa1e543c9810712fa25dc4c08cf1171240144f08c531496090c0f081e70886216c4258837079218340d58129012e2152083c82315ea1eac50689b713d21fdc7c590010c1a182c41d884d1096219c58682430352262c439810693bf1c1c4c3c625049d246654992e28fdf396c3f783150e9a273c310912f02922bcc13d83ab02e60f3c53047ef8c2e1fba3a6c315139e1d323f7cb591836171c72d87e315ea1fbc27a8e8b00ba0efc935474d99e6396c5a181490d7a18047818ca521c61d323d8c5bb217a16ac32790de8f3f1bec6d546e3812a1b0a0b0c69b0fce276c74884f50932058437246c3875e131a35ac79d0ea517ce2f982c50bfa180429e8ca48be7051c5a241e58e16309a0efc2e307e21e54648410383be07941c28a0d136e27a4081860b0c1a387442584db114609bc121898913222544423873f1e6e0fcc80542439496215c79b8e36820728344db89e9191229e40f48ad703ca07741c2872b0fe60c84618897d12ee26044c1887318f62e244728847149617cc0a881ab1dc6465442a824104860f9c09291e702061a4c0648af106ca308c37d82330d963d246b383a88be739b42f785eb026618e46cf44478642208c57a882715e6111c56681730d6a49aa223c5db15d22b5c34185c70f7631244be8cf10d5a10fc2c8809518d227bc18a87ab078a0c844118af5159a1fcc50689b713d2006c04a8e4715de0f9c20083ff052e2a746528cf1117e247c17f82fd0a3e0cc43718605221230c4824828d19e625dc4c185f31712211c57486251496107c3ca8693161a06ac56b84470d851b8e2e3858b012a0f144118af5136e28344f487f30642006c723831515de0f9c14b88bf066231ec48f8cf1159a10fc67985f315d21b0c72b86931cd200a45708625153e2fdc56046c395d22b5c3dd89e08be7208c57a86950d362b5c57081e9148e0efc54f80270be505ce1e283210036108c36188bf0b8e2d6430b8c1b0dc605cc7238a4714f247141df878f132d1b8e21183210036171c5ac8617183605cc04a8e4714f20cc48e28cf303d21a5456b46c388461f8c57a8321141a26dc4f4801b0fe60a5c1f392e1062a306c30ace4715dd175e41189ef05f60c8450689b713d21eac57a83ed1706287414b8a9d06de2ac44658a7915ba33fc07e8ac1111630ea014c5b50bae00a470d8d1b0b1d175e2da85a90bae119422f8ad10cca163c0458cc28baf16d48ce85a8805300a42c889b92096) (ReplayFast.packedGroup 6 0x2bce3b488f11d312b764788df495a723c43b48ef880671da40194a938ed23b22547c8f11bad0ece3b488f107652a363b48e32800f23c4003483791e220da417c8f1105d2a2647887691619216e478876910b5215e3b488f110ad20f6478876910792146478876910a1016e478876900b520ee3b4883a90a71da442940498ed20122427c769109d21363b4884c90971da44254a6f8ed22c42358c6b114c129ae63e8e308cc315143304a3f8ed223c44d48a57147e2b145358a6e907323c441c4a0b95b22b8c3408a0a929b174c4a64a0b94162b8a3e7c7cf05bd2a068848f00919f1eac56685690c6a233a505ca91149235e453d49ed9a9e2a424accaf915222b8c56c8a7b0d02282a07cc70b0d3603e24a7c0150b5517062e089590926253c2d5869f0f990c764ed831c91e323c44f64a678e16124c2e085c294cb3a443f34a398c96239a360c36d0d81285e36686d10fca1a6434b878301660d0a508c77b1add283634b8cd6940f16cc6064a0588be02da4f4cb2f05062d3a478c82b13d10de634c869706f1114e1818eee885310a4478890308a61d7426f4a03a40e104c16e8df693770c34115917d06ce2f2c7f08927067d268e141827b028604e4275805092af018c03284e31bf524b687c89a2924705cc211855891c71b342188b6690b3183c6d0402d94c2196c54f401d8ed20074016885891bb11542c948bd827a0142453c0bd20d607f48b1489388ae162a3d8c4990f611da6508882b141901ae3b5806a8e6b08346a3452f8d2a28e2242ce8f04222f442978484801b1a6c00646b58d4213d4122928d17d91aae355860d0c16214a355c7fb0fee0f243b288528cdb01448848bbc83eb1b24365846703ea07fc33680508a0b07d40ff8dea837b13d411640558f061df495d400b8fc601b457c8b9d00da419c1dd87fb0a1a22f414d80210016235417d89ed07da14145f981bd02b2214c41d884b12ae24b435588ef1bae0152355c29b0d561cd43b446138b9216f45904119823204742e98044876f1e8c3a943178d2a37020e4c9ed13762c3a0e0c53d0ea904d60ec892280db011c49d406b8d361ad202acb9d186223541f68bf302b22c6428682fb11de178c309404790560bec5e183bb008e2ac461787aa808f2e7458c8c310a1a23541f68bf302b20bec1fc800b07762f0c282832b003e214c449884b012a18146888b73037a0edc02389e911c62b02005cbc3173a0eec17d806b00da002c5018a11026a0fb461884210c0a23745c48d5500a904d64118a1680ab34445028f791836281a005cb9d0016329a029c69b062d011e35581c080172e74303800b20ce0154029804711aa2f0c1dd82fb07da0cac2828bf3013a15d409a88ef10fa229c0e44a63861a41cc7b88dc2928f115c825859092771f8c54c472986d2230a2c2c5890b0a0d02361d2711bb61802078cceb16f60684078467b8d0e0c1c45b45999076213c43e883708523cd2201c0e706ca08cc2018ca48a8f380462b835e88df185c6c444038b7a2d421bcc0b10b21087e0a486010b3217ca043c1031532021c383846f0806257456b8af309824b8453c842313de38fc10f85bf060219fc46488cb126a262c394424b87de3de20b9c8090aee202a043c10302e62ac454c807100362b345798607215627bc125808706f205a41d78ed310690de6038801b1da61302125caf3153242ac4f78ae1148e2b5c00d8809207a0bcc85b898b14f20ebc5748c7b098e05a4822820d1db905ce0818ab1153201c42e8863313d226dc5068a4715ae1eac5668af315c225a434086350c7618e43038ac1072e082c10a885710960744970880702e5085610a879907e2251a105c765127647d20e8c1ab07922c9a0b9d0bb13de01c41b5831f06f2413c82183e719ca35c41d781692431040e38981730416040c34a824b0d85040e413820b02e6006c5f5837b00822a64531807114c22bcc5238a2d24d62ac45668ae915c2077c05183150ac6181c1e281d10d123cec4be82ff117e040c711420b82e6209c54c820b010e151c2118af30cf6298252ecc05200119ee5608ab10cf62b322a3d26b1531082e10587130d2a297403884230a8d29760b98827153229744f792631e0a49845c18a591227181c4894a5d8d2a33cc105c17300360dec5444173803601043898a99080605cc043820b00e2108c53189ef197e262c46585bf945a29e46268ac084172a640b980870e26100c00d804114ba298c2df8a4725c22ba453c8ae108e6082a531c7130d26312a52ec01b0e26100c26045778aee2d4a260d2e1098105ce389840302e609f449945f59ae62a9a201c5d117cd05ce34a84030e261b2c364820303f617d4231805108b2270c0b98fcf027a2eca0b9c01b104e1a5420187130d961b2410181fb0bea01040b987530a8614e42e884cc8beb01c450791a482e727bc0388e0721fa410c57983b51c5e2ac45668173119116fe2df85f50b4d1b0e34a8713080601c436586c912da118c22c86c2897707a41e28c3120aa2f744be876705fe0bf445f84bb1dbd09f6186827d13b5277e28a875283f307e40284987817a0d02371cf5f0dc63d72178c5b51ed216ac0d082f090631e2c4e548178162163a38fc45f04ad1b0e3a987570a7e13da33dc3c50c4b181c2ebc63505e5138e1d284bd88020ffc65244ab80ce018c33040cf9b92)))) (q (q (ReplayFast.packedGroup 6 0x2b5c063897d131648b458d83af156e03b42638d490289031e3dd80c91056014c0438823153215cc67888cb018e0774809836b0965166641580750b32248e4be8cf715ae1b8e043882b153e181c68a468d967a2a7a2ccc60700a620ac658896a889f113c2cc45d194ba3de203dc07b069516664118075105615cc54c801b15ae28b453c92e109822b0421180d113de38fc6db83010d0623244658ae9126a262c3c5892280eb20ac029808710462a642b987f3022a113c14e892b0df639bc5cc8473145a29e49708599098247f4560842300ea31144f7802915d2247c18083b51bde43022ccc0530df62992244c48905120ea214ec82b00360a72227ccd700a511160298911173a1b8a14ec7f310462a64043882b00a615cc08a8071059a181c2b186a7148e28b454f89b714f22b8410b803d0c120a7446489451c5e32cc8f341038366038c09040539056014a07bc44f13c1014e4118a990ae6014c07b842324d503de08182cc80a7021c602844501ee15cc3f98053059a28b453085630c0e028c62a8b54888b20ac3f988230ae61a3207bc0f7059a20ac081ca611056407c3d540f7905615cc21189ef010e01d44118a99021e11140368a60810f1fcc2e8882301ee20ac2b98087020633a434640f790561fcc2b988230ba2021c53080f70b3227ba5dcc2fb143a008c77989a88b33208c54c89b70036287451640f78fe615cc41185d101ee20ac0438423059a181c5608a610036166451640879772021a07bc82b0fe615cc6138423059a181c2e88c2914c230c41e2897d117e03da16dc2f91e7903de674905901ee29e211cc23904763ae416d8b2898531fcc2b98c2708460b343038a61186225f445f801b145a2b5c52381e91c45309e2e88823177220ac04347b9923a39c232ec7b90cb9306624d8b150b5d3056095883880eb01c4349842300e901f603e81550265304e0878c991715303e589885a9087136c229459998aa30e203ac075108644fc3cf429d87de158c4888b9d11da112c7ae857b0fee1fec44f809b053a16645b383031b452236413850690df0d2c4378104902316ec4118a99217a16ac31980c9196a2042141ca4b05922a22046c2230505014e0388053011906b644681ac980b20ac00d4b9b95f6212a563cceb0cd63212446c851111908be024890c83ab2e6c02186650c96193c1428ca505120d5411785f106f645540ea4a7781161f9a4f4cded1fb1270627b875483a70b4c0e94237839608da44cc69708661b22188c311204114263bd8508908701d44e04109a4461a4c37d81088e4f2294544465f82d600522f9c09d014a2b122f3cf271e4625f42f388b8800f001c44c452d841a032442141bd8c4214b40a08ef5037a17ca24ac4951a650de6232837917ad1536248855309990aa601f836d0a9a0144846845704c2088c88a865e84c3098415482628a9b11842a684ce8d9b0db46bd46c58e3a29da1a2c6a313d10a167e08ac71a210446393811084cb441440541158e2a1b141ba8201175e09940218115125641a48de834513b6305436682b308ba0a143c249c588be0b42166c82b15990996100871506ea098413282cd1d023e8c62c89c492b739ec4ad489790b6225c10e4bf38366037408d4ad19c1633ac5bd87030f4e2b92563cac715a12fb6701822504523a9c65280eb16d914d605b80ed1fb1132e23284cb099e14d480790fa930f173c1bb8986862f01d418b4b35861a2cd25d3c373236d169602e858e894716942da84a28fdb1fb42c8411182220efc021415f817a0dcc100815e855b119c5d34069855a01a25f5c2251b652fa602589fb05522da24f1c71106ce278a204c4091a392f7e0a9841e97b702fc22a8ed100a12f3660b8d57217232925e2c70f1c411b0e0a486c2977b043c5784bab8d2e1a6405741b7862a06dc6524a1184020d9c5088fd0974f1dec3684b979f9e0b1257ec1631519259657e89651ed106de20081b697171eec3fb43b995ee312456c425788be095c8e2428385060ee25c3c9ed116d2dfe3b1876110952df66528bc905aa17c25b9c7cd0b51296652b856914b12b2e14b88cb00612b16417884a8537113c5b886ad05362cba55ec94512922e744c690331496215c4254a2993522b145a28a5691e32af45658e8314511da656086351599114e47884528d571da435541c98ed207225b3c7691f65166647887690b31000e47887690005032e478876901952d8e47887691e7d090e4788769048512ee3b488f10975267e3b488f1133d0f76478876907b9130e3b488f109850956478876904a927ae3b488f113d5256e478876912b52416478876912092d5e3b488f11c392ae6478876915712d4e478876917d12d2e3b488f119292d2647887691e112d16478876919112a764788769153921b6478876910d90c8e3b488f106452cde4788769195529463b488f114a1054e478876902a52cbe3b48eea942b1da450a4b258ed237e2017c769005d15b6478856c964323c43b48c3c940323c43b48a0091a323c43b488d0962723c4792478d8ed223c43c6403191e21da40184a1d91e21da450e4b1191e21da485a46418ed223c43204b0f91e21da475e4b0d8ed223c466a48c78ed223c4463412b91e21da409542978ed223c414b4aff91e23c7a57dc8f10ed23cda093c76911e2049a0c3c8f10ed2061a57ac8f11b4d) (q (ReplayFast.packedGroup 6 0x191c853484991fa2cda323c52d077e2a6418a836b10561da43238ae91dee4c32323c6a71da50efe40c85c715320b341df8ec1105607043b48ac114c215a432391e122120c544e785a503e60232296c6a7105620642e38b510036009c1df8b790082003c56383ff038229848218f0d05a614b241fc06500c606da41acd6900a1206640c87f311192066415881885073b0c14148198a0e014c55847ff93de2a423deca9915f11c5e26d84d3158914fe64587570ea637ec29f84e286772ca41878be30ed60cec3a884e717651c56351905688370c546798b390d3e1a7420680ed22ee0d9203dc07f00f50a3e1f68add083621ec426828f1c791afe22a86bf13911b8e34c8693175644541b489e8882f1a5c20b468d85fe20da337c56d111d19ae3028b8a8cc3126c28942cd859a2b3a19dcfcf08ce1b3c19d85928cbf16c46cb465586860cfc100923686eb224c1ba4621816201741c145d5912616922cec5c50cca387a2ccc66b0fb514b618a84e30cbe0eb212ac3c504aa0be4720452b809e01342e48d9685bb0b740d185451949145655a864089cf0a0413d89a3194a139c54588bc898f1d9442644c1989e2c546a944b3974616920ffcb0911cd00e638b820103fe319c01c446d915a0b9a1dec31b0779113e14383a8888b355c4e9428785120a1a1adc35b1fc10f7641685c70d3629dc2c7438d8f3a1f6a1bcc1a11b290dd62c5858f08c202d4028421f807e097c4bc8225194a02c45f941bd8c4206f4116821e86df276c2ea42458d022f441638896837b18840de87ff04890556029888c80db30c45ea83c517ba39fc19887e105fa17b42f582f302aa14ac036432b85fa0bfc45f8edf11ca0f74198431f973a23b4814429d8b9a0de204bc0971565095e349806b0f3a14520ffcbab23790706014888c82c31c3c23285c50aba021c26781ff0081021e2e291091c3d01b6618897711ca20341f982c9078a0a0c42d887b15ea17b403e8f3b05fe04ca014c9b1105601b44118a9904ae00a404385c7063e070453c81610c2e0a720e0c08704ae208c54c806d170627bc18a89cf0fe600a418f8ac10b8e0c8472c832b071a18cc0e0836f153e0dd42c7847d059a2bbc1f38d3110190e3641180870b8e00a454c806d170627bc12b831f062a273c72c832b15820e345c98a9f0e4a0b343b4847d13a20dbc5168a470b1610fc6ae8e791ca50cae54c8ac102921da4195438d862a0c843f98b930d7a1da41b7858f016202d45778401194a01cc23641c19cb20c544e7882315320f142e383210fe618cc19586bd06de163c2c5874d016a2bbc23083e7080201444078ca50cc209ec3ad81c086df18148848c3110923bb2195c12502920224166858f0ad2181440c8c30863f208c54c8b8313de171c190802716f23964195831516a20c7c65290930d7a391c127432b94f20be41f78161172a181441f406d90462a6404385c7105601b467489f114f228b417c83ef136e29444ad8ac080db021c2e3882b10462a6412b8029153e009c560847d065629e41b787f106ea0b343b4856900da0c541c68f7907ce2b5c806835d0d0214b21c6cdf3059901b64f787bd00da26221bac61716b2306c3a68c9e8657009c41185c706420a7400d8996853b2a641f78ac1059a15a45bb8aca84af00a404387bb163225dc5c48257105605a636b882315323fec98683ef02d21da212bc9b100521eec58c897d19e220ac4b18ad682d329e41df80268053021c01481690e2a0e3434a81f482d3208c04385c700521e3c832882b078a2a645168a7925c22dac7fd4029810e05a44d88823153220ac5c189ef031a418401482cd078a171c00d8a2d136e291c57481df053a0b6c63d825685b706a41f98720853b0f144be898b18621fe4062860d16fd095e45f891f04ae39a432a42578d12291c4db8d111c3e025454f832b18b62a8c23b8b4a8053208c54c882b00522e0c4f7818d059a0f143028c3105e625f44bb863518f62e24560866f15d105a6043882b10462a645c189ef02d206362e3861716b2095c70d8ebb029105a64118a99010e20ac1e285c706421fcc16681690c0a30c441a8b9d0c6a28fc16d8a7882d32a6453c8161936e04565a280950b1d031e1f78254818b292c7618856810f014c7094075831a27f2029c82b0036014a038c69f0d3a02bc4fb4053810e01d40298071059a15cc21189ef0d36031441587bb0cfe2b5c69b8cf1110a1ab2038c82b018a2b5c062807500a61a6c3dd900112fa33dc371405390560314043857300e20b3406386070ac604542b98071059a014c1b585631056021c54f80750fca19fc7af83af17b22b5a063c57300e20b3430380c51056014c41181611ebe2e2c06383af06ea25ac0b484c082c320ac062857300e2248c166411592fa33dc3468ad6818f208c54c882b018a021c3f9857300e20b342b180530c0e01d433f832f131229e43f28f5f17160ebc35186a1067e02544618d1b16aa243c45b830113de2ecc1f38f79158216ec8e440c58fe615cc04380531056045406280750d261a5c34c80c706d614d456040c780ea1a4c14e40c58ae601d43498071059a158c4118a9910561a5401480870c6a3e9c4c58989123e11142ce40759056014c04387f30ae6208c54c8075089e16ec00d8599059a01c42118bc10c863c3c4f785a7018a058424c802913b6) (ReplayFast.packedGroup 6 0x2547238aef14520eac1f3826700ee1cec52f404d80da208c54c800f103220ac087801502e626245ce88270a0e1eec3fc83af171618144c5891f11960b342e3828b0e123a742c7858b012a391c51485690c6a03d4872804d0862272c09e81ce81eb019403183d31afa11cc10685a30d520344666404d8e1201340338488809b20ac4118709001e01b46be8ca5082a0894128844f009e11aa00ac819001e06341e0400f911a014c709800f1cb203d400a82d101121a6c0268827221212fc13f404d9cb203d40cb801581ea273c1d186a1002a1d5c21985c706e2164200ac0f5139e0e8c02680150f16003c036875b02ea3eac3bb81a30a0e18144118c1b1532431c2bb8d708347003c07a89cf074605d47d5830f0eee013400a878b00da3a7404a858910462d6417841758eb6273c0ba87771ada171c2c78095061e141c72c804d002a1e2c0368e9d10462a6451481bd168618cc358417581ea0e8c00785c7066903d600a800f073e273c18780f50e8a0ea415989f3166205d422d845f0f861e220bac5930b1605d453e40f5801e00541cf89cf01ea0e540d1845b073201421cac00f002a0e7c1b8c095139e0c3c02680150f1601b474e8823104e1ad4178ca99145206f61668823153218d45d0888d061e01b474e903b214d03d60078015073e273c18786a1009a1e2c0368e9d0d7202540ba8177017605bc1d4880301ea0a0428387430b0e208c54c813d194a06943198809131622fc81d8352827b151429c867c809b0054007806d1cb206f4026813d073d01362da89b90096013422b845f08624aec17841bd86e2396400a800f037a01441c98395073a0e7e116874b05a10e760de805108b644247e043958112273c35084eb137906f61b88e590b6a003c13d83950b1634440de83998fca08b4219928c872b003c2da8371072a3bb43f2822d251a10dc33285a6872b003c2da8371072a0f541e78399139e302413f439584f60e941d487e5045a4a345958437129d0dc62da8015001e01b474e87410e8a318c65882d107520cd43bb8d6d1dfe141c1ca860506e2164404a86c714c10e562da858b06e3115c013433580963eac66f42d58a3633b200ac01505aa08b43f2827b066a1d4458384eb0e86014219ac2d5045a0dc42188335168d0dc600a874705aa08b43f28dad0dca115c44687f31056139216ac00f1652005413d89cf0fce24cc16a83a7066a171c2d2858b06ea3fdc41384a0866b005413d910885ab005413d9109001e2ca44e781978112433a00ac00f165200540cb87e5133608b20cbc9cf02920eb200ac00f1652065c00a81bd939e02241d64015802a065c00787e5061e08b43ac84330b16173c8258e47180d00560cb8095001e01b474e86051f560b5402881bd05661ddc6b68eff074a0ea428387e5061e005472388230eb224b460e8a990d8e13f41ee41bd96522fbc3a98fcf07ae1f94350808915dd065e0de819705ab146c2888754832f003c0de8fab032d06f62c785930b961c7c328419780a2065c1689117049a26cc0d1c5c70b21065e0078051097e1f9434d8d6b04fd003e036800f073e0e840cd89cf1cb20524044813d12660cd40d1819710361ddc31789c31381065e03681971046270a0d1c58f0b26172c328419780da003c1d0839f139e39640a48089027a066c19a87e70d360e540cb8755224a0144158834304fd065e27b8a0f0a22164a03bc2f91fdd003e03683bf139e1a841ce800f08220cd43ac8433086e3f043328f68801f209c1df89cf073a1a841f3806d0a0e003c3ac87570f160cd43ad87c300ca065c0d184071532171c6b886050b16115c22d807706e1003e28383bf05aa06f41f3806d1d3a10cc278800f1532171c2c585910c0a02541eec4d1059a1b1c52b8a590c6a39447bc400f880e101400743bf904e0b4434d82d504ff09fc28343938b6a31da1b8c5c70cf90b5618789cf00da39646588cb3150a024c0cf82d5066a0dc413d83931f350dc667e8755224a3f3a19ac7b31ea50b563a78cfd1f9e14442878592837b01b43f1846f082a06f416a8cfd1f9e13b488141bd9cb206f428386170c0213d4168869b04ff00a4853406d903201b413f86170e9909fe0368819062a209c1df836b06e214b430a83351dda44bc13f433580da209c18a88190fce0f7426583bf06e20dac2968615066a3e241b281d7029210d43f6452d877e0dac0368371103211bc1ff8ca50a5a391c60d452d8c2e3c0a265c06d031a20621eec3bf22920dc41b5806d104e0c5440c87e70b961efc025894707ba1a643498c0d0e26052430a84cb07fe25921eec06d077e20641b583710b961efc02583dd20e2306a1eec3bf06d60dc440c85cb00da1efc025894722920c543f3846f0d4a05243838eed07fe0d5c00780931e06162484643bf80da209c40c83bf12e6172c3f8871919c50efe40c806d062a1f9c2e38b590bee1fc2036c82300d90446145811080db01b444643bd8d460ef2084c315139e3964076406d80da0efc4158ad71032171c37d8be71d8204221dfc029077e20ac53088190b8e1e3c1b58be70d6e33ca1dfc06d10562b5a0e0c82b149e009a036c6a710321fcc1668a99062a14b41df81c1105626dc5608a47123218d453081e9078a191c58c880f12ee0f9c5c488e51f4e01b43c58bbd0c0a2ca44e783dc8c8f121c3dd41c18382))) (q (ReplayFast.packedGroup 6 0x44414587091d3a1f5484f8031004e124c199878b102100c6446800924921fcc4118a9913de26a452b8a231452011c46880fd195d00b62e3865b175e009c560401b802a171c004801b0cb62ebc01a800913de208c54c85c7002a006c787865b059a0fb48ee805e803700544118a99111a00244f7801b005204441458e9d0faa427c016828b0b8e218430b86d71c8e265c64780f8803700542e388231532223400489ef0f1e419474e87d5213e006c016c2cd1ef2262c4c488cb008e2cfc50c401b8b8e0024430861716b2141418b8a34802b208c54c800924d6005400489ef10462a641f6801b0062171c52387ab153e00f40168e9d17ce1bec3fa91dd00be0b32016c7ab10462a642e3800913de0c0446780d110c202544374015802a006c026801b001227bc4118a9907da00c40228e9d0602291c560802d021e360c2518e42809b171c067403590c2185c64f8b58803700c401385c710462a64004801b009a49ac5f389190e4900c600a80310b8e00244f788231532014c4ca87f107da01a44058ffb101a1e2c31980350ed242f45b683971fea122c3a48fc10d46442431481f704f23f2c3a94069911a208c54c803100a6265400489ef148e2b5c5708969042a1a044db87ab076a0fb42e38015131626244c888cb18f62e7446a88471c3231249168f2712d6107c3f78acd0a1a18140d486ab0baa21b445481b90f2e09c436c838b08fe04aa029c00913de00541b58e9d0602208c3ea8fc506ee00c42e3888d15321eac4db8a4715ae0ed40268ac711162e54570841f05ca2e7402981a91e4e25ac3cb850d10d9013600489ef111a0ed44db882315323a743ea8ac10b7e23244658b9d11aa23844c58f2712d625ec20f892f1ef214340ae828e805300a444640318b8e223469091af005300a4530402d905616ec013801b0d2a00546c68d9720f6245c49286fb050a1fac2c24015801217ea007c1cd054500260aa8e131056013401886a700120054007810f00d222340148169158229ac016406d8e4e09ba034c00f021e0134018806d1d3a014e41182211531013600489b0806324ec446806d1d3a0fbc026898b1312264445f88cb123e2e74423806900a601dc85382f918620f147a88faf1702420414a82550c0a2dac10c803103de04543378e2480ef01b474e83ef009a262c465891f00d2014c00787bb1056043c03b4053801e1eec029806d1d3a0fbc40280150012108c4d28aad150617d40188a552112003c0048f7b084600540368cf9054901a60368e9d07de01344c48b9d131631ec0298009002a003c034808908462aa44d28aaf155a2a9c8fd87f70ff23fbc69f843b0c1a0f1c18287168113003c0368e9d07de01344c48b9d1632262c63d8015001202244d58a5b0cb647e2044c06d1d3a0fbc0268989173a2c64034898b1056298403bc18d0b8e31ec465806d1d3a0fbc00a8009001e261c5d78d2111e227340744069801e20ac5de404d8012003c4158ffa802b20ac034804d0012003c00a8d0d00da3a74411888d15323b943dd87c080d3013400a8009001e01b4411888d15323b9402990a8809b005440c8009104e141c4158027094e00a401640159032005400c869708be01344c390651b8a1c3400d404d8b6a005422f859113721a5c658904a802b3aec00a822d0b6a003c0268d1b0b1e01a402581791d7d01a60268d1b072601445268009104e09fa026c5b500122db42d585410b3a0bd200ac5b500123aec04492b7140e2762004c0090eb600543498819138a1e7a00ac009001e1eec446400980ee1a4c0368819002a013406f8c050012003c415810f10462a6444685c700d23a7206fc82b004e2654373837a80ef01b440c882b0b8e013400a80771cee006c1bd40778012003c40c882b021e208c54c888d0b8e013400a806d1d3a07046028069859a01a450c8e8314ad01a616680691f4e2b02034c2f90ae6262c4c48cf1117e247c5ce89ad0fee18140348bf1064610fc5228cd10b2901a61668ac9157632a45134009903220ac4138823001e185c5ac818d244649c436187810c8a1a74218800907a5013640c800f104e0c3c28385c700d20134166809f10c101a63ad87bb0d261bec54a404d80ee003c413882b10462a640368e9d00d21f1c2ed8507021e431c30280df009a262c48f88cb17221eaa06fc8271056208c54c806d0f8e26245ce850701ea206441585c7104601b400a80df001e386c34986fb0b4a07640ea8ec481eb34d40368823103220ac01384ab176e171c5d9819d1f62163a03bc8270a0e2064415806d1d3a208c54c800f0b8e3484034801501be2574609860d0c161f1c4c48b9d0ff225444c588cb021e0f1c57489b715821eac56b884f2032210c5af406990462a6440c882b00da005406f86330c6a01344ae8ac0809b20ac5608819105601b400a80df0f623da44ff8026802b206400a85c71e1d005640c8827002a01345278ceb16f6249c3328d10809b20642da87090516003c03680431056009c3d8869317da07d416a80690f0900564138819051601b4384800f1d3a208c2e3882b1532043c00a81731316232c0268693235e07d40218eb51b2e01a410686a905f2295c50c84fd1ec5013603688231532003c40c882b021e00540b9898912a22e7416685c7104e141c1458e9d0f762e2c3fc8605075e013433f87e50b1e) (q (ReplayFast.packedGroup 6 0xf3c1e8862908ce23746c84127837a055434481bb0eb606342da80ad105202243b08763066605e45bb85bf0ffe0ed41f485c10e222fe40af82010b0a0ab42c3845502ba010c1368079024e083412f82ed00a22a040a8817516fe15b47f8412787d21a2468c88c9119a23544a48389070e1cc413586e108f611dc09345c1831a0fa40aa81c104e2085c4648b4d11aa49ba2dfc155031a15440e08217104a05540c681bd0f7a093c0048b4c8aa31c442a8426d87d20864136838711ae232c68c41bb837a16d4056882901120d4c11081bb03df20943de41bb831a0be43b186a716ee1d6c1f780c7168a27ac14b81dd0376232c6f081550e422cec0ad81ef112228522ddcd0903c90cce19985b5802e14e641480ac8667021c05640b7816e0ccc7ed45118d261be43b886c889cb0df4279851111ed0a261168ca507860a2429c446f88de259c2728bcc8b3b1bfc34987a904520bac37a87db029a1b2224ac2ed13f506de18a8cf31d76125416281b707b61c6c1be848f1425161e34c8d1680db0b0403645858d2e117c3644577961e3dfa2a8c20117f21afc368454d8292024a2a5c1490599151619f833d118611c229cc149075914d620b805c8a5f336c50685348a5b1cfc28dc4d109e912de47289dc892b33740a4447199fa0b14007444595f6202a1acc70306b110268be8bcb0e0a08ac90380ef18060f0c1d480ec87b7139424a8ca4824f20dc093414f833a053a1cfc481089211c21aec4090f6e197460c423d903e08f200dc69f0d3a0c341b4911522a2006a11ec35d047a1a4c4129218847b335c11e435d950e08f214ec7bb1e4d058634482b90f21021e043839f0f060a72043c161010e1df45e2435791da1a4475083050e2e044218fc6070ac60c7a158c5631e0e3d7a10fcbc90889006e349801a808f1c0c18681f106c20d748998357033e1a4c34e8927194a1d2419f83ff096e011c3bf8d0a83e31a7c1188aaa808f0d9c6b28047096e446c028878707b626ea058c013092200fc2ae8dbb05da087c15881f10fb602c45f98d568a171c1411586608a0f16e458490d719490b6683982d906310b1e0da84c90cf9000636e82c7112e0004017433b8d2a0cea088c7e10221095e37c82568873158c5aa41078352041a1accdff087101de38a807686af0d5c1ac41af86d206ba18dc697063514163258ada8187012c06144fd8bb618c227dc5db09f513de2ed84f6829f176c0a742cd8c020b3227ac5f9059913ce2fe82cc89df4ae4166414982920b3209fc13f059913b627782cc89d7187c16644e98c460b3209dc13b059905060a082cc828f051c16644e789d20b32272c6570599138e32482cc89a7191416644cb8c860b32264c61d059912c630d82cc8957186416644a78c2e0b32251c4f30599125632982cc891313d4166448589da0b32237c69d00321264552446b87de2b2a22dc005090905c6349817084af1dac12b43b187622ee2227c5630c110aa62e682a8820f18dc083443994ce170221ac567146110a62b4880088471714336435b8e22269a1acc35906b5007e00f85f288231c3c5084137816e04da203c50b085110161b48a6287fb253426240cb96ee032a1eec3690d8900860108b568047008c5a443d980422cba1ebc5d30aa10f56027875e87a72c24927431b93b61b8a046c31b01190f063508494877f1c0c2a643b98d322df21d4c69d231d0e9e18a84e287471b044ce439f8b9a0ff2091c6fd02450e763d38d0687331a6c36a43978dfa13221cac5c919050e4e34d854a85bb0db416e403986e600e21c1c7750a5d0e0634c85f086ff1a7c6f3417f8d2605fa0a6c4310961040e01f85d3020605321b1cd5702610536115803f02990b7607382dc83cb17fc166414d829a1c2c8a881e520c62eb216ec22b22a20d8c3f280b70932463c16e85ae86fb180c166437b84460d8a0f2c22b029a07941308f751a5904c6382822b160a04c45e784390fca1aea1b5c7e50d3e08cc34e836a86ef1a5c34c80ec86e31f34596436b81da0d92038c7cd00e10cd610c8a8e8013002471543338012188218bc0090ca9025e004809685e300241dc42d580122e1a159c00925a10a9600489ec839300240e442a38012184a14ac00912b10a3e0048e5c851700246dc42858012350a13fc009148509e600489d684e300244a14251801237a2127c0091f59088600487d883eb002489b41d780120e020eac009070507060048a48837b002457541a380120dfa0cbc00906f906360048a7a82f30024550417580122b0a0b9c0090bb105a60048ab282bb0024517415580122b8a09ec00915b104462f585ef0312430a087c05d0b4a2afc2c840fd8012282a03ac0750dd903e62b48a3681eb1c744ba40e98e3a00fc2e98fe281bf002497840cf80122bdc5758b5b15b102b60048af08113002457b40778ea6139c3a84071815a024a034c83d12bd014e14083ff07b1013604284db09a63052023c22b029a1a4c555403599e60c5401a8093028632941ff83650466093c79685a8806b0c540eb8f1306c900c6004882c805b00246378ac280533a343aa40279d36202200dc7e500e100563b2876713162624546891f11aa056446d8c32801320644158015003600b4446800913de208c54c85c7004e1e3c84f87d51d3a41940188b95008e2982013c015003600b400488230052) (ReplayFast.packedGroup 6 0xa2c396800905761a4c37c8eaf06a5090e5bb8315097a3bb40a38ca5056e09cc42b83a716fe3f3c73083528323022440290ab0ffe0c5425e8eed028e329413982e9074e0ebc142878b001208cc16f410d8ac22ddc31a90ab0ffe0c5425e833306a60bcc1d783c916fe21e4121898b1312247c4768e890bda17ac39988ef010a04cc0be8191194a05741698369021a0cfa121c2c904850bce31a85d705e61fea199c635078a30c42eb82f3896e25da0d8c1b105af20a400b42778d3a126421e41b1905200940a28605037a022413b812703623294135882502aa1ef4004828b097a339c073815d0ce2169c23986750d120adc3b0876302d22ddc3ad82f306660b5c4624333a1761a242b187610ec60ccc5df83350722202219ac7630c7218ec02d885711522dfc0e183c9206602840d5897f130221544aa85e90e7d0cce2b18945157a18e474442f396ee1c3c36c8179157a18e467041b18eb600940a28277024e022430281bd00c603bc17981b109fa145c4128155011206f43de800905160c5425e836506be083419987fb12fa31ec8ff4333875e08846a58367046e1b3a0d8c17d0c0a2ddc0a881b102da2dfc0d284bd08161ffc3de8afb21750bce01280ef02fa05140448605037a2ddc1798151036205b45bf81a507ce12f41ae87ff0f7a0ed457d904885e71be43498277024e142427e42778c0a013c02584fd04ee19c45a842778fc61ef40448597037a329415b826b02aa0024344828b062a12f413983a5075e0bcc82487fb07e625f43208c7b1ea909ae3498276828b1814012875b094e18ac3169109002e021c0a28dd10b6216a47df8b5106ee09ac13bc6f9179909ae17a855f082e1644101904a828b021c0a2817502f2022441287bd0c6a20244c58989123e2e7481c8c3102aa0d4c1018de0828b1e2c0a2800903dd051665b921b13f1049e25584c900a1044e89f86de8157051c27184f2804b063401287e3049e06f43de80ab02d2044c08bc5390111044e1a982f916ee1d8c3b08221052e031c5a288bf1be23db40528b20804b09ac3f1824f037a1ef409380ab02d206345bb875b061e0ccc00b8089015a009430284ab09923f3c02882031bc20d0c0aa8009012a41241f483c90fc22dfc19a8d82804b1d6c093826b0666005c3f18089061e093c0de87bd015605a40c68b77004a330c0aa80091efe262c4c48c7b173a40cc5bf8d3f151d00963ad812704d60ccc0568017061e0094089809506860c44101835708e100960de875b024e09ac19980890ec602b400b87e3061e093c3de8385015605a40c68b77075e3f3c2ad8117028a32dc4b0851d004a055400484e71b4641240a483030c220eb42798b7f176e073645182b704dd05163f1824f0f7a06f4287845d059a05240fd83811bc208340aa80092115045e7e7855b0fc61ef4133839b004a143c1664025837a32dc28e81550012134434480251efd044e3ad812704d60ccc04480ad002e1f8c12781bd0f7a02ac0b4818d16ee07343088a150756099c08b8cb702aa00243448da31efe114c4c4842712a2044c39f84d10599045e0de87e307560c3c127843302260b145d989c3176e16ea089c30f074205040a481470d3207ec18881451a9a09dc65c833d022e044c028854f09a619f2219c7e30f7a06345bb84270d2e10cc218845317f20b346d181d3028e055437c851287570c3c3f1824f0f7a06345bb83a512ae0eac4e183b90292109c2298da302aa1be465b8431160107363ad812704d60ccc0568017061e1f8c1f481cd074a255c1d589c307720d5e0a0814900a2139c2ad845d0a3907361f4875b024e09ac19980ad002e0c3c13383571bc232dc0e68471086f0504724814886af09ac3f18089049e06f43de80ab02d206345bb835687d31d6c093826b0666022405687e3002e0c3c12781bd0f7a02ac0b4818d16ee0a8410182b51bc2099c1abc15500121a246d18f7f20920c0c182898b13120f2467b895116fe160439f8901105e135c53a433389624172135c0ad04d620a404442a185420ba46fd426d96a605e2135c7e30f7a02ac0b48607037a02b43dd8563024e0e145bb875b049e09ac004872f196e10fc1368b7f062f40cc1e4897d164e33dc0ad858084db1e5457d82430c763942135c24f0f7a181c3b18563031a2ddc3ad826b2092202c0aa83c91316262465b8b7f19ee232c4768691087e21e42c0807b0e2e3cd2135c7bd0ec606345bb824f2092202c1e4898916fe21e41ab413b8276079212ac4371ccd092631984f2824f02b40938353031a1ffc1f481bd1052005c04486a70016237c4c48825037702240c68b770f7a0a5c7bf88bf04a9049e2da818d0ffe0a9405581690eb6049c0568de11052209404483b5037a055434483e90f7a00247bf8c2b0562262c4c4860504a22354265838902ff04942794127815a08040e087ff037a05fc093844682ff06341f4815504e2232c4c587e31efe1ef20afc4cb0b51049e3ad8510815706340de8b770eb615cc19981790b6a02b4414808903760c840938693147a1be46f0817f0b0a364c75781fb0382276c02e815100f22a0418b9163142a05d47e7815d10ca03443ff82a5007a02ac1f4886e824f06ec05685b5066605e40c6875b02aa049c17b82a50aa207040af820303f6442496b815d049205d42d88e1b0b49057e2a881f51f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x71c1d7894502922f0c34b8c2f19620d4a026c7bd11ce057404487610ec62ddc02680d913163b0c13940d98ac6239c0ae868916ee33dc63d88b901b22d442d382f3194a123c13640d996ee16e41218178809b02243de87610ec62ddc15b804d0c7618e4139885719ee2dfc0508f5c809b0224303828b07fe158c3de834716ee34f46da8285131626241e2822118f623b48b985eb1b9a0704747804c812f20a40448155068e06f45bb86330c9a132c3de80091a7a262c4c48c7b173a23b40418169012e158c3038a411b9a17ac02681c523fd020e32580870b623c042c58e1b0abe395c94e4021801e0b5c086802102d207bc0ba8155010e05e431981bd00122102010c8250f7a05d42b08025001e0b5c4148089021a18cc0de87610ec605541a38b77001236d41778d3d13122e744a8903316fe285444a89010106199c010408382ea1a245bb8b6f115631d40e2821d106e0afc0418c87187d00860ba81551a7a262c48f865902f21c3c2ae826b1ce61ffc11f8d3d1316247c32c817913122e7481988bf0ac236d43b08763068e2ddc1fe84cd08c6010407d80d909020b4c1a9822105fa007c17f80210661036669e8989173a40cc5bf88691316247c2b08db50b462c7c04183f301b1043600781bd0eb6009402582d7105202243b0876302aa20943de8009041209ac3ff8315021a08440b4410d8ffe05d4043817908fa04340d842118f7a05d404487610ec605543448b7705de084413acbf502f1084604487bd038209ac3ff81750ec21d8c0aa868916ee1d6c2ae870f042211cc240848307fa09cc21f845919ee094413a8f7f13122e748198a15057620dc17f807906a61a6450442bb8ac206e40a286070af509d63ff87bd01121d843b18b7707e20fcc587885712ee2dfc5c482751f4e06e40a2421196ee055404487630ec205d43de82ef177e084415d8b1e85df252463d898d1f0209ca15dc7bd07e60fc42b080890ec61a245bb827516fe36fc42b42758f7a0fcc0448611079240cc2eb828512fe18f44aa84f500da3dca135c17502aa1a245bb8cbf1316262463d8b9d17ea05e4043816904a240cc184830716fe31d441742098f7a05d40448b770eb609ac04381690ac209d43ff828b07da08243088da309022dfc1848307105d09d638881750822088431284f50b0e22640a2426b82ea02240bc847d04121ffc38881750112161c13582210322161444c81690c4a13d20c8c17902ea06440a2426b8e22161c77389e314561a5c0b483af0c4a0512104c711197e262c4c48c7b00162efc1a9820d1dce37b42c391d083631a2436c8b1f085225141f38951074a09d427a4145829213ca086c7ff0d122ddc36c8b1f128a252463d83f107e625444c68f811f4e09cc54484f509e605a445284d102d61cfc13781b90292139c4e38416802f05d47d38c7d17e9003e41480170eb600940078693057632da007c829002e082434986f90eb60094135806300ca02244fc87a50f7a05140b4800f16120434271400f8eb600940258829002e1be4104869304d60bbc75780890362018c0078065196e34240a2816906a607741d384f50f6a1ffa177c75b004a20a400b86930df2082465b82bb16061bcc66d8a70857710c450f426b9aae3aa485c8ca50aaa38ec3ed42099052082400b410d821a05d20d8c829002e1d6c6f08829002e00943ad82af036209ac15d8cb684d700944148017055e018c0078cdb04d50436303810c84d701941ef83e5062a0cca0d8c1b10df21a4c5768c1704d6193c1778cb6866712f475142ef81de0bbc5cf846885df342c250845d097a39bc20642bb8df21a4c6ab8ea913f242e460f921b092e32320d8c6f9028b1a4c2c28a1e80cf32946ab8e4c809720a40a28555004a1d6c00b80670cca012a033c0670f4e1a4c37c89e70fb62fa4177404b904a005c3de814500ce01940128155001219c433c804b0576129c0d88e5707a50aee0de8025028a20940aa87bd0ce219e402581790d1202243b087630a3e019c5bb816904e633dc48f8c7b0576158c45c82df02ea0bcc5a981ff02b90bce0e28d59177d0b7e31a865885772ddc0de81450a3e20943de80890ec61d840aa816904e631ec67b860500120a2c00b8025024e0aec1e781b717ee05d215dc0890f7a2ddc1a98221050a41241f883f30c82215c7308b7e809706f40aa8689104a1ef400480890ec21d8c00b81450aaa147c302802516ee1d6c043870f02d20a2c139831519ee012c255812705760d4c110828520920f9c1f98d5105be0fc432086cd1872057216fc51f00ce2ddc3ad81c103be1c8c32088570fb615845bf8543014a40bc26242bb8c0a080c1e781b7142e20540ba843f012a15842c0404b8c0a0a2c0b4870f0a3e019c025856311720aec20882ef0fb6150c26684c50082118c169c3691cc50aee04487bd21760d4c1108c3105fe0bf4142904912fe18ec1f8895500da072426d873e84e725f44c585768487158c3448cf718f622e45a981c516dd06c60bc8175032315a47d3863525bd05163328144821b06f40b48025021a02220a2c14503dd012e027804b09f905160a281b105ae20a4044817502d218140128347037a04342558127032230c43fd889f06a60ebc7ef87ff040612f440a833d0e523bb20c8c025037a022408681910c7a18fc402856112fa25dc67b82430ffe) (ReplayFast.packedGroup 6 0x1a041058353078a2ddc11083cb0ace1594427883702ae078c4a2898906522ad445f8b108417183c10543cb8d0223bc45b88b9128a262449b8977052e2ad48fa8b0e878b0f3430880a51e7500be29c8353027a022401783938ece0cb61e581eb188100be29c813d02aa1a0404483530fc20cb44c487bd128a2ad417f82fd005e2ddc1c9844908a2008c00f8b110c22264a1c9c539027a0d4c0aa868105f2063417e808916ee0e4c1058c3117a6231a1c9c6050c0e132c74982dc86c70f3430880a5171900be29c81750ac21ef40aa868101122ddc6df832d123a25144c48199209a215c0178251116e25f449b8ed9206247d4425402f8ac21a045bb82f905fa0bfc01981c90b3e0914224802f03d234045d4432d927224445ce815711de3b6481882ff004612b42bf406f8092212c486882f00de110c23b84a885df05046b682ee85bb132c2dc855d04ff19f40b384f2831f209429c816906a604f4044827f031e16f416e818d05f20cb438285c307262b9c007828f07890cb609e832d05bb14e42de808916ee0b7407381c102be181c25d418f8a7205a40ba85610f7a0d4c09e808916ee063c1b1818d05f2093c54e82970f1a27ac67b8edb0d0a07ac42c801e86c71e746b281c10a7202245bb905509761d6c30383f6865b07040efc539031a1ef40448b77049e130a0c7c539051e06f4007816902ea15843de8353027a02245bb827f03be09e40c7898909720704196813186da08ac1b18131198a38d225cc53902f20a3c00781690ac204f404481e9171e13b41928c4083bf14e40ba85610f7a02245bb81df02060cb63c6818c83bf05d40e087bd097224744c4853903d21584044819903be2c644be897719e222fc76d8bb10d660cb422481c8897314e461a808887271e74382839305ae0aea1fbc26509710f16179815e82070db4081427f904a14e41e28b7701120d4c0b4815d0f7a028c13f83f7168a06321fbc539001a05e41a9813d0112359424381c10ffe3e4417d83bb0fba31e213fc53902ba05a4007827f031a0d4c04487bd16ee028c5a242f58786052213fc15d02d20f145768353014614e404482f507ee09fa284c4cb162d0fde26583f6878b14e41e2808906a605a40ae87bd02ea409c0c643c58a722ddc044813d06a605a40ae87bd02ea28743ff83c5090e003a1e2c0a3078a2c644d7897d05fa0bfc67b88bf18722ea47c384fd8c22008a27dc79309b22f1c8d5873889db04f40b482792309135e2e284ce89ab0954026423785b208dc83944cd9d960df2262c4f509e6284c92b43718d4211cc1b844c1861e075c2a24061861a0d9c03044b78f3a274a03ec563122201f2258c22706c1124e10689d280fb23b42be807d1b990f061e08ca48907093c4054335862a0cd20c7c939122223bc0c786b2876f138c1db447f89b6072223dc4cb11cd11e618a912d07fe07fa223c55708c6111a238c6390a4e17aa22ec4cb0b4d035646582a5031a22e488e86870d0a035220bc16902ea158420b40c180662a2404289030181111e242851c887b124c3e98b09162d10e617e8896886701b47bf439987fe12f43d7849b09820e62214c939122223bc0c78b70884f1af4652441b89c63292034c0690f35105e811815c881b23243c588d522890926092824888170bf4346440388fe135444340078572001a1fdc1870f261ce21fbccf30d3e33cc20d869d07fe1004076917b0b5d0fa624282cd05df0bbc0a387a287571c1411286f487430d7c2c5439b9d163fdc3ab439189963a3427a438186be164a1b2c2bd0c810d7e1668ddb09e50b3e4228ad084ef09dc24c84fb0a7a169a086c4ed0219053e05e82ce806b0c342d989cf150a1ff4076848f006a024c0a785a886bb12cc0284357939e2a141a14101861a07cc08042cf88c21632080c22302020d8412d819f059e104a10ec63d04390cfe0048e3102a90cd651c84bd08050cce00781bd02f204f40b48279136a03da198c71113e90bd63038cf50871097612d825d0e3a010a179c6071a750bbe0a08265152e0522132c4890d421d4210dc3fb0f32086c13242d78d3e332215fcd3f0db61b6410d8ab884db16f4136426b8d2609ac74f84f4857716f4584809716e509ce25180c3038909be3a8824d090a0142136cb0907ed09ae2c28587028905fe0bf8d2a81f303e40ba42438b862b9c2d4421d88f2168206ac0d701aa0722108c693182d082603a896f024e13d20e2c1270363128c086c4d309e903666cb80bb1501025e2de8da8809b0504166404b890220ba007c00f015900963498b030dfe486c36440219c0241b41af400f804a06f4025800f05ae20a404487630042025c02c8169104a013202cc8e7010e16c47808b511c36169c87282f50aaa19f2026c00f0f7a00243ad802500960b5c4148021037a02243b1809711ce05743b08155009a016463d810d23fe2ddc0d8895501b20ed41f68cbf143a26441a9884718b611cc38d8bf903820b6c43641b192fe2634587880a81b313d4268868916ee036439f88a9057e214c02d83c905b504360de80250096003c0aa82d7105202240108763012e239c0ae87bd0012013402c8c7b18b611cc23d85a70b7205e206cc1c30a5901663b087630d122ddc4a9897d131609cc8198cbf1016202428f80590a522dfc3ff8a930e7e228c13381c304de13cc1d38bbf0372)) (q (ReplayFast.packedGroup 6 0x3645098877021616b2063c4a703d616c426584c4816f015405b88e8816b1c4425386950ed6268405b858508ce0d6c05a813f02ae163a05bc7110b0d02a63c1816f0fa1029625385b1099623a426240918ed61a540e0808702f2129c0ae8e53087e164c3678e4712da0edc2794081828e20fc00c84e480a701ac4b68dde8063085c0634021862a33cc75d869706ee02dc2a6401f89d20142003c8250062045c11087bd06a604f45bb801f0ae6014c3698021031a093c0ef82f9018e2d1414b81c113d633c4465870503c601ec040800f037a0a3c35683230f1a237c215800681032ddc08b8735018d008602986d316ee045c09e83530f7a08841d087ff003e0c540108175010207040f490550eb6003c3ae869b0f3a02443a8824d00ee02247558e8b221205e47cc820d014a16542e480db02ba226c66340a5812a0d2463883e7117e0a5a040c01f16ee045c09e83530f7a08841d087ff00a600840ba85731aca003c0de828f16323104191897d12fe25dc0f188df131222fc4aa88e5030204c40ae8099010218d42b48f791f4e0b243c9847f07f5020600f80a502f5008618a85b10a0a0cd45a884bd004232941b58fbd03a9014e3de8353027a045c5bb81550d0202040ba8053031a093c17c846b052e15ac4658c7b11562c92029c7bd16ee045c09e835304420e8406f808102ea055434087ff003e15cc04886350ad203d402981c103d2415410a89690eca0cac306827f109e0a0c432898b132222fc63d88b9108e31c445582ff015220cc544405382ea007c5bb8117027a0d4c11083a10ffe037c04885690c6a0d1c0aa8681047e0b9c02940f58ffe1ef408b860522121fec142876f04f625f44bb878b0f2e1e643aa88b91712239426882ff030e2032029c23f02ea007c5bb8117027a0d4c11083a10ffe037c04885690c6a0c541a381550d02014c0ae814301ea05e423e8ce1199e31cc20c887302c1050e58c880f12fa0f9c678834d22721ab207ac55d01220c543ad80f500ca10041bc834d0b2a115c23084f70526050c04940f58e3a15743ad87a30e2a1f6c176837480a7007c5bb8117027a0d4c11083a10ffe037c04881550d0203d40bc80530eb635b458c832d02a20dfc4be405386da0c5400f80530802038c0d9829f19260d240ce807705531f2433e40538f46014c38a8ca507261d441548e8b1b5d0e4e35088168553093441a40f58aba1c7401f80f5055214dc62f432b8ff62f744be832b12ed0b9e2e485c51b7e05740bc887308fa333c20c8c7302c31e6421c41098d4213da048c4a70121037e0aa811704420d4c09e8b77003e15cc00781bd0012037c1968c4106462d7406781e311be25144c481610725024605582ef0362109a040c15516ee045c09e83530f7a08841d087ff003e16c404082e703824154007809119e604248e442e796ee045c09e83a10ffe07ac0aa857308f20574173800f037a00241968c4106460b6c5ae80cf03c6262426c843285cf16c45a887a300a62c249238ca50b4e14ec5b241eb8b62129c265845d11ce13d416e8a1281031ef408b8b77031a093c0ef82f90436031c5a2846b13d6086404081eb079615bc57a882f115e0b9c7a588df173a1fe458e876510950f2e2d884a702290e8617d800b07da237c4c4880d1e96202c4f58181133e0af40f481eb08d90e4e4828d3c86ff33c462986af0d5a213c0f1844315ea102c45c41bb8a7206ea06fc53901bd033e29c80ce869b14e430a43458a720d12178c53905e10a2e29c828a850b14e414243498a722bba193c539169d00c629c8030864b14e41ef42a38a720f9214cc53907c50a0629c8786838734f48a38989038629ca13fc767098d098e25384f482d713ac3b683e880a71e8c02940918a7216c418a8b5116f21e8c65286bd07fe0a041d28109139e12840b5815f09ee02420f7c84b0e2e228c39e419980ea01320bdc4a70156355c0b185b10721029600f84a70156355c38280a50b8a15740c584d3194a08a417587d302f6068c13184b5233d063e17585988317129c13f417b9aca1c142e2855d1b76129c0558d5705ae05241d041638e0a3aa458282d70d3a3aac2a5410b821620820abc17b0cd213ca06dc91b171215a431a8fa7176206641648068813b1c142e2855d1b760dfc04e843c81631c0c2ae84d6814b17142ae8705007e02c4267846125760142051c73b0e72070c26d84530d5102765bd80eb1aad02263ce869b0aba1c0c4ef406f82c61abc6c382991519007e00f80ac805f14e40448e2d0d65007e09e818f02aa05a41a9802f02f209e40f788250a720554340808916ee1ef403785670aca007c04e81e3106e028c0f583930c1e213a051c3cd0c223c6a04ec8c116e1007e29c8b7701121ef403785630ac205d426585650ace028c2ba815d0546373c0c68b0b014602943b38765109a007c4358157043223241a683490316036a037c6810852064c1b188b71d4a3adc47d89450c1e24dc3b3809d15462dc40f1806e83df07bc29c868102d21f842148945154623ec0448b77064a30dc2bf87670eca33dc58843258a720bfc17e87e10d0205a40448b77014a0c9c192814b1dbe183c4be8ed900dd00be412802e865333c467b86b309fa15f2017c18f02d21ef40aa813d005e0ca21c9c567151e008c4258583127a47d2194c53906a602241c985390112) (q (ReplayFast.packedGroup 6 0x1b600386f904221a4c6ab8ca5039e0f0c6af89311f7a0d5400386f90d2601b43bd84691b8901b600386f90fb6053465b40318df21a4c2d88da90062193c2d4819501d64b9c02ac6f90d26378402a87d08063330c37c82110786355c2d88da90d26022c0478a811e0216a43318be880170134003800b022e0d4c3de81550442020434a876b006205d431a856900da05a4303862514821e2c4bb875111ca462a036cb77022e0d4c3de81750ad211ac0c686350ed61a541108385010e05e423e806d00ee057481c8dbf00be247448f83f1178623b44c580991f4e061c3c58e4a80ef100403283150d2a045c11085c90366038c64980bb069201dc295878b00a20a14061860514fe13da036c175010e05e423e85690c6a1a543b58c97070a01b43d18ca522121c543a8851f09a213c429e8079032240e402f8799123a23b40c340318d2a05545bb8117006205a42b1846b20c20632018cb77022e16c4679818d006204540e086290c5a0d6a040c15516ee045c0de800f00121a2458c897f12ee25545c4838f0d1e1ce45258d3d1efe0b0426d85dd10b6102c2f2407594ba2022036c6950f460932005c04d000e045c5bb83530f7a05543ff82fb00160eec46f8989064a02d41f68a25149632fc0b48f79153a27ac8ca841d188e00240ba809503ba056c170899f10961dac54082b50c16099c46c405982d2045c767815c80ab18b45b4405381060162026c00700da1a4c37c811716ee0d4c3de805301be03d4026817502ba138c528818d02160202029c06d022e0d4c3ff800b0f7a01540ae80750122001c029806513120bec5bb86f90d260fb465f89eb0f16077431386ec8123045c1a987ff001623245bb80910b6228740b4409196a2057c858818c80ab001c036835300ea05f408b87ff0016262446f82fb0f7a1be434980fb012201540ba81690ac20d8c1f68f4b144a044c65f4053822e1ffc00588df0f7a1be42ae80530c0a049c14583ed1e961e2c17089fa80a746bc0b485090f7a045c02983b102b901d608b83530ffe002c4c488df07760bec3de8b77000e01b406b80750c0a129c0b4828b078a0fb40c08f4b144a2874089d195133e222203ac06d1aae045c1a9800b11921ef400386f90d26044c0ae8143031a42e4652811706a6002c46480070df21a4c2aa8c1709a605d467f818d0dde279c03a86ed0462079424b813f17d208145b4411380da355c08b8353001623243de80070df21a4c07d809100aa044c65290b9031a050e2499082822705a40ba8561022e002c48e81790f7a3d1c4c488df036206f400783ed197e4654934879502a5035e6ab81170ffe002c4c488df11920eec3de86f90d261b4c3538d5f02ea45a40c683f51b6e420c06b855903762ed415c806880a7157408b800b1312237c3de85d307da28948ca86330a65013607a86f91aae013402984a70992049c3c1819d03be3292029c04d0086355c06f86f90d26044c65290b90346048c029819909e613d40a089be824708a481641138df21a4c2aa84d302c213cc51e814117d20142026cd570df21a4c2ae817b0aba355c37c8693022601041cb8d2f00a62fa40288141009a050c2794113a35e355c0898ca50b3a1f4c3b587830ef61352089d13309a60434112814481eb1be4349805501ea138c0a3812301560df42648112824706cc0a384e300ca1be42ae85d302460b1c33e822d0f0612ac0938eed080205bc1c684f906f903d602a86f91aae03d40ce8ca5035a1324093878303bf0ba433a87da835b355c34986f9194a037c0b0819983321be4349878306aa16620cec6f90d261554269816102f72fa4093416f85560a820b0c69309e613d40a0811282af355c06f86f902ae3294114859d0a261e0c75584c90099055e37c855509a6055c24a812682af1be413584f302821e0a07ac55d0ba6048c07a414389a613e207ac693073a03d206fc6f90d26132c60b80df08de03d40a380ab09ca13243ce876b04dd03d637c8693043e0a2206fc6f901be1a4c60b84cb0a123ef4652814701560df42648127227e1e0c7e640df894e16c43f4858a80ab28f425385c900aa163c6f088e9017607e2048c5bd1b4a2b9c0af406d800e024407a8385022e2ddc1a987bd02aa05a406f81750ac211ac0c68315021606f400780090d122c644be897f12ee09444aa8b8905fa0e3c4978f81101601b413383e7051a0e941d681410545042e18a86950ed60bbc1398c97097a329477681270155037e08b822102aa1ef41a980f5000e165c265810b037a003c0048689163204c44bf88df131225540c0880b10121ce41f880de82632e744a887f70e72181428d40e98aba03a2085c76b05de1a5426584f306fa18142648127091209bc13d822d0f1614fc1d683af07ce412408b40f58f7a02441a9815502d202d43ff40df8a521902063c605014902d608b800b1312237c1dd82fb16ee0f1450e83ed197e060420f8bb50f3206b2052c4cb036213d450984890b5e03bc86580ec8123001c04381170f7a05540bc8221012202940548175037a003c00486890ff209644be4091822e0884003808702f205541a98b77094e1ffc19282fb07da002c54e88df11f6262404a8f4b030232fc2c782bd16c600242e4847d016a0242054c4a701561a543b587a304ca0b42052c4a7010e07ac2d88f010996031c05284f50152) (ReplayFast.packedGroup 6 0x2f2c003426fa36a001a135d17d000d098e7e7800684bb3f4400342599436001a121c06310bd08d60318880845b018c185422393aa001a110cbb3000d02fe05f8006817b02f4003421f861a001a108c33d000d082619b800683db018c0f642058686001a101c30f000d029e03180a684030f3c00341ff8672001a0fec203000d07ee0fe800683f3080400341f383e6001a0fbc367000d07ae1b4800682730dcc00340b98172049c65b8025086e0d7a06cc0070b7a02f48da80d908ce293205cc0070ed61e0c1e8814101720c446944071800e078c3878039061e1a541c1823903d234bc0c18c210f46014409c807083d3001c3b58695192e0e0c71c41e58e1e1a4c0b081e5024e00920f2c0070e1e34bc7578fcf00a2050405c8311093d078e003831b1a5e0b4a070c007094e4b5a045c00706d20c3c8398dc301ce022c070414f800e204c59a82af07a2053a012c007061e00920efc75b01121eea012c2ef0049076e00387030036015420088b283b31c1426585bd048507560e58a1308b9073e2ad867c804b0b340128485172d072e26584f482c702ac6ab8162811b001c0f9808c838b14d40034177917625f209bc007061a05da08ec0070e0a137409b8d6d02b5037600380af01ba04720b6c4d3094605b20cfc007061a1c14023822b22fa2f2c9038fe1033e2c0400d90e882ef370c16c92071a3e039c5cf81768377102400341ad8c660b1a0d2c007017a2cd440982af22c5068e00382d903fd00064a480008343001c18688a70b8a17546c6822303e6108c176825c833b001c18688a70b622d446c68081067a0a64176825d0446089c1e9419989a6106a0b6c37d09ea05b469241838e1e34e20a1c5530f421f6a09dc03d03063a545b1412b825604ea078c0070b8a1c0c2ae8dbb13b60b3c04e835901e20aca09ac1350285065e42583b3088906565ce8e9683231a4c061418b800e276c09f809311ee07940ec8ae5034215220c3c0070996330c73a818713b616bc24484cc830f001c73a85bd08b9007e003892517b6007c2c9406b8df205840358e07096d06060038ba50b62162c087862904ed02de306860b109602dc02c4067800e1e7434d85b10a0a36345a88d6d00ce12648b3810e82f71e741fb4177800e0c648398231179202bc91d41718f3a1c1434d820881d71c143ce869b181624c47de82d722f60f6c07584ef0b52069433984f28023001c3ce81711ada1dbc05f84e90b263ea432884311c0e00420b8c00702e21e7434d87510ea6099475589db0756004402e82291252381a0b8c0070f3a1a6c0b789d506de0ea449884890e0a074c5b0416f950e001a0b0c0070d263aba0adc0070aba174c01c8373007e22c42678519050104de003855d0e06174c1b9803f002642fc1df848d026e02bc5f94153871a0bb43ce869b1aea1d4a0a7c0072212053c0284143800e157438185c51b76276c2538d8d012a4b5c2c5842303ee075c0c5846103ea3f2c27182ab15bd04ee00385c51b1a35b404441379aae455c6524135800e157438185c51b76276c45384a70316163c6c6809509c621140408423044a355c0ed82ed054e1662095c0070aba1c0c2e28dbb13b61e7416b809500ba44243bc89710719040e09384e3027500de00387031a8e08c434d80551bb2123401b8047061a138c277808909e6024c0bb8d6c8163001c023830d0aba1c0c2e28103008202c437883bf023644242c4877912e21f9c37587da8237001c2e2830d0aba1c0c04a869f04620f0c71483790cfa04d46114047800e08ac1b38046822b001c2ae87030b8a36ec186869b1a8e0154118809500ba04dc8848d6d0ef20e32081c007235e0c343818103017a0da40f8899882274634568410ba5ae001a07ac3011b3a0d2c0668a6e81c303845e440ed87d6402a026c0070ed61a541328a328017001c2ae870f0d2a1dac02689a107061b2c22c805103f602cc0e28137194a0b2c00540d78d2a030e66b80068177001c253826309121214542910a816f0c2441740b5800e02542ae85c508461a8c9148fe30f8a0c9a04cc50d16cd025600385c50ba9024657e87f8810711ec04182dd011f13246b640838b722d4422e815f0f46123c24591b101d9020600381fd03e644241ae40778a620d92036c007046e204a031c321000f001c05640598c161834425812b0f5901362558773088d00c63198130804b02ac0d88ca480171dac3d187da800f20940058025006201343de8007022e0d4c110816902ea2904312897d0f16247c09789f880ab355c8b440258062001c005802500c6065c02c91af008a0152031c025000e002c51e80310d260d6c31680b700b31ef45bb811706a605740ba8a510319015602c81b300a9016651e86f90d26355c2e48fe9036a1e0c028887717d219d44744025800e002c8d780310df21a4c02c8bcf0f4e1f0c01240598df2016202ac063235e1be40228055046a05c202ac5c90df21a4c5b4805503420e5202cc6931cae1f9c5028dc48063001c00586f9006201b4327807700b202044b381d5045a020c045c4011f1d020602c8007001600c403680770102020e5bb818d049e045c1a987bd02ba05a417c8a00810310044794059800e002c026803100da01dc1a980590ffd01de32780630df21a4c1ac85bd0366039415d85ad1946238c02281cb0236274c21281770551)))) (q (q (ReplayFast.packedGroup 6 0xed434085b105d202dc14590ab113e2c9c3cb86330c7625f44c181ab0b4e2a246788c7b108e09fc239841d0d5e090436e40b796ee045c10a896907da0ed434086050c1a182c2c5884b109e10fc062898b1312263c4c88cf111aa211c5c280ed03c221b457a8403016d012e08b800103821ffc09e87bd01f602ec0d18175034a05a44898033822e2ddc0ba856102aa1a043de820b042a1ffc160872b00960a2c855889f0f2e18fc4be897f12ee20f4128867b120e0c2401981c909c21124217404b822e2ddc0aa86810f7a082c0ba821512d21844426804b018f18fc31e8a888177045c0aa81c1042a0fb41da818d04e240f446488cb0f2e23544708bdf1a5500063ff8155027a1a043de80bb02d200040ae80c7031a03d4536817481eb045c00080c7031a1ffc1608155027a02ec0ae80f50f7a0fb41da8597099605fc080821b027e18141458173964e1e5c0d48640827f132c0e584f314263b2c2d741018aba0b7438e8194818f045c0aa813d0176000407a81690ffe0b040638175009618cc09f8279008605cc86681f7036213d4279848902ce3e24410810120c6329209fc55d0e3a04fc0cac605024e0a2c3b782ed18d904fe0fb821f036213d427984891f1204042588ca4820307dc0cd837b09dd012e08b8b7702ea055434087bd144a42b4855898b0ece1d94308891f04a2212c7388309060e012a063c1f7000202ec0aa813d01ea1ffc16087bd0b2e020c0218101018e04fc302812705161dbc0fd82ed0f161e5c3cc825b04ca1904113835102fa104a09fc0830996072c05284f3091204fc6b640c7822e055409e80bb01ea1ffc16080830f7a42b4855875b018d03d608b81690f7a1ffc1da86810562181c2b18f5f06120c1c14590ab12fa1e5c3cc863b19ee3d840e44001822e2ddc05d81690f7a1ffc1f683b502aa04f434080f502ea158400082a505aa0a5412889770c7e18f446b898b1e4e40cc1c3855904fe0b0c5444001822e158407d823f027a1a041a382d302f211f41058dbf033a18fc0008307048a07540ca8944800304f434088b5000220720eacb77027a1a0414d8bfb0489067656a8a2481eb045c05d81690ffe0ed40aa813d0d021ef42cb82d10b7a063415282b1099603d410d817f033a1814145889f0f2e25dc32088d3031234aa0cec5bd03a905fe08b818d0ffe0ed44f290ab1312181446a817e81eb157438e8013007e133c21883e1094a13d205dcb77022e1ffc160872b0f7a0fb41da8155027a1a0405d80f502ea15a431a8fef1ef242b48558295060e262c4c487670c0a07dc48f88d5034202dc23a817881eb2ddc08b80bb0ffe0b04162815d0e561ef41f683b502aa04f434085b1059235b40ce818d054a08640bc821b01ea179c31d8639151209fc30681ab164d03d65bb8155027a06343de87ff07da1a044f2829519c2262c2b8856f119603d210ccb77022e0a940c687bd0ffe0fb41da855d0e3a108c14682ed0fb61e2c14585591b06262410c88d50d1602da0cec1f7033902ee3ff82c1058a1ef40aa84a7002a088c04a401585d205d42b9813d02f2005431980ba802b045c5bb83ed076a2894856801521550ba625385b105dd0b1605e830b0b92042c8b182cd0b22110418842c1822e1ef4007800921810ab61568168832705a40c98178855b30b40bc4257822e1ef40de8009216d08263c58c10836f24bc57d418384060b141108bb709e5053634b8182817f02fc17d8783058102ce03086930df21e7412b89a1029a1bb2049c4eb09ce13d2015c20319e63aec34b83770292024c059878300560cac10481b680570c3c198802b06bd08e62d882c90cbd07e60fc8711066a0ab43c180bf04ed071683081d704720a8c2d882c905d207140fe865e86770cec2c9432d813e3c02190ca750e710b5e38284cb039602ac51d8d5705ae0512061c0c3062a0c6c34e81490701089638285b11b520b240878081044a0b5c3e5825e828f051c38191330a264bec2468148806300c469e42ef85ba0e42012c2ef004a049c100827b057505ae101816b05de098c15d905f065900d61018e5b006a273c087431d86420c74028827b07350d061d78210867b02f472783270cd50cee27584e904ee07f40284237852602ba003c237000d027e04f800686731304003406180c2001a19bc961000d0cd62a8800686630cc4003432f97b6001a01ac035000d0cb61ab8006865714bc00341018202001a16cc5b7000d08f616c80068037006c003406380c608f2087c10f000d0c9e5f28006864b0cec00343238a4a001a190c4b3000d00e601c8006863b1754003431b908a001a18cc3b9000d0c565d2800686232e9c00342b38566001a14dc06305350c3e2088006861b0c74003430b914e001a180c06310710bfe202800685fb0e0c00342fb88aa001a17ccb35000d09f613e800685d30d0400342e79962001a169c3dd000d0b461d18006816702cc003405d80ba001a167c813000d02be0578006859b276c00342cb8632001a164cd8d000d0b066c98006857b39bc00342bb99fa001a0d7c1af000d00ee01d80068573018c1ec42b58ef2001a157c9ff000d0aae4b8800685530f5400342a7865e001a151cc21000d0a8626e8006853f220c00342998e02001a14bca9b000d0a2624f8006850b12fc0034281a3b2001a13bc815000d07d60fa800684e7) (q (ReplayFast.packedGroup 6 0x3e9c4c588cb18f638c40bc8095011a07cc1de818d049e08347b14033822e00ec7c581750ad21e5c3cc80330fee1fec1e480348067045c5bb860d0c162134019403b82ea18d44be8977123e2e2443f8095207205e2019c15d02ea15a40194035822e2ddc0ae817504fe00ce4398a88805f045c003817500020e140aa813d0d021ef401a8169004a06f40078009006607044b48215041600ec12b863f0c7a00bc544403b822e2ddc308805b10a622a406381c2806705543de813d000e00d40008025037a003c004817502d21584340803b02ba21cc6df802f00662a22017c11702d215846df800f037a04f43408903005e016c5c5897d12fe33dc4aa832118d5016e08b8b770c1e1844426402f822e003c0de813d0d023e2c1e3897f12ee033c4aa8b8905221ce469e84ff005d00ce08b82b707e20664019403b82aa000401a8025001e001c0ba813d02d21ef400490a502f21c742ae820302720b4c0748013007e174c1eb815b049e120c03284d30a8610c425287db13223fa40a282e1108e069c0f98341084100d608b8b770002001c0ba838502aa04f434087bd0ae603840ae8035038205ac4b48215037a003c004805b0c6634f401d898b05b633c4037825680b7045c2538009001e06f40aa8681026213cc4a28167067e43440bc403b9a7a070c4c588a918f62dd402d4035822e2ddc2b9800702ea00041018155027a1a043de8025094e06f40078009006a093c2418d71087626242808b9d1f16024201ac11703ee06840bc8e31053e2512003c11716ee00041c28155027a1a043de8597000e057401d806d038225a410a803502d2158c303820b00ba01cc1f7821701da21344258a89018a033463f407396ee045c34085630c0e0174105821512d201cc076884d1096213c54488791202031431d898b131222e45ce88ed1b9a04440428243000a33ec26f407396ee045c4b4868107e62c3c544885b12fa260c42688f519ee31ec45c83c9035602840b28cd3010a116c121405d9d861e5c4c5898918f623b423886d880972ddc08b83f30c0e158c5878a8912fa25dc13f8cf711ca02842c085eb19a6101a01ac117027a1ef40aa806d038208544b4803b000e000410185b1059200d40c6903d0f16002454b804b05660174350824c806b045c5bb838502aa04f434087bd006a06f40078009010218343058073109618ec45181c28103045c0de813d0f7a05545c5825712fa18cc63d92dc80e7045c5bb860d0c1621344258a89114618e40e1406d822e2ddc01d80070002055409e86810f7a01b4039818d049e02040de800f00123dfc6b8843b1316262430685e111722e7434883051f161c5a040c299009501ce2d882c9010207dc5a882971fd6097403991091612073a036c11716ee08fc0ae813d0d021ef40b485630c0e01b4045818d049e02dc31d863901da039c3cc8d7110161d9c3b2898b1626213a073c11716ee181c076856310b62a2413f80e7200103b60e88116816f045c303856317fe26144c589890ece33dc45c8b9d1ed60c0c81980231cf9022e2dc81f716a23fac283406d822e05a43038563027a1a040bc8279055a064c73e814b0ece1d9467b81bf12fa40cc15c404b8b624424164858b1ada01442878293063900ee08b85970002055409e86810f7a132c012804b037a003c00483f307e204c44a289890a2a34f2003cb77022e00040aa813d0d021ef42de803b038225a410a806d02d2082c05b85630c0e001c0c6824f042e40f43c580090f2e022c13c80ed0c762a2418b884c81db045c3de8bff13162624465831f069e03248e4408b822e2ddc30385630d02082c045863b10b62a24426903301cf2c4c4be408b822e181c5ff8985131626243ad8c7b063e1c541b886dc800f16f41018155011607ac11e80e705960bfc0038045161204842d683e7184a08440da8473068a2c7c0de40b78002055409e86810f7a11ec05ac24f009501b60e08203027a1ef40aa80e1017a0b6403691630c52063410082ab04ee40f482f878b00122fbc29f80838eaa270c084403b822e2ddc07d80010406055409e86810f7a08fc18582d102d20634127804b010618ec31c80b50076000c0de89891efd02d608b8169027a1a040bc82790436216c5448891016a4b9480040b596ee045c3b3827f20660f244be82b119e20c0c0f68b70807704e4101830b0b7a157438e8013007e0a84267803b091635b41f08237023d020e5bb811702d20b440c680fb17fe000c4c4404b822e05542658025037a003c00480339efe005609889888003045c5bb8155027a1a043de87ff07da00040e08969042a012c0ae808302ea005431a8f79215a42ac4c589910eca183463d8107109a22ac544401581060004025804103821ffc160813d0f7a05540198169094e00540d8855d0b8a3f8c1648d6d0fae02d2041c11700020704025815d027a1ef40aa82150ffe0fb41da85970106063413880fd1192232c5ce88d511c2262c44f8d2b01da178c5b14083822e2ddc025815d027a1ef40aa8001038225a43ff82c107da0ed434080b702d2082c04186071ebe0a2c85589830f2e18ec052c84710d9020e08b81550ffe0b0400081c1009602dc2cb815d027a1ef410a83ed076a1a04041827901761d6c0528605051605cc85540bb822e4b9479340b7822e2ddc0ae813d0f7a085439587ff07da) (ReplayFast.packedGroup 6 0x2ddc09e83ed076a06f4007828f053a430485680bb12fe260c3c9863f089a09a40524011827a0004058821f0ffe019c2d8800f051e02ec21f809f0b21002e08b87ff0f7a00140ae8001000e0fb40c6800902ea313446488cb173a262c14e8f7902560042004c001000a02740218224800f00040fb81bb033d0016412811716ee04f43de800503820384003838500120634127800b02ea092c4c5898911962e744a8820f1f161aac4548013037a003c1478b8b1fde18343058305109e212c0f780a300ae2bea009c00701c200043ce803a8017045c003813d000209bc19e8327087e25f40de800f01fd002608b85c9017a000417c82cf075e098c0ee8629064e1654007843f0a45001e08b8b770b9203843de813d0ffe0ed41f681a5031a0a9400381750c6a3fbc12590ab215a1a0c342868713121d9c46a8058800f045c1f682d914422e52002c11700021c1407082c50616042c007828f05ee0b34302809701f10006412811702aa1ef40008007000a002c0b4800902ea18d4009811716ee158c19181c1002a05e416f847d062636fc48e892107e60fc44248002802b045c5bb83230d2a1cac31a86070ac61a9c387855d1a5e0bf40f480510f1605443128fa700ea0f1c4c48b6711da140c2f54009822e001c00581690c0e00141c287bd02aa00540de800f00121a2403a90011ae20bcc31d863912fa25fc1f3824f07de0fc467b89550596214439d815d038e08b404d8f5c802b045c5bb8007001605a43038563000a00043de81550d2a1dac1918c9701ae070411d818d049e0a8c10b801502f2005c3a8878b0f46360c405817d0fbe0c144c58c7b057d005e08b8155038205e40c682170d2a05a4509913f0d9e077400b815d03ae00f4123889d11360a9c5919074802f2c242de85ad01ca0f043e64015800200143b580d706461a54387855d1a5e053417e807104c601440eb830c8027003c00480748017001c00087bd02aa002c0de80090d12021c0bc80170002021c00281f90406036411c804f04021df40fe827703ea0cbc53480528017001400080070f7a055434a876b17ae05e400581750c6a11f4009878b004d004e0ba8695049a442419283e700bd002e002800103f21dac06c81c4800f045c3de8155000e05d4005801302d2158401281bd001e0024344801f002a05e423e8dbf17ea3ffc58f8945129618fc1f88911173a23fc586844b20661fe41e3801c803f045c5bb868902d2080c1c287bd031a093c2418d711b462624307861106062e744a887f90e760ebc1e38267109607346fd4015822e0004003800b002600940de800f0f7a00240aa8689061e078c00f802107ce0ffc40581990029008613182210282230c1428050803f1574387877b0956118c0a6833707fa2eec0a24013822e002c003817500021ef40aa8013003e06f40078689004205e45fa89451292263401840218e1e119405f833a803f009400540138002002c3de80a90011002e5bb8117000e05d400086a70f7a05543ff83b507da004c0b482c10e560c8c0e0801f0f1632fc82490c1131626243078611119631ec5ce88d516ce09c41fc800b0fbe09d200fc7ff0582013400040138f7a1ffc1f6800702ea00040aa8013197e262c4c48c7b173a2354160811716ee0ed4353872b0d2a1dac5eb817917ea1f7c44f8f2707f20e240ac80988027045c5bb87bd0ffe0fb41da800702ea00040aa878b00121a543b583230ea61d445eb81c104ce12140bc801f08fa10fc07084a702ba394c47d88f911aa2bcc124838a800f00043de8155000a00940de8689000e00ac05a40078f7a00040028025001206f40aa81f9038200842418e6b031900163ff82c1022e1ef43ff83ed076a00040aa86950ed60c8c06b81c1031a0a941388217081a360a000c11716ee1ef40aa813d0d0200041c2800702ea00bc2b48635006605a430382570e56004c0e08969042a082c02e80051316262448f8b9d11da40048198dcd0bd609fc0248a89120e061426f84810b45001608b8b770c0e05d431a856902aa2ffc4978f790506216c587890312fa25dc12888e51b9a17ac04284df000a090a009c11716ee00cc09e800702ea1ef4017863502d2181c12b8155166605e42ae8001070a1a0438e80130c4a3e9c03a83af078e0f244c589890eb61d9441d891f04a223b48ac887d1b9a04940428221026605f420b82d30829004e08b813d000e05d43de802f0c6a00cc0b4860704ae1cac2b48001070a0554340878b0f2e1e64009815d10e60e7c428883d10fa241c03e820b1312137c7bc8d9b0ece012a009c117000e05d43de802f0c6a055409e803302d2181c59981790e3a095c000820302720b4c0748013007e0a842e9818d049e01941eb84311ada2a5c5ff8fe9028602bc4c881a705c20a044238a528067045c5bb800702ea1ef4017863500020e140aa813d0d0200cc0de800f001234f44c48b9d1f161aac45481c280672ddc0ba87bd0c6a15a41c2813d0d021cac01a81c1042a00cc7d3903d131626244c7818d18f622e44768bf51d1e31d436c88ab02f20c04060814f025a034c1f9815d03522172019c13d02ea1ef431a85690f1600ec0198605221208043b7827b05762fbc09283e70bda23ac7bc403b840602f408591090c520804155824d04f60a1417c8082806b05d410187bd05320c2c884815d0066))) (q (ReplayFast.packedGroup 6 0x51c1198ca48033045c5bb800f037a05a42b0813d053a0fb4860897d12fe25dc4c1879319ee09a45c488471e5221640cb4017822e004c0ae8009000e07040ba8005000204f40b48025006e1ffc0bc8279076a00f421a80170eb635b479380bb0a4605444be868519e233dc1298ad2802f05ec00040078fc6000438280470456001c0fb804304c2049c0b14009800a0004009815d0fc61ef409e81690b2e14240bc8017031a093c00c81c1001206f400780f7126e24fc4a08b8910ea2284241813b17fd0026000869b0012126416687e68033045c00980170fc6093c0c680010a12010c2cb815d0f7a1c1400c81bd001e009c3ff82d70c0a049c5c58d7103f60bb44be89770f2a097c4658b8916c6083464d4027822e1f8c3de8f2317c242b4860818900ed00663f18001004a103c0754017822e2ddc00280010a1209e40bc801302ba1f8c09e8169002e06f4007828f0032070401e80f7041624fc5a0887511fe25fc70785211f1608ba00cc00104e609ac0dd80ef0a1612f200bc16f0001004e08b87e30f7a04f4002816900021b4c07d801302ea158400b82790032063412780270e561a6c3ce802500361ffc0e0802b04ce1d4c3ad8f23215a43040c4863d058601a2015c1170ffe0ed4152818d1c8a0e1c17188d711aa03544c48bb4804f045c127818d02d215843de813d037a003c14780290c1e18440138f8b12fa25dc67b88b9171215fc182801f10c6029a013cb77031a05a42b0884f1096219400f898b131233dc7b580a70afd006e08b818d0fc605d43de80010da61cac01287ff054a0ed400d875b1e463c9c85690c1031225dc31e806911a60b0c1c3401b80021e743828171031e066200cc11716ee004c0ba800502d2005c0bc82790ac203ec09e8019037a003c147833301ee3a941058c370c222d0403f80a712fe219c7c5883a8033000400d81eb043e1f8c3ce8d65004a05b402285471406038c0d981af02320d846b6823104ca02ba00bc117000a05a400981750ac21f8c3de813d000204740ef8015031a093c00b81bd051e00640138029822e2ddc14781bd02d2158409e8b8b1ae226144be87950f2618fc6074027822e06340e0855d00021c0c002816902ea15843f186050c1e18440138579015610fc22483fd0922123465282b7005200ac4c58989173a3dac3488f8b065100ae5bb8117049e06343de8bb5125e007c42d884b08a63c1c7c5402983ba2b4c97d8078804f05a400e86ac803f1ef40db8482803b045c12781750f7a24dc4a08b89108e120c5da892f05ca1e5402d8a888033045c14787ff054a3c1c14e4017822e000408e85d30aba1f8c3de802501121ffc6b681ad2159005608b80010e06047413e85d303d6006c0ed81f100aa1ffc0d980dd218212344184013822e2ddc3f187bd027a00140b4800106b211ec0ec85bd04f2063412781c108ba057c239849b0932039457387cd04da1ba400981bd001e0a3c4f0820b127e25045a08939108e25fc5ca82e520662e2c3f0884f0c0a114c0e584d1110d004e0008d570fc600948d89143081e1f3a008cb77022e00140b4818d007a10d42b087ff054a0fd467f8ff11192233457f8939122223f448482530a410026000879d0d36132c2d786f71d96074c279808f0ea50016412800500021be40b0823902ea00442b480bf0f7a18d4004818d0496262c48f802d22c60572008c00500021be40b09109047228f402880bf235e1a4c07080090022164c22f818b04b22fac0eb401180020014005c02500d500260008191000b2094002815d0f7a0044009818d049e005c08b801503720064009824f000a0634008800b04061ef409e80010b6203c40048c0902f2075c0de800f051e13ec14f8989172a120c5ff8a4b0fc20c143ca86330392169c26d844308e62784443893e802b004c127818d00221ef4002815d002a005e6818174802b004c00280010b6203c40878499002a193c2d340138022002c3de80050002005c0098175003a006400f8c23019203cc64380650f161274627401f800208c41f3840100be11cc8c8401d801633cc0058001090e003c0de80170f7a00440098175003a080c18d869d021e19c409e8593221610fc02789e1040e2d04102897f075e0bc200ec273025209aa009c01700020044005820300ce004a00bc1170022002c10187bd000a04f40008703008e044c2ae85c5022a01040ba83bf099e06f431a811b0c0a44242c490b7056a0aac6364011822e002c10187bd000a057409e8001004a004417481bd031a093c0ba80d1026a05e402180170382075c01e829f10e2232447d891d131204141a7820f18a20874497807b0426072200bc001002204d425380ab1aae0094007801d002e07cc1d592fb1d56150427a4017849e1ef400b8149030500760008705094e043465282eb0452048c12f851303fe10c42c94017822e0ebc131880f0c66024c0a240158932437c2d5401383020cb43f386291fed00460b782e7062a030c18d869d09d613a40a482a900a1002e08b8b770f7a00140ae813d0ae61ffc1da83ed00160634152801102ea313446488cb173a23544c58f271f16227c6958f790eca05645464011822e06341f683b5000216c40788b95173a2354793829d113e0e1c3ad879d0c0a099c014400b8f7a1ffc00581c1000a057400080b102f200440ba816f022e) (q (ReplayFast.packedGroup 5 0x45c5bb80010012093c3de818d000a05a40038607027a1b4c3ad85b50eba1d9c3b2869b0f3a003400982790c7218ec73e890f19ee2e2459188e512fa202c44f903300d2212c43c875109a204446b04013822e05a45ff831f1311002608b8005000e0024009827902d2181c0bb87f6802700240038013002f045c0ba8001008e1c0c00281690c0e1fdc4be8cf7123e31ac21f855d104a0ff409787bc80272bb40004009822e00140b480070c0e04f400086d30b6a1d740318d650f7a07040ef817904f2005c0098008802f045c5bb813d000a1d940b480070c0e057401e8e7d089e245413f88fd1bc5004e0f582cb073204da008c2791cf900260ba8c6b01b6243a003c117027a00140b487e30f7a004c0ae800902ea1584003818d049e034400b817904f200440de800f051e00a47f8860f0c220c1418180190382007407b4019800a05a42b08001047e1c140158022802305e40ba87e30f7a009400d80110381005e5bb800902ea004c0ae8007031a03443f1824f0f7a001400081690ac221cc09e8703002e00643ff8025037a0a3c7f88305060600ac018801f15f620bc4c5843b085a177a015c24f031a1ef44be89771196247c5c4834f0b3e08242414023822e05a47c580310572008c600801e8033045c33b8cfe802f045c2ae80010e061d6c2da81df004a054a003c117001205d4002801302ba04f40b480070382005c0de800f003205e413c8333007a03dc307893f168223fc4bf84af1f16016c4854019822e2ddc00b81bd00260574004800703821f8c3de800502d205d42b08873027a00b4228802b003225f44bb898319ee2e244238f2910160b945cd4019822e00143f187bd0002004c004817502ba05a42b08873000e070400b80190ffe1574381802d087e0ff424884bd091a003c3fc8b8b075e181411080ab05e900ae0098009000e15740008703005a10fc1fe8473027a00140b48449002e0a3c00781bd02ea15843f1815d0f7a0fc4015897d12fe25dc48f88b912aa2ec42cd859f100e032c0e3873a805b045c5bb80050fc61ef4009800902ea05740b4856110e6001c0e0801700320a3c00781bd068e04f4016802f006225f44c18cf7108e3ca442c82e5109500c608b8b771f1640cc656884a805f05a457d880b131633c467b88b90d6615fc03f81e1046900b600b828f001e004c0048007038205743f187bd000a05a40ba856110e604f41f8802b12fa25dc6788cf717621acc6358a8903ce016a015c11716ee0f9c00287e30f7a0004009800902ea05740b4856110e6001c0e0801700321ffc00781bd027a3e2c3fc8b8b195a2c3c1d786050a3e0e9c11080ab20be) (ReplayFast.packedGroup 4 0x15a209408b800300021be40b08693000a05a43de800902ea158400386070c6a42ac3ff800b057a3f9c5ff880d1f4e06341f3878b01660a1c4fc8e8908e61ee2005c117000a05a400387bd001205d4009800f0ba2005c1274007822e00140b4800902ea158400180010df20584093800d057a001c0c6800b001e004405c80ab02ba055c0688339005634d2008c1170016003c0de8007049e00140b4800902ea15843de87ff054a0ed479390c112fa25dc45c88d30e6e0e1a005c0010016000a006c1170006000437c8161024e00140b4800902ea15843498d2f00a200340c6801102ba0344009800f00561fe479383af0ffe050401080ab0512270c18c4013800600043b583230111004608b800300021be40b086931a5e01442ae87bd0ba6079401c82c70ffe18cc856875b0112003a006c00300021be40b086931a5e01443de800500c202cc02a839d001e040c00a82551a1201047cb4009822e1ef400080030df21a4c0028169000e093c00485630c0e3f9c405878b13f224c41574009831a165c000800301be061c3ff800f004d001e00081910007209408b8b7700120634003800502d21ef4127800d02ea092c5fe898901a2000a006c11700121ef40c6800502d2001c3038001001a26143fb863312fa2c5c67b8010801b)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h52 h56 h58 h59 h61 h105 h112 h122 h123 h125 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59) u188 188)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3200 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z3987,Z886,Z886⟩,Z1572,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3456,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1045,Z4078,Z1045,Z1045⟩,Z1760,(R u57 Z2490 57)⟩,⟨⟨Z532,Z3661,Z532,Z532⟩,(R u57 Z1229 57),(R u6 Z1914 6),Z2678⟩,⟨⟨(R u7 Z694 7),Z3878,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1426 u96 96),(R Z2142 u58 58),Z2800⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z3295 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,Z4021,Z925,Z925⟩,(R (R u32 Z1611 32) u64 64),Z2361⟩,⟨⟨Z434,Z3515,Z434,Z434⟩,⟨(R u70 Z1086 70),(R Z4110 u60 60),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1796,(R u121 Z2531 121)⟩,⟨⟨Z578,Z3721,Z578,Z578⟩,Z1269,(R u7 Z1965 7),Z2694⟩,⟨⟨(R u71 Z730 71),Z3912,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,(R (R Z2195 u44 44) u59 59),Z2835⟩⟩,⟨⟨⟨Z188,Z3333,Z188,Z188⟩,⟨Z952,Z4041,Z952,Z952⟩,Z1695,(R Z2404 u48 48)⟩,⟨⟨Z468,Z3568,Z468,Z468⟩,⟨(R u7 Z1124 7),(R Z4128 u56 56),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1840,Z2579⟩,⟨⟨Z616,Z3783,Z616,Z616⟩,(R Z1319 u122 122),(R u71 Z2002 71),Z2727⟩,⟨⟨(R u1 Z802 1),Z3936,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1492 32),Z2258,Z2857⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3390,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,(R Z4059 u56 56),Z1001,Z1001⟩,Z1730,Z2434⟩,⟨⟨Z504,Z3616,Z504,Z504⟩,⟨Z1163,(R Z4154 u56 56),Z1163,Z1163⟩,(R Z1876 u5 5),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3830,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1372 u123 123),(R u57 Z2067 57),Z2761⟩,⟨⟨Z849,Z3966,Z849,Z849⟩,(R Z1530 u96 96),Z2281,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z4001,Z895,Z895⟩,Z1578,Z2336⟩,⟨⟨(R u65 Z399 65),Z3469,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1055 u69 69),Z4083,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1773,(R u57 Z2499 57)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3689,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 Z1235 57),(R u6 Z1923 6),Z2682⟩,⟨⟨(R u7 Z701 7),Z3882,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1451 u61 61),Z2161,Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 (R u112 Z3304 112) 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z4026,Z931,Z931⟩,(R u1 Z1647 1),(R u112 Z2366 112)⟩,⟨⟨Z443,Z3524,Z443,Z443⟩,⟨(R u70 Z1095 70),Z4114,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1820 u44 44) u52 52),Z2547⟩,⟨⟨Z587,Z3735,Z587,Z587⟩,(R (R Z1291 u28 28) u58 58),(R u7 Z1973 7),Z2698⟩,⟨⟨(R u32 Z745 32),Z3919,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1478 u125 125),(R (R Z2219 u105 105) u123 123),Z2839⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3341,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z976 u28 28) u52 52),(R Z4045 u60 60),(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1701,(R u112 Z2412 112)⟩,⟨⟨Z474,Z3574,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4133,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1848,(R Z2588 u122 122)⟩,⟨⟨Z625,Z3789,Z625,Z625⟩,(R (R Z1344 u28 28) u59 59),Z2011,Z2738⟩,⟨⟨(R u1 Z811 1),Z3946,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1497 32),(R u112 Z2262 112),(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3422,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1013,Z4063,Z1013,Z1013⟩,Z1741,(R u112 Z2468 112)⟩,⟨⟨Z512,Z3623,Z512,Z512⟩,⟨Z1193,(R Z4158 u56 56),Z1193,Z1193⟩,Z1883,Z2630⟩,⟨⟨(R u70 Z664 70),Z3839,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1404,(R u57 Z2076 57),(R Z2776 u56 56)⟩,⟨⟨Z860,(R Z3971 u56 56),Z860,Z860⟩,(R u32 Z1535 32),Z2291,(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3237 u59 59) u61 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,(R Z4009 u60 60),Z902,Z902⟩,(R Z1583 u96 96),Z2348⟩,⟨⟨(R u65 Z411 65),Z3491,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),(R Z4087 u60 60),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1778,(R u57 Z2506 57)⟩,⟨⟨Z564,Z3708,Z564,Z564⟩,(R u121 Z1251 121),(R u70 Z1940 70),Z2686⟩,⟨⟨Z709,Z3886,Z709,Z709⟩,Z1455,(R (R Z2167 u105 105) u122 122),Z2819⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3318,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z939,Z4030,Z939,Z939⟩,(R u65 Z1670 65),Z2380⟩,⟨⟨Z451,Z3550,Z451,Z451⟩,⟨(R u70 Z1102 70),(R Z4119 u56 56),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1826,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z599,Z3756,Z599,Z599⟩,(R (R Z1295 u28 28) u58 58),(R u7 Z1978 7),Z2704⟩,⟨⟨(R u112 Z769 112),Z3927,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1482 32),(R u112 Z2250 112),Z2845⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3376,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z985,Z4049,Z985,Z985⟩,Z1710,(R u112 Z2416 112)⟩,⟨⟨Z484,Z3579,Z484,Z484⟩,⟨(R u71 Z1146 71),Z4139,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,(R Z2593 u122 122)⟩,⟨⟨Z633,Z3803,Z633,Z633⟩,(R Z1348 u59 59),(R u112 Z2042 112),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3951,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,(R u112 Z2266 112),(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3433,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),Z4068,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1745,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z521,Z3633,Z521,Z521⟩,⟨(R Z1213 u96 96),(R (R Z4162 u56 56) u60 60),(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1890,Z2643⟩,⟨⟨(R u70 Z673 70),Z3861,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1411,(R u57 Z2083 57),Z2784⟩,⟨⟨Z872,Z3976,Z872,Z872⟩,(R u32 Z1543 32),(R Z2302 u61 61),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3263 u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,Z4016,Z913,Z913⟩,(R u32 Z1595 32),(R u112 Z2357 112)⟩,⟨⟨Z424,Z3505,Z424,Z424⟩,⟨(R u6 Z1074 6),Z4106,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1786,(R u121 Z2523 121)⟩,⟨⟨Z574,Z3715,Z574,Z574⟩,(R u121 Z1258 121),(R u70 Z1950 70),Z2690⟩,⟨⟨(R u71 Z723 71),Z3908,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1460,Z2183,Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3323,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z948,Z4034,Z948,Z948⟩,(R u65 Z1682 65),Z2396⟩,⟨⟨Z459,Z3559,Z459,Z459⟩,⟨(R u7 Z1116 7),Z4123,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1833,Z2570⟩,⟨⟨Z609,Z3776,Z609,Z609⟩,Z1309,(R u71 Z1994 71),(R Z2721 u61 61)⟩,⟨⟨Z792,(R Z3932 u56 56),Z792,Z792⟩,Z1487,(R u112 Z2254 112),Z2850⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3384,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z995,Z4054,Z995,Z995⟩,Z1722,Z2422⟩,⟨⟨Z495,Z3596,Z495,Z495⟩,⟨(R u71 Z1153 71),(R Z4150 u60 60),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1866,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z642 6),Z3817,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1360,Z2049,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z837 65),Z3958,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1525,Z2273,Z2904⟩⟩,⟨⟨⟨Z368,Z3441,Z368,Z368⟩,⟨Z1037,(R Z4073 u56 56),Z1037,Z1037⟩,Z1751,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z526,Z3652,Z526,Z526⟩,⟨(R u57 Z1220 57),(R Z4166 u60 60),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1901 u69 69),Z2674⟩,⟨⟨(R u70 Z679 70),Z3874,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,Z2135,Z2788⟩,⟨⟨Z878,Z3983,Z878,Z878⟩,Z1550,(R (R Z2323 u105 105) u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3209 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z3993,Z889,Z889⟩,Z1573,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z382 1),Z3458,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1048,Z4079,Z1048,Z1048⟩,Z1763,(R u57 Z2493 57)⟩,⟨⟨(R Z548 u28 28),Z3663,(R Z548 u28 28),(R Z548 u28 28)⟩,(R u57 Z1231 57),(R u6 Z1915 6),Z2679⟩,⟨⟨(R u7 Z695 7),Z3879,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1427 u96 96),(R (R Z2143 u44 44) u58 58),Z2801⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 (R u112 Z3296 112) 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z926,Z4022,Z926,Z926⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2362⟩,⟨⟨Z437,Z3517,Z437,Z437⟩,⟨(R u70 Z1089 70),Z4111,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1797,(R u121 Z2532 121)⟩,⟨⟨Z579,Z3722,Z579,Z579⟩,Z1274,(R u7 Z1967 7),Z2695⟩,⟨⟨(R u71 Z732 71),Z3916,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,(R Z2196 u59 59),Z2836⟩⟩,⟨⟨⟨Z189,Z3335,Z189,Z189⟩,⟨Z963,Z4042,Z963,Z963⟩,Z1696,(R u112 Z2409 112)⟩,⟨⟨Z469,Z3569,Z469,Z469⟩,⟨(R u7 Z1126 7),(R Z4129 u60 60),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1841,Z2580⟩,⟨⟨Z618,Z3784,Z618,Z618⟩,(R Z1320 u122 122),(R u71 Z2003 71),Z2729⟩,⟨⟨(R u1 Z804 1),Z3938,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1493 32),Z2259,(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3412,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,(R Z4060 u60 60),Z1002,Z1002⟩,Z1731,(R u112 Z2463 112)⟩,⟨⟨Z506,Z3619,Z506,Z506⟩,⟨(R u32 Z1168 32),(R Z4155 u60 60),(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1879,Z2623⟩,⟨⟨(R u6 Z653 6),Z3833,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1373 u123 123),(R u57 Z2070 57),Z2762⟩,⟨⟨Z854,Z3967,Z854,Z854⟩,(R Z1531 u96 96),Z2283,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z4003,Z896,Z896⟩,Z1579,Z2337⟩,⟨⟨(R u65 Z402 65),Z3470,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1056 u69 69),Z4084,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1774,(R u57 Z2502 57)⟩,⟨⟨Z554,Z3690,Z554,Z554⟩,Z1237,(R u6 Z1924 6),Z2683⟩,⟨⟨(R u7 Z703 7),Z3883,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1452 u61 61),(R (R Z2164 u105 105) u122 122),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 (R u112 Z3307 112) 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z933,Z4027,Z933,Z933⟩,(R u1 Z1649 1),(R u112 Z2367 112)⟩,⟨⟨Z446,Z3531,Z446,Z446⟩,⟨(R u70 Z1097 70),Z4116,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1823 u44 44) u52 52),Z2548⟩,⟨⟨Z590,Z3739,Z590,Z590⟩,(R (R Z1292 u28 28) u58 58),(R u7 Z1974 7),Z2700⟩,⟨⟨(R u32 Z751 32),Z3920,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1479 u125 125),(R (R Z2220 u105 105) u123 123),Z2841⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3372,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,Z4046,Z979,Z979⟩,Z1704,(R u112 Z2413 112)⟩,⟨⟨Z478,Z3575,Z478,Z478⟩,⟨(R u71 Z1139 71),Z4134,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1849,(R Z2589 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3791,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1345 u28 28) u59 59),(R (R Z2035 u48 48) u56 56),Z2739⟩,⟨⟨(R u65 Z821 65),Z3948,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,Z2263,(R u128 Z2894 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3424,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,Z4065,Z1019,Z1019⟩,Z1742,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z513,Z3625,Z513,Z513⟩,⟨Z1196,(R Z4159 u60 60),Z1196,Z1196⟩,Z1884,Z2632⟩,⟨⟨(R u70 Z667 70),Z3840,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1405,(R u57 Z2078 57),Z2780⟩,⟨⟨Z863,(R Z3972 u56 56),Z863,Z863⟩,(R u32 Z1537 32),(R Z2297 u61 61),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3246 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,(R Z4010 u60 60),Z903,Z903⟩,(R Z1584 u96 96),(R Z2351 u48 48)⟩,⟨⟨(R Z417 u105 105),Z3495,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1067 6),Z4088,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1780,(R u121 Z2516 121)⟩,⟨⟨Z565,Z3710,Z565,Z565⟩,(R u121 Z1252 121),(R u70 Z1941 70),Z2687⟩,⟨⟨(R u71 Z714 71),Z3903,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,(R (R Z2168 u105 105) u122 122),Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3319,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,Z4031,Z942,Z942⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z453,Z3553,Z453,Z453⟩,⟨(R u70 Z1103 70),(R Z4120 u60 60),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1828,(R Z2566 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3757,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1298,(R u71 Z1988 71),Z2706⟩,⟨⟨(R u112 Z772 112),Z3928,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1483 32),Z2251,Z2846⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3378,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z986,Z4051,Z986,Z986⟩,Z1716,Z2419⟩,⟨⟨Z487,Z3589,Z487,Z487⟩,⟨(R u71 Z1148 71),Z4147,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1860,Z2594⟩,⟨⟨(R u6 Z635 6),Z3805,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1351,Z2043,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3952,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,(R u112 Z2267 112),(R u128 Z2900 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3434,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z4070,Z1032,Z1032⟩,Z1746,(R u112 Z2474 112)⟩,⟨⟨Z522,Z3641,Z522,Z522⟩,⟨(R Z1214 u96 96),(R Z4163 u56 56),(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1892,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3866,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,Z2117,Z2785⟩,⟨⟨Z873,Z3978,Z873,Z873⟩,(R u32 Z1544 32),Z2304,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3291 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z916,Z4017,Z916,Z916⟩,(R u32 Z1601 32),(R u112 Z2358 112)⟩,⟨⟨Z425,Z3508,Z425,Z425⟩,⟨(R u6 Z1076 6),Z4107,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1789,(R u121 Z2525 121)⟩,⟨⟨Z575,Z3716,Z575,Z575⟩,(R u121 Z1260 121),(R u70 Z1951 70),Z2691⟩,⟨⟨(R u71 Z726 71),Z3909,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,(R (R Z2191 u44 44) u59 59),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3325,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z949,Z4036,Z949,Z949⟩,(R u65 Z1685 65),Z2398⟩,⟨⟨Z460,Z3563,Z460,Z460⟩,⟨(R u7 Z1118 7),Z4125,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1835,Z2571⟩,⟨⟨Z610,Z3778,Z610,Z610⟩,Z1312,(R u71 Z1997 71),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z795 1),(R Z3933 u60 60),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,(R u112 Z2255 112),Z2853⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3385,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z4056,Z998,Z998⟩,Z1724,Z2424⟩,⟨⟨Z496,Z3613,Z496,Z496⟩,⟨(R u71 Z1155 71),Z4151,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1869,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3823,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1365,(R u112 Z2051 112),Z2753⟩,⟨⟨Z840,Z3959,Z840,Z840⟩,Z1526,Z2276,Z2908⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3443,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,(R Z4074 u60 60),Z1039,Z1039⟩,Z1752,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨Z527,Z3653,Z527,Z527⟩,⟨(R u57 Z1223 57),Z4167,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1902 u69 69),Z2675⟩,⟨⟨Z682,Z3875,Z682,Z682⟩,(R Z1422 u96 96),(R (R Z2138 u44 44) u58 58),Z2791⟩,⟨⟨Z880,Z3984,Z880,Z880⟩,Z1552,(R Z2324 u105 105),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3211,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z3995,Z892,Z892⟩,Z1575,Z2329⟩,⟨⟨(R u1 Z385 1),Z3465,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1051 u69 69),Z4080,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1768,(R u57 Z2496 57)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3668,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 Z1232 57),(R u6 Z1918 6),Z2680⟩,⟨⟨(R u7 Z697 7),Z3880,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,Z2154,Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 (R u112 Z3298 112) 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z4023,Z928,Z928⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2363⟩,⟨⟨Z440,Z3519,Z440,Z440⟩,⟨(R u70 Z1091 70),Z4112,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1798,Z2537⟩,⟨⟨Z580,Z3724,Z580,Z580⟩,Z1275,(R u7 Z1968 7),Z2696⟩,⟨⟨Z735,Z3917,Z735,Z735⟩,(R Z1476 u125 125),Z2214,Z2837⟩⟩,⟨⟨⟨Z190,Z3337,Z190,Z190⟩,⟨(R (R Z973 u28 28) u52 52),Z4043,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1698,(R u112 Z2410 112)⟩,⟨⟨Z472,Z3570,Z472,Z472⟩,⟨(R u7 Z1127 7),Z4130,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1846,Z2583⟩,⟨⟨Z619,Z3786,Z619,Z619⟩,(R Z1321 u122 122),(R u71 Z2004 71),Z2730⟩,⟨⟨(R u1 Z806 1),Z3943,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1494 32),(R u112 Z2260 112),(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3415,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z4061,Z1003,Z1003⟩,Z1733,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z507,Z3620,Z507,Z507⟩,⟨(R u32 Z1174 32),Z4156,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1880,Z2624⟩,⟨⟨Z656,Z3835,Z656,Z656⟩,(R Z1374 u123 123),(R u57 Z2072 57),Z2770⟩,⟨⟨Z856,Z3968,Z856,Z856⟩,(R Z1533 u96 96),Z2287,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,(R Z4007 u56 56),Z898,Z898⟩,(R Z1581 u96 96),Z2339⟩,⟨⟨(R u65 Z405 65),Z3472,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4085,Z1057,Z1057⟩,Z1775,(R u57 Z2503 57)⟩,⟨⟨Z556,Z3696,Z556,Z556⟩,(R u121 Z1246 121),(R u6 Z1925 6),Z2684⟩,⟨⟨(R u7 Z704 7),Z3884,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1453 u61 61),(R Z2165 u105 105),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 (R Z3312 u96 96) 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R Z4028 u56 56),Z935,Z935⟩,(R u1 Z1653 1),(R u112 Z2368 112)⟩,⟨⟨Z448,Z3545,Z448,Z448⟩,⟨(R u70 Z1099 70),Z4117,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z593,Z3746,Z593,Z593⟩,(R (R Z1293 u28 28) u58 58),(R u7 Z1976 7),Z2701⟩,⟨⟨(R Z761 u48 48),Z3925,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1480 u125 125),(R Z2221 u123 123),Z2843⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3373,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z4047,Z981,Z981⟩,Z1705,(R u112 Z2414 112)⟩,⟨⟨Z480,Z3577,Z480,Z480⟩,⟨(R u71 Z1142 71),(R Z4136 u56 56),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1850,(R Z2591 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3792,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1346 u28 28) u59 59),Z2038,Z2742⟩,⟨⟨(R u65 Z824 65),Z3949,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2264,(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3427,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z4066,Z1022,Z1022⟩,Z1743,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z516,Z3627,Z516,Z516⟩,⟨Z1202,Z4160,Z1202,Z1202⟩,Z1886,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z668 70),Z3841,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1409,(R u57 Z2080 57),Z2782⟩,⟨⟨Z866,(R Z3973 u60 60),Z866,Z866⟩,(R u32 Z1538 32),(R Z2299 u61 61),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z3247 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z4011,Z905,Z905⟩,(R Z1585 u96 96),(R Z2353 u48 48)⟩,⟨⟨Z421,Z3498,Z421,Z421⟩,⟨(R u6 Z1069 6),Z4089,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1783,(R u121 Z2519 121)⟩,⟨⟨Z568,Z3712,Z568,Z568⟩,(R u121 Z1255 121),(R u70 Z1944 70),Z2688⟩,⟨⟨(R u71 Z717 71),Z3904,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,(R Z2169 u122 122),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3320,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z945,Z4032,Z945,Z945⟩,(R u65 Z1676 65),Z2394⟩,⟨⟨Z454,Z3555,Z454,Z454⟩,⟨Z1105,Z4121,Z1105,Z1105⟩,Z1829,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z602 u5 5),Z3763,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1306,(R u71 Z1991 71),Z2707⟩,⟨⟨(R u112 Z778 112),Z3930,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 Z1485 32),Z2252,Z2847⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3380,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z4052,Z992,Z992⟩,Z1720,Z2420⟩,⟨⟨Z490,Z3591,Z490,Z490⟩,⟨(R u71 Z1150 71),Z4148,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1863,Z2607⟩,⟨⟨(R u6 Z638 6),Z3806,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1353,(R u112 Z2045 112),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3956,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,(R u112 Z2268 112),(R u128 Z2902 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3437,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z4071,Z1034,Z1034⟩,Z1748,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z524,Z3645,Z524,Z524⟩,⟨(R Z1215 u96 96),(R Z4164 u56 56),(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z1895,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3868,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,Z2124,Z2786⟩,⟨⟨Z875,Z3979,Z875,Z875⟩,Z1547,Z2311,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 Z3292 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z919,Z4018,Z919,Z919⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u112 Z2359 112)⟩,⟨⟨Z431,Z3509,Z431,Z431⟩,⟨(R u6 Z1077 6),Z4108,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1794,(R u121 Z2528 121)⟩,⟨⟨Z576,Z3718,Z576,Z576⟩,(R u121 Z1261 121),Z1952,Z2692⟩,⟨⟨(R u71 Z727 71),Z3910,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1465,(R (R Z2193 u44 44) u59 59),Z2833⟩⟩,⟨⟨⟨Z161,Z3328,Z161,Z161⟩,⟨Z950,Z4037,Z950,Z950⟩,(R Z1687 u105 105),Z2399⟩,⟨⟨Z463,Z3564,Z463,Z463⟩,⟨(R u7 Z1120 7),Z4126,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1837,Z2573⟩,⟨⟨Z612,Z3780,Z612,Z612⟩,(R Z1317 u122 122),(R u71 Z1999 71),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z798 1),(R Z3934 u60 60),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,(R u112 Z2256 112),Z2854⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3386,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z4057,Z999,Z999⟩,Z1725,Z2425⟩,⟨⟨Z501,Z3614,Z501,Z501⟩,⟨(R u71 Z1156 71),Z4152,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1874 u5 5),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3824,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1370 u123 123),(R u112 Z2054 112),Z2758⟩,⟨⟨Z845,Z3960,Z845,Z845⟩,(R Z1528 u96 96),Z2278,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3446,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z4075,Z1041,Z1041⟩,Z1754,(R u112 Z2483 112)⟩,⟨⟨Z528,Z3656,Z528,Z528⟩,(R u57 Z1225 57),Z1905,Z2676⟩,⟨⟨Z686,Z3876,Z686,Z686⟩,(R Z1423 u96 96),(R (R Z2140 u44 44) u58 58),Z2792⟩,⟨⟨Z882,Z3985,Z882,Z882⟩,Z1553,(R (R Z2325 u105 105) u125 125),(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3231,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z3997,Z894,Z894⟩,Z1576,Z2335⟩,⟨⟨(R u65 Z396 65),Z3467,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z4081,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1769,(R u57 Z2497 57)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3670,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 Z1234 57),(R u6 Z1921 6),Z2681⟩,⟨⟨(R u7 Z700 7),Z3881,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1450 u61 61),Z2158,Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 (R u112 Z3302 112) 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z4025,Z929,Z929⟩,Z1640,Z2365⟩,⟨⟨Z442,Z3522,Z442,Z442⟩,⟨(R u70 Z1093 70),Z4113,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1799,Z2541⟩,⟨⟨Z583,Z3733,Z583,Z583⟩,Z1277,(R u7 Z1971 7),Z2697⟩,⟨⟨Z739,Z3918,Z739,Z739⟩,(R Z1477 u125 125),(R (R Z2217 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3339,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z975 u28 28) u52 52),(R Z4044 u56 56),(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1699,(R u112 Z2411 112)⟩,⟨⟨Z473,Z3572,Z473,Z473⟩,⟨(R u7 Z1129 7),Z4131,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1847,Z2586⟩,⟨⟨Z622,Z3787,Z622,Z622⟩,Z1322,Z2005,Z2736⟩,⟨⟨(R u1 Z809 1),Z3944,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1496 32),(R u112 Z2261 112),Z2892⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3417,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z4062,Z1004,Z1004⟩,Z1736,(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨Z510,Z3621,Z510,Z510⟩,⟨(R Z1186 u56 56),Z4157,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1881,Z2626⟩,⟨⟨(R u70 Z661 70),Z3837,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1403,(R u57 Z2074 57),Z2771⟩,⟨⟨Z858,Z3970,Z858,Z858⟩,Z1534,Z2289,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3236 u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,(R Z4008 u56 56),Z900,Z900⟩,(R Z1582 u96 96),Z2346⟩,⟨⟨(R u65 Z408 65),Z3488,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1060 6),(R Z4086 u56 56),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1777,(R u57 Z2505 57)⟩,⟨⟨Z557,Z3707,Z557,Z557⟩,(R u121 Z1249 121),(R u70 Z1938 70),Z2685⟩,⟨⟨(R u7 Z706 7),Z3885,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1454 u61 61),(R (R Z2166 u105 105) u122 122),Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3317,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z937,(R Z4029 u60 60),Z937,Z937⟩,Z1661,Z2372⟩,⟨⟨Z450,Z3547,Z450,Z450⟩,⟨(R u70 Z1100 70),Z4118,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z596,Z3749,Z596,Z596⟩,(R Z1294 u58 58),(R u7 Z1977 7),Z2703⟩,⟨⟨Z766,Z3926,Z766,Z766⟩,Z1481,(R (R Z2222 u105 105) u123 123),Z2844⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3375,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z982,Z4048,Z982,Z982⟩,Z1707,(R u112 Z2415 112)⟩,⟨⟨Z481,Z3578,Z481,Z481⟩,⟨(R u71 Z1144 71),(R Z4137 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1851,(R Z2592 u122 122)⟩,⟨⟨(R Z630 u69 69),Z3801,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1347 u28 28) u59 59),Z2040,Z2745⟩,⟨⟨(R u65 Z826 65),Z3950,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,Z2265,Z2898⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3432,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z4067,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1744,(R u112 Z2472 112)⟩,⟨⟨Z519,Z3629,Z519,Z519⟩,⟨(R Z1210 u96 96),Z4161,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1889,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3854,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1410,(R u57 Z2081 57),Z2783⟩,⟨⟨Z868,(R Z3974 u60 60),Z868,Z868⟩,(R u32 Z1541 32),(R Z2301 u61 61),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3257,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z4013,Z907,Z907⟩,(R u32 Z1589 32),(R u112 Z2356 112)⟩,⟨⟨Z422,Z3501,Z422,Z422⟩,⟨(R u6 Z1073 6),Z4102,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1784,(R u121 Z2522 121)⟩,⟨⟨Z569,Z3713,Z569,Z569⟩,(R u121 Z1257 121),(R u70 Z1949 70),Z2689⟩,⟨⟨(R u71 Z720 71),Z3906,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,Z2170,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3321,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,Z4033,Z947,Z947⟩,(R u65 Z1679 65),Z2395⟩,⟨⟨Z457,Z3557,Z457,Z457⟩,⟨Z1110,Z4122,Z1110,Z1110⟩,Z1832,Z2568⟩,⟨⟨Z607,Z3775,Z607,Z607⟩,Z1307,(R u71 Z1993 71),Z2713⟩,⟨⟨(R Z786 u96 96),(R Z3931 u56 56),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1486,Z2253,Z2849⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3382,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z993,Z4053,Z993,Z993⟩,Z1721,Z2421⟩,⟨⟨Z493,Z3593,Z493,Z493⟩,⟨(R u71 Z1152 71),(R Z4149 u56 56),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1864,Z2610⟩,⟨⟨(R u6 Z641 6),Z3816,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1354,(R u112 Z2048 112),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3957,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,Z2269,(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3439,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z4072,Z1035,Z1035⟩,Z1749,(R u112 Z2476 112)⟩,⟨⟨Z525,Z3651,Z525,Z525⟩,⟨Z1216,(R Z4165 u60 60),Z1216,Z1216⟩,(R Z1900 u69 69),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3873,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,Z2126,Z2787⟩,⟨⟨Z876,Z3980,Z876,Z876⟩,Z1549,Z2317,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 (R u112 Z3293 112) 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z921,Z4020,Z921,Z921⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2360⟩,⟨⟨Z433,Z3512,Z433,Z433⟩,⟨Z1079,(R Z4109 u56 56),Z1079,Z1079⟩,Z1795,(R u121 Z2529 121)⟩,⟨⟨Z577,Z3719,Z577,Z577⟩,Z1263,Z1958,Z2693⟩,⟨⟨(R u71 Z729 71),Z3911,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,(R (R Z2194 u44 44) u59 59),Z2834⟩⟩,⟨⟨⟨Z187,Z3331,Z187,Z187⟩,⟨Z951,Z4038,Z951,Z951⟩,Z1693,Z2401⟩,⟨⟨Z466,Z3566,Z466,Z466⟩,⟨(R u7 Z1122 7),Z4127,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1839,Z2577⟩,⟨⟨Z613,Z3782,Z613,Z613⟩,(R Z1318 u122 122),(R u71 Z2000 71),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z800 1),Z3935,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1491,Z2257,Z2856⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3388,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z4058,Z1000,Z1000⟩,Z1727,Z2427⟩,⟨⟨Z503,Z3615,Z503,Z503⟩,⟨Z1158,Z4153,Z1158,Z1158⟩,(R Z1875 u5 5),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3825,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1371 u123 123),Z2060,Z2760⟩,⟨⟨Z847,Z3965,Z847,Z847⟩,(R Z1529 u96 96),Z2280,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3447,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1043,Z4076,Z1043,Z1043⟩,Z1758,Z2488⟩,⟨⟨Z529,Z3658,Z529,Z529⟩,(R u57 Z1226 57),(R u6 Z1912 6),Z2677⟩,⟨⟨(R u7 Z688 7),Z3877,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1424 u96 96),(R (R Z2141 u44 44) u58 58),Z2793⟩,⟨⟨Z884,Z3986,Z884,Z884⟩,Z1571,(R Z2326 u125 125),(R u128 Z3199 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
