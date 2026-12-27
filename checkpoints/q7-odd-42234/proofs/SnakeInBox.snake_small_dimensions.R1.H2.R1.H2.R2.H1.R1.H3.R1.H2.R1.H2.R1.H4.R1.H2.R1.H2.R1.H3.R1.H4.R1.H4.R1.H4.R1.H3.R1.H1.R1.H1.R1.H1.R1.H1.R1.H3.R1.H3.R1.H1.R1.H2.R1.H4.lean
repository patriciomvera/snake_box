import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2438848 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3457383) (lf 155655) (lf 155655)) (lf 56628003266595) (lf 5436448837) (lf 16712016041)) (node (node (lf 1433735) (lf 14228168788) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 121510599237781) (lf 141304224522429)) (node (node (lf 118207768879251) (lf 15033171985) (lf 118207768879251) (lf 118207768879251)) (lf 104466222637226) (lf 53332555817037) (lf 3277077)) (node (node (lf 14832378013) (lf 136352864600136) (lf 14832378013) (lf 14832378013)) (lf 4765294659) (lf 140202833862871) (lf 3375425))) (node (node (node (lf 1220741) (lf 3391859) (lf 1220741) (lf 1220741)) (lf 10920940892388331913224) (lf 6376005711) (lf 7449960551)) (node (node (lf 1543675923) (lf 17046741118) (lf 1543675923) (lf 1543675923)) (lf 401449) (lf 12617996332616565440534) (lf 140754603065566)) (node (node (lf 101715094462613) (lf 116558433779736) (lf 101715094462613) (lf 101715094462613)) (lf 4094074909) (lf 105181121531399715726917660) (lf 3522845)) (node (node (lf 10805829787) (lf 138552827412566) (lf 10805829787) (lf 10805829787)) (lf 1630279) (lf 53332689952801) (lf 3342663))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994520702001000833058) (lf 16040714439) (lf 110621361574202983892762670)) (node (node (lf 29139004465171) (lf 14362001415) (lf 29139004465171) (lf 29139004465171)) (lf 1387141674136010772) (lf 119311441666201) (lf 3219847)) (node (node (lf 50031738724379) (lf 11275124776) (lf 50031738724379) (lf 50031738724379)) (lf 1135011022429847708) (lf 139103053717709) (lf 3227943)) (node (node (lf 53328528777241) (lf 17046683750) (lf 53328528777241) (lf 53328528777241)) (lf 44535120453701) (lf 141302345474209) (lf 3227987))) (node (node (node (lf 1417373) (lf 1106053) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 5704933395) (lf 3080313)) (node (node (lf 117110136316053) (lf 10200743953) (lf 117110136316053) (lf 117110136316053)) (lf 136901614280873) (lf 9150593986187708924056) (lf 3178765)) (node (node (lf 1946378261) (lf 109963645616186) (lf 1946378261) (lf 1946378261)) (lf 8523341871) (lf 69825498701903) (lf 3473717)) (node (lf 29139809902627) (lf 7969930299079227113608) (lf 1612349146718330918) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3441003) (lf 548883) (lf 548883)) (lf 11678310534) (lf 630853) (lf 7449960523)) (node (node (lf 1695919) (lf 14630821978) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 118761551593620) (lf 140754468700348)) (node (node (lf 963853893275631750) (lf 868369) (lf 963853893275631750) (lf 963853893275631750)) (lf 104466155389082) (lf 68725718605909) (lf 3227927)) (node (node (lf 1302559) (lf 119860995244116) (lf 1302559) (lf 1302559)) (lf 5570617411) (lf 140202699612375) (lf 3506497))) (node (node (node (lf 73735) (lf 3539315) (lf 73735) (lf 73735)) (lf 128105521225897) (lf 6375989319) (lf 8523735143)) (node (node (lf 1812127763) (lf 10200743943) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 122060287959190) (lf 140203706269886)) (node (node (lf 101715631349909) (lf 10201382936) (lf 101715631349909) (lf 101715631349909)) (lf 68723570810909) (lf 139103322218715) (lf 3211553)) (node (node (lf 10671579287) (lf 14630600794) (lf 10671579287) (lf 10671579287)) (lf 56630151028807) (lf 12986944728738600452128) (lf 3457353))) (node (node (node (lf 7379454313395251101828) (lf 3506557) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12483674283) (lf 5436465225) (lf 909361)) (node (node (lf 46731190542357) (lf 15033171975) (lf 46731190542357) (lf 46731190542357)) (lf 103366442524820) (lf 123709622493337) (lf 3350935)) (node (node (lf 10404368998033204142098) (lf 139649252048936) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228341807) (lf 9298167940976811344028) (lf 3424553)) (node (node (lf 123705863954585) (lf 138555109113976) (lf 123705863954585) (lf 123705863954585)) (lf 12101532526851584983048) (lf 8302034753247350751392) (lf 3473749))) (node (node (node (lf 253969) (lf 1187973) (lf 253969) (lf 253969)) (lf 12685025453) (lf 6107586627) (lf 141303956185273)) (node (node (lf 7822230220957683957892) (lf 12080021521) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136351858458792) (lf 52232909905947) (lf 3293453)) (node (node (lf 4093911069) (lf 123157785346106) (lf 4093911069) (lf 4093911069)) (lf 105015844126878) (lf 52232909938719) (lf 3408183)) (node (lf 10773132750418740527108) (lf 8560262142083443753096) (lf 1908841) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (lf 57727112241189) (lf 14832738507) (lf 876621)) (node (node (lf 270353) (lf 1089638) (lf 270353) (lf 270353)) (lf 16040452263) (lf 52232641470535) (lf 69826438225983)) (node (node (lf 18143619768341) (lf 16912449553) (lf 18143619768341) (lf 18143619768341)) (lf 4094124061) (lf 53332555767885) (lf 3424537)) (node (node (lf 6375612447) (lf 136353669906516) (lf 6375612447) (lf 6375612447)) (lf 46734412161093) (lf 140202699579599) (lf 3195205))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (lf 8560118005452542083208) (lf 14027448523) (lf 8523735087)) (node (node (lf 82814444134824463330082835) (lf 12080021511) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 417811) (lf 123709622509781) (lf 141304224751841)) (node (node (lf 6789122479188201341064) (lf 139648178307096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100906021045) (lf 121510733455517) (lf 3457315)) (node (node (lf 14966579351) (lf 15033221216) (lf 14966579351) (lf 14966579351)) (lf 56630687948871) (lf 141302345490653) (lf 3244363))) (node (node (node (lf 237573) (lf 3408255) (lf 237573) (lf 237573)) (lf 4094009387) (lf 6510223433) (lf 663601)) (node (node (lf 83418980732527781374738436) (lf 868359) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228177943) (lf 136904298930377) (lf 3514795)) (node (node (lf 120407060603027) (lf 117659824472116) (lf 120407060603027) (lf 120407060603027)) (lf 516127) (lf 1826911) (lf 3162411)) (node (lf 1008894837687255184) (lf 128106595147973) (lf 9445746396616225063072) (lf 3408215))) (node (node (node (lf 385055) (lf 11275378728) (lf 385055) (lf 385055)) (lf 3288719399) (lf 51132995624981) (lf 140754200363192)) (node (node (lf 47830433718291) (lf 13422362641) (lf 47830433718291) (lf 47830433718291)) (lf 34638710399019) (lf 122610379350171) (lf 3244303)) (node (node (lf 6241624093) (lf 138550948364346) (lf 6241624093) (lf 6241624093)) (lf 4228259873) (lf 69825364418591) (lf 3522871)) (node (lf 810742502202318980) (lf 58829979607107) (lf 66527500755017) (lf 3440993)))) (node (node (node (node (lf 172037) (lf 3482023) (lf 172037) (lf 172037)) (lf 10920688686960707141640) (lf 990906280989769924) (lf 1024077)) (node (node (lf 1319057) (lf 16644087928) (lf 1319057) (lf 1319057)) (lf 3288719401) (lf 1540282755446358086) (lf 1720444884026638398)) (node (node (lf 1261021641035644936) (lf 92369177608216) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723570860085) (lf 68725987057693) (lf 3162395)) (node (node (lf 4228112407) (lf 123159664394326) (lf 4228112407) (lf 4228112407)) (lf 13758963909) (lf 9371954918370892693662) (lf 3162439))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (lf 58826892337187) (lf 13893198023) (lf 69826438324303)) (node (node (lf 84672462880915) (lf 13422362631) (lf 84672462880915) (lf 84672462880915)) (lf 1387141674136125476) (lf 123709622509769) (lf 141304157634784)) (node (node (lf 7969822190145161576584) (lf 116559507521576) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100905971869) (lf 139103322218709) (lf 3309861)) (node (node (lf 2214846489) (lf 139653010145376) (lf 2214846489) (lf 2214846489)) (lf 118211393167559) (lf 141302345490593) (lf 3490127))) (node (node (node (lf 1679505) (lf 3539327) (lf 1679505) (lf 1679505)) (lf 401453) (lf 1008921229322158224) (lf 24830951474)) (node (node (lf 117108525670547) (lf 16912449543) (lf 117108525670547) (lf 117108525670547)) (lf 170427658059798) (lf 9150593986187843240136) (lf 3211529)) (node (node (lf 837756402579759250) (lf 12080463924) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228341791) (lf 53332690034719) (lf 3309867)) (node (lf 2886000675) (lf 128107132035269) (lf 15570862244) (lf 3539287))) (node (node (node (lf 1302673) (lf 12483338298) (lf 1302673) (lf 1302673)) (lf 7449468971) (lf 1531270608053633044) (lf 1153058409375531192)) (node (node (lf 2080563219) (lf 14362001425) (lf 2080563219) (lf 2080563219)) (lf 11584825526706189451290) (lf 120960977551514) (lf 3522835)) (node (node (lf 12684861595) (lf 119860189937736) (lf 12684861595) (lf 12684861595)) (lf 175926021685280) (lf 123710025195735) (lf 3522875)) (node (lf 3154452519) (lf 13826097355) (lf 8121032745) (lf 3539297))))) (node (node (node (node (node (lf 286727) (lf 3506535) (lf 286727) (lf 286727)) (lf 6912532515) (lf 6241787981) (lf 15638012073)) (node (node (lf 1695879) (lf 14362001413) (lf 1695879) (lf 1695879)) (lf 11879702695) (lf 121510330671253) (lf 17181941980)) (node (node (lf 118208171548823) (lf 15033573472) (lf 118208171548823) (lf 118208171548823)) (lf 104466222637210) (lf 68725987057755) (lf 3326229)) (node (node (lf 12684861589) (lf 138551887888456) (lf 12684861589) (lf 12684861589)) (lf 5033730115) (lf 140202833862863) (lf 3408193))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (lf 101716168335497) (lf 7449747535) (lf 8523735147)) (node (node (lf 1812111379) (lf 1187847) (lf 1812111379) (lf 1812111379)) (lf 97318457409680) (lf 122610110881943) (lf 140754603065534)) (node (node (lf 101715631349911) (lf 117657945423896) (lf 101715631349911) (lf 101715631349911)) (lf 8389107765) (lf 105181121517887267174711324) (lf 3440927)) (node (node (lf 10805829783) (lf 139652339056726) (lf 10805829783) (lf 10805829783)) (lf 47833655337027) (lf 53332555735073) (lf 3375433))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616866) (lf 16040845519) (lf 16040706222)) (node (node (lf 46731190509587) (lf 14362402902) (lf 46731190509587) (lf 46731190509587)) (lf 103916265447573) (lf 136903762043033) (lf 3227907)) (node (node (lf 50031738740763) (lf 11275157544) (lf 50031738740763) (lf 50031738740763)) (lf 1135011022027194524) (lf 139103053717661) (lf 3309863)) (node (node (lf 6509830173) (lf 16643981418) (lf 6509830173) (lf 6509830173)) (lf 40136939708425) (lf 141302345441441) (lf 3375445))) (node (node (node (lf 1679517) (lf 139269) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 6107619411) (lf 25233924200)) (node (node (lf 117110136348821) (lf 10201735192) (lf 117110136348821) (lf 117110136348821)) (lf 136901614280857) (lf 1794139) (lf 3195149)) (node (node (lf 4093878299) (lf 116560715481146) (lf 4093878299) (lf 4093878299)) (lf 8523341855) (lf 69825498701855) (lf 3506485)) (node (lf 29140078338083) (lf 8560226109437932765320) (lf 1612345848116068390) (lf 3277149)))) (node (node (node (node (lf 548899) (lf 3309933) (lf 548899) (lf 548899)) (lf 1384489) (lf 761933) (lf 7449960491)) (node (node (lf 927837191354318982) (lf 15033171973) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 120960574849172) (lf 16980345020)) (node (node (lf 963857191877664902) (lf 1187946) (lf 963857191877664902) (lf 963857191877664902)) (lf 1548349) (lf 51133398294557) (lf 3277079)) (node (node (lf 2214846491) (lf 123159530176596) (lf 2214846491) (lf 2214846491)) (lf 1613893) (lf 122610245099679) (lf 3522881))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (lf 6789194545579406164104) (lf 7449731143) (lf 7449927759)) (node (node (lf 3422740499) (lf 10201653272) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 118761685827734) (lf 141304359002361)) (node (node (lf 101715094446217) (lf 10201415704) (lf 101715094446217) (lf 101715094446217)) (lf 95509714816837451367415836) (lf 123709890977949) (lf 3244321)) (node (node (lf 12819095707) (lf 136354072559706) (lf 12819095707) (lf 12819095707)) (lf 56630687899719) (lf 1585320401457250336) (lf 3490121))) (node (node (node (lf 237585) (lf 3539325) (lf 237585) (lf 237585)) (lf 1417261) (lf 6510223439) (lf 7449747505)) (node (node (lf 46732801155093) (lf 15033491552) (lf 46732801155093) (lf 46732801155093)) (lf 101167217803412) (lf 136903762026697) (lf 3416479)) (node (node (lf 10404369013426501156891) (lf 102266661453876) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228341791) (lf 9298167940976811278492) (lf 3457321)) (node (node (lf 725166411895472272) (lf 139654620758136) (lf 725166411895472272) (lf 725166411895472272)) (lf 12101532530700077023240) (lf 9445746397716005191840) (lf 3490133))) (node (node (node (lf 385041) (lf 10200743941) (lf 385041) (lf 385041)) (lf 12684992677) (lf 6107586579) (lf 141303956054201)) (node (node (lf 7822230220957885309060) (lf 12080783412) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136351858458776) (lf 12765570287955625001034) (lf 3326221)) (node (node (lf 6241394717) (lf 12483084346) (lf 6241394717) (lf 6241394717)) (lf 139650795946142) (lf 69825364451407) (lf 3424567)) (node (lf 11611218085) (lf 1663051) (lf 8121032807) (lf 3342687)))) (node (node (node (node (lf 9798992004) (lf 3408241) (lf 9798992004) (lf 9798992004)) (lf 26940786663433) (lf 14027432133) (lf 876589)) (node (node (lf 401425) (lf 868357) (lf 401425) (lf 401425)) (lf 16040583343) (lf 52232641470487) (lf 210015244632158)) (node (node (lf 18143619751945) (lf 16912621692) (lf 18143619751945) (lf 18143619751945)) (lf 8389107771) (lf 68725987057749) (lf 3473689)) (node (node (lf 2080595991) (lf 138552693194836) (lf 2080595991) (lf 2080595991)) (lf 11953832472922519257092) (lf 140202699579551) (lf 3227973))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (lf 8560118009301034123400) (lf 14027448519) (lf 69826438324327)) (node (node (lf 10134659219) (lf 12080701492) (lf 10134659219) (lf 10134659219)) (lf 3959840803) (lf 119311441764553) (lf 141304291885304)) (node (node (lf 7969714099905612644488) (lf 98967321215016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100906021037) (lf 139103053766861) (lf 3178789)) (node (node (lf 14966841503) (lf 15033253984) (lf 14966841503) (lf 14966841503)) (lf 98530627489893313900199942) (lf 123710025212065) (lf 3260747))) (node (node (node (lf 368669) (lf 3441023) (lf 368669) (lf 368669)) (lf 368683) (lf 101553310987325458780586000) (lf 7047094321)) (node (node (lf 83418980840616371454885892) (lf 1106026) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1396149972701069334) (lf 123709622395033) (lf 3547567)) (node (node (lf 120409073885339) (lf 119858847760436) (lf 120409073885339) (lf 120409073885339)) (lf 1040447) (lf 53332690034775) (lf 3195179)) (node (lf 2617548835) (lf 110514274869385) (lf 1908933) (lf 3424599))) (node (node (node (lf 647199) (lf 12080021509) (lf 647199) (lf 647199)) (lf 4228259887) (lf 51132995510293) (lf 140754200232120)) (node (node (lf 2080579607) (lf 13422960712) (lf 2080579607) (lf 2080579607)) (lf 11584834534455804051498) (lf 122610245001371) (lf 3260687)) (node (node (lf 85837127663781805736280084) (lf 139650460008506) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094042145) (lf 105784551419033653416149022) (lf 3359035)) (node (lf 1368103) (lf 12175256455500821782594) (lf 66527500754985) (lf 3473761)))) (node (node (node (node (lf 303109) (lf 3506545) (lf 303109) (lf 303109)) (lf 10920940892388331929636) (lf 1695823) (lf 1024045)) (node (node (lf 1450129) (lf 16912449541) (lf 1450129) (lf 1450129)) (lf 401455) (lf 1540282755446358038) (lf 1720444884026638398)) (node (node (lf 1261025489527685128) (lf 98966247473176) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723570860077) (lf 68725718556749) (lf 3195163)) (node (node (lf 6375596055) (lf 14362132566) (lf 6375596055) (lf 6375596055)) (lf 14295834821) (lf 1843297) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (lf 58827831877675) (lf 14966972619) (lf 69826438324271)) (node (node (lf 1220629) (lf 13422878792) (lf 1220629) (lf 1220629)) (lf 1387141674136125460) (lf 136904298930391) (lf 3162371)) (node (node (lf 7969822190145161560200) (lf 117659019165736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 851282596235411612) (lf 123709890928797) (lf 3326245)) (node (node (lf 53328528793625) (lf 868454) (lf 53328528793625) (lf 53328528793625)) (lf 113263121064070) (lf 141302345474265) (lf 3178833))) (node (node (node (lf 1286277) (lf 57349) (lf 1286277) (lf 1286277)) (lf 4094009381) (lf 5839167571) (lf 2039929)) (node (node (lf 117110136283283) (lf 16912539772) (lf 117110136283283) (lf 117110136283283)) (lf 170428463366166) (lf 8265118743802991411352) (lf 3227913)) (node (node (lf 981871590655615122) (lf 136351522422836) (lf 981871590655615122) (lf 981871590655615122)) (lf 8523341883) (lf 53332690001999) (lf 3375413)) (node (lf 3422871587) (lf 119310502109321) (lf 57731273252903) (lf 3359067))) (node (node (node (lf 1433745) (lf 13422362629) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 12544200348022960848916) (lf 2072701)) (node (node (lf 5838659603) (lf 14362484822) (lf 5838659603) (lf 5838659603)) (lf 11584834533905444192282) (lf 122060489179290) (lf 3178773)) (node (node (lf 14832345243) (lf 123158724870216) (lf 14832345243) (lf 14832345243)) (lf 1441185969645944864) (lf 123710025195727) (lf 3195197)) (node (lf 56628003282983) (lf 14631420107) (lf 7047028777) (lf 3359079))))) (node (node (node (node (node (lf 548871) (lf 3539303) (lf 548871) (lf 548871)) (lf 6912598055) (lf 663629) (lf 136904835670185)) (node (node (lf 1433759) (lf 14362386518) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 120960776315076) (lf 17181941948)) (node (node (lf 118208171532435) (lf 835601) (lf 118208171532435) (lf 118208171532435)) (lf 855787295844155546) (lf 53332555816989) (lf 3162391)) (node (node (lf 14832345237) (lf 139651399532616) (lf 14832345237) (lf 14832345237)) (lf 5570601027) (lf 140202833862815) (lf 3440961))) (node (node (node (lf 1613957) (lf 3473779) (lf 1613957) (lf 1613957)) (lf 101716168319113) (lf 5302214727) (lf 7449960527)) (node (node (lf 3422724115) (lf 1105937) (lf 3422724115) (lf 3422724115)) (lf 434227) (lf 122609976533143) (lf 140754602934462)) (node (node (lf 119307280507017) (lf 119856968712216) (lf 119307280507017) (lf 119307280507017)) (lf 8389107757) (lf 123709890978005) (lf 3522847)) (node (node (lf 12819112095) (lf 123159932829786) (lf 12819112095) (lf 12819112095)) (lf 56629748359235) (lf 1585320401457348688) (lf 3408201))) (node (node (node (lf 6198790635083801870468) (lf 3441021) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102816082665643) (lf 1712209) (lf 139654017433774)) (node (node (lf 46732801122323) (lf 14630469639) (lf 46732801122323) (lf 46732801122323)) (lf 103915996881045) (lf 123709622493385) (lf 3260675)) (node (node (lf 50031738707987) (lf 136350717116456) (lf 50031738707987) (lf 50031738707987)) (lf 1564735) (lf 9298167940976811344076) (lf 3375401)) (node (node (lf 6509830169) (lf 16912449642) (lf 6509830169) (lf 6509830169)) (lf 12101532530700077023300) (lf 141302345375905) (lf 3391829))) (node (node (node (lf 1679533) (lf 1187845) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 5839151171) (lf 25233924200)) (node (node (lf 6641530511650192507012) (lf 11274616849) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614182553) (lf 52233044189211) (lf 3244301)) (node (node (lf 6241361947) (lf 117660227125306) (lf 6241361947) (lf 6241361947)) (lf 140200551866543) (lf 52232909938767) (lf 3522869)) (node (lf 29140078370853) (lf 8560262138234951729288) (lf 13208364209916567142438) (lf 3342685)))) (node (node (node (node (lf 9518817198302440767492) (lf 3285391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 14027432139) (lf 1630363545428901930)) (node (node (lf 1187857) (lf 15033475168) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 990910679573102740) (lf 140754468700348)) (node (node (lf 963857191810515078) (lf 16643981329) (lf 963857191810515078) (lf 963857191810515078)) (lf 4094124085) (lf 68725718605901) (lf 3375385)) (node (node (lf 2214846487) (lf 14227914836) (lf 2214846487) (lf 2214846487)) (lf 46734143692867) (lf 140202699612367) (lf 3547567))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (lf 8560118009301034123428) (lf 7449862223) (lf 7449927727)) (node (node (lf 5570224147) (lf 11274616839) (lf 5570224147) (lf 5570224147)) (lf 483379) (lf 999917878962077846) (lf 141304359002337)) (node (node (lf 119307280490633) (lf 136349643374616) (lf 119307280490633) (lf 119307280490633)) (lf 103916399665325) (lf 121510733455565) (lf 3277089)) (node (node (lf 14966579355) (lf 138553095848026) (lf 14966579355) (lf 14966579355)) (lf 47834057990211) (lf 1585320401323032608) (lf 3539273))) (node (node (node (lf 368657) (lf 3359103) (lf 368657) (lf 368657)) (lf 3288703019) (lf 53331750395977) (lf 860241)) (node (node (lf 46732801187861) (lf 835591) (lf 46732801187861) (lf 46732801187861)) (lf 103366241058964) (lf 119311307448473) (lf 3449251)) (node (node (lf 10404369013426501148690) (lf 109963242962996) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8523341883) (lf 9298154428528259072156) (lf 3506473)) (node (node (lf 1008894837821505680) (lf 139654889193596) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 12101532530700077006856) (lf 9445746397716005126304) (lf 3539285))) (node (node (node (lf 647185) (lf 10201636888) (lf 647185) (lf 647185)) (lf 846773498580123812) (lf 102157552558725185994768402) (lf 136904835801273)) (node (node (lf 1237015) (lf 12482723857) (lf 1237015) (lf 1237015)) (lf 136351858360472) (lf 12765570287955625000986) (lf 3162383)) (node (node (lf 4093878293) (lf 12483117114) (lf 4093878293) (lf 4093878293)) (lf 4228358193) (lf 69825364451359) (lf 3473719)) (node (lf 12148088997) (lf 58829979623499) (lf 7047274569) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 57727649128487) (lf 14832771277) (lf 8389484621)) (node (node (lf 663569) (lf 1089642) (lf 663569) (lf 663569)) (lf 1450033) (lf 47834326425623) (lf 210015244632126)) (node (node (lf 10330320810210796666888) (lf 17046683665) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33539064504365) (lf 53332555767837) (lf 3490073)) (node (node (lf 4228112411) (lf 139652204838996) (lf 4228112411) (lf 4228112411)) (lf 11953868503918561476612) (lf 8265145767599913156766) (lf 3260741))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (lf 8560118009301034107016) (lf 14966989007) (lf 61030076833871)) (node (node (lf 10403094675) (lf 12482723847) (lf 10403094675) (lf 10403094675)) (lf 3959840787) (lf 136903762043093) (lf 141304291885280)) (node (node (lf 7969822190145161576596) (lf 102265856147496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139100906021021) (lf 139103053766813) (lf 3195173)) (node (node (lf 8191210140627843104918) (lf 136354475212896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 98531217785703672605851654) (lf 141302345490649) (lf 3342667))) (node (node (node (lf 9887797121271134814212) (lf 3473791) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288703013) (lf 941365585509941392) (lf 1657385142991847472)) (node (node (lf 99516071190675) (lf 16643981319) (lf 99516071190675) (lf 99516071190675)) (lf 170428463464486) (lf 136904298930329) (lf 3383707)) (node (node (lf 120409073901723) (lf 123157382692916) (lf 120409073901723) (lf 120409073901723)) (lf 8523341871) (lf 53332690034767) (lf 3244331)) (node (lf 2885984291) (lf 128107668906183) (lf 1908901) (lf 3473751))) (node (node (node (lf 647215) (lf 12080685108) (lf 647215) (lf 647215)) (lf 7449485359) (lf 1531274456545771588) (lf 136904768684216)) (node (node (lf 47830836387863) (lf 14227767313) (lf 47830836387863) (lf 47830836387863)) (lf 11584834534455804051482) (lf 122060556427466) (lf 3293455)) (node (node (lf 10805813403) (lf 116561655005256) (lf 10805813403) (lf 10805813403)) (lf 1441185969645944864) (lf 105785658228184424664121374) (lf 3391803)) (node (lf 2751782947) (lf 12175328513094859710530) (lf 57731273269289) (lf 3490145)))) (node (node (node (node (lf 565253) (lf 3539313) (lf 565253) (lf 565253)) (lf 10920940888539839889416) (lf 5436465227) (lf 1639378441197944876)) (node (node (lf 1712273) (lf 16912523388) (lf 1712273) (lf 1712273)) (lf 3288703017) (lf 1540278906820018198) (lf 141304358887647)) (node (node (lf 1261025489527668744) (lf 102264782405656) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723570860061) (lf 68725718556701) (lf 3244315)) (node (node (lf 6375858207) (lf 14362165334) (lf 6375858207) (lf 6375858207)) (lf 14295867589) (lf 53332690051153) (lf 3227975))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 58827831894059) (lf 16040714443) (lf 69826438291535)) (node (node (lf 29138736029715) (lf 14227767303) (lf 29138736029715) (lf 29138736029715)) (lf 1387137825643986964) (lf 123709622509721) (lf 3187075)) (node (node (lf 1269787) (lf 119858042454056) (lf 1269787) (lf 1269787)) (lf 1135011022429913260) (lf 139103322218701) (lf 3162407)) (node (node (lf 6509830175) (lf 16643981414) (lf 6509830175) (lf 6509830175)) (lf 117661570228358) (lf 123709890961569) (lf 3211601))) (node (node (node (lf 1417349) (lf 1105925) (lf 1417349) (lf 1417349)) (lf 368677) (lf 6107603027) (lf 25233924200)) (node (node (lf 99516339658901) (lf 17046683655) (lf 99516339658901) (lf 99516339658901)) (lf 1396149972701069334) (lf 9150593986187843240088) (lf 3260681)) (node (node (lf 1286173) (lf 138550545711156) (lf 1286173) (lf 1286173)) (lf 69823216705583) (lf 69825498701911) (lf 3391797)) (node (lf 10699336765825203077155) (lf 128107668906121) (lf 61029808136231) (lf 3391835))) (node (node (node (lf 1695889) (lf 13422862408) (lf 1695889) (lf 1695889)) (lf 7449468967) (lf 1531274456545656852) (lf 8389369917)) (node (node (lf 5838725143) (lf 14630469649) (lf 5838725143) (lf 5838725143)) (lf 105016045559963) (lf 1810525) (lf 3195157)) (node (node (lf 10805813397) (lf 13422608456) (lf 10805813397) (lf 10805813397)) (lf 175926021586976) (lf 140202833862875) (lf 3277117)) (node (lf 6912548903) (lf 1679437) (lf 66527500509225) (lf 3408231))))) (node (node (node (node (node (lf 286739) (lf 3391851) (lf 286739) (lf 286739)) (lf 88859811084653856798556166) (lf 6241755205) (lf 136355079848104)) (node (node (lf 1695903) (lf 14630469637) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 120960776315028) (lf 140754468700348)) (node (node (lf 711652314142883974) (lf 1187942) (lf 711652314142883974) (lf 711652314142883974)) (lf 103366643761306) (lf 51133398294605) (lf 3211543)) (node (node (lf 14832607389) (lf 117661971955796) (lf 14832607389) (lf 14832607389)) (lf 5033746499) (lf 122610245099727) (lf 3473729))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (lf 128105521160357) (lf 6375989323) (lf 7449960495)) (node (node (lf 5570207763) (lf 1187975) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 122060287959238) (lf 1153061708313116862)) (node (node (lf 119309428007063) (lf 123155503644696) (lf 119309428007063) (lf 119309428007063)) (lf 8389107741) (lf 123709890977997) (lf 3178785)) (node (node (lf 14966595743) (lf 14630568026) (lf 14966595743) (lf 14966595743)) (lf 47834058006599) (lf 1585320401457348640) (lf 3424585))) (node (node (node (lf 7379382255801213173892) (lf 3473789) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11678351531) (lf 53331750412361) (lf 909393)) (node (node (lf 29139004497941) (lf 14630838362) (lf 29139004497941) (lf 29139004497941)) (lf 103366442524836) (lf 136904298930389) (lf 3326211)) (node (node (lf 10404224882845128286226) (lf 138549740404776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 516155) (lf 8265136760400524181660) (lf 3408169)) (node (node (lf 87046200935750735069642768) (lf 17046683754) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12101424440460528091144) (lf 9445746397716005191888) (lf 3424597))) (node (node (node (lf 918828892453732484) (lf 1089553) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686309) (lf 5839151123) (lf 141303956185305)) (node (node (lf 7822122132367603810436) (lf 11275477032) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716906541208) (lf 51133398278171) (lf 3260685)) (node (node (lf 2214830101) (lf 119859250413626) (lf 2214830101) (lf 2214830101)) (lf 140200551866527) (lf 69825364451415) (lf 3359031)) (node (lf 10773096719422698307588) (lf 8560262142083443769480) (lf 1612349146650951718) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 13758980293) (lf 1024107)) (node (node (lf 139273) (lf 835589) (lf 139273) (lf 139273)) (lf 12819226791) (lf 1761367) (lf 2089087)) (node (node (lf 1253401) (lf 16644186232) (lf 1253401) (lf 1253401)) (lf 4094124077) (lf 68725718605853) (lf 3408153)) (node (node (lf 4228128799) (lf 14227947604) (lf 4228128799) (lf 4228128799)) (lf 46734412128323) (lf 140202699612319) (lf 3178821))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (lf 8560081976655523119240) (lf 100949364644900102929465414) (lf 8523735119)) (node (node (lf 5570256915) (lf 11275395112) (lf 5570256915) (lf 5570256915)) (lf 417827) (lf 122060220711062) (lf 141304358969569)) (node (node (lf 119309428007061) (lf 138548666662936) (lf 119309428007061) (lf 119309428007061)) (lf 103916399665309) (lf 139103053766869) (lf 3391779)) (node (node (lf 12819095703) (lf 139652607492186) (lf 12819095703) (lf 12819095703)) (lf 56630687883331) (lf 123710025212121) (lf 3162443))) (node (node (node (lf 630801) (lf 3383707) (lf 630801) (lf 630801)) (lf 3020251173) (lf 6510223437) (lf 860209)) (node (node (lf 83417800140907063963435012) (lf 1106022) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3422871575) (lf 136903762026649) (lf 3482023)) (node (node (lf 102814874558611) (lf 116560312827956) (lf 102814874558611) (lf 102814874558611)) (lf 516143) (lf 9298167940976408625308) (lf 3522857)) (node (lf 1008894837821472912) (lf 119310502125765) (lf 9445746397715736690848) (lf 3359063))) (node (node (node (lf 647175) (lf 11274616837) (lf 647175) (lf 647175)) (lf 1433647) (lf 1744981) (lf 140754200363224)) (node (node (lf 1677910035) (lf 12483436602) (lf 1677910035) (lf 1677910035)) (lf 1531963) (lf 12765561280206010400794) (lf 3211535)) (node (node (lf 6241361941) (lf 136351925076026) (lf 6241361941) (lf 6241361941)) (lf 4228358177) (lf 69825364418639) (lf 3506487)) (node (lf 12148121765) (lf 58829979639883) (lf 7047274537) (lf 3408225)))) (node (node (node (node (lf 73733) (lf 3457393) (lf 73733) (lf 73733)) (lf 57727649128485) (lf 14832738501) (lf 8389484589)) (node (node (lf 1187977) (lf 16643981317) (lf 1187977) (lf 1187977)) (lf 3288719401) (lf 52232641372183) (lf 210015244501054)) (node (node (lf 1261025489527685140) (lf 17046839422) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33539064504349) (lf 68725987057741) (lf 3522841)) (node (node (lf 6375596059) (lf 119861129461846) (lf 6375596059) (lf 6375596059)) (lf 117111747322053) (lf 9371954918371161129118) (lf 3342661))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 16040730831) (lf 61030076833839)) (node (node (lf 10403111059) (lf 12483354682) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 119311441764505) (lf 141304291852512)) (node (node (lf 7969822186296669536392) (lf 109962437656616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100905971885) (lf 123709890928845) (lf 3227941)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 98531217821735768159698950) (lf 123710025179297) (lf 3359055))) (node (node (node (lf 1286289) (lf 3506559) (lf 1286289) (lf 1286289)) (lf 4094042157) (lf 1008921229322190992) (lf 679987)) (node (node (lf 117108257235091) (lf 16644104312) (lf 117108257235091) (lf 117108257235091)) (lf 170428463464470) (lf 136903761928345) (lf 3178761)) (node (node (lf 120409073868947) (lf 12080431156) (lf 120409073868947) (lf 120409073868947)) (lf 8523341855) (lf 69825498701915) (lf 3260715)) (node (lf 3422855203) (lf 119310502125705) (lf 1613989) (lf 3490135))) (node (node (node (lf 9961593105864873607174) (lf 12482723845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3154468903) (lf 1531274456545771540) (lf 1153058409375531192)) (node (node (lf 5838675991) (lf 14228267092) (lf 5838675991) (lf 5838675991)) (lf 11584834534455803985946) (lf 122060556427418) (lf 3326223)) (node (node (lf 10537361557) (lf 117661166649416) (lf 10537361557) (lf 10537361557)) (lf 175926021685296) (lf 105785658223678075989245982) (lf 3440955)) (node (lf 56627600613411) (lf 120410416455883) (lf 8121032777) (lf 3514795)))) (node (node (node (node (lf 1122437) (lf 3359091) (lf 1122437) (lf 1122437)) (lf 10920940892388331929608) (lf 5436465223) (lf 1957999)) (node (node (lf 1204243) (lf 17046683653) (lf 1204243) (lf 1204243)) (lf 401453) (lf 1540282755446259734) (lf 141304358756543)) (node (node (lf 88520954929301) (lf 109961363914776) (lf 88520954929301) (lf 88520954929301)) (lf 4094074925) (lf 105180088500219139439820828) (lf 3277083)) (node (node (lf 86441664369572614550798358) (lf 136353804124246) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 954875284611965060) (lf 53332690051105) (lf 3260743))) (node (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 58827831861283) (lf 14966972615) (lf 69826438291503)) (node (node (lf 46730922074131) (lf 14228185172) (lf 46730922074131) (lf 46730922074131)) (lf 11363464594523139899412) (lf 136903762043081) (lf 3195139)) (node (node (lf 32437673631771) (lf 123156577386536) (lf 32437673631771) (lf 32437673631771)) (lf 1135011022429913244) (lf 139103322218653) (lf 3211559)) (node (node (lf 2214830105) (lf 16912449638) (lf 2214830105) (lf 2214830105)) (lf 1646665) (lf 141302345474257) (lf 3244369))) (node (node (node (lf 1679493) (lf 1089543) (lf 1679493) (lf 1679493)) (lf 499757) (lf 5704933443) (lf 25233924200)) (node (node (lf 117108525703317) (lf 17046757502) (lf 117108525703317) (lf 117108525703317)) (lf 101716973658265) (lf 9150593986187843141784) (lf 3326217)) (node (node (lf 2214830107) (lf 139650057355316) (lf 2214830107) (lf 2214830107)) (lf 69823216705567) (lf 53332690001951) (lf 3424565)) (node (lf 1351717) (lf 8560262142083443769540) (lf 1612349146718330950) (lf 3440987))) (node (node (node (lf 1302663) (lf 14227767301) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 121510599237829) (lf 208915598639164)) (node (node (lf 84023517438318590189256710) (lf 14630920282) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916399583387) (lf 53332555817045) (lf 3227925)) (node (node (lf 12684894365) (lf 13422641224) (lf 12684894365) (lf 12684894365)) (lf 175925887369248) (lf 123710025195679) (lf 3350935)) (node (lf 3154436131) (lf 630859) (lf 16712016073) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p2438848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4c34a869705aa10b42b9827d0def1fac364c0770d921bda58bc0170032225c33088370da21c5408e81c5111620bc36587c5105a1b54426888315d6227c1a98b1695d72a24575887e962f07144458aeb151a21fa10ec0f704392c5634c837d1627192c2d54af986320bd2577c4510b552b663fd884f0f452a0e231855309d9298657c847c947f1f1442187ee843b220c00e8019002e298410e84bb096a222c43f8a3f068a07141a9811d1506227a562c75d0f8a0af432b8478947f12d443f84bb147d1d2e3d28aee843b298444180ed003a006400b874b10fe08741a28ac5113e298c44581c5023a2a0e38786cb0f8a11f427f8a83110d2b16076888314c20d4c10ec74b10fe087444f8a63147f28fc445421d8e9621fc10e887b147e222c33785e915d6007400b87c50d961e941e483a1095528fe00e8019002e071408e870f0e221b2c36687c50f0a11f41bc84fd0a260c2c343889a8e97006400b8a23095615443a586cf0e2604740e2888b1512227c1a98a3e8e9719bc2f484ab0742007400b874b0f520f2443d8ad9158928fe1d0866f0bd2007400b8a3f043b19bc302888f10de07f410e4a61910603b400e8019002e298444f86af0d56222c44d81c5023a1c3c38886cb0d9a1f143f88b1314462ac443f4b138aa216242d38503110d29861a98a60962318f43494a99854a0af2530c88301da007400c8017153212ec25f888b10f6071408e87110e261b3436787f10f5211442d583c70aa2298254cc01d0032005c54c889f0d5e1aac445889b038a047438887130d9a1b3c3c287a906fa0de4150832310de21cc5358ad70bd22bb443d4a99910603b4588887f1532222c57587c315371b544268a9a9533006400b81c5023a1c3436a884d153212a2588c88301da217451184ab087e0eec2a88019002e1a5c42686d50e1a04740e2888b0b622c3e1cd8484961b0cc43454b0b82ae0c223a7c6d30e9d1d26419874893b30b044ec867e9613158434c49d993b21d7a583c9d90f8d0f6e1ed85d8960b2b0c43f4b038aba1a5a580c69315ff296c3f64afd95e21c3a57dc28f01152be63e385ad15ef1b343f849f593ea213257ac78306f12bce57887828847108c3494ac58036005c2f4860515892bc6421875c94bb29743494aef803a005c2f48aed88a20f32575ca33110e2ba62bc84a895b312fc56c4ae78fee1c52572c6470b5928fe34b887b147e215a52fc9d30c52297a10ec6730cde17a410e8a9a95b72b6c32f421d8036005c42688530daa1b343a2876b043a0b5443782a505c221ca54dca9b111d2b8e31985e695c31d9c56fc84f0f012b6656c866e95bb1b344184a5d94ba274a38cc83b0e312b6e41888330f092b66447860503fa21ba56bc60514d52b560d9836a95a71a5c216869495a30c2c3434acf80ee0524377871b907a1c6a566c5e90036005c565c2a1044110ae24c842b0d252b263178692958f0cc41814ac5843a21ba560c01b00320c8c160875b15821d72561c01d00322af2560c6d50d9621343c186950c920dda55fc835141a178255ec45b08f12aee189867e95731b3c3a54ab78a722ad63568682956719643ad884f103d2ac6289847c955f1b544268692955b15443494aab954a1982554c43907f12a9e3318aa58cfe2a8e4178aa19086210254fc4b50ce92a7625a8672943328644264a638976298a519c01d003228ca54dc6290d292a662a88696952f12fc3374a9593ce1d6a549c6cb0ff92a463008a6a951f155c34b4a8d838a222c34b84b1151715442544a898962298a543c3310d0929de00e8019105a20bc36a86cb109a1f1423c887f096212a42a8858114ed2a1652587668ecb1b4c3b24a838b121a9253dca7b0f892a0636a884d0d2929fe15e8a7d8eba29ee3658a79905e198253bc697113d29d636887ca94e70af4538c7cb14df1fdc3b14a6d90861f12535c2e10ce929a61918a2094cf18a4510869494cb0e6c2ec4a638b0212a2530c3a1095d297e34a8a5d905a296e427884c94b319942ef8a57945220b252ac589095d294e281867e94a30ea42ef4a4f8d2a29364268a4b8daa292641686608e8320ac3a04a4785e61dce36a8772948b0a9c521c01b00320af2520c39b07d128fe1e487ab8da21eaa51ec4cb0cdd28ee29c868294730ec424c842d0bbd28de3e9883310a51e76415879c946b118c2b283b1093128ce22e8478946312cc2554a2f8daa20b43314a15942a1d72516c71f0eaf20343ab4a2b854e0c6415c4a29909e1fea513c6af09aa19ca512c45d0cb1288e25a84a894430a9442688530daa1b343ad87810ed60aec1bc811105ad287e22082930115287631089b09437178410d87fb1433213c3a24a17848a0c1250ac843105d284e07e80fb13c1284616a85e1141f1db4506c8191001282e05d847694130d9c2c986a8940f0d3c03b4a0582ae13da501c0f705ad28060fe82d493ff126c23b89fd93ea1f3a4fdc6cb0eba0aea4fcc6cb0f8a11da4fbc0c508ed27d636a87c293e714cc03346e38dde1b0602a86c10dc527c631085e093df1aec00649ed801a015435d883b0dc127ae16a89e9905a279e427876693cb1bb441d87ba93c70d6c34a49e1840608144efc00d00ee1afc41e86ee93bb1bbc03b49db817602e24ecc6cd1089275e40f884f10592756070848893a717ac32e49d18bd6255a4e7c5eb1319) (q (ReplayFast.packedGroup 6 0x13f42a88bd511d603b447d845b17ae238c06589fe97af23ac07688f711f6116c04c809700f2229c08682a5016604ec17288e717ae1dbc36887d709352f5e16c81fd120d2f5604c809700f2229c5ea8bd7121e042c171813a97af03b447d845b013a026404b8079114e126c3e786d50f8620b423a838b021604ec16f866311ce17a42fe83e911e52f5607688fb0176116c4ff4bd3964a20b25e8c2a505752bb657687d6979f032c5db87c301ee1b543e7849a97872f0c15d4bcd80f601e419883689797116c23a4bc988a22f1e2a985a4978b2a5416b4bc3964a1d6a5e0c6230d252efe1d083e2977b03dc24d4bbb86161a2a5dcc2e10ce12ede22d847693af19644eb8662976b07145774bb387f213ea5d8c34d151d2ebe53e82c0975b21641bc86d38da61e2a5d5c6330bbd2ea618580bb05860b044754ba78aba1a4a5d2c6d5103e2e1a5d1c2ad05ad2e862f4865c973f18cc2f04b9d85aa2e6e10683769733119435e4b9781ee2e561a382d6972713f43454b9189fa0e2c2454b8f83fa178a5c6c45f08c227b25c5c9e905ad2e263b3884f0e192e1e1568658970b1aac3414b838a5e1a0a5c0c49d078604625bfc1bf018e045a35fc83d0d7d2df60e2837e96f7070c371c6e300ed2de607b849c96ef096c12a837e96eb2b641e24b73854a0b5a1f9c60d07fe0fca5b8c63315992dbe0de835106f92db6170823496d728bc3fd4b69818e0aea55ec0cb15792d9e0e285aa96cb0c341bc4b63854e0c3415c46e18dc201525b0c5510b9927be2a8855713dd2aae1918aaa95472a8c3304b5f897e135c47d88e316bb116c5adc0cb08ed27be27a88fe8d7b1af44f74b59875612625abc65d019620dc53a847696ab0c8c33f4b5381960aea3d7c4af095212e41dd423b847608fc27684eb028205141f883ed13d90cfe41d87ae867b0cfc030833c96a320fc5a7c6d5109a278a5a6c417073d2d2e04c809d11f6240c25d85ce969321f42fa8890968f00ec08e4b45934612d44ca49f38a6a27ca53bca770eb92d0e25b84aa9533006c00c8a9896831b2c3f785a6967f214c59ecadd0cb91ea640c87a8967721342fb8a2e96732c145614b378aa6169a59ac35b16052cbe13a837c964729b44174b058f962bb632f86d1106d2b361a98694958b0b8c3394ac185c619c24ecca5b107d1d2e3148a808433225c10c874a8f4b0c2c342474b843a21ac3a5887313b2220c562801d002e19c42f4867309ae1354560887b11161f1436587a515d92b1600d801905ca21bc15282bd0eba1d8c36586d10e8e1f2c566866f1583133c58249d9843a21ac2618673043a21ac261874b10e6006c00c82e510de0a9415e875d0d961d1c566866e8433225c3a58873165e086444586b10d5e226c44f8353158108663a58873043a21ac00d80190432133c26b887f10f62b0c56289d90f961b2c44d86d10fde1aac3b1889f05821144591855d06de16aa249c6d5109a2c0a10cc4930e9621cc00d8019054a0af43ad875d0daa1b2c42687470f062ccc44f82190cea18044374a7790861d1a249c74b10e60874435801b00320b9443782a5057a1d6c3ae86d50d96207c42687470f06086444f8b2d0926196210cc01b002e0a8410c82d10d5629dc1bb4b338aba2cb2597c8970e9621cc10e886b01da220c2618b2f16652b1600e801b00322b124ecc3230a262762599c01d0036006400b84ab0cea0e842f485ff10f60f243d286cb0eba2a624ecc01b00322762597c21d10d6130c3a5887301da006c00c82e510de0a9415e875b0eba1d7c36a86cb0d9a21343c18845165e222c35886af1136227c19182a116630d4c1bb4b2f89521544596889f0d56162444d88870646294a596c3530d2d2cae51b8498965320cc3e94b2793fa1262592c84f0f9d2a6e57b85a48e972a6c10e886b05c62c943388b27113e289c4458673099e135c43f887b15861f14365874a964f0874435835305c62c8c3394b2595362c9433385e9043a21ac17180ed10ca217400d8017002a180443782a104421d1c36587c5158621fc07081370bfe0122592c21d10d60b8c00e8017164a227c51386ab1116226c33a84cf09ae21fc43d8ac30a2611443e286cb0f4a1fbc1e384970b492c9610e886b05c60d4c33a8b23899e135443f888b158627d45814a9b9106087443582e3098619d42f4867301da219400d80171536227c51386ab1646222c44d887f15621f1436587470c022b2c4374a9b9106087443582e309862a6c33a4b2385c6289c26180e1144604d424385930302073254dc3530bd2006c00b860110de0a841108a9b0e89087607b821c8ef720f43bd4b21866e1a1258fc5eb163b0eac2ef4b1b8a521a2258cc0db02ae02e2575c331151b14bc3454a778646226a431c89710b7006c00c82a514fd1c5618982f488471084211421d81da087444b80f310c6220c00e8019002e19844178835106e1b2c36786d10f8a1ea438a811d036e0714445885b113e16045448aeb10fe12e423e887b09fa12bc2e683a1088a0f1a42dc0170032198441b86d10e2a04740e2888b105e1b2c3e2882d0daa21343b3888306a629dc546865710fe28cc42d4b17803a005c2fb8aec9563007400c8ab090c7087407688971106007400c80170cc220d441b86cf0da21ea438a811d038a222c58b84b90b6a21ec25783a10bee0f2242dc86310b6) (ReplayFast.packedGroup 6 0xac44f04c6591460234432849701ee238c26988f3071a284c2f14c6385ae284c16a46f18de201da62ec47f0a721b4262cc3ab0939315e1d58b7897d311fc47f84630cc220b442787cf09322fa426988f30756241a5f4c82d109e1f3c5f44c3b8f4a0de223fc8ff00ae016427e89030a8e11fc25b84cd099e23ec479890f0aa6305a23fc90309fa11fc48784b511f6118c2a98c3a9873154c2318c3898ab1fc441987d3177930ee25a8c3b11f511fe471847f120613f462e8c59096623ec231855318aa20cc62b4c5d9062317441988fb0fe212cc4798c6188a2317e0e285ac98bb20b442787cf18b7118c2a98bbc98b330ac4794c578fe22f5a62ac09d012e1f4c418849907422e841f14c5395fe169a628cbe305ad313603d807906d52bde0e28af70b4d28be3e785f1145d2a1654282d697eb1fdc3fa46d5868a1294330882d0daa1d9c3e78bf511f612a407682d7054a23ac6268c4f8912175c1664c4d80f2229c07080db020d2fd627e809d0132025c231855317ca126c24c8c1711c603b41d08bf511e5312e1f088f2989307b41764c47894a311662086a89887055c5d94c4180fa01ec3214c3f86160c0a61ec463177930ee26784c711c62f7c4814c39977a2a6e2288a9b0fa530d6602890297eb2fd40994a19863219fa252c4a50da3309c48946cd964a1fb2252c4a50da201f403c852f0a721652252c6cd094a245c368855109fa28644878c350b5e12cc4818c1711e530de3148692986b281c04e8097105a197c2f485f7148223ca50cc4b5143130665968323185d1b3625286cd0aa213f403e80790b62165c2788c189867213442788109833244c48b807b00f20dac596884d0daa20fc33f830b06263062618c0e1027530be4ec867e985b19844874c2b8bee197a614cb3f0d25309e307890a983f169c33f86cf95421fba366c6d100fa01e429785390b2d129602b80590b0216242a589030da2154427e86cf121e305c47986cd183e1b44259809d0132025c09c813b094a2fd624183e08d9b1b4427e85510b02240c02b80590b12152c367890f182e23cc3668bf4984b18842ef4bf58da2027404b84b314811b362c0890309fa1b4402b80590b12152c367890f0aa217a432f88310d9a1fc460288f3096613f42a8858112061b4402b80590b12152c367890f17ea307e5f288e297eb13f42a8858112061b4402b80590b12152c367890f0bd2197c41886cd0fe23014479809d012e2fd41cd83e097eb026404b84a50266180c60f46cf8d5612d433786cf0c02239a367c6ab096a19bc2c089030aa2241c2ff88f308a217a41508c23102e1b3c3f985a4979b0a9415c475d979a1a12365c7ef0fe21b2c366875d0f4e0af41e680bb17e9308e32a86211215308606d82cc983f0ba407082ec983b07144714bf587161222368c05900ae1b445fa85810b12151a60dc4c31589302e1a9869897eb2fd4368890309fa302a60cc30311dd302e48b88f70aa2302a60bc5f7182b301457bcaf70cb9302e60589069827281c3f64c0b8c521a4c42686d50fda20b460288f31816274c4878c118bfe303e25f8674981718a4349884d0daa1fb460288f3105a302c4758c0d13a6243a606c2e317ae238a605c6290d26213436a882d0eb6026c04b82a513a6243c2ff8c0103e607f447382e5045e238c0ef8c0981960af2603c1fd0bc1301622885a497eb245c2a885af0b622fd44878a198ce619bc4838a19180a23aa40fc6d5103e0a9432c4a9383fa19642f08a931041301630088e7054a300e0fe8c0186a62cb45ffc2d517c7214c3b5c8330ed5286656282e111c6239c1a985ff11e600ec3148be314321a6a5fec85317f720cc3ff4bf994f611da5fbc81f0cb12fd648b855117e527fe56388ee8da3154403e807913fe245c2cc85af0da2243c5f9c66117e320b4503c6d5109a2cb24ffc05900ae27fc2a7857d0a991bbe3778a0697d70c3417a4be78fae1fdc3b749ff80f201f44ff859509e22f9c2a884fd17d504be097812701712fb63e8884310412fae5f5890f0d5623dc47d890308b601f44538869120e0ef40098bed11e6136c1d584990f9e1f5436a86cf0f8620045db80bb0172049c33885e90c02178c5f7c1fd11cd2fb604e809709ae17fc47183e3038a0e2c23a8b4196821f125f5c8f711f6198422d88a710d220b441786d50d961f3c3e2849b176e03b405d80b9002527fe47b88fb08b6154427e8099012e16bc4ff86d1121e1984416882f0daa1b2c3e787c5176e02ec0998be9977a238a5f3c8f711f61b4448789ff0aa213f44818099012e2f944718133017619845918bb697cb071433085a715ef2bdc41846d180fa01e402c80570da216c42cc86ab0a9d1b463688672964f0c2c33f46d193fe23ec47b855109fa026404b86d10b622f944718133017619bc47b88fb08b617fc479890707562c9c5db4be597ca2f644754be588b60b8c17088e311ce03dc24d87cf0daa1d1433785ff11e600ec5f1c5e9120e07f45f0c2a1043d1b464ff88f711f6116c2a884fd00fa01e402c8057120616642a786ab0da223ac17188e317bf03dc0e2849b17bb1f3c36a87ed0b4d1b4647b8099012e2f64471813301762edc15287cb0da21d8c5edc7a505752f6622d8bce97af07142d34bd588b62f524ffc0ed11ee23ec22d855113fe243c5eac49b1497292c3e749ff91ee))) (q (ReplayFast.packedGroup 6 0xa9c15c464598de1262252c7a70daa015c368852f11ee116c2948903120e123c04e8097114e01f427e8c6d11e60eac25289171062157432244a58da2129403d807d0c8632923e3ca0f05a91e9e368884d0d56015c25286a5068a241c29489030f4e1f4c3ff47a780ae1b442948903109a1aac25286a5068a241c3d387c70fa720cc5ab47a780ae1b442948903109a1aac25286a5068a241c27e86d50a5e23dc22d8b5710661f4c3d38499075623cc26b88e3038a169c3fa87f70f121e945af4b57902a1e14355868506162d5c33885e90bfe180447988e708a20a8461147a780ae1b4436a84fd0a5e23dc22d84750716015c36885291206129436a89070a5e23dc42686ab190e156c3d388f309ae238c3e9809d012e30341d085ff07c5303602b86d10daa14bc47b845b16f11e9e3e987a708b6228c046886508a20eac2f683c5093a17941c68a1296bf07141bc484d8daa1b4402b852f11ee13f42948903181a23ac6548853109a20cc42787c70fda2d7c41888f299531b5448386d100ae14a44818917194f157461b4c0d8daa241c36880570a5e23dc48b85291206157431484fd0d26116c04c809710a62134419884f0f8e1f4c3f684770936169c60680bb022203b409888e2994b1aac3504ca3838a304c2d34c4b813a025c1d083ab189532860fe85e48ff7177c3fd884f1022327e1508654990f187c31486a1122d200640088190faa2de2636c5ff18d931fe41f884f109a2b3263cc8330f8d20c648b855d18091dc630789128dab23ec2528831121e015c3b886d5095e130c63c477191f620c448786d5097e229c03e83ba8dab01ec3688831121e1b5435584a500fa190c350471190661c4236ac917094a23ec418890f0da2129c1d084a900f601e41b58353193e1a043b886750bd21b5460a890711df321c42a4771922e03b447782d70ee21e3442c86d491df0a9415688eb11de0b8c63f4c9f894a23ec418890f094e19bc453807d0bfe0eea64ec3531925326e1bc8ae105ad324e1528c9316a9326632b8476992f20cc3d34c958c66301a649c84519231dac16b4c8f8f1a1dc2646c353149d311e41988530d2931164e98629190520c602b84a500f601e403e8059106231ec621836890633234418883310a6311c25286d5188a245a646c9d3120d311e6238353122d322e15280cb19130c8c15d4c87903220042ef4c858cba320e418883310a62b32640c629159931fe03c88a7020e31f605b8302988f0d146234c7b90d2229c0094c7980f2229c03e8059020e31de05b8bb298eb0d141be4c73875631c624c85df18df28343ea4c6d877a0f9a635cb3f0d2d30e64298b2c97e331343c34b5786f20ddc0e282a111c60b94473478b8f161e343fc85a6969720bc420c84310822d52552c30b15491d9e1a98b728dab305434a405780ae1b4223fcbf10cc9015e5a5890f0daa23cc02b8917187217ac48340579696243c23f88ff094a027404c809700ae21a445380590ece240c2a3839b14820f842f483a116ae23ec231855315da12625abc39b0952122405980128dab2d2c4878b570d02310423f88ff094a027404c805700b231ac3b389030a8e1b543544c6b9696243c2fb891718731974418883310a62b3460ac62312152d5e5a5890f188211fc47f84a5013a026402b805909fa173c481854716ae290447985f71829290604e809714812d5e2f48b57120d305635089170aae30525abc09d0132173c48186a1122e18a404e80970aae1a4c429884d1066213c3ff87ed180a23cc1cd83e10742177a5a5cc4108fe23fc252809d0132242c5a585e90bfe1804479890711ce188461c890308a231ac3508907122e155c349885310661ffc5ab4c6b8d56245c2ab869318d30a84633c8550caa313640c881698731ac42e74b4b921611fc47f84a500ae016427e866f0d561ac448b89030a8e155c61c839b114e01f448383bb094e2f045a588fa987319bc3588903013a025c43488a700fa0fa447984890776004c25380d711f630e44714bef8bda2c725abc5e90c022fbc2f04b4b90a60e2c1cd883311e61e9c2f68a6f875611441e247af8bee2c123b3c6ad0b9d1d761d58c050c8b1b3424c454d906620c4330447f91fe129402b805908fe166c2dd876711f62d2c25884b9097a243c47b854d0f5e16ec27e84b111ee129422e86450d4a12e447985f7097a238c25888f70eba2d5c47549ff8f9629bc15d464580f601f432247af921e23cc2fb84a50d42238c22e890f09fa198c417884310422d5c47584a510d2229c03e86590f5e004c05b8c4d13fd2c16582847498cb18a41d58c5d96561a4a5f4c0f7177a0d4c3e2cbe705ad1d9e3b3890f00b2015c23f84c70a9a135447188f711fe118c03d807909fa1f1448b8567179e23ac1b580f7177a0d4c3e887d710861fdc3ee876f09da0b5c09e89ff855a27fa3e2c47f0b76016402b8767121e131c2a684a50d4a0d1426a88e311ee13f43e288ef17d22a1c4754be981ee032c1528bb705ae279c3e147c5894a1a9403d807905de0da23b3c47f0b76129427e8be918ba23dc47f8567122e15a42b284630cc220bc41a882d1086206442787c510021d9c3e78bb708ea241c2f58c65068a1a9c30f8c67092e0b442f24c6791460234432849d07560ebc47984d311c602fc4f085e098cb228c046886518ca127416d82d7075e) (q (ReplayFast.packedGroup 6 0x292269bc821105d29263c68a489a6b0c3441dc2a1107500361c9800d0f2d34ce15688209a630a9c4104d2f8cc226aa696c6c30e3934ae0c680a902be051a694ca5b1185349e38486f09a4b20844284d2389fa1a0a690c9530aa6254268fc98b1312154c4c34d1d8e36277268dc4630935346652688c29a2b345468b89a50ace266268bc5570aba265a68ac9b91346154c4d74d13855a0b52688c435087e0f9a687c34706260dda686c44f08961b8a685c0f7093d34260d6815a97ef26e428189ae943b25bc46189ca91bf00dc01984aa91b706c408548d7886a1162469c1c50b51233e21f83bc919726cc28189a8918f01f403c859891870d6c34b48bf88a200ec1e548bb92d60ab445bc35b05e522ce0428598915f2f9c16c48ab83620432452ca1d1365012604b8048913b03dc49248958912061424248898f82140c41244959042178c24a82d890c317e432f485d868e0dda427c4cb108717fc33a483d84c607c241dc2ad068e07f416a883395c20dda415c1fd043e2ef401f4013910a004a414c8811051209e44e8826904b223441248239132208a40cc8a11031203644a880c8fef21f43fb47e990ea1fa23f0c86d0fc11f7644887dc8fb721c43ed47d790f21f5a3e0c8890f81022e434808a8f73219c3dc4031803e00c2013c85f004d1dfe00a877e84c30a041304049803e0122022c01f0089011e00f8046807f023c01f403d811e00f2020c08f008100fe014803e807b00a401e404180520102045c86101150046008808a8027230c0094829917e004a413c8db0025209646580129047235c009481991be004a406c8d300251fde45d80128fd322cc00947e19156004a3eec8cf00251f6e45780128faf22dc00947c1918e004a3dcc8a500250206040801280ff01fc0094037806e004a01ac035002500c60188012804f009c009477f90ba004a041c083002500ce019801280ab1dfc02a400d8efe003239dc77f0e751b7e3bf86de8e071dfc38140778fd201da373c80d0dcd1b1e40686c68d8b203436247b3901a1eca3cfc80d0f3d1e5640687948dbb203436e446d905611b2361c82b0d851cde41587368e1320ac38446ff90561bfa36dc82b0db51d4e41e87528e6b20f439a46fd907a1bf23a8c83b0ea11cf641d873c8e0b20ec382472190661c82379c8430de51ede42187dc8eeb210c3ba478d909e2fda37ac84f0de91de642787da833f1e340cf41738f1a05ca058c78d01611cc63c687788e2f1e3438b442f8fee10ba397c7f70fc11c963fb87d683bb20640ee465990521962391c8270cb11c8641186588df3209432c446d8f8211b2217c7b9085d1bd63db842e83bb1cc40ee46f38e5e07720cfc725033d1bae391819e82e71c840b940b18df202c203bc6f500ed1b9e379807680ab1bac02a46e58dca0152363c6e700a90036363800c8d8b1b1400646c38d860032509c02b1425278601689e09a0f188458f467785ca19da66cc2e519b103fe01580fe838f02440e340d180320342069c01901a507a600d81e883cf006c0f34207805a081a1d9c02f07650ede01783b6876b00bc1da4393803a0e4a1cac01d0729114e04a8452807f005c01f403d802e00f2020c0170081033e00c80ce84c3026c1304b4d804a2d3222cc09d08b10ef601b83bc877700dc1dd40498062012222bc09d08ad115604e845481cb008407240e78042039a074c02101d1072e04c81ca839f02640e74045806201120e8c09903a1011e0188046943f00dc50f41078066041a085c033021504260198108821b00cc086439f804a0e7a075c02101d50a8e04d82a2839b02640e64209806a08220f8c02303e1336e0108cda9a0b103c1fc4d038c0219d235dc00d03ce1aec41d873284c309841514d01830e153c032834299ff30cc34a48219086208267ec3610d291d7e419875e99f7159c4c44cf9905e201e421880699ef118c4c346ed8dda01da67ac5810d4933ce28c83290cfd33c613f827d05a933be1b185630d2d031e0638329057533b60b782ba99d72e4c2d646e980aa1fa43744ce98a062622673c039052a08d240bc81710321fca672c2a501ee0b645f3849e99c703b416c4ce1931e183c4c946bf8d7e00323c9c82b0f2509ce139827105a9337e05d82ba99bb195c5de4791907a1e4233bc60509ae19da66dc0b502ee03a266cc04309ae04e266bc4fd0b4d335607b892099a728dc5de4cd18c522632667c61f0d51333610185e099970e642ec4cc98c661a4a4f2c9e500ed331e2ab8c28998b16243544cc38c0219c2660c60f131d32fe3028c0e997b181433a4cbb88c6262265cc0770dda1b5a3ccc83b0f312b7e156835b05e91f3e0e28bbd06f22b7c3e74cb78be20eac32e8bd3093d32d61b185710d2d311e47786948fff179462387fe996724fc4dc896919630a841a68376995f285415c45438a861504033453f8a7a14fc033422789fe155c5f24225844e08941f44cad8ab616ac20f84989957018c032833a99530c4c4b64c87855a31b61a382d49043208432c4c2387821692508c1fd14212bee40185de8f8f07f43e385de944b00d457d47cb8f9628943fb8826981b0084012848897db12d42434b8791ae022a5abcb8717da2ef2376c83b0dd9229e4d584cb12f1213632c8bed093120c6010802509151fd635c86a08fa7079418f82a905711e9e30f8c068da3) (ReplayFast.packedGroup 6 0x27346df85510aba268451180ed1b82370e6cd89be9b830a9c429876b1ab136fe4618d5d90b21b4c428877510a61d7c153834d061a3572658ccb11b772e0c4ca4cb1854e138c5c1893911ea22f46af85630ac20d341868dbb19621a543c287830ebe1dd415d82f505e6028c0b08dbd84f22b3a6ddc30d054e214c42888590ebe1dd43698db985760bd41bb8b5f06f2028c0af82971b6f034437f86f099631a141858cb09abf0a9c271834d061a357c34b4d5b8146356a6dac43b1a09364e6d782f483bb07746c9895f129e254c22e8d47176325545d889529b670a9c5244d939b2636c649f8d359a6a26c26d7c73110b136b631489b09b27364c6d1c9491a6a27026c9c1dd1b46364a6d5c5150a221b02634c2a718d136a63698da7869a36961868d609b47363446185571b3936865ad8d9f8f1a1f0a6cec9a71b3718a44f14d9983c207945c64d978f521c4a539c0cb14e62d6a64fc451193d365622f84610d79360e2888d829b2724f449c845d0aae35b26c8c0ff05ad363e2a880ed1445363642988590ebe1dac369834d061a0ddc368820d1a25362e2ab8d289b1312d43374d69920a2334371429981da2e52109c2a110b9077610982991ad226e4464888b120224fc4d289b512aa15ac2b689b303ba26c26c2c62313c535a614c82131ad2155c49e89ab1352269c2f986330cbe2d3e5a7882c9b0318cc4f14d698532084c4e5889f11ba24544a489af12be15542ac89c7138207762f9865f105e077441a4bdb88d220820eeca0d054e20842358469053a178431b86f10d8608fc0f081dc853b07ec0fb89de8533084c14c8d69139626e44a489cd135e257c15389c10be6197c417882108d611a44e58949138217cc32f882f15e20a9c14e839b0966122405d8bda853b272c4a489c10be6197c41b8bf5105e2bc456e8985054e245446e889f08de0c345b1829d0576078449886bd096e1bec50e80d109fa070c2d34d6f8c6630a26b4c2131ad134a6694865e9ad335bc6b488c310a621643af8bfb15ba1b4c3308945069a0c346c08d849b0f14046c14d85861a0d344a289c306ee1b441068b9e9b0711342d24d69869a1a5c42988590ebe2b74369830d128235a46c0cb63042e0dda6bdcd61128935a632f89bc943b28742434c69862a1fee0f282b884270a6410989ad136e251c4e689bf0aae35a2365c2a116f9084e25a866f0bfe17a41098551094e0e8436589b9129227044c28451138e18843fd46cb98d2155c36589b098d3269c365c6290bbe283442a89e286bf150c3414213896a19bc2ff85e90426257c499895512ae2534461862908a231a2109c2a7096a19bc2ff85e906be26e44a489c1130a114434184fd0b4a1fc43f989c717f6313431085e10caa083410986ca86bf0a9c25a866f0bfe230c42988570ebe2fd46bd84fd1afe16941af845112f135fe49f8d6913610d7e1538bfb0ed617fc2f484b5091e34f42d28d490e4211a46be8633173e177c1d084ab01da0b5c20f802d06be0d7436487a108a20eca6bec45112fd35262288d489af72fb450ec0bb15a20aea14ccd15053228744c9895d1aa726844e68d4d854e230c69dc45b1a49287650e8d4d1396268c4ca8d3b12bd353650e8d151aa6287468a8d4d1adf34644ad4d4d9a2a28746b78d4c9ae32fd42d24a1d9a2a35c44dc89a3132a26bc4af84ff08b60a9c50e89c1109a20843c683a107561f443f787c3130a126c2d285a708ee11d4222811107160f7c26b89309af31ddc3ef823b05e535c668a8d71130e265c4a8845d1ad935de3148b01180935c668a8d7112b2253c4aa895308b613fc461885310a2215c63c8b290f6e2fd423b84750932126c27584ed0b4a169c050838107da05041e081111aeb0e4c06787030f2d35c668a8d711a9624f26b9c1870a8d35c668a8d6f88c635b61538d251185359e51b86928927032c27f8476853334542498299135a26844e684631ace230c4298b29177a19bc267892e9ad71b4c42c4d6991860d6c0fe8d629acf17fc4df8c6513050a6668a82991372268c4d7895f054e118c50e89c1109a0eac51e8984853b071418687850fe22d7c5be85a70b560d241a5829d0a0a140422386e2943b17fc4e089850756126459287ed1a46301214ccd15143a24cc4aa8953053225426b1cbe31a250a66231834d1606214c42b885916522fd436984990936358c14c4d6583fa344a14cc8e9116221cc33784cf0996246c4a681c501ea0e9c2d3837d06f2141428082570531358e2ff89570756253250ecd1505de28741a6830d0d2e32ce42c86d31965358615083769a9317fc4be4a1d854e345450e8d4912752876153846f143a0d341868b031abf214c42888590ebe1dd43698d5d85760bd45af837902be028c0c58d5b8292034437f871c9ab30d6c16b4d578c6620844288692943b118c153834d1a4a2c0a249ca1d12be25544ad849312a128761538a1d1396268c4d78d5588c6292214cc2990dc5287668a8a1d1aa734644cf4a1d9a2a28726a8c6130dc1353e30986c0943b0a9c50e882108c6353668c89aa9a5334a44164a1d85de20bc42886611439352e1538d499186214c42c875f0ed61b4c1a6830d173a1b42249c661069a124c4164d4790a6351615687209a8705144f64d4181a20aea69fc451079534f604a80910b5523fe47f80110f8134ee1538d3988b6)))) (q (q (ReplayFast.packedGroup 6 0x291c70d88631c5501c6708875900e1218e4318e289c571a5c42988510ebe1dd452186d105ea0bcc37081e11c221d44038c0710c1e090a714ce291c5a198446a4def9c56371615383191bde33ce6798845107e1d7c3b98dc49bdf23d443f84e3054e0c646f7869710a621443af876b15421dd416b8a1905ea064c28b8e109bdf22f447a887f09c60a9c2ae8e2d1c5e261c5508def124138be2b08563054e0c647168845107e1d7c3b98a5b05760bd41798695017a36f2716c5610ac60a9c18c8a190a2e291c36089dd0c621a5442988510ebe1dd470882f4948f0a9c5234e2b91ea21fc27189910cc238a61538319105e20b45508af10eea296c50c8cf305ea1a5c28b85631c21389e4248bf50b4d389605084670935388e31989bc9c43111c2d54e1f81762fb270ec4b5099e248a10ec019002e087408c4e1b854e0c6448688f5011e0254330882f106a2bc43d482bb0176122c1c5839b11e217f41e64e198ec62b9c08c4e178da231a470ac1e113d9384e23380a9093538461538c6905761b1c051871f0291108e2118da29b63063c2d3442383ba0d6c2118db09c1f0a9c706c7211089382e153831918762b4c42988510ebe2a843ba8d1918d2286417a851b1c161c643704c3b854e0c6437386ed0e3e30ec50c851b0a3a1b84523cc6904a6291c3ad4c3b854e211441f875f0ee6382c17a4423854e0c642898a19107e1dcc52d82f30d2a1a5c13c84230a26286441f8a5b0d2e15842b1869506320a9c3b982f304f20bd44248bf5108a1d7c63c8aa109c62ac44fb8c3b11ca22b437389dd0e3e052406682bf08ee07546fb4dfb819a0afa61dcc7913ee1a5c2b1869504f22c0c3af82a70da2346463482bb03c2032c61d8def1bf5108e2b185131432211456e84230cc22512705c2a71a320aec062814893ef11844fb44238a2628644228c79156221245fa883f14b62b743af82a7063219843688d1918d20aec46a890d03c203142114e09941a1be2700c6730bfe136a215c56f085537fe2b78b2b162137ee46088f9084530ee47088a908452aa612182f88847085c2b08422842f1bb46fd89dc83bb077410b895f12ba25544998e0112b60d3455486971bfe2162554c5510aba2544554891b038a30ec3c08a811c0f188c4ac4aa98d0614d429982ef155131460768c509c0b032408e4e0192ba0d347004e03838a246a5d1c4c1095203b45d14e019266198441c8dff8da61a141858d609bfb1bb44ee8dab1bfa37dc5fc4dfd819202fc6fdc6e1062a1afa6fcc4fd0d11358e2ae8dcc842f085c4dc8cb385de0d341868dad19661a5210bc217128e358c4e64df788be118435f4df5897e12a26b1c35b1ac537ce69286949ac726fc31481fd1ac61a526f8c6ed13ba1bc436186e11b560c526f7c4c31bdb1da442882d70d2e03b45454ddd93ce1dcc52d82d50d2e1a5467781f50ac237725a7c0fb0d79085e5a7821703b937ae3b18a751a462d6a10bc2171b4537a61868dd29bcf135c6ec4de588b6268a6f1c9ff176d378609e84f69bbf09e437147098cc220bc53687089bbb1b14361871f0de2052413c82fa9b930c2c09e82f48e131bb437889dd0dc236ac18a86c3071f11840628bf8862b117c1c78474842f0a9c1a6830d1ba6138c3848315042e1a546e4855d0ac2158c6ef86d10eca20e46ee4ddf89c61c2418a8dc90ac615842ae834d042e1a54153830d1ba62e746eec661054e23544868ddd0eb6279c3b982d71a4e02a417a4ddd854e346415d80c51bb92e76416883913ce1b4c5ce4ddd91aa24346938ddd0ed1349e16b8cf11a4e03fa6eec77505ea36f41794dc989c6085c46144238846169210bc8530ebe34641538a4310b21b4c428877515ba0d3418688b706ee0bd417986d10576085c0ea80c50cba052446a871d1baa1b0a18ac2a709c623944568945069a0c3418a86610d2a1a5c41785630ac22bc43ba8d1905760bd417980c51b79281e06284788e1337243848ddd140e1a44342830b1bbe1b42503cdc91bba1a1418586d1140e1d6a6eecd8d1186158c342830b0d2237746efcaf10f0635826eec685061607940f082a709c6346415d80c50542188c31883770f061dd417a82f3145b052451682429bb317fc337470993c637642ae8563069a214c3af8d1910a21dd43b582a709c61a1418582bb05ea031406581490e3a1c246c84ddb83260b5a6eccdc91b1a1a4a6ebc4bf07d1375622f87209b93373c2a8855d12761a0c29a8533054e0bbc6e48691061a2aa448c8dd381962d7c6e8caf305752aa626184a9094e040c0808159155213ea6e4c8e710e2373c34189f30496158c271834d1b921a526e7c34d0d2e0c5642c86d310a21dd4429875f061a0d3427186d1116e0c546e44dcd88b6126a45bc30d037a0de218ac315054e093c45b4dcb81ee24626e4c8530ebe34644288775054e0d3418682f505e61b4415d80a303aa371e0a4871d1b831cdc0f34d5f88b61c8268cc2a7062e32c606682ba969f07746588d5f169e273201ac01100692d3e68c89c90cc220b44f382a7169e1a446e04dc58576058417a4dc1928e0b540fe89be969f27245a786609b7f0ffc3064d199a3227226ddc71b0ea6090c17c80a3029136e601d83cc9abf36ec5c18991127222f447a8d5f0ac61584330882f10722bc43ba86d3054e0d341868db8996307742718cb11326) (q (ReplayFast.packedGroup 6 0x15842ae893b03ba246426184a901da37b416b8af10eea323c68c8b6910b21a526e7c34d054e1a5c4298dcf127a117439041459bd228b44a382ef028a15442ab855d127a24ec29784b5144613dc24381a9016e33b406f8158828b11bc516834d115a21bc34b885310a221643af86d31bb6391c49e82a7061a0d343ba82f5028a05041798c010576076471e4e4788de138c6ae4e45898619d2721c0ed1b99363622d8498945b0a9c516834d061a0a841bb87850f061e043af877514b60aec3688c6905ea1a5c34a8ad302c207840cb85570c62188c46288fd1b762772516cd8d09c60a9c5968563069a0c34150869506ee18c431187850f061d7c3ba8c6905761b4417a82f3014605840f08a2c9c831de43f64e3f8aae2cb217bc2f718d21b0271ec0d10df62f6c35e4e3b8866115a71cc4511b7138de60289829c6b132c5874e338a2a03345db4e31831a0b5a717c751048537a635b80049b2f14146cb4ddb869a36f61868b5e9b2f05042764d3f8dce1cb269ac5ab0806169a676c177016a0392674c7750f052ec601780291a7e22e24f4c5f303fa197c4f48d12862f0a9c18b4b69854e0aec17a82f3018a065c6de4317862e33b2128c2fb05ea094413c88c39b5627723a9c40b0d8114663a982428a2f1b4c1be42dd805600b416e42f7854e0c5c5b441dd854e37a2002c1dd000a257c4aa82f712a6140c5d88ce910a10bde00281dd12be255427182f710a621443b5877519d20ab41ad851706370c6c12982f28a2f0d6c28c851711d221cc3708719055a0b5c431871487a3111c1d383ca85ef00140ee895f1a6a253c17b89551bb6230c27e85510aba167c2ce8951096a288c6c48bed094e19cc24280ed0bd202ec1d0812107160f4448d894d022e365c1e24ddb9a6a253c4aa8ddb108a1dac46185510aba254451180ed1ab30ab46ac4ddf869a38b26edc8c31bbe278a17bc00505ee214c56e895b126637bc32e42f7800a256c0ee895f12aa0bdc461431d880a1b8a17bc661105e1dd427188e9116221cc2b18561063a145c28c835b0d2a38bc4ee871b0d820c6c12982f305ee0ad40a4431d8ac2158c330882f154223a445888730cfe0c6c18e835b0d2a376c717c63f12ad38a607684a89bdf17cc4ab49eb8be607f44f5865e9bbf19fc18d831d1bbd34d64aa851311d222c443989331a6a256c1ad8def108a20fc5508c790ed6296c58186950d2e2b4c4a885631c52246c15682d71a2637b467880ef03ea12fc4ee86f11bee1b0c4a6838d08e938b61898b5e9c570e441e64e2989860ab46f648eb91d600443f44def9b3a25526efc9550ac2158c47488b110e618c46edc9dd1b4718643604d9d8a262aea69ac9550a2619844178ce995422aea002c0051b452d16602898494fb2a8450c47e38a2633a2002c00503ba1f8c49f893d06b6108a3f1cd35000a07741ad84230fc620fc52d8d9c8fc7108c47e88c5110e33cc7168d4a8847140c2ab8a1913b21a5a002c423000a252448a889f1372138c15381dd06320d1c67987e30eb61d944f3877310960bd41798a1904a6145c363871f05ae218e0c980a902911f8e4ca8a7d139633cc48a889f054e0c6415d87e3108a20fc3b58c970ee60bd45a288631bb638425a2c0a301a21bec38c82d7032605223f1c319054e0aec05d8cf3122a237444f8a1909fa145c5f684870916268c26784cb071624c44c280bd0076385c23283a30fc60a9c17a8e11032e213253eca7d168a2a8c50c4b4586320a9c15d80bb18d226546798915113e13f428b854d09161b943bb839b0dfe0bd433089851c22028c41b819303160344573803b0235218e05d899510c62d142658985007611346ef83cb075627026efc5f51381218e244838b0736261401d844d10c52b3e22383a7078d291e0ce855b13b9218e1e685e90cdd1f8e3bb8c9716520f1c2ce8498832b065470840058846138c0ee8005127e0d6c480888b11920a9c18c8761108a20fc3af877314b60aec17a86950d2e2b4c0b080a30c62065c5674761854e0c6450c840b148e147c0b2816f05ea1d5e15d875f0eed147e28f86c70fc501c653e82ba800b108c27181dd06b6001449c886f11ca0a9c18c8cf300e21a5c42988510ebe2a843ba86d114320bcc12781d50a2e11b66e086e480e333cc45688e5054e0c642b1856100e2211441f875f0ee6296c15d82f505e61a540518dbc80e3157449d85610ac6154467988ad10de23941538319143213f428b859d00e219844a284b517da362424284a7017617a41c583a107a20aec49b87610f520f12038c2a7105e20b4578877514b61b44179869504ba377a002cdef09c60a9c18c8cf310c60004422883f0ebe1dcc52d8a430da231a415d82f505e62c0c34a869703c2028c13c856302921c7438f86ff0eae034412186330e4211b400289051c5d000667982a70632286428b8a4700021a5c429885110ae1d7c3ba8bf514861b4417a82f303c234f437480708003286427e865b054e0c642ae8bc5000223e425a8bed1bda02ec4fd4bc584322f1452140018ac60c645238a190a2e33cc1538e2d0d8e0004015871f05ae05243b48e1b8eea0bd2679c2a7063233ca431c4e3054e0c644318845107e1d7c56e877314b6290c15d82f516061a5c051856302921c7437f80d10e4211b40028e2f0cc22432431c4e3054e0c6450c84fd0a2e) (ReplayFast.packedGroup 6 0x24f208fc5510d620a9c2cd8d99127a15ac2b685671276047c49c845d15660c341a688ad11ca0a9c15d8d190196031421a876b1a4e0b5c34a80ff10b21c2c36986e705360dda21ac34d0f0a214c1bc835d0ead0f66153834d061a1a5c429875f07b21354263891916a624e21ecc30d069a0a9c34b88510eea0bd442c86d310a61dac3af859b05760de41ec80bb02c2028c0c58da91272032c0e387270e0a36421ecc30d069a0a9c34b88590da6214c3af82bb06f202ec0db83d91abe24e21ecc6b10a7212342e885cb086a104c33783d908a909e600282a70002352c3a588d912220d3418682788e970a9c358874b09aa131c25d8d991b76261c491830d1b4e2bcc5a9474b8d6236643a58af10f06369a08fc6b10a7236a45118a1d023e172a50ec6b10a7236a451185cb016605f4072474b8e960a9c50e8e5508ba0d3472ccda51caf1c843c24e55931a2a061a68da50c522a043c04a1d854e1ac450e474b869a36943c0874b134d36ee15385710ade159c46288fd069a0c346d287850f061e043af877514b61b4415d8c6905ea0d7434a81e102c227743118dba9ca7149424346f78dee15ca50ec539143939465fd8b1c800b00144a2834d149a1a543118942800b0a9c002427984f23692727c4450b9d393604a80930ca937f604c809d0daa17321aec35d0c621a526f7c391078937760108025110214e42464da98a72121a6ccc5290d0534a6017802b093900166a58d2911aa24341a680049af71b9c4ee87e70ae6117436083910a0e11d2694c8611b5220e2002c005061a09e63c287830f021d7c3ba8a5b18d21b4417a827905e532ce25c8ba38a722c3a14bc5290d15089e2628525161d00161868d7a80030014659800112be25544998227069a0a8414b85510aba25445d1894d0bf611446948d8b98ce1a52694ce0712bd2e8e25f84a70742255c2f785fd8c521a544298bfb19410a5e4aa834d0d2e2154626893305420a5c2fd84511c0e195214bc34d0d2e2164369893305420df40de8377061e0c441288855189a214c3a488e9116221cc70382970caa113c68686c10db200fc0fc821e852f17bc4ab4251838a0df2113c00112ba257c47488b110e62554499895b1b16253c11385fd0cba20bc416883710721dd44f38a5b17ea1b4c1a68d2915a61a545818563052e0ab416b8d2708c20284054825117f10a5e1a681c51c4e0df4188830f052e27746d586c1089a16b2113c001129a256c4aa895f0cc220b44f38a5b044e246c1ad8697160615445d18950844f00044ad895512ba362c4a7866110721b4c4168a5b105e29b44af88e9116221cc499834d044e0714713869715a60df4188830f0ac60a5c6fe800700160acc6ee41f783ee17826c5c00112b6257c4998d8b129a17f4330882f0eea257c4aa8d290aa2155c4a9852f09ee1a2c09e830b15bd362e4ad89551b3214bc4a98def1b1536664ad8955149a3662713c34d16bd36661cd8d5b166a2542000c005000232ce33d86b4973b389c50c42998996392a000c001139a2e744a482a1061a393418682a7057602ec4dc8d990aa232cc4ca8b531262393c3c287810ed6385c22d89a309860a642544e4f84262522659c55112920a844dc8cb30a5e345425a84a710ba12241d0878507160e6c64b898508a217ec1e24e0f8db61b926ccc94905420c347268e0f132a252468c830d054e0aec3688d9905421e343c0885c9b332524150830d122a237444f84711b32113c2d28e3910b9383e4a482a1061a383c726caf10f062172707c46f12920a84186891511ba227c15382bb017632cc27e852f135e383c0e18dc506fe38e636987f89c1f31a4150830d1c1e385c3f687810b4a169c1bb844b089e06f41a486e29c2f0a9c3c64e0f861a1b440f082a705760a8423584691c2e1b1422787010b4a03443fc86d316f932ce150848b090e0e6c267898512622df42fd8785192e32ca6fdc5a51bd306442d64b9d800225244e582a7061a19844178af116c60d1c5ce4dc5838605bc2d34d5d8736356e259848499e7028407f4cb387160e6c71c8984962314bc24348ef8a5e2c3a3abcd3f038d00060008cb28a330a9c27e84e517da0bd405d875688471d7c15d42f989ae210a0cac6e90eb20c64153819484f32b4c34a81e1032e09e40a2c9dd0c461462000c2a7028a19ec18c800111ca22b417c89390a262864422883f18f21dcc52d835b08460bd4179869715a61a540cb82790aa2277438d893d027a24e427b84fb0822153c0ae89f702910be60008145063237a4153835b08460be434b8b030aa224ec51180ed05ae324c4f3859f0f020de217cc46f1ab900060a283191bd20a9c000835b08460be42898a19108a20fc425876b0ee6296c36982f50d2e2b4c34a819705ba23bc049885c91df0a9c41f877305e609e417a88450ebe38f437389dd0e3e383c2308df7029207846fd42f9884637144c441959456065417c4001828a0c646f482a708de23bc2ab856306b62c446798001108a20fc3af87730576356c17a4b118aae000442586d31c5923be237835b0846357434b463d8c7a0ea44778b109c970e6c2444e4988ca126217bc61905ed391e5508dec9c7b006400d82be9b9f140c50c4b698c62090c3ac89090dd128b604a8d0c85f30be40f08242828b37a41538a2d11ca22b41a6830d028a24e46e785510aae))) (q (ReplayFast.packedGroup 6 0x285607b81c5054a219c00a80cb08b6045c387870d14da2bc44f38b2516ba0aec16b87611b9a127428885150d130c7c50a448d854a003c764888501ee12343588eaf01961a245e189ff05762e042a884fd0ec61fdc57384d1022e06dc2e546899d9222142468eaf019603dc15286891b763a92246cec9110a03dc152800f104e0c8c24684c709a2220443e8b818196116c6a582bb0eb61d8c5928ae71701123600788270646017402d82b706863b2444280f7054a008424684fd13fe20a47298c93068a0d1c1a987d711420c0c3578d090d4927fe06589ff16b912361918ec9110a03dc15280250042123444080cb17860aec2a8875b0ec6279c57382d7022e0d4c0db88a10d5e172a764c4bb181a220476484fd0196043c15282b70d120aec5788ec70d5e2284767c3531bd91a26007830b0646209c35886889d93003c764882706460a940658ecd85761d7c765c84516a93b2625d810f056e1ac4763c6730cde18041734ec582322e2416c4ce587563392761c2d91d83279c3f64ebf83ca1b021b1c36305ae066c34b4ebd8146051a75dc36301e60b5a75cc66117a72f4c24e4eb7804a008475ac52f09151df6363877c9d670e8c4ef4eb1896a3032757c00f1052131c6ee4ead991e0b623e2c7c5177929c622e8a709d572d643ee4db18abe36c2754c0fd09353a9e2f5889094e3032c5384e95801e117422d8e94957f07f455f88609527188454948b7869622da752c00f09fa14a43e08ea388ba11da584c62f16113a86317856f0d3105a61be816906ed3a7e200840317953a760b8837902d6059c5db417182e205b45db4e9b97760dda74ccbbb06f13a5e41b8bf5106a313432a83710b593a5600985890f81047e2b7811e9d2715f43524e9188a216b2747c0c505753a3612e86e286c30d8467886949d17003c27e85131d1320c44144e8786a60b52742c66110453a0e34288269cc7398473181cc9d0303b40db81309937008400f813b026e06dc0768c9a9cff0de42a687849cfb016c010801f027604dc08181cc9cf7017400f8023046208d414182a29cf3130c73bc2e50ce539d615081fd043539ce1d58c249787116c0658bc3177939c62b38b2c9cdf04ec09b81a303991d7622d875c9cdb2bfc6024e3b87ca38ec1f44e6b838a2d045ae4e6985421f6a733c43b09f139962a386828b6f38e41bc41d183a2072c2db8e63834a1a9272fc6ab0ce6008400f800f144e397c26188ab026239860d381cc9cbf3294352829306d206bc0d281309cbb12c42434e5b81c20b2272ac30b059938f624e8c6f0bc52b6656c83ca9c3307f407b83ab0bea00ec5bc87d50fb22ae438b8c8f043e046c1b882da9c230ebc1d889de9c170cdc19c80669b771f0c3e689e70e2e0b5c1b7811686bf0ccc1af4d9188ba124a6a5c45b019627fc23c4cff90421da24fdc9fb0ed132461a3897299130a946444265860609941844c5d862620ea61dc27703b209025e2c2a10bf219525b4c2d70ec20d443764aa9920600444124a15805e1b0450a4a718632142415d8a7108ed28760d48106942b10a40ce89dc8ec30b5c13d82d88eb311941d1849c817b02f415582ba8e97180c02183e48d23119435f45d18042009424645738956147e21f83ba8a330f2445c4435812a023c1e688f087b31174276435d81660392002c00500060bde307894285bb032c0384243942a0aea08fc62f074e3172001c0050002047c6a5835b000501be0b2851e8007146417b869106320a9c03782dd05ee1a44001875b0869000e50c851d0c36146c37487590632183c28482a70ee6296c1ec82f306ba000c121443585ee286428e861b0d22146c36387e70632142403782a70b360aec23885d11c2210d42b982f5005e00ac3bb8b29093901be039806f00ea15ac70542f78d22146417b46918cb60a9c5e24519920a17bc3148cff1c990bde18c82a70b360bdc28c82dd908a20fc3af876b0ee6296c5158c6905e60bd41ae869503c2065c31182430eb20b7403b4519863228643b085670e9622f428c88c085ef15ac56989d90ec1065600c80170432290c70c886a828b1c5c3ec411f800a000417b8145023e06541a6890d11aa225c18c82a70ace1d2c4cf8845097a12c43af892d16a6264208fc195069a243446a889706320a9c3488845107e1d7c3b98a5b07b20bd41ae8ad31322065c08f89dc8d2306541a6890d11aa225c18c82a70b3628643b0851d0a360f643ad8b53086a24b42b884bd133d05161ad8195121a235444b8319054e1a442b5856d0e96211441f875f0ee6296c5158c6905e60d7434a81e102891d2e2b6856b06320a9c50c861b09ca143428782f50d821cc44ee885906b91a460ca890d11aa225c18c82a713561a44422883f0ebe0f6415d89910176394a348c195121a235444b8319054e166c50c87610c3214741ec875b086a17460cb819b05ea32443bb443586320a9c7058e111b260d721ecc319054e1dcc52d82f506ba2b4c0cb8c3a862f183c4e1419586320a9c2fc8861105e20d44168aa115e21dd46268a5b1432186c71e82b906ba0c5c30c860f03c206541798b690d29065618b82a7063238f43488e4d0dc206543a884e51551047e48688970992047a17bc00506b61a5c4298add0c1e21844e1427989fa286208fc2f712590016000800504f2251c35883d9023e12ec49d85671b32) (q (ReplayFast.packedGroup 6 0x4c42e185bd1bf20ae418583230d0e209a6fcc86710be005469fc1e51c2932c6152848d1102003c41181d110da022c2698b651142100c331882f15e22aac4168b25106a1ea443e845b10ce217c00a83c90dae1b6c37683a70932127421080fb078a0e441c686e50d7e0c7c0f182b895570c8465843c98cc620bc5368867002a003c1e4830b06460c7c41386c10d5a37e2201c87d0be222421e4c663105e20d457887a905760ae4062886710be00541e486bf03c2078c01e8aaa8793219c00a838d07462f2c1e283c908063afc01e4a1590be005416881d31429085614a81f3003e008c2f48215045e21c25b2c1d110da022c269887d091a2204007882308b6166c152886710be0d4c330882f105a20e453689e7164a1b4c16b8e9d01fa2d9473d8e2b06f20ddc0e382731a7d37e61c88df9179539ee2b783a7093138ae185800f0cc220bc5508af1105a296c4f38a6d06a620e43698e9d054a0b5c07e8e2b1d052d96007848d1102208c330882f15422bc44168a5b13ce29b41a988390da63a7415282d701fa38ac5b288269c570d4c152886710be0054191869516aa0ae45698cf10a363a325b2c2b7054a0d4c2468881001e208c330882d13ce0b5c076802103a221b400f808b0b8604c4174820b0b7603f441c86d314b620d43d4882f14da134c43e859b1d4e3a845b2829b1d352d9674e886710be00544ee86ed0dae1c9c01e81c706f20c7c555c6c11d3e38aa3f3c1b70265022e15b81d110da123c18e82e9001e208c105848d1102116c24781d110da0a94433885f0042007c00a800f0cc220bc416883915e2279c59286d31556022c09980ed021a2d1c3b082d9093612740c4830b08520aec15c86f1018a074c3a08e11040d022e00781b7052e022c3eb4297868e2d92045c1d110da07240db805d00b6003c14b830b06f20d141a988a10d5a2c6c0ad830901161f9c353408b8b06022c5f9c28d0d452c6e3568d98852f074443681c900b6003c58d8bf3052e0c0a6eec6230d292fce02d800f06d60a2c1838297852e056a58dc05d00b6003c3568b1b02b60c0c1838365048d2aae33088390da620b44f381d110da0adc02e805b0042007c007882706860c8c5a38aab02652d1e24782a5001e03b408681a905ae06bc1a38b0986061f5a555c1d110da017402d800f036e07241bc8345068e0d4c3eb88a106060c040ad857d10631aa43f3c28d048d12360e8886d0992303218ec021003e003c09b813b034604320e8c1d1001e0a942468823063a209c3f38831105128563ac86be906313f4418431d801e123441181d109fa2eec18e46f78d2e2b4c37b431d854a003c16e8e8883a3003c246882303a22204065831d0f8211745fc431d863a223400782a5091a208c0e888810fce209c2948bbb05b91f9e19182dc83a30c74446800f004a00840e887c10a4a122a3e2c343060507463e283531142003c1a387d7068a0c74446848d1046043c15b87e703a22aac41347e789c60c74446800f056e017402d85830b0a3424045830306120d0c14686ad0d451f1618e888d054a285458488a10fce160444280f708c61f12584c00f091a2fcc4114a15863a223400785510fce22842b38013096230323f3c31d111a003c08782b703a2209c64980ed01ee2a2400941d188de017402d85391bba1ab434386a10676074435285cd06ca0d9c2bbc43701150c76007848d10460adc08782eb054a007c01181c50cc220b441c89e70da60c7416a837d03e60a541158e68863b003c18e8827091a208c330883717ea07145848be50b5a15dc4148eb70f82154c0098c0d0966114443e4577869e219c42f8351001e12344118b0917ca0714330883717ea16b421086e70fce0d4c4178a6d142a2d6c22e85769613003c1a988a106a20d3c2468823054a219c42f801500be13f44188881142a0b7427f85110a2a004c18f87c10d8216244ee84f508360fe218ec00f091a208c33088390da620dc5fa882f15e207142cd82a50646031c15c8b5f16ee0d3c1a88e21038a219c42f801517ca16b4210831c891b0a94007848d111a2c244138b81168e20a25c0c3230196144c7664b47968e0d441a7800f1612209c191848d111a303475884cb110a21f45c0884516aa3886745888c99af156c7104b8181ee0a94433885f002a1d7c3b58b29017a0ae416c875903a61afc52389dd074e342a5a3c00f1612209c191848d111a07141528dd306f220a43c28eb10ed6280c4424b09801e2e040098b09097e21f46dd848d111a3ac444080cb038a0a946e9830b0d0a003c333866b1cf61f6c1508b4706fa2b9c3c44b09891a22340078b8100263ac44408dbb054a3abc6e98321063e1aac45080cb038a335c07680f301de3b245848a8b0b4d2c26152886710be00543f887ed0ff231e43af876b14b61b4c15e82d516120df40e9829b042d3b26433885f002a003c27f8dab0f8212ac254843f0aa2162c045826f1a1a27742d58aff16113abe08782b71d8d36ee02d800f068a0d1c1a987d711421aac35186a50b1216442c98d4b9a12022c146830899af1234446800f1702004c758888101960714152805b00be045c387870d15e2279c15d82d706160c341a283530fae228418186ab0d0e1a9427885469703123444681c5054a003c07b8a1510523adc3e084630aa62fa424d88a116521aac3f88cd70d05) (ReplayFast.packedGroup 6 0x22340e8886710be005469389dd018a36ac18f82ba804b00944508353011622340e8886d054a219c42f8015001e1e7c26181c910461984416883914b6279c3698cef0d2e1a54569859f19e20de44ee8831863e36aa3cfc02511420d4c045805b039a074443682a50042007c09980ed05ae1dac42986951142003c15ec62310190726247886d054a219c42f800f0986208c330838f105a296c4f38cef0d2a2b4c693402583a221b40e4800f054a009426184b7104622043308e951a6d00960e8886d0116016c0e680250042007c099848901da0af444045b3860615de3558342857b003c0e485890f82022c44684ff1d2a003c1528721108a1f745aa86591042209c647882f05ae36ec4e988228393074443681c90116016c0e688690aee0c2c2d982bd1132130c3558ca50d4a1c2e50f84a6857b0c8418f81d110da11b4440808b111a0a94010801f057a19841b9882d13ce0b5c16a80ed0266130438547359c1e00f2385c21501da0a94330882d13ce09cc41b8bf5106a2834433885f002a003c25783a107761f7420d82030bbe1c240cd8b1288db12dc60642bd8cb6123c045888d03a221b415282b710ce008400f80150cc220bc41a882d106e20e45368af10f52279c5fa86d305ae0b541be80ed037a04cc09884c105d221f410583b7000e03141c782bd0a2211b21dbc86710be005407f87070e1636ac36086dd0f3e11346c18391062a00f435f83c7040610a41db45778392022c02d81cd111a074443682a510be0054007848d068a0d3c1a88dbb0b661a9435488230d02187c3ee8ea713a620bc41a8af1189a283415c82bb199a15dc2e8888115561cd432a825d14591cd64e9883717ea20d4506886710be00541b8829f1a1a1c242d584290bbd15de4e988350f5231344178af110ce217c00a84c1096e21f4440845115563a5c32a8473053e0f141d48708891b123c045888d03a221b415288670042007c00a800f091a0b5c0768133098612dc41188810cc220bc41c8af10da60ae415d837906ee0b4c12a80a1037a36ac38380fe891b003c3b58c8f0f0a20e41bb8e85001e130c73e82e51cd10b4e045888d06f206f41bb848f03a221b415282b70042007c00780ed026604c426184b705d2208c440820b0cc20e3c417882d01fe2bc44f3870705720b5439a825503a6079a0e4c08b00b6073444681d110da0adc02e800f104e0d0c2d981c9098612dc41188810cc2144c5a541c98116074443682a50042007c0078e7d026603b40e48a8510450726191808b111a0744436800f1d620b9444087db0a262d54152884510961d7c3b586d305722e6c169408b80ba016c15b81c906861234450800f0116004c2c085770b6701740078345068e1f5c41883008aef0a9400781c9104e0c8c0e8886d0116004c25e8c9b091a22842c0857701da048c16b8c93191e13f441c85cb0d5e3a122bbc323097a008400f800f02662a2457481b711021f041bc850909a721043c1448d801e0724413832303a221b40458013097a0a94433885f0042007c1a9848d05ae03b409981b706f21e143c0875f14b60aec34a8ad306c60284693448d8646219c42f80150ed21dac5508af10f0a214c5aa82b907920de434b869515a60974205816b04ea064437141c983a221b4007808b002612f41528021003e07244508353091a154426985b9165a314409944d383922284007808b002612342a8835303a221b425e82a50042007c596885310b21dac36982d701da04cc0db85b315a20de2246c1c911420d4c0e8886d001e022c00984bd054a008400f848d0d62208c753865f105a20e44f386d305ae03b409981b70b823a62246c1c911420d4c0e8886d001e022c00984bd054a123407682d70eda323c5068839094e0e843ee8e85001e19cc172866f0fb617a45c7448d83a221b4007808b002612f4254431d8e82081a0e4c1d110da003c0458013097a0a942c086ad0d421a946a58293063a208c24681c90246040c2bb85ce839312f44348021003e04cc25681c9143d12360e8886d001e022c00984bd054a008400f813701da0b5c64787dd1072274a18ec00f144e0b9468487da8117074443682a5001e123c04584d5063a0b943ed84d311421abc6a58d0903a221b4045800f091e135426988a1091a1abc010801f115604cc2d986829a97016c0078345068e1a9435187d70b0616142be8d4a9a131354357866f0bd21a8430f8a111121123604584d311421abc15b805d00b6003c4138343091a016c0078345068e1f5c35283030afa3422246c3230116134c45086af001e0744436848f09aa1234440845b054a008400f8e5706f206dc09980ed1156324c27e85ca9c570b9470ac7db196307f44484b6586460d4c152885310b21cae3af876b0da60ae416a820d0791134e1a9800f03a221b4045848f09aa0c7417287db091a220422d82a50fba07f467f82d488431ac46cc44038ace30021e4c32306ed022e24688810b36074443682a5001e208c04584d310fa2d9445084030cc620bc416883915e2279c3698aab0b7a10841a7827306fa071c394872b0db60f222dec2a506a203f416b4421854a1234440800f10460744436808b09a6100c331882f15e22aac4168b25106a1ea443e845b056e219c42f8021003e32c436c89dd074e126424e842101da03ec1e283cb07220e3401e820b05d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c602e805b039a06940d085b31cc5001e00781030fae0094442808b111a074443682b700ba016c010801f1046198441688371072279c5fa86d3000e0f441a280b11052174427e814b026606dc0e681a10b4e11b4181414b800e003c05888290ba2208c01288850cc220b44f388390da60f441a282b700ba016c4558b4706861a0435240b1801e040c045888d104600944428661105a279c41c86d3000e0f441398b25105e2bc453682a510ce217c00a845b1556052c16c8dcd093a02c452381f5072a03145e58a1507221a2415c414b804a221422d800f02061f5c045888d1046198441689e710721b4c00383d1068a09cc2de883717ea2c944178af103a221b4152886710be016c010801f002a03b41688133029606dc0e681a1195a169c18189dd06160c746d543d18116074443682a500b6008400f82d701da0f44099427383a221b41528021003e0d3c139876106fa123607687e6889b0c7c3fd4447863e0ae412ac25506ed001e0128007054a221400788230cc220bc44083a388b620820a5c3450cc220d45068551092e224466785e681630a94012888501162234330882f15e22aac22d882d13ce16f441c86d3164a29b4433885f002a0b646e6849d0aa6291c2ad871b0de2052c3ce80b1072a2f2c1c089e107690e5643380150b3e36ac18f831d96ee0ae20fac867002a0aec4188bb6816303140584007804a2214045888d001e208c330882d13ce16f459281d110da0a94433885f099a21f4107834f03ea0e54003846701f60b6424d849d0ab60eac18e86f0872b11bc330883717ea20b459288350f5220bc578886710be0e8c36c8a4713ba00f422383a719ae2b3c2d28499089a101c23287010f2a0e521d1c46f0dfa0e8c226c1c306de35021d1c6fd08de219c00a800f0746034415d8323063e209c3608eb7089a1f042a985aa87470c8415d816f1d2107d6007820f069e0094442808b111a208c330882d13ce16f441b8bf5164a074443682b710ce217c010801f04160ba40fa8a4713ba0e9c66b8e81093d07d615b820b05d2003c08187d7041e0d142378025110a022c44688230cc220dc5fa882f15e2074443682a500ba016c010801f0dfa07d407683a302620c840e681a105760c0c6e2846d8686154c75b87c083eb003c1078345004a2214045888d104619844168b2513ce0a9442f801505b21d640fa86bf08ce126c2a885530d4a1f0475b86b887470094442808b0cc220bc578800f02061f5c0e8886d054a016c010801f01da03ec09880d1039a068461f82ba841f022c446800f1046198441c86d3105a279c0e8886d054a0adc02d8021003e0b5c07683a3041e082c174813107a306dc0e681a5076f068443443a38642070c73f420f804a2214152808b111a198441689e705ae03ec16a846f0b7a20dc5fa8b2510ce217c00a800f041e0c8c18f88271d6e1f0423185531b0e126436086e5074e0e8c4ee81ff0d85083e0128885054a022c4468661105a279c16b80fb05aa16f441c86d3106a1ea44178af103a2219c42f82bb076e0dda081c025110a022c44681d110da0a94433885f001e0d1c18681031052083c26784cd104621f43308e7f105e20d44168839038606f457887a913ce1b4c36882bb1a260b5c1bb80a1041a0ede10a827301a21bec38086ed0dba00f41e8420f801e040c606882882070d1c0128885011622340e8886d054a008400f800f08b6040c10788270a26324c72b80ed0fce0a5a107c103041e226415b805d00b60bbc19d82118d561a12107c2b700ba016c177833b061a0d1c012888503a221b4010801f0cc239fc41681b713ce2d1c0994103811622340128885056e017402d82ef06760c340e8886d054a003c08186611132135c43e82110ed229b45508af115561b4415d80c5041e209c72f86ab05ca1a1c3ed84fd17960e441c68df8842307444368025110a022c44681030cc222641a382ef054a016c0078d130422209c7158e5e8423116c0e4c5131c1a2862081c347004a2214045888d03a221b4007882f106a20b45368aa115e21ea44f385bd1a26040c26b887d0392209c107c5131431072618686d103a60a9415d80c51556022c4468025110a0adc02e805b05de0cec0e8886d10ce217c00a800f1cbe1aac17286870fb613f4634821103f2083c1e8821682070c344178af10da200944428347105a279c68981d30b7a0a9455588390da62c94045888d08b6219c42f8015001e208c1bb825504e61c242ad849907621f72012c1d110da003c58484c31046198441c86d3004a21e41a3830d052e06dc2464025801e0744436808b111a00942368881010a021c0e481ab035a06840aa87c109fe040c1a988a105a7190c3544103801e07444368b090986208c0458025020611b4440888d071e0adc010801f02620ba410582a50cc220bc5788aab10721b4c41b8bf5105a279c41a87a914da130443e8189091e0b5c16982d483930744436802508da22040078b090986208c3308b1306ce072445042d385a60c7c1db4b13804a02145424b0983a221b404580250206016c010801f15a304cc73084a8950b0174123830890d3003c1bc829706162c223cfc4b7091100960e8886d001e00942368828839320b452d83530116223424781d119de1a54569879f039121062898b548f3f20b44f382a519e220bc57883530116) (q (ReplayFast.packedGroup 6 0x25442f683ab18e2228631089589133223416a82d703fa03dc49448919266255c41d894a911b266c6b28964910b0a7c371435f87023922003c00706bd22060038e0a806b001c01a4081800e020203fc00700fd00ce00380328107001c0414037800e00da43ec00711bd150e00385428a7f001c29f4879800e27ca033c00700cd21d60c3817b060921c62b3869290db1334072486984d20a8a433c17902b1217e1528caf0cbd20c62ae85a48ff71274214849a832303d424d8191022d0e5624d8395022d1f1607b81168f2b2c8c23c478b8ace2f0236ec4d10cdd1a261d5865188c6154c24c45fd877612ba0cfc1430696067a236c46308d9174631986948b6711141f14577852a0dda236c56709350f460e2811684e7144c5c0865716b508562b38696841f118c2a9849a8207144c5e5405b88b61272011c18f03221a5a010caa10f05005613d8014803f076c0e982b8802b09c41bb400f856211844104007801e083c448801f001e016c4118ea70cca20bc5368273111a001c43a821510f20ab4081882d13ce0b5c010802305960b3418588390da60ddc150887105be1f8407b8013096222041bc81111d4a12e443e80ef037e0a7c68987750406005422e8a5f05ea1f04450813d0afa13da00ac00f00b6208c433885f002a2fe423c8407071a27b2139c00f00b6208c081800710ea00840118ea705960b34332830b10721b4c1bb83790542071443882df10d9040e007800710ea0d1c139405d8ca20dfa02dc01f000e21d4010800f00460b2c16682e105c619ac18587db0fc20a8402e8345068e0d4c02d87d71142223410a81c5104e1a941bf8e210aa21e2a02ec00f000e21d4010802305960b8c3f082e10fb60b34185801f00ba004c75884bb097e2204446887d1692071401d845106f21e143c48711192e2fd408e810307990176007800710ea008401182cb05c21f6c15082e30fc20b3418580f700ba20cc16b405d801e001c43a802100460b2c17087db05420b3418583770f062a8402e8890876f116c70c405d801e001c43a802100460b2c17187e105c21f6c166830b003e195c1568e190fae1fdc10a84d100ba209a1cac1b716c10c7642980f70ed60b6a00fc01f001e001c43a82ad04e71f5c10782158042008c0d0c3310599007e00388750042003c011801f068e1f5c0d082cd06160cc44138e210cfe06840038875001e008401182cd111a0c2c165884510962b74369866111320b8417187db0d961f820d0c01f06a6228400781a10d5a083e413800f03a3183c40641a1803e0d4c6a588a080b70d4c45086af1a95007e00388750042003c011801f0ed6323c3c288390cc2016c44c401f801e007c3c28add1d0a0b5400388750042003c01182cb05c238520a5c5090cfd040e23985ac80bb388433f401f803e017444c401f85ae0b54076800710ea008400f800f00460b34185837906ee06dc10a81330cca1f8407b81c5002622346068881105e003c57487c101171174410405f88ba142423b405d800e21d4010800f0046016e16582cd05c20c2c6b087da804b39541bc4007800e22841a9805b00ba009442c86d307a100960128885000e22840458b331119017601288850116223400381031141016e01288850116223400388a10aba0d4c0e8886d054a219c42f8021003e005402e814b0cc2226426784d7110221f422d805b0ed21dbc3b58a6d15e21c945fa878510a63a746e68e7b1b06111c34c80ed01fa1b0409889dd036e2cba02dc2a501160744436805d000e228402f835300b6008400f82d701da04c40db81cd0342083c42c86d310d1083e045805b00ba00840e8886d003e0a940128885000e22841a982d701da04c40e681a1036e03ec16a85bd111a052c3308899099e220422d84d710fa017c2ae886710be00540078b350d321f5c678830310d20c2c3c2875f16520ae473d849903a63aca0a5c05f000e22841a9808b03a221b4152805b0042007c416883913ce1b4c16b80ed026206dc1db81cc82071dac058c8531665017e05881a503a221b400f8021035e017a058c08b004a0744436805b0042007c00781cd021a017e099813100bb017c02e887c80bf0094442808b111a001c450855d06a6074443682a5001e135c26688231102198422d882d14b6279c59287dd0d320b542ee849880bb001c4508353004a022c0e8886d077e017443882e5041e136202ec3bf000e22841a98025110a003c5a487dd075617f2003c025110a022c44681d110da0adc010801f001e040c3eb80070162052c3b6876f189a1c9402f888100ba116c1b3810d026604c426b82e50cd621f43ed8b4904e61a842a88b59112109ce30f8c9e83eb114432a405f800e074443684cf181901760fa82b70116003c08187d7000e02c40e8886d0042007c02f813300ba04c202fc1f5010a003c08187d703522a1202ec05d00b619ac352805f035a1f120fac14b0ede1c9415b808b001e040c3eb80070162009444281d110da008400f810d026604c426784d70cd6220443e86a508b61544755414b856e022c00781030fae001c058802103a221b400f814b026204cc26b82e50fb62d2443e84cf0cd6009444282a503ea0d1465882d483eb220422d800f0d461a9430f855118e61f7202fc05b00be163c732414b800e003c0128885056e017402d810d115606bc5a385770d49) (ReplayFast.packedGroup 6 0x26a215c63119f909ee36487eb0ae909c65928a5b0855027601d8aca81370d4c501409985420dfa04bc727038d017602e85aa811b0ab45ca407d89fe23fa03dc25906ed01e63248e9a80b315445da405780b201f41fc890b120e309c4898099121e027404b807b00f22e7c429805709fa023427a88ff04e2231c04d88fb077a172447983e3073623dc34184ff04f6240a04dcc27122609c403c807b00fa01641fc805709fa023427a88ff173e214c2478c2d0136240a138c08d00ae13f45cf87850132243c4838c7b1216309c48985e90d16197418588350c4232c450688e70bbe178430183a111e6341c1d283a911f6352c257408d9216241c04c890f04e223ec04685e919621724473860311e5023603e8271077a23ec2a88099121e241c485809d012e023443288c70c42172447983e3073623dc32e845b106a20b46388a0d164a0ebc36ac3b10bc2284c6e645c996d6341a138c55100ae13f45cf8853184e244c03d807900fa123c1388b31185a245c481858911fe026e27f88f70d16231c4838099121e242c310865f106a28342f081f3105e2bc402b84fd173e20543c2830b0136239c5e282a10b460dfa04dc09b012e08cc11781df0bae2ea42454271891e154402b84fd173e214c3f887850132243c4838c7b1216309c489807b00f201f42f4868b0cba0c2c41a8621166230b46588a0d122e240c47385df0bc2162430183a111fe23cc27f8451074a0ea447b85ab1a962d0c60e4057973e214c02b88a30daa30b448189ef122e23ec46387f10132243c04e809700f601e403e85c90aa216246028be511fe23cc47184c114820fa447b838b04e1172645188fb120e242c31088c70132243c2e484a7074229622e4cb9f10a6309c48988a30daa30b448189ef122e3104354834511f61e1463d807d0b92238c61ac1c51d3127be02c807d07f2242c4f78bc0985b241c4858c27122630b43568b71122d30b66fe8caf185909ee04c890f00b201f41fc890b184e244c03d80790d5a245c5e0827b0aa2159c2dd8c3e914701f424783bd00ae231c04c890f120e242c04e80970cba20bc41a8a6d141a39cc47983e307160e6c5e588f680af026448789070bd2197441a8a0d105e29b463d809f1216309c48988a310ca18842ef8c350daa015c73983af0a5e23cc47b8bcb0c0610241c988e70f1e07dc35e4c358bd2241c04c890f173e197441a8a0d121618842f085df07421fc43c28c7b184e244c341868b061632c4473860311e60eac1d283a911f6352c25584af0aa216d461a4d4b813e0234432810111c627841a881b906f132c62f489070132243c4858621157d30b62a88b31122d2e7e56e80991859231e48380990bd6243a2e6c157060d172626081010bf912962a8847e84e311745824099894a1724485809911e612fc26885cd04e2231a2e6c5cd120e242c04c88f30bfe027404b807d0b9212fc1de83e30c4231042eb84a509a2240c26b88e30136183c4898ca50d061a2c48b866b06161a4c11a885911ce1b4c36545cd8b92026447984d1120612fc47d805900fa0fe4252807b00f215442a98c3e8133026448b890b094a09c63078d4a813302644818451120e242c31085ed00b201f41fc85c9094a228c046886513de1a4c31e885310aa215c5fd8c4d17ea39cc5cf86110caa16942d588fb0c2609c40b584c30d82238c0dc89dc8133241c48586210bda016403e83f90b92129403d8079098e12ec47b88fb08b602641d58c710b6a1abc27a8cb1122d0266252809d013212ec2e688fb0aa2359622d8c729a972e14489477186160b022e4c4a50ee223dc243809d013201ec03c807d00b238d448383bb12160fe463d88f30bda188405a80b309f212ac47f88fb08c631cc2a885530b9135060108378982b07146294b31982a1a4a3b8c90b16621dc2677c15709f12cc66778d410cea242c48384a5013a025c35886ab1206245c6b288e70bde0a846a588f307ce0e843458bab061620143698b309acb129403d807900fa0b8417288eb11c60d4c1528bbb1ba5352e22889070bda242c3108c7b013e228c04688650542195440a881117f6296c5d585e117820e941d4856305393506483890b0c4217a42ff860111e6239c61389130d62240c686c2a108a21954684c81519e32fec6034cef894a242c3418770999f17b46394cb18ace23fa657c8fb0b0237f264dc8210ed2280a636c4631a4a0852628c45b1d7109ee13d89069897296c5644c3785fe1a2a2e4c5c9120518fe09c813b0166043213dc27b0c7e20b452d8c368c7f123c31f865c84f7123c31f865d04f620b231fc09d012e01f42f485f1173623ca13dca2914b61574481807900f601f42b388ff0132154404e85c90a4a23dc22d8529122613f42b7857111460234432865d160a20bc1c58a6d1542312c23b867f02da102412f86c113ba18fc2f2827b0d2930fe27a88fe981b03842434b9b877a0f9a5c7c33106012d864b98c9512d921761a382ad10ba33a41794b4b858e0cbe196832f00cd203e364880e969328a42ef4b4785c20b8c0224b2f896a1212591c6830a7e2c4e199868484eb1a54569802304ea2772584cc6d12e12ba600782af0d852b3e73384f6950b03344f98a3f176d1ece1fa87b30e3d291e47180110fc1285615282d49063113c288883093e7070c28a85a691bf060c07248ab929a))) (q (ReplayFast.packedGroup 6 0x251c4df8f978c422afa7cac60f13653bd677a893e9f27183c22d899c9f23259422d89629f1f0eac5d54e239c46270a7c6c51308e93e167c289829f170b841634f89939a26842ae89b69f0f26c42ae899a9bfb37f44d14f1b938226c44cd8941137624a478d8c269f0b27344d089c5136e26fc6538df89f07126c07b8f818c1e24aa6fec985138e37f44e04f7f8112021c1b54f7d933e15744da4f7b8d6e1a0a7bcc2c7059a0b7c07342fd85fa1a2a7bbc9a1130626fc2e489c49eeb0a941d58e689ee7255c4a8895b12b217244a64f719d6625727b7c2a515253db63078e609ed7278416a4f698276340c024451f8956147c2544f6783f63d9631b85e09ec72b3c68284f880e3122c05d80709ec30ad43c647358386071439a4f5f81c21e7a7aec4fd00f1350e0a08d429eb7040405c4f598bf224fa7abc60f12d93d563098d689ea7183c4df4f518c2235a2768c4b31da13d3e244889501c93d2e2da8f4a9e9b13f42424f4b8b6212127a4c60f12b93d1e30789a09e8b0c8c1bc4f438f3a1b927a0c60f13993cfe5fa85aa9e7b16bc3414f3b80222062702c1bf1c0907a639c81e88d1b22043464f398e6e1b9279bc01100253cd61888a2c9e6717e44a04f318d721a9256dc5f915b63c62797c1ed12813cb627e8de09e3b0c4c7168f1d0f050a8e119823104ce0a8a795c067073a1212794c60f12fd170e78789a082eb04dc0988175039a170c35043c98b2212ba127c1d304ee093c1e44f27960216a26f7ce9f1bdd2f4e22d8bd30cb91d4e28484ee8e7b117427f8bf8841b0c8c00a83770572111c10683c9840e1cf40f3427586461e14422885307920de45aa825904ea05ac3a94f2586ee2bcc15c4f23896a129a790c6ad19e93c7e34286830a82220278ecaa114a528ee3588a3a9e3721643698f198542094278bce271ad638fa78ac04507c138be1a38e2e9e270cdc1664f11860e06ac0ad4f0f8c1e2672786c68b1e170cd419980669e132674783c62315993c161f686e29e071a1419985429e030eac2b3897884b70eac426407b84be01ea12ac25b04a92d1e35186a5051a110c008405780ae2d1a5a5c05716952c8e02b8b22800f015c003488180ae2202008c0570021150e02b85428a7f015c29f487980ae21e2022c0570089011e02b8046943f015c50f406780ae019a77fc45f08c2278277ec0570a6214b40334efb82fe396a77cc2a71a6f34dc4e9413f8dca04fc3784b8780ae16342c78b868fa71afc3e986c09def28a476a4ef583fa26c2779c35305ad11562e585cf082a1152717ce2f0cbd1efe6128a0f05ad1c2e02b858119ea1a841b3870a865f015c19747bd830e0d023ddc7bb0f7a1efc37686c10402030c3614ef18cc20d1c7174eef894e12bc26081069ddb07b41654eeb887a3ba627d8a5509ea3b9e0bd81a89dcb02cc0834ee386ca0c0414686a88a6f015c29b853b00cd3b862ae8be89dbf015c00887d69dbb0d1c6314edb8dfa1c1a76cc0570a6622043424ed7830a0b22653ca0d10aa329a76ac1fd0bea178a637c3ab1bf231bc24f4e898bb20fa402181f0835306a47444ed383663b22768c3b9094d3b260d584f69d7f0c4c0a5473d8e7a1cca75ec32500f53ade39b81e89d67183c4ac4e2f90721b4c41689e7105e1dd45508313055a2aec30d8d1305ea0bcc20581650c1e1b8400a81d91c5d065e27784eb032e3af2758c45b1d5f0ab469b4ead820a01fa755c8211bd93a9e42889e29d4b11542e34ea1897e352a74cc4bb094d3a5e4ec8b2c9d2b0ab44a54e9188220fe2746c94b06262242745c0610a9d3a2605b81589cab015c3528e550d413a1648d891312953a0e02b80110065228645089569d031f8c4c58509134939fe73e84fb09ea05ec20a854e9cfb10c420684569cf706dc66c4e699c1230925a0c1c516822d6a1e8c0cb07a1073e0e681cf02fa010c09b4e6788b6213432c83b1075e323c6314e658526190a731c2a501ee032c0e28a031712045a1cac2a508b603dc0658a030ed21dbc5368ae70e4a11dc27e839493f727ec5014e6180ae00444134e5f850a08ca72ac1af143d39261c583e49c57010c11a4e21852200d270acb81124500d602b8034952717bc54940038416000a002c68f00092f0e1528bc28a93015c0bb80668a8b1514031854880071a3c0014e11805e3842002c2b700090a76016829c9c1717c46394dfd8c42333a2e4c5f10b9129c61538a709ad3223c6b44df98bda39ca6ddc4b11b51352e21c83ba943b02dc50e4d078c1e26ea67ec05700221f72512c057144932c608b8caf8e2e1f3255fc5f9157d31ee1cd848a91e703dc0e2855d11e6358a620c32317992dee0de8b7a987f17dc68383ab16e930b668284f4984f15745e04c1d8626084a5d4c60116612e7e0708b6d85be0b2a5b5c1ed16d92cc62678b1585ca19d2565c35314292a9612d8257043529ee05d8ae702392906756880480430084109477d8efa0caa4f7ccb90079245e0768a5492270d1c716480f854a0b62320c80f0c81243e552865c92170a945014907985e1a52481c25904be0dfa47dc40b080a16b247bc6c10db200fa479c3530fb22ca436987f110a62c52058cb290161239e0cc849a91c7116c58248c7864e147433f48a38a360e4423a488581762fe2432c29b11091fae53d8bca826703b4099457591d6032c19182a513f6) (q (ReplayFast.packedGroup 6 0x208a650ca0d194140062939000a20b352c25751039d0617f2880c8550d2543fe242848b01c2137a87ec157140a036c87b852d21f707bc7f24e8b80ca3a2a87cc033095d43de27d8411065e43d6181830721e70a2c12350f1937a2eac4e150ef930a07d44dc50ed8646256a875c65d105e20b43ba8a5b21ce0bd4874c35b1921439e4b6897316e225aa872c93b180e266a842d0851395438e4c5845112e9438667a85bb202542ee6f290baa1bf0cbc84650dd83fa24e286dc55d1add43664e08949138e25cc7db8a0f2105435e4bf89b313761d744c750d592c225a44b1875d12d5434e4b08937210625f250bc333142d434627882651df9433e7ed8f94a1633acc1918fda9f9742c44d94e0b894e12f4083447f88fe3f2c4e5447f88fe26144e089a31bca382a865d0cb12fd43364ac898f13660f4449550cb931e26ec4ce90c988b62d62728c99f1ca2214a633cc670d25431e4dd89c712fe26744d98ca7a03e329c58e50c58c1e26745e1892aa18736d46778fc4a18317a47ce865f105a296c7eb90bfa03e2b32348c9dd08ce1a4285ec9c106a63c6a85dc9c1129226144d18e19126142e67b78948a16f0a947344b39967221fa658c0f71961026604c8942a16b0e747f250b38b922032858c513131d3f2e1a98fca91670224459509ba136273261cc721187142be4f18853215b1dac5ca50ab92e6270441d89489f9b3f344ca50a993c6429e429876b1ab142967c2909b203e402442890a395423fca850cc071265370e6e189cca13f06b47b18d05010e3e9284ec9bb1076250a84dc973138231744a4509992fe3edc49b4faf92c225ac4b2891d1f5e25b284bc83b1275425662e8938a1271f2463c87a9108a3ffc5375091a07e2632825d04b1341423e62e893ea07f40fc4df508d859a0b1c17180e69d271abc749508b957621143b59082a1133a5c55d508795423ffa842c96f16a32d4455d508383fa321a537c9bf134226dc5378982a1030c4c191894aa0ff3fcc7fb4b97855a2e5a7f9cff30cfd370e7ee8bfd1b8541f607b8d589b0326c46c089689bbf25b44e289b31bbe24aa83dc34d12c130362648c0ca0f327144ce89b30206263a641c65d203e320a7e7c9cb122a227c4b98e2f13993f067e08fcea0ef25bc1ad8faaa0eb02ec08b507393963e5e4e389c11f2e2522838c96d000a2562837c0b7006541b64b889690a26258a835c34d12d53df67be89ca9bcb37944ca500993c640244b44fb59f6a214a834c4b7143a12ba833c55d12c9419627b84f90b1a3412115c04705d608aa831c99b177a24a2830c99d177a24aa82fc92b12522a4c48c425984b2195282ec0991281416e4b2904b143141665218872a0af283476a505592ca414e1a3888ca0a326344c38b5912e9413e4d989f113614136065817c9a7b34f4480504b9332144c4c350499a0a40cc2c686a69f4f3e9c4a5504782fa05bc5825045840a410e07d8e108487090c32f5041816600ca81fc513136140f64288b2ca0771ae45a350399342264c4ae8abd125d40de354903309e940d62bc84a6a06710f468241ad89ea06b427c50319f4a0b32817c9a1137e2d644c14e95854a3a52816c99d13664094581502b9ec62c440d6c1ad1f4940a61d784989c370d1c70d4dc39b8625c2813c34d12e140961a6896ca04700440ac49e992e20d1c4f450219d0a25526c5cd8b203f18a431189baa03b0a2c142826ca03721e4199900f8a52403a80cc36b1fd306cc7f450179fee2d547d050158b12404c50f86a0a0271624253501190f20ccc807c6b70d093eae4e589c3128a3eac4de500d9542402e5aa8eb296272c4c43c4ce592d224d44b9894b12c225ac4b2891d03fa15746725009974e2592746ce8d12b9401e4ba8c05131540164dc899512be2d044985003939626044da8e6d0d2d400629580669fff3d5c50c8eb29ffb26444b7899f12b6116c5e582a71b3d06160c2818705993fee4b6860f12e13fe64b280f712393fde4e28983134237e44df4ff585261a827f9c60f19510e564c989a112ba0e544974ff1855a2a4a7f7c97112ba3fb61868fea93d325c44df89c913d2251a7f5c971137e20ec4a34fe9810e06ac68284fa9fcf05ec0d581589fcb0cbc1664fe397fa17427f0c1d11cc13eee5028fbb09e9083600f820c9fbf271c4c289c10b92268a7eec9c5137e32544a34fdb8cfe144c6604fd9895e129c2618a1c9faf3ef44e64b6192d62d8449a4fd5881e0e7a446c88d12753f4e4d889b31f6e24fa7e8c96f12b60a9c17a4fcf92e22734002895c9f9b271c4c289a313820eac22d862118e13f2e4e589c31302267c4de85d107562ff45d54fc9843a21aa7e3c98f130e25d44c68faf12413f160e888269f873e444b28bbd1239386e70d882e97d70a9c5f54fc19d6600147ab4fbf800225ca7dec60f138d291652288769f77020c6824fb99f4a121a7dbc1fd13e13ed63b58b729f6706a40bc868a9f4b02d47d2434180c601941a04fb1930627144df89a1125e3ebe07b8c6e9f5b1ad43394fab8ba22ff464a4fa98d2e1a543148f869f4f25bc4b182dd12393e960bb81589f47255c4a8895512be329c7d04af9854e2be261fc451187d3e864ab895112b237e44a64f9f8112021c1b44f9d93861e5630789c882fb1e5432e40e9826e04e40be80e89f3726c44b589571b7a24a27ccc9c9138a) (ReplayFast.packedGroup 6 0x2a848ce8ffe87ab110477541598bd23cc40ac83d51f3236c63078eb087ab466c6d88f310c0e187c1ea910918ef02dc63b84fb082213da0acd19b1b62190c0428f310c0e187c2e991650a5a46541fc81589b633cc48cd85e90cba20bc7cc86eb954210f404381bb8baa13ec27a8fa509fa19fc18582cd1ffd05662e985e922ca13ec27e8531027a3e940ac8489013e133432e882f106a20dc56e8aa1141a2fd48d0889b122226fc4db8947138a26844978c251ece07dc708855f1b6203d40dd86eaa34313f47f94f31a3360d648d08e651e6146961dd83f91dd14686301919b06b217a4220843d1dd2469432e882f106a2a8450691a0a34b466c2208359087a3ba404386030ba617a48b284fd0cba41fe41788351542283483f4f1589ba3c5259fcb0f167e13da889d11312d618844b651a38baa0b1a8d0d07f233f35bc82590911bf245da8cec60f22ed466e3fa8358849309241364ba5974a20b28ccc3b1075e3b728a3c3b1228d3b761568edca32f06940d78138a32b14b4298919387aa06a45d94ba592e2264c5d289a0a323264c4d08b5d12b9463e84189bca31b0eac8c5d083141e3b528c4c367221601fa8c3c1a506d1461620884faa307258c86e8d12a063175481884f6a30313dc24581ab1f4940461a290109d63263c4ce865d1d6225b224ac82d13ce20d4506882f03fa0ab424a4cb78c6a178c156882108ca119c50989e10abe32da8bfc905225223c28bec323054a01c28bdce8b21ed45e62f182cf0f1945de7e589c4a2eb26dc4d09169125d45ae8b5899ca2e725d44bb894d08b6385a8b8c96b12ca25847c88b58a047408c5d9516f855a0bd2348caf1054e0c3445b8821003e1a428b6c589035e06ac88284fa974b116c5d2516b936624ac8b4c1c50f89459e18682a700e144161ea9104a2cb13dc7d2848aa0e70184839516393ce0b6a890c9831ade44828a9c5a722a545862c486a0a2bf26848258abb12c94576372915b95d2318a8acc36722af00444145155820200ca8a9cabb12d14546185867f1cc137ee31686471bf627728a7c18d038d4536429876b0135452e1528d36975b2eb42e846df8dbe1e5a433c4f707aa02dc4335149851208228a3c3af142545161aa8a2ca0cf3c2c29986829b03419c6c051438d6e44fa8a0c45707c144fe76c86829eb7055c7ad452180aa1f94290513d86a609d26cdcd9b12e144ee48e8abb125d44e605380d09ec31b846ca8f610d7944de27e867ea26b0a2c1815133848a0c0261dc75118750fce61d83f2a2630c341bb512f92ca0a9c4a8512d92d20a9c4aa512b812a02442d65129812a023c47c83ab07953d6e06b8f5a971b11f423a80cd1719449e04183f8a24b00f41e65123957625aa890cabb12c1447e55d87d6a23b032408b511b854a1c82878c09101260df2860c0110fb5403e440868a9fbf03b408b4fcf83fa087a5d0c02f005a178a5b8c51d02e219fa248c1c30b5910a6214849107120eca3b8c52f09161a2c05d8770967f122c2668cec8f77296c5b8447f98761832229cd07137d0d6659f8fcf0bd2114c301835908fe272c807830b110214cc34187bb0d6d279606d848a8f7725cc1568fdf0af2430427b4359967e114c30189851382271c4e588dd113e24542f4895f13a620bc41a882d10722bc43ba8a0d13ce1b4c61289f1074a0ea423f897316c63be4153830d03a6090c00a80a70d7e27741ac90e688a72cfc4e387bb167e2704310894908fe25cc30383bf1396237448a8fcf0bd2403c185888107fa14cc34186b70b362e8441a8839189a28343698bc51ece30946b0841f08a60d2c4f247bb967e25244e58607077e27044e3862111ba227c48a8fcf0bd2257c4e988351072313450686d3178a30944f88405083e184c23f900f12e63efc1858ef9054e36942cd82270712090c1a584530f76265283bc9e312952cfe80f847f1f9e17a459f89bd12de41dc4e182ad06b6180c4f1898110a621445fd877521e217846668611074a0ea4102890d11aa225c411809f0d86184c09f82f50616403a873c2ad17d62e540c980a913c12cfe23f901f0bd22cfc4f190e6a1d715fc27b50c1827a43aa7e7c47f218217a47e750c1a1823e7288cc4cd13a9444e4b58abf12690f5625783d5095143062f48c82a0e7038c889501b86320a9c1794c0d8a4a3032808c13d1fa1400e80f86949f570d4c4e54e519dfa13da6b7c98312ea144c4bd4b1393060eac4d044a596261a0a23fd0c10ba617a423f8819094a180c80d86831ef628142a885791e963f32252d07308ff43042f4901f08fe26f44e1882302ae129430189811ade3dec27e8879066609942e68345046e1a5480188510aa2201c27d83eb0c1935be2948a050aa215e47288bc0894b055c4e189bd094a14a45869118894b3dec43c8fab04c911fe8609011094a43042e985290d06180c80f85e91ade28142a885791e9611fa6b7cd6f0aa2443a252d0c10bd21294808d0111ef5129680f8529094a2814884500fa01e1a2a6b7c80d1ade1f7288cc94512b6445e0fe8c95054a283c7435115961a07bc43c51139dfa122a87bc15721ee2812887c03301061f74406803700fe02043fb84af221d44460f58efca21f172479b510d984a2712884d1091045442e0ab8a0504ca0c0c27d8efd2002061c208854ea2131f7455f87da9f570d147d551078022)))) (q (q (ReplayFast.packedGroup 6 0x7744914cdb99b613ea76cc6ab1db22e12448c1350262108409881350c0217fc2f48d8b1fce199c342913f0616469c8558891000224d488b896c9b1717fc30085e921b236041a98941136235241508d8a9b03407c8638f1510a62cb44f18d80a34744fc34091a2a3570c3451051a983ba247a8d3c00112d5367e6cf8474a3371ac489f519185423c92098c13108a53fbe3008004826304d4098860123363fba446d0e5141e2232419c8331429460673489c49c13382458e50e7868e439a7f6cfed12e1429627b84f51a963f62147c28f041141ce31489cc9e9b46444974131826a04c42e98f4d23023d3409a90730cd24682839c1311dfa174c2969073234e036c8114f1597f63c548724f4d826a04c42e986eb0c0217fc89891a90cda3d3485251a98262174c8d489e500fe45928d4c1350262174c3758efd234e12047d651a783de0b2a8c0c4852302199c352502380fe020c0409022a34346843525141806e020c8a0519da03e18844e346eb8a4a131c2424131826a17fc300919d02621bac8b74131a33a04d42ff86eb02623a4c8d2c6af23431a847cf8e648dd704d47f386671cb104c609a86010bfe1bac33481308dd704d42ff85e90c021a8430f86a51cca3c3c37587fd0bc207f484c8df9128532a684a896282630124307897f131e267465491771366116c1d58fdb1afa21144248c7916522fd45db849d0b5a02ec07681b7026209228cec1350c0217a46e1919b826a18042fe4ad995b2177a8cac10b0171464e5fd8b1d130d099e13382690599463e4228abaa2df3cc44d0516d95c2420a898c4b51fcd442626a8ac4a05b1ff476a4fe79fce12a2804d02d0c664022882c525098e174c242503186b6258a7f3c4a71a963b9a7b0c98f0c66265278ac76b17f63c52798c971130646344a34f2d8df219645068c8f1e2b2c748694f1392ea463449c4e598d421a941ea8e64826b04d44e18e590f293b9e27a8ee709f5396609a89c30ba60d642f48b1b136a3964105860313023c4c6d8916d1322230c1ea86431cca0a3414386a5220a21e434081eb04d9230e22889bd0c42243446a8897133e2c741d5845b10062fec63887ab17ea20542af855b0796195430882590e6a0a6c46185ac9e2704d41ac8b1b136a3964301898108a2082c4de89c30c4225bc2e9890d11aa225c2f483471e5a267c58e83ab0ffa200c5fd87750f562fd440a83cb0caa184412c87350536335c2d685ab09fa157c27b868b13ba04f41858dab1fa243fc4c84e59826a25144b789c30bd2219a5d9c2a71cb1219e4de918f141e3eda0bac34703b905666af899e826b04d46d881751e2613dc0ac813d22260d1c5d94159826a36c4789815902ea181c2e9916d0c3e17a478a8db110cd3c4e0ba860706b205642e981351b6245b430f85e910f214cc29a91091e2a07bc19b8f129e2b444c3328e95105e20d44168af1141a279c82c90e51d923d844f38e171a7211941a38f309e270b3466d8fa509f52cf65b1895885d325a44b1894b07a224720bac159026a36c42f48603167a13dc09e8fa5220a05d40f682e90cca20d4506834704512cf61ac81590c0604d46d885e910f214cc0f58b3d19b613ec09e8fa51e2605d266dc43d07f12cf61ea91a4826b05641ac8135167a336c27b813d0d520d147698bb29d9326ec8418942976717a4818830b0cca20bc41c87750da645bc5d94cdb8bd2199441788390eea1b4c27b813d0d520d14345830b17660bd41538d6112652ece6b08934967b0d6409a815909ee3cb435486030bd204f40ba81ed068a3b4c7d282e887bb2674501892a85d30b341858665105e20d43ba8a0d22de08a2124c9b3038a24aa114c96b12c225b4739896482eb3bac1a3865d167a20d47758777141a2fac7d0413582b20d647968879045204d419b81ef23461aa416682ed1d92035403f413586b2056458d8f2d045214bc29a853305d2181c2e983590d523e7c22b81351fce2eca09ac3590d5231dc1fc83bd09f63c5466d81ab02ea07341ee8134845321e42f4860303d61a843548681068a407412482950452468c32e8b3d106a3bac3c28a0d22623e82796cf2d220b13dc27a8fb322093cb61ac8cc50a6614d479686071f3e464a796c6a10d0221e40f58f2ca2db14bc8b2510f9cca1a92884c3d52325438600a869097170d1c5c54f738c42266a798c98d130e3cc47b94f2d90f233147968ec890cf219c3454f73931a22f447a8c63130d3d864a78d3912a13cc61d88c249e5b45b46624ee984d605e40334ec9a03a0da20acc1591f3205642fecf570377183c654909c82b30d642e98159037636c4764861f0c0617a42fe889b11b224444df8971130627144c985c9185626844178835105a0f544038a0d1cca184461283a1074a12bc77490e107d613dc30681a90c2608fc0ae8f608bfb06ec2fe8db1810e021432145fd8c060d640dd910f0bfa05642e985e91d9236c22fec3d518ee17f20ddc60302b20d642f481bb137e271431089830d42172461589a1106a28342ef83a1095e404c2dd84bd143a13da764c52522c906ee30183590d523e7c0ac83450bd2443c1dd8c77095e3bac79681bb03563b2438ac4fb0a4e0fe20ddc345055a06ec1fc8527068240c20ddc1bb09f620fc09e87730e293cb659e8f7306261ddc422867f1e5a2be2775c96b12c225942e4896c9d63) (q (ReplayFast.packedGroup 6 0x1ac466a81311e2a3d5c7df90710002469c4a589350bde445a7abc2e503d6176417c839e9e2b33546cc813510f213f435881311e2a3d5c0f582e71f7e3044000896b129624d44b68feb222d3d5e2ec90931699366609a8d99026a1a0c66a8135026213f443c8685227e09ac2ec866f169a12fc26b8f159d2a3b8422090e91cfe116c410878d10a21f0c7d484771262032c4af4ee192d225947c889731dc2247273fcf1512a1370e4c58987129e24846cdcdbd15c2242a66ad0ab02692d4615d8e170eb518ce38c814882eb33544c34135826204d40ba8e99097647141d08675095203b431982e12136407c854896b126a0d4c0fe85ef0ffd18ce09a8175097612a407681310cea471431982e51f82426a319c63312e226fc4ae89cd204e24bc8d58d9a8c673a547de8f57203e42ba0bac175026a04c4319805716a219ac25484a71cfe3f9c7738dd7077234125a8c1750c660b8409a81310cde12fc72c8b51137e3fac6e14b518c6605d417085fc8c6705d409a90cf0f7a18cc3358fe68f7b264c3de895c8c672d4409a81310cde130c3194b519cb204d2319cfcb238218cc4b1898b16a22482867c135212712fc843c4a9094e41de1dc902198ee00ca7e5cfcb13293fae2f685ef126d3ac684189469bbf420c49f4b51931e0c4c1a68341838a2eb20bac175026a04c433a84c3068118ce8e0863312d23ac449346339f96144c7ff8845107e212c63c8a5b0da6377c319907716a209cc48e4fcb92be27344b989b9236624c20bacfcb026a04c433a84c31fd625c44db895d02ea24ba7f5c13502623f2c33a84c31822429474a84fd1fd63acc8e189689fd73a541898fff108a212c3af86d31fd6408281ccb53124d40261dd8a549fd70aec0658f809f97264c4b18135026219d4261892113163044852891309fa421c3c14b9988ce2e62774c6290bda464a6a3c60f1f9534764938d1d1255148681c84070a4127ee06589fa9a4b25b468ec55d1aad04d609881351a8e25c44df89a11a4a34744e6907313c6214c3b58b97210624bc4a384d514d53a5e70c89469a4b351c4d0813512e22574153899308b626fc68e89cd1a4a366a631c4d518c5351e6a38f569c5b17bc6034d47826a34746608f931fae407c6a389e29a8b0d4c8de4d1d8d5e4682631c2e50cf1104667f8b96826b04c409a841118c626fc4c185ed13420eac4c9845b12e20ab48c04c63936e26844b88c6316d70d1c0e280f7172e1dbc3b58ae70f0a046c78c837d0072251c14a8b6a98c71e9c49741779bc60ddc062817691230c34153845b038a032c0ee8b531bc60d2c1a4875b0ec62bc45928bf50f0632b41bf89dd053e36aa208c131026a264c4ae89bf136e1ef433a8971054e268422d83471cc624bc26b8983075617b48c0421f8bda0d1c18682a71bc61d74066855b0abe087c3c28377053e0a6c4ee86c10722424c5e5421f98f21dac5e5838d18c505de0a4829b1a3904d609a896b131a42444cd845b224635144224135843e04d40bb896912ca25cc2ae9009146e45c20bbc21f02ee22444cc845b055a26e46929008843f3d5c10f8e2d05c6473c20881bb1f4a39ae0f68b6c9c5b087c09a813109b629ac0dd421f9d2a087c8368f91129638367068b54843f33041898e951e1e433c22d8e0c826b3d5c0988e6b1d2e04c410f8e6b1c5a04d444889991372116c77448918a262aec15688909c5b38b474bc4d7237538b671689629cd7087c735896920da25944b98fff0aba3a5a735c21f0262000473584d716292246422883f14b640246f2872082ef262c4c3889109fa05da735c441026a39ac758d12d0626222c464890112aa3fac4dc4e6b8a2639aa09ac927124624c428981348883262c4c38995129e24841a68ddb1ad62c0a10fc21f08821e9e17182f8888304c473f91a1068219ac02b8440843f3ac44a5832312d2258c0988e7f1d2a2e0448e82f909ae0b942208935007217bc15081fd043e20cc3a2834514521e9c3545095945a16b2758c131212a47444218e7f0882015c8e582e51d621da43078ec888830f9c1de84411f3e1aa28e8d0952342135c33591cb06830d04208c41109ed473e0438db10d5247360d58e90a3970d1c8e68e9506260bd409e91caa39b1ddc3ba87310ed61e0c42590211ffe416c2898b97124d472e74a84f709fa3ffc422884b0da640846af8f14a12b425471691c985ca0be2716c3471c593a4627b8e9109f538b64c58987124238b48e3cae1172d471625d84a91d321abc72a51bb85c619d2856c2ad215945b61d0844507bd3fae1a691ba80df0c6c03782f49daf45b478c47bd936e25c41868175125e0b947f5454f92e225744db81751325104627d8e8b08221ef476b854ea3872e0448e51c192d626344d88957236624a28dfc2ad19fe420a8dec72104e942b68568274a377032c211c42304e93ba615688210ed2026a649c0ed19250d0607382c905960d0477451b984d6019a6c9cd47165905de27b813d0a2626541a382ad16660c4c6c940e7816a05dc07351b789862c528dac65714160b22735ce6b139a24c44af91b3854e2e02735d1b3054e385473551b392a204d44ae51b1960e09ca735c9a11f1239ac4974e159ffe2114390845b1c2946be64891ad926207744af4891932626544c381358aba4222098c135112204c4855c6ab23413c564b289871332) (ReplayFast.packedGroup 6 0x117c238831b05e60afc37281d50d851ef622d8d531ada3ef2037c2a711ea21fc4ca8993061a42241a68b2d081621443ba806e83932f9c48541778eee05dc4cd898d08b625ac2a881c91ada27020e4c99b0b1e163467e826f12d6263422d8905111e26c44668551039226fc35588911252379c847897d12822a14153845b1c2e21345d987ed0eb60e9c1a58d8318d235a2220cb5d12610e7e5de893082ef1ddc2a88e1502ee25947c8839f088225cc31488ed10ee0a941a98c0b10a61dac59485bd05aa0b5c24c82050406410a220c9710aa21aac4b28de7211e45c44b089350faa0eac82b439f9c2a25c41cf82a51dc10e7e4b489631f22154448e8b41043f13f45c241778eee11041538551056e087c000839f034e05dc4bb88f91346220c46089990bda11443148b2d1ada0c34429885510ae117c3af8bfb189a2fd486385e10c2209644f9859f803e3a3a0bbc39f021e116c6b68176834f135c02186051a2216640d881a719b10e7e15b8f570c520e7a10fc777088238542a8859f043e2684355830d211e425a10fc30d08b6087c3558de7211e3fac3de83ab18e229be310909c8f7b20ec49b421f861a116c15382b7136e226c48887bd11b20be44c1902f0bda087c3e887d515e21ea415d847314dd370e00887f68b3f1ddc2208551056e167c1a38e7e8b3f0a9c0ca859f11c222a45e1c3471ccd167e1868bc28883154415b8dc3132a0d34596844110a62164369859e9b8738544c989870d56370c6f38f13211f0b94661505b8c42263a6e1c2b7068e370a70ac67b1c2a3e448369053854a383270ac67b0aa2330470a908f2096416c4cc884510921dac5fa8c0512ee0be41729052a11f0a9c33d845b03921e34410883f0fa2432489082f905ca423a81cca2d0b553856153867b056e40e422d904b1c2a266281cc313054e1e340e4875b20713a9e23283af10991dde3bb90af0a5204d44b7899f1322116c4de8ab5139634c43148ea69d1f1b8474786bca15f04d47ce50ad86962faa855c0cd0a2a11da3bbc13512de0adc3bb49fb854a27ea815c52f20551cd60488734a15317bc7db475388ba1d4a590cb210a7e1a0a7b5c2d701fa03ec7b54691805a1a42415cb591055427e1a990ac892b17cc24a507780624502625c56f189537fe1d88dfea05740ac7fe4735802e1cd27b4c2f91ed12a1628a8a8480070adc00144838906427a5e3c4ff178d2e561528b94a06b12c481a503785de43a2808c57923893ff629784849fcf1b0437089dd04021af20e4c2a703913f5620483929f83274c4178af110721b4c45b883717ea20d450682a70bd60c3412180c5105a230447c88831b5e267470b8c2513e2117c238801f0d7e1e6c4ee8429089616927d9c09101260dfa7c3c66110721b4c41a8a0d105e0c3445e88f510fe26344c78c2513e20ec48704ea1819a14546f14e278abe37860de85a6840318b410085e09b5f18b400a85e09b3318ac4ee4777826a26444cf845b12b60a9c70b875b02b21ddc1868d990da2077c09a81310bb20e2c7fe84fd09ee404481b4d999322267c4ad89cb1efa35326c0c6371abf08142f04d2595463ffa68ecfff108a335674a8720984f41ec4bd91a9129922ee4ca8973235e26e21cfc2a71f8104d66138135098612a425390771fcd0bee1a689e31b5e2faa0bbc9a31382237448a89c71372261431085ed075637e42288fcd15b22fec2ad855f102a43bc150829b13dd04d666a8c27073e04d46cc86b1026205dc45d901f1a3a25ac44788cd120a26344d8899b20d63e1c4dd89e308b60ab4429885110ae2ca43ba8bf51ac6126441889f301fa03ec27b813d05ea0bec187823d047e1b946b483ad0d85347661381770f4e04c409a8cd51b321ac4613817711760e7c68e81ed1fd6360268ec4f51faa1762673c2e31dd20be44ba48bb85c6268c4e089c71372188445d881519a607b43d389850bda0eac22890ef19ce2b62669c9c121b217bc4a448bb85c62fec6fc82f9130905de09a8d990d6233542718e9502ee34942718cd51b3204d43588177203e43a44f1885310a21d7c3b5877519a6255c1868003142a2f34127c24f1175334e6cc84e319aa04d43588177203e278c428877521d20e7c66989511bc22faa669cd99026a1ac46138cd509c605dc874901f13c6214c42c86d31d2a357c2cfc76b1d2a253c8c18ee9172a0a5c4ba80ed1cf505de74a89a3132a27044b9889f11ba24544dc8de51922257c1868e671c2e19642ad855f0f861e043988e9d052e0bd42cf8176984f0e7c09a8c2709ee13d47d984a91d4212ba2d9c3a10b65309e09a8d990d6233546698c2712e5334e66a81351b321ac48748cd31f5221643698d1d1332248c73f8e271e320c2c49d8f8b83da3e2a68eccd5026a366435890e919a63ea4429876b2126116c1568b971a3a24a284dcccb11013c564aa891b01ee358a669c9a31262379478a4c2792d225947c8891d12da15746698c269c4f26647138922a127261c5cb89209e2b0ab42084d2592d625a44b28f911a490e7e09a8d9910f21a0478a839f05c607bc163439f9e2a366409a868110f214cc358813103de17647c582c7059a0e7c022866b01ce13ec73e8d0508720f9a7e5c98b130e24844c7855d182a309a7e0c34d13c634ec73f4f579346227c46e89151262257c44889b89e2b04d443c8d990a66))) (q (ReplayFast.packedGroup 6 0x214c0f24abd8bb6125c407421d8a46358c40a821d07562af45a487c2957b0eac22d8ac321562c7440188050f561c9464791291bde34a486485bd0e77156c36fc4510dbd1b6642086d8843b196c01e85231ac61fc440a884510a6087413981e5974e079236fc8650ca91b664e68f89181509ce6a291c9130635bc5aa421d8416116c1398b010196071436c87c30f9a28a459287170eca3b64694821d07a2047407880410dae1af415485e103a6302236ccb01038a032c10586d90faa1f6450687171db23e4236ccac304162c0406581c516ba2af4288873b10062b9c08e808f00821b7c36c835f1dc336ac2ce82588e770714065820b1db21b7c1c9811d0f2e1c3c39d8af1054a33345a98c09063e079a580cba7126109ce6a28ee90fa21f543ec8a6d141a1c5c580827311523b82774cd451dd21f3438b8f149dd33514774880315ce3c564208b009dd3351422d8d291db23b8413981c5157a2c044888cad1faa1c3415280f70f1e279c5b44ee19db22b0c49786190a26040c66689f70019358e594852308b63ba4770895512be15746b18b59093203b44a683a10bfe3d5c2f78f1512653d5e5fd90a108b62ca44aa855d16b225342ff84990742358c0768f159eae3c527c8cb5d157a047428886de9eaf0b9402184d719b21d2c1f381cf0732021c22b41e5a392261201fc6d70dc200fc0f282208dbf010436f83929dd3196c01e8ee11dd122fe1d588be9e271af43c78fd49dd335147b84ee18a46116c88d4ed9875e177a70ac97f0bea250a6ecc34f1c2136765eb891a9b17163c1b386a49aff0a945a94b01925e032c8ba45238cb600f44c6852310a635fc4c58ba71601148e291865b007a26346bfc629160335fc4ca4aaf838a16ac329837f06fa0c7c19083572289148e32d803d131a35fc4ca876b129e148c3f2d0dd1595148e32d803d131a35fc4ca8ee912ea362c4a791c9131624840e2867b0aba1c442718aaf1602148c07b8b7e8a4723d443f80550fca148c7e54b01960234d2557c903155e1e026c5c9951316253c4c98323174e21445508fda9aff3514670451790ca145a6b6c515038307042d34d5386a63ea2248c4910d8105161e881451b99353615283531ed5351635584a4996307147138a2d019232c45db49d996aa27645d34b158c0a2c52654c36522b130e63b58b290b7a285416b90450931219e1528d44882310444a5919b1ff51046433919b08a604d42a88c39165a214c3b58ca90822170a654c993212632a426a8a90987304d42be8fd6978713444214867826a15f44af89510aa2253c208c45b1b2500f601e896f0822267c4e58f7d137a264422d8dff165a214c3b58b2909320ebc1a689bd121a225c6a9477783da08c2208c03d0eee256c4c889b5133e116c4b789bd11aa243420885e9026215445c3826f1a9a251430189811186270a208c96f055a267c22d89c310ce25145e184111259219e4de85ef10cd2f0e4de820b03da0b7c118804313020a0e2f688c2846308d41188283041122be0e28b9717121f12434c94912620e7c0fe80f7115d069e2f78946807b04d42a88777007a26344cd896b08b6069c6c989c0834f26344d8896b026a15444cd895718d23b644df403d8eee00f44a5896512c625a447688771f2204d42a8886912e618a41a9869910a62ca45fd8d63177a45c424c891d07620ebc0d38a13126a17bc2f048699f22259409a855110d23b64836486992d243545ef87a7123900f63bb8bc3007a04d42a88c3912a2268c59688530ed6420c434893a98731ddc5e1803d026a154461c8d6d1afe26e26b6cc390eee04d45e1803d08b640dc2a88cd3165a37fc42988570ed62ca45fa8d63093234f410c83af1aa70ab47b54cb997c62cb261cc777026a2f0c01e8c3910d30b8409a88b31b1607b4104822d10d20b1a61cc45b0aa2257c74a8c388cf3135c2ff8678807b04d401e85510b1a163c3558cb9227e254265cccb9227e255265cd13f1971339e50989f09973116c47488b111d609bc6a6893316ae423c48d403d826a163c2c6855100792c9e5368aa110422c9c8da4c698a26116c55d8845109231e4594872117ea2b0c0818bb71a520d7c15a82b313e6169c35e81c50df6033a01ecc69134226dc48888d912ba398422d826f1a9a251c673902f13061f543ec8b29075611442f687a9191e1fc463883cb0b562e5c315803d037a32e26a6c5ef0542420c3b6876f0ed62ae450687250f0a28e44158b6f1971339e4db89a10c0a2b5c26b8b6b125d31a66348ce71332412c4bb915f0d9f1b3c6024ce788b60ab43c6884d107e0eac8904c6998d23a346738d1d98ba24ea673c7a719cd31a663489511332457c56b884b09ae1b4c489892298d3116c6348ad709ae339e22d82ad16ae1e34493883f1b3931a64aa85131a392f0e09a85510eee253c5e18995165a214c3b58ce721252f0e6608ed913250a4614886a28eef01bc4c8899f12de1ddc4de82a711aa243444b855117852ece2688dd88f7b28dc86441778b7218fa037c77702ee15f42a8806f131a266c4b58d4d138101be3bb81770afa15440378f910f79224688d88528f7b25cc15b86290d263354429406f82ee10843bb81770afa1544037451d81ee247a037c2a70b36138c03787bd11f2268c44188c1134242241a6830d0a361474596885310a21d7c390877508c2) (q (ReplayFast.packedGroup 6 0x1b4c7ee8fd306a642c45628f810baa147c0e290410049332e0d3866f0bfe129c63fc4a91a9613ec0ab8032986b26cc1248d7d0b5530be0e2845110852d361a98340894726cc1248d7d0b590d067f18baa84e71a2c20c8f0a81d7069c13980eb10fa332c1a08157131a262c4a789951ec230bc2a8869310a621643b586d30fca055c61785870b16455c49086010cde31fc1a98c3481d709cc0d384c3097e1f84075853310f22d3478586850b9a199c13185d881d7055c5028cef0b0e128c1fc80b900c603aa57fc1eb0bb11f86406882510321f74041808100fe1f843fb9103038a11442a888438b562bfc664434184e6069c43e8157185e15442c3858b00220d0466582e71d8e210c33a8c7f0a3e17a4076868b0616358c4af89c11292261449882a503fa00ec0658ec49ac72cb442988590ed62fec3698fd306a60de416b81c5054a246a665c87d02ae30bc2c3858b0022040428f80b9182217fc6f3812b18fe33bc6828e7d1bad32c60c180ea8683069c43e8157185e161c2c580110aa209cc3008d030cde0b941a08c7f90f21a0412285cc8683055c677868b1a0a0c2c19a85d901d6077c05c80ed0682257c4dc8931179a2bf41e84341965a214c62382a512ae25544ac891b06a60d02623c76b1de530be25384a918ee10e427d4c19980a42644be4bff943a13ea5d3c4a71a9613d25a7cc2f165908ce1438232969712fc580c6050cdd29de1a989ff97fe1a5218ec2a51aad069e18e865b007a069c13985c293b3092404c4869940a2032420c2b10d85136e07e8dcc8877163c8c4431d8cb600f40d38273063a136c2ff8ce11f8a10ec7e282cb058e02ec06a832d21ee15447d88f9508b6144c5db87c3164a3e0a18ec65b007a069c139831d19c1136e32d803d034e09cc7e284db08770b8c33c80651d1633bc502843b07f1136e32d803d05962d2c33a80d51996136a18ec65b007a069c18e82731f8a07bc32d803d02ae43dc87a85510b1e0c2c16280b901da042c6e687a70fa21f545508a0d1fee467c33f4679a1ee055c46d90f5058602e218ec65b007a069c1398fd719c21ad433c884110d20d4c18e484185c22102434c45b0cf21ad42ae8b2d10a62ca45fd884105c242f45de906121522462420ce010ce119e635a82e30cf23e147eb8cc1203e21044d8897b06a60eac2f68c4690831574289860f21ad0c764dc8ef5124e0c747d4463d85c614d61978b4b059207bc06e806684e744fc1988d45161a14cc29a8879222a42345a581570b9a19a45638245048340642ec41a78cb600f40d382411a8a170a120c1a712a2266c4d182410c5226848258c7f16a909060d389a3130e25444cd88c111f2220c32d803d05de09cc1a982a5133a1744429885110b21d7c3b58dd5100e003c3698aab142a111c10282030d861d5437282411b7d07d62f681f48a4717b431e41a7834e196c01e852312ae21046a284529083270480f89c1136221044df909113b121064e0855d150a2414466888f08b62e9c1a982a510a6215c42c8c790ebe1dac5948bf50da616f450a82d7093220c422380fb0dca21040ff829b0d86193c1c08bca9083241444786e5093223346b48a2d075a32b42d286c30c9e0dcc00f480b85520032327c4fd1d35069e32d803d034e09cc10e865b007a069c13985230c9e1b6431089590c5618b4289861f06463b2c63c876b1652202c04a80911f6638e42d6480b88b634a42de8103054a0c8c2898de3018a006475086f10f26202c2a886a9068a2854101861b042d202e289875d0ddf0d7c7ea46d98c422712327d19d034d18762ae8513183109ce6a2919c834f358c42981a70cb600f456689b91a8a08767ca89b683cb099412341a78cb600f410e8d451ee2196c01e821d1a8a07946b18845102a148c13981a71082351464f894684e7196c01e821d1a8a07946b188450a4609cc0d3c841034d09ce42288411136251c48888d904e5168e173867084e70a9440a878508b60a845b786550b4618744ff82728c3b113c152831f06421ba44058a930c3909ce225844f05422dbc1528ea106ee0d3c37682731459168e28a85a3120616763268a2c843b358c429821d03ca358c42988150b3a0efc7f58451174e195415089488b3b148c6b18853108a1b640f28d6310a6148c32d803d174e25242f78853174e252415088dd113e261415288150fe21e1422d86550c9e24c443481c50b3a19344818cb08c9f20541508655088a1e145b785ff021e135c327838b07323c2c34588790dde092c2d0864d06fe1cee1908a2c8ddf20541508655089e39340fe8a85089a2f2c3e187c91452279c55c8ed9199a203c5a7803e8c9f3a242ec83e904d6098c2e68030889b1fc43c284fd0b461a2c185805c84e7113453b803e83cb148c6b18853102a1fc432d803d03ca23a4458887304e6253410e8d4512ba17b422885130b5a389c602861903861cea139c1e510e622c42918d630fe21e1432d803d04e635148e4895d1236144c0e285ad0c9a186c658464d869e0a6c1be427383ca358c429821d974e257a0f2c21d0bda08742918d63108a1fc43c2865b007a07941398d450cb60a9455e81951152238449783230a263a84713864d0c9e186c30c85a506ee1b042ad86ee83cb08746b188530a4607945808abd838a032c22d80f70f8a051438689e7164a2af424e41e59ac6) (ReplayFast.packedGroup 6 0x24c4208c32313f50bfe801900d10a106d64d0889b139a24444ae892f036a242c190831f0ed229b42908f4c8547134402182e5232e0dac04482a283a300440e842a389a218140218c6305ca2e6c2e2863e836b0d4c2084177940a3f12084c2a302120214085808102ae02e465888ba821301ec0d382a30fc204242bd817682131f842ff84d10afe05548858109036a19bc2e090ea8547069c3f0807b054616e40448fc502ae22ec13283090686018c80083f905fd16e66f386b10b7220642bdc57b192920664758f3b19fa43043f2c353054a1c560fe862913fd16e62bf8c94854717fc0d384d10086318c17286b10546021431f85b92216043407442a384120a8a17fc2ff09f115d64c687e5129d10464d0899312ba27ec49743b79e6e370c8ab8cfd148e0edc86041779cc23cdc8ab8f3b0aea291a03dc1a70cb601ec037c06f082101ee0d381770a521c5429384f10afe15ec2a88dfd00f638e419788bb002101ee40c8b2d169a214c42c840b1d6619f43af876b0da60a941a98b65142a2f340e9837921e2290c03d81e702d63ce20bbc1a71d121c542a88177008e3f1c6fe901f165a214c5948bfb1d2e1ddc6df90e508b6418c63290989d2f37f47d88fc7169a3acc33e90c49bfb37946fe4177834e3a2438a857f0aa213546f180491b7e3f3440c8b2d1d2e2b1417181769d2f214c5fd8fa10c1e2d944a14e898d62419c3434e45938e42e44af4e399032069c27e85270a56400471c8b4d1d6627044d18de5130a271c2f68f749c7307bc86f4b4d9d1242fa40cc9a1137e27344c18b4d13891c560d38e450a4e1c5471c836b0112310c1a288189d13214c4288bfb1542405a71cc1a70fc2442c71c4ddf9bbe402a40cc80d0fee1f740098819075639562f683409c8b281471cc80d0fee1f740098819169b0eac2f68b4c9bbf20fc52d90be9bb705548754d6d854a3b326a2c9a1137e260c74b892e8e2b069c0aa80870e2a055427b47e18d6212920d3c1a7004a162409a87e1097e404c25483b91caa1aac5048e8306ca442c3294d2d81ce0b32504cdb114111f860d380250b1204d46a290a51d1634b41238fc50fc234042e64d2d9a8a1624665c365192b442c7e24c279ec226325c0c89311a224243714ae38a262b8c89d4b619bbe25a2571c1c522a52abe7588970917744d41834863a2aa12a23f0c1a71996194e01b90f88bab25342fa8c94867324844c98a69129d095625384a90772175209cc4a70952352c5ff40af854a2e02012c0af004a334c0578139008a069c01281350b16161c2a88b2d10a6215442b88590ed62fec6268bf50da60ce412a84bf0bfe1f841ad8ec907ce0e841a08ae30bde246477a8413838a16ac329837c87cf0f9c1f2841308ad1f8631489631dbe25a413787e084ab00940578139026a154459688590da6095419cc9b120d6250478c892884ab04e401280af026a154459688530ed6215462690d310ae2fd45fd86291b7e3f4c22885ab193e071448c4139815e009409c82550f4e3efa12ac025026a1544596885317f604e405787a7000241c48d390a9126904e605780250272334a0e6c2e31c8904e601280af026a01240d384c30b16095456282e30d6a19d48d1868b0672073409d90410271095601280af026a1544596885317f636fc0008b60815f00940d38c27097e2b5c71b88bb026a154474a8b2d10a61d7c05780eb92d2262c4938955061a2d4a057cb2d10b21b4c42b8bf510a21dd442984e304aa02bc0754255a06224844a78dbd12c502be12a80ae85d31ccc0f342559ada34f43888fc90ed63a540e28d350b56112c12a835b1bb60df44588ebb10c909560e285ab089634d46b68d3d0e223f245fd876b0ebe3a5445a894b05d230245578dd506a63aec07782551fcd02be3888fc90ed63a5448e891b115224ac1ad830d15be344c5ca89f31baa355c43180af040634b271bc605236d309e01281350aa238dc0238777184d30be5fa8c348eef18041708776984f309c4b489b9124e2554596834d2355309e71c8b2d10b21b4c6138921129e258c0e28296984f2cb442c86d310ae2fd442980eb1d1230d46178c2712c13a263af8e95123a246c43588e1115224ac1a38c01061a111c5558611040637547474e3992e632448d689949c6f069c700c4c31bc70b946814d6396e6253a3f0c877116a24d448e85ef05423c640e28d6d0caa240c1ab8a2c8a47258464f8934806b00d415140eba0d624a44ab81dd12d500960d380eb0d6a009426184bf1fae148c3f08fc519961544596885310ae2fec5fa8dbf1fa63f5c6df8fdd1f02358c0e2898d131e438c4214dbf9fd625042fd897c9ac73f742898c189997069c8bd90a48fc3407c17386710bd2332c3f0898d131e24e488b894e99973bd44aa8353054a27fa3f0c7e11d6642c48d88f808fc327144ae89bf222e251a291c0eb034e009425f8fd709861ad466182e10fc21544596885310a21c445508fc9043a148c85889928a473f5c59688511542215c5fa8d3d10aa3134429876b203e332c85889f306a6144481f8d6f12ba23644978b730bda148c07986de8fc303ac35a81a7004a12fc66182e1098642947458d010fc2442c87985cc99973f5c596885110ae2a845fa90b11c6d175650e8e90804b03ac35a81a70cde17a42ff86011fae332c2a88b2d10a6214442c8bfb1542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c2eb8287067a4072143c0110d462d1c143826d067b0cf45b685fd185909ce01985890afa1fdc1398f9c8fef004c01985890afa40ac26f87f7071620944c0899f138626d44de83ab0bda11445ba8df8904b00cc2c4857d002640ac26f87f7073a403c01985890afa004c81584df0fee3d8c09e868b06163bac4128a0d106a19744e98afd8bee25f2412cfa1054e386c33047f7a1fe122c0d680d70d1632ac89340138066004c7ce90c30066004c2c4857d04e743fc3308835141a3fdc8be8fa0802715f446b858900662e0c34f8273071636d4677880d104a004c41187f7187e1f72139c48b090a137c06b8273010213cc0f24a418d5a2e0a51ecbf1042522be06d809888770d9486841a99dce0fe47488063035106ee79b8aa9148e22bc76f410b83860de204ccfe5065a098c183407b82ae46240858a05090202e2019ca410d561abc01989b700f6162425a8f230742421c4df89c50c42260c09c85ed184a2fec40a8c9f1bc6251a03dca4103761abc03d8a410d561abc01989b7130611444df85ed13420eac46c891111363fdc4e28803100a2fec30886130c422b9c5fa8c8f102a10ec56c8c9f12ba1cd44a385bd0b5a335c5d4917502de1b7a019c0990b1212d484381bb0132162451184b502723d6c01940c7864635b204cc1bb14821abc04c807b899617fc1cd8dfd0b1a020c0ab84fb1cfa01ea04ccd0714821abc21d8eb3054a02645d48f950c1e186c30c899d12fe24ac12483ab01ee28f4617855b0abe0d3c5c08b7f15fa031a12ac9e1101d026621d8eb30646012412a84cf0c1e26744bf8943075607f476a82a50ffa20145788c8f0da60aec16c8099091b02ec24642558c1e095221dc1bb14821aac4ea843b1f8a042c58c4c43817613f42434b6b86a2384471e4a3d986a1b346854255925626744bf8b4d128506ee0dd8a3d0262133c33a82e514821aac4ea8e8d0bfa3fb20ddca3d037612d412a9130837728f40988a410d561abc0dd8971136e24bc4d0834716d632a20ddc1bb099628f40988a410d5e38d41cd8dfd0a5a12240438f9f1f4a336c3544a25868e3b7a0ddca410d5e06ec4d8899912d2249c4bd83ab172e17b43b6876b141a1e142ef86491a1d06ee0238a3d026229040dd8a250d5236c451e8a410262011c0dd8a250d52310c02381311d660c8c6588089087a13d427e8efd16aa07ac104884b045e1b4c14a8b7d1f0132c609882331c42190c748866b050e3e941179111090d28967cf91cd1f3e0da45128ddb050a19ac11781eb1ca23bf47dc4c43808e1ddc0ddccb10376310a119c0351c4208ca6edcf9f06d2289472f4a3d94821aac51e8ddb13aa133c4ae8de31fd9386606b84889bb7133c6f185fc93ab133c17189d50ba619d251ec58d0b12154452086ab0d5e28f43008dfd1bb63ec26fec4cb1c6a0e6c29683bd08ae0f7a6edca410d5e162435585510b1a376c74a8faf1d66183c1a3892b133a092407b8c2e9bb728f46cd8b9b808e1dda51ec045147a132c2ff8e35173614b422b4d9b89962b5a680d1c7122532c64948941133625ac8e38c1c995325c44db892f12ba366c4d04c9585c2330a63fc2a5185d310e4b2893512c22d3448e4a4194821634350843d0a42310a631c4cf1ced310e520858d2341290652086430d42163c008880d17063db2617c2d715c23d125a6c8190cae3862520cb4d148130b68b789be969b1494375857d185929060428a410d421a8c8b08365144a2e0c61784cf1cee2b145a68e951d1a02ec2418fed090a13f41918ecc985f15441a28365050a2e0c4fd8fb11f5e28f402386010eee08bc759831303be28ac5788783043a2d7c7c04a419482133c5a68bfd81ae02025a6c66f0ba61222182c8df0609290604282931c420a1c1468a4117063f12520cb0b14812c062658b0094832e0c35285890aa227ec0238a410c0208bc3bb8faf1f62077c7598a2b0ec6183c6174a4193f62e0c35285890aa228f67d781bb1f61289e0088fe093f717fc51e48bf8bde22fa40cc3ab03fa03dc5208ed48cf31ac4337463f90f234021b5c36b03cb079418445c589aa378a2d8c5af0b6219ba2e0c9a312be242c4984441932a11044d1457b82ae15ec50245b996ca1a522bdd18518850ede6b08948873336b44dc4241940a13d47dd80370062069e73e83e2826b1a2c1cc8f0a80df01bc0d386af1766090403781a70afa04d4749836706ca1abc35090110822011c3bb8575076d10461718a268483069c037857d026a1f8474986af0d42404412084d50aea0d9c1b2834511d632a47308f370822291a120c57d0fc23a4c35786a10cde18041208575887a148627d82a382ae020a120c36706ca0d144758cfd1cc20a8c86041098866173a03dc43907bd01be0d3806f0af204d42bc84bb210e15e474c84bb18fd01be0d3865b00de0424290807b034e1f842ff8fc50f4e2f0c0ab8679065a07bc45d82408a43042403d81a70f4e2f0c290815704ca19e2290c1a70fc23f120dac9bf139a251c4e290bf17fa42a2084c109068a069c3f081b505160bfc80188530ed615d4759860f1f26224c468890910cd0bfe4e0895f12920a8e19182a103fa20ca145c9bf139a25744a39073054a07f44ff41b5834e1f8403d8109068a166c27182a3036a148417f84fd1bb60dac085828b0102055c2e68cb1017114864ca89a312be) (q (ReplayFast.packedGroup 6 0x20d44168807141a2c947d090cb050209040768dcd1ee61832120c0b901760902140c98712ea39cc4c642739362262c4bd90c913310906152824280f7090427d405d86ce1aa2019c96916fa2472009c033044e004a019c013073600cc03d805d026209cc1438efc84e713dc0d691648067004c1cd805d002600cc59f852f1f3a01740098b3f0a5a3bf403d81310a62408c297827309f609047488e7d07be021c76884cd09024652139c4fd016a12242598aff05e21982120c4391d2106b66d8827280f70174019807b21fa2bac12081ad1f390906009839b1dfa14b40f7869f1fc906b602e807b00260e6c87e84f509ee122c0d68065224d06b60aa854907ee21a404087dd048218843018abf218105461b2913280f70174009839b00f612240a8808302ae035c27d8e7d08720f7c1f0860300890546009839b00f601740a8852d0af641da03dc05d00260e6c0a8852f006601ec04185fc80f7004c25984cd00f5054627b8a0502a6137a02ec03302a2270c02e81ad0a5e1e520d6c0330502270a02ec03302a201740d6852f1f3906b601980130736163424581ad07f21fa47ce405d806605444e18013073601743ac828185021e5202ec03302a22e1c1b290d1006605445c389b500260e6c587848b099a02ec676892d11760c2c0198589133e15440e287c50e221e143f8805c82a3004c1cd855102a213f477e852f060a44640f787590bb217a432e882f15423fcc89d8af7136d1d66278852d1dfa004c04c88af0d3f120483b42f1905e2a847ff82f0860b1a7c0a8852f09e213f42c7858d0b1215441828759010219843b8882f106e02ec5508ae71ffe45d23b8c8db01711d665548e6111d63b7c52381c517391a7e0a8852f1dfa163c2c68a2706ca091424acb0b01010c160a8852f0b1e16345138013073613345fe848885e326844df8947092a25c20a8c1510b120a040098b0f099a0e6c24580bb0cc21dc4330883715ce183c8ba42818b12004c58784cd0736279424580bb0b1e163404081bb961a06ea0a8c0130736122c05d8b0f099a162467684f907d60a04182815112b227144b682a7063201c20a8c75902a23a544e98621105e20b440389e70c1a183c4d0892f12e20bc4501415182a225aa182c0130736122c58784cd19da13e434f828106091d6653c8af117a23dc2182c0330d720c1234fc58f0b1a004c008875907f10c16009839b06ca2fcc182428180260e6c2458b0f099a33b427c858d05021fa41fc428197061a7c009839b09162c3c2668ced03ca004c1cd848b01762c3c2668589050219843b8c83715ce45aa140c01317061a7c1cd830505020a2411b858909162c3c2668ced09f2233c73e83eb017600cc3fb82eb0cc220bc41a88370ee2201c5068ae7008a0f8c2f4882510da18323b8c603045a077c1cd882f15e2201c3b88a09914218324f7c8df0d1521b68b48f72904b24a47db89188fef22943308cf90c190c1658583048feb0f4c1174305890a122c2668ced0609101e20384010b491fa6655868a8eb3018c1cb84df890a21b4245427383561aa212ac27312d505de2f5885e8027004c0bb852509ea352c81a8177148200cc7ce817714823ddc794817704aa303426f89bb112624244ce892b0be2274c41a882d141a279c5928637875603dc5bc8759163a195c233862b0bc6280c19ec35113c109560bb833d09be26ec4498909133a25fc4ac85f113a60c8c152882f106a20b41218af1141a279c59280bb0b7a394c264892b163e03dc05e862b0eb2095226fc60f067b05dc5208f76850f07bc2ec4177806605dc7ce8177002600cc29784f709ea352c3f48981137a17b44e18621136a1144297890d11aa267c1d58df90c26184456c880317f61eac5fa8815078a07d464f838b05361cd487f8eb50b56335c676855f021e27ba0bbc28700260cf40bb852f00660da635c8e58867b05dc2978287002600cc35c87f514121a947328a1f202a10f425784b717fd0a1e1438013067a05dc1b48aa30a5a3bf429884fd0cfe07bc1858c2120450da60bb852f067a26fc4c189c50be226841d58971136e244444d865d105e20d45068cb716390a1e0bb852f067a13f469289bf113624444db89a1130627144ae89710be219841d5882f106a20e450686d3163a178c31b8286867b00cc0bb852f002611bc35c833d068a0d941b3836921fa1fd40418e6486d31fdc330802d105e20d4416883915e228344f386d3043a3fdc7d090f11a0e0c8c7a282a516e6074410282bb16be059c0de80a1083636da19ec0130d490bf64ab8beb12d505de00984f51a9613dc3f484df002613d401982fd0d7205dc19e90491fd20da219ec17700660cf20bbc2fd002605da3fbc661106a20b450689e7142a3e8217ec03309be004c27a82fd067a40cc682808706d21aa2180c5eb15f90bf600984df09ee13d45028155186e0bf41808f0b07ee33f479b90b31b851fa68348ba68d230d9435444df8112004c01984df0bfb1ae488786a089bf022400984f51a0a13dc75a80b5010110ee0de8864867b43fc245848509be035c3eb91670fd10a1e31a8690802700cc2c4801309fa14bc1438f9d20fe1982143c58d002614bc2c78fc508760042139c88f120a3bc44df415192ae0c644df40138b1215f400987f7006609cc7b18fc50906121c26f839d0b1e163435c81510022) (ReplayFast.packedGroup 6 0xf41b280f90b1e069e1438822826b162407c80130aa2069c4cd888311f223044c38999133a3dcc4e985eb106a20dc6268a0d17ea30944f981351e8e09064bb899b13a620dc5fa8835141a31344178a6d0bd6230447c888321ca33340f682310c06426c12084070702003404f808084832e4c23a413593e611446c181f5075204d2118c46108be36546fb86c30f3608c41d9844b0b4a096428886e4846311446c182590dc1069e2c480f9002615440d389cf08b617a42f585f70bf225f44a081ed0cc220b4592906305be010c11841a781f20adc009826f0aa2069c4c7865d11a224244d989bb08b620b441b8b2517ea126c6c68b5913e60ec41d7865d106e2fd44168b25177a03f407d89dd0dfa1e44067817d080e0e4a0d3c5890482004c2a8865d105a2c9441b8bf51a7a20bc5368ac3106a283407c826f034e0a02178c3af08b619744168b251a5220bc5368ac310420ad415986bd1c221bec3c780f5019e3f540be428782ae2c2c563903a834f19744168b251b1a116c24d882f14da2b0c41a8a0d034e0efc32e883717ea20b45928835189a116c15b89b120c627cc143844b0c4a2f1432a8941052a07b430182df1c550a1e22d865d105a2c9424d80fb01fa2ef46948d8d13ba1bc437e879d019e0ed41af817c8503116c6c6849b04e603f40d389f312fa360c1d38f548483004c2a8898d0c4229641d883af13a623d443f8835105a28344f38b2513e20a0c47a887f0473119c32b833d1ed5069e51c83af19cd06664b58a3919cd04d621d85aa8267321c4b440f9826603e44e189b512b604d430789bd0bde25142f48589002600f41b28991133e256c4da89c905e206640218abd125906662c48013007a233c411815719de41940d34135937a188400989910aa216244cf8a8508b6243446a8897077e09bc63883af033229b409a849b0faa1f645068c8f13e20f7c0f1c3af0762116c5b482030b7a1e3c7088fd5140d04d6536862108b631c41d783b1121a235444b826f054a284c07e80fb13e238444ee8803100a1e445fa8c8f1faa04d45e582391b550666310845b18e20ebc1d8890d112e1f443fe8ce71b9904d61d88a6d150a16f407d8e1113ba1bcc0f18dab0d823a7c2d240f98026162409983bf01f204d40cc899b133225947e089508333004c2c480f9026a116c0cc89d10bd636cc4b5419981f2004c2c4813508b6154432e882f106a20b441b8a6d141a2c945fa8ac31b1a37346948d3d033222844ab8ed90bc20ec4509419993ce06644dd919912d906662a88b251b9a090422d8e1712d504d64c58987129e273c7c3896281f3004c2a8858902660efc1b280f90bd2273c4e885eb111e24144cd88cd1362198422d8a85105e20b441b883914da2bc44f38b2517ea1b4c6838d8d1b9a26fc07682f103320a94182844b195a169428880fb026a111c16a864f0dc20dcc00f86bc826b0dbc5e681df026a176207cc0130b12154432e8835105a20dc5068b2517ea34f407c894f10e622844ab89511db21b545a440f98cba20bc07c8589133a004c4c7812f854a0e8a07cc5510b12197441b8bf51a7a2b9c41a8a0d189a20bc5788a6d15ba0d9409983bf04de0a04143899b110623044cc8f7313e230944f9860f13420bc41b880f907a2248c09783df07f2112c2d283cd0b5504be1d0865d106a28344178a6d06ca0c1404080b718fa419418590e50e96217c3018043025e077c11843f987661e6c3d087910d923f540de8475089a16aa07cc65d105e2bc441a8c4d106e2fd42a889f305e20dc453680ed060a0f7c07c844b040616942d5865504b214441b98e8e860b0e0418240f9877e09bc1d9879b0f42080c36480f90d7d0dc630886130d161b84185801f1b290a1e2a881330502197441b8bf51a7a20b45928835141a20bc5368ac31b1a373414382810cba20bc536882d164a15446e68d8d158620dc5fa8d3d106a2834120837087bf0aac15486bd0c2235421b8c65d105e29b4719882d164a15446e68d8d08b634a4561883717ea34f441c86d3106a313457883bf054a06641b8844b0c4a32b41d685a5079b195412c83730a22167a1b8c65d105e20b45928dcd08b620e4369883717ea279c41a8c4d15e229b4152819908961894656865506e20b520ccc0ed1b1a116c6948ac304de0a940cc83b506be0c16040847902ae276a0ccc79b0f421b247138199088e36aa143c9b1228e413a140c0130aa2197441b8bf51a7a20b45928835141a0d942c4887f117a262c4c3898d0c1e18844f88c250762264c76c82f105020a0e509849a8503197441b8bf5105e2bc432b82810642371412142818c22184c34586e10616007c5cc4241a28e27c2099c0130b12154426c8241007a0c04775865d106a20b441b87a9141a2c945fa8fa1219609cc18682a7050245cc12182dd182e114405d847308e216ac1e68ef9036e00e44cd892902663732120c58900260d94120869d05060bc434142839ee233847ce82a51eee198478783a3105d09061b280130b12154435186b905e20a1c0408157161633bc83288bb046e0fac18585d9107a082c1208981138626d44de828313210906180824085e321e42788a16850f0d9414386b90d450a1e1b285e911ae004c2c485510ba63c3420c83eb09e60204184823711760c2c303820b048226044e189b511862642120c65d105e))) (q (ReplayFast.packedGroup 6 0x2fe2093cf73133617ac4cc8013130e274c41a8613141a33344178af1118223e4441810701f20a9455581270e1105c6321805d1e6d049e4e9883717ea20b44f38189037a0d4479b8b730336169c27e81fe8187030c19881270bd617e417889410cc207b441b81a1058e2b9c05d82df22d224a2093c0c30026199441a8837141a2b9c09382fd00262ce4332882f106a28344168b25106e2b9c093819108b6279c62681710c422c7451c828282e3004c59c8665105e20d4506882d164a20dc57381270322116c41c86d3189a29b415b82ef0cf6041c07c890503c608a420d832b02e23a7430886130efa21941bb417186620d1426f8ac702ba070c0b8815720ba07b47bc432b88b619944168b250452241441c86d313ce20bc5368331056e0bbc33d80f90c3e189c4ee86f10dfa1dec3a086a9068a3a7424084951ac2097c19544959282081c0f682af058e280c16f8928890319944178a6d10721b4c74e845b105a279c16a82db056203dc0678f5d17f1064622d8331136224044528fd3209e3b6451c800f03da27840d082c701760b7c0c88926824f0cc44c5898d13e243740f68126850718847268282818703e43308835141a20b44f38481092a2c944178a6d08b620e43698af1020e030c2f485eb0bf227444a08e3304520a940f1841b09b20d1450a84471ea20a6c00a864f06162f2c1c5868b0bb207ac43c44d98aea1aa20ffca050105078e321805d19f9030e07c8661106a283441689e709021254592805b105e29b45618c4d020e078c20d84d91c9a030c0ff89570b920a0e6128ed913e2081414141ff8cc220bc53688390da620d4626841b105a2c944f38af11d3a3934561845b04520a9450a83f9088e1844360886500aa277432a837d0c9e1e5c0ff85a10dde2e32061ce4d1586116c11484df0a2a42ac5db8957018613c676c89e113e1137e7268ac308b608a41a789dd0c22353a26cc661106a283441689e70902049445041e39586116c321805d002233f447587b9054a17243108c251db227c451c820503c5125609289548903004c43f88f5131a253c4e78621184a3b644f885bd0762278404f882883c7284c0f1405b805e00ac02d88c0879f1bb435e80fb0ff50f362ad8d8c86d326644b4845b1a650c161a3896c85fb00bc0158bd3118109062fb85f9126d08ce22881c5123d06a630886e2833302ec0d0412783420b1c05d82df22d22482092c2a51a71041e009806f020e04944b78347055a03e40cc899f002626444da8089138604c44de8621024e06a452a84a907420f3c260892d03ba256c2ec81ed128a17bc3e34127811206a4804412581f2041c044857b1045041e00983cd020e03e40cc83690609041e1e6824101f204c40448013020e263c4d9896d13760ab44e9834713d620b441c894313ce1b4c16a82d703e603b452a84a9077613041eb892b049207741be8959052a07b411741078cc20f3412080f9020e17ac4b583470465041e41a8a0d01f202240838127024a08ce41689e7105e1dd4042808913620ab416b80ed14aa12a474883bb027a3e9426082fd05ea24a41858adb1e5e0b32093c835141a25ac092cc250742408452a4107906a28341a286a9068e187c0988085011225ac6128abf074224d452a84a718ee041c0928127046511ce1a3896888cf199441a882d141a279c61282d70742245a120c3cd033203e44cc896502620902214c5eb13a620d45068c2510721b4c626882f15e2230447c88831f820a9c45b8aab07520fe2120c99b133a17ac009898713a620d450689f103e6309441c86d3106e2fd45738c4d105e3dcc460888321ca0ab466688211bee1e6c1a3846712a207b4118829503ea05a421482408463220c4608df70f3623e4116822f05be00e40238923077e3814214823088cf274c41782ad1042117c41689e70eea23e44418fc10752439a1b8cba513a50bc62f589b0850710ec11c426f9d720b3c2f142298abe3aa20ccc013091e0a0c1e6803d06e203e4098826f089a274c2f5882f105a2bc44f3819904520bc40ef8b3d03da3b22178c283011203e42ec838b1a0a238c27e84f48453116c4e9882d164a34a44178a6d158620dc5fa8835141a31342f586210b923be46128a391db2393421d849b13e60bc20ccc013091e0a0c22d803d13a620b45928d29105e29b45618835141a31342f5826f11da08a44b683bf0c4228e476c843b0332126a226c45b12d63abc3304371891e004c01e89b113a620d44168a0d13ce26c42478013007a17ac4b48901111626cc1b88c248877157c36489dd0f2e3f5477088e287f3184436f428380260f344c582830ab6004c4c889cf12c6263445e88f510fe263c31083df8cca20d44168a0d13ce3b6476e43cd81f20d94348828d09290a0e009898d1322273c4c7862114b223d443f89910cba20d44168a0d13ce2c944f88239875e0ec411c8282874743c443286c1061e0dda1b9c30f0d8103e609a80f90b1a163c67e8b870b1e163400885eb0026455c4e98835141a1ee43bf85891e6e15444168b251b9a03ec6c683b1075e03f44f089f110190086189802086e300bc8cc89b0867b22f447a887f068e0ab4332882d13ce2c9468982d7040603ec07e8e111692126431584651db90c16551915e850f26c42f8897a81f304d407c428196ae246209ac01300dd03e62c48013026a) (q (ReplayFast.packedGroup 6 0x8de22e895f054a24c44ca88dd113e166c0e284ff1b22401453987cd14da15643b286d30fde2aac3268b77212908c62f68636840f081c39f87430d7e01dc232855b075a1262114c3230542134c1bb421d86460d4c5aa82750e56212a0d6c2b71ffd06ae0098966834f0d4c04d81358ed609d2098c52f0a72259c2ab8968820f063c718410182d2195420f821c802704d400940f993a60ab45c540c38c360402009c01301f2270a02ec18b02be1d5a009c107002608a201ec91d1afe252a009c0c300ba00f42be8d8b002633d40d686a0820317ac3308835141a06ac41740c3820e004c0d380c30262055c0aa8037020108a60d380c283ff00444064013820e069c4dd8013131e26744e98835141a20bc2f5890911a2224c30d81ab8c322a84463845b0dca34e457483af04dd069e307810780ba00f42be8107035633d435081a7035b062450f843d202a295427d84bd143906ae0d58228820f017401e857d0d5a08a409881ad1cc207fc01e857d035a055c08383a1020108a64e289bf0c4217ac46c889b1222268452c83b104520f7c4b84229938a26fc31085eb0026197441a8a0d0c2620bc4d0899314b2236444d84e305de17841d783b108b6201c4108ae90eaa1ec41f9421d854207e43ab837c81f306ac3ca405d807a15f402e8139043a03e418b41399fea33d207cc013043a04e433d80f8843b017409c81ab139226fc01e857d002639641b841ab963600f209cc05d007a15f41b286a480bb00f4356805d1f3904c601e857d09ee01ec2dd84a680bb017401e86ad026204e40c8c60f0187224c0614139938a25c41568347137e17ac233413180ba00f435680850afa0d948858cc50c3e04041d08131137617ac52c4131807a1ab42be808500ba0d9488581010742183c083c9c5137e17ac32f8a571849040601e857d1c16295202ec03d0d5a3e74009803d0d5a017407cc0f9110623e44b289a1133617ac71740f999c204c4330882f14da2b0c30780c39212030a02ec03d0d5a15f4665403d826a017401e80f903fe064202ec05d02723e7202ec139002626444da803d020e03e402e81ab14aa03b429083f7087a3c2c8939041198a17340ab8101068a091c496809912b62dcc5c483d080bb03e4083805d027303e401e819103fe04e40c8810701f2004c0418a051d16091c87b863f0b9904e60c8803d01f204e40ffc3d51f3e331209cc191007a03e40438107002612940d58a55094e03b409c84c11dde410450e8a0509f6079443c85330d020fac1a280990b9a198411b882f105a20dc40389e715ce43345b98a08827300f407c81910356295409c81010105078e4be8c9f128106ae21c85208273004c270813882e30d1c0b841a996c226c20c8c03d01f2041c0c48191034f06bc0d5807b14a90646083803d0c8633120c4c0110ca505c64c5894f1b7a2482098c371137d049637286e10d860f3c07d8760807b00f40928f9c824f03fc16d4125807a04942f58452824b00f42e18013007a197441c86d3106e2fd44168b2513ce20d4506882f14da1ae4670845305fa2b0c0938909136645dc4e29079024a389c09883451d3a3af40b8862d0de22e0418a915a82e33b64204915c826303e4352412782e20872061cef112d901d61318246807b03e40838075002600f402e899f137a270c4da80c30e1e1da43c187d10ffa42a44a2812712b60cc40984127938626f44da80131322116c11480f9020e017420d890d11aa225c15281270f9a1d945558189068a28542238205035106260ff887905460992093c45b0452106c07c90ab09b20d1450a8b73040a080c07d8df1053e0c7c1bb40c38836021c009803d137a267c4da8a6d0186256c19881270faa1f64506871721522514098c1ed03420b1c05d82df22d224b2093c95b0662004c4c8845b137a26d411481270bde25140f681a1058e02ec16f892d01ce03dc8b48ac7093a1c341a285db22c5049e3108013132226d448688d5112e049c3b68a0d0c2637e46c08ed90de227743c98dab1faa2f2a097c1ed05be0b1a093c95b05de004c4c889b5121a235444b867b034e0d140938515176e2c3405d887903de0682093c621024e0ac415784f1100a1b4c3098df10c220a6c3be8376824f3dac16a8009001608143098df08187004c4cf812f13210176321805d220d01d60098075131e26cc4ce89bb0cc220b459280c3024b0ec41e640c38026263c3308835141a26ec2f589b30186333476c8d5f08b620b45928229105e2424468889313ba003c35f40c39366004c4c7845b0cc220b45928229105e26ec2f5890911a203e430f862d13ba1bf409286a9068a12042ee849d059e208203ac01301f2030c0988075110623044c3899912ca3dcc4cd8429055a0d1c2f589d312a2223469b8835106e117c6268a0d15ce2fd46668c2513e237dc0f9879b03da08c414a81f50caa112c1d9407580ea049c2f5844c824f197417e882f06d2049c0b8c65d106a31343108e4d08b620b45928a0d14723b644f885c9105e29b45618205142610ec6e641278cba116c757896a80eb21fc47a88bd131626344b189cf0c420f7c03a855b0679030e009810701f2030c44188f91182261c4cc8f73133617ac4e98835106e2afc5068ae7127627c4102861302e2106c0938951066207b40d082c701760b7c49181c5022e03cc4ee8eff1b56) (ReplayFast.packedGroup 6 0xc43bf80271d0603a43588e6102020a941f581a70176291c17284d5026d04060eb8f3b00fa2aa407486b11cc20044860835316ca0af434a40e981d2430400882a1006a3cdc0eb8f3b00fa2aa43dc802706a60a9415e8645148e135433785e90f8223fc2318567042a100c3aa885310aa216407e8b29189a1b4c08084988f83004403e8aa903ae3cec15e8645148e1354337910500dd03a615b81d71e7601f4554801100623a0c15e8645148e0b9463184d501d1191615281d71e760d4c01a8f3700fa2aa400887b90efe009c07b890b034e1dbc3b588270e4a214c23689e30f821f843eb41d780fa2aa400988ff03ae134432282a519fa370c01a8f3708c617b41d58e6903fd191603e8aa903ae13446e184d5148e00d479b88eb03c243045a68cfc83c30044018877683af01f455486af0022075c3ed86010cdd075e0088cfd0bde00d479b82a1002623fc231807d15521abc3dc877f03fa075c07b80fb01fa291c56288eb0fba28541a2834f0d461a9430f85510c8a38440f0833c8c8b19142f247dd806a3cdc357876d141a2ecc6e183ab1da9075e67e81fd002217bc01a8f370542004c47f846300fa2aa435787b90efe075c392849d093615442b487dd0eda1dac62687850d4a1a841a2861f06fa19540db8e4e8fbb0b6416d82b1055e37620ebc1fd0e9a1dbc10d82d905b6075c158834f16d51d5623685671acd19b6231856718c901f603e8dc30b36004401b80310eaa0f9c336801311fe004403e8dc3099620a427f84d7148e00d479b87b18aa61e4e2318bde8eab01f42ff8dc28cdb3cec67e86291e7601f46e1859b0cda00d479b8011006e00c422d8829099617fc1f3466d806a3cdc2ae807d0d26214c5948dc30b3600d479b8011006e00c42ff83e709ae2ef4523407d806a3cdc67e85ed00fa329c79d407d802233f422880350b363cdc00988ff0aa61a2459487f10b4a13f44448b85104d00d601a801100fa18043ed40358f2612ec55484c3148e12fc6e180110eaa20a467e806f11fe13fc01a85dd218100d6008866d006200d2336c79309762aa400884bf1b8611442618a470eaa20a4336866b038a01bc03e88ff0fb613fc5dc85ad11d61fc463c8d9080fb1e4c25d8aa90986291c25f8dc300221d544148cfd00de01f42ee47a58f9a1d943cac7a51afd1e4e008887c8ef713fc3ac4771854a069a3acc55317bd1d5625a887c87d70d4c15283ea8e971dac3c2837c81cb0e6c01b807f0106020401880e5044e131429c8cb311fe0f941f08f370bd2180c2228ab519fa430479d82a10377159c3148c6681cb020c040807f15520e6c01b80310e963cdc07284fd0a5e150447f845720ee154c1f184cb099a17a48838af7148d03961cd874b161e122c26680e50d16403c46f40e5817601fc041808100c606ec072474b9ab612cc2a090768e8713145d1446588ca20823a0c489082e2fb22ddc5bb13411cfe58482ad12e11cae4a6846f0b36247c39580130d5625e44c18d6f1b222c1c5aa472b930a2534237891f00de25e422e84ff0aae2d02384c0c908ed0a0615682811276300c4cd4281855a2fa41408c0312511bf64d1893116ae25ca379c18103951bbe60880571bad1b5647e801312291a7e00480a30ea60f6421383f48d3b2fb4244839d0a951a466b888568ca7113445f45dd854217b4228803b038a16b43f887f30e92325c6268be1079617740fa464f898e394a31fc0610a950dce18883728c6f350433f4609939a155c4d646078c1213aa2ddc5bb125d17f64938b9712d1176e5fb89cc8b9b26644d08503132d16ee4e68f890b7516ce2ae85b31665172638b811a8b770d4c34b85b390a61dac594809b99ba026a2d0c921132a258c78b89888b3f1fb452d8e3e8b2b155c6298e3e8b1f15745818a371b1915f66f28013079905d64c3899502ea26242368a370d290f362be83cd130d16361a98c908b1322744cb457d879a32ea2bdc92317ae26622baccaf0239148615285208ae707f41d4862b0bc9157e59683531f6914b64af8c89139913663c08a5b0f0a1dac5968d8f1de5041625a860114d646dc26c86b10d5614b41cd84d3020a2fb40d8c1b11dc9041650e80ed0d0221f4082855b06d722ec1b5455b89e626e4498895f12e60714298c29715c22e52279d01f159a214c3b584f28a5b18045978aff0a8514861868dd1052d13ee785830289e73a5477944f1965a311c42943b79372257c4b98c91172a2b841db44e18ece255226fcd6b1b79134e25a84d289b318046c441b1810e06c41dd8f22816712247a780b309a715cc5114495899e3862240cbfb16521dac1184467938207f4407444d8f462c94344443d898e19e21dbc30d1b7a0edc8e489308877077c1604439863e2ddc5e64429874a0ea44ef4423882a38d20e0c50503810fde74089ad136e13fc4c943f38d622c8a1f5c32308450f7e4858b8922d10f561d08e48879f1654009859886b3004c1ac43b1879a0ec423b43cd88ba116c4cb43ad89fe154c1d643b19d0213fc4d643ad905e20b441b8a6d164a2fd45e586510b4a0e2c2d94371886e110c2e743699752012409dc0e305c6133c77d813a867b07f450d432b8b36268c68a875c862b11744d742fd8d622c82151c53d110109be03782e112be265415282e5126226bc22e826f137219e44e6832305072acc5a9426f932a)))) (q (q (ReplayFast.packedGroup 6 0xf3439d87931236248c49287b90efe0e7a3dcc2a51a7638fa3bfc06f0a8a00c448d82a511522384435892309fa1dfc22183451ccd1e763b487d120523daa221c6a50d46110c6d883ce8f272f7c5a089508eff255c4948bd913351cee4aa8999179e249a33bc953134a2d044924593935e1174802451786ce0d94008442f8b260042146c9751312262c4c383cd17921b345ac425b80de15140188195131a096c1a2905b085e25d42f6898b10fe23d44a788bd09fa0d4c1a889950d4a1a8c2218db10c860f3c1468e7910ea248480385470fe21fcc1fe871117f631342f085df03ea0b441d48b7f10c910be4c584fd0a2d096e82d898f1312262c27e825b07de112c21789750a2f19dc5a5873b124110be2f683a9085e2bea12dc94f054a145c49086771cf225d44c383cd04b5145e4c584fd0a2e2d2c39dc987079a2f7a28bc98b10fe23d445e8975200e1fc43f987f90ed631343698b7303ea18445af80f303370c84432419580de151401884fd0aa2065445e894f11ea21fc4c589890aaa155c2ac8553132a261c35086a5169639e430f834512ea24844c6898f0bda31843f987f9189a1b4c1fc832116bd06562a8806f0a8a00c427e85170d421a9430f8293068a0d9c0088a1f083606541e6819b12aa26c44d98999054a196437c8c8f141a242c6fc89270cee25ea0cdc3cd1a42066c84789250aa6248a0cdc10f01962d6c3e187cd14da07144f387170da61fbc08b82631f92066a0cac551169639e40ca865708ba12bc4d28979124a03b46308ec105ad06560ca8a6d14ea1fbc33483c28337066c1be8b5f0b5a193412b873a8ea70a946d04669854a1c8a1e1c91b12aa31844a64195832a22c443988e912ae246c4aa8953129a25642f684510ab2317c3f887f30e222fec6268c2507f2381406483c308f9065632d8669054a2d6c8558195124a247c494892b11c222a42ac85ed1042204c1fc451780de15140188d150a2e26bc4dc895f1cf224c46c887cd0eca1e54498451780de151401884fd0a2e11742ab89550de719a440f87c28cd311dc065908f124d145e68a8953134a158c2b082a506a62d2c4bc88c511fa221c2288cc305ca249406581c51ba6317c53083210ff20e4428b4645929a43244a840d981b201fa1d8c9c11292420c4b94273965231e41e68273076241422dfcef517c114ee2fd820b17f63f4a151d0851391038e29b8f2a8107038c29d84868103118c151407f80fe020c0408010873f15f44d1844113fa0e7a262c567135911b64b58b971251109e156896488071314587436b8de6171a15eca3708d90a8e2b38b2b0429098e015802d101d091e2318e0882732c8c790858102723e7c8c38454846317fc427839b13f6015c1f485bf1c690786357866e83a32384472890d0cee23c20a7c64906fd037625d8678816f3e7c35184430d4900c60808a870d6207440f0810103a202dc54386b101ba1aac68a83311f160114018814f016a0b2458686690cd613f42a38415082e0fa485d8dbf165a214c42b8b2917f62fd460c8272816f03741988f8b008a07440808031150e1ac40f0814f016e02d416481a1161a19a433585d70a8e10541f4851e83c30cc487a806103c107fe51f847683c301942a38b0c83a300c4543833101b6308416481ef0cd6150c2434101806201bc0808a0519de36d44f2418992561e4c4d4417b93e613fc5e38e2709da13ac20f8147070e1c743ce8bc90769056e49489b1176a25f2080c52f00dd0376198868506620b8c16480dd1cb601bc06a8101058e098c355815b010a091a0adc15b06d500c6041808100fe00c2080c3311e222e3a074cd1107cd03962c081388023004467e40598d5a2ad41518684806f1ab4591402783fa20d450685f30bc1004600890c10062441c2f98665106a283485481fe802333f401891070cc2009c01891070cc220dc5fa8011020220a40748f3b006e3a0c79b8a891462440c5a181e11551009e41689e700b2009c50a8b73164a20bc0748f3b00220a9400988ff0f721dfc51a8bdb142501660088cfd11d607b4080882901d23cec01891070f721dfc0e8882701ca2e7c6e18a470be2199441a882d106e28344f38b2517ea3c7c11886ad1e6e2aa402c9102820303a479d8011002623fc0808509104e13fc55484fd15690406008817b0fae0ab4080417b8062441c0748f3b002623fc22e8101054a2fe433080bb105e2a8447581ed03424544166410199fa03a479d8031220e004c47f845d1a6d009e0748f3b002623fc018910700221ee43bf8027068a05ec7308661105e29b455087b7020220a422e85090296231c88f847506160c9420483030dc20d3c1a8813d0dda0f642138752820300c4883817b1cc203a479d81011e6e004c00880371d062a245a18aa911120624523855117c905ee0748f3b02023cdc1a28031220e004401b8e831e422aa4330883717ea05ec4148b43146206240f0ca4700b2370a0bdc0e91e76004c47f845d0062441c512834502f619840ebc82f034f0a944104101868a03a479d8013002207444138101144a05ee4758011158e056c0bd8b0c820303a479d82a50062441c0098d5511fd03a61a98011057a00c4527910680fb28bc62c403183ae3cec1a98031218233f431485ef006b1a546788852806300c40f088ea806300d479b81d71e7601f455480110f72) (q (ReplayFast.packedGroup 6 0xf445c487668b3f26bc4d389250196071447e888704162cb42cf884310a6144428a84510e22047402086131c1d21a6082806f10d2155c203449992a613fc24c4869820a1aac11b483d96961aac0124493849226cc49589a912b2117427f8d91168229b42ab87ef138e16b43558b4b1af90c3e49489a71362124c4ab419f9d2a30244a5834708a207144a984ff061e16b42ac80f3033e1fe23b9c91b16c62472187c4511d2a41640e28c090ff623a4458894b12a6256427f85ad08721fc43f787f9061e0c4463c87b70da611d41be864d072220a4432855509d50a7e5788783061a3ecc45b876315ce3f2453a875b0ee61d7c6de8f2506f20bcc4548925102e24ac14d829f038608fc27f8d790aaa085a418c96712c624746c8894a90530fbc78248278e22046a37ec68519561bf2412c9a708ba2632411c97908ba25d240cc93d08ba24e240bc92108ba2492406c65708c625e449e89251032269a405c9a308c626ba26fc58d12ca2664491895109be2cb22d0c98b12c60c342d047fb92a611744a747f7869a259a3f4c943126e3e3c49d40b9817201fa0d9c6a303661a8218ac31513291f8617082c88fbb257c48d8953129625442b38b5680ef23b445a80768303115403181811d49076e41081db0bc51f6e49a8d8512850d2e4bf907b1bb90d261a4834b061e3cd23ebc34d1c7e35ac1284439838a10e23e0c01322851ee65e487b3902e1b72303c7ef0f6e181a19ec62106791e962f485ef0bb207b44a246918d222cb209cc6ab01ba12ec2ff81388f2b2544690855d0026257a3c9c6ab1bcd1dfe07b87548ebb154c3ae476189760782074c0e9094d16162fd85848ea725a448e89350bba258239dc5571aed04b609682ca8dfb1a0c6b986848b07283c500454780261ab42a344178b06105a272c4e518c11b762fd8c9e832b1aac221417192ea2634490806f1312262c87181c50dba26543558921131605c46918c6082e31fe4369817112c6065434146dd8aae210a2dbd14d0d29164e5f38c5a8b0b327c61989e2887316dc63044178b0a0042069c11b023a028406943e78f0a211475e88c71b450f7e1568cff1a250b0e19782c3090e105c24443b7899e0b8c070813686570cac137c4ff135d073e54d8688804b18140128995099619d41f3895f004a265430284cb020a268c33b89b905ca24c407b83b7039e3ff45888397017633b41ef834509f5073e4dc81c5134603dc15288dd113e26bc68a846318b62f7c3e887d9165214145788c8f0da61fc43b085bd087240e2012c60507ce257c33b89b908de073c172826f126212fc4d180f7004a05120e7c46f00de11bc65f857d0c0a0f9c33b8d15039d0f9e30282e10ce20f9c6cd899487cf1ac41708cbf08de0f9c012c0251a290f9e1708cbf1346116c01886fd00861dda0e7c46f00de32fc4d1860512be19dc2c982a5010e03b424d88210fa1021e26b80430c0a33640e78087077a0f9a2c9c9af137213fc23785928cef1ac436e4545853618b40fa8b271025126624c819b0a8a00c45c2895e8a8b15141708f708a8b18048db8cbf008e1ddc7b844998d1e01bc24c85570a8a254a24cc68f0932151601882e10d6a330a0cdc06f09fa151401881950d56066c4aa895312be155c24ccc13180a25348e48d9c873f32fc02341a793720d4c1cc86948337066c0d384fd00de05ec4d2845d1c021d4c49341a7833601bc2a281950d5600c427e81a7046e0e7c24c859f9946249224cc06f09fa151401881950336069c3558237073e101e22e83c391222cb211bc237135d0e7e2ab8925134e0b460658557038a231447e88870ac615843148353054a374c190831f05a211dc3e68a6d0da61fbc326909485a33bfc4ff41a79c0205ea0cdc17b1c02262c03789890a8a0654355899509fa167c490898b038a155c43f88f5117a234c227844b06a638fc2af885901e61b4c5af819b06f905ee0378545032a1aac01884fd1a2a0f340d390050e7605ec4c5898717be24820bdcd150cee0e7c16882ef1ce2214c428885718f22ca43db8bf5158627dc5e5805b09320d7c203817b18460f0c4058d568e77253c48d895511e625420d3c06f079a15140ca86ab1a2a00c427e81a712aa254c4a8895f1c7e214c42b8b2917ea126c60285a701da39ec4a6441d932e107473689768de718a443841a780de15140ca86ab1a2a13f40d3898b1312265471f885717ea30148e4897487872a14429885110ae31e459487b717ea2f2c4fb835f07b213ac41883c2834f01bc27e81950a8a1aac1e6839f1a2a0a940d3888711fa265c4d78a8506a61bcc5368af117962ccc429885710b21dac5948bf50da612641af8c0510621694223841f1a9a3d0c1da46f390a21a5a0d3c06f09fa06542a286ab079a0e7c68a81a70fa21fbc428841d0936169c07681b719b238fc5a2441d9c7e268a0d3c06f079a069a1e1ce270b4a051c20e87b2873f26944cc89b9054a0d4c63642d19682248a12dcc151c7d0656847825b032a01bc2a2803109fa0e7c5a582d1134a255422e86f285a31cec3bf88b110e623a44ab894d078607142f687f10fe61fe43888bfb189a1b4c45089590bc230941d4868506160de41a882d1223a0fe23bfc77f08ba25e463087f10ebe1e523bfc7a516b51cee493891b124a247c22e8c0517ea19a21cfc25b032a01bc2a2803109fa) (ReplayFast.packedGroup 6 0x30920cdce951a6d03960cd896f01ca2594009896708c6016474a8d3712d503963568f2101ca16043508f9f0c85066e55a86ad00b2252c5d989610026259c09c896508c625b427e853912c6066c48e8b5d0f8628a46fc896a8337423c26a819b12d506ae2b08555035625ca3d7c45d0f5d156e43b845d09fe11dc33f816d08ea1024476825f0dc20cfc38c84eb0706183c039414792e211744b4850308ea017c1df887711da22d433f825f02da102402a879707261e9c04f800b15c639042ad407388ba13b4275869f028e01cc1fa456381922fe228dc51b08121faa011c5630046169a40bc6ab0d4515d62ba84768faf11444db47cb9a9226c23d2cba11fcd156e00c855a89bf1a3c26f41cb8192072a28ec48f0a39036e2f587a480ff036c03f40d781ae01fa06ac0d500fd055e0ab807e816b02d403f409f813e01fa04ec947013a260a3dec9cd20e61d5c34a47bb89fe37823b9c45d0a0e0e44582440188ba141c2008b0489b715a426d4763935a26dc2a989a08df3118c2a9851d16521fc43b186f913051d8e2a98451179216ac281870e8eb3140c3d84597923e249c2cb8c048e2b24f438a89a6861f0c3c4c6475786a62732398c941042625aa395c99b0bde24ea387c9b7038a24ba37cc97b12f2247c28187588a3b418c24d8b590a3919ae1a38f1c8ccf26844cd8d1d12c918c64bd897717be247a2d0c9931312258c4908f1d1315167e4b589a7128224a44d882a10fad166649f85571279165e49385571249164e20f85e488771a2c2ec830b0875125677b882c88330e742a08418876f159c3de821483470eac23188212059043607082e3009204ec086839d1cb646e4165410d876e0b8c2678c31034612547af810c826b04d450a455b89da13ac0b0838313d9153e5f18b348a9302ec1f544f396aa0fac27e8e1e858b041416244e180de19d408080130ce6441435a43979dfa12142438f63072e152224cc0e11cdd0cee0e185aa84d733241358baa858b1ad46c4426b8aa209a61d08f2283cb0d4c4af4179936624ac4c781dd12b10406037852f0d1605e47fe81011d6a2e0c33385d9030609ac162833a82f304045c186b10a5e004c2418f6316222fb409e84cf0cce19ac2658047073a2a3444081791f460cec1358269046a334c672901f05f5040624c86b1020214bc27984b5099e138475a89ef0a5e0792270c52f09c113ce297848509c30e7478641e58026055c5028acf1166166476981e489332e0c03743dd933a24ac2c983dc880f31542d543718d560a46781868282f70214591817b0d05067e6f38924833701bc24c819f03360dc44a189a903fa0a4411186b1164625b418283de8523250c0fe82a112fe066c024845109fe0a441b58e450d56101c249861f0d461a141a2830b1065101e40a8c4d0ed6338c20343718932066c0cf806f1b7e18845498e690cb21be4390886f115a239449b893d074a0ea43b28c8f0e62313450687f115561784873893507e60dc422884ff07f237a460c44999b7e0a9474a894d1266228468683f306e1124e4bf86dd128511e64d384138fca24f2203c7c90fe611dc2d680bb0fcd0f462ab84ff1cda38fa1cfc60f13510dc6111895486d718a453b43099266257c703829f86a600d20b4c353107e212c52d86d3165a2b4c34a837d02d215b43188756843b0a9410e418183020dc421b836a834b06040d284548397381428589f90e1d060622a818103950a464a1892b0bba25fa144c92f136e31844c1426f8a9e24ba11bc9210bba25d2111c93f1ede26ca0d3c26f1329067e49c898f152626320cdc933152625620b8c4ff0e7503ae49489a7131a26c4412897d061e13fc0cf408582e2066c34781a7051e05c465f82230c0203748db84bf01d20ee4075810500de08241cf808505120c242cb8a1d1be9069e34782d102e204140378601236e0374104828f0112021414483bb0b2e12bc7ec80ed0612156a0cdc2d101d605c4082806f0c0246dc0cd86ab04120a3c148419b846e2652075c60101ba04140b881f3236e0b440d38955054a03ac54a813282e304140378601236e03740cd82d102e23a54075898b134a1d6c22e878c82e305c403f419f947e31820b8c601236e0b440cd81711d2a0414037809f073e011c0cf81df045e0a5414f87fb12ae22844a681f5189a1be214fc29f102e24741a3830d1cae0dda14fc1c501960a7c2908966853f1f2c6c8419f9d2a067c3ad876314ea20c41a3829f0ff61e320cfce950ee630240cf894c873f0b440b88601236e03740828b4b0d56163441e806f097e3a542798493200603b4429885710b212a42558bfb17ea1b4c2a883a11f36355c5d58413102d0b4630091b70eee0b841cf41718c0246dc082806f01ba253c2d0868f107a05c44c7419b820a01bc30091b701ba066c01886830d56069c168894f124226244ca83531c7e2eec51041a7820a180406e819b0d061aac018806f12aa262c4d289b9080e180406e89b91362041403789a512aa0e648db8927092615441e8897b034e37d442980ed0ed613821e8c56b0ada117406588c91202222c24785ed103e1f0c408847708f21844309850b10ca35ec32a835507820d02168c10500de00c424986ab093221a444388c511fa24944d389af0c42167c2b1856105a2144428a886507a21cac0fa87bb10210f462a88df501da))) (q (ReplayFast.packedGroup 6 0xcc25d84c709aa1abc0098395132e261c491836f12a229c44d08f3d07cd0dbe25d839506ce131c1b783450d1e15f435780331336325449d81fd07bd10de4c689751312253c1538246872b1a3c25d84c70afa134426a83950fa214742a883e786ce46941b7439586ce00cc34784bb098e15f4699436787ce1abc1b78365082e1a841b38011086e0d1434784bb098e15f426884d507e60e5464a8d4487cf1a3c25d84c70afa134426a83e710061c9478784811a0d0f9e25d8f0f06de0d9435784170d42187c1f3860f17de26ea1f3c4d11e510dbe25d84c709a2135435783e706de1a8c352861f0aa216bc7e3845700623ec464a8dbf1e52359468344578d1e15f435285510a3a1f5450684570d063fda22bc68f0afa14743928d070cd222aa1b7c4571376183c1b7445786de00cc1f3868f0976131c2be84d109aa115c240c60f12fe315c49544579a661f421b7c0330d1e12ec263857d09a20dbc7fb8d330ff90dbe357836e885f2494065898888230ab401943e789763c3c25d86af13420dbe79e86a4857b109c54940f588c615a407a849a83d3164421741b78b16161c00841ad819615d20d5c2af104105c62d285a7080a2dea0b4c62b0c8e12446fd41478ada0d5c34b413989aa19e2072c35103720df203bc2bd1ce100f62b78ac8806700cc4b1806f12ce00f42ff80770a1213fc4b8867712d101de01e803300de259c072813912d205a43f88b2900ee12fc4b285531f8501de019896301ca247409c896900de259c22e81690fe231e423a838b1b2220c43fc86d30fde2a845fd874912d607142ca8973007a17fc33a866f15ae015c355893507ca25c40a385ef03fa0a8432683a1029606ac2ac821b00ee076c19281e882d300cc0378967027225a44b180e5123a07142ca8973007a17fc43b88b51086169c2d6866f0ab21aac4b881690f9a31e43698845118e052c192859c82d300cc0378967027225a4072891d038a258c2d3855312ca16b4222803d0bfe1174418847507161bba09cc03d0bfe25ac26881e112e618a409c8acd10a62fec7168a6b126904e601e84d108ae039601e854901ca1e9c4a540e5926a00cc4b1806f12ce11744b582a502d100f6072803d12d22584019896300de259c4b5817102fe25cc4b281ad1062152409c41ad92d600cc4b1806f12ce258401e896902e225cc2f680e5129613fc3e48a6d18f231343f7884518c230140d6891d0aa225c42a48ca50c3e148a072c03d12d22584019896300de259c27f896b08ba21dc47688b501ca25cc22884110a920b8c49a804903fa05fc4b284c318361aac4b88545036e06ac2ac89dd026e29b463c87ef108a0f9c2d6836f029504de23b80bb026d06de27f8c050fe21fbc63c8aa10f6e156a0bfc4ff0eb904de1718f691cde04dc0db817f01da16b48da8ec2882300f44b4803312c601bc4b384ff12d6011c3bb875281cb00f44b489610066258c037896702e225aa01ec961006601bc4b3896312d600f40728965090210444b9858d076d1206072896512d600f42e2893512c200cc03789671d2a068a072c03d0b8a24d4019896300de259c22e896b01ca3a540b4ca9312d9039601e85c5126a0a844b581fd12c217d4087859b006601bc4b3896310ee23b445a8c1b08221ac44b9858d12e218a41b581690c361ffc15882af118e186437083a50d7900f64b58961123a011c01e84bb0bda115c3bb8935007607f40724457923a25ac4a58ec70d621abc37c908112e100f648e89610066258c023896b00de259c22e89651ff20eac5a6849d126a1f443ec877715e21c5c647894b007a242c065836f0f89108e1cd84570bb201940f84033890225ac01985b70e9a132c427839b0bfe015c1f483e50866108c22b474d92d224d42f781fd12c204343a9891d09fa00ec5a681c517c225943a68a7b17d916de2408935006625ac2f781fd098e08c44b0810d123a00ec072cbe10e8a28a4854896c806725ac2408935129600cc3f289728067120449a894b12d607f4009896701ca1aac357897112d24204150850314a6031c422884b01761dac3698299101e00cc1bf804901da133c3f340e5890224d474a896b0bde27ec4b085b712ca0eac4b686210f8e3fec1a280e5032916de4fd8961090204e64b589350bde25b43108d0d1ff604e44b4448189020b844a585b712ca04144b890810c023624172891d12d61be400986af12ce25a42818a53018e212405d8bf5053221d237cc9730b1a299a2dbc48105c23a54172891d12d6180437c8969098e07844b9858d0c5216da37cc5b3038a25cc009896708c6154c5ef84070a0611444b889610d5627ea240c601153e2594661884f12c225ac43b88ed0df225a435785c512e624743148acd0902214a37cc59b1986213c247886900261aac4b38ba90df121a64b9854910d121e6281886c8d9b1b34344487598c22582413c827108921b62a98bdd0d1121ae1c580b290d316cc48e484389ae12fc48e8965038a2cda419c4cf0ce91526172854910661aac66145498b8a25a42a4896712e2140c42188451fe5210e2a489670b8a25a44b58b290c0247248db89610d122592419c9730b8a25a42a4896712d638fc4298b29010a259434491c912c11526172887711da22d4009806f0fd625cc267894b020225c47d685490c9d1fae4ea806e8783313450686550782) (q (ReplayFast.packedGroup 6 0x1204652855106d21aac3378109114a004c4d380c71582133c26b88a10a8a209424682a509fe301439087f0818f407c248807306d21204355866f0c3e205c1a28ca50aa219c40d98109114a24a4063803105c202dc4a083cf1e3212fc3c48bf502b5031e494901f0922004c4d3861f00e6120440b83450d56042445288a1018e0d940e4899a818f228480f84910212187c1b488a500e6120435589290cde205c1a28ca50aa200cc7cd81dd0f1226345fa84cb0a5901ce6838621203e124408488a5002613c41b4807311420f7449582c310660b94145855b018d0b0e80f8491002601cc17f88a080e7407c248862102122294009836900e624ac17181cd106619d424c84d712fd01ce80f84910026042445284f1021e01cc0e28ae480e7407c2488109114a18843fc86d3125601cc489803280e70da480f84910212229400984f10c4218b43f887ef154226a424988a10c3618643db8c791212224c31582ef0ad22674161854508ba231c02f847517021b842ac8719067e13ac1c180728ad3004c4d485530311156e05d829889e3229446585030c42269a249cb550c1e232a1eec95916aa21244258bf50da6187c19181c51e8a0dfc1a2864b0d5215442d442c3953e12d416184b500fe313a1b4d01f06d2040430f849102121aac65288170366124c1e783dd134e266c2318f9f052217fc27843dd8922042430f83690d5606cc6528493079e205c1a281011f3e00c445088a50c4226a44ce8463054a0f742ad8a011286181463184f08ab70da430f8491194a124c0808621133a26a423185510ede1c945ac85ff12fd124e1b4861f0922205c1a286ab02120d940198085092615262a4862114de306c186895889270da404284910c3e205c65286ab06ca00cc1a28551021226ec4d887cb1282156c4508c1b125207142498f188ab70a84186860b10b91526452862112863b5c4954545a0b62632296c15b0c4230d20e4c1c918b5148e4a9891b18b62f9c50144f186d2187c65285510212040424688a508a212644dd89a7133626345e384ff0c0d1266310905b135205fc4ce44939e7e1e2209dc2e3099e04ec24c43698bfe407c240848d0c0212440098109114a341c22880490c4223444498909128626a446585dd12560a2c4ac8369131e11740bf899d098607f409b8a6d18f21fbc42286191fb6097c0b4428b92860a845aa8323108e212c62686d306fe070c0de828a86d3133c1718369093112468ce89c0891b25f4310897e89031b644df4467a0e626fa1ccc39913c5115e25a84bb1a8d115630789d888470e6c2ff84cb07d20f942198422886f18bc2b58c28882f0e541b3c543066e0d9a1cac07f06eb122c1ce900e86df2c341b3c54303de01fc16640e5926603944ad895711422afa1b2c6a10d460d940f44309965a257a0c0c451080d0396173891b01ca253c03789530ff606044a68c1112a22f0c1b3418192ae246c4998b4d12a20dbc4aa818112be381c184436f923624cc4ab80e5129e01bc4a984ff0bb90d9e3bd895481cb24cc173895703fa246c47488731162213c4a685f500762d344a884d301da0a845f087451572279c77b878705b60b64072834f05620abc214430985ce1a3c0f2893312b2255c34a885317f630442ea41a392ae24cc34785ef03450bfe307898f064626a40a5883f08ba207a145c4930c5618b430c861b1701025e04b84bb1bc62b143588109050706d4123cfd7034b0d4c80f900310a6183c5fd89bb1c5a250a04bc4bb1bc6025c06e81a4812f12ec6f180970d62069608481a483c31d5c14541a5836a3f5c759860f1286048e3f289ba812f12ec28f84bb0ce6048c04b855108aa173c2198e98812f12ec2f48de30212068c08484bb1bc617a407681a507e6166c08782a509e227344e088dd122a26144a4846706460bfc15087690eda1dac1a8834f15e228343c2852d0ae60dfc3768167012d069608480330b1a334c80f90a70d35068e184895682131abc1b381e10ce617fc0c081a314c6048c08441a38d5e06041b3910903c217fc30080490026069412381a300663a5414189a712820d1c4ab8463054219641868765191e1b4c15d808d091a0dd2141ce950bd21a3c3108283156e183c79842838afa3cb20d1c3f3048e3d4c1f9824703021abc8848f49048e06941b381e10c0217fc2f48013034624dc49e83ab08c642da0d1c24706ce0fcc0d281e10bfe004c3078983135a0a940d14247834a1abc0c083672212078430085ff0bd2004c4d4897f128626ec4ac82a505060dbc30f8246850725fc1d5918b006506964ce836703c2180449d899b0c1e42a44d0880507e6323c82a41098b02129c084845483030d9c0f085ff0d5e0a0c2c08395034a36c40c0439586ce1abc38542838d5e0d9c0f086010bfe004c141899b134e26ec2318ec700b2115a141c36703c218042ff8013050624ec49b893d128624646fc83ab08c62002141c283133a183c49186af072a26841f98059147600cc8978951130e0c346f58b5285070d9c0f085ff0bd2004c20b848112f2247c23186210c1e260c1f98059147600cc4a68437054e0c341414481882e0d9c0f086010bfe004c8c6803307e6203422bc60f1a89105e1b381e10bfe25fc5a6892a87cf18b46cc439580260f3451d89a108c626b20d2c6a71f3e06921b7c6a30d420d9420b436786ce) (ReplayFast.packedGroup 6 0x194c47c84b5094a134c3d680ed0b9106b6047809111ea117427f81ac8a5b01cc27889110a92245435586d50a5a2404034806b009a01b4025804f1ad217bc726881b17ea02544fd849911ea2f1c47c45498a5a2404034806b009a01b4025804f1ad213c448885ef04161a3c3148e4d1022296c09184cb11de38fc47e452d89e2104448844f189e201a4035804d00da012c0278d690bde024c04880950f0a1fc440a86550c3e18a448a86d50212240428185a90aa231d435444f180d201ac026806d0096013c6b485ef08ad129621a886b22fd11c61918fb288831eb43a7844088af1d24220c06900d60134036804b009e35a4205c093011e3f3a1bdc30b1f650c6e462887111810c6630082c4857f055c7b1428183be1b4213ccaf105020a9c52182791de10a0633d8f9d00060a0415f801314fa115c4d1806f098e133c4dc8d0112610afe5508a1906360c640018281057e04244d2867b07ee12d426785cd1a02249218dc31900060a0415f81090cf60a9c53e83f70a0612d44cc846310410afe5508a6d0cf626bc27884c7097613544ca850908810a065788aa106320a9c33f82bb09fa02ec243806f0c1e0a020b2ccdf090d000e5508b5508161dd41a68af902ca0a9c18d827906322bc480d82bb00321ba439c8a2b03aa000c0f34279954209e448682bf122a1b540848dcf12010afe23888f504f22434049809115420c641a68b5506f613f43c08a5b057e02ec29042bf97da23e458182151202193c47e42798cb611c447a806d00d601a4027804b009a2bc45508319054e0bbc13c88fd0cfe13f41ac82bf09160e2c1cd866111e220d43d484350be235a215fc0bb057e077c24185d884f32a8418c8a53120234c423188f908e223d45788aa106320a9c15d80bb04f23972238caa114322bc418c82a7057611c44104385870a20821e0c61911ee2f82132cefd21a2099450e8a22871f112c2aa85a4862b01fc24441a79fae1adc4e589b9071e12940d3898512e6245444f88dd227e271c4d7852d1382467418a854913290c562fb84ff08ba30ac18a8a59182e275c41a855905660ad41e0829b085114b689f89af07160c544ca8367073a1a3218ac4ff0f5d069e252838f12e6272c4dc889f11ba0efc296855b132a069c18a89c10bd6274c8ce8b05105a1e3452c82b3056a0e04789455b873615261b3807f091515162ac87ba8a5b1f04252c38f12e6272c4af8661105e2bc45b1838f0d6e257c7df89cb094a26544b9820b170626bc4e3830d113e23744e084910bd6274c77c882f106a11ac2348af1141a184c2f0801f0d75129610589731396227c46e8661105e20d45788a0d16c627042f584a5138e3be43098d9505d112960e989f1138d0e3e4e386b71a46272c1c785eb13810e3e1488995094a0c545438661105e29b423a87b712be2fe4066838f135e0bbc48a889f11ba1a1478583fd0c26065c15489d6832f1b1c372871f0d860e0c0cb44f18bb619fc4e643dd81ae122218ec92f134203dc3aa83dc8507251c4ae8f6f1389048e0918282850326a4284898e848f33ec4c34223848e048e012828100de10440d181231282166440c831d1285048e2788223024513c64a787e5131912662ff8a96882317fc33b4281820200c43d385ff05fa009480f8033008a2b342cf885317f60a0425f80e90742177c2f785991032364a140c3cd1a2a0a02195c12109a50a2e01980050345091e195846f05160f748e4824687bb01bc4d6432b89ae0cac1ee8411132608c442782e503c1104619583dd004a01cc26b8cc10462213c172860f06a625642dc894287bb04e44c5432b8b3604e4670428b804a0a2c30787a7004a1174039895d054a1d5c6f9428b80e627142848353120e0c8c3d389588447082c080802508f20404111802500e613fc2ab845d165a214c42888590ebe2fec3db86d309d642a44478905119a0d4c15289ff054207e45b78447155620a2111c20b134a117409dc2231361031e39590e4804b031c4ca802514763f5a012c0c7138e00947a041398d6a27ea012c99500e604044e08139027600944a4413b93820404039813b1016082c195413b851604ec1b4c5ff07362a7c095879e8277082c09d8422851727042f789b91a1a261209cc9c1020226e44ca8073126200944a48139132a27040398101004a01141b48422804b009408289851346202c68a8cce827326142fd8c9f02b6206a063c9c70272031c7a0828b004a11bc18a89c10657334c0188e44851727044dc8073130a0cac2f680851a1a252209ccfbd0516273409c83f30c02334a09cc46f062a0fcc06e89a3027224c4208858d19350da60188cd285ff0c2c36542c38f220e4a145c013020227320c0c9b713061d8c497870f03010776307818883930e7c4d6417992ee2ed4491415b807617ec0e2845115ce1eac5fa811d1b72318405d8b90818f04047eb4073a03e0da430f8491021201cc24086ab102e19c41a280c70c42056c0e48d8906ca00cc2a482e102f107260638621133a031c310815b203e124400989a90c3e01cc2408ca50aa20da4355866f021222940e484cb0a8a13fc0c441c9a03e124408480c70c42056c12480131352118c495861f00e612046528551114a35f4203415b818e407c248807306d21204355866f0212229400984c3099e135c24c848c818f407c248861f00e6))))) (q (q (q (ReplayFast.packedGroup 6 0xa446a865f106a28345d0402d8966392a015c39b062900a601588ad005a00a42f78be10e8a28a45d0402b805e230401582d1116100ae01788c1010a236402d88dd012a22f403788c50a12021446c802b1939025604288d9005612d413182a5193a1da419184fd15e2059202dc02f118218048db88a9010a2364014802b00261d8446288c90a06071416888b1104e2d52017c02b005e025446284630162045446e813b0206042425088c916521fc402d86ab11b2140c60285ef117222b48e48bd71151016e04a88c508c600ac017813b020612843ec8c8f0162016c0ad85ef1159056e5dc8263116104ee46a85eb0161048653281eb0a8504560178095118a118c015856709422ca4429848f0c520c6a081c5670aa6009408488c8816302544628463005a00ac0178e3c812b025446a80b11192004c46e802f00561574525849e8163025446a802b005e02c445c822718a222f2058c02d005e17c432e8835141a178a04ac01311ba00b4014802f00de025426386eb0a4a0e2c31480b10bca200c3d58b0f0a3102c62f68b0f1171025600988dd119202c400988dd11921574015802f093d016e04a88d50bd200b401785ff00b623245d887a31452178a02dc09511aa17a4016802b005e042401286290bca200c392805b117a441446284630ace128202dc48f00b5025632d8359118a118c2f48aed1a51024e1578840812304ec4aa408f8b7e24fa03bc79512a901b626289a080d71ed41fa4069936e26b449787b11341013e02580171c1e0102026c04b002e00a4371404b889a243403b88fd00de040c025822711e1012e03b88fd089a243403781030dd60e2c32780bb01260dec47c806900d60134036804b009e35a40478091012a0eac1e387ad0e2e03dc08a410380ee1b54049837b11f216cc480407781260dec47c8091012a118c0e8809306f623e4226890d0212245407b807681271134486812111ca2384172809312021354681409386f623e4226890d11c2024c03788fd035a24542b388f502b62444284806900d60134036804b009e35a409088e5012202545e3886d0fe223c463c8b290c0a135c021810307aa36320d6c8e1012623d40ad8911089a243403788fd0a12048447282e500d201ac026806d0096013c6b4837b11f2024404a81091202102c5e3886d03fd024e0ad891106f623e4034806b009a01b4025804f1ad21134486812111ca02440d68093122a04248e4890110f223c2049c1ad089a243409088e505ca01a4035804d00da012c0278d69089a243404985ed109e23c20d6c44d121a23f43f588e90daa133c0ad8911064602441a981ad188618da0d6c15b12220c8c7d98af31911056e226890d02b606b41bd88f900d201ac026806d0096013c6b4844d121a048447281bb122a04243558901160223c43668434837706ec47081ad089a24341bd88f900d201ac026806d0096013c6b4812111ca19b42b388f109962a4407b855f11d106ee0d6844d121a048447282e5099e06ec48a80930bd219d20ddc44d121a06b4267812111ca1aac73b409386f623e4034806b009a01b4025804f1ad2024c04a81ba83a324042058406835b113448681ad11d2074417e890083a323d41bd88f903a21134486806f11fa13fc3d841d1889a243403788fd11ea0dec47c806900d60134036804b009e35a4090809108e2240427f817f0b2a15240e841ad889a243403788fd11ea01a4035804d00da012c0278d6906f623e409088e5012a06b406588e108e20b94480840b178e05fc0ffc7f111e22ca47218086835b1134486806f11fa0dec1e688f511f202540d68471120213fc0ff8bc688e31134486806f11fa23d41bd88f900d201ac026806d0096013c6b4812102121ac448a81d106a60eda0d6c44d121a01bc47e837b11f201a4035804d00da012c0278d69011e02440d6811d12021c340848a5b0de624521bdc44d121a04844728091094a0b8417288e911c211c4488810511ea01bc06588fd0a4206b41bd88ec88e30484472844d121a129417088e9054a0b94470832308e21e143c1875f15420aec5a980bb11ea44dc5f644a5889a243409088e5094a180454f44a5894a2404226890d0242239447a806f11fa13fc89587f10fde021463c8aa11222017c0a58b5501760c2c3f088e8894b1134486812111ca12ec681445786ce122c1ce8881059911364828093012a17ac4e98835189a19543108908888307b416344359202154c69e440b8aa6157436a412182422434034806b009a01b4025804f1ad217cc32e8835157201a4035804d00da012c0278d69024224342f9840a824301a4035804d00da012c0278d690bde048447a806f11fa10d448a8109120213fc89584570fe110d62788911024201bc47e806900d60134036804b009e35a42f786291c9a204452d89e30d2623b42ab837b87e62402090c4f11222048451d8900824313c4488812102b7040447e41218a5a23c4034806b009a01b4025804f1ad213c4488820b0242043447085dd02b613f43c4837b0d15048647484a50a5a23c4034806b009a01b4025804f1ad217bc09088f9089a45fa090c4cf0a5a23c4034806b009a01b4025804f1ad213c448885ef011e0254220843507960e2c1d0879f0956048433987e50a931aac48a44a58a5a23c4034806b009a01b4025804f1ad217bc047809111c2) (q (ReplayFast.packedGroup 6 0x2ce4c181090c021f5c54f82e1096a2cc4387892f0fe21fcc3888c9717f631344e2858900e6184412c80b3130604243eb801311360e2c1e2860b137e0e942f2815c8303004c01a89a108c604240c04589930617b44df404184160efc08489b7002600d41fb899308ba2d040658d910aaa15642ba87cd00821b4c36b864d063515a606280cd0b3115764d88493133513ce49f893b092715742a98025002600d223ccf9508f200942ae8f0e88f33e5400980350aa63c3a220cd81089910be1f38bc488271a0c4d641b183622fb21edc4b5165e22542a5429f8bfe2b5c0f683db0eed04b617081ed15221ddc0968046806b00d408680250d56072214cc10909250a4e1a98134821b04344d38629127a17bc14f410d85260a644a98b9b0532254c548810d0d1e00d426a86b485330a644c48601021a26b42098de3236e13544cb861d1349104e14c810d135a221c21783ea85330a4c5d48047021a26b414c877712a50a664928353110e0a942b48997096a391c2794293821a26b444391c90526254c1f580bb053210ba149d1c9124a180408689ad0d1e0b846cd8bc3181e11044d283f71a2a0c2c0e28c1e821b00d435889a5021a00c43fb8293132e2c0c4298bfb0826180417081ed08f2426c22044799352265c4bc8df9134d104e01a810d00621fdc35889a50526265c58188590da600cc49e8f19124a1e9c4bc80730b090a4e0868031006600d4358868f010a24f4149897900e616144d24293810a048c0cfc3671c6904364a9810d010a11e20a2c085079e048a086c9a712a6104c314868f006a1ac468a8997134a16cc605892510a647245d48b29079a16ba01ac145004a0d4c01a89a7021a067c3148085192a1a542c48fb512a504360a28025135a269c01a892506a618a434a885317f638b449e8c9514d2254a01ac9a71bce25e4847893d028a00941a988870bea07f40cf89ad026a254c60d810d0069067e49e862b0fca00cc01881a2828b269c3168109134a067c49281c5028a1a8435282930c86269c1a28073132e02dc2c48583127a32544a98c7f1cc626b414889888b073c642f7859d0f01067e4d38109134a423c6f3893d1b7e160c4bc41458aa2269c08489a500e618b42218345028a24f42f7859d1a1a1e044bc8f19033d05163168997135204244d2865b0c02423c64a866f124a16244a9814518de229c4c4462d80e626a408489a5093225e42f68d0d127a021430789ac8c570ab41ad8714870f195c5148b25070d10ce48f89771a0225ea0d8c1b109a5027604e892e87cb01543cb426b902a20445fd8a5b04d50ef61cd83e507d210cc1de415d999a0572305cbed01763f7c269458380e63432208c58321510f3e082841108460da402241b38212065435583cf1cca06ca1fcc1c3037a0fe2303c603024117ee30181211ab916462c88ed08bcb019431f45e385ce2a7a2edc68b04da150a0b2c16512a10f3e1e780111fea1a921b4c3690845175629c868a8b9f038473545cd92521d644d345c983d62992112c39b082a0894532415d873a019c04f815d0b3116fe0f6860314c916e6262837d06920dfa2dbc1bd098906de0398e2280f706dc03d8f22893b26d44cf8f7d0aa6004c4d54425838606f431981fe870f45e424e406b8f6e2a841fb860f0cfe13b4275861b0c32058c1c3842500aa01aa043c0251a2a2cb4429876b16520f3463c841d093603b40438d3b20a116be4d38b5912f1021e0438122883b34540128999132e266c4c389511b2213fc1a98b730fca248c20e80ed1276021e172808688db11b44cd45a98642042a2ceca29180d16661d881fe876f0c6c0ff40358c520edc01a893a876f0edc31481fd0ffe3c04605885317f638b22cac3f300650ede49e8937076e24e21e0c88313420fac4a840939336269c3bf8928805300a4049404b80960f020cbc0290096065a2c5c029009644f20b4c04b005205a22c3c02900961bda0b8c029009605c21f3c02900960f9a2b9c04b005220a209ac029009604d2279c029009613ca1b9c04b06e50d2601483488adf012c3ce456d809600a469f44298052012c214456b809600a432042078052012c10343eb8052012c1f54569809600a43b8405d8052012c02e4239809608e2092c029009604921d1c029074509ee014804b04f5030e025802901850fe6014804b07f1156e0148b988a93012c61c452d8052012c74745218052012c36f451980961e92006c029001900fe025803e89e300a4025909e899f00a40258866898b00a40258864894b00a40258d4284eb012c01482748943012c717413f809600a409f449f80963bfa24ac04b0ef911c602580290fa511360258e10886b00a46ca42178052012c10b442d805228b2205c0290096349a1fac0290d890f5601486be878f00a436143b180521af21bdc029009627721acc02900961bc218dc04b00521bb218ac02900961b2214ec02900961b9a131c04b0d8d015602580548477012c372421d80961b020ffc04b0dc107e6025829c83a300a4025823a8377012c50941ad809627820b2c5b31235056e02580291106254449d821d134104ee1d584950cc5045629b8e5c82070ab44b740b194b6279c59683b0812b012c01482ad13c62cb41ad8d5906c610b469380ad104100be0fc8205128100a6466802911aa17ac017405b97c22ae441a8860805f) (ReplayFast.packedGroup 6 0xfac05d848681430424012804910fe01bc4c680a121ba0a4a050c109004a1804314804910fe0adc33d8353099e1a541e691b70671015e05082d680930124084809d00ae04b40d28024813b01240848025013a00d42848dde813b11bc037405788de043402484d1021211bc02b850920160124084802508de1344091805723923acc1a9883f14b621143af86950c52322c494405d854a3b3a02bcad70245012602e8f9500ae05740648013006a117428980730c1e25fc6be89bb05a201244a181fd0dba177440a892b18f2130c09b405d82ba015c25f8ad71f2a144c02e867f10961b4c3d38454803b007400c847a80bb03240ae805700ba1544189803306163b8c25f8ad70f4e17fc02280e9077200447568df480bb3e5404e80c9002600d422e851317ae1fc43f787f917ea31e455087b70da62ac423b805d08e902767c0815d00ae0b8c261809d05a21e9c31e804900c60354737409d80663e540648013006a1174289809d180a16942278119108a20fc63c8779156211d42758d97070602ca08cc0330192004c75f8034813b428c3f74057823e3e540ae847900ae00cc15b818080d725f449b8ff112fd015e02b867b02ba032423c8013006a3e54289846f00d6266c4be85cd180a046417187f106160b2405d827280d7015c08f8dbf08de19ec0648479002600d422e8f950a2606d408c8c0502fe0c943f887ef11062fec139806b03b602720dac057023e36fc0ae80c908f2004c01a845d1f2a144c4bb887b126e18c415082e30c7a0ff430d845d0a262c9c3a387d10fde20ac4f986db0475047e02b812d02b9015e0ae80c908f2004c01a845d1f2a144c03987a70bfe06d4558847708ea02ec1c580570eee072c59487f1023d072e237845d0a2619ec0e587f10fde2fec0358651018d015e02280571dd9072e2d2857b088a2efc6c641b588f23e542898a6d0fde169c30782488303144c8c7876b18d241520b1c66b1231057675982a50192004c01a845d1f2a144c706411f83ba15ea08cc5130d9e052a064c46f01920436037803481933e54289802501922144550855708ba1edc27583ff0cfe097c276816310ae2fd4086801d070601543cb8c0507250436064885318f23e5422e8f8c819303247ca40dd8e360dea064ce3f004902fe2ab825b123502ce1c987970c36015204ec45d14da2a843db88a308ea19fc307838d02da08ec0ff83c7067e1a7a04bc34709fe318421c87ed0616296c71f82110049017606480bf09fe071422e8abb120610240cb82af0e4500ee02080970166017451d803b05fa253201dc09d05fa246c4a7887302120094019834d08421fec3ee80dd097602144ac85e91266255c01d85d10682214c1d083a5075212ac076810c80bb02cc0208097021200942108033061a0a9c1a6809d0b3604640ae83cd00e6278c17d885310a221643af876b0eea1b4c8498b5305e60de448f892b124608f408f805c82bb04240128033010a001208cc109004a3fbc21e40b387e6010204ec6b109aa042473b9109004a2c8c145409780821ac426886790c0a025c8848109004a068c0848025000a165204bc0410d62134433986790c0a0bf4173406d8a9e3562034c4cb1979010602089bf0eae2714034806d1626260c0208e55139901b6034898300da025c4db8041139a26fc03783f70c1235da04bc069012e011c020806d132626fc037803508ba02743bb87bd1122257204ec06d13260104037803508ba01a44c189bf08ce025c4978947007602cc15b81cb0f7a251c15089830bda226c42988550e922fec626809d03ee195412e84051d6e08ea086c7110e92046408d8be1017e06e40fc40b380d2025c4978983128e00ec020846700da264c4e6895d0196043407681190e1a296c05983a1155a3a62059c06d132601a404b892f12ba032c4a3898300760434076811901661c4a086c4bb0082119c4e684a9095615441d091010167251c0348983137e17b40208467194101b625a8069130601044e6806d136e1ad433785e90c0226fc23389470dba09ac4e2406d808201b430081b480db01a404b8069130601044e689c5137e06c43ab85ed0b6209a41a04069808201a424c84bf0d6a01b41cd84891e964104511406d80de17fc0348c0f0082048c170895d054a27344c984bf0eae043422e8eaa80d3010403491c90f4e0782034c9a1125e03dc02089cd0b761344233831d0462089c4ae806d0abd01060098109006a26dc05980410ec62684231815d00d247245ef892e80d3004c08480b3008205740c080690f4e0a0c095c2f909ae0e6c1de812b0911057627e8e3507ed01060c080b30212004c60784bf00820e6c58783db09120f74112807f05cd010605984bf0212057458a82d1125e1c3c020895c82bb02cc0ae87a70507004c01a899308ba0a0c4df415d8166251c15089bf03fa17bc084801307ee060425f89b7125e1c3c022815d01d20e841dc82ff0aa2169c3f88bfb22190bfe4df80b30bde04244db8df51d5a443400888051dc61b4c17f41818bfe02ca0aec0330e7e0d1c3a540b3937e01cc4c185ed021226dc0598d0d128d02ce300815d236e24bc05989930212004c1fb89b7006a0b444ae8d9114da1fbc144415d802600d4059899308ba260c08489b707ee1d8c54d902e816702cc3008b31030102ce0848601166202cc14484fd0361))) (q (ReplayFast.packedGroup 6 0x12248aa805d0ba6178a02ec4b5020a010434e805d1d6501ee06c9155208200b402384b5090e122414582bf0ba61384132807b01320a3c14285d7045e0b9a06cc2bf096a288c25580b9087e01fc06c80d7077627ec427839b0bfe0f3c7a580e9072e092401540e9961e1794074854a857f02d4837802d09a5062628184790c1e06244ce423388f230f44cc41bb8b4a08cc2d340bf80de01240208031007601cc1a9869510ae2fd401a845d09fe155c5eb80bf078646dc48d40ff8c1e0102068c94f1ac616a402b8b5f01a23b6c07f4107820e0d4431b40bf80de0f3401a885717ea0f0c4aa80bf180a47244a64087806a00940438bdb2079021e68a83cd004a021c596885318f21c443b58b29061e3f2420e8e87093637fc0dd42af929a1b74499428b896a1d02141c187068509f649d86dd12ed09ce0248cc0846f24e411b898a84df13fc6bb86290eaa25da006c3af001909ae26282710f0a1e1c56e8c4d0cc2357412b82910d562604137826a84e313141bf864d063e0eda137c2910d5617b44de426b8caa26f431089c284af00cc4b7424d868e0a5c6748bea844f00944e5422587e20fb42cc421b854217ac6d7837f031e070c216842e83930ea41fc85ac821718640b440a583921bec02b80cf02da042a02bc0a500ad0726382831b19e609f416d40ef97f23264230840a806b00d40e440ad80fe175c85a40a9899a392a051d155168500d60568953006a26ac05189a5110e086c4b380ef061622041fe8661055a0d1c417882d10721dd44f386d3011a0bcc17a837906ee0934054842481df00d44d580ef124a04bc49e85f90cca20b44f380ef124a04bc49e9083134d03be05189a5110e071412b893d03da0b3405d89a9068e089441a882d106e20e450689e715ce1b4c643808d023a03cc326837d03e603bc01c8295044e08bc30189a712f2080c2148c2484af028c4d2803513560d1c56d421b815a254c01a83311356198441a8ab904ae2494097893d054217e410d833101aa0b3210dc1df043607f44d34257806a26ac05180ad12a60cc41b78989134a198441c86d305de19ec443810f038a09bc135825706fa0d1418180e703423124164426f814626940e2810f006a26ac33088390da60de43658345127a0c0c0f68d2c84d709ac28a8511092909ae33088390da60714326883717ea2b9c4178a6d0b5a3184225844f092a05b423e8c9901e60e14161837a84bb071456d86cb06160d2467540718d160c2c03840ad934e00d44d580a3134a221c4d485eb13a618843098611106a20b46268a0d13ce30941528d37071236048548ccd02ee02b40538b7304860d44190836d085a19520bbc3b10e6607fc0f3832102ed083615583c682fb18440ff41178ab61cca029c65f10721b4c4178af100a60c8455580cd175e195c15482ab02fa2fe41c6816b07620dfc39982a103cd03ce0dc80f3022d028e01a89ab0cc2028c4168a5b041a09744d7420d873e08344d640a38392028c3568353135d028e1cf89ad04d609bc29f8333066e028a137c39f082509ae1cf8685135905261a3830d054a20bc4168af10eea279c5558b95190e0aec00f82f5018a064c0a488210e3a117c1e342698962038a12ecddd1351096e29b82498c061722106c6ad00b22c8c051c9530146259a09ac323026a0a941064227806a26ac2f589a683170a941b0412b83da04aa0b3c35106f5012e0fe804a81470d1c186822510721b4c1bc82a7105e2bc415d81671b4a111c5b1877505e62fac0ea818b0146371a112c0351a5d08864e08013134d087e07e82d7033a2f52108c661105a09c428d83b6825b168413780491d2a42040968fa70cc220bc55082790296254a0fbc049008107c62a88d151dfa2cfa0f1c07f08ad0786313837a816f02dc0d9402b909e132c01582e6833f19ec01d819f0845077606b848683b7022c4c841cb840a0d3c16a41b590721b4c41689e706a2041c1bc41a58c920f9c0c7c377031e0dfa0c0c61b0bc2057611d81d31b81056e6e0823a802f005c00d8220826f071c1bf412d925a25bc4c889ab14e2256a095c0d50595047e08c89bd13620d4c330882d14b62a3c4d3882f15421f044df903f157504664d887a713aa01bc4be898d07a2269a086c1091362004c4d3888f021a2634412804909fe26fc3558073023224a48478793128236fc4be82a10dba1ee440a881b133631e43a4875f17ea306c23b84750a8a0e3c4ab80c5019a0e441c684710ada0dec017821a823301240098109137e1aac03989a7136213fc08c8499010a25f44a087b318c1046608489b1038a004c02489bf0d56269c27f855d0886169c5a083450ff2255c3698c951e322502086c1091362043449484530d560a444fd807312fa087c63087f10fe61dac62686dd12820214236410d821a2ea44a089d512ae04244d887930d560a446df896b00e60c3451e81e2821b27544ab8ba9128204244d88013134e26fc2818b55108e3134086897d00e61b72086c10913aa2ea42ff8369025503a611281f114c9028624580bb0875008e41b8bf5105a296c011405d8212009419180a100ba2ea4307835312562884801405d81420424012800500660174064c525057e1baa02ec109004a028419184c7056e19ec01a80c909fa2d545a78aa10ace01740ad40c9804a0c8c15283530166006c8c8886e8167) (q (ReplayFast.packedGroup 6 0x126402e4085810a000c09c8122813b000c23c8087804a00ac2c68cb9010d026e4c68d1f051902660e185b68127018401a8557000600ac019869310ae2fd404784ff1946165a047c9750b0a24e2042c013006a008602080610a0600ac019816300422aea030c093010a018408782e7005600cc0018473010a24fc15080610cb602641138013006a26c40d485ef10761da43b6876b06160c4c5368ab90f0a0104047837d0d56044c78f8687131613f47514099805600cc1568003010a26c477a836a8127000c042893f005600cc04989b11fe226ca049c00313620184042893f111600ac01982a10bde024c012834d1b5a278c429885510b22fec62686d30bbe178432a837706fa07ec20f840506e606e41bd4093800626c4042893f005600cc009803508c611744cc898b153a1aac62e8040810b024c0308003005600cc32d80850c0201040248313131612d45358473225a255413c87690f0637b414b822700260a64422875f057604445ca409380062664030810f005611cc2fe876b10a6024c7d4802481270184087802b000626642fe876f0e4a004c01a823300ba0102030c00301322664049892700c247244bd802b006626c402e85ed075600941a683411365026603080850125018604980990136018400980908137024c001892700c21aac60d805c80c3000c04c8927012601844bd89b1127e00ac01980250c52278c29d88528133000c49389d5000624fc049802b0066196c4aa89b11502089c355805d091e27ec01840938006010404c80930f0624fc0158c1d006502660018927008201245d4898a8127000c4938049131600ac019827913aa2552048c6ab0103000c01586fc80f7196c03d810d044d01ee4a0802b00660d1c1508003136201ec6d3825112ae0464494407b805600cc156878109b2296c0378e3f006900ee0248003005600cc4c5893900de1f8c8454003807601240848025005600cc03d834d0122000c4a7803b00920424012806f131a00d454884bb09a2261c04089748007024401d804900f621fc00185c51241000e01d802b0066042401280030f061da46ac83eb02220a5a048c03b009201ec49c807b007601240158033062620ec4c64087805600cc15688991ab2372c82a40818756020203dc07b010e024401d802b0066042401284c71d2a16345d480931bda000c7594093807600ac840867b02120094019888312a2248c1e0800309e2044457a4091898e2a42043c07b098e2a4403d8109004a00ec01580331752163474a8087006a085442988510ed6000c501891a810f131c0158e5309061baa03dc03b021200940158033000a3acc03d808713aa0424012802b0066246483e876b10a61f6a043c9d5091e00ac019803b06260424012834d055a084c3c2876b113101ee01d82f7005600cc0848025055a00ec1898213107613644cd4031806201ec043893712fe041407f408780e604240158033055a021c3558105153a250c49f886f1b7e0d1c04883671266134c07687bf05ae14c41d4876d189a0fe2048c4b5090e0cac0d840878212004c01a80411f2a0104281804105ee00ac019834700820b447598c9309a501ee4ce80ff00bb00ac35580b6806304240158031008201740ca8f9f03650176039820b1b7e07f40158033055a17844028c8f05b203b4269403180563174019402b8062196c015822700ba0dc40208f0f0cb600ac1138013006a118c084803106e2010402e8f950312196c0158227002600d401883710082140c4ea90531d6500c632d802b044e043403d8049008200c402e8013021206541a281b308361aac03983cd006a05ec04380990bfe1e4c2d1408780920104018805d09e624ec499886f054a20842b7407b8cb600ac113810d021201744c7807b00620654355894f068a05ec1528411127101ee07f898e80570174347802b008200ec08080311a2a01ec043807b00560104018803b0d1e0174152894f12aa3e8c0d185ff017d01ee02e802b00760d4c0208fa910b21b4c4298bfb0ed604043478d1500e6196c03d82a516e60864048899b1332031c0e585a91752248c5af8ebb038a0c2c18f842d17263c9a048c02b008200ec03d805d02021a3c68a803508c60f0a03dc0310d1e01747d181a31c6a17fc090402b86a6400c429885110b21d7c3b58b2915421b4c049802b1d660a945aa832316ca28545218c41088e04d427e8a210406133c0f380b3022e3872015c3532006214c594809313aa01ec6cd802a80f70d4c80188531652024c4ea8bfb00ba011c3bb80731b7e0244872847900f5024e02483530d1e0174037887f079a091c267894f20a2309c037805d0f4e05d2048c0c9098e2fec02e89d5152208c40498c070fd101ee594876b06a6147404d865712322804494405d80ba01ec139803a80f7088c074809d00ba01bc01a8073046e00c407282a51b7e01ec22e809120be13fc6d0423780820fdc02482371319088e02e818681d301740748187810a0362074cc11013a0174173803101b309cc020409d813a130c8aa851e813b01742618de30f4e0184020809d198102662f7809908ba01ee03d898a8133024404c82af0dba0a94549897e813317bc684407b931a24e4686897480c31e4c111405d857e12d406c9041090e0174030818721e9017606c90410516019c87d80d920820a2c033807b096a) (ReplayFast.packedGroup 6 0x254403b8651075a0e844a783e3099a11145b3891a81cb03fc022859b0cca20e4369883717ea20b4592883515720efc4ab8873010e24cc15080e512a201dc328820f146a0ebc0c084cd1236071456d8b7d01ea2bdc0e080f10b5634d41a481f90a062a9424a418192a2118c2cd8077008a199441b8bf5105a2c944a7807b09fe1cf45e38b0513e610040878e251ae9039626080e480c7021c07f804502fe255c031865f01fe255c41a8c4d141a060422283e1030f0e846128958830324cc02288a11789018e022859b010e180c71d83e9088a1054587894f13a613fc1d6883712a22fd42d680631c0505fe022838b0736253c22e84ff1609018e30180450b3638ec1f48063082a2c3c4a791550e7a02ec568417b854e2d42028c5f700a105e627183fa806b13e401a417589ea00d20b2c4f70069055e0ab803482a7054c01a415582aa00d20b1c52f006905662998034828b15fc01a41398af200d209ac52b006904b629480348257149c01a401b8036060201fc019032d005e00b803e820f142434f4053820e3f4a028c05100a5048e12a803a82430d9c1ba411f803215a208cc01b0ad9045e16f812a82270a1c047410d85e2023a084cb390109041e7ac808e820b216c0424103962e0212080c9cf009103fe4e8804481fb023c01d81f500c1000e00181da81d7000c24e40e98006069a06dc0030205036600180da81a3000c15140c980060562063c0031f5502fe00190ec816f000c7e840b380063e72058c00313d102ae001822a813b000c7cc409b80063dea04bc00305d9024e00186b28123000c4a2408f800626d2042c003112d020600186b680f7000c26e406f8006270a036c00305d501ae00189c880d3000c35c40618006260202ec003133d01260018990808b000c4ad4041800624b201dc003137900ce68d84630156384c391872f09d900c64d889bf0a06448a015c1c520e90096001831680430f4c2ec4013899a0ef2006c33106dd000e02280210cb60174113803b0006043c172806b008201244c380690062266a001c03b00c20034010802b0066000c32d805d044e004c01a8025061a0d1c02289231cfe2d7c0e287830f12093413c8bf500821aac580897709ca05e201dc02b0076196c02e8227002600d4231800d19a900ee32d805d044e00ac030802500660c340098035108a294c01d804080d70084491800d002601143558c63010101760358b2d00ba214a035c02101090176012800d00563a543b58e8703e61d7c02e8033061a0d1c022802100062cb426f885900d61b4c2bb405d80c200940158033061a0d1c022820b001a3a5432d8493166a01b4429885110b2086407e80fb18021dd413c86d3002a0bcc02081d9020200d42318b2900b901ae300802b00660b94140822c804b0034010800300ee00ac0198347008a01840358025061205944298ba923922ca44a7864512ad01ae006802112a201140158e9500c2004c2918ba9211e253c35581f6808b0114035405d8a92081a022c00d004200ac009803500c200ec0208e8d0cce140c231905280770174010c00d000600ac019803b0042000201dc045030d0086022802100de003401d809080430114010800d000601bc03d8e0101d50116010848f0006023c0188319005600cc0478021091e00c4022408f805600cc1a384b500f6378c04740218932003404d80970126004c01a80030d560da4010409181220102049c09b012e004c01a8093005600cc1a3800d00c20124281894f045224e204dc02b0066025c00980350d1e123c0068e9500c220f402080492102140c529884510961d7c3b586d301360d1c4a782bb020e034204dc0610056025c347883d001a01048408013006a294c42586d3108a1dac3af8605097e3a540198b311d0a28ac15d81df068e28545ca8d0f017607cc076829509121fd45184097801a000c01580330002025c00186050589025e015858d0006003401980011c6e01bc0a2812c812701040068090811f00344ab8003005600cc7cd878304f20104082807a80e70eac231884c80d700ac019804580060004006c04505c60be4039804500c2000c0158033012601bc01a800d09fe0fdc4c689750bda01ac0e68c1b0d560094300808e80d725d41e689871a3e31ca006c09300de00d4039804500c2000c01580330cb601ac0e68ac101360f3402480410d56009468a8693023e0d34348826f1aee214c428844f043225dc63c88210b1e2f2c15982b5001901ae04980d90c02024c037802b0066025c411806a812f024c0378035008a018404e809718361aac39d8024813b0114001810d0232009204bc09300de0f34001809b00c2180401a802b02fe24ec15e899c81272754022408580c2000c23c8d1702020102022c085008a2e6a043c01300690216042804100920184015803300e6338404380250126025c2c682ad13fe13640fe89131231025e0428087013a0102049c087004a000c015807b20d63c6a043c10d010a0104024804519c201040308013006a140c001802b006600c42478493039e10ca042c04500c236fc042805d091e01ec018802b00660ab403983471422040401a802b006624e448c8097126d02160158033055a040401a804500e6018400180250b1a155c4ff80930b3e021c05881fd03621fb448c893709fa3182022c29f008a02140cf81230d56)))) (q (q (ReplayFast.packedGroup 6 0x1641138ddd10a621443ba8003019204b409c868b1b920592004c00100de00940358ab70a72089c0638ddd10a61dac0048485073a403c012806b000214e40378ab7044e031c6ee88530ebe1dac0048485073a216436988510eea18443098045159636a405d868b008a02141858f0b06f20ddc05b82c10542057c0ae40098a7212c4264805d00822e5c4858257161a0112000c06f001a089c043803b004a01ac309862100120004030839b001613341ee400b811e010400584fd0a82181c3d8809100ba160c0168345068e095c1b38ced09f5002e04781c5010a1a2c6ae830b00ba03ac23187b1080e1f3c2828351069e10b2000c00900760034113808f00020094035806f0c2618440058815103a1b4c5fd85ed0c4202146038d8100c602440c0804700da01141bf8b6f064209c2023c03b0bda00040068227004a01ac03786130c220024005881517f602140478d8100c60604043881b17ea11442d5855900f5002e1df806f00761884043808f0dba03f4048800b008e013425b83dc809b01b4022808f08a200ec2f6808700de021402081c5009a3094401880517ea1b4c2d685ab052e13f428285590aaa09aa026c29500da023c02081c5008a0efc01d8087010a0e841d4807704ae01cc0f585430d16122c785833506ba0f2402640738156452410485db01120134785406d83da078a023c08f0c421b74048838b00e60e840518047082e0112023c3bf008e0a5415b806d0ba6175c11a4077861a0d1c298824d0872064c03b4073811e11442f68b751849002e1df8072801301bc01d800d044e021c000808f0012018402484510bda13fc22e8621010a000c73487ef10260722004c3bf001a089c000808700de00ec3098611015e123c047804900061ff422e872110121c8c397878d0f8613fc31080851b3e11dc04d85590aaa032c004800b07e20e04277860d0bce058413b821681970e2c04283930f1e1e5c3cc80550766033461280d90089026e22e84eb07b20fc404d40af811e012427f845d0076021402e80eb0192367c75387df0f1a01cc1ec87c3077e11dc04dc39302c20f92039c0eb00c201cc02e409785920b340f68096809b11640bc8418801b0034000809b015e02cc3478081009902be000800d013606dc024806f04ae1a3c0478085015e278c42988511baa1dd4007817d01960c2c040868481970d6c56f82f3047a094c11f8611078e109409f856108963c9a057c06b0a26034204dc06f00760654024404d8d061a140ac8f0a801b0034020802500d61a3c037804d01020a42026c04d008a023c0428257061a019427e854302c6092c2ab861102e10196347809a809b0384090400d804a01ac347800d008a020478f400d80de0094035808f038a1a3c040829104ae0d341868bad0075000603780010196062412b800d0c1e01aa01fc30b06461a2c0354001829a01040bf806500de01240b980450002089c04780af00d60aac32b809b0c26184427e804d007d05ce0248065044e01bc012808100d6184c308817282ff0094035817f0196012403580650cae01bc0f6803b01b6089c58681a109fa02ec063847713ea1742032c14d01b60a94022819703da0094035800d161a0cc454381a1030a151c073806521e9065e152804501b6053404b80b3001a0cc416482c701ce01d20bfc0db001a032a0bec4fd013505ce543817f04ad00fe0358657054e0aa41558257044e023c040809b1bba1a1442988511e1631e43db803f02b10536012806f00d60534065403fa15611dc01f8474829b036c198812f0122035415081a103be175c01d80d906790376309817c81970a940224075860e22ec03a404d86ae0d545a0804d0aae158406e814c809b032c0e2835706aa2d045ad85750ac21f34026832102e50656047855708ba355a0c4c2ef01b5061e28a870882ff0a9c0228657011e021434288810d0613f40ac85571c7e05fc4284181838606f41db4171869a06043f788510d3218e431d817083030a9c3ba87b705e62fac0e8823f08d212920bfc7b702fe0fc4275417f8f6e20841ec82b3094904762848cc080ef140403b40f58c2618440e183f9043a078203cc5f70cca20dc5fa8aef037a305c27e84510676021c6c388390da620b45928835189a1a3c32883a70a4215ac13f807881e30ed406787030f4103962a9823881330ecc3cd87a107aa080418a4015802a3d92031c63514a100e67b8803912ae255404386ad1646011455b894f08ba066a01cc04501fe255c4398087007225343328835106e31343d48bf51142016e2288bc50caa0a6c03183a900b615641ac86db00f602640e28409224901ee2d688fb00ef1414262406388a2195414d8259178a0f2c1e284090e6a2bbc2d685590aaa1414026405b88a216ac6c380988073018c07f804500f601dc499803912ae07f402d40778072021c0bf80450086180c48d81c50cca20b441b8b2515ce2fd408d811d01da02ec03b802d129e13fc5458af680ef166c4a880770ca245b42d5407b80c600e404380ff008a166c1eb80e50cca010c41b891b15ce2fd40e2811b023a03b405d80f112a201ec59b84fd18f503c602280870966253c27f8af70aa212ba031c08701fe01140bf895700c6199441a8837141a2fd4072860301e21304259891b129e071427f85ad088a061c1f140f1906e2fd44168b250b36) (q (ReplayFast.packedGroup 6 0x62c0d58465003e0aea01accd11909007e1bd80c507a9001e000800506021974003882f132a005e5368014800f1974012882d14b620bc5368005000e0056586853f001607bc0cc4007931e1e2c4c340058002001400a8017082e00e40098007005a02ec74a9113061a0aec1218af10bd61e0c3984007882e001c00280870072005c00a803500260e6c330882f106a20dc41c8af1189a28345fa86d3148a00ec153830d16c60aec05d8489099a27645ed80730bd627c469b8613003e11ac03c403b92d625b44b2803f0c4217ac02382a905563b640064035a25a25a44d8830d021a090c69b80bb08c600b44cc4015802e105c0028039010e001c23780150602197c4178835106e2bc462687a917ea291401a834700e100d6180896b12c225b4310805a802b00e4043888b225a25a44bd89b1022626cc186865f105e20d4416883910422bc43ba8bdb141a279c369846b16c601ec031801506f60f540e98132802f0104002803b00260efc14882ef082e00e4043803509fa150c340824b00ba198441a8a0d0102005c4ce80338e563dcc87240178cc220dc5fa85530b4a113c2f5882d164a19441d78a351c4e011c41a8a0d002e00cc4378518810325044cd801790c220dc5fa882d164a20d455c882f0f6e0a842fc8553041e011c59b8a830b4a2f94695844f0e32005a01ac39b082e001401a8038808300ec00980071362229455f893e8077105c00280810072021c020887b12fa25fc2f589d3091a20d44168837141a2c945738bf50076184c27e808512ee30941d080870112028c0dd4089984a0e8443d85510ab2129c25784b701da247c0e28b7f023616b4227842d1ece013a042c553008e28d476c8e270b4a00cc2278518808301042f88afc8083105c003800500720204330803b0a86092c27e8835189a20b4592883717ea01044f387a9010e0214044810300b6305c30f86210aa21aa42518345096e38a45b940898cc220dc5fa8835189a021c44789bb08a2305c1c785ad0ab203d2042c88313362674308816900b50106043868915fa021c2a98689041e194444780408103001c20b8005136200e44bd85f70cbe20d450689b3209e184c3088c25074a014c445820b013e080c0bb406b8552083201dc68b1e160e7401a4005882e001c074808100760a44009901f00d600144b585eb185204c4341406b92ae252c1a68a5e8077001c0748081052202141a6803b00d62cec4bd403b949a00ea042c96912da258431185f7198e058c341407b828642b203cc3d50762086c1744071861a0a9c578877517b620845b182bb17d60bcc23584e90282139c0ea8be507ea1c0489c40618b4e16941c7844f030101361528038808f070c2828b3680832bbc03c83a7031a03d201ac2a500e1001e29c8ab5000e132429c81dc800f1d0c0008007082e00d46dd84b10baa060c1ae851e806b105c330882d14b6279c030895f134601342e04007882e0224330882f0eea20b429c85d50616001c2c68683006a04f4020858d14b6279c03d8ddd010900d60b280351e95001e29c8f0b008e001a044c5391b7604e46768164810b256449589c701ee1d9a024c37706f206e4024407b926225cc5cb89a280ef083c07680b9027a2a0a039c9b112d6250412e892880db1944612899c806b00d46da8164807700ec074406b873225a2032c665105a296c030ce711e1101762c881510a2e07a4169404d844e2614615882d164a271c231834f00ba013431283ef0aca0e9c22486f480bb0674473404d88c6089c615882f0bee227c1bd831b054a06ac5ed83d501ba0c840608242809306fc2624047808e33b401a8165081e3d2a023c487091616d42078174808b0d3c0b34043964a279c0724041a25e0bd44b2403b951e058c032403781c6037c08a40138076181c63d868b0616180c1cd85d903be0e5405d80370e86004c5d7803901fe255c4ac895f12a2436c4aa40138076181c1ca803700261d0c301839b00de0114020805d011e03ac050875b14b62c945e0822718b6021a01dc037002616fc01d8043080631ec676800101d2407c330882d14b62cb42a88f8902ca183c438899c8087096c01b85bf007602cc1cd8661049203a44168a5b03e22cb201dc087006e00e401d8d070086118c2e140438002452c01c40138c06010c009403f84ae25942318d368077021c03589a1137e118c8a54037896600b482084a90aa217ec03f839b1ab613f401b901f0d262144550900b00d629744df40378bf600b4301807f016a02ec1cd8d5b000209242ec85370506077c074803921ea3a5453f400d87620372005c4fd1d4604b2004c15702c9000e095813500cd00060018045054a002c04380c700de089c00480490002021401b806b025a00fc0db8ddd0c2618444ff88530ebe3754555800c806f011415280850c2e185405f827505260fac3af8dd5003e033429640038016000c00080b3004b04b4586400b80060024024800100de1174012806b006e089c0638ddd10a631e40058045161a13f429f853d03de282c7f2400b9bba1174448400381b6095c004804900de02141a38003008a0c3430986110016089c0db8ddd13fe214c3af8dd51a32003600f852c8017095c022830d068e0124042808708ba00ec8df8e1702f60f7c3ad80cd0406056c5e6400384ae0d1c06d800900920004037802500d6) (ReplayFast.packedGroup 6 0x1660028ce080af00140914053800a2aba028c0050161013e0029026809b001404e4049800a226a023c0050125011600289c4808700140344041800a24ba01fc005132500d600289be806700144db402f800a2732015c005130500a600289a0804b00144a34019800a25c200ac18f026d003e1948aa702de090a006cccd08d60032003c45d19ed0016000800f000e00e404380050cc200644174005800a2634007800700720054330882f15e2009482c883717ea20b44f38835141a021c0e5898f020226344108bdb0c4242a4235803f0c2633342808176804b003c0268006802b003c0038039010e001400a898b021a117415289d6802b0054003808708ba1ab4591800f1d2a292200ac0070d5a1a1418580871646003c74a8039000a21fc08089630cc2090c1a3882f105a20e43ba89e70da60bcc17a8b9500ae0a5c4c7823f0282044400a4019854a022a00ac77505ea050c33088390da60de40e3872717b60ec2007c0010cc200640038025091e021c015845d001e01644178835105a20dc62687a9141a279c5fa802908ba29b423b8475146600544b68305137615141c78c87055a015c1c281ac802b11745368475146615140178821056218842f5838f184a016c00a402f9a6625aa014cd3312d100660038025091e021c015845d001e0164198866117f220d405d8a0d0342025c0ef81ed00ea027c0878053027a198441b8bf5105a279c41a8ab908ba2fe400c882f0a8a00a402489ba80531edc0d584ed09de20842aa83f100520f541ac8707008a00bc09340258066010400380870056003c15b8661106e2fd42a2882f14da28cc4168b2513ce20d45068035004a26744b685eb00da010c6434025905e29b4519845d1042109c2f5802480670104015800f000e021c198873d0cc202ec417883503421edc55c8a0d03be07b403a813d008e00cc024c9430bd639d2019ca830065011e541899a8083001c043802b08ba016444589b3133226c4330882d164a136c0868024806b1174536847708ea34cc4b28553071e2f241af80348057003c0038059010e00144c7898b0cc220bc41a882d106e28344f38ae717ea2634015882117b6072c235803f931a263c43f8101071e27c430981ad0ab20182015c005131a001c02c898b055a258c1988101215227c449c82cf03da04bc0d0802b1241003e0038059010e00fc22e84ff0a16141c44589b30cc220bc41a88070356283408688a51362413c3098d3703fe003c1568751044a11fa01fc00700b2001404382b710fe263c4c585050a02198441a8837189a1ea45068ae717ea04044c686212152184c02d8939009e08ec37f811712420714069403598b61944107804701f603c2012c82f104220d4506882d070e003c0d584408043041443940179586220a003c0010cc220b452d8007217e03a2004c155028a0592003c0010012163400280170416001c74a8021113e26544e0897312be34dc4e9845d0291008674a901f0d2a214c428875f15ba1dd432f80ff14be25ac4ff8b63061a093a00bc58d19a6407c34a885315ba274c0124007800e005c004858d000a008401a8995138225cc01ec45d00770ab469b4035a03e293a010c1ed022e180c002812d02720594073909b012d00561c080988013008400b8007000a00544ca89c10922257c4e985eb054a296441783a1011612e40044021800e005c25c80211f2e407c6228025928217e4642402186620014301811703da025c0738ac7060e22ec7bf8ad504c24524008822f035e00842564017802e000200fcc451335005e00280170b1a005444f89c7132a15f44d189730cc20ab4417882d1072119453681ab13ce1b4c74e808d01f6003200bc005002a227c4e389950afa268c330882f106a20b450689e7164a12444e085eb184a178451c8d81199a08e400b84db001e113200bc59b004a09ec2de895e802b407c64640098272129a003c59b000a001c00489c712fe25b44c7902500de30ac4168a5b15a610ac41c86d313ce20d43d4882f14da17dc63588931ab20ab41b1837b002e005404a839106e6012200bce9d092e37bc1d1401595a610ac2fb858706f611743b99047074500260038005001200544c28227132a30ac41a85f70c22184c41689e7141a25cc44f82ad190e27040318ccd1a6e10d424f81ff062206d200ac0090921002e285856280130004003801f0bee29341a540078002001c2cd80050016224c4e3897f131e17dc615882f105a20e45368a5b0da6002422e8773028e10ac00a895900a210dc14e8359098a2e04396831f06fe071c82682dd071a01aa005c007000a005c01a895f132a261400485f70ee61174615882f15e229b4028889f054a06ac5ed8613023e14b40058bba801304e400440358602007a004c12d0011005e0028301003e26544c280171855007e3118c84802f005c41740078002001c002801f12be268c4c289950afa271c44f8661105a2c944f3882f00a20a9410f81ab08ca18443098124803f007c330882d14b617dc783897e803f0194002865d10721b4c41689e714b620d43d4882f14da001c2cd8035003e25644bf899d196a10ac625829d0e5a32d4028889306a62cb45b9890b092e453c6f78270803f19744168a5b1e12001432e882d14b60424096868b0616001c01a89e7105e00f422d8bc11bba067457881e5054a))) (q (q (ReplayFast.packedGroup 5 0x86007807b0cc220b401080610482008c49f80811361008e0308661105a2c9441787b701ae140c03b8661105e2a84281867f04be20dc5fa8835189a220c4cd810b04f9008652d80871aa603a2007c043000a013c00780e906ca187c330882d0c1e01744a185eb0b39003e0078661105a296c1a98020801f021c0748c83010e03a40278083091e04341a9803b0cc2144c417882d1072008c5368a5b13ce1b4c569800e8107001406b807f0f3d003e08783530d2a003c0774081933204ec4bd400d812e0032007c00f014901fe056800c80f7173c006407981aa003203ac535001901ce03f800c80e3020c006406f84ce0032036cfe500190196197800c80b70b340064057801e033a029c32d001901460f7800c807b07b40064037801a12f40708f5f006e0e7487d403b927217cc4c64039827205d2019c5eb1e650066284806c800b06440028029007200640438463007600d2002c191003200d40028039010e00cc54480ed01f100ce01e803e800b00e4043800500a2012401a8019006601042f58665105e20dc41c8a6d17ea1b4c0328053007e117427f8545030e0e3c2d684010b71014e0288039006a17ac332883717ea20b44f388350f5231340198049010e014c009806b00b600aa028c039010e015c28180510cc1015e4d889691116015a028d0a3105d0016002800d022e0142002c04f0072021c00289d3105e20b455089e70352140c7f94061801a0384054404f822e0032002c039010e2a8c0024039807200d4017804f14bd00e601c89c1113e25cc02bc5eb094100e602b858d14bd005e00b887e80431a545478dac803710ac108400f856e0036000800f003600d4043800d007e117401089d2801b003c01c801b006a274c037801b001e00e401a89d3106a28341528087105e2f6c2f5804900c20c840358045001a0082030c01b006a003c01c82a513a620b44f381cb106a28342f58049048606d405d802d005601ac0308021199a029c214401b9a0e003c01c8323010e17ac4e98619154e20bc41a88390a06143c5788a0d0da6186c54c821d00e21ca41528bdb0572006c150811906fe063c05e81c68043003c0eb8038801f0004010802f12be270444f85eb13a60c8c1528835105a20e40da8aa710be003c6268a0d13ce1b4c30d81cb0c3201c411d821d199a1cdc1bd81e703fa164c5e24071829e06940b5821c804301cc010806300e101ce4ab81e514bd01c652f803480df021c014846303ad01b6281898a806326ec4ce897f1c2a04ec4a140218cc22b74010858a800b0014018406b800a1202034c00505110196002870e80c700143ab4061800a443202ec00508a5) (ReplayFast.packedGroup 4 0x3427e890e800f001c32f882d14b6004685f8fbc801f000c0dc835101e60de418580bb0019002e258807104d1002622e800a800f001c01a40038006013c026400780c6297c0174003801e000c02780150cc220bc53687b7002e006400380090c1e186430d8aa700aa013c00a801900122a9c0018661105e29b400b803b106a2ae40878987131a04ec0084019800600540278661105e29b400b80870c3600ec00c8221132a030c4d14019800620bc5368017105a296c5508b2d0032007c5b8857108b6006a00cc98d19a2009a00ac04f000601843078030801f013c0194003809e00cc00784bd000616044314003800a003c00180370c32183c027865f105a296c41787b714da0024553825f002a117400e8054802b263464089948023097c43f8939131a0c9c0254009801e166c08785090a1a143c33e887f1272040432f861b054220e413186d30e5a0052001c087008e0024095800300a201e40364009827212f401c81650012172c2e38153081a10c4032807500ce00440948051048a01bc136400f801e00840118019000e013c330882f106e29b455087b717ea005c33f86190c1e186c01d80550086262a02ac10f17f205b402a823b0f6a1bfc0838056808726340b48abe807724e44a080c31275008e007808701d219844168a5b1aa5)) (q (ReplayFast.packedGroup 3 0x1c0018033000a021c001803d0016040422e85090a9a21140a5830b0011002e001801306010026442805a800b000c00280078bd600d2002c54d10a60042001c007010e000c00282ef002a01240208035001600fc4e98009105e20d441b8839100e283457386d3008a01ac4f8800f0c2608142b9860d18760372005c0150006005c014800b00e6003200bc01500d6001c0018041006a021c231866301ee009c03e8025002600aa005c00500ca0e740298003001601cc016848b0cca13f441b8bf500d100560038087002a000c32f882f1542005c185800d017629b402f8058802f047433f40158006001403f80730916) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438848 : (runProg 6 (evenMask 217) (s2438848,get4 s2438848 0) p2438848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h54 h56 h58 h59 h61 h64 h91 h113 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have good : Claims4 f s2438848 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R u1 Z9 1),(R u1 Z9 1)⟩,Z911,(R u6 Z1918 6),(R u114 Z2688 114)⟩,⟨⟨(R u71 Z309 71),Z3918,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1139 71),Z2156,Z3200⟩,⟨⟨Z504,Z3999,Z504,Z504⟩,(R (R Z1476 u89 89) u125 125),Z2331,Z3417⟩,⟨⟨(R u70 Z674 70),Z4110,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u1 Z1644 1),Z2414,Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3835,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z977 u28 28),(R u7 Z1967 7),(R u56 Z2807 56)⟩,⟨⟨(R u1 Z370 1),Z3938,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u56 (R u32 Z1181 32) 56),(R Z2196 u59 59),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z556,Z4021,Z556,Z556⟩,(R u32 Z1493 32),Z2353,Z3458⟩,⟨⟨(R u71 Z714 71),Z4130,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1746,Z2444,Z3651⟩⟩,⟨⟨⟨Z164,Z3874,Z164,Z164⟩,(R Z1025 u5 5),(R u71 Z2003 71),Z2832⟩,⟨⟨Z427,Z3959,Z427,Z427⟩,(R (R Z1295 u28 28) u58 58),Z2258,Z3320⟩,⟨⟨Z590,(R Z4042 u115 115),Z590,Z590⟩,(R Z1531 u96 96),Z2372,Z3501⟩,⟨⟨Z752,(R Z4157 u115 115),Z752,Z752⟩,Z1800,Z2477,Z3701⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3898,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),(R u57 Z2074 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z463,Z3979,Z463,Z463⟩,Z1416,Z2275,Z3372⟩,⟨⟨(R u6 Z638 6),Z4078,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1552 27),Z2390,Z3568⟩,⟨Z847,Z1847,(R (R Z2616 u49 49) u59 59),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z950 u81 81) u91 91) u115 115),(R u54 (R u6 Z1924 6) 54),(R u54 Z2703 54)⟩,⟨⟨(R u71 Z313 71),Z3922,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),(R (R Z2167 u105 105) u122 122),(R (R Z3208 u118 118) u125 125)⟩,⟨⟨(R Z524 u91 91),(R Z4005 u117 117),(R Z524 u91 91),(R Z524 u91 91)⟩,(R (R Z1480 u89 89) u125 125),Z2335,Z3425⟩,⟨⟨Z686,Z4114,Z686,Z686⟩,(R u1 Z1655 1),Z2420,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z995,(R u7 Z1976 7),(R u56 Z2811 56)⟩,⟨⟨(R u1 Z379 1),Z3943,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1225 57),(R (R Z2219 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z565,(R Z4026 u115 115),Z565,Z565⟩,Z1500,Z2358,Z3470⟩,⟨⟨(R u71 Z723 71),(R Z4135 u117 117),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1752,(R Z2459 u64 64),Z3656⟩⟩,⟨⟨⟨Z190,Z3878,Z190,Z190⟩,(R (R (R Z1056 u69 69) u81 81) u117 117),(R u56 Z2017 56),(R u56 (R u54 Z2863 54) 56)⟩,⟨⟨Z434,Z3963,Z434,Z434⟩,(R (R Z1318 u89 89) u122 122),Z2262,Z3328⟩,⟨⟨(R Z602 u5 5),Z4047,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1536 32),Z2378,Z3510⟩,⟨⟨Z772,Z4165,Z772,Z772⟩,(R Z1823 u44 44),Z2483,Z3712⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3902,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1097 70),(R u57 Z2081 57),Z3096⟩,⟨⟨Z472,Z3983,Z472,Z472⟩,(R (R Z1423 u91 91) u96 96),Z2289,Z3378⟩,⟨⟨(R u6 Z647 6),Z4082,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1581 u91 91) u96 96),Z2395,Z3574⟩,⟨(R Z870 u50 50),Z1851,Z2647,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,Z955,(R u70 Z1940 70),(R u56 (R u54 Z2756 54) 56)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3928 u115 115),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),Z2181,Z3231⟩,⟨⟨Z528,Z4011,Z528,Z528⟩,(R u32 Z1484 32),Z2340,Z3434⟩,⟨⟨(R u7 Z695 7),Z4120,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1704,Z2425,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1001,(R u71 Z1988 71),(R u56 Z2815 56)⟩,⟨⟨Z391,Z3947,Z391,Z391⟩,(R u57 (R u27 Z1232 27) 57),Z2250,Z3302⟩,⟨⟨Z574,Z4031,Z574,Z574⟩,Z1514,Z2362,Z3483⟩,⟨⟨(R u71 Z730 71),(R Z4141 u115 115),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1763,Z2464,Z3665⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3882,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1065 6),(R u56 Z2028 56),(R u56 (R u54 Z2875 54) 56)⟩,⟨⟨Z443,(R Z3969 u117 117),Z443,Z443⟩,(R u27 Z1339 27),Z2266,Z3337⟩,⟨⟨Z613,Z4053,Z613,Z613⟩,(R u32 (R u27 Z1540 27) 32),Z2382,Z3517⟩,⟨(R Z791 u96 96),Z1828,Z2487,Z3718⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3906,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1116 7),Z2124,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z478,Z3991,Z478,Z478⟩,Z1430,Z2306,Z3385⟩,⟨⟨(R u6 Z653 6),Z4088,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1595 32),Z2401,Z3579⟩,⟨(R Z892 u81 81),Z1869,Z2655,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3830,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z972 u28 28),(R Z1952 u118 118),(R u56 (R u54 Z2767 54) 56)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3934,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u56 Z1170 56),(R (R Z2191 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4015,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1488,Z2345,Z3441⟩,⟨⟨(R u7 Z703 7),Z4124,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u114 Z1731 114),Z2433,Z3642⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,Z1011,(R u71 Z1997 71),Z2820⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3955,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1291 u28 28) u58 58),Z2254,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z578,Z4037,Z578,Z578⟩,Z1526,Z2367,Z3495⟩,⟨⟨(R u32 Z745 32),Z4146,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1777,Z2471,Z3686⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3886,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u54 (R u6 Z1073 6) 54),(R Z2062 u120 120),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z454,Z3975,Z454,Z454⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2270,Z3352⟩,⟨⟨(R Z627 u69 69),(R Z4058 u117 117),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1546 27),Z2386,Z3524⟩,⟨(R u1 Z804 1),Z1837,(R (R (R u114 Z2593 114) u118 118) u122 122),Z3724⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3912,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1126 7),(R (R Z2141 u44 44) u58 58),(R Z3104 u122 122)⟩,⟨⟨(R u27 Z486 27),Z3995,(R u27 Z486 27),(R u27 Z486 27)⟩,(R Z1453 u61 61),(R (R Z2327 u105 105) u125 125),Z3410⟩,⟨⟨(R u70 Z667 70),Z4104,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2409,Z3596⟩,⟨(R u27 Z903 27),(R (R (R Z1901 u69 69) u97 97) u117 117),(R u56 Z2665 56),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3791,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u27 Z913 27),(R u6 Z1920 6),(R u114 Z2689 114)⟩,⟨⟨(R u71 Z310 71),Z3919,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1142 71),Z2161,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨Z507,Z4000,Z507,Z507⟩,(R (R Z1477 u89 89) u125 125),Z2332,Z3420⟩,⟨⟨(R u70 Z676 70),Z4111,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u1 Z1647 1),Z2416,Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3837,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z985,(R u7 Z1968 7),(R u56 Z2808 56)⟩,⟨⟨(R u1 Z373 1),Z3940,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1213 u96 96) u120 120),Z2203,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z559,Z4022,Z559,Z559⟩,(R u32 Z1494 32),Z2354,Z3463⟩,⟨⟨(R u71 Z717 71),Z4131,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1748,Z2450,Z3652⟩⟩,⟨⟨⟨Z187,Z3875,Z187,Z187⟩,(R Z1027 u5 5),(R u71 Z2004 71),(R (R (R Z2855 u115 115) u117 117) u120 120)⟩,⟨⟨Z428,Z3960,Z428,Z428⟩,Z1307,Z2259,Z3321⟩,⟨⟨Z596,(R Z4043 u117 117),Z596,Z596⟩,(R Z1533 u96 96),Z2374,Z3505⟩,⟨⟨(R u32 Z755 32),(R Z4159 u117 117),(R u32 Z755 32),(R u32 Z755 32)⟩,Z1803,Z2480,Z3707⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3899,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),(R u57 Z2076 57),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z466,Z3980,Z466,Z466⟩,Z1417,Z2276,Z3373⟩,⟨⟨(R u6 Z641 6),Z4079,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1553 27),Z2392,Z3569⟩,⟨Z850,Z1848,(R (R Z2618 u49 49) u59 59),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3816,(R u1 Z17 1),(R u1 Z17 1)⟩,Z951,(R u54 (R u6 Z1925 6) 54),(R u54 Z2704 54)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3923,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1150 71),(R (R Z2168 u105 105) u122 122),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R Z525 u91 91),(R Z4006 u117 117),(R Z525 u91 91),(R Z525 u91 91)⟩,Z1481,Z2336,Z3427⟩,⟨⟨(R u7 Z688 7),Z4115,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1693,Z2421,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z998,(R u7 Z1977 7),(R u56 Z2812 56)⟩,⟨⟨(R u1 Z382 1),Z3944,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1226 57),(R (R Z2220 u105 105) u123 123),Z3291⟩,⟨⟨Z567,(R Z4027 u117 117),Z567,Z567⟩,Z1506,Z2359,Z3471⟩,⟨⟨(R u71 Z726 71),Z4137,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1754,(R (R Z2460 u44 44) u64 64),Z3658⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3879,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1057,(R u56 Z2019 56),(R u56 Z2869 56)⟩,⟨⟨Z437,Z3964,Z437,Z437⟩,(R (R Z1319 u89 89) u122 122),Z2263,Z3331⟩,⟨⟨(R Z604 u5 5),Z4049,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1537 32),Z2379,Z3512⟩,⟨⟨(R Z786 u96 96),Z4166,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1824 u44 44),Z2484,Z3713⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3903,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1100 70),(R u57 Z2083 57),Z3097⟩,⟨⟨Z473,Z3984,Z473,Z473⟩,(R (R Z1424 u91 91) u96 96),(R Z2297 u61 61),Z3380⟩,⟨⟨(R u6 Z648 6),(R Z4084 u115 115),(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1585 u91 91) u96 96),Z2396,Z3575⟩,⟨(R u114 Z884 114),Z1852,(R u56 Z2652 56),Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3827,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z957,(R u70 Z1944 70),(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3929 u117 117),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),Z2183,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z538,Z4012,Z538,Z538⟩,(R u32 Z1485 32),Z2341,Z3436⟩,⟨⟨(R u7 Z697 7),Z4121,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1716 u50 50),Z2427,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1002,(R u71 Z1991 71),Z2817⟩,⟨⟨(R u65 Z396 65),Z3948,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1234 57),Z2251,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z575,Z4032,Z575,Z575⟩,Z1516,Z2363,Z3488⟩,⟨⟨(R u71 Z732 71),(R Z4142 u117 117),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1768,Z2465,Z3666⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3883,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u54 (R u6 Z1067 6) 54),Z2033,(R u56 Z2878 56)⟩,⟨⟨Z446,(R Z3970 u117 117),Z446,Z446⟩,(R (R u27 Z1343 27) u28 28),Z2267,Z3339⟩,⟨⟨Z616,Z4054,Z616,Z616⟩,(R u32 (R u27 Z1541 27) 32),Z2383,Z3519⟩,⟨(R u1 Z795 1),Z1829,(R u114 (R u113 Z2570 113) 114),Z3719⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3907,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1118 7),Z2135,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u27 Z480 27),Z3992,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1450 u61 61),Z2317,Z3386⟩,⟨⟨Z656,Z4089,Z656,Z656⟩,(R u32 Z1601 32),Z2404,Z3589⟩,⟨Z898,(R Z1874 u5 5),Z2656,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3831,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z973 u28 28),Z1958,(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3935,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u56 (R u32 Z1172 32) 56),(R (R Z2193 u44 44) u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4016,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1490,Z2346,Z3443⟩,⟨⟨(R u7 Z704 7),(R Z4126 u115 115),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u114 Z1733 114),Z2435,Z3644⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,Z1013,(R u71 Z1999 71),Z2821⟩,⟨⟨Z421,Z3956,Z421,Z421⟩,(R (R Z1292 u28 28) u58 58),Z2255,Z3317⟩,⟨⟨Z579,Z4038,Z579,Z579⟩,(R Z1528 u96 96),Z2368,Z3496⟩,⟨⟨Z746,(R (R Z4153 u115 115) u117 117),Z746,Z746⟩,(R (R Z1795 u97 97) u115 115),Z2473,Z3689⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3895,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1074 6),(R u57 Z2067 57),Z3052⟩,⟨⟨Z457,Z3976,Z457,Z457⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2271,Z3353⟩,⟨⟨(R Z628 u69 69),Z4060,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1547 27),Z2387,Z3563⟩,⟨(R u1 Z806 1),Z1840,Z2604,Z3733⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3915,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1127 7),(R Z2142 u58 58),Z3158⟩,⟨⟨(R u27 Z490 27),Z3996,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1454 u61 61),(R (R Z2328 u105 105) u125 125),Z3412⟩,⟨⟨(R u70 Z668 70),Z4105,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R u32 Z1611 32) u64 64),Z2410,Z3599⟩,⟨Z905,(R (R (R Z1904 u69 69) u97 97) u117 117),(R u56 Z2666 56),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3792,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u27 Z916 27),(R u54 (R u6 Z1921 6) 54),Z2693⟩,⟨⟨(R u71 Z311 71),Z3920,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),(R (R Z2164 u105 105) u122 122),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨Z513,(R Z4003 u115 115),Z513,Z513⟩,(R Z1478 u125 125),Z2333,Z3422⟩,⟨⟨(R u70 Z677 70),Z4112,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1649 1),Z2418,Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3839,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z991,(R u7 Z1971 7),(R u56 Z2809 56)⟩,⟨⟨(R u1 Z376 1),Z3941,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 (R u27 Z1220 27) 57),Z2214,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z562,Z4023,Z562,Z562⟩,(R u32 Z1496 32),Z2356,Z3467⟩,⟨⟨(R u71 Z720 71),Z4132,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1749,(R (R Z2456 u44 44) u64 64),Z3653⟩⟩,⟨⟨⟨Z188,Z3876,Z188,Z188⟩,Z1032,Z2011,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z431,Z3961,Z431,Z431⟩,Z1312,Z2260,Z3323⟩,⟨⟨Z599,Z4045,Z599,Z599⟩,Z1534,Z2376,Z3508⟩,⟨⟨(R u32 Z758 32),(R Z4160 u117 117),(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1820 u44 44),Z2481,Z3708⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3900,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),(R u57 Z2078 57),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z468,Z3981,Z468,Z468⟩,Z1421,Z2280,Z3375⟩,⟨⟨(R u6 Z642 6),Z4080,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1575,Z2393,Z3570⟩,⟨Z856,Z1849,(R Z2619 u59 59),Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z952,(R u70 Z1935 70),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z315,Z3924,Z315,Z315⟩,(R u71 Z1152 71),(R Z2169 u122 122),(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R Z526 u91 91),Z4009,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u32 Z1482 32),Z2337,Z3432⟩,⟨⟨(R u7 Z691 7),(R Z4117 u115 115),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1695,Z2422,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z999,(R u7 Z1978 7),(R u56 Z2813 56)⟩,⟨⟨(R u1 Z383 1),Z3945,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 (R u27 Z1229 27) 57),(R Z2221 u123 123),Z3293⟩,⟨⟨Z568,Z4029,Z568,Z568⟩,Z1512,Z2360,Z3472⟩,⟨⟨(R u71 Z727 71),Z4138,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1757,(R (R Z2461 u44 44) u64 64),Z3660⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3880,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1060 6),Z2022,(R u56 (R u54 Z2871 54) 56)⟩,⟨⟨Z440,(R Z3967 u115 115),Z440,Z440⟩,(R (R Z1320 u89 89) u122 122),Z2264,Z3333⟩,⟨⟨(R Z606 u5 5),Z4051,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u32 Z1538 32),Z2380,Z3514⟩,⟨⟨(R Z789 u96 96),Z4167,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1825 u44 44),Z2485,Z3715⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3904,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1105 u118 118),Z2086,Z3098⟩,⟨⟨Z474,Z3987,Z474,Z474⟩,(R (R Z1426 u91 91) u96 96),(R Z2299 u61 61),Z3382⟩,⟨⟨(R u6 Z650 6),(R Z4085 u117 117),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1589 32),Z2398,Z3577⟩,⟨(R u114 Z886 114),Z1860,(R u56 Z2653 56),Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,Z35,Z35⟩,Z958,(R u70 Z1946 70),(R u54 Z2761 54)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3930 u117 117),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1163,Z2185,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z549 u44 44),Z4013,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1486,Z2342,Z3437⟩,⟨⟨(R u7 Z700 7),Z4122,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1718 u50 50),Z2430,Z3637⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1003,(R u71 Z1993 71),Z2818⟩,⟨⟨(R u65 Z399 65),Z3951,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1235 57),Z2252,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z576,Z4034,Z576,Z576⟩,Z1517,Z2365,Z3489⟩,⟨⟨Z735,Z4144,Z735,Z735⟩,Z1769,Z2467,Z3670⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3884,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1069 6),(R Z2060 u120 120),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z450,Z3973,Z450,Z450⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2268,Z3341⟩,⟨⟨Z622,Z4055,Z622,Z622⟩,(R u32 Z1543 32),Z2384,Z3521⟩,⟨(R u1 Z798 1),Z1833,(R u114 (R u113 Z2571 113) 114),Z3721⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3908,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1120 7),(R (R Z2138 u44 44) u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z481,Z3993,Z481,Z481⟩,(R Z1451 u61 61),(R (R Z2323 u105 105) u125 125),Z3388⟩,⟨⟨(R u70 Z661 70),Z4102,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 (R Z1608 u28 28) 32),Z2406,Z3591⟩,⟨(R u27 Z900 27),(R Z1875 u5 5),Z2657,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3832,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z975 u28 28),(R u7 Z1962 7),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3936,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1174 32),(R (R Z2194 u44 44) u59 59),Z3245⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4018,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1491,Z2348,Z3445⟩,⟨⟨(R u7 Z706 7),(R Z4127 u117 117),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u114 Z1736 114),Z2437,Z3645⟩⟩,⟨⟨⟨Z162,Z3868,Z162,Z162⟩,Z1019,(R u71 Z2000 71),Z2823⟩,⟨⟨Z424,Z3957,Z424,Z424⟩,(R (R Z1293 u28 28) u58 58),Z2256,Z3318⟩,⟨⟨Z580,Z4039,Z580,Z580⟩,(R Z1529 u96 96),Z2369,Z3498⟩,⟨⟨(R u32 Z749 32),(R Z4155 u115 115),(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R Z1798 u97 97) u115 115),Z2474,Z3690⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3896,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u54 (R u6 Z1076 6) 54),(R u57 Z2070 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z459,Z3977,Z459,Z459⟩,(R (R u27 Z1348 27) u59 59),Z2272,Z3355⟩,⟨⟨Z633,Z4061,Z633,Z633⟩,Z1549,Z2388,Z3564⟩,⟨(R Z814 u49 49),Z1845,Z2613,Z3735⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3916,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1129 7),(R (R Z2143 u44 44) u58 58),(R u54 Z3178 54)⟩,⟨⟨(R u27 Z493 27),Z3997,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1457,Z2329,Z3413⟩,⟨⟨(R u70 Z670 70),(R Z4107 u115 115),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2411,Z3602⟩,⟨(R u27 Z907 27),Z1905,Z2667,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R u1 Z15 1),(R u1 Z15 1)⟩,Z921,(R u6 Z1923 6),(R (R Z2698 u115 115) u120 120)⟩,⟨⟨(R u71 Z312 71),Z3921,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),(R (R Z2166 u105 105) u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z521 u91 91),(R Z4004 u115 115),(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R Z1479 u89 89) u125 125),Z2334,Z3424⟩,⟨⟨(R u70 Z679 70),Z4113,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u1 Z1653 1),Z2419,Z3617⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,Z992,(R u7 Z1973 7),(R u56 Z2810 56)⟩,⟨⟨(R u1 Z377 1),Z3942,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1223 57),(R (R Z2217 u105 105) u123 123),(R Z3261 u125 125)⟩,⟨⟨Z563,Z4024,Z563,Z563⟩,(R u32 Z1497 32),Z2357,Z3469⟩,⟨⟨(R u71 Z721 71),(R Z4134 u115 115),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1751,(R (R Z2458 u44 44) u64 64),Z3654⟩⟩,⟨⟨⟨Z189,Z3877,Z189,Z189⟩,(R (R (R Z1053 u69 69) u81 81) u117 117),Z2016,(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨Z433,Z3962,Z433,Z433⟩,(R (R Z1317 u89 89) u122 122),Z2261,Z3327⟩,⟨⟨(R Z601 u5 5),Z4046,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u27 Z1535 27) 32),Z2377,Z3509⟩,⟨⟨Z761,(R Z4161 u117 117),Z761,Z761⟩,(R Z1821 u44 44),Z2482,Z3710⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3901,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1095 70),(R u57 Z2080 57),Z3095⟩,⟨⟨Z469,Z3982,Z469,Z469⟩,(R (R Z1422 u91 91) u96 96),Z2283,Z3376⟩,⟨⟨(R u6 Z644 6),Z4081,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1576,Z2394,Z3572⟩,⟨(R Z868 u50 50),Z1850,(R (R Z2620 u49 49) u59 59),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,(R u70 Z1938 70),(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3927 u115 115),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),Z2170,Z3211⟩,⟨⟨Z527,Z4010,Z527,Z527⟩,(R u32 Z1483 32),Z2339,Z3433⟩,⟨⟨(R u7 Z694 7),(R Z4118 u117 117),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1698,Z2424,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1000,Z1979,(R u56 Z2814 56)⟩,⟨⟨(R u1 Z386 1),Z3946,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 (R u27 Z1231 27) 57),(R (R Z2222 u105 105) u123 123),Z3296⟩,⟨⟨Z569,Z4030,Z569,Z569⟩,Z1513,Z2361,Z3479⟩,⟨⟨(R u71 Z729 71),Z4139,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1760,Z2462,Z3661⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3881,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1063 6),(R u56 Z2025 56),(R u56 (R u54 Z2872 54) 56)⟩,⟨⟨Z442,(R Z3968 u115 115),Z442,Z442⟩,(R u27 Z1336 27),Z2265,Z3335⟩,⟨⟨Z612,Z4052,Z612,Z612⟩,(R u32 (R u27 Z1539 27) 32),Z2381,Z3515⟩,⟨(R Z790 u96 96),Z1827,Z2486,Z3716⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3905,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1110,Z2117,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u27 Z477 27),Z3988,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1428,(R Z2301 u61 61),Z3384⟩,⟨⟨(R u6 Z651 6),Z4087,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1590 32),Z2399,Z3578⟩,⟨(R u114 Z889 114),Z1866,(R u56 Z2654 56),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3829,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z964,(R u70 Z1949 70),(R u54 Z2762 54)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3933,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1168 32),Z2188,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4014,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1487,Z2343,Z3439⟩,⟨⟨(R u7 Z701 7),Z4123,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1730,Z2432,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1004,(R u71 Z1994 71),Z2819⟩,⟨⟨(R u65 Z405 65),Z3952,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1269,Z2253,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z577,Z4036,Z577,Z577⟩,Z1525,Z2366,Z3491⟩,⟨⟨Z739,Z4145,Z739,Z739⟩,Z1772,Z2468,Z3680⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3885,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1071 6),(R Z2061 u120 120),(R u57 Z2928 57)⟩,⟨⟨Z451,Z3974,Z451,Z451⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2269,Z3351⟩,⟨⟨Z625,(R Z4057 u115 115),Z625,Z625⟩,(R u32 Z1544 32),Z2385,Z3522⟩,⟨(R u1 Z800 1),Z1834,(R u114 (R u113 Z2577 113) 114),Z3722⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3911,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1122 7),(R (R Z2140 u44 44) u58 58),(R Z3103 u123 123)⟩,⟨⟨(R u27 Z484 27),Z3994,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1452 u61 61),(R (R Z2325 u105 105) u125 125),Z3390⟩,⟨⟨(R u70 Z664 70),Z4103,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2408,Z3593⟩,⟨Z902,Z1880,(R u56 Z2664 56),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3833,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z976 u28 28),(R u7 Z1965 7),Z2806⟩,⟨⟨Z368,Z3937,Z368,Z368⟩,(R u56 (R u32 Z1178 32) 56),(R (R Z2195 u44 44) u59 59),Z3247⟩,⟨⟨Z554,Z4020,Z554,Z554⟩,(R u32 Z1492 32),Z2351,Z3446⟩,⟨⟨Z709,Z4129,Z709,Z709⟩,(R Z1741 u97 97),Z2439,Z3647⟩⟩,⟨⟨⟨Z163,Z3873,Z163,Z163⟩,Z1022,(R u71 Z2002 71),Z2824⟩,⟨⟨Z425,Z3958,Z425,Z425⟩,(R Z1294 u58 58),Z2257,Z3319⟩,⟨⟨Z583,Z4040,Z583,Z583⟩,(R Z1530 u96 96),Z2371,Z3500⟩,⟨⟨(R u32 Z751 32),(R Z4156 u115 115),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1799,Z2475,Z3691⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3897,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u54 (R u6 Z1077 6) 54),(R u57 Z2072 57),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z460,Z3978,Z460,Z460⟩,Z1415,Z2274,Z3359⟩,⟨⟨(R u6 Z635 6),Z4062,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1550,Z2389,Z3566⟩,⟨Z845,Z1846,(R (R Z2615 u49 49) u59 59),Z3737⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3917,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1130 7),Z2154,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z496,Z3998,Z496,Z496⟩,Z1462,Z2330,Z3415⟩,⟨⟨(R u70 Z673 70),(R Z4108 u117 117),(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2412,Z3613⟩,⟨(R u27 Z909 27),(R u54 (R u6 Z1915 6) 54),(R u114 Z2687 114),Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438848 ok2438848)
