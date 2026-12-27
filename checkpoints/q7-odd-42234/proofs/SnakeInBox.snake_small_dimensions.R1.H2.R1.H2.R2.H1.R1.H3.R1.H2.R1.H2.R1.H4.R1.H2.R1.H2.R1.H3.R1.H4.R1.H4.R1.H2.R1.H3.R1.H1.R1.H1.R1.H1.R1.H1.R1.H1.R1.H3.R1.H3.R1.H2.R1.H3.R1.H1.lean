import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3260685) (lf 155655) (lf 155655)) (node (lf 99517145063587) (lf 98967321215016) (lf 99517145063587) (lf 99517145063587)) (lf 55530505183301) (lf 53332690051153)) (node (node (lf 1695889) (lf 3408193) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 16107913328) (lf 129205167038635) (lf 129205167038635)) (lf 1486230763086635074) (lf 136905372803301)) (node (node (lf 711652314142883974) (lf 3424627) (lf 711652314142883974) (lf 711652314142883974)) (lf 132503030849705) (lf 132505178595533) (lf 69826572574799)) (node (node (lf 1302559) (lf 12482723847) (lf 1302559) (lf 1302559)) (lf 499771) (lf 136903762026697) (lf 139654621610198))) (node (node (node (lf 1089541) (lf 3408153) (lf 1089541) (lf 1089541)) (node (lf 10846892702916925472774) (lf 14631206964) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 7822338331541218279556) (lf 141302345474265)) (node (node (lf 1712273) (lf 3342673) (lf 1712273) (lf 1712273)) (node (lf 7315267629) (lf 16644882552) (lf 7315267629) (lf 7315267629)) (lf 6241755211) (lf 1925227)) (node (node (lf 119309428007063) (lf 3408255) (lf 119309428007063) (lf 119309428007063)) (lf 33538661834789) (lf 5839151171) (lf 131407411994831)) (node (node (lf 12819095707) (lf 15704580202) (lf 12819095707) (lf 12819095707)) (lf 103916332548252) (lf 999920078253801626) (lf 7315628093))) (node (node (node (lf 1368199) (lf 3326245) (lf 1368199) (lf 1368199)) (node (lf 1333091880732508168) (lf 131953878499386) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 127007486173379) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 3244383) (lf 29139004497941) (lf 29139004497941)) (lf 3288719403) (lf 15906611405) (lf 1941613)) (node (node (lf 1270031589472165906) (lf 12080685108) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 4228276247) (lf 120960776315076) (lf 132507192107241)) (node (node (lf 123705863938201) (lf 14227767313) (lf 123705863938201) (lf 123705863938201)) (lf 8523341855) (lf 121510733455517) (lf 17114718431))) (node (node (node (lf 1286277) (lf 3391797) (lf 1286277) (lf 1286277)) (node (lf 101716705222793) (lf 128657088397396) (lf 101716705222793) (lf 101716705222793)) (lf 128107132035271) (lf 1062977070777794724)) (node (node (lf 117110136348821) (lf 3457387) (lf 117110136348821) (lf 117110136348821)) (lf 16040452267) (lf 13893198023) (lf 132507057873125)) (node (node (lf 4093911069) (lf 15704342533) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051498) (lf 14967054551) (lf 9445818464107210014928)) (node (node (lf 11208532131) (lf 16643981329) (lf 11208532131) (lf 11208532131)) (lf 1597507) (lf 123710025195727) (lf 3227907)))) (node (node (node (node (lf 548899) (lf 3211535) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 14631108648) (lf 125906229436579) (lf 125906229436579)) (lf 97926681079912863791333380) (lf 1585320401457348640)) (node (node (lf 1433759) (lf 3178821) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 15436873824) (lf 129205167022243) (lf 129205167022243)) (lf 120410282221763) (lf 136904835899561)) (node (node (lf 1253401) (lf 3375481) (lf 1253401) (lf 1253401)) (lf 1080961229026295952) (lf 123709085556937) (lf 13503521126143666798638)) (node (node (lf 6375612447) (lf 14228185172) (lf 6375612447) (lf 6375612447)) (lf 4094124077) (lf 123709622395033) (lf 3080313))) (node (node (node (lf 565253) (lf 3162395) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 128654940913716) (lf 127005338427555) (lf 127005338427555)) (lf 8412670172896167501956) (lf 9445746397716005191888)) (node (node (lf 3422724115) (lf 3424597) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 139653681234026) (lf 11879686315) (lf 11879686315)) (lf 6241755205) (lf 13355938164705535475786)) (node (node (lf 101715094446217) (lf 3539327) (lf 101715094446217) (lf 101715094446217)) (lf 1387141674136125460) (lf 51132995625029) (lf 9372026984762366017742)) (node (node (lf 14966841503) (lf 16644104312) (lf 14966841503) (lf 14966841503)) (lf 516155) (lf 53332555767885) (lf 7248511036))) (node (node (node (lf 79791760533807327459983364) (lf 3309863) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 14631370824) (lf 128104447402149) (lf 128104447402149)) (lf 8486466157489772093574) (lf 1603340847750594596)) (node (node (lf 83417800140907063963435012) (lf 3375457) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228243499) (lf 5436465223) (lf 7315742821)) (node (node (lf 120407060603027) (lf 14227767301) (lf 120407060603027) (lf 120407060603027)) (lf 170428463366166) (lf 120960574849172) (lf 132507192074449)) (node (node (lf 1008894837821472912) (lf 1785873) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 139650796044462) (lf 1008927826794610844) (lf 1153061708313116862))) (node (node (node (lf 1679533) (lf 3359031) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 14631485526) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 128107132035269) (lf 16040911047)) (node (node (lf 7822230220957885309060) (lf 3162479) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8781505959783715651750) (lf 16040714439) (lf 130307900350637)) (node (node (lf 6241624093) (lf 16643981317) (lf 6241624093) (lf 6241624093)) (lf 11584834533905444192282) (lf 999917878962077846) (lf 9445818464106941382832)) (node (node (lf 1351717) (lf 98966247473176) (lf 1351717) (lf 1351717)) (lf 5033746499) (lf 123710025162911) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 128654135607336) (lf 125906229502117) (lf 125906229502117)) (lf 125907571876035) (lf 123710025212113)) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204834) (lf 139653010145376) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 129206509461699) (lf 132506789159081)) (node (node (lf 1261025489527685140) (lf 3473785) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3557187619) (lf 8265082710607389065360) (lf 132507192090831)) (node (node (lf 4228112407) (lf 1785991) (lf 4228112407) (lf 4228112407)) (lf 499765) (lf 9150562459341049888920) (lf 17249018073))) (node (node (node (lf 1613957) (lf 3178785) (lf 1613957) (lf 1613957)) (node (lf 1035923583015338118) (lf 109963645616186) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 47834057990211) (lf 9445746397715736690848)) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (lf 11879686309) (lf 13758980293) (lf 131407546245323)) (node (node (lf 119309428072601) (lf 1187845) (lf 119309428072601) (lf 119309428072601)) (lf 103916265447573) (lf 1531274456545771588) (lf 9372026984762097385646)) (node (node (lf 53328528793625) (lf 11274616849) (lf 53328528793625) (lf 53328528793625)) (lf 516127) (lf 6510321693) (lf 210015244632126))) (node (node (node (lf 7379382255801213173892) (lf 3162411) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168335497) (lf 131954818023496) (lf 101716168335497) (lf 101716168335497)) (lf 40136939708425) (lf 130307766132933)) (node (node (lf 99516071190675) (lf 3514795) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 7449731147) (lf 7584194661)) (node (node (lf 120409073901723) (lf 1785861) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 47834326425623) (lf 132507057856689)) (node (node (lf 2885984291) (lf 15301640209) (lf 2885984291) (lf 2885984291)) (lf 4228358193) (lf 53332690001951) (lf 141304291852528))) (node (node (node (lf 647185) (lf 3506487) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 128657222615126) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128107668971721) (lf 128108608659657)) (node (node (lf 2080579607) (lf 3342703) (lf 2080579607) (lf 2080579607)) (lf 7583703087) (lf 53331750412361) (lf 1080994218402152620)) (node (node (lf 14832345243) (lf 1187847) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 119311441764505) (lf 679987)) (node (node (lf 55528894275619) (lf 14630977560) (lf 55528894275619) (lf 55528894275619)) (lf 13624729795) (lf 140202699612375) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 102266661453876) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 117111747322053) (lf 141302345490641)) (node (node (lf 663569) (lf 3162443) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 136354743648356) (lf 3020251173) (lf 3020251173)) (lf 1053955576194228418) (lf 8855486620552901755048)) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (lf 417811) (lf 8855446076609772716176) (lf 132507192058031)) (node (node (lf 10805829783) (lf 15301927012) (lf 10805829783) (lf 10805829783)) (lf 4094074909) (lf 121510733373595) (lf 16711884985))) (node (node (node (lf 319495) (lf 3178789) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 123157785346106) (lf 26940786663433) (lf 26940786663433)) (lf 118210990497987) (lf 6778806307)) (node (node (lf 1220629) (lf 3277149) (lf 1220629) (lf 1220629)) (lf 15906218149) (lf 14832771277) (lf 130857723322538)) (node (node (lf 7969822186296669536392) (lf 10201636888) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524820) (lf 121510599237829) (lf 1657386792662171728)) (node (node (lf 6509830169) (lf 12482723857) (lf 6509830169) (lf 6509830169)) (lf 8523341883) (lf 123709890978005) (lf 17249067247))) (node (node (node (lf 630801) (lf 3522863) (lf 630801) (lf 630801)) (node (lf 97318121808009) (lf 14631469140) (lf 97318121808009) (lf 97318121808009)) (lf 1477224663142154248) (lf 129757943210180)) (node (node (lf 117110136283283) (lf 3457381) (lf 117110136283283) (lf 117110136283283)) (lf 12819243183) (lf 14027448523) (lf 7584194605)) (node (node (lf 1286173) (lf 15301640197) (lf 1286173) (lf 1286173)) (lf 136351858360472) (lf 1540278906820018198) (lf 141303419314385)) (node (node (lf 3422871587) (lf 15704342545) (lf 3422871587) (lf 3422871587)) (lf 175926021685280) (lf 69825364418591) (lf 3162371))) (node (node (node (lf 647215) (lf 3440955) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 15034171488) (lf 102816082665643) (lf 102816082665643)) (lf 8560262138234951729288) (lf 132506789404841)) (node (node (lf 5838725143) (lf 3457393) (lf 5838725143) (lf 5838725143)) (lf 7583703081) (lf 62128917192777) (lf 1957999)) (node (node (lf 12684861589) (lf 11274616839) (lf 12684861589) (lf 12684861589)) (lf 103366643761306) (lf 119311441666201) (lf 2040023)) (node (node (lf 55528894341157) (lf 128653061865496) (lf 55528894341157) (lf 55528894341157)) (lf 55530236715075) (lf 8265145767599913156766) (lf 3227913))))) (node (node (node (node (node (lf 286727) (lf 3293453) (lf 286727) (lf 286727)) (node (lf 125905424130211) (lf 102265856147496) (lf 125905424130211) (lf 125905424130211)) (lf 55531042054213) (lf 53332690051105)) (node (node (lf 1302663) (lf 3440961) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 16644784248) (lf 102816082649251) (lf 102816082649251)) (lf 113813212455107) (lf 132506789388489)) (node (node (lf 963853893275631750) (lf 3473779) (lf 963853893275631750) (lf 963853893275631750)) (lf 132503030833321) (lf 123709085573321) (lf 69826572574767)) (node (node (lf 2214846491) (lf 12483354682) (lf 2214846491) (lf 2214846491)) (lf 33539064504365) (lf 119311307448473) (lf 2039929))) (node (node (node (lf 73733) (lf 3424537) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 123157382692916) (lf 96218610196643) (lf 96218610196643)) (lf 8412634141899923931268) (lf 141302345474257)) (node (node (lf 1204243) (lf 3277139) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 17047535742) (lf 4094009381) (lf 4094009381)) (lf 5436448837) (lf 61030211084387)) (node (node (lf 88520954912905) (lf 3441023) (lf 88520954912905) (lf 88520954912905)) (lf 29140480991253) (lf 5839151123) (lf 131407411994799)) (node (node (lf 14966579355) (lf 16107044871) (lf 14966579355) (lf 14966579355)) (lf 103916332482716) (lf 120960977551514) (lf 884828))) (node (node (node (lf 1630343) (lf 3162407) (lf 1630343) (lf 1630343)) (node (lf 1333091880732491784) (lf 136351925076026) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 7896134315035445444742) (lf 55531981545509)) (node (node (lf 46731190542357) (lf 3277151) (lf 46731190542357) (lf 46731190542357)) (lf 3288719399) (lf 8707854109071898132676) (lf 62129722712165)) (node (node (lf 102815008792731) (lf 12482723845) (lf 102815008792731) (lf 102815008792731)) (lf 170428463464486) (lf 990910679573102740) (lf 132507192107217)) (node (node (lf 725166411895472272) (lf 14228267092) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200551866543) (lf 123709890928845) (lf 17114718399))) (node (node (node (lf 1417349) (lf 3424565) (lf 1417349) (lf 1417349)) (node (lf 128105521225897) (lf 131955623329876) (lf 128105521225897) (lf 128105521225897)) (lf 114912455614601) (lf 16040927463)) (node (node (lf 6641530511650192507012) (lf 3178861) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226791) (lf 14966972619) (lf 132507057873101)) (node (node (lf 6241394717) (lf 15704563818) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051482) (lf 14564384967) (lf 9445818464107210014896)) (node (node (lf 11476967587) (lf 16644186232) (lf 11476967587) (lf 11476967587)) (lf 4765294659) (lf 140202833862875) (lf 3285391)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 123156577386536) (lf 99517413531813) (lf 99517413531813)) (lf 97926681115943859833552900) (lf 1585320401457250336)) (node (node (lf 1695903) (lf 3227973) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 128657893703776) (lf 837765199746654370) (lf 837765199746654370)) (lf 129206375243971) (lf 128108474212521)) (node (node (lf 13745439023113) (lf 3408249) (lf 13745439023113) (lf 13745439023113)) (lf 1080961228892078224) (lf 132505178579145) (lf 13503584176538449985582)) (node (node (lf 2080595991) (lf 14362001415) (lf 2080595991) (lf 2080595991)) (lf 4094124061) (lf 136904298930329) (lf 3080313))) (node (node (node (lf 1122437) (lf 3195163) (lf 1122437) (lf 1122437)) (node (lf 783718705347707014) (lf 131953475846196) (lf 783718705347707014) (lf 783718705347707014)) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 5570207763) (lf 3473749) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 136355548954736) (lf 11611234469) (lf 11611234469)) (lf 7315497029) (lf 13355938164705535475754)) (node (node (lf 119307280490633) (lf 1105925) (lf 119307280490633) (lf 119307280490633)) (lf 1387137825643986964) (lf 51132995624981) (lf 9372026984762366017710)) (node (node (lf 8191210140627843104918) (lf 17046683655) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341791) (lf 6510321749) (lf 2089087))) (node (node (node (lf 79791760605864921497911300) (lf 3326247) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222823) (lf 125357748158536) (lf 101716705222823) (lf 101716705222823)) (lf 8486466157489704943750) (lf 1603336999258325028)) (node (node (lf 83418980732527781374738436) (lf 3408225) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449468971) (lf 6376005711) (lf 59930565189677)) (node (node (lf 120409073885339) (lf 14228168788) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 990910679573102740) (lf 132507192074417)) (node (node (lf 1008894837687255184) (lf 1786001) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 139650796044446) (lf 1826911) (lf 141304358969569))) (node (node (node (lf 918828892453732484) (lf 3408183) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 123159664394326) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128107668906181) (lf 1071984270166769830)) (node (node (lf 1237015) (lf 3211631) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 16040845519) (lf 132507057823949)) (node (node (lf 10805813403) (lf 16644087928) (lf 10805813403) (lf 10805813403)) (lf 105016045559979) (lf 123709622509781) (lf 9445818463007429755056)) (node (node (lf 29139809902627) (lf 102264782405656) (lf 29139809902627) (lf 29139809902627)) (lf 5570650179) (lf 140202833862863) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 131952670539816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 117111747289283) (lf 141302345490653)) (node (node (lf 139273) (lf 3408201) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 15436906596) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 129207314800843) (lf 136904835670185)) (node (node (lf 1261021641035644936) (lf 3506553) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3557187603) (lf 8855378520966094717072) (lf 132507192090799)) (node (node (lf 6375596055) (lf 15033171975) (lf 6375596055) (lf 6375596055)) (lf 499757) (lf 9150593986187843141784) (lf 17249018041))) (node (node (node (lf 1105927) (lf 3211553) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 116560715481146) (lf 1384489) (lf 1384489)) (lf 12027628456416746422278) (lf 9445746396616225063072)) (node (node (lf 10403094675) (lf 3408215) (lf 10403094675) (lf 10403094675)) (lf 12685025453) (lf 14832738507) (lf 130307900137643)) (node (node (lf 6789122479188201341064) (lf 1089553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 1531274456545771540) (lf 9372022478413690945710)) (node (node (lf 6509830175) (lf 11275477032) (lf 6509830175) (lf 6509830175)) (lf 1040447) (lf 6241820749) (lf 210015244501054))) (node (node (node (lf 7379454313395251101828) (lf 3244331) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160359) (lf 136352864600136) (lf 128105521160359) (lf 128105521160359)) (lf 1477224663142154308) (lf 130307766132901)) (node (node (lf 117108257235091) (lf 3375461) (lf 117108257235091) (lf 117108257235091)) (lf 91277957943850287122169894) (lf 6375989319) (lf 62129722662989)) (node (node (lf 120409073868947) (lf 1785989) (lf 120409073868947) (lf 120409073868947)) (lf 101716906541208) (lf 52232641372183) (lf 141303419347153)) (node (node (lf 3422855203) (lf 15302008932) (lf 3422855203) (lf 3422855203)) (lf 4228358177) (lf 69825498701903) (lf 141304291852512))) (node (node (node (lf 647175) (lf 3522871) (lf 647175) (lf 647175)) (node (lf 1400875) (lf 131955757547606) (lf 1400875) (lf 1400875)) (lf 8560262142083443769540) (lf 128108608659625)) (node (node (lf 47830836387863) (lf 3375473) (lf 47830836387863) (lf 47830836387863)) (lf 3288703017) (lf 62128917192783) (lf 1080994218401956012)) (node (node (lf 10805813397) (lf 1105937) (lf 10805813397) (lf 10805813397)) (lf 104466222637226) (lf 123709622509769) (lf 203416228479026)) (node (node (lf 29140078370853) (lf 123155503644696) (lf 29140078370853) (lf 29140078370853)) (lf 111063963566275) (lf 122610245099679) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 3162391) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 109963242962996) (lf 1368103) (lf 1368103)) (lf 125907840344261) (lf 123710025113761)) (node (node (lf 1187977) (lf 3342667) (lf 1187977) (lf 1187977)) (node (lf 7315234859) (lf 139653278580836) (lf 7315234859) (lf 7315234859)) (lf 1053962173398221003) (lf 9150634525732254580904)) (node (node (lf 101715094462613) (lf 3416479) (lf 101715094462613) (lf 101715094462613)) (lf 3959840803) (lf 5839167571) (lf 140203907735759)) (node (node (lf 12819112095) (lf 1884167) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 122610245001371) (lf 141303956185305))) (node (node (node (lf 581639) (lf 3195173) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 125356808634426) (lf 26940786647049) (lf 26940786647049)) (lf 127007083520195) (lf 7181459523)) (node (node (lf 29138736029715) (lf 3342685) (lf 29138736029715) (lf 29138736029715)) (lf 15906349229) (lf 15906513101) (lf 1071986469458493610)) (node (node (lf 7969822190145161576584) (lf 11274616837) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167217803412) (lf 121510599237781) (lf 1657386792662171696)) (node (node (lf 87046200935750735069642768) (lf 12483436602) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216705583) (lf 123709890977997) (lf 17249067231))) (node (node (node (lf 9887797121271134814212) (lf 3178801) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289445) (lf 123159530176596) (lf 128104984289445) (lf 128104984289445)) (lf 1477224663142137864) (lf 129757943210148)) (node (node (lf 99516339658901) (lf 3506533) (lf 99516339658901) (lf 99516339658901)) (lf 16040468655) (lf 14027448519) (lf 7315693645)) (node (node (lf 2214830107) (lf 15301910628) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 1540282755446259734) (lf 141303419314353)) (node (node (lf 6644097059) (lf 15704662122) (lf 6644097059) (lf 6644097059)) (lf 1441185969645944864) (lf 12913153249393488019486) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 3522875) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 15302606948) (lf 129204361732267) (lf 129204361732267)) (lf 8560262142083443769480) (lf 136904835915977)) (node (node (lf 84023517438318590189256710) (lf 3482023) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 91882494582086001678942224) (lf 101553310987325458780586000) (lf 69826572574827)) (node (node (lf 14832345237) (lf 11275395112) (lf 14832345237) (lf 14832345237)) (lf 104466155389082) (lf 123709622493385) (lf 2089191)) (node (node (lf 88253503491431971867082756) (lf 131951596797976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 46734412128323) (lf 9371954918370892693662) (lf 3178765))))) (node (node (node (node (node (lf 286739) (lf 3326221) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 116559507521576) (lf 99517413499043) (lf 99517413499043)) (lf 55531042086981) (lf 53332555735073)) (node (node (lf 1433735) (lf 3522881) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 17047437438) (lf 129204361715875) (lf 129204361715875)) (lf 120410416455883) (lf 132506789388457)) (node (node (lf 963857191877664902) (lf 3539315) (lf 963857191877664902) (lf 963857191877664902)) (lf 797232803100295312) (lf 132505178595529) (lf 69826438324303)) (node (node (lf 2214846487) (lf 13422362631) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 136903762026649) (lf 3080313))) (node (node (node (lf 172037) (lf 3490073) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 125356405981236) (lf 127004935774371) (lf 127004935774371)) (lf 8412670170696942895236) (lf 123709890896033)) (node (node (lf 1543675923) (lf 3375445) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 131957099724906) (lf 7315234853) (lf 7315234853)) (lf 6241787981) (lf 61030211084331)) (node (node (lf 101715631349909) (lf 3473791) (lf 101715631349909) (lf 101715631349909)) (lf 33538661720085) (lf 12470386349580669698066) (lf 140203773485263)) (node (node (lf 12819095703) (lf 16107233392) (lf 12819095703) (lf 12819095703)) (lf 103915929829532) (lf 122060489179290) (lf 884796))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 139650460008506) (lf 97318121824421) (lf 97318121824421)) (lf 8486430125394151096454) (lf 59930162274341)) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (lf 4228259887) (lf 1695823) (lf 7584194667)) (node (node (lf 120407194837147) (lf 12483338298) (lf 120407194837147) (lf 120407194837147)) (lf 170428463464470) (lf 120960776315028) (lf 132507192107185)) (node (node (lf 8264866511433774596240) (lf 14362001425) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866527) (lf 123709890928797) (lf 17114587327))) (node (node (node (lf 1417373) (lf 3473717) (lf 1417373) (lf 1417373)) (node (lf 128105521160329) (lf 136353669906516) (lf 128105521160329) (lf 128105521160329)) (lf 119310502125705) (lf 15638257831)) (node (node (lf 7822122132367603810436) (lf 3309933) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452263) (lf 16040714443) (lf 132507057873069)) (node (node (lf 4093878293) (lf 16107044869) (lf 4093878293) (lf 4093878293)) (lf 11584834534455803985946) (lf 14967038103) (lf 8892402629997261095088)) (node (node (lf 11476983971) (lf 17046683665) (lf 11476983971) (lf 11476983971)) (lf 5033730115) (lf 123710025195679) (lf 3293443)))) (node (node (node (node (lf 1204357) (lf 3260687) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 125355600674856) (lf 125905692598437) (lf 125905692598437)) (lf 112713432342723) (lf 1585320401323032608)) (node (node (lf 1695919) (lf 3342661) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 131956428636256) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 129207314784459) (lf 136905372803273)) (node (node (lf 18143619768329) (lf 3424633) (lf 18143619768329) (lf 18143619768329)) (lf 434227) (lf 132506252353741) (lf 132507192090855)) (node (node (lf 4228112411) (lf 14362402902) (lf 4228112411) (lf 4228112411)) (lf 4094074925) (lf 136903761928345) (lf 3080313))) (node (node (node (lf 1220741) (lf 3244315) (lf 1220741) (lf 1220741)) (node (lf 1035920284480454790) (lf 136351522422836) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 47833655337027) (lf 9445746397716005191840)) (node (node (lf 1812127763) (lf 3490133) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 139654083887216) (lf 12684992683) (lf 12684992683)) (lf 7315628109) (lf 13355938164705535279146)) (node (node (lf 119309428007061) (lf 1089543) (lf 119309428007061) (lf 119309428007061)) (lf 11363464594523139899412) (lf 46734814781461) (lf 8855513644349823500462)) (node (node (lf 1318945) (lf 17046757502) (lf 1318945) (lf 1318945)) (lf 8523341883) (lf 53332555767837) (lf 69826438225983))) (node (node (node (lf 110512261243017) (lf 3424553) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 15436677192) (lf 97318121824393) (lf 97318121824393)) (lf 1646665) (lf 13134568224772871192612)) (node (node (lf 83418980840616371454885892) (lf 3440993) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228243495) (lf 7449747535) (lf 7315742797)) (node (node (lf 102815008776339) (lf 14362001413) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 1761367) (lf 141303419347177)) (node (node (lf 1335331) (lf 15033171985) (lf 1335331) (lf 1335331)) (lf 139650795946142) (lf 53332690001999) (lf 141304358904033))) (node (node (node (lf 253969) (lf 3424567) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 125358687682646) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 119310502109321) (lf 132506789404901)) (node (node (lf 1677910035) (lf 3285391) (lf 1677910035) (lf 1677910035)) (lf 3288719401) (lf 8781650092566125297862) (lf 132507057823917)) (node (node (lf 10537361557) (lf 17046683653) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 119311441764553) (lf 811091)) (node (node (lf 55528088969251) (lf 116558433779736) (lf 55528088969251) (lf 55528088969251)) (lf 13356277955) (lf 140202833862815) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 136350717116456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125907840311491) (lf 123710025179345)) (node (node (lf 270353) (lf 3424585) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 128658162139236) (lf 1417261) (lf 1417261)) (lf 129207314768067) (lf 9150666052579048063176)) (node (node (lf 1261025489527685128) (lf 3539321) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 483379) (lf 8855446076609906966672) (lf 140203907735783)) (node (node (lf 6375858207) (lf 15033491552) (lf 6375858207) (lf 6375858207)) (lf 499741) (lf 122610379350219) (lf 16712016089))) (node (node (node (lf 73735) (lf 3244321) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 117660227125306) (lf 26940786663461) (lf 26940786663461)) (lf 12027664488512300269574) (lf 7181475939)) (node (node (lf 10403111059) (lf 3424599) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 15906480331) (lf 131407411765419)) (node (node (lf 7969714099905612644488) (lf 1187973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 1531270608053633044) (lf 1974385)) (node (node (lf 2214830105) (lf 12080021521) (lf 2214830105) (lf 2214830105)) (lf 8523341871) (lf 6241820701) (lf 1720444884026638398))) (node (node (node (lf 237585) (lf 3260715) (lf 237585) (lf 237585)) (node (lf 128104447402121) (lf 139651399532616) (lf 128104447402121) (lf 128104447402121)) (lf 12101424440460528091144) (lf 128108474179749)) (node (node (lf 99516339626131) (lf 3391845) (lf 99516339626131) (lf 99516339626131)) (lf 11879702699) (lf 7449731143) (lf 62129722662957)) (node (node (lf 837756402579759250) (lf 15033171973) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858458792) (lf 1540282755446358086) (lf 141303419347121)) (node (node (lf 6644080675) (lf 1884177) (lf 6644080675) (lf 6644080675)) (lf 4094042145) (lf 69825498701855) (lf 141304291786976))) (node (node (node (lf 385055) (lf 3359035) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 136353804124246) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7969930299079227113608) (lf 136905372803303)) (node (node (lf 5838675991) (lf 3408241) (lf 5838675991) (lf 5838675991)) (lf 62125695672361) (lf 53331750395977) (lf 1067481769849749676)) (node (node (lf 12684894365) (lf 1187975) (lf 12684894365) (lf 12684894365)) (lf 104466222637210) (lf 136904298930391) (lf 2089209)) (node (node (lf 55528357437477) (lf 125354526933016) (lf 55528357437477) (lf 55528357437477)) (lf 1613893) (lf 140202699612367) (lf 3178761)))) (node (node (node (node (lf 1597603) (lf 3227927) (lf 1597603) (lf 1597603)) (node (lf 2751782947) (lf 116560312827956) (lf 2751782947) (lf 2751782947)) (lf 125908377215173) (lf 141302345490593)) (node (node (lf 1319057) (lf 3178833) (lf 1319057) (lf 1319057)) (node (lf 3288703013) (lf 15705358442) (lf 3288703013) (lf 3288703013)) (lf 1679437) (lf 9150666052579047833768)) (node (node (lf 101715631349911) (lf 3359103) (lf 101715631349911) (lf 101715631349911)) (lf 3959840787) (lf 5704933443) (lf 140203907735727)) (node (node (lf 14966595743) (lf 1884295) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 122060556427466) (lf 136904835801273))) (node (node (node (lf 1122439) (lf 3227941) (lf 1122439) (lf 1122439)) (node (lf 1333091880732508196) (lf 15436562490) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 127007486189767) (lf 7181459491)) (node (node (lf 46730922074131) (lf 3162463) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488486564) (lf 14832738501) (lf 129758144315562)) (node (node (lf 7969822190145161560200) (lf 11275378728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366241058964) (lf 119311307415701) (lf 1657386792661942320)) (node (node (lf 123705863954589) (lf 13422362641) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705567) (lf 123709890977949) (lf 17249067199))) (node (node (node (lf 1286289) (lf 3211569) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 125358553464916) (lf 128105521160357) (lf 128105521160357)) (lf 114912455614661) (lf 127558718357668)) (node (node (lf 117108525703317) (lf 3539301) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 14966989007) (lf 7315693613)) (node (node (lf 6241361947) (lf 1884165) (lf 6241361947) (lf 6241361947)) (lf 34638710399019) (lf 12617996332616565440534) (lf 132506789224625)) (node (node (lf 3422904355) (lf 16107044881) (lf 3422904355) (lf 3422904355)) (lf 175926021586976) (lf 12913288357932668928030) (lf 3195139))) (node (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 1884378) (lf 102815948431523) (lf 102815948431523)) (lf 8560262142083443753096) (lf 136904835915945)) (node (node (lf 87421443301523) (lf 3359091) (lf 87421443301523) (lf 87421443301523)) (lf 97318524526761) (lf 101553901283135817486237712) (lf 62129856929871)) (node (node (lf 14832607389) (lf 12080021511) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 136904298930389) (lf 2089175)) (node (node (lf 88255274378863047984037892) (lf 136349643374616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042021443) (lf 9371950412022486253726) (lf 3195149))))) (node (node (node (node (node (lf 548883) (lf 3162383) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 117659019165736) (lf 125905692565667) (lf 125905692565667)) (lf 97926090784102505085681668) (lf 1585320401457348688)) (node (node (lf 1695879) (lf 3547567) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 125359358771296) (lf 129205167055019) (lf 129205167055019)) (lf 129206509478091) (lf 136904835899593)) (node (node (lf 963857191810515078) (lf 3252619) (lf 963857191810515078) (lf 963857191810515078)) (lf 1080961229026328720) (lf 132506252353743) (lf 69826438324271)) (node (node (lf 4228128799) (lf 13422878792) (lf 4228128799) (lf 4228128799)) (lf 4094124085) (lf 136904298930377) (lf 3080313))) (node (node (node (lf 303109) (lf 3522841) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 15436513332) (lf 127005338443943) (lf 127005338443943)) (lf 8412670172895966150788) (lf 141302345375905)) (node (node (lf 1812111379) (lf 3391829) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 136355146301546) (lf 7315365933) (lf 7315365933)) (lf 7315529805) (lf 59930565173291)) (node (node (lf 119307817394325) (lf 3506559) (lf 119307817394325) (lf 119307817394325)) (lf 1387141674136125476) (lf 1744981) (lf 140203773485231)) (node (node (lf 14966579351) (lf 16643981319) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 1810525) (lf 753724))) (node (node (node (lf 79790579942186610048679940) (lf 3227943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 117661166649416) (lf 92919941079177) (lf 92919941079177)) (lf 8486466154191170060422) (lf 1603340847750594628)) (node (node (lf 46732801187861) (lf 3342687) (lf 46732801187861) (lf 46732801187861)) (lf 7449485359) (lf 5436465227) (lf 62129722712109)) (node (node (lf 102814874558611) (lf 13422862408) (lf 102814874558611) (lf 102814874558611)) (lf 170427658059798) (lf 118761551593620) (lf 141303419363561)) (node (node (lf 1008894837821505680) (lf 14362484822) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105015844126878) (lf 995415378645057692) (lf 140203773386943))) (node (node (node (lf 1679517) (lf 3506485) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 139652204838996) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 119311039013061) (lf 128108608413863)) (node (node (lf 7822230220957683957892) (lf 3342701) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040583343) (lf 14966972615) (lf 130307900350669)) (node (node (lf 6241361941) (lf 16107217008) (lf 6241361941) (lf 6241361941)) (lf 11584825526706189451290) (lf 14430036119) (lf 9445818464107209818288)) (node (node (lf 93469629776035) (lf 17046839422) (lf 93469629776035) (lf 93469629776035)) (lf 5570601027) (lf 123710025162959) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 15436415016) (lf 125906229469349) (lf 125906229469349)) (lf 117111478853827) (lf 123710025212121)) (node (node (lf 927837191354318982) (lf 3211591) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 136354475212896) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 120410416439491) (lf 136905372803241)) (node (node (lf 18143619751945) (lf 3449251) (lf 18143619751945) (lf 18143619751945)) (lf 3959857203) (lf 132506252353737) (lf 140203907735787)) (node (node (lf 6375596059) (lf 1785863) (lf 6375596059) (lf 6375596059)) (lf 4094074909) (lf 9150593986187843240136) (lf 17249018089))) (node (node (node (lf 1351813) (lf 3277083) (lf 1351813) (lf 1351813)) (node (lf 1035923583082487942) (lf 139650057355316) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 47834058006599) (lf 9445746397716005126304)) (node (node (lf 5570256915) (lf 3539285) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 139654620758136) (lf 15906218155) (lf 15906218155)) (lf 14027432139) (lf 13355929156955920744490)) (node (node (lf 101715631349897) (lf 1106053) (lf 101715631349897) (lf 101715631349897)) (lf 1387141674136010772) (lf 51132995510293) (lf 9372026984762365821102)) (node (node (lf 2214846489) (lf 10201735192) (lf 2214846489) (lf 2214846489)) (lf 516143) (lf 6510321741) (lf 210015244632158))) (node (node (node (lf 6198790635083801870468) (lf 3457321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 128656283091016) (lf 128104984289447) (lf 128104984289447)) (lf 44535120453701) (lf 1603340847750348836)) (node (node (lf 86321931657363) (lf 3490145) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 6375989323) (lf 7315742765)) (node (node (lf 120407194820755) (lf 14362386518) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 52232641470487) (lf 132507057856721)) (node (node (lf 2617548835) (lf 15033573472) (lf 2617548835) (lf 2617548835)) (lf 1144019321196232862) (lf 69825498701911) (lf 141303956250849))) (node (node (node (lf 385041) (lf 3473719) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 15436791894) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128106595131529) (lf 136904835916005)) (node (node (lf 47830433718291) (lf 3309935) (lf 47830433718291) (lf 47830433718291)) (lf 62125695688745) (lf 1712209) (lf 1080994218402152652)) (node (node (lf 12684861595) (lf 17046741118) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 136903762043093) (lf 811059)) (node (node (lf 29140078338083) (lf 117657945423896) (lf 29140078338083) (lf 29140078338083)) (lf 13624713411) (lf 122610245099727) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 139649252048936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125908377182403) (lf 141302345490649)) (node (node (lf 401425) (lf 3457353) (lf 401425) (lf 401425)) (node (lf 3288703019) (lf 131956697071716) (lf 3288703019) (lf 3288703019)) (lf 981897982156300482) (lf 9150666052579048063144)) (node (node (lf 1261025489527668744) (lf 3187075) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 417827) (lf 8855446076609906933904) (lf 132507192058063)) (node (node (lf 10805829787) (lf 15301640199) (lf 10805829787) (lf 10805829787)) (lf 4094074925) (lf 122610379350171) (lf 16712016057))) (node (node (node (lf 188423) (lf 3277089) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 14631256122) (lf 22542605918217) (lf 22542605918217)) (lf 113812943986883) (lf 6778806339)) (node (node (lf 84672462880915) (lf 3490135) (lf 84672462880915) (lf 84672462880915)) (lf 12684992677) (lf 14027432133) (lf 130857723322570)) (node (node (lf 7969822190145161576596) (lf 10200743941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442524836) (lf 1531274456545656852) (lf 62129856946257)) (node (node (lf 6509830173) (lf 12080783412) (lf 6509830173) (lf 6509830173)) (lf 8523341855) (lf 12839366271999003951132) (lf 1720444884026638398))) (node (node (node (lf 368657) (lf 3309867) (lf 368657) (lf 368657)) (node (lf 101716705222821) (lf 117661971955796) (lf 101716705222821) (lf 101716705222821)) (lf 1477220814650114056) (lf 130307497435301)) (node (node (lf 117108525670547) (lf 3424613) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 7449862223) (lf 7584194637)) (node (node (lf 981871590655615122) (lf 15033475168) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858458776) (lf 1540282755446358038) (lf 132507057660081)) (node (node (lf 2886000675) (lf 1884305) (lf 2886000675) (lf 2886000675)) (lf 175926021685296) (lf 69825364418639) (lf 141303889133792))) (node (node (node (lf 647199) (lf 3391803) (lf 647199) (lf 647199)) (node (lf 10994736874783114616866) (lf 139652339056726) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8560226109437932765320) (lf 132506789404873)) (node (node (lf 5838659603) (lf 3441009) (lf 5838659603) (lf 5838659603)) (lf 7583703085) (lf 62127843418185) (lf 1080994217999302828)) (node (node (lf 14832378013) (lf 10201653272) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 123709622509721) (lf 2040039)) (node (node (lf 55528894308389) (lf 15436283928) (lf 55528894308389) (lf 55528894308389)) (lf 46734143692867) (lf 140202699612319) (lf 3211529)))) (node (node (node (node (lf 873787397950718084) (lf 3375385) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154452519) (lf 117659824472116) (lf 3154452519) (lf 3154452519)) (lf 125908377247941) (lf 123709890961617)) (node (node (lf 1450129) (lf 3211601) (lf 1450129) (lf 1450129)) (node (lf 4094042157) (lf 16108011632) (lf 4094042157) (lf 4094042157)) (lf 5167996997) (lf 9150666052578913616040)) (node (node (lf 119307280507017) (lf 3383707) (lf 119307280507017) (lf 119307280507017)) (lf 1482805) (lf 5704933395) (lf 140203773485287)) (node (node (lf 10671579287) (lf 15704342535) (lf 10671579287) (lf 10671579287)) (lf 103916332548268) (lf 122060556427418) (lf 1153058409375531192))) (node (node (node (lf 1237127) (lf 3309861) (lf 1237127) (lf 1237127)) (node (lf 1333088032240467976) (lf 128655343566906) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 127008023060679) (lf 1876069)) (node (node (lf 46732801122323) (lf 3211615) (lf 46732801122323) (lf 46732801122323)) (lf 1433647) (lf 15906480325) (lf 130857655943338)) (node (node (lf 1269787) (lf 12080021509) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 121510330671253) (lf 1657386792527724592)) (node (node (lf 123705863954585) (lf 13422960712) (lf 123705863954585) (lf 123705863954585)) (lf 8523341871) (lf 121510733455565) (lf 141304358756543))) (node (node (node (lf 1679505) (lf 3375413) (lf 1679505) (lf 1679505)) (node (lf 128104447385737) (lf 15436775508) (lf 128104447385737) (lf 128104447385737)) (lf 128106595147973) (lf 129757741613220)) (node (node (lf 117110136316053) (lf 3391851) (lf 117110136316053) (lf 117110136316053)) (lf 12819226795) (lf 16040730831) (lf 110016382146554406048989228)) (node (node (lf 2214830101) (lf 1884293) (lf 2214830101) (lf 2214830101)) (lf 33539064487979) (lf 122610110881991) (lf 141303419117745)) (node (node (lf 6644129827) (lf 16107315312) (lf 6644129827) (lf 6644129827)) (lf 175925887369248) (lf 123710025195735) (lf 3219847))) (node (node (node (lf 1433745) (lf 3375425) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 15705260138) (lf 129204227498147) (lf 129204227498147)) (lf 1663051) (lf 128108608430249)) (node (node (lf 118208171532435) (lf 3391859) (lf 118208171532435) (lf 118208171532435)) (lf 132503030849709) (lf 101553901350691461298487312) (lf 62129856929839)) (node (node (lf 8117414157133615939732) (lf 12080701492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124085) (lf 123709622493337) (lf 1892567)) (node (node (lf 95119098552483) (lf 139648178307096) (lf 95119098552483) (lf 95119098552483)) (lf 46734412161093) (lf 1843297) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x272a307cbe70c1e020403e85fb0b7217f262fc5cb18b52f9e5f389e70b961de462f4c738da21e8a479c739123a247c4794c718e621ada632c7a706fa0e046324c6f861a0c9a636c0d9067931ae1ac833a87a70f4c3044c6986aa037c1ac4c67963630f2632c3751375318e337873098c31b043234c5f98b6278a3f5cc590fd61e1262ec0c50655316627c860690db243c4364bdb97b61e2a307c60f00be01742e485df0b8d183e040807d18b2183c2fd4c5b8f121fce48487f3123a2e9262cc05f00ba17242f185c698af22dc468887098a304b409080b691fb1fcc47e8772976b22cc48d88fe8c1f183c4e189c7185e278c628851b0b96169c5da89af0f1230dc4844bb5813a026c09a80b90f122ed46184c5583721e2430487eb8fd6243256fcadf186122c607a81b90aae22c43f988c90c11311e28d80c5188e30c2629c1b90c11314607589c3138e146c2e58c2f189a278a627c51b189b2b342ab4c4b97422422624c65913a5311e61b88a4988b1fcc4588556987f30fc1944c4385f21cea620c51b0a6130fe5d0885e987b1bec3d74c3b8df21eba61cc6c90c9130de3f988b1186b03d42ab4c33963e2c22618c51b0a6530be3bb89d6985b06c43054c2b80b6120444c87fa9853146c55ac773156a1e2a613c6350c91309624c859c984712642d24c21961e0cba442cb1f0c911fc63f88884983f24743f988d30c91307637d8c1b8b9e1eba60cc0f5135d305e18a8344982b13e439c4c1389f21cfa608c0df0679303e2008646981b0fe42168456981703d4604c3a90689301e2d587a290d3147428f8ad0903f21a448f881e980b18d4601c6c90c8d300636487a497ff0df43d24b1186862c444364bfd87660d225fdc63517f31b0c32344518ab2114408947dd92321f7256bcad700f52fde151829d853a0f5a5fac77b13cd2fce07a855897e30a8c14e83de97df0ec407c830d06892fb63648abe967f031459f4beb8372182a5f4c37f07b12f9e2f889ca97cb1fec02d4be38b9618ba5f0c9e70df6277a5efc51b018a14ca5eec4030c8d1f6e16582748fb31f6c3ec4bdb922623642994bd987221e9a5ebc0c506512f5636287a291df01ec384880f118a23ba44cc91711310e861f784b1084d0e7e1d08065073d2f4e3f9891d15852dfe2868b7e97a312ec25b8658979f12f42104bcd897a109a5e5c045022d2f262c48630978f172c5d24bc58ed62f0e16d8760976f2edc4a44bc1914e14d244bc8fb112d2efe3608658977b10742a54bbb92c21b244ac4bb9858e0f725dbc789168a2ed6595890a97670df43d34bb187661ec25d7c41d0a8d2eb63f988b10aa921865cf89688fd31fa44308b0a97570e441eb4ba98b9e2e92432c865065d2e9e5c1864c974b0ecc3d94ba39626155245ac90f11692b7e56f85549743247c4584b9f8eee25725cec2b706752e6e17c8242917b03d445e4b99841e1a1432d4b97804e00941868b30972b083c34286e10cb52e4e1c0836296e7132c5b948bd929a1dfc4ae4811922e22f23f3c07b0fce20423f1c80d0fc6230c2ed4b91870e0d8a5c7c4f90c152e360a985a497170c341954b8982a60dea5c3c6eb00d52e163708764909b243c4264b83964a234a5c0c41d0cb12dfe375876a96fb173c3d94b7b964a23225bcc2e3011d2dde454860d0fd71fac466482596e222023f7c8250fde244c3c44b758ba6182c5b9c4cd0f5d2dc648d886096df172c5b6cb1b0f5d2dae44988d5923623525b4c91316cf23444124b1196221ec25b2c37d06e92d8e2e18b61883215025afc869123e21fa5aec7eb121920a648b882896b72434487888296b3220c5abc7eb121a1e1a5aac1a907992d4e3d984d70f6120ae48c882a96a3173c5a7c789169b2c9c3d94b4b8aaa13543d74b498e021eba5a3c7f3123a1eca5a2c029004a2cfa5a1c71b0a0e1d9a5a0c41f00d52cfe28d8534909f0e043d347ed8fda213a59ec5ef0926169259dc4130a812b2e565886896732c3c1934b37892a169259ac5b90b3d229e45387e91667242c3c44b318f16242c48d8861065523663f788ac915714d446c88fb11552cbe4568b2d91a2219a595c91b114d2196573886496531e343d88b2792122c9648f891c96471b444ac4b218c962c7e57a878a963b225c47d891096372b2c48e4847920e211a58cc36110eb1fcc43a4b17804e00941954b15883a11f2589c8b51623243c4914891920e2242587c78b15e72bcc4304b0d905e2156476885496170c3c1c383269613100c3254b07858209d2582c65d0cb612fc376806a9607197432d84bf08412c0614486be95ff18d436186aa95fb1c3435f4afb8c6a1b243544af9896a0abc0354af7896a168a57ac8d515e7246c4854af18f0e2a3a55ccab900152bbe05c853295db07a432f4aeb86ea06a42cf4ae982a6167a573c7ed11b12b9607a834495bf2b7c4584ae389821ada570c7e910c20ca256fc7f311492b7632f86590d12084a56dc6b90d7e0aec25a806a95b30b8c0f34ad790122b5602d87df8fbe1ff23ecc7d900152b4e24a86bc95a3002c02d87d9122e1fea567c91f10d12b265648806959b22c4565c7f312121e12564c91711392b1e2498ac58bea1672561c3b90f612b063688abf87221e9255ec4371577123c1f94ab980f61f7448c8808956f202403d4ab591fa247c4844ab387de1ada558c0df0a8d) (q (ReplayFast.packedGroup 6 0x7a480c977003d23fe4ce801e91db266400f48d192f6007a462c983003d22de4c8801e914725d400f488792e6007a042c085003d020e041801e8087010c00f40418082007a01ec03d003d00ce019801e90fb24ac00f4087810e007a01fc03f003d016e43e805a908321f4420484b90fa212a03dc8c500f5002e462800a900323b440047e591da1f923f0c9070fc120f6483883c903b241c40e4817920e205a3fcc9070ff120ee48c883a902b246440a4851922e2142421c9171085206e48b881a901b243c406487b923623fa43bc91b10ed0b4e44382d290b3221c43d4827910e209a407c8d1116d1dce4828772901b24043b9480592061dca292c8a30a490b4e42c82d280f7203c03d4801901a01ea02dc80500b51ffe3ff805a8fcb200402d400b8fca002a3f0c7e1001516361a8858c99d70d4467540fb806e03ea17dc09705f506ee04a81ba8197009406540cd804a03320fdc02703f507f601381fc844300e41104435807610d2219c03b086510260148408880f00a420344fb813213ea024c0230091011e011804689ff026427f44fd813213f2025c0230095032601280c89a7f027c69f4cc5814233125c2c66d17092f3e0188bce979b00c45e645178142145a225c0430895110e0218442888f010c223444980861122222c04308891096018842480a700f4029451981421462288c0a10a21145605085148a27028428940e3805a038a072c02d01c9039e01680e6860b027c1824309813e0c22185c09f0615070e04e81c2839302740e4404f807a013a0e5c09d0395014601e8050960f0a5c5834101807e0402082c03f0209040e01f8102845f0104117422b808208aa083c03f020d1086018842081d300b40744307813e0c1a10cc02f0431071e04e81c6845b01041164231808208c2213c031084d108e0188422885300c42144215805e085210bc02f042d084e0178212838b02740e24cf5805a33d2659c4b119650e8601883a09a831dbc18b81fb0c9134fe15483069a7b05f42e48d3b80d20e9269cc4930b3934de24986bc9a6b0e9c5944d338bde1672698c4930d6d34be27584dd0ed134b63b184df0ed534ae24987210d6d033e067817e91f7124c27648e191f62382694c3bf0f61349e026813c9a4b24245928c3c9a271acc2d148df864e218e48788629013246c46f47fd9a2a1c1403d880912321ff468986cf0d9a016a691c27905d1348637386b70962196268fc1a306e9347637186e500d5346e0b387a6900f201c03d4d19855e0a3268bc4bd0cbd102e22c845b07c6102a68ac5b107321e9a689c7a50f460e641cb85af00b5344616882cf0685343e1e08d0d8baa1eca060c0c107320ca2685c16706511f8e3f1807a9007016c46288029a131cec47bcb5711ed341e5308d058d8a1e92681c76309761da2479c4f911e6306a680c5af0f451f763ee800a8fbf016c3ef885c99ff016c20387ff1117241c4454cfd858a0b0c1a14cfb86fa0dca67cc0b9065133de3b88c348b1b1a4c2c6879e99e71be43d68cf299eb02cc0b680e699e7156c678c42b0cd533be026813299db07941b94ceb809a163409d4ce981ea27b2673c2ab06e533962e78b6c95932b2403d4ce385120dca670c1e9064d337e208865899bb1b1453041c5832e05ac0e24cdb8da21e9266cc9230f5d335e20d8658970f0dec1b9816f15b51bc63768b868ddf1bbc03486f099ab19243278637080d0f2e18a83b906c50f261e580890791233646685b11947328c3d34cd3878217643d94cd191e62b0a667c2e105193336264855499971b1439c4cc986760cdc0bc80e4998f0e0451f4b03960600c432e4cc589761442661c3a9068523fe47f87729983113c3034cbf8406196a5bcc04116f132f6180871d0ed132ee01680310a8d32e64c8808e8adf15bc2a24cb79352023a65ac6351539201e48b880699670fbc24c4bb58ee62ed42aa490d805a00c42a447fb93ae2fd44eb8c2f13c6274c64d89cb0b4e1fec4e785b91386146c4538403137e1e8c36889df0cee323a3fdcc2f13c6274c64d80911262169c2e78785121a243c46689230f4e1e8c303860918362df40b082a70da21b2436d8b7305a2016c38487fb11d3245c4744cb1861e0c9a657c1b907b132b636487a2923f31e43b2491d923e24745d44cab85f21cfa654c5a7109d329e17c873c970b028404f870d170922a648788a891af243c46b4823921e208a44ac90f1129326e64d89c6994b1be45d84ca382c21822650c86d068921ce4438872993f0e441944c9d8df21ae264dc77f13ad32663c28c97921a243c64ac9231761324e1d383dc992313e40dc860c964f2c9c3d74c8f8142027c36086c90eca1c344ed4c8d8df21ec258ac0a101362c5247cc8fb11f12cb610786730cb922b64568b2d0651229e453853099171b0c6134ba397461eba644c0f5186a0ecc62b8344990f19cc32c480b901601ea642c66d0cb1233e46888ce9847006c0a98c2299071b04640c5a70f4531fe1be8c7698fb1b0432d4c778b4e1e9a5f3c3870f4d183e5f389df0c1e169c040807d00be017442789bb0f461e9c36086c506fa276c63b87c10d6e125c00d81570f8a0dd263bc59518cb1f0435b4be78c1e2f9c2d3808100fa31dc30987bf0bf2165c6324c7b81d602da63bc5a70c1e028404f8c770ece31e636087a298ef1c544eb4c758b72) (ReplayFast.packedGroup 6 0x1de452b4e418ba61754187838717ce1e942d78b1915aa200c55b88e51c821ec4491892110c621dc71283629c830c3c1c3870705961c0c1b086df10f2218c4c14b19861e2c6271fc9c1129229943c38e3d861e0e1c485890916e221dc5928be71a2a0d8c3d985af0baa38926dbc5af1b6d38ee06580a50a46155a71cc4f10c1538de3538276917b009401188bd022538d624685109c6710743304e318a8a2992717c30f070e27844e08ddb13a2024c04c8789121624445b88897065202e42a483f5083a26f622d89bc9c5b10742a04e2b99620e0c714c1eb15a1389e20b85409c4b0c3c1c183290fca029c41781409c4733e42a24525800a00242924e21961e0e0a6f5cdeb1c2a2a4270fc1870c1137ae1dc8e151c3637ac18783871c421ecc491892110c622d443b832917ce0d8c295818b0aae387a710c5d91c3f1de45354deb9c36282c70f89cd12aa0c3c1c38e211bd61ec2710c30f070e1c0c1658a8d15120d8433a887910c632c44c187a503d231f45434e1f9416264c4aa89cd1c330c3c1c38e1d16a637ae491892110c621dc6f5838317ce0d8c2d98e1910522f9270ec30f070e201c5f387a50b6616d45f28b1987060a6c58c885e9c370c3c1c38af11216242443b8b250f4a0d843d886c10d4a09cc37c86b9151538661878deb065202fc0a04b4b8bae2d2a70bc4d50aa938562d58be69c270c3c1c3890b12122dc443b8be70f4a0e0c6588deb065212b40f580bf0a562f943ff87e111fa20a4428863b028209dc1b34df98ba637e21fdc80707f62ada708c6351451383e51486fb145538360758c169c1702941a243fb97ca0fec3ee4e098c7218dc3ee4e078b9636820adc37f075a0c3c42f886716e221d459288d911020d8c1b087b10f660f641eb818f0596135c0ad82f3100e2adc3f3883117ca20ac46381bb0282176c0628523186212a429a4e05951a1bec5454e0383ca0a2a6f7c37f1bdd380628d8a769bff100c298876d161137f616382cf047914761658ad687f714741fd8530903b0d14688881d01f537ee1fa865e9bf32dcc3034df7827e167a6fac4030c9d2c360a08b0d04ed37ce31a8a709be3147431d880c9bdf03146578825904a0ca26f6c27f0d71328e28d85568b5b16b46514deb861e0e146f4c0c70651379e00b80130081379602282409bc71b846ee4de18dd2197a6efc04508b53776336865a9bb707dc5878cb09bb323546ebc1f70c9d20b649487f1124221dc4918863061e0eb41bf882c9bab138c659485990b20d8a6e9c7070f61374637d8ac290b321644944dcf8cde2a221c1c30f07053736195852d8eda14b43254dcb89f2329a6e4c5a718b1371e28e851f0fb116a62d48db6886b0f8c21a4dc589f21bec39c4dc393aa266c56b4dc18f0e2f4e5e989089b7f0dfc1944dbd89de181a444c1b1100e22226ddc92316ba36e63c28a829b6f13d43034db58cba196415c82129b672f442884383870607cc1934db18cde1a046d484f9153d2eb65d689089b5f1fc44944dad8d02196a6d5c2f907ad36a63378687149920b61948363195e0f640ad80a70306050406588171059369e1dc83449b4b295417c8c129b47105c1f94da18f1224245928d4e9b3f0bbc39e4d9d961e260a6c8c3151b21366e2568be49b3313e422c4d97813202543054cb9939632e26cac30f10f5364e1fe8432903b20744054d9190f624826c7c4050a6136365428a790b9e29a26c5c3150685362613d86ba9b0f1374273847a9b0b0ea46c1c38107ad36061448b869aff28fc6bec3a906c535ee233846b0ec935e64768c01120d35de07a855a9aeb068c0ab4d73808a090a6b8c6f100d6107c32f4d6f85c20b940f34d6d8512347435c4d6b9a3a1ada6b4c08d09c61afc4a9828a9acf139c27183f29acb069c0824d639a9e27aa6b0c4dd0a2d357e273844a9ab335646aecaa90d922a6a6adc1a302a935665548d511535355e65a8c029aab0e046004d53920e23b46a8c6350c8d35066a08aa50d922a5a6a7c3b90f65353627587311a9702242fd4d49810e020c2fd4d478e8e1d3435b4d45883211d26a1c1a7020d014e04d80529a831b143688a949a7f05542d149ad81ea27c24d2c9a5146d26a62a3817b0a8125fe30785bf12fd26963d283871441268615486b8933b0fbc209898c92f700644bd499997ce1e8c3688a24932b0e1c66d499180ce05522a8c551068d263635b89530ded262635c89878cbe25160f18944930707dc585497f8b2a17044a9806a92f703644bbc33b06720adc10a4975892a12342ca84230a8125ce1d483d692c712541f949538d6e0abc35f49458556084a49ecab3083e125c35b4935861a350200fc967003d24ae4a7892a9237252c48d491992ae246248bc96b122d243e4b7890e920f258c4834905928e2412481c9411205240649c890091ff257c47f48ed92b623b2468c93d11a123164a288c4916f254c45b408f926a023a451c9351145221e4998886807b00ac01e4033925a00ca43ec02110f924be16a8d3e80a700ac029404f8056013a028c02b00a101260498048808f024c023404b8126012a024c0350091011e01a8046809700d4025408f925e023a00bc017011d005600a808e8027004c047401f934a007a495c98d003d246e4c4801e9233265400f49179352007a487c9ad003d241e4d0801e920b261c00f490392fe))) (q (ReplayFast.packedGroup 6 0x1a961b086a50f610eee4858be7070e1e945b88385077a0eec7098e409c8b0e1c1878eb307721ecc491892110c62d7443b8be70f4a3a941b083630dae1b140ae830f070e39fc585878703d627847224bad8f0e146c5d64ed788be0fb42114ed39da62ada76ac5b90a893b4e70488fc9da30fc427084429d9f146c61a4c8b83ee322a597cb2f0a6917a661e8a9c8bcf17a42f38de69d9b2fec765cb8318793b2605c8534900b2b9c4024e7d813239f2763c3bb1d8b1c0c3d84ec388062fea760c1730c65183e760809d0142183c3194ec1813a02843184ebf807600dc2ac4ebd8df61ec275dc4fb1d73016c4504eb7875a393475acdaf0f653ace6d08aaa9d63260c53d4eaf8af616e47164ead9d4a3aa45f28eab8b5e1b5c3d14ea98b623a9e1c587a6836313e462c8db70c1616c40d84ea587123a8e36c87a49d430b1c16782409d3f0a943d24e9d87121e9274dc6cf0f493a660dc83dc9d2f150474ac3ef1d2712c42114e918b3e3a3e68585489d1b0eb46574e8b8ce22e02744c5a70a893a1e17c89729ce71fe43ff4d179a2e39ca6fdc1e91bf539ce32f865b0e8e1a0c729cab3084138de2168e829b9f06dc0b386089417107428e49938172152228ec56d0a8103ee05280fa865b15c42a2415b8c6e222c20340018a3a0004505832d1b9e296c4aa89cd070e264c3d286c102b6260c5858a8703d236b26e7c3ad1ca50cb6000851d14162a341dc8e53065a1ec437d8a8b0df20e1c3d286c10da22a1c35c8dcf1ce538760c78e1c865b296c1c389cd12aa0c3c491892110c621dc5f387a506c60d8473385b30b6a1b0436286d104e629e43f2880315162a1c417885715a61af42468e7903d20cb405f852b0282203403a81df83be38da729c5271ca53a1643183289cab21dc5f387a51cce0d8c36b8e4382ba393a416c80310ae0e1c1878e54800300044168e15140920b6000851d077220b45be8779140d000628e8001077238547214e798cb6197c34384209c8b200c71288571c8939565858e551cf1000628e852707720002741c5210aa93a0617a86d90e7539fe0128027065939f604b873c9cf709cc37c870304ee215c40186b913b139e61b381eb04ed20b6293882c9cef146c2aa4e69875a39361bf8daa836306c456b4e3f89c21262578ce690b39147628e8af09c5f1b8432c4e1b855a1ae2578ca8f15e238545324af1951e38bc50a451d8a3a264c4aa89cd141638fc52d8af11c360ef41dd8e129c7f149c726451d963638fc4bc893b13620ee43d98b530baa1e1c68a838717ce1e942d7851c9c7f385471783b91c7d38be68a8527077238ba73ac9450d7939ce4a2865a9ce306141a24e6f90a209da736caa70c6a2a62735c37f195d39a60d185a29b33182c25286089a1705b405980e2930b21dc440443588b210d422d4035807600d46cc8984870b0c3c1c28d0a9ccb12b456a4def861e37ba72ec2730d7102ee05d8a2f14463974491892110da21dc427831507723994733c3890f4a0a6c1b04e65877216c42d789b5127e2f944148315068a062c5c94d9f8e06367a731c0eb1b4f0c546d34e61875a37aa72ec0bb1cba28ba72fc4a715ad0c761b08365063a050272eca231a9e173c72dca1f0efe289a72cc4af0a2137ae1c08cae976b0ffc22d4b0f936e004c00b80151205208e2d58a5888ab05dc09e40bb9bd6208c50b89e512da2a4418783870752345405d885f159e21d41b1836117ce1e9414d85af0fca20bc1a2818b831602b40a040bb94ce2c3c5578387061e0ca405c8d1513ca26ac4b68be70f4a169c2d7856f0a8a152453b85850b020fd44ff8a55017601147158521085a11541c1880310ae32c40f5830f06c60d847128075031e38dc5da4b0f961e2f9c1c3830f065202e41c18a671bb62a6c68a89e512da169c2d78b570a921ffc43c841d102e0d8c3c48a551c4a029c489818b0306032c5b380450229395e278842f08b122560c881870229115643c8895116a115430085549cab063471248239bd6208c50583b91ca727344aa8e51861e0e1c5f387a5095a2c64727815d02ce0d8c194886310f1393e2db87e5117139361c389cd12aa0c3c5f387a51c82392e0b38e49961e0ca2720c4ad0b6e22ec710805a904737ac1dc88231c81391e00a88d09c8324ec4d8830f070e345472087b312462484431887719620ca45f3836306c20a640e880a70b5e1ffc40187e5107a215c41781fd02823004722c07504ed39062e78a070ba6175468a8979127626c41c38be70f4a16bc28e87890ef2285228ec30f121624245b88877164a32c41b087b1054a147271ec015122d208e68a8e2f00033454187838717ce1e942d78b1900021ecc4918921124e208c4318877119e2c5c658832906c60d840f580a71b2e2b543ff88031c8900063c185cf10c200043bc89c4800317541c387a516322f9c2d78d15061e39043f28001006e20bc1a2814110d621dc1b14e2f861e0e1c5f387a50b4e16bc58c8e2f1c7a391a722ce25113e205c42b8e449c7b38f45cb89689c8f1ecc4918921124e208c4318877119e2c5c658832906c60d8456a8be50fca07ac0538e25113e214440c8e4580ea01dc0c58183019609dc362860b022a011427e4e3d9c7a39043c489a69c8734544e08949061e0e1c72187b312462484431886d10ee0d145f38363031616bc7124e438b9e) (q (ReplayFast.packedGroup 6 0x7ce499892d004207cc71441ef861a11444a58011001e003448b80c11272018c2c4878b12162dc41c789091742244444b89470a3624cc4968021176a1fd43fc8807085e15542ac84cb01ee114c1ff83f70ffe1f741c681ef064d0e3e1c78de8976b1e2c4858b2b07221e2c485891116e2225c1948327017e24cc49680211cbe1f740f581ef008e2ed272fc93300420fdc2168c4108a6115c2528f4d008d31562eb842f0aa92fa61d9830d1e4d2ed656a8f3b1769018e008800f001a018c48b47a987522fa2031c789122a1fc44848acf018224e418f806300c200b40158011001e00341d283910f5204d40d683d9076625bc5f8c77b11fd1ea62a6830d0022003c00680eb020e067c1a281a507520dd44624451818224e4008800f001a15fc78d88c28333066408340c1801a003c008830d08a2245c060894b07222162060c0c11e5a255a060c011001e003422889170f1224543f88913119e242c5b881b90bfe0c341c880c1064e32bc5f883af076224340dc8933125a008462a87a90c1a132c72f4ee78b562f62228c451115b24345ec44518ef2253c07a830d072222b42be85871296251c062851b1dce0ca442f886717422d9c22848ad801a003c00883910ef2253c186802d1ea2169c4568f4f123522b606288ad17bd3d461c88779129e03d41868031005a152c4a580c5187e0ca42e5885f10ce2b3c5b3834502220ecc0d6896f0f9618b27a7ced5116d3d360f98ad49e971c144034f4987820d140c987b29e8f1b6c6eb84a90f453d161cb8ea298971e246258558921b24344ab4f438b661e8a268c4d107cb0f9424045d18ba2387a7a0c5f70b393cfe5d9833c9a1b0ef46864f3d87ba05841eb4f3b89461294620415f9e720f640b1815f18613ce60b4816518613cde38085d30f5d3cd61788d110e753cce1e08ab68777175c1dd4f3187021e92797c3870f4932ee2b88cba9e5b0044007800d006200b478d85489e5702fc1944efd806200bc77e4f29877e3c9e68887b09e4b0a1c35c490d8022003c00685a70b56243448d4f23974a2d4c3f14f2187660d0a78fc52f06553c7663c865e9e3716e445b4f19843e2ada78bc1a903460dda047c5ed011d3c560dc8f1396b20f62788c6370c721f62597c1f708062c24195876d165d3c3e04584449e1b1db429a4f0b8c5e1e6c3154c3f8a36031461f8c349e1304f409c8199038d3c1e5bd8c589e0b0e443d44f038da2007a780c40507fa2b4277fcbd912053bf636086d10cbe256a77dc4e30b453be60ce81c69def1b741c987a89deb15ac2a24c2783f2309a779c6e90dce01aa778c0f70fc13bbe06f83389ddb019c03286f49dd70df419e48738d1a11f23b9c8730ee53b6e1bd8373056e3b6a774c14b0b453b9e28d80c5115a14d2772c50f08f53b8e1f6844a9dc3143c3194edf8eee2a8a76ec6f90ec53b6e0b783a49db305c41bc4ae195c221aa75dc3a914893ade1ba837b055a0e9264fc30d193d3ace1ba82ad06f539fe47b87389cf7065c3154e6986ea0de416f8d189cab083c32d4e518c6a1bec3238e499886235447a4e45868a2c641d888069c8312947274e2b8f4a1e8c1ca8393094a3aea712c76f064d25d676a85b91a16167c4ba85a29c4318a4319819d0385201640286469c33273c00a80131231384e31c8311101932861cb86dd0f4931f631c831110f52e8e01d8ad5173d04060cf8100973f134c5a0c195156d2c661a282cd068d2776290842d0ab126f62a2854702fa2d024d8c6530caa130a4d1c4190a3925e600a8017007d24ee29087dc918700b4018854a90eb107c64240938132024c4de418f81723922039c0bb0006284c1dc882d00e62d3c4bc893b13620e1c1878be71d4a16cc2da8ad516ae21e449183631d8e2d4c0c78ab690b30314724407380e620b650a8777141d0a660e8829904ed01ce49d89b10bfe01cc59943bb8e0210bc5d1407983aa07f2001c0bb077620b44d183b9000501ce1c3830f1ca9000e58c89dd173e000c42f807280072f9c2da8ea50b66200c42b83870f4a1b141878875164a384c1b08ec7000609da039c9dd17ce16d47528b9f0b661f94461838700e60c3c2ff83290a56328471288590bb60d8c01d803710f201de45a855880e701dc03980791c3127765cf89dd163326541c389d113aa19bc734888310c62c2c3d281e918f927762ff8e50934720b41dc89dd12ca268c7108387061e2f9c3d285b30b6a2c644018ad511ca38ac36f898310be21d4592836106c61ec45a9818f05962ada715c30f0d4a218c6f88329017e38aa352c87912461a92710c5ff13ba2594728482d9d6e20b270ec5ff1c9d20b61c3830f0bfe268c4b289dd07721ecc491892110ee2f9c3d28e6706c60574256880311ca1ffc4318387061e260c58583290dbe07ac05387e11be2393a1ddc0bb1c8a0ee41dd882d13c2269c4b48387061e17fc5f387a51ca21b5c2da8e1310be2164650c18f03260d8c650887890b30e1c1878e191c4a21647634e13870e0c3c43a8b2506c63b1c5a98e1c9bb71b4439c482d870e0c3c3c3890b122224245b8887711f22c945f387a51d4a39fc1938ec7070a1b0436b86c503d620b41b08e7b0f6120b61c2830f070e39fc3d68e7d10590eee1c3830f0bfe2aac4d1896513ba376c3c38e21121624245b88877164a2f9c3d28385095a200c47286df0776) (ReplayFast.packedGroup 6 0x152432b833c9eab143c2bd8628981f1b6c60744f19b6e181c30484f102c22b5a7a9c5b91de93d463d38f4f8c063c4a7a6c7b116a600b41638ab69e5b19e437b4f278052009c3274f0d92de0c5c3f04efd80b6239c36f4efb8c823892779c0d901c2055a741cefb0b3d397e4d78015002e004c4804e57861a0d0a6f4c17901c5379e53783451b3703d44fb4d8188d62f3a6bac2f715ad179e1f18e82801b00342f34979801a25e26b8c00d1de526f600689bc9adb00346f34d6b801a35c26a4c00d1ad934760068d80810b00340424cff801a3522664c00d1ad525fe006897e81070034041403f801a00fa043c00d010d010600680408087003402146f1801a1bc25c3c00d170d32ee0068d1c991300346644af9801a2be2582c00d16092b760068adc80d700340354adb801a2b6a635c17d02e20dda5dac87b0f4634541f385af0b5633fa5a0c4bf08452ce60dc80b907f12cbe58f8bfa95a3160c07149678b0604d24afc4b1092d256e159830692af05bc0aa494f85560a2a4a5c2ab067925061868b389273132c5a049338a363222496c6fb1761230e2e786069157070c31745cd8e1a19aa269c55909a6155a22dc0f30aae0624088445783ea07b456843fb83e20c4419543f981ea04420f7c51b018a07ba161c7231e4908fe0228ddf1976115a0f7c403115607ba11dc11504720f720f7c1f7165e1dbc58441d987f218dc32540ed876e2b5a030c5ab1881011e28d855880631674017c4eb0d6d00b60c381890f6500ae17c878716b60f5a010c3f70a69003e166800e802307640e78326801f0b0c1eb400d8022003400788ff0042256c6ba8967006200bc336865c80430044007800d03de245c6ba896700c2011c4a0802b005e1e244848915159e1fc44af83d707b20bac11d89051bd2253c010869108b609c410d834b1cbd00860308011001e00340f7891711861e2448a87f112be0f6411d89051bd2253c4848acf01da0f5c5da82a11226233c5d0890b165624cc496802111a200b4176894b18d60fec49c858912ae06cc11f880b0ffe173425384ad0c0d08fe008800f001a07bc48b878912162cac4848acf1742018448a87f112be0f645da83d7054208ec48280ed1bd2253c46882ed005a252c63583fb0a3624443f68047125a00843fc88170092032429a864507fa08fc10e87e087f7146c0308933125a008407a81af186a0d242ac84d3043a201c6cd83fa9bd3230c008800f001a15e42b989010372255a076c0610022003c00688c306320d1407680f7127215e44954c6b8022003c00681ef122e230c3c489150fe2242c5958061036e057c4ab8573125525be18c851f10f500b60f788c3008e2504016802f0b0631aa22dc02b005e1a44135423b92be1e94008800f001a07bc48b80610f1224543f8895f07b20f5c4848acf1222225c48588d5008e24cc4968021054237a40b184ad0ffe2f9441e896f06920d0c0c2876f06320c5c3f083f90c9607ec11d82ed08b6115c264880692df24cc6f484ad00420184008800f001a07bc48b8789122a1fc44af83d705420f640b18ad5113e217448888971aea0b0c4b782fb129608e4201845b08ae181465dc4c909fd25be499802119762b5442e802d005e011c4a0833b1aea07bc46182c305f608cc1ac857f12de06cc4ab4cbb918606dc0da89570afe24e24b7c02d005e011c4a0833b1aea07bc499892d00422f9456a88071066217417d823304720d640848cbb0376395c4a7495f808e2504016802f1dd5243630684cb09f90e3e2018f0d17b9023e10d834880c3011c4a0802d005e3bac006800f00220ea446283b312de0e9c030895f12ce3bf4387890d0f9a023c3e4838f08a1023e3e6808f0f913bf6008800f001a00c40178d790cbe2f8e36087a490e31e6419d480f808a21ac43788711656225c5b3880f1882377c08a8ca30b4e13bc0d68be292bf3bf43d248c3808e2504016802f067a0df43d38047128200b4017833d06fa003400780111186257a78dc1510b3d230e2d388c3129616cc2da8f1b12de0ecc499892d00421e1c4848915164a1fc43d287b116a61ecc1ec83d7058e06241508ad69e370034007801117e1397e4808e2981ea0d226f4c047128200b40178f3e9aeb3bf45dac047128200b4017896b97fe0cf2047c5eb011d257e4b589478eee23fa48ec789123a24221c6c3c306e50a761c6829d064d22b62b88546808f011c456490d921a1e9a060c83d03f9011e060896f001a004400780470efa24aa060c00d001e00441c880c11272011c4958577061a24cc496802d00560ecc4a3834501d604d40d683d9110621fc4318b2506521ec45a98f49014a20724a3c391126624b4010886b10da2dc44418923157e2f641938bab07b21ecc3d88b53054a12b40b182c703122b5a41ac8470441116617383cc88a30a1c1e1837a871f178c6ba41f38b4e18b2023c04703df1ddc4af406387220ecc18689231252218c43687f1064e0d0c11a8baa808f11444a585ff018224e41868011001e003448b80630b12251c3c5890b121224545b88acf0fe20e3c5f78047075e33f41ee81bb106620d43fc8bb4808f0c34228894b0022003c0068917018224e403185890f16242c5b8838f12122e844888897128e146c499892d03de1fdc55b842f0aaa156426580f708a611641ff83f7008e07cc3fac391064d)))) (q (q (ReplayFast.packedGroup 6 0x35d64d989e7076e30bc4f18d75169d3c660318ba49aeb26cc4f385d9193532e641b8c3783760f725dfc2f11ae926ce3bd89d68ff7146c453440998f208ee32c865f04ba1a7202ec9af1936146c61789e30f0a24244858b2b0a4e0174307854d0b22028404e8c370b9618bc4eb85a70ff61e8c2988671177d042e4638b0e80bb326c28d89af0a4e01fc03e805d0102042c2da85b3197208ec4f187cb0f9e279c4ef83cd118e26dc204837d070226ec1ba815301ca1e4c19c4409876603d44b8809112621e9436086d10db2274c56a84091caa26cc17c83d7110621fc43688b516960d240798f18918f03141c8830d15c23e3211dc10b0b6616d464d851b135e17fc04889310f1224244898915164a2b3c5d08b670fe203d461a855909a63e641c9805b118e08ec03a83af0bba0d2416787b0847702444b8893117ca391418b880310922b545d18ab7069206bc11d82209f3b13ec39f4f9b8e0634a27ccc78912122e8407a84d3186a17fc3d28789122a1fc44848b25012224c47cc82a100b62b544638f9b0bba06bc1d88f129f3725c404883b31e9a0f627ccc97101220f5c1d783b307623cce3f388c70bb93a8e1c98ea281e703cc2ec85569c2f135c70b4b4b97422c945a54c8f92e202441da8f329893082419e410b9936146c2a685270216277c3e787cd13c6279c02f878b0b22242c59585310f460fd436089d70cee323c624410b82163e5e3c28bdf985e278a5cdc0451735102633789d68217326c28d89af012224c4485891112122cac3f68ba10a6614c45ef87a70f46030c1fa84ab136e0a9c36086d100b6274c446865f03d2083c4d982f91ae6090c204810b07c61562626c923115231325dfc3f5177d3e561be8be29f270e4c1eb4f918996135c39c4f8f8ede3e361d98ae49f1712542ce4f8980fe01f40408cb89f0f1bec64c4f858142027431585df00be271a7c1c6c311093ae618a8c089ca70a841eb4dc9861a0ca268dc15306f133ce36d87a2865f2dc41cc8d1b065d311675c84fc9833227c27e4b1581b215224e5c1530b45228e118826a8aab16ac5ea4551919e3162169c5411385026e43d886b15c9017e4eb805f1f0a19b44ef86731366154458a89bf12e2024449880f901ee1e344848b25159e2e84177809b1c6e0b4c2aa8ab88137017c4eb8f850f1a242c595855101d6026c04e80f5135e04d405c866d13be2c544df8f830b4e3e2461889c28aab0efc38187b485df0c5c10e8f2085a72c945a4409f877e1c0c177821f05a5017e3c48909164a017c3fd8f831749017e58a89bf13ae15443c48909164a2e844b88091126215547c187b30f5e0e9c0c886f905a2017c36087a50f460df40b4809f1386146c2d98c55156e0e4c56a409f9c4e3e0c2a68081088619ac2a280f51a9e26bc4dd80d319da228a02fcf830a9a028404f80810eca277c61e89db00be196432d8417088619ac0f088a30a8a034c60c405f80be394c32c4555962a26fc2a8878912122c944858b2b12e2028404f80911262169c3d187a70d820a9c2aa87b30f5e064437c82d10eca277c3808f890dae2adc4e18f3915a915562a887891212169c3d186c113962e842e78553139e16e44e1855507ea19622a8c551138631143c2851b121624245958ba10aae3e0c2d387fb189b14c4566c3f5177e1e8a2a8cc45162a26fc050809f0aa2169c4e585b91f12273c4ef85cf0f0a2c9c37c891e8aa331144eb8f83159a155c2ad878512122c9c5928acf0f6633cc10d8550988b2c544df89d71f0e19b44ef8c45189a270c7c48540989b275c7c3866d13be19cc4d98b15137e25c404889310a361e14485891112122cac47c8ba10aae156426985d91f06169c45383ff089e1e9c3d182a71e722b546cf8ab6988b0fd46e48c4d1386229c3c285a712123e0c6224c4d9b923e1c4eb866d13be2c544df8f891f0631327c4c5a7139616e44e785cf0fd5372603f807d0102146c4e18cb91b92173c7c185b9139d37264eb87851226233c5b38909164a3e1c28d89c3082e01f403f80811972194433689df0ce62c544df8b27187a1be44ed86b91f123b542a28dc9139d3e264d980b91f1226bc02281129f131eac03f807d0102037c0698b0f00e6228c14489ba9f0f2c544df89d700be274c3fd8f830f0a2c9c48589090df223545928ba113ba156c2ab8ca30eda148c4e187b305a23e1c4d9867913be1bec4ed854107ea108c6308ab29f0f1e144848b250ff6242c46a8541137e10bc4e98971012224c41fa864b03da1f746698ab6962b2c547c2c7fb18b63e0e050809d0b96173c31589ce9f0304ec09e80b1020d2c564eb80a1013619c458a847b08fa270c21583f5159a155628d80a1013a15542e585cf139e18ac2d388a69eff037c2a24f7d8c961dbc1954f7b88f63b8c23e4f798dce105435b84e907e53cb63398f2c8aa31dc42a84e9395663a4a4c2c17b179e006c072497387520c544b9898506c13dde14486bc9edf0cec19b81791edd3dd619b8f7387360e740354f7186760cdc32d865d02f212fc7b7c2bb00d53db63f388f095b31ac415c8ad9170d3dae14387270d713da6143837305ce1ae27b3c3790b361af27b2c2c51d893d8e3d187a70dae0e2c5f24f6186ea0dec0be82ad00d53d7e1a6834f009d3d7617383cf01161cba684c2f91a113d6e260817d00d53d660b581549eaf) (q (ReplayFast.packedGroup 6 0x174664401580ba0052009c05d0025005e02e80168de301743784b8780ba2e1a65dc05d19752be602e8af8960b0174582404f80ba013a028c05d00a101ae02e806a95b7017456d50138cee1c5c21e866aa02301744578013002e0054021866aa01f01742e085bf00d540360bb8544987318d461c500b85720cf271ec05d002e38f265bc05d0bea17dc65b500980ba083c72a865d097e3dba803c3b3155940161d98344a00718b431884b90a253dce02e8f72a0030adc7ffc17d0745373e15d82b9067d31163038dcf188939be3c48e47875239ba68fc05d002e391a444c1a91a3d102e20588890c153ff62a285490af6108a2e1c05d0b8617140354ffb8b7e168a7fcc6bd0d6e0b841454ff780ba0054009801711893fd63e186b69fe705ec19c4ff180ba107471686590cba26a426082b900d53fbe27083f1092d124600e849105193fb602e848d00d616f47f5c1450b3d3fa61018d6e9fcf18b431785730a253e9e0cf8fa69fcb18b43a9862a9fc705cc0e14fe18d8a28a27efc1a91fa93f7620184529fb718d460086c9195a1c1c3248c0f02d20a8c3f28ad511722adc2ea85b69fb3052c1bc4fd785021ae2786c6911e193f560d0859e9fa701341334843908620e27e8c39305ee0f5a7e7cbe50ffe201c41e89351e6939be48a87f112122b3c485887707020c544278f311d4a362c1b18361095a05743628be5001e075c73741db9c720d0c1a2887b014a076c3ec4fcd81fe020a7e5c1a5016d1b5636a8fc980ba09840274fc789b239627e2c0fd01053d660cf80b51eb13f0e3b18fc185520c127dfc22504d93ef62d58cac9f770adc1b94fb980ba1254246814b02a601ac56c80849f6f1a342c384729f6b0c5450c4fb3896612627d8ca3b03ee280a7d7c1a5078d3eb62d2859d02e205527d5c0650b913ea652086d114753e9e05a81549f4b27a44df8a1892f3017400989789f4707dc6374fa194be289c7cccee715113e5e4118a789f0b136425785149f070e842d2859d02e212f42e44f7982f20e92570cae115c93db616c826e9e2701341384f0d809a09ba779c2e5115f01744574e8790461e8a001c233000539463618e5080e71eac0394001863e000261fc30d187d355e3508d56984f1b2c613472b80ba05b403547298e5202343954e398ede3c32001c7ab0005115e013845680e70c7c0394d178dc2345a241c4831ef1370e4ae8dc290eb1bac43a4d6989d635a249cc09912712e7e01d8b9e85371dd476f41df8536077a701c2dd1c05017e270805e929f078c4a74101816a0402703c47909b611f26f5c05d002a004c00b88fe9adb034c05b4b7980ba2de2457c0151ad9209e41388ae9aeb16ac3d34b7b883a15223f7c1b901ea1fbc08848c396f6230a64dc7a70c120a9c647c02d09e108e611c8348985f32cc2ce4bf5928a0dca5f0c6630d712f7e00c80e297730e047434b65874e2d924f3c0df13c70d2c19d49db83c608524ebc2890d71273e55f8b0e938f160c2a249c38696160c06f8d2680bb01744eb49bf875237aa4ddc3d907be0b1417d49b7861a0d1a4d9c5ab18e504560788114935f0e4c3d249718c72073c324493d9eda1c2a02ec05d17e924c631a8f82923b235432347df861a2b923e5c01b01c51b564398ee308f5183e15082a707bd111625684a70c190b4e2e98e3881431b2431a8c010c9202761be81e9066d024636a8be481031e542a0405f87e2111202ec05d139e275c3bb877f13c624744e3405d97be01744e1805f137e15ec040407f82c60f6203ec7df05f5017e5ef807f13ce01f44dd8bb900ba270c050809d00be271c2b58e070c55017e03e89bb00fe279c1d6838100ba270c2ff80911262017c2bf8f130f4a1e244d781b5122a1fc442783d7095a0a84727407f80fa26ec3078bb900ba270c050809d0f96326c3dd89e30c561e241d483150afe24244d78acf15c901f64d98bdf1932183c03e89db00fe278c3e587cf17c101fe03f8081993602745dc80a10c56183c02f87bb13cd01fe4d9805d138615fc4d7856b138e1e244848ba1159e2c9403e89db0e0e1c144b880910766334c6ba407d985e183c3e789e30f9a279c02e89c3177201fc03e80810d822afc3d289b706fa323c4e3856b1dea0f347c28ef306e9020637c808100ba270c22686b71d260b4c2b58c8f138d0b4e5dc805d05a502063078c2f0f9e278c3e689e700ba270c37c8bb901021b8464789c70ad63e1449e8540991f183c61787cd13ce1f3c4f1805d138625c4048805f0afe26bc3c48909164a2b3c5d083b319a603d45a98c8f06920b3c55b4c2f985e26ce4d989e69f13059c727499393260ca2617c60f0f5630bc3e8499d882e26726bacab7191f25c449880f513ba0d1418b83190fb9183e050809d177218bc7c485e313ce01744e1860f0afa317c4f14c7582c60fe25dcc05d18ea270a418c7b30322155a02ec05d1f3215dc2c489c7137e146c7cb890b170a2cac7cf8830970b0e544e9c5b50f4d20c67cb89150fe201747cc8577138e146c4d989e712122d2c5928d75021217fc4b88091126220c44e987e515aa201c41b8c8f13bf06ec5dc87b093a70e4c3d286dd0d9e1b644e989db13be2e144eb483180ba30bc4f18d75021217fc048893110622f940dd83930f121e9448a82a10fe20f7a7cfc5b307fe14c27ccc9b313ce30bc4f1805f1935) (ReplayFast.packedGroup 6 0x291455690fb8702336a87cc8d315ce2c9448887b321ef1e1c5574d3f9a7e43d60d481a10b4134fe00c8d3ea1e705b40aa50f18d1243be05d8a3ca1db11ac2a250eb861e2e42874d095121621dc5138b911479199e333808d01160f1a873cd05154d439609c813b02e6039a871ca89147a289c73589f69bdf29045158a8d1bde27ea870ca630a3629ca840c5ab2101437e5318a2b167e27ea86eca350a3628ca86dc64721771e8c845d08b14b941de2fa85a08ccf023483b8e8306e2199c32a86850cda427a333d077003a199c3468423096242ea86bcaa321ae436685088d70c962a4a86bc9230f65434e46b90c3952642f6850864b1aae28a40fb8a108ccf199c83b83a707ea42f486185cb09c63ddc86490d30cf22d3c55050d38cce430c2718f7720ee42f42f785e109ba13ac86950d58f0a2a9c6028a98a1a7023400e83f5216e01a4211867721a5430e83b8e8306e200742ce84850926108c33b869107ea430a869c3a72192433c55050d1a18a2a4c0138d5713b2267c1508a28a19f1e3448490cd964a432e85487b2a1932abc863c78515ea3562861d0a1011a08bc0f381e92185431685090c395262c8455050bd9d06052c045801d0bea2b1424284d9084611ac23786910efa42f4860c7cd0c5142f603581c70a8a31a47c08d0b040a3dd2333d077011a022c85e8667079942fe5578a67212e2a4284ac7851541199e34185f50e36425433350bd874242ee562908ea173023484f50b7860a42d63e98766a1671a2484f5025869a4092858d0a11a822a7c55185e9124642be46b90ad8c8e2a4a855c34d066d42368468a6ca1532a242e78a6ea14f2ab453985cf151942965518a8914de283c54e89f7183a36bc74c50a39ca22a72850ccb51525427e11781e6a137426c53b509da0ba079a84cd0991555426e548806114cd42665538a650aaa2a3a84bc5ab114d425632a808d003a16742cf877f090a0dc4210909383ce1a2c1175077a0ee423a848ca750b9e2a3a847c08d01160f32846c5cf150d422e2d58a86a1130cdc19e834b01c9421e31a8b20a10b29745338a611d9a298a841ca8715162cbc5475081914e2f54553507f94da29cc5fd8a70a0ef1dd483b507d8742167283dca6b14ae29cc2aa8a70a0ef41dc32a907b1d06107420f837106da052c3bd869d03ce01ac12782bca0f741dc32a85f5011a1dec83d868b045e079c1b8859ea0f7007421084b10b3941e63c389150fe2411a333c655003a108425884b70b4213b41b884470cce079a83bd07706da3a0a83bc5f50f7a1dec34b869508d241dc23586291f0541de741841906e2052c03581ff057a093c0f347df90d6242c3c289fd0fbe29d283aca2d145628a45978a24a0e7119c838c4b7084141be0428083010e38f43d587350e5e113437c85b90f0a242459287af0b96167424685130fa218a2836c73b0e721e943d184f702d20a7c727506b84e6221c43e8087010a0a34483829500d21bec24c859d0b961b143d7892110121ab43d287a302d212847275069829605e41bc40078b4e004c00b800720cf213c46241db8026005c5729066800f005c009878912162cac0b885a702b2019c019888710fa3d841d3906920861df449588b70b82246c620878912162cac618851b12122e8456787a70f462f641c984ab0ffe2f9440b81db000e0f8c5f980c8a0d301940be817106f20a340338f61074e242459285a7002e1e8c3d887b30d821be42e586b7092e1eac033814b0b3e0f347b0506791fe1dfc81c506582961de42cf85f30aca15840098e3d20ca0f341ba5065802600f41be8f7302ea05e45878545026a0c3448d88591cbd418e035848d1991418635c86e31976417e7b98fd8a0bb0b8c1e640b5833e02d4083505b8b8215ba82cc6831701410e00a9042a0af3a0c65985a2831f063c2a450558ece1d8416a82a90d0a0c12749ccc919763a4a7dfc2011f7d2f262878bc8a0a71a148044e498af6392247bc2f911ed41462b88f7ea09f037c45648f791ee304a826c6c5157d39263388ff09917322c3618e48a0970e1c68249bb83720e4456089ba81c7151c4d480e2a093125435b504787220f62822c2d90ecd410e0098017121d41063b48761056a0c1281fc83d0ffd40f624a8ff8a07705d40e15039802e004c00a892a96b32d6474c4df7909e0d8c2d38df6a06f09bc13682b1060d40d6035841f0a812da6022878d16d2044a819c4db088540c62bf85c30a8940be104833aa05b014c2c78138a05708447b7865e9fdb17947f6502986021d927a5c7071e95399628d8c4a87a7173c2d587a70f1224244898b25119e0f4c5be48438eb61d3415e429d8b3e16740a5848d00d508d61c8800f07ae0c9c14e82350442210c0fe42a18722220c4918bab07b22afc5ec82a11e9a058c73241f38722220c1ec8bd9035a07ca813c2030cb93a6617c8e98a04b080419b435f92462484404880d06be1aaa811c3a906c140861428014a03f1d64316501d866e406e634833c91df1ec45a988ee9387289c52f8a0f13ee270c5264e53854e394a80ccac3124221dc1e5501784fa0dca80ac7110e26004a56cc0d3138d017602e8ad89eb701747ad4f5f80ba3d7a7b0c05d1ec13dbe02e8f6e9eeb01747ba4f7180ba3dc2006c05d001935c602e8d70937b01744de4d6b80ba35aa6a4c05d1a91347602e8d1c9993))) (q (q (ReplayFast.packedGroup 6 0x45ce3e2917a98c71a645fc910122da199c1d3917322fa06a48b18c630d0e10448a24c63a2fa06a48b6869917f244048b98667074e45348ba84eb002e318c8b8517d8d322fe4880916d0cce3e2c574859d1faa021c8a686711bd545ce3e2917ca2d33dcc19e4bf9a30a45cc7ef916d22fe45a48b186990cce0e9c8c3840f010e2fe48b7c90f010e172c8b751879d2a168c1b886bca30b3f7c8bf91690bea460e3bd8deaa303284c0318a2aa2ff3f7c8b686990cce3e2c574829d0b3a0a0474a917d0d72243c0428087074e1be48bb8b291c7945f634c916d22f70a748bcc2810f861ae28b9d16d0d32199c1d383a121ea272c2ce917322ea1f1c27580170b961094043916722ef1a3433d8730a2eb1aec1b885a2a2e70b9c5598084a2e3004c8a24c638d02318a69ccd39002543668a690d90841451e7c5891b010e40e428d865507ea16742cf848d229a055473c846b08d205ac48b862b228d45be5a78e3ca2db3f7c8b483c6a2d716742cf8e95225e43b28b4d1010d31459654c8a2d0c9623543ef50d980d23fe283ac2e70d6d1a66333869920ea0e9c86c841720ae08d40a987c5228a458633788fea28b243c2e59164a1b3199c34c865520ea451486c91610cde1a1c8a683cd158a37aa8b0c6670d32195483a914522c1459e48b8b4f121d45963d98b1b122d45868b090d90799451604682df05b232cc4e585a3010a0db40a584152289458e00984e31395458686c83f5078608d42fa915f8bc617c465b8017002640e470c891b0a36425a11acae922721672008c0110469457651e830f070e1a94797515ba1c2146c49b51599512455e3d385ab14c234145315155944e454e0398a3ca2a31e1c8a5514992122c943d99148a29f2aac54786c51b8915565548a67155a1554548411f823e099a707ce0f145d453625883ef0841412e5218aa71556412c516514b94862abc0398a2ca29329145548aad209628ba8a3d0971c3141d683a83c8a28b0af40355143946a01cc50f49378d8a29c245ec8bd126d450651f86c5148144fe55486c5155941d63e29074a277437451a8c3513d543660458cb321e926065518aa10f0e242c5ae8877144e43ac4a1898113720a8286bc0bb148941d62cf859d034232cc04683c68d331a6483a866720ae054c89c859d0b960db40a583711fbe0e9c1fa913b079a0b64042841300d60af486c877703d2435a89ec7d30ece1a5289dc7c50b3944e665983ef010d3ec67d88a1896d72a4452a89ff155a285c6ac84f916d6377a896d12d0b4141d683a83c8a26f1bec663512da25e1512894d10b0a89443630a86170ecd442e8979056a0fb0fb4221479ba18a1d9c3cd87d2a0eb1f1483e4b2fa0ea2cbc6a08f2e965f28fc51d8a43165e290287fc34b0671431623484b70a2141f634c9057034244bc2ce84b107de43fa34cc699074243d433383a707ea4314886912d20fa172c88580170bc21ddc894510b8b960fd48858424a26b004c00f512d8cce1a6488683a121ea4474346868f084a10a400b80690b3a13ac3c7911f860a1d9a886d0c5074e0fd483e90d98b96435257ac78515ea355a862c3a121ea0fd456280170026109448388ed0d92354c57389110f0a38f45fcc67b1bd51a6689683a10cce0e9c17383c305be0b642d1859d02a60db40a58085223a0fd434c840d00d60af40f490c517f219ec8864bf98b962fe2862c68d0cee431234cc5cb21f22fe43bb8aa30d32447c3d990ab124607a486c4bf9a2122fe43d9892316ba1e1473650f98b961d9c3c790d5a1f235643d9892316ba43525fcd1090f66248c46b8b5d0f0a2a645538bf9155544ce0b78fa6a2632a6c5548bfb1559442e33d910aa25f02cc879512d87421674895c7c50791449e84c8785121623548935129a14244843d9892311ae449e6a090daa24b35043d2512194ce35746038a9093231094214801b1321447623484b70851444e25b87669a7f019c03483a28ccf199c7ef8015222644148808d3ea20b19548884d3fa226199c69f8fdf002a0f0c82b836d196616742e5814b05b20b7c17383a707ea44143bb911d223f428488f868f1a8244843d9892311ae191c3d2912387222892890ca9b145e2b04556511f95461ecc549892311ae42f288ec777003a1e3c88d90250d32106403582050579446e3468767096e108a88cc78921f224245a38d58a20b444c3338fdf002a44441e18cb30b3a0fd40f485cb074e441488bca99155e2a9c3d98b831871444e3338fdf002a0b7c5bc91130caa079a2afc55f088544563d28a3b070e2892889d101011234fc00e801920ae0554879806721ff43b42114d3f8cce007469f90ff0caa441c888801502a206a42d08cb3091a0a2421086b90ce21a0c398511185c6443e14181e6a20f0f0c1e28014a1ff34fc333801d074e0fd41d084251eee16740d4801516f20f0c87f91070d1a44362e5910ba1422a8c54987b31246235c6a08646a20f06a400a83c3220d44265578a9b15522cbc5565107874e3ddc55085cb220b2d3c86350ff8506172c33b867b0cfe079c0f490ff0f66248c5ae878515562a6450a8e51154d43fe54d8aa9210e2aba851ca93141e428c54f4d3f8cce34fc32a90ff1966440400a81a922023f5400a51038f0e290a880c2e705be1ae287fc59d035200545bc82df03cd34fe00e84270742019c69f50fd9536) (ReplayFast.packedGroup 6 0xaf40f48b209e1f1a640ed83ef07da44743e383f5035245ec8808ab30e22005a3e3c3c3078a005c2fa871b09d9076e34c8667097a169c1d38c1b0f8e16e429f900f03b641e48e991d5083a19cc8d590cf1e1e441634c8667097a0234882808502a602dc2b28c22a19f393486791cea3ab199c3e381db097a41e48e98699084619fc80785a7235645f28e9c6850d22108a8e7caa917aa2ab2841d0831216173c46a907ea0f341e40ed86670f8e403c2dc8699097a473c20e869d0efe2f848e883cd17f306a45fc51d1811a022488285fb184602128e7c6670d321f1c80785a720f21a5c8be8be185022f826f9cdf314d947363c38909164a1ec43d98b530f461e9c5138399153a472c2ea8a88a3971b348e4c7071b8541e633387c720f219b420e85b903b6306c3e991c70f023c3e4bc8f0f0799471e04690c5208946ee4768b21122d46c648588d5217946360808568a0f3199c25e84230cee11a476b81db0f8e16e460d87d3208a1e044bcc3cd034a06a42b441db8cce1f1c29f8699097a169c4bc865522d2076c3398d369c9b2a9c5ea8aaa9a6f2f6451341db8f8e25e420e81db0ef61a720edc6990cce306c3e383c512f2107402985b90b82071c29f84bd0caa45a41aa813d201e169c8c686990f0e242456783c30cda08bc32a86670b4e1e9c1be81db0f8a43143ae84d9233e0af20edc3c507860e9c3de87c320aa079c1bc8153010e240c18681db120125e633387c70b721a642e083c5038e0f0c807853f183612f42d383a707ea3b5c211846f08d21df44bc82b7055634dc72691c503fe09748be813d11f6397c0098e19161e06e483c89169c9b0aac15b820b1c9934de3488d371c9b0ce41bc8359016a259a4bcd16912f123ee2fa872511f534de33b869123620a0438786bb092637aa4bcc3c507860e9c8dd917d050234dc35c8725002638644bc8b0f122e0e4409a8e4ca38b1dec34b51bb8cee1a448d891b785021c3c35c51b1a28646365ec8a2ca2871e1448588d521851f1e3338c1b0d3212f45e68bcf0caa117c23486710d161a0c3e391430b7a01ac8c691aba2020a0435c86bd09261cc28c6c5a716b23dcc7ba91b7067a1f448d58358a287450c8bc91011b02463424986bd233f0dc42d2518da2021e042b481a512f145e62d38b5997b246c23e3c667179a2f3c341868b0ce211a4237865518361a6425e83f50efa467c3e385bd22f201aa3e3c7c7231a0d541e283c30b4e0e9c2e4814b02ee16947c08493220e004c71e90391236146c5ac519f897a169c8cf85e3074e46ec3de8631035a470c3c389150fe2411c8d851c3954e2aac8268a2ca3773dcc7ba833d06b21ef48d5c1250c61467e7d09143897a4632832d14314ed36062ca86b709d61cc260dc5391b011a6634c83c8965f306c51a4699a0ca199c3e387750d311f1e2ca87c70d6d1a6683286670d322cbc2dc8bcf1b0211a4880919ea343290c5f38a2ca33f0f1c0cd87bd0c613c561d383c71f5e46840cd8265826a099409b4e4d9e2a397a597c66720ca1a648cf8b2e9bdf0ab419e4b2f8efa419459786550cce12f45e78d8108de19c43458683231a44042d383a707ea0d541e38faf033604ec8ca88831bde28cc5028a631c9a28726f7d195110637bc8dd8787148646ac50a46998036125434c51c18bc2184c3089045002d46fe8df8aaf14a62aac5478f070f6546fe3c28909164a1ecc52a8a910fd62ab28dec5bd00d546ee4858b2b2373310453751b3909e46b2895d1b322821e8a832d12b20c946de3c091b58bbe46368d285c8a2bf02148af50658cce463483251b397ce46c65158bd5145146960bd817d06790f3e04583cea0cb4194333900f165e19548d251af946a03d44f55065965e19543338bcf0ce21a0c83283c8a35b28cc86e88a6a357393451651a983ce02128d3ca3314ce01cc50e4b59914e298c52d8a0516b227b2832c4bd1cf212f43be90650b7a01ac8d2c5a717f20f1c83ac2df05b22ecc15e5065897a169c1fa85c9213205ec0be878512162cac3d3833d14de310451383871465318e2758016965f2cbc3338c630b2a41d40d483c698c7318c1e44d3784fe34dc00a4c638cce2cbc6319065081e467e29f919ea34731cc00f519fa01e1f0c8cf51a1909e28e44f58a4314320e4478a519f9bda3fd48808599078e3ebc8cec0b70105466e8ca888321c546664278a42a32f213c51d519596ba4252631c4bd18c54116173904498c73a546318422965f2cbc1e451938ad23e9c2d24b2f8f8a2cba8c8ccb7231f005c00a8013120e23b43648b1f1aa12cbe3338b2f231b006c1f78698965f2fe433384bd08462cbc1e3518b9532290c6aa8aa697f3022c0d08cb30b492cbe3338bf908d2403c1fa82e705be0b643de877b0eea1d9c34b8b2f04160af48c4c37d2249461e54c8c7315550f3e04683cea30b29743fd8a98a2ff236c57388d9122245b63c28a65188229d25fcc667097a10a45e683a107ea2fe48b685a722f61a348becd410f4545ee2e583a721a945b6333906587422f34631c01b0d331a642d24bf980361a643e285a48d3305c40d081548ccf0e9c333869922da2fe432a910118c6105c7ef841d083e45cc8bd9163010e45c4340866f0a261cc435c828100d61e3c83287950bf63b042a2517ba2e64404574829d0b3e021c140836d0d720af43a586630e61)) (q (ReplayFast.packedGroup 6 0x235432750879a562f3421383a100d21af457890211ff1420e6a08785121623543239114a10335041fa83a10b3a178c84c907f0f0a242c46a908b0c8e35443b68aa514c242045454b838f36420c8eb91c507ea47ac84391650b9611ac29e8423170643228f3c20b066d45263e8862f032e070a5c1cb83241e1e1448591e7229148467978a22a41f34fc906c33904ba0cf28f5d1c507ea10941d0867f23d61672900c5df0f0147168eb91c5240211ac905c77b0d2947166a083f5179a10941d0867f0b3a42842f1909922fa1e1448588d50c8e422a841c79b07ea1a7c23591c5241645942d3917f0d2e1dfc8c3908323c94596843905722ca15128f4c4e51965420e8f487872106429a905c3f5179a0e848f6859ca41317942f08014a38b1e6c8e25201a10e415c2a285f7225d47f68ca8922a2530e1c1b34c03a0421ae23cdcc0322521e6c25e8bcd0a7e403c8bf842323a611a433b91fd0112480490485990d6a43bc9058083016e25dc07e8358a417081484f5209a40a020c0a785a5240f069c05b520584fe1af2900c7d323ed47f63e991f70e2640543888015121e231448b891923fa0e041d68f50a3ef26843b3479b980644a48fb91d30d22019c03484b1084a476c2d1919b15e2356c00c90150d760a2c2a2808d060244343cd51f3828a053c8f9806aa3ef300c8948d470cee117c23591f715e20e842a29201240717cc3c052018b3e05b47d391ff8ad21e028fbd1291a8e19dc8fb87130e2237aa8fbd1291a8e300c23591ff083215148b5919b0b96124c8fb51ff87421ada8fec713202a410c7fb8da11c7947de35c91f7204247ec13d91f8a3f701ac14580d7010947de07080d900d637b448788c51b42245a8cdc59d22ca168a6a3ce950d361c3435b4c03a252300c3878bcd12fe44a425e8ed7084611a447d81db0ef61c3c5e6900f1bda474c8bf853f0f92351c35c859904f60aac156833d23f2020c05b80eb01fa47dc8cd83a9148547e60098d1f1fee38f45878d9d9b3a23b28fbcfb50f0e24245678c091479300e601869108d211ac894870f0d6e1ae424683a10a8a47d43dd876705aa3f028fac59f22d61cac05991f39bda020a8f8d12f06793ed61868fb4a38f29c454591c716f945960d1912ea25344a48b291ef87ea47b62e590c923d22e0e5218a99154e1b246a78b831aa147ae2e590c923c32a843c3890b1212235459291e10f6547a63c2890b21aa479e46a91e1877247820ccc13d12f6066409c51e5953632b455451e388d611a431451e19476301451f5165a2ca45fc2ce90870741477e51d8a3f1f6218d432551dd875a28ea8edce95084612f42ce51d98f12242459291d1a1522e928e3c3ad147d46161ac8338a253300c2358469230a1df489451c18bea17dc8c851bf802605528c2c5e30f9a18a48bfc5b9179944a63bd91650bee45fc8819128a2ff0fd483a51659f06421c881c5a70ccd421e2ce916b011632ca83ace3115ce3e9654c8a5d14da422c3fd4e31998e29846ba8a8a95cf1b246ab8ae712223cc48814c038ef63a5421184250d36019c25b84bd1ff62b147a0859d02aa004c38e8301169b1eec3b347c78f8e1f7e1d48a3c8f8f1f1c5ae87851c611f1e43c888304be43ac3ef8a3b147e2354601469983ee421a333d1970f4e32b4663425f9f4a288a0edc667097a1a640ed825f18c62fe43e386550d021dd45a690750799441654f86fb153941d62d39074969b169c035817b22d22d623e3c69904be318c33385a722fa1a640ed825f0cce1f1c2dc8c6317f21dd41e6878f238d1f1e34c825f18c6076c33384bd08521a348eb474b8bc213b212fc1db0d32199c25e81f304be1d2c32a866f1cf2403c3ba91aa8e97097c33384bd03b607cc34c8ed7084e108c80784690cf646ac1e183c511f637aa12fc1db17f21dd41e6869903b6199c25e825f0caa39e43ba853f0b7244148e8425f8cce12f40ed91d703e71a04346842283b7076c12f84170822195434c8c6317f20fb41f78667097a169c1fa874b0f8e16f403581f322ca39342de806b169a0f34867c2df05b20af25a6c5a7074e0db42d287870b962d3486750dfa1be29ca8b2c5df0b4a0dc41b682bd05b20f320f9c5bd0036169c1d383c312f2005c2d2837106da0af43bd83090f7a1f0c84484ed144e187c726878916ba07ca3e3c5a7074e17240a585a50b9625e48df474b84be195434c81db18c62fe41f683ef0cce12f43e385bd00d647042d2837106da0af43ae874a8f8f097c33384bd0d32076c1f783ed18c62fe420b916507861f1c00b84dd0a0e16940b885c884bf1a640ed825f18c70fbc35e910115660dc42d281a918c541fe8bf907f14ba298c5fd8a60a0ff45fc83f91850ff62a9c5fd8aaa84bf199c12f91d78b4e45f24bcc3c30bea005a12fc1db07de1a643338979201e3c3c333897907ea169c34c81db07de0fb42dc85c10a7e14e4807840f17f2097c8b251d59422293c6ef89f8a2cb1f4c8e383cc84bf006c1d383c30efa1f1c00b81c7020e1d7426e877b0b4a1a6c850837106da0af40f4825f041604d48b291cf964245ee5ec8a249e1f0a0435e49798cce12f421486770d32076c1f783ed223a1f1c23583f51e1e3e0c2d285bd06e201ac5698978a19f299c3fd8a768e97210c15e90450e9641e6276801692f30db41b88aa10f0242844bc8a9305b2) (ReplayFast.packedGroup 6 0x2146be5239a4661e0406c8f52a26734fc08f87d1033e19541fa846b08be10749219239248a44cc55085ef0b960df4919856500262e0c2cd80b702f20e8c92382ad1939491e3c4922f16da35d454851338b3e44cc2b452458116483c2f9859ea487047c920d20123c548fe6a6859ca47b48ec2f2920f0b3d48ee24985e10b3948ce8d49021055a48ca8d4c6b91de646a43985239a46e2a3c53285ab176548de3c2890b1656426c3c68909164a432c1d68a3914660f4c51a521b8b3e168c2fa8cb2a2d70d9c8a3c361031a05027a0c3a921d530be5378c3513ed239e52d8a6b14462cfc4f9426586ce0d8c1648276849f0514035411f823e17dc0cf825f04ca1dec35080890116195431f83f51e82167c2588145032e053c8f9806b01061ad414a87b903ce427c129824f0d160af4210851306fa0e7c317833b01be2a843c28911122648b444b8b67117a28f40498ea90f4a1e9c256805b11ce39bc36f47df943e28740308a2284cb17dc0458c2e84bf17dc0458f410b3e12c4659870f23e5047e0cf865503b6097c20f811f0bc6167c2ce82650fbe2b1c8a3915980260524628d1eb00d51f7e2f1859d04ca44bc09f877b18a21f7c6bfc391144d314619e837d0fbf1f7c5c9ca43154e2aac497c6c51e611f7e3c287a5121621dc3ef86c5147e0c546bf47df94820c541d48b9284cb178c3e692290e1e1f2208fc19f04be107432a81db04ca1f7c3bd877d18ca1a7456387d7228e004c39391eb1f621ae43e48e030a8a24bc2cd859318a2047c05b5147a43635f671e80151fee007c43e8d7ca1d32c5c49f47df84be099456390c5033e195438786b90fbe167c3dd90548fbf1c3c35c8c03246a48dc6b54265833e097c20e865520ae04fc897854504ca1dec3be869d0b26278c1cf833d1f6a1f7c8744d7d910e39ba132c19f04be1074342805320ae44bc2a2865503b609942f885f50b2643143dd87c1016a1d9c6be8d6b05fe46fa6bec16f02d60cf41aa813284cb1a143369057027e19542ce8cb32452023411782651ad6055400c829310860df455087850f4a242c43b91470ee235f451e5147947a21dc18a916a84bf097c2f1819f0caa0fd43be859d0b3e12c48a6912f08d611bc234868b0d0618ac0b581c300d605547d3810902720a54051914706aa0c7c19e837d22b2439a917c9c1129228cc7238a62a1cf439c55551598f0a1e9491589150fe21e9c2d985b522b62f0401280c910321f9404b8d851371425e71e80151c32425c48d425f833e0fd43be877b04be2b1c8ac922ea28f2b1c8af841b0b3e451c3dc8c030d7248d40359237a3d646fa91ac065029248ce042828aa463365c4e6522f954248ac91685ab236548b65468a39139a2554737522b938225245318e6f1465489e53585ab14ad451e563877d03b61f243938013002a451a632cc650b39457e8a690d9170600528acc6830e1e300c86c428f8bea457a12fc1db033e489c12f4265996602340328149051e079c89c425f8ef61f5c914877d213219548ac826508d611bc345825ea45332cc8f485f50f91097e2ce85a32336172c09f80b5067a0d5409c825e84cb42648a684210b1e1a742ce85a32336019c2e58ef9027e3e9c19e826504bd45661be9158a44f1df40cf86550d0619b4342914d0842163c029859d0b46466c03385cb027e3e9c69f81c7067a04d45c8caa104bf3ed43c2890b1212245443b8ba10fe244ec12f83a9172147ee81f81faa2df2f040b388a6a2d721ec1b386a71afd39ee18a887a93330d644bb494b8b562a223cdc155204213ac2d0419f833e45fc3cd85e523b6167c23584691cf51e6e0cf894b13321e6c843caa10b96489a7d8cb83091a300c35c827b23f52e0e35b82e10d791e6e5c1819f129626642f0879b22fe421c7d8869f08d610648b58013002a3fdc82183b922dd45ae3918c030d7209ec8fd85449333067c8bf859d22d60e824a5d17f0bc6476c2ce859f08d611a41d0862b032e45aa0cfcb8312963ec40cf85cb13322a84913c78512122c9490ed2151545485e6a78a40a42b353c51e49998f362e0c4a58fb10d2a11ac0cf845f08d223ec90a84190bee485c90e85a71331488e3938d88a43b1e6c5c1894b1f621a54235845f08d223ec0cf85f7242a10642a2921d244601aa912c22303cd488e8f58deaa4430ca4512521f865228aa90ec0d71bd6486e39392199806021290bd2170b4e14fc79f900ea42f151406c80e100d637ac3938ded010948565e684270742019c03485a31ab600647fc521383fe079a907c0890e6247ca8fac59d092615148b591f501121cc20cfc79b12963e0c0cf85a70a7e403c4cc8f3f84163cfa4ccd20f133231cc51d520f94822f9c51551eb8e4e471613d86b8a22b053c041419f9706167c2ce894b1f621e6c34a846b1f061064237854522d647d439580b3032e067c35a808303fe079c129824f02760af41be911514862a6487d8aaaa22b1e144898b67117a1e947d4911513a239bc54b51158da22a7a7d8c67f1a56421c74a842323b61adc7fd80670e46068c8df494b97061e6c1fa8697210e445429f900f0ef61a5c7d886630d720ab44a5511597061e6c34f869708d6421c3bf841907ea44543bd8fb10a8a0364070866319fe37b4035511597061e6c34f869708d6421c20c85450cc647d27d8d1510176242c7d48a3b1f62))))) (q (q (q (ReplayFast.packedGroup 6 0x19c45e786550b4e46b433985a7176640722e8c01f17aa241a22fc0131af902c601a819f0caa02c43418bcf0a7e476208ec5d109e102c601a8ca9137200d42d3819f0caa02c45e7853f1ea502c62d3865507ea107434591b308d2117c60d84bd0b4e1f448d691b5023a15a40bd80b10b92039408c8630823b11a422f8c1b097a46d42b491a5067617241ac811d0c613d4e5d991c8937300d40cf89b91ea614fc32a91d98b4e31fc8e4c33d235b1e9c8d0c38107222862605c31518153d4e25e85a70caa0fd42e4877d1ea646948d04f538b4e46b43c2890b16562f9c8d287de937300d40cf85b9179e1df434189b9195332a452149b98b72169c1fa8787245e26063fd8a6e8f371e9c3d18cc70d8a213c52044f5810635f208fc6f9158500d608f819f006a26e43cd86830cda1a144c08aa107ea47647a98aa321de414451e8a9d149a283c54489f70f0a0ee418a890b1222242443b8897164a2b3c7548e671bbe2b0c7a48b5309ea47228eccaa324da4764550526d95422a8c936926522bb1e1c5ae8a3d153a289c1dc915ca4db2a8c3c28909159e28f453789f724d703d46d35269a3fa48524c0c19f0f3619b408f8683154245349348aa3154228f462f83b90b4204fc4c05269823e067c3cd86830cda2a8c4dc8421229a195469f90189cc328fc5458e6113f1499e1d68a30a4cb15fc7bf526382c60f7a92dd09524b3242c5958a6f14be0184544524994e22a2c0308a609727297c6ba8a888f3726e401a811f033e496c5c992490f35442e3c28b1d963a377a7a9d10b1ea549263e892490ce6497492c8c970f12412a92cd10524b2325c3c48a43154e294c5558a8f09f249863628cd0992f441464b525d9f622aba92ccf5301be4962924c77f0d391e6e5c9925b0f35483e8ab8d051519453e7978a268f37483c2aa92490b961e6c491892516ba23e43c28aa7229e294a924d14d0b39483e8a691498bbe1672896c6c50e7540663c38909164a2e942e591f10b4137063e885df0b4218a42bb91488f37353c3cd8a3e999702e419e4b93a4b619545c986731546490c5504b9387ea2e4c20f8daf199637026d7ca43154e28545578aab0df62b0c6d78bb899973ec462f8fb107ea483c277851309b244b42bf8ccb0f093ec64f2901897270fd421084b717263ec491987d118be4974927925324921b1492fcabf14314976314862f0b22049c098833aa4b719c4550867124862a8a92ccf530bbe15ac7f1cfe30c59495e8828b6ca4ab27ec36289f8a47322f491c5253948201cc515524f947e01cc5145249870201cc8eac7a51fc33f845154ccb922223e444b91d524921bec665524994a2284c6ef89faa48f28e42d58a32a17f380485f5245875a28f24dcc0351371490e88292418f0a24245929133958628f26e0d133214e42446e08784a12342445574dc192122c946e09233948a44fc7985133a48240741be90d9174a248c5ae8785172543665568d05155138067008a669f63155484c8785121248cc59290a71b83471c37d8b2e9373022c6598af08f3730f452040359372067c3cd8031023e00d432a8fb1218a37024dcc19f0f3600c420f811f006a19544dc90c50d0a19b4044822f13722bc43e991330df21ad4921859f0b9617cc86c5243829e079c0414dc19b8248f63e991329f6300c46e086b9180648f4921859f248a15147d88ff7075a45c2922c6170c2a44ca921d2351ad609ec8df523d8062300c35c9043121e3ec416a827b0a8a44346b5915f8292167a6e0c6f90e2640547fb90431b8238f2899d0550d71436686c91fd165d436691e8aae965f2b0c5978a38937317942cf91f3032e1d1c3a4862e8f37067c01a8683229a436435b86bd0e222bc48104035823e067c32a80350f3619c43398d2b22be107c289901d22a2452c4848b251372483c2e5924e937302ec4dc8a3914322914899839107663d42920d2332295457e8a68af122bd46a67408ad69a6717942d081970c5d1e6e08f8035033e19541fa8d330d3a1e6c20f80312352490492285fb2486158400985451706035c7d8806b0d6a0b6c15e5245a352167c921801302924922921d2512485490691d85132402483a91bc0dd2061483e3e892470afe18a28d4c08b241e167c2e59233154100c624980309a67067c20e811f07ea490455092372352124c69951a9823e067c20d83f5083a1a2c9208aa1246e491401a865521de0cdc19e835901b603440358d7d04f646a2928d0212351490608f87d12481493e5d289e5226500be249802ea49b28e42e78a34a497483c897524980d609ec17e82bca48f1f442cf862f02d6452291ecb6d154548e61c28e4e8f37453421090d90d6e1af45c1806700321e6c0458730806b047c1be819f07ea34fc01a86710ce6198c35c8273055a01ac0b7859f0b9648cc5218a1515560be44b952338f1a24444848897164a024c899cba5203325b45228e6f15592e7e8188358806b34fc08f819f0caa18fc1fa91330d3a108491c839f1a7e0df43508781248a48cc06c89e30a8a15842cf8d39027e05bc15f83a3052a0ab435c86f9006a290c80c8aae806b1e1448889091226225c5928b67117a024c91687a50f4e12b42d8880315aa239436f8035174a39bc5224035806a024c3008f51173e06542298ab71e6e2952919c9571d0648ca91cc39f1a7e48ec91e9238a487) (q (ReplayFast.packedGroup 6 0x41bc48b89051202234449590ef81ea2da2837c5e125061d6c710506b83b600d404f8d7d0a8a04ac06c83f520d63a5434f91db15e2172c2f185e120e62414476801f121e41bc76686b7120d41ce1008225221d41ae2a2812b01b203841fa84191ee601ac1b9828104fa241c4768235003e172c2f18ecd219135f62a2812b01b23dfc6be906b1d2a1a6c02891db15e2178447f826784020054141822306020dcc1988266a0d71514817c0d901c232a26bec12b01b20384683c695195310645e6cf7300d61c7e6be8372825717fc06c80e10a4e107c7b9806b06e60a0413e82350bc6243c835801f0cda23fa04fc03503b6027c25e8bcd179e3dcc338837502a643ba04fc1db006a32a44e5809f08d641cc21284210caa01a430b812b0cde19b4339858f0b220c2c938830706fa1c7c3bd87d11a0e007c68289069a0f341c31785e12505341e0938131205d1c7e4e58d2b0d6e1af438f836f0b42172c683412b806a076c654809f08d6185c09587950b1d185e2b0859c8257027c23584250caa00d40ed8ca9139604ac3ce858b191104ae0ed80351952272c04f846b084a108432a806920e604ac47f9271051e1672183c33d025a0cda147c5e10c2e4a02095d1490b22111c4e5869d0696278c095828f11fe49c493987290e960054111910e851f3ddc5c18041060e099a04fc03503b632a44e5828f084e1094033809f0d1a19ec47f8f7723120dcc0f180b0a3c716ac53051a9850642ee8c48372813f0a3c212803503b632a44e583f524f619dc04f91a91eee350485d877f224f426489387850c6a242c5959248a353246c476801f13662462728c1e90c9d027e147842524f619dc2138069006a076c65489cb24e2027c8d4867f0cee0fd418587d12192478c2f0928311a2241c4768e51003d4a0e00a82290506198c17451a9a292420204fc03503b632a49389149084a19fc33b8427093a272c1fa8d2b0ef63ddc1619039121e1adc35e891712362344019887d110e007c28d86f904e61e148b789111212245447c8b251696027c66991a8a50300548878d6f05ae1d9a93fc733216d49ee147803503b632a44e583f524f249ec549527d95ea241a93dcaa10f0a242c46a8d57153949e67bb88fea4ef2ffc1b9527182a217942d0428f806a076c65489cb0caa0a3c340866f1cf2019c058837d13961dd46e08d33953a341454f428f8caa00d40ed8ca9051e37743388421096e1dec699927119521dec2aa859d0b9649d662d9098a4e3198c35b4d338caa37743e88035139618a469985e10cca492c8878085076645c2887d10f0029492e487910f2085341e35b8b830df238f45b69042851f195401a81db1952272c1fa8d070d061a14210806700d212dc14792752496496c2ce85ef24e21ccc6b78084a4e31f4c82a90b70ece49c4042524b9396418c7bb86f9122e492c4875275806a076c6548d07051e45243c0428f84be1a0c21084b70caa00d44e583f50b3a1f042fa87bb051e1d9c82a801524e30b5c0f350c18bc6430284bc70f20c5341e01a865503b632a44e583f521de1a742108067096e42241be90971a0e37042aa91052132492e5b7859c9b833ddc043920e9a0f1f446e086291c4217844f180b9241e1e9492590e122b6341a925d2711a0a492a907c6b717061cc284bc03503b632a44e590ef0d3a1954210806721120df425b83f50efa111c93a909721321e144858b2b241e492284bc8fb17063ddc48d892b0106146c84b527583b632a4939c5e30b3949c65558bc114c5492e5538bc114c143be32a841b1ee645a41b983750e5635f613e88fe995312c41d08f730caa0dcc1ba916902a61cac140827d227100d601a87771951322e05d924f24a628ec5018a190df6322a654c0351afa454c654868d03e63a548774d4b811a352a730ce6123a132a601a8d7d22a632a474a842321df12f487751f5954642a485850ef8f2a3d4e8cd8544995300d43498ca91ea643bc01a8d7d23ea14fc807879724e20adc19c51f588d635f42a291f524dd3986491892911ae1fc47308d57152547d66be8419006a11ac2a280e100d603647a99153195247d43bc8cff1a9a37b27a9c0351afa454c8bf857d1daa3d4c33d924a9ea700d46be857d1daa454c8bf8f530d1a492a7a9c0351afa15f476a915322fe3d4c925ce9523353d4e65480350d263d4c01a8d7d0afa3b54070915322fe3dfc23491b58f1e38826becd7d006a454c212867b0d261a341d08bcd195231c492550fd92462e926bec03522a6109433d86930d1a109c5e68ca907ea0e840348d3f1afa08540f186bd214643f28aac86d1811454e01a8655195245548da853f24e21a042dc86890cde289c8a990d6a4e31e5c19d51b5a36a00d4344866f0d0232a47a9524b95464764925526fa336415c659926d811644ba925ca411432413451f51d980e6289a8dad155006a19bc3408ca9236a31c457891d898e32e0c0188c70a36b00d465486550d0219bc3439155083e46d4659808b23b3415c89787950a8946d624985130f2a1de43c787970a8a3dfc19b80e124960e8c710859f055a353435c5155806a19546548e790d0e45345e786550d1219bc3408d3f1afa3d4e8aa8aa29afb466c19e4ca98eea00d260dca93141e260c5134865872221924dcc94b14bd067e2d58a8c81630cf419b834f01c900d60cf80b1006a) (ReplayFast.packedGroup 6 0x44941be837304fa0a0c0358015083230aa839d1050f5d097e402813d006a076c90d815120e6097c3488e95158a005438e828304460c04174425fa0e600d4402813d0d32027c0ed869b08d2097c90d814b07ea470438e828306e60e94852c2ff1699097e01a81db17c209f47dd825ea0e700d4402813d03b6486c0a888590bea46a400a506f954e3c666008a9890b32f8413e90ba88df2164557413d8d321954402813d0d0a097c01a846f1baa2bc43c091490bde43143e992809a8f052c1d24859945e299c4ff830d10b1097e01a825f08de17d42f187bb18cf4314940446f8b3a2f84659827d217104f601a88050d32027c0ed813d0caa0fd42378b3f17c237542d18af1029601ac20f8c67221e32a62f785e124b5319e11187810bde22ba5f0c59d0b3e12c40a5806a967f09f41b9837d167e439a2f4c787153e242459285e915452cfe3c38909164a239e5518839a20a2ec2237c6550d3a106c23785cb1baa168c0a5806b04fa0dcc1be90d9220a2db48e1446f8b3a167c659814b011a01ac117902c827b00d440286550d32027c0ed83f524361df40a8814b107216742fa85e3221e0054676822306fa1a74235846f083a33d484c87851216071c1aa8b2b027a455c4734839a436052c0e686550c7e0fd42588cb300d60234262829504fa40b484f8373043608cc345837d21ce1e1c4888909112e2b3c51389b7061a250401b834303fa064441c8093075e201a402c699006a08d46ea869f939623fa34cc03503b61a6469582c3100a24ec34f8289002a05441bd493b8cee19e46a3469f8d321dec40280350d3e19fc74a91db13961adc2e5893a8d3f1a643bd8805006a027c0ed83f50d3e11ac59f85cb0cc6266435c84b10742166c140806b0a8a05e41ba4b3f95d232a2402c699006a076c40286631a39201634c803505861dec3398d2b013e076c40285cb133212c42cd837506f60ab40358179167e069c8ce4b3f8b96458c58790431e32347a4ccc9cb0d6e24ee4cc8916900b1a6401a8be105391a6659f803518ce19dc8ed8e9515e2027c33c89cb0ef61a642118069043241ac2f785e1098a07342e5849d07ea432486a8805145227644cf896119ce0f041df8399072e2b5a402d06f12d2269c4f08a75145a2a6418683c1077e1b2431a8805156e148c49d506f8f0a242c4888b6d11aa225c0498c0507821c1c4ac8997144a1ff45434ce7954e2a545148ce714211a661fa869898cf2cfc01a81db07ea41bc82b81530ef6319c839867f23b6172c5e65073a0ae052c34f841900d609f41b982b70cca40b2633c3f5046a172c633506f967e00d404f83f5084e10941d080690cfe272c578859d0432172c3bd8c6720d630ae2f785e1185541ae88782290029319e476801f120e3b344874b3f806a19543368b3f20ae107c0a88153029601ac3bd866518ce40b613e81e698cf021c11a85cb18cd2cfe3388673006a19b432a809f07ea10848a68067093a272c578859d01ce1dec3bf81070cca172c63384c5010e17840f3909904e62cfc1aa902c98cf1994887924b122e007c6338906a05f2a8c54f83b321493766337867b08491a6648b890311da234434c89069afb09241744ce783ee2502654c917120623b400f88d10f0a1b446ec890a9857449c7d24b3f8f0a242c48889131656202447c889716ce024c45e8c2b14c228a45388b3f13f130ae86f8c2b1c1e1bec5338a77167e27fa615cd0517aa1b140b4873b0d561ab414f863b1855067e0cf8a6298d3413454f4901a132297c4a588a68c2f06e44fb412b85120dea04fc03503b6027c09584bd0a7e403c147cf7319ce45a2095c12b0f2a04ac3bb809f0a8a036430b803502560a3c0ed902f23b61dd43bc8cff02560fd401a809f051e185c0ed8545205e476c2e58e950eea3ddc858842300d22bc42fd808d09d61a3c3c783052235185e0958777013e04ac2be8ed501b203840ed9265006a0a3c6548423096e46d2147c655083e1e5c7ba412b806a027c0ed83f5025611ac29e89011d2a108c8ed89cb00d212dc1478c691afa185c042828d06e60df46bc461795e2185c3bd85930cc617ec046906b0402278a835d0b70d3d35f65788d2b0ef6185c2fd4c698d3649e48508c6903d208048dd4c698d36172c19d89e304c6164c2f8913d21921be4593cb6d1541266637c8b6d121d0a3e04f812b08d600d429e890123b6172c21184b71d2a2bc44e583f524ca178463485e3164e19e46a390c91332178c2e5828f03d235ac1d991169ad70ecc88c4b278d3e41cc48b88ed003e243c3c28ecd164e241c37c86b698d3027c01a812b08d614f4480856b1d2a49cc3c049018caa107c8b4471f93ea292c50690ef14d9099e5278a7113f243bc508412b813e1514070812b03b600d4133871f01b224048ed85cb1d2a2bc41fa8c69010e1dfc3bd85fa98d33ddc3bd8bcda1920ecc86a490187ea10647b9806b06e60dd413e828104f2054448b8087231d1c7e32a841f0ce631a47ba4267813e151406c88ff006a027c1fa81db1efe151407080d90e3e2f34258859d0b961064028869b15e224041338f77158a4324683cc5b15412f367b9806b06e609f4140891724fa23b238fc9010caa107c6b58f730e3d2406683841f179904ae04f854501b2038405c8f7f006a076c0958d7d20d619dc33c8e950846476c5789149096e))) (q (ReplayFast.packedGroup 6 0x4741f78af10eea15943bc868f0bf602343c7894690cb04741f785a30296104c035824915e21dd412f85650cea076c1fa877915461eac33a868f0d02172c2fd8b911ee61e3c1b982a910c92e4686990fc8acb0474124856507de17943468681172226464c885a2972315f47a94565823a17942f0801704921f3c1f785a3029615940ed8775170619d434090a10bbe1a3c34685cb003a0fd45c8861b172610a403481c319520d3c1b9897706fa02e488b8a5f14de146c29a88a5164a2e8447e87b30682328a654c3a506e52e4e3e783f5082601ac17f87670df2070c9328aa321a633625c8c3ef0b46052c2f285e1002e1f3c3408b91223a1e543194b918f9e19d4347801d0afa104c319806b045a1d743a48d22849304741f782490b392b9e8c587851216242446a8b25238e2b9c86a8c0521192d364ab91f095cf30148ee47c7a03e18aa237c2bd10861d7431742fd895a1e92124c2fd023a0fbc12f846f0be2178c124877b0f8e1a5420790808f8f0fd420b90990f0a26f44858b2b249224bc51e424988de178c2fa811d07de2bc400b85f1003a097c17e801b0b46356c032829102d6019c4ab919b0b96076c1fa8b4d0492103c33b907484ab2b9c71842498e3a04fc1fa84290a4e2e4433c830121420ba4124825304aa0cfc05a81330b261f1a5c8c77b0d352d3632a8411082e19b434280530b1e04fc19e80b506aa04ec5c8446f87ea047417e83ef04be11bc8f64901948a0e0488b446f80360fbc2d18af112ae172c32a846f210e19cc9198af1120240646d74901a2a2494c692924e88df19b484342fd823a0fbc12f85a302962bc423785f50be2178c00b90c512020bf4840840f24150bf608e83ef0b46052c12f846f0be2178c57885f5002e43143bd890107ea437c480871d081e104c34d806b05fa2d32480c3f50caa104420b841500d609e434c877b21321e144858b2b2492240434e90e105fa34141be82bc8d331c74852446f823a0fbc12f85a302962bc42e583f508de1a645ab8d4122122e9458d8aa715322aac7658d5096af172c0ed84170ce610540358b571ee60dcc13c80170bc249d42aa4b5796ae28bc89f8abe96af172c62f8a2d154e28545558063187926f6531819f0ff629ca34cc46f023a0fbc12f85cb07ea1a645508b57124641cc8844699823a0fbc12f846f0e52168c0a58af103b60fd42088417082a1a74654806b002e0bf45e6837d0f0245245c9446f823a0fbc12f8af10b4611bc34c866d0eb61d1c3ac83f521920ecc87c46998296076c4de836f1a660fd41be85cb0d3134ce3ad8747003a0fd420b86851952005c57ac22d05d126f655089bd07ea2a7457a8a92979b09e46be82bc937b0fd432a8417082a32a4035801704f2210a237c11d07de097c2d18af10b960fd42378bcc928f005c18288648acb0b542b2486589ba13ac3b34699a22e35ac837456584f20b84889806a88df052c2e5801b07ea195420884170cda1a1420a805300d632a400b827905fe0af41be8f7301ce480486285fb1df21d9c2b08565026a1be42378b6d0f5e28b40318a1484bf2bc40188b83002d047608e803504be1a641be88650b3a167c11a8be1096232cc1b78777056e07cc04690b32249219608e869904be0df4432912506fa19bc699486584be00d404f811d0d3237542d1814b1a7607ca34cc25f023a00d404f81db0d3208d480b8be08d331dd46ea85a302962bc44e583f50d3221941b9827d050600542f785e10eee47d403586890d0e107c02980e7020e1e543cb8139205d21966ea89cb07ea241c43e8887003e243c37d86c510ca23fc6a9867b1bb22354482852711ea371483648659396458234cc3f50d021a343478675084a1e542a280b9141e289c54990c303ee219212fc11d006a097c4a38ae90b3a167c14e815106de0adc3ba84b103e6124c01a869920d6494234cc4b103e6124c04286990d71251e12f803510b2251c0ed8035013e166c1d08e9508d615144ccc1791d6d251e0ed8035023a027c3438859229a166c1bd82810f2a3adc0bc89bc84bf00d40ed825f053a0a041b946998e6245dc3378e9484bf076c01a8ce3023a42dc4e58946823b047434c803503b6097c8c7811d006a076c67189989877425c8318c3b2085266634c825f023a00d40ed91431331463e42c84b122af21642cd812b06f60a04143806b02f223fc9039162a287201447f49998b9642dc4cc50d9a41e42de2cd837490b3168c1b786bc900b17dc0a9845122c5097e08e8035053a0a042cf81510b3a124c34c81db06e62ba415b88ff1a3a35bc00a413d84460ba208ec035216e375457885cb10b21a6412f8805027a076c1fa90d90d22450c1b98283002a17bc2f090c921aa2a8489390a10f0a242c48889091226235444b8b25119e024c54987af0c8e2c846ab82d10dba1e84013899f14e2293c08e8a8aa287216486c91d300d2027c01a90b71baa351c2d151278f4a446e54991198d922a7288bca9b18022aa286cc13d013e00d485b8dd50b46052c5788699100a076c1fa869b21b20dcc676894504fa443c03585ef0bc2106486fcfa524b21e145538a8f1f7a299286cc3f521730df4549914318022a9a85bc8590d3200d4402813d013e076c8ed8be10d2230ae13e837306fa2a4c6008ce690b31a6409e8695006a20140ed88591baa168c578814b07ea) (q (ReplayFast.packedGroup 6 0x170429c85a703b60fd42d285e90cea3e9c0aa819704a919d61478aa3152629bc5c885cf195a2a2a2f4c2930d021a3474a811d097a07cc807853f0b4e2b4c78782ad055647222a8caa30766379a149c11d097a169c0ed855105261a5420780350d3245f2149c5e9023a1544807853f0b8206742d38675003600741f7840f0b4a1a6c593815501122d5c1498f3f21421a6c18183f5073e356c15e81e9239d2d5e3878ab2964f076c0ce85e9023a12f42a88ed70cea0fbc480900f081e1a6c18185a50b4e054400b871d17662f32480c71b0f921d642764699a01e240478745e9823a169c0ed8699164e1a5420780350bd245f259fc22324252c9e34c811d201e169c0ed8417006a26f459f8eb302a617424dec5551e1d1a6608e900f0a7e170429c819d097a169c1fa8699137a3b5c59383ef081e464c787869b16ae082c8b44b57a3ca2a843c2890b16ba23541d990d0964f1a640ce811d0a7212f44de900f03b600d404f91d31ec2054c2cc89911e1e30aa4dec699023a16e48078539033a12f40ed86550d0a105c01a89010b4a054c0a8899104fa079c11787d3011a319a4c8c043007e15a2480c5991ec11a6608e85510b72403c29f84bd0b4e0fd433a869921422a843338a93164207a45ec9169144d1a661f78ab31e1e1be45b590910f1224245928b2f132119ee1c08a448ceb04742a8900f097a076c1fa8035013e474c2f48eb302a623fc13e90b906e517a680782810bd1154608e85a703b6105c01a85510c2f2ecc1b945e9a01e1af42aac5991d65154620b900f097a09f47b0815311fd0926340868d085106760ce8779049106760ce8775049106760ce8249023a172c25e85510aaa352c2f484290cf636046b545e984921ddc2aa811d201e15440ce85a71a9a17a4309ca9d195a2a4a2f4c11d0b2a2acc35d8281006915562a8819d023a16542d3917f1a662e0c8be4551833a092408e85950b9619bc2a88d4d0d6e35ac08e859703b6105c8078eb30069154612486870cde067408e8595097a169c0ed85b90b7a17842f28421241e005c3cd86891725067612487750ef204741248681097a1a3421485b9201e14fc2e0853903e6006c34780530cea165c0ed83f5033a3acc6a18ef904ab04d4480419d823a092434084bd0d1a10a42dc900f0a7e14e4347805303e619d42e585a715662b4c01786f9050217ec0d3819d026a2a8c5978927119e095430b860884ab213c51c42498d32154408e85cb0b4e0fd42f4824904aa17c41fa82550aaa1dfc92b909884ab42644de878512162cac5ea92488493047425e86990bd217240be85510b2e172c2d381db07ea09542f882490852479433b837523c109262f482550bde43142f882491916047425e86990b9205f42cb85cb0b4e076c336861324d22642309c5f106ee0b5417090b484ab047425e86990bd217240be817702f6154412485970b4e076c1fa8613085219dc7d2837504a9184e00d83f50caa1044342858f00a6184c8d6833f1a861f7e09a83588c27014c2c785cb22d2350c1aa81390c2628b45328a75188e27f2309c78512162cac5ec87de8bd31a642a885cb023a169c1fa85e30bbe184c2f49085230e47943fd8a7114e63b3453645e987ea04742d385df0d32184c2a88e4d236604742d386130aa2092472685e30b7a17942e58b570bd1184e08e84bd0b7a01ac1248d3305fe184c30887670e321be42f185cb164e2a8a34cc551049204742d3841722fa154408e8cd90492105c2dc900f07ea34942fa91c1218a1a626adca2d14860e1c8374d25882e47ba66cc11d0b2e12f40ed8f608aa3092408e859507ea2acc0178b830df234cc64580170aa217dc2e585a7217e1ebc49188a916ba45b22a8c249023a16545c1802f002e17dc6998ab30df22b4c2e585a7081e403c1408cd924ba2e945b68927151e294c2a88aaa99b3092408e8595170600bc00b85f715a6403c1408ab30df2172c2d3870d16d72c9c4c8c84f148925de2cb8f608acb09f41bd4249823a12f40ed85971ec200d208ec11d07de09242ce430b8afa1f1a124c2490eea34942b2811d07de097c12481db061519f60728976861719f45b583ef07ea0c2c4c8869319b12646044899095eb4284857430b96d60fbc00e801b0d1219bc39485a31ab60194148830b15e919f61f7801b082e103c33e84170afa45925b5c5cb1a662dac6b54c8b8bde17cc00b4b6b9a660fbc00d8417081e19f61fa85a315e2466c8b28d5b12ae416c2c2879d0cfa2dac19c8c8a9a6717842f280169a4b09243ba8d25023a0fbc578856504be0924699808d0ef217ea66cc67b19b134ce2e583ef15e2005c2f78d6b07ea105c6994da9a3c62a2a33ec67d23e935ae3bb855507ea41cc491892711ae233c6b58d412142436a6b5ca89153e36a452f894b18b134ce3bb91f49a4b04741f7825f03b609243ba85650b960fd469286890cfa42c2692c3ef15e2178400b87750b46052c1fa8b930eee3362432c8651aa228a266cd0a315452e4e00e866f082a1ca4116806b04f20ba44a3c2b306e521966a88dd71421159608e83ef04be21942b282490d1a1a3c33a86810b96007400d83f5128e10a403380691a7e356c10a921b224202c490a80bb1246235c8ef494784921e544a349019cc224024a3c249023a0fbc12f88650d024592432c2490d021a34432842900d2) (ReplayFast.packedGroup 6 0x323a5a3caa10f0a24244898b25119e1ebc3d9923105a2289c332899b12ba297c54487fd1296387a332c7b30f5e0b44918899f12c2293c5308a8b0b56326c603411d9546322c08e8683006a19945a38b8d1a2f15042a480df0b252d1e550878512122c944ea899b12ba2a7451390a915122d1c3d787070d330edc3fe4665823a00d434c8665172700640a98ae901b226442df821122d119965c6859f0b3a152432f8211041219943954b8d83b6403a34ccaa1023a322c34280351726167c5c6869897271e1c4848b251512343c5138d15153a244c46785a7201e1e8c6fc82950d9a2e4c8e64699806a342c34c854899bb3acc8074b8d8ae22e342a04cd9856e403a5c6c5a71719322e08e80350b7215042b5878098cf123c0434c47891e005a602c0691f552e4e1df8dc2971b197c4a287a70f460df41538373074e473208ecaa3023a2a82573c5cf12310476341811d172506766679054823b06743428035023a2ba42ce859f02962b9c32f8211041201ac2428489095e021493f4ae78ac624ee5338a911dce28ba2b1cae7154104760ce86830d0a00d408e455597b228ba08ec053023a197c2aa82091322158c49d49918b4a12cc7b9856786ea0de416f828c8ac7054c0b8859902a201ac0e384b90ace158c1f98085010e49fa2b3c99107e6159c09a8333027524ee2d383590f4e0df419c817b00d603942598b8c8aab197c69e8555128a3f620cec19d0d0a00d449d4b938766293454e8a5f14de425428d8b851216242448a8c5b16562c945a587f10bb23e7c3d887071b860e4c5acce530f492b9e3c38b5d13030ecc4c0493b95d2197c2ce859f029624ec4a281f306e60e9c4decaa10f0e2d745518981944e27544cd895d054124ee1088209120301ac332c48911fd155632f894503e60dcc1d3855515421e1c48a87f1144e394c55f455595422a8c3c38909122a2c943f887b114be2d4c5138b85208e2a7455f802d239507ce15b83a483b7084432f419d806a16ec2de806b023b197c0f48211144e2a846bf8940806b027c3bb809f0ef600d2080c01702a2169201ac09f033a047425e85a70202076c01a801b07de16940b88155032e1dfc0f98ab312761be42aa85b9081e49745978923124e2d74467878514a62aac547909118b1155688e84291f0611ac3e8863083e712f43bf85a707ea07cc2dc8ae7219107ce1fa84290cee41fa0edc11d03b607cc807855503e60474080900f0b4e26040f9809f023a12f4080877f0b72076c807853f051e169c1fa893b0cf243243328a15151e29d45168063175119963c2890b121223545928249180a19d2124d08d174907ce080811d097a027c0ce85a7074210a433b89bc820304740ed8101201e105c01a8555023a040404f8417006a403c3368655033a169c2d28f0f02a6199481685d08203027c3368671033a047425e85a703b60fd48a685a502e204043bf8b92820301ac787877f1c9a1e144858b2b16b21e8c14780b9120214dc66e409f82021dd462381f3023a12f404f81010492109c00d83a1033a169c7c185a50b7a0554045920f0ccd311e0f9811d097a027c0808249074206742d389bd9f0616f403589819e1e45f212ac71d0f91040608e84bd03e6027c0ce8f830b7a0e84214846b1dae169c1fa8101232626f2080c1f3023a04042d383f5154204b64c08a5e82330e445164101823a12f40f9809f0742109c0ce8f830b7a01ac787842908d63b5c2d381db07ea15a48be85a502020074348822d15422a4c12a87471792046414791b10f0d027e0968775023a12f40ce81f3013e454c1f7812d0492006c2d385a502e20554045920f0f3530ae3ca878f20052f361dc8eba825b027c0f9811d0b4e04b43be83f5172504b604f915307de06742d2801b023a05c40aa808b025a483c593c5a70f3504b604f915307de06742d2801b023a05c40aa819703e612f42e4806b08220fb432a85a707ea04b468b8ab315a61d241568631164e2e4e8d99198964f12f40b885c90b4e15dc4c291c8825b16940b881550112022c2d383f50e6604b44ded1b3154104b625e81710b9201ac7d385a70ad2188430f85770ece261415991c8813f04b43ba809e92032aac53190e1114d027e48081f3023a12f40ed8b930822027c8bc89bd164e17224dec5bd137a01aa5c9c9010caa07cc0ce811d097a169c8a684210d3a006c2d2817100d63c3c5ac8b919ee64222096c9010caa07cc0ce811d097a04b43438e79229a006c2d2817100d63c3c8bc8b6b9ee602c2096c11d097a076c096806b164f052c7b0412d83b60474480812d082226f404f9178825b04740ce81f3097a01948a6842112023c3c00d83ed025a45e2480c1f3033a047425e81db0d021a143418b27229a108400e83ed1ec22404116817102a2005c035871d05fe348a593c1f3033a047425e8683229a108400d83ed0b4a05c4593812d8caa45a47ba80e5025a046c8ff4b27823a1a662d38d368ceb2f6451442558b4a054412a82931a46005a30bcbd9143d0a4e283874a84ab1d7417f907883e70a4c3ba811d04aa07cc2d385e9953e31cc549451985660ba212ac293023a16e40f9900f033a12f42d381db0d0e105c28c8035137a3acc2cc81510ef2095413c861684ab1ca422384ed1bd507ce149819d023a12f4340877903e6006c346868f00a63a542dc900f0a7e)))) (q (q (ReplayFast.packedGroup 6 0xd432f8501041206741e183c51362319e8b18ae89363238c6f5419d806a197c28082090422136c34180a518ce3dcc0ce8759098626c43dd859e93633dcc242820902a605441b789b0833b0294635837b033a12bc2d14c6b82a605441b788e313631a141168deb0e3a021417484890eba26c2633c56706e6054c0a5828d11c601ac042848907e61df42244501806a197c26d8685014a251463382130a0231ac0f9814b0f7a0dea635c94516860f0c1b68ac5060a41dc38d84d90ecd2d0e5c6837a8a032d0c2804c678d0a251405282b7040e346c4718b6f86e62b161e183c51bd5238e6338ac489b71a0c05280350cbe136c4718211041231fc2b381530b321df43de8373051a0234042844907e5238e3e68685128a238c8078d3d16871ef41b948e38d0a0adc3de8bf489b700d432f8685014a136c108820911c63dcc25c819d16de0f0c1e2830516861d9a5b7c37b0b2e05443e4871d16871c6c6f548e38ace052c2cb806b0972238c1e187c3223d238e1b987c90e3a0a3226dc685014a251447184db0426403c69e850186f20dcc0a583c3220e01ac182871b0a021d9a26dc685128a029415882b7040e301468d8bf507860f1447f80170e36123c3b384db1b45238e342894508160ac415b837307860f145a18dea88e30dec17481510029029601a80a508e2326c5b788e3005e34946354d359ee60dd2692d1010352158264dcf770512264424684930d72081c03587310296440409548e396d2238c48b4b6f88e2029401a8b6f0cbe08441048b691936172c017920f091a16542cd8f731ed222241ba9163074e459a64dcb6911c60a746e0808701060214205900f091a001c2e44b6f88e202945b7802f241e125463583a7220206a400a917098d700bc90784950b2a12348ab90d896df00d405284710cbe2da44718dc116de12342498289040e1ae414e806b0e62440463548e382a6322c57485a523564404246849300d6238c0094b6f806a2da44818087010a1cc435c8281053a169c5ec4b69892a0fcc35b84e9241d26467bb828903ce124c35c82e50e6111c655180a516d211c401a865f041208440528b6f15562a9c3628991122e32046914b6fa20a34d45b74c3ba01e15224c8c15313222ba25b7c20f0412322c1088b6f1203167c2ce814b12012dbe64585a71322166434e87810f4e0df41b9828d010a10e621c83f288e302948828b6916de11c25b4c5cb23fa41ca238cb69014a00d42388c9b0cbe080c61d8ae9122e348e2cf859d029612240354c3ba01e102c84c447196d2029464d847103d2080c61d837b06e6054c0a5837d00d634944a089029877322c6918c3b0b3d34962448c770b39348e0a5806b051a021424491790b39326e5b48035041a197a647c5a708fe1672645c15315d230ee75983750b4a403c205817d096617225c6c14b03e52da60528b69220a2dbe69a8aa096d311c44a28eda968f403c568c54915a2150255ecabd010d11c601a865e823b18bc238862c814b2a8c0528665032204745a392030ac12d1e08e80a50d0a00d45a3865f0422082490185cb0cca064400b8013228a0e9c3c28909164a30ec0a5839d06e92d1e4c386b90df22dba08ec0a50cca06443428035023a15840a88b470cbe0844104859f0b4a3fb4807848d092a3d842e4891711c706944714b47832219942b0865f02a2251435e8b47091a0a744a28b4700d605f41bc4b47856e0de22b0c0131c7904760528683006a047432f821104121e144848913164a233c2b048e382f602da08ec11d01491a66205829c8ccb1c4c7924561853a102c2d381910c7e1e8c3d382a706fa3da42b081510b4a0de424686b50a2248f22b0c40b201e169c3508735002e004c70c8007110e00cc6fc8d0f0b92418c24e86f90dbe1ec447183bf100d102e2dd91bc823b1a1401a878512122c9408e419189261c4435b411d8cbe251465286b8814b2a8c08e86830d0a00d420585611542172c05289d5133625745078a4d14de1e144848913164a233c0c88a89171a345a0c8c5b924ca2d1c2a440a5863e172c33285e10bca27544cd8a4d153a297c53790951bd6146c4858909057e2d2c5958b2517423e7c3d787b3194606447a588130d32042405285b51b861b3c4d740a598621e9c0b280a501911a66537851b185d1586205811d0d061a1455080350b9615843c2890913aa266c4ae8a0f149a2a745138a6f164a1ebc3d982d116d21a645444b698b7215042a4857f168f02e487789f68c0b16e42a0456195421e14485890916562c945d087af0f662a745268a5f144e29bc16887050a36328c7cf81910ac216d46e18571872e3a6a2b0cc310f4e031c1cb8dc2881704742e586830d0a00d42ef85ef0be615c45a38aa1209e149c2ef85cb0c7e1e14488890912262d7444b8b2516ce233c3d787b324620b442b08705133625745078a4d151227dc4668db7008a2e3444a840b0a92370c05c86cf022e18143d145618bbe172c918899f12c2293c5458b8d0ac215025a3c683023a172c2ef8aa10ccb1e14484891316ba2c9446787af0f6619941688705149a297c54488cd1296301c2d486090d9e06cc6e1457195422d1c4ea899b12ba283c5268a9d144e2a246f582bf0f162db44848913164a233c3fe87b3171a06442a085490ae202e45b489f6971b1ecc3d782d10b4e403c3d38609052a) (q (ReplayFast.packedGroup 6 0x294192812d0b961e144848b2504b6289459e9087a1162f62801c48d1eed2cf684a8bd90b4e2ba42cf923b11da0544801425b8b96425483f825b211642343d3837d053a421c144828711da054c2d28b3d1f9630ce246817b00d50c962e59095025a0c9477c907f144e2f642d38ae90b3e167447f852d82a2124c8014325825a1a446198785121623545958a4d14be252c20187a70a6214dc1be80b90a5a07a4192833d144d42be48d85ab12313f2e6458fcb0025429682f848d0d79425624a81910cca040219fc06b1ee605ec19f4ff39fe601aa843d05f06e612341d38c8d0d7542160a585a4a103144489e505fa0be01aa652c91912063b9c48d4c338b9604b4348869914be29343c28909164a100c140830315a630cc57488ff194a37b2619c28115a61e144858b2b0b4e14c43b68c32a007199400a4c3397660af468d81e903fe30cc482425b806a096c7eac50d2005096e7ea825b04c63dd283fc39b060641fa7eac4051ee641fc035840b02960de416f8fd5079941fe140820b057941e67988a42a0ef169c65650499a3a412448b5075854203b61da80eca0df218c150412d825a2a82616c05b15aa228455b84fd18593d4627e86069df3403c14e4439892a10e2730d00f18760384876412d825a316a495cc3b00d504b6052869b1df204b483685cb1cc242a42b6892b0dca403c2b1872b0a8924ae052869b1df204b42e58e61151224ac51e924507023d42495c0a50d363be4096906d0f0a24245928b5d12ba266c4ea892aa0db1b8c246850b083216fc261505b812a025c1ee50178b3e3e2c58a854923e643ca495c3b3006a029434d8ef9025a172c73087b10df224ac5738f8b15d20a746f682a112052b9e7eb900e9257172c7b990171f162ba414e851d1bda2b9c4955017a01e0a0475386ba9cc315ec2dc8b351eaa1f1c91d8f8b0e9a1d1c0b58197006a39840e18c030a86034c021412d825a316a7ecc0131a3d3a9e2cc83789b27123428584c2917f02cc19e48698b6a3a9a202cf73058b0dd41b9814b202d04b67ec80a51df21a6c226873513aa266c4ae8a0f14be1e1448589111212244c0968b2b0fda2c944678a891296301c2e985d50f4e1b6c36e840510d237f43d882c5059a08f2434c1ed0c8a14dc453816510d110164cd89d5100e416c6e142418dc600d4801412d92122b3c592890b11aa17fc52f895d13362754350844d0e6a2e144d7812d0a9a0ecc3d88b53080a01d468885db0ede090445f440592122b3c592890b11aa1f8c3848f4911d61dbc120cf3f15a904b648589af14be2e1448a87f112122c9448887ed165625744cd89d514de175c2ec851b025a2b547d38833111e0bb41da83dd0f6206ec1678241021e04345e08d931cc904b652f84050b6604b24d7c6dd135d416e44e816109fa1832817c5d30baa2adc56a902b8b62407e1ca87a6a03312b43235017850201aa495c2811bda2b4c49550038dc612342dd84c280ff24543f8839500fe1e9a7ecc0a515253e4e24684c285e70bcc7c94cf389561e8a4e9c39913a531862d78cf28c0b15ec302409f87ea318404f4fab8556276a076cb8501d93be677c8a9c9f4f176455b8ad51f4b16d479c87a69e7f101436d86469df302945078c5b152642843c28ef912153c960a5859e9df31b244ae89d511aa202461c8d57195a300415181ed095205a4401805b10ae226c76d8afb0d5e1c1c1c082749db7133c1f24ed791aa0282766c1971d9705ac0e14e9b8a92160c6854e638b723d52647c809195a323c57d4e61966a143c2bd85b91eaa1f1c3a6819702d600d40e184750246150a71eca2717da2a4a6eccdd90f0d0d7e1af8d049c6301a48154e1f89120212470cac314651a962f2859e86d3238449240a58d4a0da4052925c9bb32bb44854dd78b6a16cc5f24bd38bbe15cc2b44ab1892a2da47c585a502e235c21b4c369154126262c18ab086d3262405286a50a0228f41b487848f5b194c3738f6e86d3490c4848b2517a6485426b87ad0df224245678b25121621dc18a8e6706d21b046b886e90f46056461d8a9f0e06297c2d98f491b850da618a8909159e242c43b8b690cbe1ae435b8211041209cc4a7848d06d20214035813f01aa398c05b4c7b8d823cc2576cb711e5e2c2c3608aec931326240528c7b1f6a1e141dc8a2716ba0e1c7978dc58d82327263dc0a514792626052915c8d4b2a8c550850113121a94370865f042202941048ff9091a01ac24a8a3d0f0e242456788ff1b4e052406a8c7a9877038461d4989814a1a943708989145a290c18783870772465464ec87912460d843d882731939262605286a50dc21a1428089889b5f0e1c187836093131e1c4848b25147a2b0c37c89888d4b1a945514d6b836a2b5a4d8c5b924c91a960528aa10f0a2d7451e8a9d062a0ee41c086a50f491406328809e814b029432989b10dce35c4280814b1ee6469468983789ab72afc5164c5f8d660de24d8c501136202946ad86f3096a13045508aa318be16726adc39b055e0dcc1d38aa10f1a24245928aa31a4b44143d84c9b855e0dca4decabf144d140628080a493031e1c5ae8981154526c605286530d0a1bac37889b1137a45a47ba8c7f81b60d624dec5cb0d8226f46358c5b09b531ae1d98aae9363052c28091a50b3d158e807859e8a031b042b184db957e28ba0cec4db014a) (ReplayFast.packedGroup 6 0x2ecc1058ded0d6e0cf424a80d920cd096e129869b20da096c12ece6100d5096e05282530e1e386c35c82ab2039094e052825b0e1e09dc3be86e30dca32ec3a787510d82276c348825d22ba1e941be9165003a111c47d8201067a3dbc8cd816d04a61acc8ab5165a41a03548cd849522c1457e06d90fea2bb457465d425d873a10143e2825d0539276e12d82770d82276c63f51578b3e17dc3e282e9002931fe3d18f31248d276e37186e519760e7482f89db1ede31fc19e48bf8bee1f2213bd15704b60294387915f117e019c03282770d721e144848ba122ce458406a923522c2167c05b85cb0be203ac8b2516783fe17dc8f9859ea2cb45946518a5ea2cb489c4278a34917f457c8ab825b014a459484b870f1bda082c0c886b90d6e47ac15688bea2cb0294387803522ae1a6c6c9806b1bda457c12d81910d721adc8f582ad055622fe24a9161117e004c2fb859ea2c71f148a9859ea2c32314857884ea2bf455c052870f22be019c032814b080a417c22883c522ea0a24633849511fd457e0529097025a455c01a869b1b2601ac052870f050241828abc25b014a455c34d915122bb05f412e51578d22096c0528c050e1e45440bd817d0d72276c19e5151980a425a12dc0a50bc61f34120825b0f9a1c3c2f1877d0f923fd488086b9092a454c2cf85a7081645441408324a2a747cc1b883c6a2a309cc1d385a708160ab414082ab067a02e43c2890b17b621dc3b890dd07020d824e3c0dd138d45260c281baa28b466c2a451439a16415a89ec2811a3544ce16e81e504611ed649187b4a243054c043511f8b06150288cc7710a65445e06e8ed4993b0eb41bf830f1939344e0a58d1320bd444e24284890895341e2c4834b01b607046934bb58a2a11d234ac20b00d5192e4a98ef886431e941908bb4814b029455144618f4a2e1443d83930ffe074c41e81fa86470c8c325411f8512079a052c11f014a2a842308a93153e2a2434a87850da2242459289af0f461ebc79b87b30b5e16c438183b71b851a56544895d133627543c286d1122223e44d787a30c0216bc39c8703205d11a654f8a9314be252c6394461823e1f44052869508c23e9c2bd85b913623b542a080e108d23882230c4610b96341a230c11f014a11847d3ca9f1eb32a4c5608a2697230ecc15044618bfe047c3e880a515421a542268697153e2a4c52f8c730b4e16cc7ac8b9108c13d663688a5f12ba266c4ea878514de242c48889090a362cac47c8b25169626bc3d28e2b0e721cfc38183d11f4e1eca5c8cae90ae6445c2cf911302962e425e9c17302ea0ce2230c573023a18a42308bd31eb2167a88bc20b0402102c6918ae911fd444e2dd85090c5139663b38e590d7544362c18f7ea2131b8c80150f9842a078c852411f823e2a8a879c005063607448b550ef86ce0eac0a050ed997607fa86fc28106f1436e16a8766a1b30b7c1ba50d584f20dca869c50f023a18a40cb85890385434600b8e18a19332ec3898d889b9b23545b88dcd10f543164e5891aa0930c8c5e0411f823e2a8248bcd1d2092245c3728cbb092a403c77450b78b7215042a480e1197601ac80b83032219047e08f8c5aa0ff303c3b68f9e9fb72c9490a42418a1a090208fc11f1541096e3a786e504b632ea096c6e520fd047e0528a93216e047c0968fdb0f09430e25a859c9fb7242c3488fdaa17f1b7474e4fdb953a235429385cb0d92323c793870513aa266c7ed8a4ca16f029454980a5023e04b434890b6a173348c48350b78f0a428452f890b11aa4464840cbdd14991d1e0438498823f047c65d86e50e9e1d3436085cb014a04b43488747201e158c2ce816d1d2a15223a3c5cb04b626e43d1425b88160776317816b0b3d047e12d85cb014a047c13b81dd0e8e403c84085628e8f077412d811f0b961d1a840c59d091a01ac0a2814903fe23b23a3c0a504ee1d1c81ed08b232d1d1e01a8fd5081601ac3a3915f11d9077608f80350b9607747f5d00f0ac61674246872b0a9107760ee8784967b070403541dd84b6047c0ee8b3d1372420259ec277006a172c7ea840b00d6457c2e588ff0e8f3fac0ff41dd823e096c09681dd06cb28f4544884f0b56297a0ffc19103fe005212ec17b234a097419c4277803a40f20eec0350b963f54205806b147a457c2e5840b1f1600d47ea806b0d22077447f82770e8e1d24314862f0382164213bc19104021a4460181bd0f8e164406d89e283bb05642058f8b12122c9448588770d42452491d859f1fda04fc1d68f31070226bc56186db06ca0d8c37c82cb03ba09dc6018857110e21f440141ff8e26300a08fc5cb04b6047c01a812d167a167c85b81ff016615220ffcf8b0606019485c839f03fd42de03490170df24902840ca3d17ce289a80ac5a70a59047e12d85cb216e1e144848b25180a3e2c096830300d20294348811f0b3e16740a78493202a420208fd0bf248e42bc08f8deca17f2ecc0ff9066a16f2cf412d90b6a173020c0aa859e83ff07fc13f82bca16f1e144848b250b963e2c85b88ff1bda1be489950b78b3e48ec0a78013202a471259ec5a7167942d62d391aca16723145f38902a16312544a94b3d84b614b64278a3c864b213c519425b8b96096c37286c10f46169c14e425b8b9602940969095064a096c77c907f144a2f642d38ae90b3e167429688ec84b7))) (q (q (ReplayFast.packedGroup 6 0x21dc6ab852c9afb0ea4923474d814a001c28086830efa1f343a6865f1b263ed40f4878512162dc48d68d7d0b4e152405c832b075228626c9c211201e345a6bec785121621dc8d68d578b4e35f269ed0150b3d25e600389791a7a14041d38785121621dc6ab8d7d8b3e04fc421ca3d0702210a6abc40b0dda076a69ec501144e376451e497992f20d92652c48500d5273e25985a492f3001c28088050b82403c00385010de2076c85a4917943a16ac51148058b3e15240d0912e8f8b440434dc6b9129e197a325c6651976052c22844d1996e1c741e1891718ca2012237c8d510121342230c4930c95047665d8190800f001c550409f870221dc79883610d823972003ca931a7a029404f8ca5000e1a6c83b811c800f34f404f85ff139e0c7c00390a104661e144858cad13aa235460086c91872355c79382cb89520a8c0b48e4f0a52118204fc0a50f8a027c00390a10f0a242c48988d51012233c69e82cb1526172c91885f70bea32b426885a7078625e48838c67215d027e4e78ca50f8a029404f85e30b722cd473192650b3a05440a5869b038618bc3a78749095e1f247b9806b06e2082c237409f9a7a02944e7877d000e42846be869115261e1448588d5013e26241ac80a09afb1e1448588d51526027c83b8d169a7b001c54e4d1f802a005c4764ce78b4e19d266ec391061a063a652cca5059513466568d5718021b2461c802909520df40b482a306e62f9413988990d5613443574ca58f760292632c59719b9317e55f8a1c85971f1400390a10f0a2a7454989150fe2242c46a8d57195a00a42548cad0b4e300446a8c39054605a41be86c910120d6c647859d08fe1abc13981d1059609d41b98857074e416c4014c3b8722339a4e7c007120738f454e48d1950e29b42c789f48eb71d6c538467591a219d247dc77d01492346656917a917f311c24c411d8bc604742cf816b21a5210e18a83628f8b001c3dfca93147a355454e47bd8cce491c8458d551b511d6e54589f90b1f06e41fc425386fe0c3c0c74007800e1b94052858f04a6178c34c4253814a001c2c78cbb0296114438786e50d82094c3ad87bd0bea17dc3df8805002e2c3c00a90af1e091efe2fb85f50b4e34f42ca837516020f0c4bc8c648f7b0a742d28d3d18bd1d6e0038cbb0b1e052c052870f0dca1b0412985c11df22b1c2d185f7100a12544e7875987863474042458f800e1b041298276864b3cc451e42779e62497a12dc0131fee2c3c6ce8d1e83bb1f142cf4007800e0294387858f04ee096c34881dd04be0c942fb880503fe23fa0eec70f0b72403c2df81dd06061d9a13bc0a504a6001c2c787590eb6097c2fb81ff0bc617d413b870f006a1ef434891f903fe0e7c12f8085117e240c84b47bd8d3614443b383011bd51d6e387897e8eb302942c782770e1e094c3e491011fea1ae424a90b522c5163e003803504a6029438787590b1e0e7c47d869b0f7a17d42fb87bf03fe234412f8f931bd602143ad806b01ae15223adc75b108609ec6be48d18bee17d42d3900f0b2a488c57347bd8b1e1d640038035014a1c3c3de8f8b0b3e3e4c4684ae78026005c83348fb814a094c2c7839f0f9a001c01a870f0d2223ec2fa85f703fe085c4bf825f23f241b4042884300d6240e0a480d70a8605fc2c181c8908709ec42148fb800e41b42c78035014a1c3c3de8f8b0b3e23468f987c5a25e15223dec253216a163e05280070e1e163c2fb81ff15ce201430bc25f11fd163e38783259fae3be212dc00704a602943c3825b1216403c14e8b71100a097c2fb81ff120623b446883911f4507760ee85f50a2109de03388fa83bb1c3c3e48ff5032238d2003c0a50e1e09dc00381dd0d22094c192858f0bea17dc0ff91ad0b4e097c8b0801306021d9c72c851104f6019c84b458f8e1e1df4348858f0f923fd435c9101091a12548b185a722a205ec78a432584a6029438782770efa1e1448580070bc609043e48ff50d72440424a9153078e3ebc8b18fed0b4e37b483380b701722cac192861684ef001c12980a50f9a1eec13b425f892a097a192cc31064909de38781910d6e123424a90b50b3e47cc8ac81ff22c1001e12980a50e1e1ef40038d1d0f9217d42fb85e30cca005c13b400787860f140ff91b70f8a064484b800705391ef638787cd236e1ef468e8c3b0d720a1c14e85f50bee201400b8ca498771c3c68e85a71a7a0dcc1438c3b0bea17dc00b8c6580263bfa61dc70f1a3a42546458efe84ef2c3c00990af17b10776129827718761a6c01a80a518ca364c0358dbd0bc61f3428781dc9b7b1e1c4858b71235a306c9234c658b4e094c8d68c3b84a61e1c13b8913119e029461d909702961c3c63281910d7219942cf849505120c142e585f70bc620143dd87671c3242bc6de4c3b814a102c69e870f03221adc56284b3058909de052869b04ee096c6028c3b117f1c3c6f6806918ca064435c91eb092a458c45f91f89877029434d8277180a096c1cf870f1bda085c034884304f61c3c3dd81911f16167c8f991f884ef1c3c3e6850f23ed096e8db80a484a70294129825b19761b943be85c101c2276c73085451d2a1a6c2d1859d02de178c8af859284b7094c01a825b04ee276e0328c3a84ef1a4401a80a504ee23ee034909684ef1c3c035812d216e09dc68b85f1202d09de096870f0b4e) (ReplayFast.packedGroup 6 0x1e7c31886290daa07042058b050de20ac43b550b7869a4022859d14d0cb142a61048b02a12f2e0c7f5c94f0d793f6e0bf819b039137165af8c0a97931f3c2c3879f17921b52461c3151fd515d65498a3d0aea230a675c623212e11f21d0c59d0b3e0e8405a8587009a33ac313847c996b0e041878fae83df29bc5138a0f13ee07bc52645758ef228f42ba8a5f152629bc1d483150a3632d457289f7069e0d447ed8775154532d61c0886b10da21ec65a8775154637143d24bc98f9e143c5e48629025e21cc84bc47b07da45fa36ac7cf0a1e18c431481770816070c04580890daa41de3b587690dca1cca2baca3d15260d9412e87cf0f3e161c2ba858b14be27dc5378a4d07020ea418a851b15ca100c435886d0a5a2cac43b887b110616d429a8c011086399c1b08639017a060a721ce671c860d8a837c80d05413fae8aa82a09f5f03146d8ce850541365628d8d4f1b2a2482160caef06720cec69f82c095df02cc0b680e493731dc457783388973130425c469b9976172425cc4b90ed511a66218a008617006c7d785a484bb3fac12e8469147a2a8c4dc85010d1240641858001144d0c2e4dc825d08d2140480c8a891b620c2c5518a3d153e1a6c54e910524c11a6e4dc825d06161de434d446984ba1dd42344e199772283a234c469144e0c2c5518a3d04ba3864549868900e5386651e830b132a2a7a234c30b04ba11a44dc8501156126e61858e18918743ec54f4469947a2a8c1dc825d151226e42348db10ef229bc46190ca88d30c2c234506789821bda5dac043010e2ed280cc5b90afa15025e9c01522692ac634387970f1e1e54718840b0b3a18a43d6c4d9095e144a34dc25d0d121a1c02985010f2e1e545588e310f5a197c1048ff90926123434d806b011202145e980d502923e0408280b68d371cc434d4de78806295268fc2b105660cf2407c0131a3d0c2e12e868d0d021a3c0298775147a2a8c407830b0ef242a405d8199242a0ee418a892310da379a407c25d0eea203c12e868115461a3c7edca2713aa266c4ae8a3d248a41bc60d480f84ba1a04549868d149a297c201877515461a3c5078a3d00a63f6c3e787790772203c1a7858b0a5a169c2cf862d016a06fc8978138901f28f418a8a6f13ee03d44078de69fb709743bc8a5f04ba1a345268a890eea2a8c3408a93080642a453780611fb622920ccc0df069e16140cc501783c2010280aca9315122a747de8a5e9feb07a461c4d9d880642f2185c5b9166a15f41858d9d0a893fae3ba825c9a6334c43e4425d84ba2a827d7c4e509313e8e5388ae513f13dae51c8a350b1e27aa586c08b0036123c0aa85a485830adc0b7806a83070f5c1ec82c103062c3278ec4a920310976003825d1c3728f46ecca9f125e2a7269ec4e909ca0fcc043472d811602243964d318b72201212ec0a51bb21c9c12e8e1b1a6214046f587c511f6197c155820715a6020c0a78d3c8f8b35c435885bd0f89376612e8e1b1bb21404044869b1e071ba447d4dd9814a097470d8d310a02376436086531ae216f42cf912f1d3705bc19e82769bb3197c35b86b90d36123424a82ab1e2a102c2cf4d318e4a124c72c840b0b39245e3928d3091f7102c7f6859c8f8b05142d0425d84ba001c7c987c5000e097448b872d0112386c28088fa922f09740038f6b0116386c12e8501000e23ee59381dc84bb097470d88fb0d161f1405287270e4a14043c2890b1bd63c7432f894f15a61af4246891704120844041806b029e03542cf80b702fa03f48c24917a35a491c576891684bb029470d85010f8a1c9439388fb1bb23c7432f894f0d7a123474d821104b93a6e8d685a71c5a3a6c2cf4dd983ba3fdc8078de11bb2084458748fb9c361f1428080a50e4a1c9c003869d1f4623ec22489631e063c7432f820f0406020c0a790b50b3d3c763608d710d621e8c0a285a70b413c0e00a80131e0642bc1078f1c9f473fac1068de09f2726e454f8e6197aa2a723e2ce61000e1f147b5c9b90f351f1670d8501014a001c73087c49e2b300c8ac80849e07005400990af21651f163eb87c90f8a1b049158c072459398605280071c3614043eb87c9100a169c3cd8e5d8b82403c6b88de105561ae272cc49312a538f60cf90fb248d38d64ea895d153e39bc51e4e1b800e386654f8a9321f628f21d1cadb055a0e8a6bec19b034a04ea6abc95913a22a5c7378a3a95c73fdc3258f3092f31e8c3d383811f51192e00980151e0623b20cec48d15c5063e7988a40800f2a8400380a5031e355c2fa85f70bc625e4325819d0dd61bc40a58deb07860dd47b98fa08c97192c6f54979814a178c2f886830d0a14044bc819d0dda1bc480789a90a9203742c94d57814a001c0c78d57033a1b04378814b1902167a6abc70f0dc23dac84a86b903220a246f58987878a322c041474d8dda1bc40a58562831f02943a685e3000e1a0c28083650bc617c40c789db1b261bc432f49798bc617c438786e10d7225fc4bc418fa35a09dc7da85a70f42063c51349799a2e261a3a6c0070d06140405289790efa1d343e487410e9235f43e4871b0e3a355c80a859f0c5e36f60cb816b237d35f66de8d7d0cbd36f62dc8b350a9218bc6cec197225d35f63c2890b16e207a46c98fb5235a169c2a480b90656289a3a6c0a50f9a1d346abcd571afa14b26abc7851216)) (q (ReplayFast.packedGroup 6 0x4741a6812d020206441b590ab1eea0df4371848d18ee21620c8c153079a004c63383751eb606421b5c1530116398474c83351a3622241b54e9982a602dc6b28fca9cc3034407e80b682030d947d0802f023a040447f411d8e260a1c8304101892a3e840178365023a022c57881010b4e2ecc444411d802e0f3408e8067080900be3ba802e9b03114400a910720dd0cc60a98f730662123405b8d650b4935367d58215056e346a017c69f06ca3e8401782891b0226440f38d4d045e0b8c1728b869a9b0d94855839b073a3d6c56d8d4d053936061b28fa10d3e00bc1448201040a43e482f86c120ce12d45808d4d0b42054422c8bff19c500be1b28fa11cc200bc19b833d069e2bbc1bc837505020a1c1e68d810116020c7ef873101aa0674035402f9ee60e6c2468d8111fe054c57b85a5005e483a730c3651cc208547d582b9056e46ac1b94e6186ca0d341058d8111fe054c57b90a506d600bc2fd920f111212347b94af78dee419c57b436b82a60a7464585a506d612347f94d81892a360437b9067097e3e2c5788d670bf5360624a8c7116d22e0c6c08f828d3f1dd434f4cd78dd6335a631c06700ca1bca487c209023d1a7e1b28fa10d3e318c3408c4d121e00741048b0500ce46941ce814b20be0dd414183cd0116126487a490f989a243c48c4c4d80ca084458249199ee601ac0a58566921f1bac32c890f189a1bac48c4c4d8962105425e90c4921f12c420a84bd1396243a48cc51b0cb212c420a84bd139624648578c4d1751318e34f8f9291632a2454f85ab1cc11a7e1b28fa111621a048a891750dc2199432d820904221a7c2028f7300d6318c1e68889010603547e5469f891a105425e869e91633e841b28f99230e10141d3918b151222c45318a67140a27b42e78eb51d3122c628d85ab154627dc2e788b0a3170d3c8bf51878dce12345c1920f18e2360424185a502a637028bfcf731eea0ce410880db00d545e632f80350cb545de759828ca2eb1a0471750f183c208c2842c2f10e751d661e2906e88a31d640a98450a0df054409580890bee261c70cc49502011d6639382870eb2125435f4dd9861a0ecc8374d918926421408e4575892a0a240414551947a15d42f185e10b96289c6c88aa3075a213c79887b30b4e1b0449487f10aa22a7c6ec825f241e123473c820f1c3115462ba85e30f9e1a0486985509ebf1f3c2c3850f0f3e3d7c7bd4f99869a1a248044d9194be2a4c2ba85e3154629bc28d85e50bc237ac4ea895d1336172c4278f310b4e16cc2da86c10da21b2436e8be5153e2a740ff825f010a028c7888d909c8743ec54d4acd8b562cac566806085af083c76e826d84e209b416b823087f306e4605881f07f1364651e8d91242931162648c4498af30d462b8c0a93732cac43d8bb3137136568788f991b2a390c51e4c3f987e27fa721c76f0bc617842f285ff0b96390c4ae89d51bd62a8c15f9245109e3cc43d985b30b6a248443b8e671b5e200c42b81de84af161c3e7868d0f3e143c5e2876b0cb600541588257042536568788f990bc6172c52f8a6f147a3654551435386a61e7a770c5871dc145c65eb89fe978b1f3c346850f1789458618091609c870c3c4e0894914ce0dfc42783ad1e62353c256892110ee390a7cccf9914bd45b64a786b8998b1da46628762a2cf30d44ff51658026005c8b249058026005c00a8904a2cb005448d5163897614528b0c68f0ec545764918ac2a2b716240df862ca2b316f46b84f2b97ca3cac3ec418b905e062a878c57515410c860138320988b00946224faf87223eba3fec7070ff90d7e362835e8cdf19bc8784f639d4a3d8a675c14f19d52b861868ae09f9f17fc0004e2b9e4e3f3a616cd97185931166cb8c4489e3365c2784099813238aa689cd1300d53f2e0a98fca9e9b025c7a64cd59e4e33525dac03d1769455e032869899d7245c8ac49359e4e24d2310c62119d53ee63598fb880bb0a2402e4003863e000a325c0170c951f162f287c4851f01a414751558a7e49ba894c52722b5445e2bf9116938f17044e350c980ca43223acc7270eb13ede0a592349db70c3c89444c189821bca5e6c50f1f6d26161ad8bcc893f127c76d455f89ce157a248c08d09210f9624f83e492bf14fc4c243ef87de257a7adc2bb1eb5454e04a809707bd45463708190a26b029c13250b7a1c229cc4fd90a718693dc63b58d2d0a2133a66748a568aeb1de42ba4edd84123dc2570c0c515c1230e2c591348aeb28f412e857506ca230c3ba8edd1bb242dc55183b9153e283c18a8bb9110221fc04f8b2519193b763ba825d0f9e434c51e855195463b7443683150aa13b761d683811106248c1eb8f310f620bac3608edca1a7162c1a7879e9187434c3ba83650aea454451e825d118532d60f48c6e91870e047da895d1336275452f8a27154632d4922807313ee230c150858b06a203ac4318c6f065207a405c865b026e07046b85151947a434c6ec492f925e2a7a765c62f1d961682869c36521a615d273ac6e10cb2196c8a68e74a1a709743ba90bd1f6a28f44ae899b13aa297c5138aa307020ea47d782a1118627dc43180eb065202e486990caa26b0d443cf50d38f9e162c3cf835100a604d40e081bf0de2055432c801b229a2f3c2ce50cb8b3e1694205914d0dda196265ac3ad196942f63e785870a1e) (ReplayFast.packedGroup 6 0xc043478b8d22c2340c6ca8eb706f60a1c7764681805e018c3e7868f118601443408089060237041a6826f04e24174111820b1916021473cc40b1a45370603186810602022401787cf0d1e230c02882d71b82116482e91611a0609ac15c8e7588160a7437a4dc180c61a0401787cf0d1e230c02883010d1e2e348b08d03191236560a5806b1d6a4352644cf610b3d2e36044808d05c23bcc1bd8373171a09aa340c02f00c61f3c34788c30d020d343cf8d95079a322c644820b0402102c4804d95811605442cf840b0c3e0c0c83b4681805e018c3e7868f11861a041e6810b0a0e31bc2de840b060634b41578d379d6a0dca340c063005e022c340873302a21a3c3e791090b7a102c1818763055e3ad41bc4681805e018c34086e511f51a0601780630d020e9c0a887cf0d1e230c02888fb06060a043b183790df20adc135821b05363ecc5134bc3929a27144c58a1f1f5e27ba5bfc30d144d1a060a887cf0d1e230c308cc8b0aa3040c0d581bd1d6d0b5e01780630f9e1a042a885e10bca0b5c3088deb1a6e2f0c22c82d905be2dfc3b186ed20bd2f0e6ca814b15de1bc4147806b0a1a2f0c5bf4d9586ea0dec7b982d516fd34de2f286810f9e0d4c30a8d3708b234f616c87688c230b5c01785510bca178403186810f9e434c73a8deb1a6e116416c876916fe1d8c30886f10296168c8a68499003a36d269bcd3702962c140f98bf49a6f3adc1bd85bd0506168c8a68db485af00bc2a885e50bc2018c34087cf1186014416b810b06022dfc69b814b1856018c01785510bca17843e786811186014416b810b1a7a11645f191609a7b018c01785510f9e1a04461805105ae17942f0810b06022dfc69b814b17c634f261fca6714ee30fc5174d3d8f9e4584170837a91571b84332455180c61a0401787cf0aa222ac0468507079a34f46ca8c6f0b7a102c3788d2d128f0aa44a34d3d8a0e1a043e788c318de16f420586f1060634b2637c62f1d9a167a455c02f00c615446378d3d1b2a37046f588ab0b7616f42058c230d1122ae3e78ae91156431410482111cf13c96574828304f239e6691808491573dcc1ce850d115537066ca86810f9e042c1a990cb02961bc4582865903e625148a683730b3a187c8224d9580a61a043e7858b21a6432c0a580b519ea1bc458281350cb207cc4a2914d06e6167422c83cd05b218943b44d3d805e1a043e788c300a20b5c085830116fe34dc2de8f249a6f0c0434086f100d645841068ef304d5042e81c91652086042c72f4c6f8f9e45d4370914d212a2f3c210850d0c52162c76545518d0200bc0a890ca80c700bc3c18063027336542a84063805e04e42f285e100c6169c2cb8deb0f4e30ae1be90b895bb0a046b886bc80c704e42e5806315ba2a8c52f8d4114de41cc4de851b1246248445a8c35153a27dc1a78ed715252b76031802f027217942f085cb1bd6297c1438aa3174a29bc7d389230a3622d461a89f7069e2b747b9905f1eea0ae47b34add80d2123485286bf0d82116493b41cf95822a7a031c1390b9618fc56e8aa3220a2e9403189251f3223e454f8a9d0d8a310c5074063974a34dc4de8923125212b47f087a110c621b43f8830d0766018c72b8c6f039e0f6482d8b171ca607f40b1903e95bb00bc09c85e5230e3a648a6859b15ba0f348808f95217126468c78659096a01aa34dcf8b15d2370434d85a0827300bc8ca8139132235048508aa3220a0ecc69289210f4620242d3859d08fe1aa454e4991932216ec2058281156211641e691ab23263ee44c64ab1858a3d847ad85990d792646574859d24760a7469e801500ba3da415b8990827346540178e790272006c0a98c8b15d216941e685bb011a126209cc02f232a39e4615859d229a04e455891a915452ac600e820915622c0a8d4d14d1a6e0ecc4de8d250d821e84491865f10c607a46378a26827300bc8ca8e791856041c09c88fe985700bc2d385bb0b7a102c69b868984222daa09cc59f0b3a08d4691814b091e463c3448c2b15621e5c3ca8053038633d409c4e79805e39e41e691010dd21a6273cd187005e322c1628405233a23fc095814b1ae207cc73c519d892a3e2c2058f5b1e1d34f647f84951f1616ec214898d12c634f42245197805a0f6256ec12b080a3acc1bd86b315b94656017808b02a2167c2d285a70b76102c7b0914d033630ac8c7917d232746ac1408f5b06f1463e32e82b90cb144260a886a4a1f338640a88c8b0256020a70cc0890116386287acaad0da22a6a86cc2e50d7d27464b0899f13b22b5a4cbc959132e274456b50c58162052c85cd0d906f142be3b5876105b60c12837c6c91451419e3d387a51b521b248455015860209ba7d7c30d1f5d3fce23d8479096e1452746ca191d1a27a216bc689069a0b5a017c779005d3ece1868b109f4316947d9859e9f072a7c50786c3188503a60bc80e89d6b0aec1d24e9998e21a6c2d14d4d9f560dca56fc5cf20e51a7e24985a28d37052c6b8436b8b4a052c2e4402f94de1a7c017901486632ba485c410186321f82017c3651f4200bc0c8877502010646144811d20c21c4400a815106f244247b941019f4200bc34f8365023a0dac0808153032235340458e611d32035456f879306621e5c89e8375060a1a6c7ef4adf9eea0cdc246837d18ee272a42cc51b15bd0dae1b28fa1005e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42e22a8c089011a154404282230406443a2a8c5ff082219648c786c10816348c37985cb093a15445178391187d15465d28923116a1e943d181690aa225244e083931c9d154655f8a1f1d9e27a2214ca2718d22a7216bc28705ae10a45c48084885312542088b6922b23a6216bcfe91a390a4e031802f01621a1c073826f0216178464582930852080c63182d70cba33b420d902d00d510a665f829285af318c75a4293957a1044043426f8bca054430840e781ca042c2f0826e81cb179487c40b1805e018c34380e501ce0a4c04682d7084a006c0a990b91d660dec1d28067081612640584425884a0a0c1b9837b023a052c75a865a85af0234143862505ca0b5c5c4842485af0b5c67144259b6a104404242d7823a443a149c22f0d0e039c6f585e119160904137c4930d3616f456e840a848309bc14982d70822106c32b8241010d0b5e5fa865c85272fd432d426f84de197432c8c6303e509be208841b010e047432d8241a05a1bca08ec9451685039e0a8893322110396343802f0b0e0134461835101ca02247c0861d1916041c87240e5a06e08c41018ced12b609c2031c02f0f06018c09c40b186de168a031c06305ae0394058871305c20b9c1b9837d224d02c601780630f9e0b5c13780e701ca0afc12083a705b20b7c149811d016214343a78f7320be0a5486781e9154642845498a4d14be2c2446988db164a2e8446c87b314de2d4c28d85d9170a3afc5a289d51f3e2b5a058c063005e039407382d704de1f3c120811d208a1b0477680b10b962a8c5498a4d14be100c1b6caf521f902c616f836d1a3642e405882b9081618a4317858b1d990db67b9836d1eb612d42d042939a061d8c7b9905f1a36019433e424184320df4212912684330dd41b9814b02a63eac05840e781ca09bc03182d701ce1be43898aa3149a297c2a88c9481cf03941378063005e0b5c14985cb0c3e0e9c16c82e305be2a8c07387b31246235c10c8a5f0d7215445264219811a112436087a506fa448c68d8219149a367452f4219848210a410c40e7805e014c3e787690ec6186c30a86c106a6039c5ff8d1a81cf350c09a8cf501ce05e485c4625850e2e1a30fc2930b960394137806305ae10945518a4d14be2e942a88922884b0a1c21286b8888f3bb469b44259976052c1bd429381ca09bc031802f05ae1f3c1498425074e0b7c55184470e9e1ae45268a5f152615444de888312461b7436486db20b62d4c4b0899f20ea28a2223c61f2089109614980e5011a11241378063005e0b5c64584470eba143488e842519ce023479282e9045a0074612455191ae367454944478f9e111c205827905fe1d9c1748f5b0aa10a4e072826f00a6018c01787cf05260b643b1861f8d8226f210cc089011a258c37280850432443a149c02f0526143404487cf1916041c3a085bd0c4a187c073813506a51d06792859f029601ac17f876305d23ad42a8cced0459109668e896301090a4e3e7876905fe102c22341ef82963ad2072c26f05ae018c01787cf084a03940f782930e9215441e68c8b088e16ec2de8f731a9a2daa2a8c741006a1d240458b7f08921ccc0cd81910482258c7858f73010644f42054293805e018c16b826f03de109407282930a1a141c6f58f7302a244241bc85bd08163eac1408c2301610a4e3e782930aa20f346458947088e1d9c2dd85bd081619f615c8b6a8aa31f3c045855103363c2c31885bb0b7a102c2c5879d18462dac102867c8aa305444a383751d660dec3b3839d08162be49384293832209043e38f73080a1d9c84a83cd060a44f404141ef805e018c21280e50f9e0a4c0f78749079a066c3ca863083df0a4c0178063084a03941e68151033607bc785855108160acc154837883df09bc16b8063005e10940728293079a066c0d2808b00a614343a791090b7a102c30f8fd71846297c54980e7026a07ba2a8c02f0f9e3c2c6418766852700bc03182d704de109407287cf05261d245bf84470b4e37ac3888a4d14be2a4c2018d9d11b623648dc429380c60b5c1378551128e00bc14985071bd50a4e01784250f9e1d9c3e38eed1d6a0a4c1b9444798de162c31442939a322be400e8015088e0a4a3e3d15719751546031802f084a322c07281510aa200bc0a8858b037e1f1c499ceb3081510962f085e51bd5039613782d700c600bc3e7893301ca0f340458151171a1ccc70c8191084a3f7c0418fd508163dcc89e4b8da08214347b983791f860abc73a40e5805e018c3e7893321a609bc16b8c8b128e2e345bf8deb0a0e34b43888c6f1dda102c072828e971b340c3b18f73080a1bd477682b9016124ce1378063005e1f3c5e1835312660f3404581510b3e1694205861f208241dc39986b505660de2499c94712662dfc6f585071a5a2e346374bc384de014c031802f0f9e162c5e183cd011605440df81a50b3e04d42d385bb0b7a102c0738c23176644f25e1cbc3128f251c1824bc392662dfc6f585071a5a18a45c6c40b1eb6326a5bfc08b21f21cca499d0411a06141c644868182a237aa137c063005e1f3c34788c300a21a042f085e51bd60c04499834d0f3e09bc30a82e50ed124ce031802f0f9e1a3c46186810b9617842f28deb0602014416b8b8d074e116482e82df22c2340c13586c1057201ac0a5837906fa30fc62f8bc316fe24cc4fb4b8d8f9e) (q (ReplayFast.packedGroup 6 0xe842cb900f0bea26fc8838564937f1dec2f885f5089226fc1d085951b4617dc47f88d900250e863bd83a11c352aee1a59008956328f43c4890b10ee3d045134501870e289a1d0c9bf0bee17d43bd877515422ac42808dd5082e107c82b89cb029601ac47f8207002a0a0c883865b06e60e8475a4ab18eea1dec2f885e3150f345c66e8a26937f475c3ba877b214217c42f189bf1a2e273e6a089bc937f0fd46a0899f154126e6850899f8f0a242c46a90ac930f053c7d046518ca200d24bbd2111471256e06c872892671e9c89187c78f8e32b451442938526005a46dc80f195a241a46cc3c318c9230e1cc8e4e8f8f32b461d479d954e1b2454c475da2464882234d00f0b7e165c13c82ff0a2211a41bb474f961e0e446bc474b887611ca3a0c2270cd51cbe0db83d88e5345a41cd82ab06f11b5600d8153130e0414574853b016d040e1e281510205187630e8f808d373b8c7f946898bea17dc00b467d953e32ac507462781723a22310c5f50e4a118230fc013002e00f230ec1c702e6403230dc9fb151a29cc52086179b8a26fa30ace950d7d184654389f514760fe4536455d983628f22a8d21b0a91142639186be88e316942ce8171161911a67ad8764889745dc1bd4447840a1caa118c23114c5110614086e50d7109be61c826e884b1ddc072436982a60da4574440d80ce34ea1b4c9cf18450d4e85c8fca85af0b9c397429d8df61b0c31a81cb8d520da43d841ab82fa167a081c103039606aa149c441157509be6fa8a4e84af02340458c470b3909061868a2484631bec53041759c0a2a42072c77501c904e63e7868f1185042e270847281d301a42dd829c81cb1de403140b188e20dcc1bd82b31a8d018e0178783027200bc031858701621f3c346850f0f3e03a40728f5f21a6178436a40e9843217940cd863081cb039401780630b0e02c434687cf0f3e143c0748bc90bc217947bd82310d1a1634130810b0ed21dac170844681d31a343e790bd0bc2179412b86ed0de2102c0a58ee102ea0dd2072c02f00c602c434687cf0a1e03940748bc90bca086622c8d3d079903a634690bd0bca03a2072c02f00c6161c058868d0f9e1e7c28780e501d22f242f08f7b043208c61a9812f1dc216ec4bb42198d1a1634130810b0e261da2074d1510dc2095a058c0b101d208641d3823104822a8c54991051a4a249454e88f91f05090605882190462018c1378c6304823dcc3798689055e346a120c02f00c602c40748219046209bc3608aa30d0e0e9c2c3849d0b76142420d84b5221211cc1e6842b011a112c2ce83e10b960902137c68705ad09061378d24846300bc118824105263dcc37b8065227a19f2149c5bb091a49c422c83cd05be1afa118d18704821ba4205905f050e1acc93883cc843303a4058802f046208641be8f73224a16ec5f1848d1396400c30b423181d202c401780630b0e1a1c11882d70742142420d847d009e0a4c55143a19ee6326c37942d78cb61964104821108362462149c687005e161c8c58067093a16ec284841b13221964239859d0d8210ac6af85cb07c244143d7826f8f4a1e8c0b48923116a21b44ae899b13aa29bc52f8a0f0a360e4c177855d1de21ffa118d187080903a6058802f00c61a4c1a68f9914be03a41d3823104de2a8c8508a6f13ee349428d8923124222d44dc8c35224a169c2e5837d0b3e2bbc19c426f848209bc17382d905c60b7c13486bf0416123437b426f879a17940a88f1b232623ea120d10123560f3420581ef8bca0a72074c0b1005e018c0748f990dde350489287a306fa169c8558375204a082c0a988ff12321034284811d8912130a074c02f069a101407285bb091a48ec90785a301d21b0457780e797fe0ce2058c063005e02c41d38241023a08c40f780e7154507be0178063016204741188241154607bc13789bd0d824402137c5cb079a022c3988f1b0b4e102c14087a30d821ae208ec0b1074e0a4c6bf811c848302c4017842904de0902149ca6714ee28bc4ff839115c109be88086c11ae2052c5ff90b884830f342f28f032356102c88442318b0e01341a88d7d079a02340744217802e0054009801f209a241a073cd41220a1ec449288f90f4a0e442348a2a816310a455180b101ce0a1c67d811d94de297c4fb83b315c2289a058c0e7011202340588063005e297c0748aa3076629bc28d81ef0b96047410b41ef974a3d648c0411d850e0dcc143811d0b762ac208ecc8b1f16021408e8d6f1a3903a62c38693009a230c1a88f7b0c4e3e02073c02f00c6039c058858701d21ca41378deb0bc2140c64581ef11fe08c41ba83731d9a09f4205862a8463350481d8c810c5507be2818437188e1d2a074c02f01ca37ac2f08493191603a447f8ce3025607bc7bb40e9805e17847c5919d0b760b12073c0b100c600bc52f80e7045e2a8c1d98a6f0a3603a410bd0a11a8244146928923124a460440688f9061a11a2074c30901ca37ac2f08c8b01d2338c144811d03cd03a62f088ff042e3e2c8ce85a708160a0463c82bc81cf00bc349804d11860d4431090370742482411840b1805e018c2c38687016203a4027835301ce02347bd86230c322ba421240e781d202c401780630d0e039c117826f02161784645824081cf02c4073802e81d302c401780630d0e0a4c044810505ae15440a980b701d2) (ReplayFast.packedGroup 6 0x2d5c2b18f15129d2dae0458b7f0b82403c2df8cbb1bda14443b282a905660ac45698c6d01052d0e3ef846115c202d43878277164e17048078cbb168611c66f6808d092611c404386bb01b22da64a78dee8fbf02d4230870f0ef61dd40038ae116d609dc5b4808b16fe170480785bf197614443ef86b896ff3e2c2ce859f091a051465d91f296d71b848a88db30cb61ae43b2894f060225125b4c0b508c22b845a190b5158d2d0e2308ae1016a09dc3878b270b4e17048078cbb1bda2b9c8f580b4964f3e2c8ed81dc961b45b432d4ae1816a09dc56bc70f1563110477c4a8784223782497ca9f144e28f428089410f4a07a436086d10cb62a4a230c77b1c6a24bc3ba87d7016a1dec230872513b31d646f54461816a09dc3bd87c9078a11846f5492f816a1144421c77b1c691f064038eac8cfb09cc8b542778eea1dec13b8aa0874b0b5435c42778f0a0e943bd80b50eea17c42f185f50e1e001c49787c1074228f42fb8deb1512276413b85cb0d42242c484891516ba21dc56787f1119a3cc436081ff010a028c06c85450b2619f45078a3d07020ea418a8d8b043a210c733818306c127663bd80b50eea178c1d285f50e1e001c49783a104be0c96360832484ef02d42fa85e3074a1c3c3bd8775000e24bc2f885f70b960e844ec895d133627545268a6f1512289c51e85011bd609dc3c486c1121624244898b5d119a07fc5b888771742233c0428b0b1c6e36dc05182a517ca20a487987d893b3097c4b0c6c104ed1f0605a85f50bc60e94387877b0eea001c49785f10bee345c12a87c0925f170480785bf0b2a32ec28888ff8d761f7e15487648f83289c1298a3c874b1dd43bd83a5154119f606f90ff13c634fc1078422874b1dec05a8e35074317dc2fa825588a237aa05ac77d0ef61dd455083a1016a16e42ce847f0ef6095412e83a50cfa1f343ef850d0a0e32cc4ed8d3100d61be46268789121620245498afb153919f651e867d12c227647378aa48cfb24bc51e45d194e6302c4fd43a584aa0e8405a85b90b3a2cd41d287cd0fbe141c6598d310e3a36f4316857f1d1d0e9605a82550bfe1dec29383a50afe1f0451e89d9154a28a43c48ea31e5e242c489879b0dae2dc45b39238874b16e476a91550a8109563bd8a4d0ef62a743bd83a1016a09541d289b10bfe149c2e8839b0f12244448988f916ce22f414a89d514de2a7c4fb86c517aa341407a81691c9e13dc39f867d07aa082c66581108ba31dec1d080b504aa0e944d88b35029605440a985b90b3a17fc2938e7917c201ac2a4849d090a02e43c4891316ce22f44ea85d11a0a1e943d38a7313f61b3c63a8e4e8ba30df41c983950506393c2e84255966a05442dc859d0f9a1f7c28685070932311c1e182548fbf1f3459a85b9218218bc2bf8ecc874b1dec54e83a1016a16e459a859d02a2052c0a985ff0ef6149c1d282950f0e242c48a8b710fe2289c55f8bd90722413418686cd22a6487c4b28f888f832a7c8268a26874b39e41d2806b090a0a0c47f40b5816a15963ba830b8ef62a8205ac77d06161dec1d080b504ba15942048b268ceb0c0c10582708813403c2d38c4d0ccd0c2e2b290b5016b15942df900f0b821dd420485390a7e0c2c7b9828f0e5245a419c83c5016a082c0e380530fbd0c2e2b284090eea16fc80785a707421dec30180070cea1d3420b8b091dfe054c1b4830b0b4a13643b282a90566346a301c77b085110263ba8565201e169c1d0877b0812001c30186130e9a364c33046038ef61dd4003918f0ce910263ba8565201e169c3bd842922fa102471845658efa2ac43bd8775150e001c2b283a10b3e16743e091551d2a47a465984b1011613642a285930c06313455d806b060a05243b286571699180e3ba8ab10f8245542a2859302121dec2938789235a24543f88a9d1512289c51e8ae10c061ea23e0c775150e345c3bd800715622b5c2a480b91f6a1e244858b710cce09dc3d087c095631dec3ba8a87000e0e842cf859d02962ac474a823517c21bc4584c2070cb52ac61d0859d0b3e052c3bd8775150e001c4c887751a2e240e3bd89028e9f00543a74a878efa15941d0859d0eea1f5c5438ab124522fe41e34ab18ef60e8454387750b3e04fc68b8ab0950f1dec3ba87d70aca0e842ce859f15d2052c0a88c4711fe005427284850f9201ac1d38371150e3a54328820703ce427c10d8b0915761e244848acf0692366c5374b098f1224245678e57144d15963be8775074216740468cb30ef62a1a234c1b3177d0e861d0877b0eea001c2f185f50aca16fc288900f0b82169c3df871d05fe11a43b286f10ccd1efe2fb85f51bd511a62f185f50e3a0f0c234456587421dec3ba80070aca17c42f187bf15ae455482b841f0bee17d46f585e30bea144458486c10de2195c74d4b098e3a1eec3b04ae192ba27545378a89144e28f4280830f0f123cbc485890916ba1b3c3668b71174223343f28329103238ea56bc5490a82466c2c980dd13211efe2b2877b0f7d1f063ae832920dd15963bd877515420e843bd8775000e15943e087bb0742178c2fa8db30ec21bac378814b0aa31544562c5f5029605e42d190b90d1212622b2c5e30ef617d42e58564937f0c0c13882b90ec915963c48913119e48c448590a1158a2a4c2378a9c85070054141910706e50e861d085a70f36))) (q (ReplayFast.packedGroup 6 0x17a61058bb318d90c867ad900a84a7094c190877b201e169c3ef825d231e17a23efc01f08a218844ec47478c421d64009472d8116124c7d6469786ae09a2190c253003e02d43ba8ac70b3e0c8488689db162a14742a480b90a2a192c3bd8e35042d192e3ba81510acb15942b04515811211440aa43218612094e00f80b50bea17dc1298321201e16fc2ca85150e5a192c4c487470d12005400980430ef61a5a3a3c6c3003d1cb680785c11cba35c46f087271fd5192e1908253003e1b0c2fb85f51fee2c3c3258f2e8d871c9c4bf432184a617c400f80b50ef60c8488689db162a15248cd8495091a3e144e1806b150e1a5e2fb85f5003e02d43ba869715c61816042827b167d140e0338065131a1bdc24a921887f31a2c81343218be2094c2a480b9016a15042c18775024509de7da87df1b7e3daa129c5f70bea1dec12a801e844702e4091c123042f2a3c5218a7507f227f2091c78512262d9c7b582530fbd007e05a801f0b72178c2bd8b351d5e16743778217196600d4045850309c218ac23d816b0386048c76a4217803e181405a401f8eea0c2c05a801f083a085a00fc3210446007c13b89db0ef609744c8918f201e167213bc77b23ae1dd4111801f03ba201413b432184461dd48258223016a0c8420e86c28a0319c48c743218642169c111912a84ef1cb413b4321803e0c2613180b48507019c244808302a9098e88f8e908447007c190822317261dec13180b5083a403c2df8211073611fc34087ef22d20a0c00b853b1769098e00f8223064202d420e877b172616742cf854902a2098c034839b0d021fbc45f42638e5612d448082090cbd088e3ba830b0642210c00f80b50446103c20c86ef1a82098c807853f0e5245a40a981e9040a22144764263816a10647b9823517c20e3413e8205057a3dd4280830884470c8405a89890dde088c80785bf08fe098c3a3815312b5098e1cd868104fa081400a82bd1eea45a41848fc90a76098c70347478642088c807839b0d0211fc2d380b5157a005c4fd468187864352111c6ef0eea007c190877b016a26242ce859f162a3e140a8822300d20e6c1c68c470e8e126413e820509c23dd415e86970a03092c909438d9e4a0e32111c59f02a216747c28549016a147458a89890eea1cac24291130d2e240400a822304023c940f34321803e02d43ba8321083a14042d38e4d016a0c8420e892f0a8e02e434086c11fc20c3432f81e9166124be00f83210ef602d420e8501201e1b543f786810d822e0432f868b128a0adc5b746d5816a15b42c180190da91fbe04680b5083a2af48c7820704fa424a340c0b5003e0c8420e8c810a010c863ba8321061514062cf8ae902962b4223fc3c502a23aca190d1d7003e167c0a58ae9016a2b4410bc3f50ef635044dc401f8eea0c2c05a801f083a0c842d382170f36165c2df900f016a1ca44ad839b217214ec23f4217842e0c842d3912a88ff17dc2fa8689002a2ed210bc3210bee17d446c8217161d0c8605a801f083a17c42e58e2d0a92160c190919b08fe1dec54e878512122e84567890b10122a7c4fb86c51a0a29bc51e8c2f0eda1dc4572835d0d5d0c8600f83210ef617c405a8e2d0b06107458a89db0a9202e42fb85f50b9615941e185010b360dd41bd833515f2197a2b2d0d120721fbc72f45018f1215943c4890912262e845b38501151a1a0453945019a0a0df414180851b4610ac5378d7713ed0c8600f80b5083a152405c877b064224bc2808a3c8643007c05a841d0a9238b42c18d0b0b462c34190492f925e2cca190c5f70bea02d4344801306421262586c0b5083a152471685831a160f0c4ccc99906e915964898b670eb5007e00f856495c33dcc14149fba346203a00fd1d7003d270e1f88d5e894712a4251860687e710ec1f948438ef64282361c3f50ef64284841401f803e210a34bc6970aa3013c23b432180ce1064568401f8bee17d42f880b50aa21a248688013002a40e4407801f120e1b0c49887851216244c46a8b671aa60fd4190910d0a922ce472f432191aa17dc2fa801500261a244838635110e02d42268b0f184e0c822a8c5f70bea0f0c2a889c31ee60a0c1b982791231270e2f880b5221a0f0c2e584190a9202e43bd87851226233c918878512262d9c48590a111a211bc3ad492f96e237248ea454381a6160c2a145518ef635041e180b5125e270c2a88eb69387054c0a58ad107ea26e2497c06700d2106475b8153168d1f7e5118a1f0b1e27a23ebc23320391a062c789fa88c32a244e1858f14dd117e52190fb153102d63bd8775016a2a8213bc7d70f9102d613b80b50ef61dd423085b9166a2b1c7c5859d091a117c387800716fe2ac459386e11e2a2c3222fc0b504ee11842dc8f8b166a1dec3ef868115c2097449785b915c202d413b859d091a3e2c5638b3503ba117c3938b4288bf02d42dc8ac704ee3e2c3ba845e96873c546b8865702922d32570c0b504ee16742468ef9080a1ba48b9492f91f6053c3748b0901051a0613b86810ef60974497468184ee118405a85b9158e2cd43bd84510d011f7e05a84610b722b1c3bd87df0eb238d24caca9f144e28f44ca8a928fbf09dc23085b90fbe2c9c05a47df8ef6118405a85b9158e0952230c277016a1dec3ba84610e1e001c57087df16d62d0c37091511c5e3134690865b0d72) (q (ReplayFast.packedGroup 6 0x40c09185c1201e16fc05a80ff081e14fc01e8775003e0e84204403d816a1dd47b991690e5211fc19c820b040a054c0e38359007a00fc4b340ff8246403c2e081030eea02d400f83a101fe1bc412a40ff81fe440c09140ff816a040c4c481230b7e403c2d380ff0eea007c1d08f7308fe1a04085814f026e1c6c09e414f8e9a095209ecf730d02169c09b8505027a45a419082b10ec904f62d3853b08fa013c181891e826f2b8400b88da8247040c07f8775016a007c1d0859d0b3e4434091813722aa1514236877b22aa32cc04580b50832107400f8775027a0d6419c897b12ad04f6659808d011604f40a4913904022d3209ec06b02aa082c1818019114504de3ba8103016a03fc2ce81231966138400f850508320e8411a8be11ee6081419e8337203a14f423d82512059048e08180b5221a03fc2cf859d0eea007c1d089db0a92147405c81230e3a1c6c32581368247040c2a480b9016a14744ed80ff0b3a44343ba801f0742048c09bc991042d048e07f81030a9202e405a851d0b3e44340e2859d063e1dd400f83a1089a149c09185050ef6138423b804f04662a843c4891316ce1182091c59f02a2152405c80b50a3a44343ba812307861592091c59f02a2152405c80b50a3a2c54886859d003e1dd43bd8565071a048c7b9804f0a16444c23b41239e4a0e34180813d1c3e3dca081c0b5029e065c8078775016a007c1d0918f032e169c33380ff02061dd400f80b507421d345c04103861203fc3ba80b5003e0e8409181970b821df408581370e36040c23541378eea02d400f83a101fe065c08581230b7e0c2409b82408217007c05a86d5021509061ab900f0b82169c1d0846b1266038c2828303137e1d942328eb5055e3a9c2764123861203fc3ba80b5003e0e842c1845f0b7e042c09b812282170da40a9810b0b49048e07f801f016a1dd41d083090b06117c2e085a7024504de0a883c51ec1048e2c181c708d6141423e804d02461df41aa80b9020e04da091c2410f12242c5b887c7024511ae00b874e88bf16742cf8ae902a2311c08580150932010c30f850b1a89042e282810a8613065c2d391ad032e403c2d38bb30d010906516879d1e09065e18480ff816a007c07f85f50bee004c120871d1baa065c22f841920ae272c7a9814900d60bfc45f8d7a832f02d407f85f50bee004c120819708bf23642d3841d0ccd1036026826a874319dc0034197803e17d42fb80ff002602d4120841920ae052403582ff032e375438e8f5308ce11ac3dd8768848303fc00f80b504821a0c1d08b1501b2403c1908254874303fc12085f50bee004c1d085a711b246b21d0c01f016a1a0c38e801b0032065c2a480d723361bc424c866100d2142c8148212848303fc2f880b504822c5406c89890b2e094e6b280b6848317d42fb80ff002609042fa80ff0bee004c0cb87750be202d407f85430a9202e410b41978036054c4e583c306ea103424c40ff8bee17d405a8775032e0fd420e9191016a065c20c840f083a03fc2fb85f5010a2b8488185f50bee02d420c840f010a2b848aa877520ae44344ab88051699065e2fb85f5003e02d40cb8689115e005402182530f7d0956108866084a71c5433b866a832f03fc4ed801f016a065c127c6f120b1065e0cb82418b4e2364333419781fe152405c80b5131217c43ba85cb032e085e30882170f12244c5b3875b1aaa3daa0cbc0b90786210c3bd819713c22a9c5478a9914ea27f42c7846f1041065e3c4890b12262d9c46788d10eb648c423740ff81fe02d40a7c41d120503fe2fb85f50b96007c05a877501fe32dc34490d1002a241c021861f029e203c341847709de142c24c87891226233c30385a70b462b440b68548829f2fb458740ff803e02d407f86831fe22e0466b918f0b061b04378900f0a9202e43ba85f1158a356c3c487a512260e045b38f6a81ff03fc88188d901fd048e120875c81ff17c405a87750a822b442a48583017237a40b690b90245007e07f85e3016a2cd42bd801f01663b5200fc01f01fe178c2dc859d091a02d47578b351f162b1c2bd814f0eb2065c3bd862d0f720c948f9414f829e00545f8414f81121c9c281851481ff007c05a8253083a106412a86050ef6117c06c83a104ba186c31084710116053c127859f1cc202dc2d3853901fe1a6c2f4804e88e3004c69c872508e2403a310c0b504a6107420c825508be007c30287ef0c3722fc37b445f8eea02d4129841d0c0a1dec12a8419081e007c3108901125e1d64041824f04fe08143be909f13ce186c71a845e925f094c12a86051202007c31091829203007c05a840f0832188420e808908a21c9c0428c030dee0aec15c8b4d067a14fc2cf4805867208041ac460584aa02d41298419003e17c42fa85f70c0a03640098727100a2b646b280b70b3605240358d89117f0aec15c8c6c900b403c2ca83211b1118162fb85f50ef637ac00f80b504a6103c20c82550bee17d420e87750e4e021460186f705760ae47b78605203503f607e8d6c8fdf33ac8f5856284ab02d4129841d003e1dec12a8995074311443a34255803e0e8412a86218c421cb212ac01f016a094c12a87590ef61fba127c24f0ac51fbe20e899484ab02d4129841d0ef6007c12a89948d8717dc2fa86c300290e8600f8253016a10743bd83a113291f7e5168f2f1485) (ReplayFast.packedGroup 6 0x1b143d283951d4600ec1d783b11b8500ee058813d0116007c3c4890b17aa169c63388e3039a1b143d28391007e178c12b85ff0f9a13143bd8a5f0b6624245d0803b16562d1448a87f1159e244447c839506fa3a8c82d82410ffe211c549823b089a026473f873f19561bfc5df822101f20d2211dca2704122c0c19b86510d3a08ec6319088848341345ea8d050d8a235431a89311d8635441658223813232aa09ec03f0162178c3bd813d1bd507ce01f85e3027b0f140a88c890b76167a058c77b154200fc2f180b1027a1dec12e81f3044508ae7988a34844728f454f871d0f920b641c08be30ec507ce09e877b0e6a38d209ec03f0bc602c41e187c90e3a0b841b9837d21ce02c401f85e307861f24170837306fa1c7437c8c8b0ef607cc55284290f4a0e6c09e86c11cf245e4104808483e700fc2f183c30f920b841bd837302de0df438e82230f4a1b046a09179048207cc104840b0661088e1be8d0483cb2ccc52083a910ee00fc2f18185148102c601f87cd01622a9c55586c520f202c4553803f0f9a08ac55540b18ef600fc3e68e350f72088c1e1803f0bc6322c3e680b105ba0dcc0f291791eb60aec86186f283cb00fc2f19017048239e2058c3c3007e178c645808d03ca090473c840b010a3c9410480b084830adc340422b807e178c5ea8d050b4e0df41c64223807e1f343bd85e30786322c6a08a9321420f0c44281e903ca0b7485d41e5878600fc2f18089011a443c0428e790d0209e428c403f8eea00fa0e4c0131f423eb40098283093106763768764807f1df401f40ff8926396435f872d00320a2a05acea51bae3d8a01fc01f007e02d2073c1e5045500fe073803f033a1f0c07f8493233e1afa07fc19d078a03fa0cec0e703921c9448b8ac71eb6067416241c9807e039c87c80ff81fe460a091c7ff17ca1f840e480f71631039e3bd8aa10ef629bc111877b153e001c073813702462a22111c01f0ef61cd47c9421787c62f020ffc2ab05190776107834b066d011e73e8b450e761ce479d8bbe807700ec01b80471315072640387d901ee134a0e3c2750d5d071631a81b3861a30a20cbca5308062a6207fc77501fd061618a8155870237da09eca97191e2cca091cacd166503fe3bd80ff003e0d9207fc77b003e023401f8451078603fc0918007027a05540c28659196612f41b541858de21bac0a58c8882ab02342cf859d0296053e6598990827b114409b41238ef6114445880fe82172c14106806a807f17dc2fa803f2305027e04f8880807f007c01f8451016b1dec1b2403f8eea1dec00f8365016a1dec01f8007003e042c5538a8f14ca3b9c51681231f7a2a62085c77b0be2042c53741379296184a091c5f70bea335c6268ae11231042e3c4801f0b9600fc39a877b14be146c05a844d057e242c484891316562e844678e7719463afc9188a890b56018430386090946132427e8185159102d63bd8aa1003e17c415f85cb016a25344c58a6b148e489c3c28913119e1e9c3048393036613c205ac0ff007e1dec39a85cb0f12242c484891316562e844678a9d151239dc2d580610f46181c61884a319821b3c622403f8eea007c84c85f1003e41ec3bd8a9d0ef62a7c2f8877b01fe172c3c289091742244c467923112162cac5a2891111f202d430182bf007e11343c28913119e24245d0891111f2146c18f8a89185e16b408584f30dfa329c39e8a0f05d6083c345834b1e25042e28d878512122e842ab80f701f230d475f8e77156e202c40a8891019210cc2f38bc0807f146c75f8e770aae2a2407c85ad149a16a4217803f0d8e370a07fc77b01cf007c52f40b58be21dec537877b153a1dec549877b003e1e142e58a5f1216146c48988cf2462428405a8e7b147902d63bd90a1078611ba01fc4f9085e304c234860a807b19fc3a0401f816a007c01e85e30f9a398a01ec0ff201e007c01e870f0b8232ec6f690b101ce00fc091813701060e8c35c894f18d900fe07f803d0b4e00fc08591ac826f00f43ba80b5003e0e8401f80e701fe042c387900f0b8232ec09b8ded0b4e2b9a09bc505092623fa07fc03d007e007c3878b7f01ce2b1c05a8775074203fa091c03d007e042e56b801e81cf02d400f803d20da039c2e0813681cf02d4073801f007e167c01e8f8b0e1e1dec2288089225e41b42a281230292021419281fe81cf00f4228808903ba00fe2fb85f50eea02d400f83a1007a1c3c07f803d003e04f401e803f0eea02d400f83a120da1c3c88687bb021603844ed854508ce1d8465e86c106b2039a091ccbb00d60bfc6bd403f807a007c091803f027b403c2ca90c8824702d43ba801f0bee17d41d0803d0e1e03fa085ccbb00d60bfc3b141038eaa0e9201fc775061617dc05a801f007a00fc20781230392042c2f8813d0ef6040a09ec0b5003e00f4836813799763142091cad9138e43b4042410b816a17dc2fa8775003e0e8401e870f08a203fe8088dea807f17dc2fa8775016a007c1d0803d0e1e00fc07f85c1201e1b0c72e8595197642c486486bb196e22bc30f894f055209ac12d4103873e1e14485891316e22d9c13b80b902fe166c1928b8281ff03fc01f85f10eea088c2a440ffa23e02d201fc5f70bea172c3ba80b5003e0e8401e84d108a236043a3868921a2187c021878908ee11e448984ef0b06233c5f58e5e807b)))) (q (q (ReplayFast.packedGroup 6 0x2a12006c6790e1a01041818301026601ac0068013079a141c3b086c11e62291464081bd0c5e139c28c8abf049609147ba8a2e837b070481d8ecd06e9003602083030e1a19e4099806b001a14642f181bd0d6e1b043ab8f31148a320431787a506fa2222099c6e30a1a1d82006c04106020c0c112824b048a093455782eb043617a45228789121624245b88acf0bea1b043718cbb0eae06f419f8a2f02663c1453b85a7001a18ba19fc1bd073a0cfc444862e826728bc1b889b7017203ac07a813313fd17d6386828b85161ada2f4cd8516be0e7a020c6790e1a2abc3b187690d821b8465d84ef0a0e143c54d85e900260104372870d0d7e0a2e7f68a84808319e438687690a0e1d8c3608cbb09de143c3708a9b0bd2004c52a86e50516010428c877f206501060de821b044a380c02081430f12242c48488d5159e17d45ee8a670b86035c2f8cbff02fd0a2e38686790ec61acc65d87690a0e1b04277850f0dc22a6c2f4801314aa1b9400e828b02861e244858911121223545b88897159e17c410d85f517ba299c2e19271150917d63b787a516ca0d0a2f8c51908560fb47ee8a670b86152405c80e106e117a652a82270a321dfc215844320fa0fc43c28afd12220a1c44b8a450f463f7479785a714ce28bc07085488bc73fb47f745cd8e321c5c00945ad956e1f9c56a88f10db61c243d185a9894a32aa2cbca3d181627da2cac0071501103620686968acb0c5451a456181c201aa2a1c57b1c5914ee2c4804d0a75140e7608e2089fb403c88644f58d162aea0e6d00f2289072601b8039136d04f63d782d10f6503a67588a08808715042a284bf0e5500ce551800714f9005e6b98dfb1bbd004e28187ab09fa158400a80170026221c43e80330f0a24245ae8b2507660a843d981c90a862c3c2e590d1116e010c09e83cd01d1010e27e85610f0a24245928013115e005400b8deb07661ecc5d886f90efe40e42ec80430cd613d47ec807f122a1fc4179890b11aa221c43e80331d7a3d2c0e68be50cda19dc47689050c6a303a2abc5b30a2b1b343d1425b80762b520e4c0170026005446284fd0ac21e144848acf164a37ac021888710fa00cc45787b116a61ecc37c85cb0cd61dfc81c85cf0bb2434445b825b161e072435083151a222b9440388ef1cbe02d44d8891a84b7005c0098015118a13f42b08deb09ea0c7c039866d04b513d628183b30b2a04f428a8909164a2d742ab90d109fa1eac00a80170026221c43e80330f66172c1508b0f0aca0f3427a88b701d303a420245958a2a242459283b31d7a07342b2cdeb0a2a24245928015002e004c02188af0cf23234335455789fa15843c285438fe6173c81c877f1bd514ee287869108f5146633c85cc8a2b13f43c285608a07460c8214241861a090227ec7771bd513c62c384f089e70ecc186836489e31a3477244ed8ce219aa275c6e91fad060e290818284e31614026858d06a2187404580891ef61d7c78690f104e113860be85c689bf16ac53344d181c23d5a0e1ca7713fe315c52241779ef6022c6c386290c6205dc0e144c597ca39141d7830d062e0d2410f91fa88ff272400389e488f3194480c44718afa3b52204cd5d000e1022237c9f3181628e2236c5cf1752248c43688b508d733dc7c6446994d6146c52d44678b9e2df4232cb131ced0e967008007074911865f989f088b30de41b981a108b1117e1d3837308a30ecc75d44299b1646bc1a4440994f61b2453f43c7935a29a21e2c50d215d0f0e7988a44874b0c1c52c439f930a362a1c6c08d06090dae186836a86e3327c517436b86fe20943d440918da602421b4c63d10f50d961c88db086ab0f5c1ec82ed1ad50cc670190d8864b069c18443218876104423b43098bf2001c2fd40a5800e0292183c51b14d10b8646a8c270c6a32b46008f1d11850b2e33886588507137c275863084ef1a1c2c08ff084bb10744d4425584ae196404682db04aa1d8212bc6591a5a1dac12ac4671b65094619c8f7501c20ae4035424187663e3411dc86d0541075e5788014832f086c3354185830e39c20c1c63b10f502c65338de7153500fe0cb8a64800f1dd41858007007e178c058808d0e4a075c07f40b1800e06140c1803f0bc61dec058825d153e1c3c3e481f311f60f1c192910083e71b944d087628307060c00341e58422196a0c1c0b10ef6060a0c2c007030a00fc04681d70bc61c9407f41d789261c9401f85e316021a642d290b12241073600b8bd2830b00fc3e6800701621dec0f280b103071a840c183151479060e3c389150fe22424567890b10ee28f41c083a91d4a330c604807f06c20d8c0eb80ad0305049e3398e54816311443bd89d8800f001c185401f841a2c12003c0070ef61e244858877007e178c51e83a90309001e003877b1539001e058801f024e1dec0f98deb153e00fc2f180070a0e1c6c3b08769056a102c317859d0b3e05ac65241318d9a1b3c3ff412783e61dec6f581f3007e178c5ea904d1a0a169c1be8c6711c6049c3e4859f0b3a052c1b88a2709b2121482f862f0c52081418381c2824f00fc2f184e509be3b2c31786290262049c19c8a26803f1df400f413d802e004c00a8906803f007c3bd803f0f9a38d200fc77b003e2a7201dc6d71e85007e3bd8a6f0ef6007c01f87cd153d007e00f813d098a1dec52f8bd50b66) (q (ReplayFast.packedGroup 6 0x35e06a86e91fd9035604386e9081606ac06a80d703ae178407f40d7810e1c843e2801481ab0a1428440b7810e1ba42058d71247602dc0de80cf8d3e005205bc6e9081648ec6b891171d5e021c00e8fed0d661ac400a8229016e15044ed8e910abe19ac32981e6816f195c0f340878dd2102c0d58d71010e445c05b807d0292035c59a8ef504a502de24a84170399021e39686e9081606ac043807d1f16125469985cb0bbe0cc439180b712c6194433540b78356001c370842b016e2abc5218a6514ea11946a740b78d821e241158bad245d021e374840b247635c40a4859f0e5a168c35886e103561b9c36080b71e5a194c83c80070bbe172c0a4878712122c945d0808717fe184a043d1a70e7a146c3d28c3506fa021c0e080ce810f358c04340b78292102c2cf85e50026001c2ef85cb0e8e035405b8105038217c23a3c7410cd6089c6da914b234e41941fa851b0f12313c48580eb16563b2405b474188561cf43a08bad0fbd1d065198f2f14391cf650f8f2f14691cb66b883530eee039407084708d3f4084284435392c206ae0d58d710d821e940a5837d0d820d4c0d48c810d3e42e4009435386fa1b041bb86b31902168a0d5cd7102960d4c0d582e886a735c40a58b370dd20cfc396807d1eb605ec1a9472d867e124c2d2817102a601ac241807c8e4f146c5a5472588221d2a294c76d0f4614a432345958b2a429a38ec777153d1bf606e85c10a8914f674a899d16821ada11dc23b1cad109618684248a2f1654556442583ee104e150839111bd0d4680785410a8a415c20c872a84db037c784411d823a1a3c212857d0f9e1e7c2128351069a1bf20e4c34d0b0a037c7bf90ff19b20cea08ec777084a1bbc08e8693006a001c80c8a8903621de453741b19a822a8c8828a4d11e62a7a08ec777023a0d344e7411d884a1ddc209811d000e289c3bc81b10b021c720d8c00714de2a246a087831546173c56f8a4d0f46248c49385a710da22d44679125072e06c42c2854107ea2bd20d8c30d13ee03d443081c9163235dc6cb8a9f085e06c208ec777084a104c8c4902504da1e7c2c28581023909b600384130fa9047602886ef04da082c807853d162a15244ed807d00d6122408e8d610a2e348c93685a08a7b14f419c4413a312109423890190b72455482b80b30e4a479c8128919082601f2392c777139d1c763ea879e8e371734335470f876628ba379cd5d157d038e37985a52272038a37ec471203216e48a146f38036022c4c3417582ea2b0c51c46d59522369450b41c3874a070a171c2e3045d1b4e0728a588d8f022c04487328d873a3451146bb816e01f234dce1114491a66431855c84ab095c12a865a8d2f1a0c66b4689800e2822343ca1314063744508468194a2293c9338ebc8ccf2a6c0038a7a8c97287c51085cf000e28ba22ac0db08a9188600e90a88c3f1054035461b83520c2212ac25505620c12309c0d50679184606a807c8c172f4485745ed88ba41c22f5c5eb0bd918163708dac8bdb17b400946038cb2196c84b894507de139435c45fb8e221c4c00945f99fda2bc212dc8831fa22e1412d45f78d721afc25a8496802f0be465586c1002d06861bc837303420f322faca9119222ab22f4c5c101c9178e2be82450a8a389c2bac0d700f911860728a7c87f30c3462e43718baa1f0219fcf8b15d201f2174c28906f10a2e8a886e11156110435b86b90026418c2ba8ae902f63f2a13dc41d07f1093621d840f08e5092e009822920421c8c17442458b8640d210cc65b0cb2084420f806a842b03842e2854483df0ae410a419b8ce640220becf2712b104ce3908723002503f6484809f964a2e843d983b92275021e4ff8a7714ce03d462740838df62aaa03ec08300f902165d0846080fb021c0428012801b027c36083c3013e32ec37186c1001a1c341198a85029603f403e86bf050e1e941c88a2f080a05f41e6407d8d822a44370870d153643dc5428909159e32ec0ac873513ca25b43599061145e0c347828ca119fa16bc03e40fd813e32ec360800d0e1a43dc4858a85029624543f88b710dc604cc33c81ef0ed2066c3598fc701fa418411390b9145e10341be8cb483372a4454286bf050e1e941c88a2f080a0f340cd808b198907be04f8cbb0d820034542814b0dc604cc33c83010eae03f43d28391145e101410c817d8352169207ec70d21ee24543f88cbb0d821acc5428493092a052c8308013145e0e4478283d70b4e0e9c2cf8d1d171217cc67f409f826619e438687610ec60bac04f804101f9027e5228451062a027c6c240fd8e1a19e40998763060601ac557830105d61d840068a910d721adc26c8fc70026050c3c489150fe2066c1ba837d073a05e40be83df145e06e477389ff14ce160c07e854b0aea0fba0cdc3a7034a066c1eb83dd072206e451789ff0696036c6774133801a1f4a020c4af0d6d003633c870d001a010409986e30a1a1d920dec1450b4504ce006870d0266188c30c87530a0e1ae45428b7f1f16300c2cf8fb7002609ec0354133801a010433c870d0eca1b043728c811e62291409981ef150904ce0068aaf00821c3433c87650d821dfc372878912163cc45228c8116e204cc00982270a320a1c2848fef07e2344c2218a2f081a0c341c88ce082671b04640923b150901063aa83030e1a0a2c18080131a56) (ReplayFast.packedGroup 6 0x2abc11e8a850f0a242c59582f10cb20fd484d877f15450bc633880a4847b1b4454d86c11d162e040528a84802f2abc55682f115360bdc360913f06a628bc21386c50d822a443c28913119e244444b87ed11f213e44f289ab03d2083c1088a1705f2372c00b823d0df20b3c4ff821b150a100406a87eb0c1a062426b893c8803037c22686b7201e124c2a4905120fa19443358aa286a72abc3c2890b16e20e4465a842685ef136c1788a9b155e2ab43c2891111f2113436a8a8509ba2aec1788a9b155e2a445568785122223e422686d5041e2a1426e8c1305d6244c4678909159e27944b689ab00a227fc13581b90bea086c24b85b10b5e3e445df8193032a0d22178ca91155e2ab43c2844d0c7e13e448888f90da21d7447b8c1305e20bdc26a80b108020fd448988cf16ce27944b689ab157e1e946398a2f02d20f542d38be5092e345c2a48353209e02e40c9811113fd135636887851222225c48588d517f6114c323864f09aa18e43858abf03f62104478431b8c720c6c47e45fd8b7244220b0c16102ca045a2e3c2b702f201aa2c3c203041a01ac043856289fb0d3c07284fd01be2e7477744e1840e01aa24bca91171e2ab2213d17915090a6e35c86bd09ca125a141cd6f0e6105de3bb89bc80371b0437786f700ca0ae415782bb067a05dc1b9845903420de48888953011202cc7dc801a82ef3cc4077412fa3b203ba094c68d0f9e143c14d812900d212fc8574129853604a40bb85870d1a1f3c3cf850f05063b84314812f037e07046c384f100260fb45e286f1084d0a0e14d81290b0e1a343e7817721a6143c3ba87770ef2039427085c700ca070485786310bfa1b843d4904105061cca2fec065215e109c77685fd003a35a40468d2f211e251a2fec5cb0bfa0224444904115461be434c429b979a1f3c28785870d1a1e7c0bb8873025e18c427385cb0c6604a486987750eee1de40728d5f053617f400e80890352068c6da90410df21ccc34c875f0dc63d8234cc4510d321ed2094c1770b0e1a343e7879f0a1e1d142a3812910e51d163e7868d0ef21ddc0bb85870f3e143c3ba840f08321e742788129025e11c481886310e8a1ea604680890bf91d168208283092e41dc399874505521af23cecee3011a13a482041778a1e1f3c3468587009e1ddc3bc81768ebf143c3e78bc5128e1daa3aecaad182a2a423adc08d20f9156667885588d131a2450b475999a62c4c07943b7876e06bc823475795021bec53f47538eee4414019474f933627544ae83b308491d362018d508beb17d452a474b8e1a1ae23a3c6110d751d063a090b90b3e168c27180128e830544575469f872e3a7c71243e38196001489a4091944e1a7c5168a0114421cf456589e901ea28b40038a2f0ca61be438789b5127e25f47c682ef06921dbc3b8831904360b3c3c4890b1212245446a8b2517422d2c3f88cd30ab22adc403842b0fba19ac1f189dd14360e843388a2b144a0be43238f3d01211cf63bf8a1e8d3f1ddc51346538f561c3c5944613841a09aa2fcc7cf0afa1e7a136c34b04d917a61db9196806b00d480c45db8b863d522ead11b081310243bb879c881310241d985d500fe1e222eacb1b076617e45a985d500da01bc2f445d587661e242ea89150fe2394a2eac5f90c262eec56a883317ca20445d283b316a61ec43c48909122a2b3c3f885d500ea0b3c163834907ba06ec07a85da8bab0ecc5a985f90bd2334c2ea46138c2617563bf85d48c271e244848b25175210222fcc6db0d9a2a522f9c5cd16f219aa2f7c5f30bde004a2f8c0bb01dd0da618b83688bd717343b245e98bd22a5436e89d08bd31b3c36489968bc7176441845d594e21b2453645c58bd61f222cbc6770a0a1d822afcabf1432037c74487a28a132f9404881f90c9d137633980a488cb190c78f44638cb60864108820901fd07860f0821281df1ddc51e40bd81de02f429a88270225102e2eb8b4886e3144c04584dd1fc508ae0f8822b18f90cc626b833086a713e460a873f1f220cc61638806818716d40618bda85b716cc67987fa850b2e142ab8be501da3d2c3d842538baa00b4304422b8eda1dc46e641d7909208820decd71043106ae2b68ff081a715fc2a28e2701a5055e0038c7082070b6c08140d98e1a3322031c00700c501f606c807c828f051c03e414d829a01f2069c0d300f90346068807c82a7054c03e40b3816601f2051c0a300f9006e00d8156829303742e28bbc820f1dd454240ff8b8a178a06bc20903cd02de00a8a7c805f165c53740159ae200541a980b701ae00bc2f489db01c2195c438854481af1ddc05b40d589be2a4205bc1ab0d8241e400386e103563ec41a9801503561ba46b886c1016e28e43d28c0706fa28cc80784d0816f1b0437080150f121e8c2d38909159e2c943d2837d06a635c418a83b91b422b0c7a48da716a6344401b84d1033e02dc4aa89cd14b6201c05a40b7980e25244e083708033102c2fc401580321cb400a80070f01021e0a4807c80331cb4374840b000e35c437386e10bbe48ec2cf816b0fa23f9a00ac6e10e5a1ba40d58d710dce021c05b80d509261acc35880d70efe0054114801d0032001c20586c103ce041c10482030ca6452c8d3866b20ca146c21584430e82312c2e5859f0e5605ac07a80ff0b1218ac231813481ff46bc4f4807313fd))) (q (q (ReplayFast.packedGroup 6 0x4f602a8ba1194603dc59287270f6604f41a08ed2829b021c35d414385120a040a68143091601aa0efc089034103a60778ac301d2248204ac5b31b1d012e02a80231ce6012a038c6270f4d01be2b6825c80db051c03540598afe40c406e824480af037c4f3820b20610156036806f00ae01c402a8059012a370a0c6c40f0a8105562ea87a2812b1ddc4f080950ef6279204bc6e10e95025604b80950f0e24543f883b307b9050635c876303e60b5418240ffa22a1a92057c001166502ae4868608814f005486f8af6812700541788b8080f315ec5b1407580d6170c5b040058cb2196c20f8203041a03fc03540038de21bb491b4001863e029c0008005017617fc5b88387061e0ca43f48a1703d60e0c4c189ab004e000c0498f2f0f4e12b40b387e51dfa22e405785b70c763caa002c0ab04661fa4013809310ee0e1c1878f2f0f4e0a9425687e500f220bc43d818d00ea00140e890ee81572dc41c383850f4d000605583870f4e2dc47e7800102820552055c3870f4e2dc411983851e5e0e1c3d384ad0fd20a94013809310ee0c3c3f28079105e02aa0c6c7e910ee36bc0e88074815f1fa40138f2f070e1e9c25682a501262f94053830f063e21ec05d8dc71c3902ae43d8075000a0744055836080eb1fa479782a5070e1e9c2568093004e200c42b87ff107a1f944178877061e07f46008265015e01d20aac385061e024c3f48027070e1e9c79784ad00f221ec15285ff16e2055419441418fd23cbc15283870f4e12b4013800301262dc4187898306520e1477e81551e5e21dc187887b07721a9c6d740ab86ce0ef40a040038006149c1c380a70f4e3cbc2568f4501262dc418f87e9004e02ac11980bb070a3872055c7e91e5e1b441c387a71e8a341443b818c8007029c39a8f2f0da23d141c38d050f4e21dc3f480ab14ce000c0c6c18d02ba3b6c16481d10182214a0c6c0271e5e1b441c387a7095a3d14682809310ee0c3c3f2880300f220bc41f885710f607f416480af031902ae3f48027070e3414049887716e20c3c05a882910a20b240558328831b07448a340ab93a60e1c3d38f2f10ee0c3c29580bf10f605040c68daf21d60dac0ef40a7812621dc5b88387061e001c0558f2f0f4e12b458b8b0b06520e1415287e5100620bc42b8a811a0a0b240538075828201d41d582991b5d0b261c3830f06c63b6c164829887b7298c3688a5c815702ac1c387a71e5e12b439a809310ee2dc4187887b162e0e1434f8efb1dfa1a9c81140ab870e1e9c79784ad015617fc0498b71061e2c2c58b8329070a0a940aac52b1c9d041e4d38969157102ae083800716e23cbc3608a7b01561b145408b0b03d2377453e40ab800e29e468a83870f4e041c53d8f9714fe05544a883870f4e3cbc25686c1012621dc5b8830f16160ca457682a50156107c20b8be5053620a433e4155820e001c1c387a714f629e468a895101d22a0c7cb85271e5e12b4049887716e20c3c43d8b0b06522bb434f807907ea107440187ff1dfa292442b88170f0e13e458e83e2820f001c074809310ee2dc41c3830f1506254453c89831a2a3cbc3d38ca1180212b42d58ad510061ffc42e8857102e0ca41f1878716b626ea03cc2a5207e01e2074c15501d2041a0aac40101d321dc55f83ad0d8236bc13983db087e18fc2ea80e90e961b4c1d68877157e10fc31f85d508c20c3c0aa85cb17b2169c3608daf04e60f6c3a58b71070e0c7c1ad8d4f12521fc4711857d0b0a438a230c30f17b22afc3608877075a36bc13983db087e18fc2ea85a716e20e1c35c86bd0e220fbc4c940e996e20e1c18785271c2a2f5c074874b01c903a65b880e914f204e44f8443f87b61cd45ec8877075a43ac0ae8abf095a1b041878e6701262dc458b8b0b100607a447286df0d4217546ee843f0a4e118221fcabf061e21dc1d68e6717b212b404990eb02ba2dc458b8803161636bc41f81d103fa08cc02d88bb17b221dc1d690eb02ba2afc25680010bfe16da1edcbd910ee0eb4875815d157e12b46d7830f1cce024c5b8838706520094053880317ca20fc42b88290e3a2b0465881d103fa2f640ae831f06b608cc929904d05320dae03a8140812711fc21f89c10126278404b8095070e0eb45ec83db0b4e21fc592847501720daa23ac56f138a2df44e684711391024e5b88387061e33e421f89c1070e11fc3d385a70a8a15241fa878908ea24444e688970af6024a23ac7891222244c44b88cf0126365c2b685cf138910fe21f8be680f3190403c443f88fe3cbc037806d00aa21dc5b88387061e0ee41948daf21d602fc295814110f620bc42a81de884f001c4c74401800e3b7a0e4c68f0392014433a435382a60de200fd00f0b82007a17bc2c3002502962bc847508fa10fc052423d8b0e45e208bcaf10612167200bc01714aa08f408b8a9b05ee107406a87a285ef2abc548878512262d9c55f8a2f0f46169c06a851d0a92262453b80b90b1e27fa08bcaad002e08f4557835318e61e144898b6712122e8448888f91522035417b85af0b6216ac2d383f514aa27944b6898913fe14742a481b914ee02e44d781170ffe1fe4445804b080e32ac30085e686a72abc3c2890b152223544f2896d05ee191c327831f0c7207a43d28c7306fa05a415180d50b5e1f5c8fd42f7958228ba11ec017155a1b4454d86c114aa) (ReplayFast.packedGroup 6 0x1ae424689990b8e0a0c0594005802a00643bb8779054a48ec031901908e21dd476f872d08f2107c002917908c625142e386b90e623da409740198ef21ddc031857d20320a94018872d08f2389c20f8605000a118c4a2801880631de43bb80630afa00c409c868f0bf203941a6897480631de43bb80630afa406401886fd027602dc74940318ef21ddc0319019054a48ec771857d009e13c44ba8e95042a2bc42fd8cc8802b1ddc3bc87751dbe005401884fd15120d04537403180621de43bb80150eea3b7c0298a890faa29bc2c6834080a71ddc3bc8063002a00c4513869304e200dc02a87751dbe1de4029895514d609044f9405380aa00dc1c887751dbe16043bc87770682253403884f280631de43bb8063002a09dc02985a722f600c45138ac10e3900c63bc877700c6014c80780310eea02ec07782810b4e11045d9845880a71de43bb8063002a16043ba8edf0f06151405c8055006e289c43084f2806300543bb80310ef2018c13b80530b4e0552029c7790eee018c2c0835100d215042a29057081e45540598f7304fa08140d340318ef21ddc031801504ee1754018868d0b020d443ba805304e202ec2af808102aa169c08b854081031a343bc877700c616043ba808d0a0a423c11789471d660204239840f02a609f47dd902c8103141421b84e902a61d9415c902c80a71de43bb8063002a09dc2ea85810f461e942d3837d23420c142a240318eee1de4031801504ee2a246a089bd0eea3b7c3bb877914de13f41a040158ef21ddc03180a1002a020401886c105760abc15c8177066e0cf43cb918f082e0b22018c08101421de43bb80630eea3b7c8bc81e904220aac15b80310cb21e543378a270a8e0dcc18680b9074e433442f832a806300c404080a122f2083402982b7040e0aac158821100d200543bc877700c61dd476f8651082e14e429f80e906f21aec07791d91ee21e4c07f8d6501c6041207fc7791f8a1872074c7790eee018c0508417010245e4106820704221dd40a985f0806302040509179040e0ac4108820d002a1de43bb80630eea3b7c018865120ae105c05981530a8a03bc3c8825723b1020600a80a10ef21ddc03187751dbe403c04080e922f200c43289057083e105c035872b010e052c2a2820301de1e4412a91d881d3028400a80810ef21ddc031900f0d8203a482b841f00d6052c07f41179966045a07fc0ef0eee453a074c6c10142005404087790eee018c80787751dbe15242a085851d22342c2e58d4b0b463a0c00984b5093206a400e844b01de48548d089291e5e1fc436140818ef21ddc031900f010203a42d19057096a24aa074c7790eee018c80780430f2a1e6476e80e913b615244c880b3022e359c2ce40e9883e195c7b740818ef21ddc0319179041200c43289057082e021c10c40318102196200ac0a10ef21ddc031801522f203a4807825f0062045c246806b01fe0384104814d010e0c942b140ff8ef21ddc03180a1002a03a48078031022e123412f917901fe01ac3ba82130be23be40a5861b025503a6050801522f21dd410682110556081c15b8ad306a617c2050c7790eee018c3ba81b101420734388844901d201a437285110392045c78786bd240a03bc84b9133055a0aa411e80530176066419e895f12c601f211ec68f0ed61e4c13441c9836202840e685fb0d6a07240a8837b06f206a41be8c770b3d072605081cd0d6a3a5424a81b10e2203a403485110dca1c4c3bc877700c603bc11e85410a8e169c8d687790eee018c03e820503ce08bc1a681c8847b1dd43c887950f321dac18182b105660cdc05d40e9836202840e685fb0df21de43bb80630eea3b7c8078af1091a3a5435a829b00d6276c83480e9144d073605081b10ef21ddc031834f06ce403c1b581170b3a1adc0e6823d1ad10dae05081b106ce418c3bc877700c60d3c0778fc71d2a26a43c8879518f61d821b3c6e512a61ae47e382a90ece1e3c3b2434f8ef21ddc0318ab1088225fc831814b0b461d040bc829a81431ddc1a780a115110d3e3bc877714dd02863bb8a930baa0bc40778c810baa1dd476f85cf0eee1de40318ba512461e9446b8af506fa2a741fa87410a9215043cc85850142342a182cd0b0e810bc62ea8f3083631dd43bc877714de2a240d887770eea2a243bc8a6f1dbe2934031830505e216141a0c46d13ed0c163ba8edf0b9e1ddc2d38ba5124e233c62c8a9e85e31de43bb80630eea150429e8e95247d0a6e2a485450b023a5211ec01d168103fe11e820d04060c942cd806b0aea1aea00cc7790eee0a6c35c82a50bf603fc5848018816f1ddc05b85fa859301f48aa81a78eea06848888372827704e409440b78b16014c3e787790eea1be404586c7037e0b2409d8797016e18c43168743054a069c3028659128a0fbc35e42a58b72018a0d3c7751dbe1f3c31685a722f6289c3a78a0e816f1e042c58053037e3b7c2e585e50352069c0d18135133211443db892310c6157405b8602827706fc3e7858b02760a943cf42c9837e1f3c2c5834f21a604ec152c749034e18c214cc4090f4509962c4855084bb170c2b08ffc83fb170c77a4173862a290a01cc5651e9100de0b98039006e269a01cc777133500de01c803715962ff20f5c56d175d05ce21389aa81cb1f3c07285b908e215f42878ee102e63882080c3170201)) (q (ReplayFast.packedGroup 6 0x2dec2ba843b07e60f3c2f9849b0352098a1e7c3cf092210220f0c1791eb62dea049c6711fe2160c2c08e490356107432e81e917021b04226809310ea1bc437081e10412078c3bd83df081310242a48f5b1db1102668585c706f10f7e05d90d7249a081a0f0c6711702024c3788ff10b06160420e83df1b69024e3388ff10b06160420e8b81012607840de83df81c215247ad91848653392420e867117020c841f984d922c50786338841d0cba08242808b810982318c2a4899107e601f2049c6711fe2160c027841d0a0219745c081e11b6a251400e80930982318c20440938ce23fc42c08e49083a2e0404983290cd610f42fb43298e42458c3348476840f290c5228a19147e28d44f58a391286081a168c7a506fa0dcc4d2424d8e1a1d920eac50f0cee1c342bd824d08821ae414485410a8a10642ba806a830f1e940708eea8253254452c85b3003503062da85b316e22cac29a832b065211940ea8397018200c2011c9150fe2242459280ed0032006c3d882ab106630da010c02105f21e1c48a87f108f6244447c84790fda008c41182d11d02329c621801b0f4220cc1ef8187037611fc44f812909960b346f284fa88ff0be43c389150fe211ec1688b6d030911ee1ca926285a31e1c48888f908f20be43f6802307620b4223cc6d70b51008e011802704850b46168847900e63a8c00c44798e02061653e81398ef62a12010c82314b21e1c48888f9122a1fc417c83d70f42310c65584cd094a0e441ee8f3d1fa22424567890b16562544111801b006220cc40b8479035e06143b883190272032401044798f0e24443f682f9037611d41678de488eb1cdc26687a508e301cc1c9801888df0ecc58d8f4f1749118e0028aa088c31a0c20e857b0a1e0cbc23e820d009d0cbe2bd85c31c59081e3c4890b12261e94672832f119e0e5c38387050df60f14103433f83220cfa129c913119e2424592825288af083471943c58b5e1452172c06907890b8e35c8fc10ecd08be0fb83f8845b08b411782e305ca34721b8c503096e0dc222ac345103e044a198c703043e2c4216ec4fb006a2282073c2dd01cd031e05f80c70661002e00581d688971a44285847c84db01341a5845504d9112621e850508f510fe53484378efe29f2213c3930c1e1e92212c0051b71104e3808080811b0ecc11d4089811a02241844135837e3f1409a440997be1522200c2ab00310fbe2e585a11b190f8e44c8018875701f42a2438d9f8a1aea1c3d0cf21a90cee06f834b041e0cea1c2d0af1ee20e34288436b883e0daa1c1c2b50c250dfe032819d05622c120edc0e103b601aa1b6c6831c6500ae0158a0c81071d4c041436b8dd619821b3cf7321710d96254835582d20392041c083154d0d4e00e8089201e0a342a48f791e2d0d460a985a2869f3f3435d434d8d9e1b3400c430b8616424216fc01316f20b7c06b434188de29aa198c0a1003104f60398018820325341348a1e800b1ddc0028a7c806f00dc0804107806e04f202ac055020d0c1602a8efc85c300dc02a8b908593015472042b980aa142215bc03700aa3c8a155c055006e0cc2152c055006e109211dc03700aa08ea150c055006e104a142c03700aa0a1212dc05504b50a6e01b80550b590a0e02a8037127909de01b8055098909c601b80551e0109a601b805509e5097e01b805506c9095e01b805506a9095602a82e08483015401b8240848b01548fd4123806e0154091423d806e01547994047806e011a05ac055016904c602a8130846b015401b8dd8842700dc02a8bbe840f00dc61641cd80aa00dc3f140ed806e015407641c980aa00dc81741b180aa00dc47741a780aa00dc1504199806e3c420bbc03700aa3d2a0abc0551cdd053602a8e468277015401b8e2a827300dc71c412f806e3d32095c03700aa115a094c0371271047602a80371c89045e02a8ba281ff00dc6e340e9806e3822072c0551c9d038e01b80551039002e01b800a816f00dc3ee40a7806e1f82050c0370fb1020601b8055156d01ee01b8055101501ce02a8037100d01c601b80550fcd018e01b80551001016e01b805500f5014e02a87e480870154401403580aa016a018c0550ffd006e02a8ad4803301545f2401580aa00dc3fe40058ef21ddc0318775002a0a9423890190afa001482b915502a20064360804305760ae415783730036389c84e80b2803740641fa8edf023a0b8c81682350b960db200cc7790eee018c00a9019054a001482b83f50afa11c43ba8edf006a006c08e801902523a542ce85cb174a248c2ea8af4803705b47138245161202ca00cc0050ef21ddc031801520320fd43ba8edf023a428a002c7790eee018c00a847101721dd476f80050032289c186801b006203bc64e837f1d09006e00a87770d8200144de80198ef21ddc031857d203208541a68019097e1a547b74019869a1de43bb80630afa085400c82a5247611c43ba825f02ae01f42468201204a3dd414183a2800b001400a80190eee1de4152923b00c615f480c84710eea014c10a801b04be055c03e848d00d608141418dec80371dd425f801a80a7001400a80190eee1de4152923b00c6406423887751dbe289c03980ef0bfa004c1439069006212fc03582bb014e0b147dc82e7131900c63bb8779054a48ec03185fd00260a1c00c84710eea097c0ab91011ed2) (ReplayFast.packedGroup 6 0x17fc4a88b850f622e945a98129072610fc2a68cd305b609ec01182cf1c5104a61ec87a507ae1e9c7298129025d00860108184810b3dcc20f865f066a1522010c085040e001454183b312a20084510878702732d740d34021800a2a0c0428735076629644a881570f0e28dc1418911121229f41be87ed164a1ec437c8757004235c437480e1052500860108a49000a296409386b91412407414082f903d2170c6b98138810b29640108a49150209dc2e181d5084a242c1d9807f11aa244444b8909159e2c945d2895116ba069c51087b10df20a0c0cb87a30d820e4c1be8b53052a29ec04286db003200c414d8ef5067a29a40f48cd303b201cc01b8d108537170c070806b1a92143403e848b1566130a14aca81000a0a4c070806b10ea29f2149c33d0672083c5cf419787260df452c85c3004229242ff89510f420d54164849d095201ac0708ef5067a29a40f4864f08a629ec215855314fa0d24336819685070ecc2ff89510f4e245414987f116b107560028a83076617fc4a88a3703aa0c541c0878712160a4c43b8e6684ef0a0c1c08277146d0a0e1418295000a2a0c1d985ff12a21e1c149c07f05fa039213bc0050f5609dc52c429185020a3622c86b8850700143d58a5903aa1e9c13bc37d0722288413b808508820a0422c427780ca1bc41088b99203907564278a368043008453e41438d16115a042c005150629ec2ff8787121623544d78a7b12a229fc2ea815518020d946a8402194b2007c53d80210cee0a32010ca59003e29ec146802114b2050c28781d5010a2a143e687150ec2176c15a876883ab001452c83a71506007c53d877b0f0e2a141e48909164a0a443d886c10baa1be40ea84410b8500860028a8314b2007c53d877f14d217fc4a88283141200843c38a811222242448a850f0fda2c9456787f10ef62a141d98cd30f6226bc03f8b530df20a4436086db0d921d9402981b105d620dc6fe8ea107ba06ec086827685230014541878716ba254454282e11442242c4d788d514b217fc3d187a506aa0df42548e5120390a0e00f8a7b0506143c146c02115010a0e00f8a7b00422a040428a850f9a1c5465e85c4810b1dfc5348951076610944848b5d164a2b3c17087b114421be402b89f1078e3e341a48771043633c4042427b800a2a0c5348951060e2e1408b418d831a0eaa0a1c143030908ee3b186190ec9050e2e583b30285081e0108a7a828700141034011872208ec186801080db0a1c14081430026121c248806c84db1aac356863b0942133c1f18480808312ec02042478db6006a110cb3b075502d676380730169085e2c1826d221904e693289f080f70ec40404021800a2a0c3688a7d0f12244447c80210272376c63984a500f504e60028a830f122424567890b11aa25c418b8f210271008653e80210e0204e203dc951000a2a0c3c486d10f4a0e4c6398169122223e44848acf00f63cd400d8845042e08841a183d107621cec23a873e842f00145418789122223e43688c4319561334010407b800a2a0c3c4890b11aa1b444a8876f061a31cc3d286491e3a28840b4837d072607a410b82450fae3a1a010c00515061e244848acf164a244447c890b101223544a881570da2336c1c883950726288412380211f360ecc5d287a304c601ec3b786491e3a072410b407b86863d2414d883500f5098e4b883170685091e3688bd51872354431a86ff09520064428889907ca1abc0e88274804331cc3c48cdb07260e541c8837d12122b3c48888f91216235436882470ede0c5c3248f1d048a07a4119901d0041091e3688f350e160a0c47588f10762006c425834308f208de4b88220842f001454187871216235415186d112a21dbc0e9831918e6191c1388f1d06a9078642d82fa83570ff4321803711f906564848ba1122223e470b8f91199a39fa0b8c0f9068a0654627416d8a6a45bc06441178f1224245a582db02790306186878912122b3c5928f2912162dc443d869f13a60d1c1a280c113de0b6c6258117189d03063c4891316ce242c5b8830d018a0fe45ed8113046e0302049c2170865007e0b886711702024c00f8d710d8205b20b8c6711702007c370841d07e61ac40b8416d84f615d46408b7a803f024c20e8b2d0ce23fc42c1850117021b0400f84c116f6342c0b681ab17fe0dd20d5c6711fe2160420e8093165a14045c0801f09822dec13d81e10aea05b44c883511c921dec00b81ab0b06342c1f783a7040f36ec3d941e182da19c47f88583083a024c5968b810a02007c2608b7b1a1609ec1f987cb02e2078466784e506ee1dec16b416d82da024c20e8b2d04f619c45c08501003e13045bd8ff10b06342c360877b1eba05c42ba806b13223fec4d24171812619c420e865d08760ca4123866a82db19c47f88583083a024c5968b810a02007c2608b7b1a1609ec360816d00d626447fd820682db19c45c08c63003f024c13d841d165a19c42808b810d821bc40f083cf003e05b41ba820682db05c40b68b7a840f0a44168401f8ce22e043bd8e491fe2160404986f103c2056420e8b2d04f608cc2c181ab0cba07a428086c1089a007c1318b7b0b96352c05c8575051a0a4c1a9820708be3ed43d287a31e5e25dc1c485af143e27a402580f508a90f3e3388b810ef61bc443a809304f610745968ff10b06140432e86c11902))))) (q (q (q (ReplayFast.packedGroup 6 0x81c40b80f501de05cc02280cd07521152193c5d5049e098418e830d10c21b041d983b7054105262ea80a70292093a065c339067a083c1ac40a7863a0db405383ab01960a2c231843101b213241d084dd0efe0f1c36082c50872146c19383f511920b2c62c835089930db405383ab01960a2c23180d90d8219b432c83f5086213743bf8439858a146c6208327114910c62d583c6864f2c9447e86a30f5d0b4e3398719044e0c043358765087219620cec30303390ac620b865881970db406c87ab014e0f1c1d588610d82093c36786cd06a613242d387a10b6200c400c881701960ac4218826085630f1c15880b90a9210741a882d3064e0ede0f484d485a706e44338b71119e220416983b7195e133e1da80728563218413440cb81b2133c130846320b21eac1a9852710c221d43368ddd0cb23dc420b82b1070a080c05180cb04d1133e3d58353086113263d58353049e0db406c86c1099210c6231801f024e10c2264c1190f4d029e1b680d90992029c26780070d820d4c1278463003e10c66ee88750cda10c2053c28b014e098477383c6814f093c1b680d9014e0a2c2678007078e081c0dc87710d82136c10884630cda19641fa83530b5642bc29884ef16ed13763bf830a89b70db406c86c109ab377423144cf86da036412786c117321322266c1530d7510b619c833715de07fa053c42d05160db406c83ab0d8205cc18683170632098419d80df049e1b3c366905906a2001c16b83530996413c05344cb883e45a432a843184220e12053c3c710c20b141858ba92056248c01888b51c6e029a216c42d0efe118a216c30b058a0f1c1d588610d8a1b3c366902b006a014c01888a110323b9c2d5902b0212218418c8037019230c442c8b2b085a10c44658f5089930c3413044c58f621c1c26041ff86f242e40ff44c19a1e11865a9808086db18fc2ea432f926e29ca127c3ab0d8a0e820a4c32f0292093a197c461065e1bb41b644b78726006a05bc0f7016d129e0e084870c55129623f843686ef1db41bb44658ede1192036c9d700d9128e02b821680cb019456e40218b46008224ec59f0041126e88a8020810f021c010448f891e008224bc5bf004112562cc80208927166c0104145828a00820a5c14b004105460a880208913122401044918bca0082246c5e10041122e2ef8020890f16f401044858b76008223fc5b9004111ee249802088ef12140104473892a00821dfc48d00410dde3b7837686630efc19840bd8a3e02f2233cd5701b101d62bd807482171a1408540c7804a031a132c26508e509c60148270848b009c122445f80d21ca222bc7870589112633b844888a71c5c2cb41498b060522227c6710e490c86338832083cb1ba40f2400d800e0032222cbb710c110fe5cb886088730fb42f644378b3a0082219c5a1004110962f78020881b1694010429386a61d82002c00505250c2e002830a8813001478c4173800a05ca02ac00500a9005e0028016880b001473643ef800a1032006c005001900fe002803e87c700146354119800a04621efc0051a2d0f56002901c86b300141ac43cf800a1f421e3c005151d0eae0028aa686af00141ab43a1800a2aaa1a9c0050fa50d460028a52867f00142c942c5800a29d214dc0050b210a2e0028a6484c300145164207800a27f20d6c0050f010646002869c81b3001454c406784024892030c00500c22a3c53285ab000e1f4c03385cb004203642fd919902a216942cf87a7091a1ad4602905f0231036600280070fa62a3c0308067000a2a3c00382d70042172c0308a650b5625a45ec884f0f4e28b40778393067e06441458c05153231840e482bf06a2004c87c81511c320d4a033c00705ae019c5d240a5858a0082033c00514ca16ac42780ef203e25a435087351246248449388d711522134467802117b21e8c3d38c530c12181c51686c1072627f40d684ef094e064400d8305040e1fdc44f863f0c8a0fd401f80ab074210e42bc80a5142a1dac06882611a4d01860028a8f14ca16ac00382d70e6a29d4185901f109e03bc0108d7500c2019c24680d91541018600285ab12d204641c98405074e1ecc2338923124e22a446780610946181c22784c905350d1e1a3905086ef18dc31c812286e31a4402685891ef50d961fa891c80db1ae403686b680e301c44784353835206942d28c330d750d462f78d90868f413c25e81d513ce3dcc80043458f0e0b5a19ac0050fa20dc2194c3150ee63ae20ffc1e303fd0c7600382d6860f00dc01842fd8b820082003c00700410bee774802082a7054c01042519ee60942077c0ef14850b5e76f8aae85a3214444c827507ca1ab215ac6ff21090a6e00d8c18852f1b8435c90590d6e3f1c82a4295919a366400c4165888a340207dc0fb102602a406481650e5d02a60548e0a81f7206c03980fb059e0d220c2cbdb2232147c0714021830a0ecc21b8020825f0eb409783d51056006c14b831c85070eb458d8f4f1a9d09ee2c18bae84ef1db43218bc0848700c4138881702d9081e59588d50a6214dc3b6851f0192206402982a3054e1932055cdff015601241ea824283ab037c87f41978626029a094c6cf1d3900860108a79000a2a0c5a88a68822300b41ee40f1835e03c408840238c922f745fb82dc804306141d98005150600843c489150fe224245678b250a4e) (q (ReplayFast.packedGroup 6 0x2b3c5d08ca113a6030453b83a5012a0402083c78912122e8459285e3022d04065f7822e811f2894080808f0f0a242c484877f17422b3c592893f021228bc59588d5143e03dc7d285e3012a07d411981070b96071450d840307f21b7425887a483eb28045958095145e2c945d08a1f0bc63e94567893f0212235408385cb038a286c20183f90dba07d432743f9965600c41bb881712de05b20e2ca2f0e1a1a8439a85890a1e129c3878cbb09aa1ec40d88fb51a2104062c58a2f0f0a1dfc50f80f71452289449f8909164a2e8439385e3135e0a12047c007011d031621b80c388e60872060c78901232d74170408f8efe023c130828b040e0b5c46382c4811f023c0e2808f012225640608a9a8123023c06180c513fe003450b80910f190316047856f0f12242c4848b71159e2e844e98ca107f6031418683f9020209dc61443fb93de0b6c07c822f86ee06ca048caf3045d023e06189e9143e03dc07a8c4b0f1210ac4848acf01221c3c04785188187161c06181c59292299c4f6824114ad030e0618a9b15520e942bc40c38baa1e942b78397073205542d98019018603064fa8a6d0a3603d406040c3818627e40e289ee81871e244858b71165603141fd80ff0a6a1194061458d8b6a09c22c5c5d5157d161e3c4891316ce22f44848b25144a28a45178a1d13d2287c07b89af0eb20c46393828481872ad40618311062609c22c2c5d30a6f1c145b643ff87fe14da098c13105f516068468da08afb10942a740fd81fa1e222a7c47b093a054400942cd947628cc5ee8a3080bf10dc24e805f23190ae61668de4817f14d415c80bf033103de50e851b143d03a63c48909164a3b1c5678f49077236845618da7056e104c07b854f01d115e631a830d156910b61ac842c80470ebc688876f004500a6511864b1749009e31a86cb03ea1922012c029004a009c7be893e8adf10fc49f4563968a2532247c3e30f6108c611888e082eb005c0ba91c70ac6307424745638b2a485a2b0c403047d157e79481b08abb19e4171455b94c218d452e45538c5e1546766849c85bb3cec16e40b7954a29cc8708a410f120c544858909164a2b3c79480b6891321b40b9880d200a18e431b848881e70a2c162851b01e512ae25584ad188114e6474870a820f146c08341838922004a01cc03901f3176407c8c4e80e305c468880710e1103a60748ab4816f12ec5208965062a40141b48183016d03ce0798206832f2a5454d892d152d003e18881968017003c005453183e22c821f9c47307e514ae1df802109df13bc0a885fa8a3f19e4112866a8a3b052c27d85490a82037419f45158a923a5401045119c1e194a286cc431059142e24585099d2e10da282cbc7086d05e65d2850082df05e40b784fb0a91140e55683ad148106d61eb83d9035e06d2280c9ff148a302c53b44fd963e193a27dc0211baa1272247cdd114690ea624783a889f31744520442f94e224b45394221844201aa109c5d7085d06d60da821280f70ebc03d43f3881e0fca23dc47b086d0e0e07081270ce62cb420f841700d601f4112838289e71abc3558705090113c61df86bc89df052c2748d4902a513a623986b683470efc90740cf86520efc7fc8021086e068c06744e785ca42cc21b420384061396112811e87e32e0c0098491086d019623d806507e1104e381841286531c8419444dd9da2139c21b44db8c46127226ac6b7088213261df806a85cb0ac417244bb964a1c9c66980808963191c327863905460912217c42f0ab5122607c80f700a911560a2849c88733b4421b44318976144a210c06b029612721f8c1fd076f11ec1d4c48d086d0db61df8436865311ec35b432788fe150a173c9990d750b9665f821d82a612720ffc2d905ce08ea0fec485090e01aa0f1c491091a004a0efd14d1321029e0a884910939001619380a70d8217541278005090a121c0fe806a800b077c3608005049e17547b981e3096210540108153041213520f1cc8508c5077e36080a7000a093c2ea8007043a078c1b981df06f2423c16f814b02a601ac244850d082a130a0f1c21d0d82001412785d508c6377464281e303fe0b060a582a98c3e054a10ec6c1049e17540fec21109a9052615482ff034104c61f88e3e8247172c24e4005800a098407783a90baa18fc0008881000e033643082d7034e218c00840058baa1b0400284d5049d00161278463041e082410880ef02e6001414583ab029203341a8877b0d2e0b5c03586110efe0b1428d813101d6021c35d40cd8756001414580ef02e6083c10880a702920e0436686cf0d823214336882d0412218422680cd0842034417287cd05ae048c0afc77f0589048e1d4851b026203ac07c86bb027e0f2c43c8877115221b445a8df111020bbc0af812282931b04642882d075221841f084150efe01ac162877b02b2146c16b834d026203dc07c80a102ee087458841319d720ca443686a322b9033622686c1190a0fd4053820f105a0844077800505160eac4308207008a03341f084150efe01ac16281590a3603d405e834d065218f405040cd86b20b041038c85229a03bc1d4817308422f3c69f80cb0172115407a82c5091610ca002c0a707562184360852702920d442ea824f064e0c7c23188750cda377409382b104323134104882d00fa056405181fd000a40c409882c51ee6) (ReplayFast.packedGroup 6 0x1e24485800f0d0a04640008bd9157e29142d386c105ca32fc15881530042138c184832503520b9a08cc78916ba10fc170406f80de289a046ca231432468414191ac80df2a8c007835302720234037841f082e050c08c806f083e105c0a186851ee20c0c080806a82871a143708453021632fc2fd81470aea0d3a046c6850f1224245928ba50b960234378814b05fa1272046ccbf056219840f4820d011901be342841d0ada282c03786f1028638cc035844b04b212e208cc6f10203052c17e84fa80db1e244858b710cb2197437881e905fa01b2046c153011a009617e8024811b152417280b9084a30ac610406d8a9202e45c54025892e01aa007c0070017003c13080d90646003c08c82d700da17fc13080d910c20094293873503c203bc12383e302020c340468269034e0a8446b886d03e202a40fc8005075610143238255046a22041f3800a83f3218413480b90e1a11043bf903103ef0b14120820683c30c3c00083ad110224843d98bab0f620a842f482ab058e07dc0fc81e080db001c00780d900da0984191cac1074101b61a9800f02320984012832308c60d0c490800108121e9407783ab0d8201b412f4343858a0b5c1e383e316f90c8e3bf824684bf1c3416186b708a63f1c2ae40e39a1e2184187800115860eb46a7886b1102135c735825f0152038a123c00f08c508de3818413046e0f041a14015802a00620e7c1771a5201ca00acd0f002a1ebc3d885d3099d060e36e8246801f073c0038183001e289c551839108de2a220ecc4970dc614aa0c1c007001e2a8c0078a2712ba17fc012852719422afc5ec86db01ca059c13441038dba1e941518648801f001c115800f098a2b0454d400f8456131455681031522060c52a8785121623545b88d15001e0034379400f953632844b68a1703ee3d1c0ec8031001e1fd20c1c4c502062a444b68a9b155a08ac0128527089a060c006877f0f1217545548a7712161e9431a830d072e0e6443d8cad0b5e0fea0c1c4c502062a444b68a9b155a08ac0128527142e07dc3c3890b11aa328468a8f470062222c1918cd4820713144b68a9b155a08ac01285270bfe11fc3c3890b11aa000412a8ca1148a2aa40c1800d0d82285c3d281030f4511be23787a685ef0ca417b44c5845602463c4856f0121114e3b08fc70d6d04e622887890ade04e2036c3f30e1a114c26a806d13ae0bf424e8575064a1aea260d24d17491196180823a83eb11fc0fa432b876a374a008c3b300210c8e1a982e38d82175438686b90d6e050433b8fc721b60b8a168c2fd0af9040e7a38354811f1c3435c86770a1e023c3b281031f81060e386832909d20b0c4eb818304390b2623986be84572894517822b0e6a1b4463987870b4e242459287a507662e9428891a10f62172c37c8437093a153c1df84730296054c036805d00d508ae1158233145e1c3c5158a25127e1e1c485890900fe23545928acf135e2e943d88b530b961be416887a304c63cc42d38a19093a052c1918f1d048a1922115ca2f144a24fc012852714021e1c488890911f22c9411586d118e61e940b489af19562e9430082c884572894500878712122b3c592890b11aa28bc49f80250a4e28ac38789af174a0bbc3d88b5300fe172c37c82d10f461e9479885a7234212740a583231e3a02fc00d84c10c9608ac15f857c86471a6c65d806c85a31be40128acf164a1b042ea86c90db600644748709057e3ca47da84d505fa153a152c3b91e92157a115c787121626bc630893f0f4616c400c801b12122c94687880911aa28a44328585098a05dc1da82d0817f05a43248f1d05460392047c50f0cee1d82012c007004a0364145808f074202fc43588f512420b5c1308861061a3d247cd89d30456328401d801a845702042098b731bb502fe01280d9011e0e84145826110c200ec36887a313a623542948b71165608ac23280be804b009452e808f14c62b0450e4025804a073e51282a50ccd00960478025039e289a012c007004a023c5158a2f127e31cc3c385b30b6a242459289af1f36006c25d873c8627146c16ecf9b020d0a7e3c4891111f2242c59589090a361c9c16e8d9f020d07163c38909164a3e6c3d2891111f203e4393810700e60a7c44e8f9c811f0c4c04783c704c2031e773828a804b1e244858b2b16e2328406388d5004a0712063c76f018d0c4e1898a1d12921e245ae800705c2299a189c08f0626421c047878912162dc4595831319420c8c87480c703890c8e3c4890b0ede1dc411540c78eda18e431b8095018e09dc1954313800e288c51783d31cb506ce46b88a90c9a1634299408f8366023c231422b91aa2cac115887b1942274c1898271064614d21fdc5210a460fea215c3991c961e9a1fdc0350032223405084070a6106ce00381b287f3052c65d84ee854b2564060422f891615cc28781f58aa218aa0d9c08f03662a8c047878716ba257417041c58f16242c11587851216328446a89d31e7e006407f8ab5062609c48248b208367289c047c0070efe023c14582c50a360b5c13080d910c20c341f1825f034e08d415088a91c2618dc0fc8095018d040616b886107c60a92047c007011e299c50e89490181023e3bf808f02022a6c53682db036603e43c4890b12122cac5b88b25159e1c9c7d2869f17d2265a080c08f0ade1e2448589091656))) (q (q (ReplayFast.packedGroup 6 0x12720cecf9b022d01b6000841d141607ac0368c8303b50636000847f094a11cc1df825d1ffa1b946f6807c82c72a8c0b18a9282cf12b4182416392ba28f4922816187021e1c42780f7029a0a0c85f8f310db603920a7ca3521ba28cc5c28cd3022d05361d6807e829300042bd818c821729ac52d84690215030e1dc8315164a2b3c0618d4e82871e244848119947a0ee418a8b25159e4874061cf2916a6030a07bc3810f0e213c484891500fe16cc59287f1217e353c56185e908020f5a061cf49039902be000820b0402170c110406d892e268a014c497084a0db2008c1c900e60a52005c31f000300a418e87ab000200a41d0826110c20f8c005830d04d2069c31f886310da004443f8b25157e2f647a28f9b16a63d2436b81670279018e5c282dc805301b40578001000e08ac5178a2b127e1e1c4848915164a1fc47cd802914020be40618a1f19a6102c031883701ee007c50d870f017601fc5be8c3681ef01b40618a1f000228ac0038a2f0f0e24245928f9b127e287407b8b851d46041a061c06d000228ac0148a0105f2001c517878712122c947cd89150fe224fc2a6870f00fe3f445a987b307ba00b408c4029800201b45158007145e1e1c4848b251f362d74057822b127e050c50f8cd30816020438780290f621ecc12d814d0df2383c2e58a1d143213ac10184a50b86030a0a1c77f015d046604581cc80db001c000878712162afc3608b7107221e9c2d38119028602bc1e7801700da299c89f830d05ee0ca48b88491037e0fc48ad87ad0c5d050e00381430232149c1c8800112da005c2ff830d0f4e10ac75187a50dae03920a1c1190002145a057c007015d04e62ff80e482632a2c3628a8c80cb121437383bf00ca0fc2080c48b03fa0db421040bb8f1a244c5b389110fda040402280bb02c21e9c0b18167179502ee4848b250816011406e80bb0036242459289110fda104c04087b11eca0ae205dc78912262d9c2ec80ba822b006c209410b9f4a041a080c6d905ea1e941518d7281c700b408a40dd8dae13dc3d184a9221503362d983fe817722545a7408b9e6e0204755801a80830a040fe403d814e0edc009401588fe150c02f400f8bb20ef43d94003892e107c1df8041098500060038015001e02bc01e886104c20b5c000877f000607da037c66d087219aa000c03d04c2003c077800111020b5c31f83b9019900f600780af0cda00540378003007a12440a8808b014e103423f81a881170544248808b001e143c0538485090e07f4378840d0176013c0478321093102ee3368303041a09346598660807b000c33685cd007a02ec23f848703fa1bc4085819d002502ee01e80510b9a19b405d801302920d5c060814301ba04e40a5816f2171037624e84370296053a060c227202902ee3368507091a037424e887502960dfc035403d8b9a19b428781010a1e1734336803d009e0c8434b814306fe01ac0a582fb0182127201ec01f0b9a02ec00982d3007a1b8437886eb026102ee809848d0752089410e40038cda000c05d849102a2038c053840d0353121c0ef40e3837e0544248808b0cda143c2c4844f094e18ac378848503fa038c1268499081902ee001866d0b9a02ec08580130292121c0fe86f1033b0bfc3b186230ec905262e6866d0026031c3bf80dd0272052c17d8ed10cd617cc073837a827319b4378823b03fe0bfc16a8ca8821719b4283848d01ba04061bf81fc81c70acc0a440dd893a10dc0a581de818f17343bf866d018e004c11382d30e361bc4768848705f5031e3368507091a031c0ce81fc818f19b4273849d02961bc205dc5cd000619b42878589089e02ec34b837f028607f403584a705f60306246849881771624287866d0a76013421e847d0026089c16983010cae0fba037c06f015e00542ff800f0c7e1cd409c893f14321dfc8d083ad0176149c3c487a5122a01fc3f891ad1ca612b407240bb875a287c49f8a1d05b61e243d2890b1212245403f8b2b0fe202ec729830481772e845928129143e24fc50e80f71f4a178c08b83b91ba5000e43a847f0afe000c2a28ddd01a6037427040af9302118a048c50f06e101be517806d815e291202fc47f0ad6122c02f4015802a0f1c13080c7002a0f1c16b826110c2003c037866d01c603bc1f1830d054207a46f1865d02022c1200ac01501762a4200ac06d002a06a2046c70d028101b6046800f00de19b40a18015145e435c1c8894100da07e200ac00f00de02340a180910f1224245ae8b250ade00a400a81f081231dfc037408d811a06a4046806f0efe024450e83d3143d0236007806f10ea042c0468a2f001a0e443d287890d82242c643800102022912046c00f00de21d408582fd003e1dfc3c48909164a0234060851c811b1e244848b251216023400084c083f307a45824143812e25146f1406d8cda0404036406f80de050c0f0c3c7051616ac03080050f45050e0378143127506a626f8554828702ec0378a5f1dce289a037c06f08c5038e00083ad12422df407140159a2a0052037c06f154503061a981e080df01bc05dca2312aa0302037c06f017606a4007878706a6242459281e112122c942b78143144d07c61708a2883c30a5c37c87130f5e1ec42e583a70a9e07641fc8f60835346842378a38828f0bf403541439a2a2a7400ac571078a0052037ca2700de) (ReplayFast.packedGroup 6 0x5240b0870d06521ae42748fab016605ac24e91a503fa0e8c13f8337067a03441ac416b8016001c228802f0e1a13a419481230f0e242c5958149039a06a40b089150fe2242459285cb09222e946018a451536299c0e183a5014601fc7988e530db6042418d82428167000427486b7077e1ae40b5806b074609fc059833c82d713a40a28c03010d0586003835305c631fa0a4c00102461e1c4848acf164a00bc38680070efe07c423f818d24ca172c0bc4123800200bc00380390cf2003405b877f03ee1e244848b25174a172c06786c119761e94243837d093a457c0b5829b1fc9033e386867906521adc35c84e91da2147c28c82271c06004c18181f30936136c12640b780021c3405b8cbb0dca038417e8549168218541f68e030a3102de000877f0e1a1adc35c84e91da2147c28c807d044e2da4701409f862a0a9201cc007005e027c00f8039039a1e1c4848b250292242c9198b2b03521e6c11885b5019e353c091832f0f4244a45a585d9037e02da091c1cd005e027c00f803902c21e1c4848b2512162cac0d481490f3648cc11885b5019e05d42ff844d0f4a048c0c741618002052404f8039005e049c22886c10f121e944848cc7164a48cc75e818e82930004017809f0ce2079400f877f08a21e1c485890916562c9456781a902921b046b881591e62033a0a4c001005e027c33882cb0cb6106c208820900d6184404381590d763834067c02f013e007c01c8a450406290204fc0070072027c2ea81cd019e48cc89281df198d033e0008039013e073406784670f0e4494485837d198e23547fa8c10819f1e244848b25159e48cc8928bb1226e13e204fc09f039a00e43c3890b165606a406784670da20582067c09f039a1e1c4858b2b035231fc2ff8f31019d027e000802f00720fcc3bf809f08ce1e1c4848b25159e25e42d3910d06b213e428086d1174a1e942e5837d086e12741ea8339077e111c059409f800200bc1f9877f0072128c3c48909164a2b3c4bc84f90a02169c0a481eb013e3cc20a4c1f90291080e5198a3521ba3a8c16e41618072290401c8aad152e140c0b041f59c7a40f20d3c6d1033d048e1c481690f122424592890b1012048c37d8c3d1d7a0d74136412394c229c414f8a10819f00e43c4890b165611345228a4114663ea451a90dd05b63e940e2409f9f521b442c0404f80d2125c0674039800e000402786c1005e07d409187890f46169c4848acf0f4a0df401c83590efe140404f81638b96069c19c41238002058c28781f5007200bc027877f0b12048c36082030de2113c0e080db090e1e941be817f1892021a091c0011976036c0e086e10d820f2401784a7090e124424686330eaa092c0f7896a809f000401781f5043a1e244848acf164a00e41ac804f02c6023c28786770efe080c280869704420c8476e8ba500d607f40438122843b00bc0b18039011e07d433b877f043a080c110cc4d0001087600081630b1200bc3bf8039011e07d428782030d2e32146ee844f00d608240fe820d810e13ea101c5d50f4a331c0ef867a807307d40b1802f0cee080c3608039042a1e243d2890906fa331c5928acf0f46083400085a708a21dfc59684290a02086c3d990130b96032c6598aef08650856000850f0b1213d41a5804d0cea11f425f86f48073000410181f508a2058c39a802f0d421dfc0068cbb1a0e2c6c3c48bb112122b3c21482cf0362334c01c8a56840700040b1802f024e080c2ea81350f4a331c106c02f03ea1e244848acf0efe077c28041358002143c33b85890696013429d8fbf089210ec0f380d10269080e0b1850f005e19dc006824d06061e244848b25174a172c0ffc1fd049a0c0c38683290d6e079c1df845500d507d6017816303fe01d6000850f0cee15ec23f8215029249942a08075040a0d640fa841907aa3dbc24882b30bd507fe01780af02c5079e2e69029002502be000850f0cee15ec02b847f03ea08540a48491015e01d411285cd03ce0c0c157823a83f3000400f8225040201e40f3827f04b9077e3c4890b165606a44848f31164a28cc51a8a3b19a626bc1884163800e0004017867708a2058c0e687891216242448a8b2b164a1fc40d48c7f03d61b040fb8127190a313434b81df07ea01ac84d924902b22d4c1c0834d0bd2073a0fbc78918fe1b044848b2503d624543f8845106a600bc3de870d0ec60bac6c14163805e007c0e6878912122c940f582f1000207343c48909164a07ac4898b67159e00bc00f845103e2085c0068341117a2df40b141f18f12242459281eb06a600bc1718f3083d7130452241df8cee1c3404b86e11c5e039c276845d052507363bf802e82cf27cc60389ec82c71e244848acf164a29dc5358a6d0aca42fc6868c611d520ee4794801b08c100be003802e829b000406f827a8287414c000402f805e38d208ccecd0c5d00be551802f147a297c08c8a9d028629bc64c878905b603e43828707029a04a46e14143839a17fc2a681428233000451e8315005e297c22881cd0bfe1cd40b1863f0d422e545078167164a2b3c08c8bb116a601c20b3ca3d12ba21fc29688691e620bcc0b341419732000202fc6b90d6e050482a86831f8d00be00081cd08fe49940b1832700be1e244848acf005d07365518a3d15120e04141884e837f341405a8a608353158c4a441a795de)) (q (ReplayFast.packedGroup 6 0xd1448589111226235459587ed119e0244055ca9118c225b406a8a670f463bdc3d38b85030600643fb889f015619140f680ff114d04a61a98057001e024409a82e30f4a04a43c4890b121223544048b25159e1e8c0a2d08b1b5204de31a87a302d2003c1ad8f271aa23c7408180350086226c42b83b3174a326424f82630e0e071a09aca5f026204da048c00101be160c886854705fa125c207806b22d208140a9845e80af0004007813500ae02440a781450162431a0a2c001001e053c2ea80570bfe08cc0a287a50f0a242c48488d5164a2e840be81550efe02fc0ab8a95149629b466983930a3631541424157801616cc3d28169096214a413783fd0a5e09dc1518307156902fe0be8a5d0ab602fa0a2c001001e053c02b8144829f000409683f903fa039e010803d077e0d9a048c00f026a02442ea80e68293122c21b40e7810e4284348804d0b12143c23e83f5133d024600086910696013433a8d0700d6021c08083f901ce02420a2c5d50f0a242c46a90a11526420452f4135846604d40a280d523ca003455141458262002c2ea87850f4a242c48488d5159e05541ca8393211636a41d982630c6a30e478e82448263003c091812f80020fe409741238f0a2424592800f07f2048c1bc90b906ea0e9c5aa83cd0f6210340d286f9026104d6000834b001e3bbc1be8f7303b217543d241298002003c1fc812f001e0fe4094837921720dd45aa83cd081a069435a813188e61acc03784d4825f0a241748f730dc613c2094c001001e0df47b9800f0dc631dc29541238002003c1be8f730f4e419c37185a70a55018e0318964813b00043d2809d110903de25d8a0681cf121424684770865021e00086791a0e04d465d821480df1d1c0004039868e0002017c68319bd00ae0578074801f001c007401d810e0002007c02f00720074007806f0f0e2424592891111f20f3c015818f18fe1e8c3d283c30b4e039c66386fb1d7a0f4489640e78efe2e942e5843700020efc3d6914d0c5e18a45438b3d053500ae000802f003a003c0378787122a1fc44848b25121621dc360812700561e6c91980f722821e841188869075a1a1c1eb85e907b236ac4b2812e805700bc007806f0f0e24245678b2512162cac3508fb100561dfc5d886d903521c0c0ab814e80df007401c800f005e19b404b822101ce31fc0fe87890f4a242c4848cc716562c94567877f03520f0c5d88ba50df21c1c2e5806f04360e7c1c9814e81cf000400e8039001e00bc336809704421b040938c85229a034c0fe87891216242443b8b25159e1144282896d148a2aa4533812907021b3418a8c1706c621a4029818a81a70d4c3058384816700040938b2d0676318c25f805100d60e0c15d80ca810f037c62480d2809f0004339820f030e06f2007c00f009e048c919818f0f4a3e1c663400f809e048c89f91410f361e8400782830261003e000802f003a048c02780390d82049c3c3879b0b4e1e848a0913f12122c946a78681122a1fc44898b6724ca021c92a88bd065e003c2eb80b30d8a02ec50840b381ee2a9450986cf0a06095a027c001024600742288fb1009e1b046b880e105fa152432b896a809f0004017801d0072049c027832901861e1c20b8909164a1dfc3d88ba508861be42e586b901ce19ac32a83d501660ab47ff849c82470004017801d007219b4110809710ea01ac07082fd0a92105c106820918923e546ee41079022177207ec51b020d037650b80dd14a903de36b86cd1549030e0008a8703b6051c2a440978cda088438680971bc638bc701894f0efe1d6c335401d800e007401c80c31666175446a87a5198e0e0451d8635059903a600085a70a4e18d46a880bf07ea17fc1ef40c38a4e00742ea87870f46242c48488d5164a05f43d28cc701d228ec06186350bfe02fa074c01d05e1030e5228a3b14722ec45d289af0b5e1c1c0e4409f81623562043c0010ad6414477a83350a81018e591817c80572ab404f8a40803b00e40178007003a1e1c485890911aa2c944bc85a700c61b040c7817d0f4a05a43bf8087018600ac5228a33146a28ec86e89af05b9030e0008007079e3ec45d88ba50df2172c29e850908f6127406183de810f00e400e80070f0e242c4bc80630d8223540be818f0466119c7d880f703ea03a42ff808681ef001c00e80390f0e018c360802f12f21dfc233818f0b4e0f3c4848b25174a172c87d850908f612740f580c38afe10c408c4063803a001c01c8787121625e42d38909159e2c94595802f01861dfc07e81a9005629145208a33146a28ec86e89af00c500ae0158e43155900ae3c3890b165606a4798838101ee2a5c8ee802a81ef1b44531850301ed030e00e800700721e1c48589790b4e24245678b2516562354350802f04661dfc23380fd035238f42ff80e901863ec2074cfa901d103f60008329000e0f3c027851301fa49942808ba50b96154a07ec001002e2cbc1ef86f9133a108a074c00b0f461e940b48a41146228cc51d803b080612c2061cacf164a030c007809f081602d452e8087862a03a200ec001000e00e40918787029200bc0b081cd02d61b0465d87a507920df42438909159e0074280835902c603f200ec0011976121c1db81c101b605fc043801d03de0cf2043ccbb028a004c3868443010e08a412587510cd505ae000802f0246) (ReplayFast.packedGroup 6 0x47c41c8145804e1a2208fc0c5028a047a07fc0b101fe3f4a0c2c0070d823504080828102f20a32090c175005f048401787a2810b02c40cd402f830a0484017877f005a001c00b80850f121e9c4858909054e2cac59281a91f36042c129839501150616017877f005a001c00b808514c62a341e98a7282430484042800f005e1dfc913802d033e001c00b86c1095a1b1436c8da90f120bdc485890903022cac59284451f36102c039810b0b620062090c02d000e005c042819f0242489c3c287a5088a242c4848b2b164a3e6c62d85cf0726042a090c77f005d02260d3908a810b037c007808901561524042841f0cae070a055c49705fa070c0b0806a810b037c2a28549010a105c0c7820502421332044c02d0156003c048800701be00bc3bf80fb02a200e43d287a306fa169c10b85491f563a540d08089086d03ee0f680250a2902ae017802d001e02c40cd81d506fa064c05587a71a82169c01c83bf02a2008201cc6c105ee3502017c02f005a1e244848b25000e474400b402f805a001c00b8787192e003c0178185045a07ac0168007002e03ec2a687871216242448a8b2b164a2b3c3f88ba50b9603142d38a5f1512343c2e98038830b03ec017802d001e02c40ee80db041e08041be81c70f4a1e9c360819f0cbe1b148a684151b523ddc06840fb805e00b410580df029a0cb40c882fd0b4e1e8c36081fa805f00bc016854d000e005c52f8a890b561e14129890b1212244c48a8b2b164a2b3c46787f11bf200e608483b30f6203ec0c2402f805a003c06f8039065a22b401784bd0d8235040c981c30efa3eac1464001885a0002005c00b0961032e065800080cf019c00042179822000210acb95000103ee00580fa83bb077400042118016090a0eac1d5000102160428000841f13d4000419b83360002105c33b0001082616f8000840b31240004203842e0002100d17f000107960f28000837b06f4000407d80fa000206bc0d700010346068800083f7086400041f98c420002093c127000107de69a800083eb134400041f384a200020f8c00b048907be68f800083db117c00041eb921e00020efced7000104b6096800083b70f7c00041cd851e00020e4d1a50001071e4f18000838745a400041bf87aa00020d5cdcf0001064e7b98000831f3bbc000418d9eea0002070c0e10001037e06f80008317002c0fd4187867a00020bfc3390001032600580c882f30e6c000416d873a00020b5c333000105861088000828b081400041438412000207fc20b0001036e107800081a7080400040b186960002016c007005902ae0008bff03a900be00080df19020cb2016c001015602c4017802d001e05d4551866d0442036a055c00f005a02ac01780ff0cda088406940ff81622a8a02fc35307f2199402f828d084a1ad420640db8c42033606681fd190a039c16084fa81a7033406940b1800200bc007802d015602c43368c4d019a377464280d3041205d40fe914d01ce13ec17d82a8819b000437086f1073a052c06d8c491cd102c60d6800b001e00bc01680ab02121e1c4858909122a2cac5928acf0fe202c40ba83b316a61ec437c80cd14be283c4ae8a4d170a0bcc54e82ef0aae0a1401880191e92205c07f8319006e0fdc0b640cd88820402058c00b005a02ac3c389150fe224245678b2512162cac2a6802f0c7e1cd4084835301620ecc5a987b114be2a24507895d149a2e146038d0f05e60a1418280fb019902c6000800f0156037c827905109960bf437840ab80020d2c0a1402f805e003c01680498d060884024805783fa039a017c02d001e00041a984f500921b8409783f9005e017c068838d0bf5012600086830d2e31347b9806b0296036c6248566805b003c055816b0f0e242c46a8179005a02c46ac80e7090e2a8c65d870d09a900b60bc805702d602ac00781610f0e24543f88909159e2c944888897121623542ff8735001e169c07385d50f4a05f40b480bf0b6601245068a4b174a2a541c983b3193200c401a801b00322d4c3838891114205dc27f84bb005a064c21a823907b9012600587871216235400785a701ce17542ff87a5017e05142d9816902fa24245678b2b021214a40ab826f135e07b4121877f00920e3c1d980a882f302ac0bac00108fe49920b5c0010156015c00780910f12242c0b58a1714ce2e1401383f901ce12140fe8f7321bd009e54d88d50baa2aa46ac85290c6a009c1b4896f04e105ae0078091089a05143bf80490f460554360808e80931e244858b2b0352242448887ed101223542ff8735001e169c07385d50f4a05a42ea8b25017e16cc0248a6d152a0e4c07c831080932b3c5928109135e00c401a87f911e201241d981370f622d4c5088ea10e11058e3938cd305090516007814502c31e9c0aa837d00830fe402080e6828b1e2448588d512ba242400785a701ce2a4c2ea90a114be14a478e88850c8e040c2da81ab0061039e073800082531b0404785d481cf0fe4073404180820de2055c05706a61cd4094878512162444484891311aa2cac40487ed164a2b3c46780ab026a04c41718299028a419a055c109153602ac50b41298002003c09480df0f0a242c48488d5164a058482883df07ea3a5421b80210b960fe45d28d5882c300042d382fd092e055403583f908bd04a602b87350212003c0948a9b142e)))) (q (q (ReplayFast.packedGroup 6 0x2cac5678ba10fe2257401989f714de297c28d8fa500b216cc07a84d300e21e941c98031003220f408e8935152501c600e89f721ea1e841d981b5153d016652f878512162cac7d2851b12ba242459287a30f4e43d425582a7169603b407e8ec5153d014e01987871226233c4848b25004e297c00780530f46169c2d5857d15120a1c24580670189014e00e89f7001e43d40c283b3151202243d881b9153e1cdc3064033801e009c0a7812f02462a8a013c007004d00be3d187a502d2149c00e810300161924029803103e20cfc4458009089a101a013c1ad000e00bc013803321421e1c4848b251526014c2b58839002d00ce01787a30f4a0df42d3800f0afa42e414384590d7e019c24980c4804f009c01940538f461e1c2d3890b06ca1502019d0a10a9a00bc29382330f12242c3d1895d15261e940b488d50c92040c78e81f100a614940e9887a804f009c007402f805e1b44549402f8baa2a7c016c00f003a053c09681d907f2064c035837501c20bf47ed4027825a07641fc819300d642e416840238e0e03f200ec033005e05d400380ff0bfe04243c4890b1222242448a8b2b11f22e843f881a9004e00743d187a502d2008c01d802d0d1229dc1d2839318860be4029801b1c2e20dc03d83dd037645240c48ca2805b00bc019801d0f4605d407f878912161e9401385ff122223e459581a9004600ec0b489150fe224245928f9b0726006c07b8c4305f21c0407c8412804705a450284790726039200ec027004603fc0178175005a00cc3c4890b165606a448a87f1001e001c00e85ff02121b0436b86d900b201c4344913f170a0be403282f700a6064c0c08151106e0dd40dd8c9280e303fc003802f02ea1e2401380590db2242c59581a912122c940388fa5062501c63608027005a00bc07f878912122c9400e85ff001e0cbc1d98f9b05ee060415b40598db21b5c4858b2b035224245928a5714ce0ecc7cd840b19a601fc09e4027804618fc07f802f02ea00b43c4890b165606a448a87f112122c940038aad14c6401c539805905b6394c5c28cd316a60a14182402381fe00bc0ba80330f12242c59581a9122a1fc44848ba1159e244447c88d5000e17fc08b811b00e204443d187a50076199c3448a77074a16d41c98d091956009c00c8e1700461a8429c411b81fe00bc0ba802d0f12242c59581a912122c9400383db21ea1b4436c8a6d170a0c4a08bc0ff005e05d401680330f12242c59581a9122a1fc44848ba1159e2c940038109155a298c509900714e6438454b805905b6178c7298b8505de0ddc4b78210822301c402c8033005e05d408b80ff14da253422b8a0718e60be44888909122a16cc2da88f9164a1fc44d78c4319563e6c380847501f303b4088407180b200cc01781750bfe25245028a5d0f0e1e8c48888f90f4a26bc23c835480b300cc0178175000e03fc2ff802d02122ab45318a1312ca29cc3c287a305b61e9448489150b6a0e4c59287270fe203f402980ed19a60bb465c4033803a02c40cd8233005e05d400380ff006601c407c80590cce29dc4b683a50f0a1e8c4858911121216cc2da87a51d46065446a88f9159e002c018813b07fa00dc0b8405980b2045e22287850a361e94485890916562c945d087271e7200ec08d405981fe29b44a683b30f121e8c03f890b12122d742d988d5164a2b3c12d87a5135e1ec4422800b0062016411b40f980e200cc00e80b1033608cc0178175000e03fc2ff894914ae297453383b30f121e8c485890911aa2c9456782630f4a26bc3d88cd306aa104c254883b0316193a038c033003a02c40cd8233005e05d400380ff005a2ab45318965200e29cc54b878501f22d3c03f82db0f4a242c48485d7072623545928acf0062002c14287b100e201661fe803680670074058819b005e05d400380ff005a0f6c87a80330da21b644ac8a6d0f0a0ecc484807f01fa2c947cd4033801e00b400e80b1033600e40c0800721ea00bc0ba83db01fe17fc0848965200e29cc8708a970f0a01fc36e81831212245408b8833164a1fc44ef401d80660164017800f01be15fc08f87a30b4e00742a5841f0325047e017857f01be01643d185a70a960fd43d2837d042e07a427e8a92806703fc08f8a6f14be11140198785121600ec02c87a516563ce44848ba1164a146c393811b8bc63e6c23840d183a607c202cc0590f12047c36c803301fe242c59581a912122c945d28a5f14de3e942ec851b03390166068811b005e00b40a68191023e1b1454e81e500b1047e0168a9e81a3046c36080ff005a003c058820b01b6083c10081c70cbe02e41fa8415229a1e14068890b1eee2cac52f91290a69046e07f802f005a001c0ba8a6f14be43d422287850a3624245928b8519a62a7c36c819c81ff003c016802f01fe047c3d185a70f4a0df42bb80070916046c0a4849d079e18b425a814b040201ac0928161030d047e007802d005e03fc360811b8aee001c24583cf023e12140fe8193040205841c381c30342046c13e85690cbe0fb4068411f891615dc0a4849d014e18b4314814b095e13640c9820100d6004c092816104f207bc15e40ff8efe003c016802f030a1e8c016802f000e048452f83cf0916003c2bb85a70b6a0524053862d0c5207043d684af09b2064c035801304f20dcc82e82d90f12242c4848b2501fe) (q (ReplayFast.packedGroup 6 0x24245928b5d0012007402988bd153a0cac1d98b5300c60cac6038d0f03721b3c0084063856e17a4078805f86fa015e05c80ca80a700744fb4027801e1b84332821507f2003402f857d084a10342598192802b06b4013801514bd012e034816103190056004801d001e00540208aa3003a1e1c4898b67117a24543f888cf12122c945ae8ba51512343c2e989f70766283c54e81b905e60cac008404181b61a140a0836b0de203840e14027835a014c52f402382f20a044a9849506f1003602b817900810026003801d0046009c006912506fa0024000800e807342e40f1849c805f0f3c08c40278012007401380230f0a24245d08acf001a02ec1ac802f0f4a1e8c1be85a7001e0074044800f003a12742a7843715de0b0c1df81ab0ded00be004801d001a008c1ac8027001e1b0401c82c302a2019c3d3837d034222241748281018a05fc206817b0991002600e80230f0a242c0068071224a05540b480bb12122c940cb85d50466244c5b38ba1159e244447c880911aa00242ff80bf0b6614a4005852f005e27fc53b8aad08b606541c9813a805f1e1448588d502aa018c2ea8157089a16cc8928169005e012c03a4071801e009c019800d004600743c280bb12122e8456780710f4a1e8c1be85a7018a02262e588890266022401e82872172124c35f4089802e489c235816680e3003c0138033001a008c36080390586054403387a706fa068444483750502031420681a503fa0efc239806f0b91019e2d3803d011100ce06984e4805f1e144859125054605542d985ab02d2175446a80630a52040c6fa8c391be607145524023804617540068027003a1dfc0178787224a242c488890912260df446a88f90fda2c945b3806306b206fc0cb817f03be07a405c8aa513f22aa45388a111736163c2058222805f008c00685d50a4e08cc1e787890f464494485816911aa018c0179131002e0e4c2548138805f009c3bf801d0f12242459285d50f46169c5d285cb013a10dc24e8ecd0c5e18b42bd87ac8047003c013800d004600bc3d2837d001e00741ac81bf1f56116414686bf077e07ca017c027001e1dfc00e802f08fe029c01e8133020a0a1c03382c900fa1332017c027003a003c119800d00461dfc00b87851216242446a8b25159e018c3d187a50b4e0df4124802f089a076c19f853d0a122224099402f8f4a0e4c3d18169003a00bc6308f1d13e63e3c535402f8a4e00c4005815b005d008e360803905860544010849705fa064c148806a8043153c0108b55077e07da006c00d0baa01c43d28785121605540b488d502fa24245928911112e202439a8023006617fc05f85b30726006c00c889f10a2226405d8093013e034400e8095015e35441f2849f0a6d024e05d800d0baa01c43c2890b11aa05543d280330bfe02fc0b48023028a17543d283930f0a242c0aa85b302d223540be89150fe2242459289110fda202404980d1952a058c5364093889a1e941c9801b111e2b3c5928529026e2c9400e89f9142229c407e8727076a0bb43d883dd1d42043408780931cc902ee3bf8026815f0074007835b04de025431a86af15f607443ed409593f228442b08a4e806700342ea80710f4a1e14485815511aa24245678b25101236a406a81372115008e00685d5004e01c43d28785121605540b488d502fa202411980090bfe02fc019809f0efe055c1c98a9514da008c64c4033801a009c0388785121605542ea87a511aa202411980090bfe02fc2d98169089a1dfc1c9804b00ea2a6c5548635006501d62ea87a50f0a242c0aa816911aa05f42d98393006220f400c891316ce24245678b25101200741d98b5300ea27d454a80e3039d01d600e8137126a3e8a004c1690baa05f46d480d5211630e431a82a31e3a00640f88899001207442794071801a175400e80950f4a0df43d1802706b205fc05c877f00e201d4013800d0baa007404a878712161e941be835902fe1dfc05c891316ce242459288d103be00b45544095804e19e4293800d0baa003c04a85ff015e11fc3bf8785014e1e9448589090b9a1e8c46a8b25072605f41aa84a91ab22e942e58437093a3b4428f866b02a6089c1d48012812b08cc00685d5004e1dfc3c4890b11aa05f404e8a9b012a2aa204ec5d50f12242c46a817d12122c940168249012b1e8c6a88635095200ba016ca8b175229c2006c00d004e00b4007870d088204bc02b835305c61e8c09180d4801b00b4013800d001e053c098402d801e00b402c4071803a1e1448588d502fa01c4074871e80e300741334027800e01c485085d5004e00745498359013901ee117850a80e32a8c0388027012a00744fb8a6f0f0a25745ae8909164a244c46789150fe201ec2ff891111f22a7c5078a930da2102c05d8222812b01c400787851212244c48a8b5d164a233c3f8895d00f60404245818502f20a043d185a7051a15f40a4805d018901ee00e89f71512005c0dc8d0f084e2dd40088f9b153d00460b2801080e3003c1fc807101ce07f40bc90de80e32a8c09a800f004e01660ec83f903260de47d581be80a7003c0ec83f9032642e41bc857d0502051a013c007004d00ce1d280531535009e01990a10baa009c11987890f46242c46a8b2b0f4a2a4c52f81690a5202540818053910a034455a4033804e08cc00e80530f0a242c484891511aa) (ReplayFast.packedGroup 6 0x26c2d985b506320c5c009882d00361d32009c01104660142006c00306a20b142ff800705ae0034022801310590076001802700a60b14018820701ea001c1f182d700220a2c28d8759005603640258f3101de00341d5840501360c6418b8041003a05dc050892303960fa403b405180060a2c4d7804103e209c45d3801c8097000c015850f005a19dc360800502520ca40f3824d09220c0c0ff4041804e26bc5c28557003100c6001802b000e0b5c06c8011051600b40848053058a146c020803f07c600c4386800d008a03bc416804b04e631ec35c404b800603bc1c0817312e60d84176887910ee12244908b528063000c14580d9075610140aa85b30b6a26bc00180270516146c0188019102e00744918921115225bc0648534808b000c00680ef18f60034016870d0cf2033c23281e28083000c029802b01b200b4043812900820eac202804502aa000c416850f005a19dc008828b058a146c00385a70b6616d4025852f014e0fd41fe8265087a10ec0288057124624844b78369135e06ca02bc027003a26bc00c405183d204ac83580a28097000c145801b0c8d007600182d7003a123a00dc00307c60b1416b88d311ba2c943f8848f16a6334c179870700360202022c00305e203ba020c003001a00de79880ee8057000c1e3801100c20a2c2d581548027000c01380110516011405e851b0e6a03bc0b983b924d6026c435886f033223545958897113a41fc11f4011800e00b400988750cda0884035801105fa152420b802b041a05bc102402b805a004c00f80298052025a009c0070006015c02582d70082081c06c802d001a00dc1d583e3058a03d4015835100a2004c4168359008a077c410886b112622cc490811306920bbc606821319a602a410f80548027000c016802b08fe029c2e6800d000a004c00a80d30a3e1374835401597fe054c00a4013805a19e423f83a900260c0411380c104d61c6c0b583ed0a91015e00182d70082081c01683c708da057a025c003004e0b5c020820701b2149c077804b0bfe0e0402982c5181621ac43b8f31135e213c1e586db02ba0392029c77f0059012e00183c701de0104103802d0c2e057a020c00702ea000c013804b06a60f1c02082d701b200b4048877f05c6016416283ab17521e8c3d2892311ae03a2025c003008203bc1c08353005a0b8c3d2404182ea000c058802d04060d4c020818f06fa1e94360825f000901060018203005a03bc05b82f08073064c1ba814b15de0734035401b804e16cc2da801a806f11fc2b5807a805b000c23140278006218200eccd302ed005e18b81d6802b42e41ba8b550939004607086f103f5003e0d2806e8007001c0014009815614fc0614003800600743c3891316ce002400a88bd12122e8448888f90efe003c4ff8aa914ee004453383a5170a005c556913f1a0a0ad40ca837d00c6015c22d4017801e1e1c485801114ce2e1400a80090efe0e9453b8003155200744ff891316ce22f448a87f112122e8456788090cda2b3402f916701ea3994269823d0bba2c641d788c110221dbc01b8349069a0fa416786a88023003c0018aa9003a27fc3c3891316ce002400a88bd0a4e007c0088017155a02cc2ff8ea31a0a2f5406e8354801f0054004877f000600743c3891316ce22f44848b2516ba009c0078ba5085e334c2eb802d065624b400e878712262d9c45e900714c601fc031402d964a2a9453083b31f36096c25d400f80121dfc00e878712262d9c45e89150fe224245d08acf164a1cd4336800f0bfe00b4195803919a601045c2872700c5010600e89ed076633a47c68c9906921dc437c821b0ab100e600e89ef00be0ecc15b402d803a27e453883b301ea017c3d88349059e06c2007c01d0f0e244c5b388bd12122c94016832b001e29ac5d28a5b0bb2175c5c28062801f1e1c4848b25065600744898b67001222f40078d0f0b0a0f140408073007200041be87a50f4e16c41a640398cda036c0938b050d82056425b87a4804f1dfc00e801f00222e942e5803908fe009a01ccba50b2a24b40164011803a003c336804110ea08841ac819300d603840bf4003801200543bf801114ee00744ff878712262d9c45e89150fe224245d0800f0052000c00b8aad14ce0e948b38ea300be17fc5c2803b01ea006426981068023002400a87870efe007400780290006013c1ac804b002201940fe819300d6052c01c4011803a244c5b388bd119e24245d08b2512162cac5ae90b71f363a8c0858f371a1e00440db808a809f036c09386e71ae2064c0a581c921720082001c00f003a013c1ac804b000605b407080ca800735c40de806b0cc6000a027c04f0d82049a014c66d042a1b840068353011900563c38909164a005447381ad002a00a400b8009001e04040bc828108b213aa014c1ad002a1e1c48a87f112262d9c4848b2516ba002400e800f00522e942e58a9f117a014c01783a704b62d4c7cd89f700be0202029c3bf0dce068c7bb840d0906054a014ca5f001200740078029050e014c0c980cb1ed203846b840538dce13c2014c00f0afa169c3d186c10012007403680290156257c061402f83260292013c49d086e1eb40174015835a0054004802700a62a8a031c07301020d343d187a50b6612da02fc01d035e0ec4078805f07b1014e2a68787122a1fc448988cf16ce))) (q (q (ReplayFast.packedGroup 5 0x26016800300120a2c006800b00a60b5c17b82c302a2003c1a8801100ca078c0c981a105d20a0400a40118006001416283c706162ea42d58f06801f00b400582f702a2003433882cb03ca196c20d841100d6050c007802e8013002c00680090dce35c40c982fd03e90026016800b001a0bdc16181510042125c004400b800e0014013800301de0034005882d05ae05cc1dc838105f22ee419889731106220443f827310da21dc59282ef1d723c841e58b531e9203ac10d813f015a02d406b805505160f8403e86ba801b001c0018005002203640068c730b4e00f466d837d002500360168003000a0004006835105ae036436883c713660a2c3bf82c511e61be429e8c8103b500360018005002203640068cdb06fa004c0f181a105020a2400ac1fd0189004e0168723005a0004161828721720b2435f8153077e017437b400d80060014006828b01b21b44009400d805a0014001801105ae0364368800b0efe0244162820700360d642368cdb05120f1c1be84590d7201e40f9400b800e00b4005804f000603bc1c0800d0f49002e00180d905ae0034119801700220054145803f07c6002c3d180250f61002e0168005000603644d983c700661be400582c50916040401180c48017000c00280d9001a08cc639801d0b6616d40054015805a0044006801502661c8c3d181510b4e008200ac02d0006005c008877f058a00cc16b800d0052081c23683c708fe005401e8287059100a606f81d501f605b41b78ada804b16cc2da89230017235c00587a4802f00b400182d7001a1dfc16283e3002200cc00d828b002e1e8c3d885a70b56248c06283c7116a172c2488ecf026600941034017805a0014001800d05ae0f8c008803300360a2c3bf82c501b208cc37c87030e02007443688b5004a03cc103805b01ea3e3400b8348804b00b4001800d0066006c1458003005a02c4026867f001a301c3d183c70b4e00f431282271ed90076013800512462e144d7803b19a6045200dc02d07e601f40a9801503da0092008c0050006036487d80ee801b001401680030d821b4409380d8800b000400183a08003001c001801100360034016866d044207f400e81f90052001401580cd014e031c5ff80008057000c0148005006d00a600e802d0052003200ec003001a00b43368221003607f4008869700d6007401580050f4a3cc41be80ef029600e40538567211e0822015c01b001a00b43708215011d0076001800d005a006c024820f01de3cc4360808f0009006e001801103c1004e60383c6801b000c06c80110516001c0158031040e014c162851b07c600741a8803f001a0eac002840502aa) (ReplayFast.packedGroup 3 0x20c24789211a0a0e541c987a300220a2c2d9801910a23cc43bf82c50a360da42d5892511f220248968739160e026426386ac8023002401680010006002c00282d70106123c49288f9001e007c059850c801f000c0048001004e0034005800505ae020c06c8405001e03bc1f1848f0f460a7449084a1101226bc8928aff06fa0e5413980430342215c15f827503a2307a007c009004e002c0028003001a000420280d905ae020c6e883b906be1e8c14e83eb0942449485f838b006a226c24084c719a1003600480030755002e00480010006093a004c0070016003400486e71ae2064c017814b21720de45aa86b30819)) (q (ReplayFast.packedGroup 1 0x1dfc16280110516146c00983510776123c6828395124a23e449188b51152310c023882d010a03ca009c44d005a00040048003000a009c006800b05ae) (ReplayFast.packedGroup 0 0x3800d000200240058005000600b400782d70106)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h27 h28 h32 h44 h45 h51 h52 h58 h59 h61 h62 h64 h91 h105 h122 h123 h125 h190
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := negOk (f:=f) (i:=190) (fun eq => h190 ((endpointIff z 61 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z873,Z4032,Z873,Z873⟩,Z1705,Z2437⟩,⟨⟨(R u71 Z303 71),Z3615,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1039,(R Z4136 u45 45),Z1039,Z1039⟩,(R (R Z1874 u5 5) u45 45),Z2684⟩,⟨⟨(R Z521 u91 91),Z3837,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1196,Z2040,Z2814⟩,⟨⟨Z686,Z3951,Z686,Z686⟩,(R u62 (R u32 Z1485 32) 62),Z2263,(R u123 (R Z3050 u91 91) 123)⟩⟩,⟨⟨⟨Z35,Z3433,Z35,Z35⟩,⟨(R Z921 u51 51),(R Z4054 u45 45),(R Z921 u51 51),(R Z921 u51 51)⟩,Z1741,Z2473⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3696,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1073 6),(R Z4155 u51 51),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1914 6),Z2700⟩,⟨⟨Z563,Z3882,Z563,Z563⟩,Z1274,(R u57 Z2078 57),Z2844⟩,⟨⟨(R u71 Z726 71),Z3970,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1530 u96 96) u126 126),(R Z2326 u125 125),(R u62 Z3178 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3496,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z976 u28 28) u52 52),Z4086,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1784,Z2548⟩,⟨⟨Z433,Z3753,Z433,Z433⟩,(R u7 Z1113 7),(R u70 Z1951 70),Z2753⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3908,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u27 Z1334 27),(R (R Z2164 u105 105) u122 122),Z2886⟩,⟨⟨Z778,Z3993,Z778,Z778⟩,(R u27 Z1553 27),Z2362,(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3564,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z994,Z4118,Z994,Z994⟩,Z1831,(R Z2593 u122 122)⟩,⟨⟨Z466,Z3806,Z466,Z466⟩,(R u71 Z1152 71),(R u71 Z1997 71),Z2780⟩,⟨⟨(R u6 Z647 6),Z3929,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u61 61),(R u123 Z2202 123),Z2906⟩,⟨⟨(R u65 Z821 65),Z4009,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1640,Z2410,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,(R Z4039 u45 45),Z880,Z880⟩,Z1716,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z311 71),Z3632,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,(R Z4141 u51 51),Z1048,Z1048⟩,Z1883,Z2688⟩,⟨⟨Z527,Z3858,Z527,Z527⟩,(R Z1214 u96 96),Z2048,(R Z2829 u51 51)⟩,⟨⟨(R u7 Z695 7),Z3958,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u62 Z1490 62),Z2267,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3441,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z4058,Z937,Z937⟩,Z1745,Z2482⟩,⟨⟨(R u1 Z376 1),Z3710,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z4161,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1923 6),(R Z2721 u61 61)⟩,⟨⟨Z567,Z3886,Z567,Z567⟩,(R (R Z1292 u28 28) u58 58),Z2122,Z2853⟩,⟨⟨(R u71 Z732 71),Z3974,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 (R u27 Z1535 27) 32),Z2340,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨Z163,Z3505,Z163,Z163⟩,⟨Z981,(R Z4104 u45 45),Z981,Z981⟩,Z1797,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z442,Z3758,Z442,Z442⟩,(R u7 Z1124 7),(R u7 Z1965 7),(R u62 Z2758 62)⟩,⟨⟨Z613,Z3917,Z613,Z613⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2168 u105 105) u122 122),Z2891⟩,⟨⟨(R Z790 u96 96),(R Z3997 u45 45),(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R Z1582 u91 91) u96 96),(R Z2381 u126 126),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3572,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,(R Z4123 u45 45),Z999,Z999⟩,Z1837,(R u123 Z2637 123)⟩,⟨⟨Z473,Z3818,Z473,Z473⟩,Z1158,(R u71 Z2003 71),Z2786⟩,⟨⟨(R u6 Z653 6),Z3933,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1454 u61 61),(R Z2218 u105 105),Z2910⟩,⟨⟨Z845,Z4016,Z845,Z845⟩,(R u1 Z1653 1),Z2415,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z4043,Z889,Z889⟩,Z1722,Z2463⟩,⟨⟨Z315,Z3645,Z315,Z315⟩,⟨(R Z1055 u69 69),Z4146,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1890,Z2692⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3862,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u57 Z1225 57),Z2059,Z2835⟩,⟨⟨(R u7 Z703 7),(R Z3962 u45 45),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u62 (R u32 Z1494 32) 62),Z2273,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3469,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z950 u91 91),Z4078,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1757,Z2486⟩,⟨⟨(R u65 Z396 65),Z3716,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1095 70),(R u70 Z1938 70),Z2729⟩,⟨⟨Z572,Z3900,Z572,Z572⟩,Z1307,(R (R Z2138 u44 44) u58 58),Z2857⟩,⟨⟨Z746,Z3981,Z746,Z746⟩,(R u32 (R u27 Z1540 27) 32),(R u62 Z2345 62),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z189,Z3517,Z189,Z189⟩,⟨Z985,Z4109,Z985,Z985⟩,Z1803,Z2579⟩,⟨⟨Z450,Z3763,Z450,Z450⟩,(R u7 Z1130 7),(R u7 Z1974 7),(R u62 Z2764 62)⟩,⟨⟨Z622,(R Z3921 u45 45),Z622,Z622⟩,Z1421,Z2185,Z2898⟩,⟨⟨(R u1 Z798 1),Z4001,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1589 32),Z2389,(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3578,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z4127,Z1003,Z1003⟩,Z1842,Z2676⟩,⟨⟨(R u27 Z480 27),Z3825,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u32 Z1172 32),Z2016,(R Z2801 u126 126)⟩,⟨⟨(R u70 Z668 70),Z3940,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,Z2253,(R u57 Z2928 57)⟩,⟨⟨Z854,(R Z4023 u45 45),Z854,Z854⟩,(R u65 Z1679 65),Z2420,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z4049,Z897,Z897⟩,Z1730,Z2469⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3661,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z4150,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1901 u69 69),Z2696⟩,⟨⟨Z554,Z3868,Z554,Z554⟩,(R u57 (R u27 Z1232 27) 57),Z2063,Z2839⟩,⟨⟨(R u71 Z717 71),Z3966,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u62 Z1500 62),Z2311,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3488,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z957,Z4082,Z957,Z957⟩,Z1774,(R u57 Z2497 57)⟩,⟨⟨Z421,Z3746,Z421,Z421⟩,(R u70 Z1102 70),(R u70 Z1946 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z577,Z3904,Z577,Z577⟩,(R (R Z1318 u89 89) u122 122),Z2154,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u32 Z758 32),Z3987,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u27 Z1547 27),Z2356,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3543,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z989,(R Z4114 u45 45),Z989,Z989⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z457,Z3780,Z457,Z457⟩,(R u71 Z1144 71),(R u71 Z1988 71),(R u62 Z2768 62)⟩,⟨⟨Z633,Z3925,Z633,Z633⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2194 u44 44) u59 59),Z2902⟩,⟨⟨(R u1 Z806 1),Z4005,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2401,Z3317⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3593,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,(R Z4132 u45 45),Z1032,Z1032⟩,Z1849,Z2680⟩,⟨⟨(R u27 Z493 27),Z3829,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u32 Z1181 32),Z2028,Z2806⟩,⟨⟨(R u70 Z676 70),Z3945,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1479 u89 89) u125 125),Z2258,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z863,Z4027,Z863,Z863⟩,Z1696,Z2430,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3378,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z875,Z4034,Z875,Z875⟩,Z1707,Z2439⟩,⟨⟨(R u71 Z308 71),Z3616,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,(R Z4137 u45 45),Z1041,Z1041⟩,Z1879,Z2685⟩,⟨⟨(R Z524 u91 91),Z3839,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1202,Z2042,Z2815⟩,⟨⟨(R u7 Z688 7),Z3952,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1486,Z2264,Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3434,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z4055,Z925,Z925⟩,Z1742,Z2475⟩,⟨⟨Z368,Z3703,Z368,Z368⟩,⟨(R u6 Z1074 6),(R Z4157 u51 51),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1918 6),Z2701⟩,⟨⟨Z564,Z3883,Z564,Z564⟩,Z1277,(R u57 Z2080 57),Z2845⟩,⟨⟨(R u71 Z727 71),Z3971,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1531 u96 96) u126 126),(R (R Z2327 u105 105) u125 125),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3498,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z977 u28 28) u52 52),Z4087,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1794,Z2551⟩,⟨⟨Z434,Z3754,Z434,Z434⟩,(R u7 Z1116 7),Z1952,Z2754⟩,⟨⟨Z609,Z3911,Z609,Z609⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z2165 u105 105),Z2888⟩,⟨⟨(R Z786 u96 96),Z3994,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1575,Z2366,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3566,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z995,Z4119,Z995,Z995⟩,Z1832,(R u123 Z2625 123)⟩,⟨⟨Z468,Z3810,Z468,Z468⟩,(R u71 Z1153 71),(R u71 Z1999 71),Z2782⟩,⟨⟨(R u6 Z648 6),Z3930,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u61 61),(R u123 Z2204 123),Z2907⟩,⟨⟨(R u65 Z824 65),Z4010,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1644 1),Z2411,Z3324⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3385,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z4040,Z882,Z882⟩,Z1718,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z312 71),Z3635,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z4142,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1884,Z2689⟩,⟨⟨Z529,Z3859,Z529,Z529⟩,(R Z1215 u96 96),Z2049,(R Z2832 u51 51)⟩,⟨⟨(R u7 Z697 7),Z3959,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u62 Z1491 62),Z2268,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3443,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z945 u91 91),Z4059,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1746,Z2483⟩,⟨⟨(R u1 Z377 1),Z3712,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z4162,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1924 6),(R Z2722 u61 61)⟩,⟨⟨Z568,Z3896,Z568,Z568⟩,(R (R Z1293 u28 28) u58 58),Z2124,Z2854⟩,⟨⟨Z735,Z3977,Z735,Z735⟩,(R u32 Z1537 32),(R u62 Z2341 62),Z3211⟩⟩,⟨⟨⟨Z164,Z3506,Z164,Z164⟩,⟨Z982,Z4106,Z982,Z982⟩,Z1798,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z443,Z3759,Z443,Z443⟩,(R u7 Z1126 7),(R u7 Z1967 7),Z2760⟩,⟨⟨Z616,Z3918,Z616,Z616⟩,Z1415,(R Z2169 u122 122),Z2892⟩,⟨⟨(R Z791 u96 96),(R Z3998 u45 45),(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R Z1583 u91 91) u96 96),Z2382,Z3296⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3574,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z4124,Z1000,Z1000⟩,Z1839,(R Z2643 u113 113)⟩,⟨⟨Z474,Z3820,Z474,Z474⟩,Z1163,(R u71 Z2004 71),Z2791⟩,⟨⟨(R u70 Z661 70),Z3934,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1456,Z2250,Z2911⟩,⟨⟨Z847,Z4018,Z847,Z847⟩,(R u1 Z1658 1),Z2416,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z4044,Z892,Z892⟩,Z1724,Z2464⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3653,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),(R Z4147 u51 51),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1892,Z2693⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3863,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 Z1226 57),Z2060,Z2836⟩,⟨⟨(R u7 Z704 7),Z3963,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u62 (R u32 Z1496 32) 62),Z2274,(R u123 Z3085 123)⟩⟩,⟨⟨⟨Z88,Z3470,Z88,Z88⟩,⟨Z951,Z4079,Z951,Z951⟩,(R Z1769 u51 51),Z2487⟩,⟨⟨(R u65 Z399 65),Z3718,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1097 70),(R u70 Z1940 70),Z2736⟩,⟨⟨Z574,Z3901,Z574,Z574⟩,Z1309,(R (R Z2140 u44 44) u58 58),Z2858⟩,⟨⟨(R u32 Z749 32),Z3982,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 (R u27 Z1541 27) 32),(R u62 Z2346 62),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z190,Z3521,Z190,Z190⟩,⟨Z986,Z4110,Z986,Z986⟩,(R (R Z1820 u44 44) u52 52),Z2580⟩,⟨⟨Z451,Z3775,Z451,Z451⟩,Z1132,(R u7 Z1976 7),Z2765⟩,⟨⟨Z625,(R Z3922 u45 45),Z625,Z625⟩,(R (R Z1422 u91 91) u96 96),Z2188,Z2899⟩,⟨⟨(R u1 Z800 1),Z4002,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1590 32),Z2390,(R (R Z3313 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3579,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1004,Z4128,Z1004,Z1004⟩,Z1846,Z2677⟩,⟨⟨Z481,Z3826,Z481,Z481⟩,(R u32 Z1174 32),Z2019,(R Z2803 u126 126)⟩,⟨⟨(R u70 Z670 70),Z3941,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1476 u89 89) u125 125),Z2254,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z856,Z4024,Z856,Z856⟩,(R (R Z1687 u105 105) u113 113),Z2421,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4051,Z898,Z898⟩,Z1731,Z2470⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3670,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1067 6),Z4152,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1902 u69 69),Z2697⟩,⟨⟨Z556,Z3875,Z556,Z556⟩,(R u57 Z1234 57),(R u57 Z2067 57),Z2840⟩,⟨⟨(R u71 Z720 71),(R Z3967 u51 51),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,Z2317,Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3489,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z963,Z4083,Z963,Z963⟩,Z1775,(R u57 Z2505 57)⟩,⟨⟨Z424,Z3749,Z424,Z424⟩,(R u70 Z1103 70),(R u70 Z1947 70),(R Z2750 u125 125)⟩,⟨⟨Z578,Z3905,Z578,Z578⟩,(R (R Z1319 u89 89) u122 122),Z2156,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z761,Z3988,Z761,Z761⟩,Z1549,Z2357,(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3545,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z990,Z4115,Z990,Z990⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z459,Z3782,Z459,Z459⟩,(R u71 Z1146 71),(R u71 Z1991 71),(R u62 Z2770 62)⟩,⟨⟨(R u6 Z635 6),Z3926,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,(R (R Z2195 u44 44) u59 59),Z2903⟩,⟨⟨(R u1 Z808 1),Z4006,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R u32 Z1611 32) u64 64),(R Z2404 u45 45),Z3318⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3596,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,(R Z4133 u45 45),Z1034,Z1034⟩,Z1850,Z2681⟩,⟨⟨Z496,Z3830,Z496,Z496⟩,Z1186,Z2033,Z2808⟩,⟨⟨(R u70 Z677 70),Z3946,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1480 u89 89) u125 125),Z2260,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z866,Z4028,Z866,Z866⟩,Z1698,Z2433,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z4037,Z876,Z876⟩,Z1710,Z2450⟩,⟨⟨(R u71 Z309 71),Z3619,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,(R Z4139 u45 45),Z1043,Z1043⟩,Z1880,Z2686⟩,⟨⟨(R Z525 u91 91),Z3841,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1210 u96 96),Z2043,Z2820⟩,⟨⟨(R u7 Z691 7),Z3955,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1487,Z2265,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3437,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z4056,Z928,Z928⟩,Z1743,Z2476⟩,⟨⟨(R u1 Z370 1),Z3707,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z4158,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1920 6),Z2704⟩,⟨⟨Z565,Z3884,Z565,Z565⟩,Z1286,(R Z2086 u45 45),Z2846⟩,⟨⟨(R u71 Z729 71),Z3972,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1533 u96 96) u126 126),(R (R Z2328 u105 105) u125 125),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨Z161,Z3500,Z161,Z161⟩,⟨Z978,Z4089,Z978,Z978⟩,Z1795,Z2560⟩,⟨⟨Z437,Z3756,Z437,Z437⟩,(R u7 Z1118 7),Z1958,(R u62 Z2755 62)⟩,⟨⟨Z610,Z3912,Z610,Z610⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2166 u105 105) u122 122),Z2889⟩,⟨⟨Z787,Z3995,Z787,Z787⟩,Z1576,Z2368,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3568,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z997,Z4120,Z997,Z997⟩,Z1834,(R u123 Z2629 123)⟩,⟨⟨Z469,Z3816,Z469,Z469⟩,(R u71 Z1155 71),(R u71 Z2000 71),Z2783⟩,⟨⟨(R u6 Z650 6),Z3931,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1452 u61 61),(R u123 Z2215 123),Z2908⟩,⟨⟨(R u65 Z830 65),Z4013,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1647 1),Z2412,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3386,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z4041,Z884,Z884⟩,Z1720,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z313 71),Z3641,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z4143,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1886,Z2690⟩,⟨⟨Z532,Z3860,Z532,Z532⟩,(R u57 (R u27 Z1220 27) 57),Z2051,Z2833⟩,⟨⟨(R u7 Z700 7),Z3960,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1492 32),Z2269,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3445,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z948 u91 91),Z4060,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1748,Z2484⟩,⟨⟨(R u1 Z379 1),Z3713,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z4164,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1925 6),(R Z2724 u61 61)⟩,⟨⟨Z569,Z3897,Z569,Z569⟩,(R Z1294 u58 58),Z2126,Z2855⟩,⟨⟨Z739,Z3978,Z739,Z739⟩,(R u32 Z1538 32),Z2342,Z3231⟩⟩,⟨⟨⟨Z187,Z3510,Z187,Z187⟩,⟨Z983,(R Z4107 u51 51),Z983,Z983⟩,Z1799,(R Z2566 u58 58)⟩,⟨⟨Z446,Z3760,Z446,Z446⟩,(R u7 Z1127 7),(R u7 Z1968 7),(R u62 Z2761 62)⟩,⟨⟨Z618,Z3919,Z618,Z618⟩,Z1416,Z2170,Z2896⟩,⟨⟨Z792,Z3999,Z792,Z792⟩,(R (R Z1585 u91 91) u96 96),Z2387,Z3298⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3575,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z4125,Z1001,Z1001⟩,Z1840,Z2674⟩,⟨⟨(R u27 Z477 27),Z3823,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u32 Z1168 32),Z2005,Z2792⟩,⟨⟨(R u70 Z664 70),Z3937,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,Z2251,(R u57 Z2926 57)⟩,⟨⟨Z849,Z4021,Z849,Z849⟩,(R u65 Z1670 65),Z2418,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z4045,Z894,Z894⟩,Z1725,Z2466⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3654,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z4148,Z1057,Z1057⟩,Z1895,Z2694⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3864,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 (R u27 Z1229 27) 57),Z2061,Z2837⟩,⟨⟨(R u7 Z706 7),Z3964,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u62 (R u32 Z1497 32) 62),Z2304,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3471,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z4080,Z952,Z952⟩,(R Z1772 u51 51),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z405 65),Z3719,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1099 70),(R u70 Z1941 70),Z2742⟩,⟨⟨Z575,Z3902,Z575,Z575⟩,Z1312,(R (R Z2141 u44 44) u58 58),Z2859⟩,⟨⟨(R u32 Z751 32),Z3983,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1543 32),(R u62 Z2348 62),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3522,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z987,Z4112,Z987,Z987⟩,(R Z1821 u44 44),Z2583⟩,⟨⟨Z453,Z3776,Z453,Z453⟩,(R u71 Z1139 71),(R u7 Z1977 7),Z2766⟩,⟨⟨(R Z627 u69 69),Z3923,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2191 u44 44) u59 59),Z2900⟩,⟨⟨(R u1 Z802 1),(R Z4003 u51 51),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1601 32),Z2392,(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3589,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z4129,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1847,Z2678⟩,⟨⟨(R u27 Z484 27),Z3827,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1176,Z2022,(R Z2804 u126 126)⟩,⟨⟨(R u70 Z673 70),Z3942,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1477 u89 89) u125 125),Z2255,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z858,Z4025,Z858,Z858⟩,Z1693,Z2422,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3425,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z900 27),Z4052,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1733,Z2471⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3689,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1069 6),(R Z4153 u51 51),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1905,Z2698⟩,⟨⟨Z559,Z3880,Z559,Z559⟩,(R u57 Z1235 57),(R u57 Z2072 57),Z2841⟩,⟨⟨(R u71 Z721 71),(R Z3968 u51 51),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1513,(R (R Z2323 u105 105) u125 125),Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3491,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z973 u28 28) u52 52),(R Z4084 u51 51),(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1778,(R u57 Z2506 57)⟩,⟨⟨Z425,Z3750,Z425,Z425⟩,Z1105,(R u70 Z1949 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z579,Z3906,Z579,Z579⟩,(R (R Z1320 u89 89) u122 122),Z2158,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z769,Z3991,Z769,Z769⟩,Z1550,Z2359,(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3546,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z4116,Z992,Z992⟩,Z1826,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z460,Z3783,Z460,Z460⟩,(R u71 Z1148 71),(R u71 Z1993 71),(R u62 Z2771 62)⟩,⟨⟨(R u6 Z642 6),(R Z3927 u51 51),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1430,(R Z2196 u59 59),Z2904⟩,⟨⟨(R u1 Z809 1),Z4007,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2406 u45 45),Z3319⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3613,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,(R (R Z4134 u45 45) u51 51),Z1035,Z1035⟩,Z1851,Z2682⟩,⟨⟨Z501,Z3833,Z501,Z501⟩,Z1190,Z2034,Z2809⟩,⟨⟨(R u70 Z679 70),Z3947,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,Z2261,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z868,Z4029,Z868,Z868⟩,Z1701,Z2434,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z4038,Z878,Z878⟩,Z1715,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z310 71),Z3620,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,Z4140,Z1045,Z1045⟩,Z1881,Z2687⟩,⟨⟨(R Z526 u91 91),Z3854,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1213 u96 96),Z2045,Z2821⟩,⟨⟨(R u7 Z694 7),Z3956,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u62 Z1488 62),Z2266,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3439,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,(R Z4057 u51 51),Z931,Z931⟩,Z1744,Z2481⟩,⟨⟨(R u1 Z373 1),Z3708,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z4159,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1921 6),Z2707⟩,⟨⟨Z566,Z3885,Z566,Z566⟩,(R (R Z1291 u28 28) u58 58),Z2117,Z2847⟩,⟨⟨(R u71 Z730 71),Z3973,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1534,Z2329,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨Z162,Z3501,Z162,Z162⟩,⟨Z980,Z4103,Z980,Z980⟩,Z1796,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z440,Z3757,Z440,Z440⟩,(R u7 Z1120 7),(R u7 Z1962 7),Z2757⟩,⟨⟨Z612,Z3916,Z612,Z612⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2167 u105 105) u122 122),Z2890⟩,⟨⟨(R Z789 u96 96),Z3996,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R Z1581 u91 91) u96 96),(R Z2380 u126 126),Z3257⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3569,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z4122,Z998,Z998⟩,Z1836,Z2630⟩,⟨⟨Z472,Z3817,Z472,Z472⟩,(R u71 Z1156 71),(R u71 Z2002 71),Z2785⟩,⟨⟨(R u6 Z651 6),Z3932,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1453 u61 61),(R u123 Z2216 123),Z2909⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4014,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1649 1),Z2413,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,(R Z4042 u51 51),Z886,Z886⟩,Z1721,Z2462⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3644,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1054 u69 69),Z4144,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1889,Z2691⟩,⟨⟨Z538,Z3861,Z538,Z538⟩,(R u57 Z1223 57),Z2054,Z2834⟩,⟨⟨(R u7 Z701 7),(R Z3961 u45 45),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1493 32),Z2270,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3446,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z949 u91 91),Z4062,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1751,Z2485⟩,⟨⟨(R u1 Z386 1),Z3715,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),Z4166,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1935 70),(R Z2725 u61 61)⟩,⟨⟨Z570,Z3898,Z570,Z570⟩,(R (R Z1295 u28 28) u58 58),Z2135,Z2856⟩,⟨⟨(R u32 Z745 32),Z3980,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 (R u27 Z1539 27) 32),(R u62 Z2343 62),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z188,Z3512,Z188,Z188⟩,⟨Z984,Z4108,Z984,Z984⟩,Z1800,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z448,Z3762,Z448,Z448⟩,(R u7 Z1129 7),(R u7 Z1973 7),(R u62 Z2762 62)⟩,⟨⟨Z619,Z3920,Z619,Z619⟩,Z1417,Z2183,Z2897⟩,⟨⟨(R u1 Z795 1),Z4000,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1586 u91 91),Z2388,Z3307⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3577,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,(R Z4126 u51 51),Z1002,Z1002⟩,Z1841,Z2675⟩,⟨⟨Z478,Z3824,Z478,Z478⟩,Z1170,Z2011,(R Z2800 u126 126)⟩,⟨⟨(R u70 Z667 70),Z3938,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,Z2252,(R u57 Z2927 57)⟩,⟨⟨Z850,Z4022,Z850,Z850⟩,(R u65 Z1673 65),Z2419,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,Z4047,Z895,Z895⟩,Z1727,Z2467⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3656,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1060 6),Z4149,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1900 u69 69),Z2695⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3866,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 (R u27 Z1231 27) 57),Z2062,Z2838⟩,⟨⟨(R u71 Z714 71),Z3965,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u62 Z1499 62),Z2306,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3472,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,(R Z4081 u45 45),Z954,Z954⟩,Z1773,(R u57 Z2496 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3722,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1100 70),(R u70 Z1944 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z576,Z3903,Z576,Z576⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2143 u44 44) u58 58),Z2862⟩,⟨⟨(R u32 Z755 32),Z3984,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1544 32),(R Z2351 u45 45),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3524,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z988,Z4113,Z988,Z988⟩,(R (R Z1823 u44 44) u52 52),Z2586⟩,⟨⟨Z454,Z3778,Z454,Z454⟩,(R u71 Z1142 71),(R u7 Z1978 7),(R u62 Z2767 62)⟩,⟨⟨(R Z628 u69 69),Z3924,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2193 u44 44) u59 59),Z2901⟩,⟨⟨(R u1 Z804 1),(R Z4004 u51 51),(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2399,(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3591,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1027 u5 5),Z4131,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1848,Z2679⟩,⟨⟨(R u27 Z490 27),Z3828,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u32 Z1178 32),Z2023,(R Z2805 u126 126)⟩,⟨⟨(R u70 Z674 70),Z3944,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),Z2256,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z860,(R Z4026 u51 51),Z860,Z860⟩,Z1695,Z2424,Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3432,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z903 27),Z4053,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1736,Z2472⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3690,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1071 6),(R Z4154 u51 51),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1912 6),Z2699⟩,⟨⟨Z562,Z3881,Z562,Z562⟩,Z1269,(R u57 Z2074 57),Z2843⟩,⟨⟨(R u71 Z723 71),Z3969,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1529 u96 96) u126 126),(R (R Z2325 u105 105) u125 125),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3495,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z975 u28 28) u52 52),Z4085,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1780,Z2541⟩,⟨⟨Z431,Z3752,Z431,Z431⟩,Z1110,(R u70 Z1950 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z580,Z3907,Z580,Z580⟩,(R Z1321 u122 122),Z2161,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z772,Z3992,Z772,Z772⟩,(R u27 Z1552 27),Z2360,Z3247⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3563,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z993,(R Z4117 u51 51),Z993,Z993⟩,Z1828,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z463,Z3803,Z463,Z463⟩,(R u71 Z1150 71),(R u71 Z1994 71),Z2776⟩,⟨⟨(R u6 Z644 6),(R Z3928 u51 51),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1433,Z2201,Z2905⟩,⟨⟨(R u1 Z811 1),Z4008,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2409,Z3320⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3614,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,(R Z4135 u45 45),Z1037,Z1037⟩,Z1852,Z2683⟩,⟨⟨Z513,Z3835,Z513,Z513⟩,Z1193,Z2035,Z2810⟩,⟨⟨Z682,Z3948,Z682,Z682⟩,(R u32 Z1482 32),Z2262,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z872,Z4031,Z872,Z872⟩,Z1704,Z2435,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
