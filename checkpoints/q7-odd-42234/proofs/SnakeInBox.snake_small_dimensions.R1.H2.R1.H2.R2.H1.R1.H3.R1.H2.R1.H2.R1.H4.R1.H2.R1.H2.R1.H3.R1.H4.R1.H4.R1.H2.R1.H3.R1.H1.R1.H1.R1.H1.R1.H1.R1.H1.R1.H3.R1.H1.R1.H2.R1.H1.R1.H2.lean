import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2473539 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178789) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 12886147096) (lf 55528894308389) (lf 55528894308389)) (lf 106115691389089) (lf 128108474425541)) (node (node (lf 647199) (lf 3211601) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 16643981384) (lf 3020251173) (lf 3020251173)) (lf 127008023109831) (lf 1071985919098699946)) (node (node (lf 7822230220957683957892) (lf 3506547) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 417811) (lf 14966972615) (lf 1080995317913796782)) (node (node (lf 10805813403) (lf 1187975) (lf 10805813403) (lf 10805813403)) (lf 11584834534455803985946) (lf 122610245001371) (lf 16980476092))) (node (node (node (lf 873787397950718084) (lf 3522861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154452519) (lf 14362001448) (lf 3154452519) (lf 3154452519)) (lf 6644342851) (lf 1612349146651181126)) (node (node (lf 401425) (lf 3195229) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 138552827412566) (lf 15906250925) (lf 15906250925)) (lf 1486246156383641666) (lf 68726792429645)) (node (node (lf 963857191877664902) (lf 3473789) (lf 963857191877664902) (lf 963857191877664902)) (lf 11363464596172608667668) (lf 5704933395) (lf 132507192074417)) (node (node (lf 6375596055) (lf 14362402902) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 14967070927) (lf 3326211))) (node (node (node (lf 1237127) (lf 3522871) (lf 1237127) (lf 1237127)) (node (lf 31338833174537) (lf 128654940913716) (lf 31338833174537) (lf 31338833174537)) (lf 55530505150531) (lf 132506789404901)) (node (node (lf 10403094675) (lf 3424613) (lf 10403094675) (lf 10403094675)) (node (lf 91277957943850287122169894) (lf 131957099724906) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7315497035) (lf 139104396091597)) (node (node (lf 7969714099905612644488) (lf 10201636888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228276247) (lf 118761551593620) (lf 2023651)) (node (node (lf 10805829785) (lf 10201735192) (lf 10805829785) (lf 10805829785)) (lf 139100906021045) (lf 14497218720) (lf 3326221))) (node (node (node (lf 9887797121271134814212) (lf 3211591) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736881380318609451) (lf 14228652116) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 8412670172895966150788) (lf 13355938164705535475754)) (node (node (lf 83417800140907063963435012) (lf 3342701) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11216124826914795126800) (lf 5436465227) (lf 7584210991)) (node (node (lf 102815008776339) (lf 1785989) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 1108007568621101254) (lf 136905775325369)) (node (node (lf 6644129827) (lf 1786001) (lf 6644129827) (lf 6644129827)) (lf 1564735) (lf 15772475619) (lf 3277079)))) (node (node (node (node (lf 548883) (lf 3309863) (lf 548883) (lf 548883)) (node (lf 88255274414894044026257412) (lf 14630977560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557105825) (lf 130307766132933)) (node (node (lf 1433745) (lf 3391829) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 125358553464916) (lf 4094042157) (lf 4094042157)) (lf 1035945575865442438) (lf 62129722712141)) (node (node (lf 47830433718291) (lf 3408249) (lf 47830433718291) (lf 47830433718291)) (lf 12148170915) (lf 1712209) (lf 1974385)) (node (node (lf 12684894365) (lf 1105960) (lf 12684894365) (lf 12684894365)) (lf 103916399648939) (lf 14698496154) (lf 25636487262))) (node (node (node (lf 303109) (lf 3309873) (lf 303109) (lf 303109)) (node (lf 6912598055) (lf 15704342568) (lf 6912598055) (lf 6912598055)) (lf 5570650179) (lf 13208364209366475784230)) (node (node (lf 1450129) (lf 3162463) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 16107913328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206375243971) (lf 132507057873125)) (node (node (lf 10330428896601853558792) (lf 3408255) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103916265447589) (lf 51132995625029) (lf 132507057660081)) (node (node (lf 14966595743) (lf 15301927012) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 122610245099727) (lf 3482023))) (node (node (node (lf 79790579942186610048679940) (lf 3522875) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724719606218145828) (lf 12886425658) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042054213) (lf 1117024664621465828)) (node (node (lf 12013756563) (lf 3359079) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 138554572243056) (lf 16040468655) (lf 16040468655)) (lf 6241755205) (lf 9298240007368016167116)) (node (node (lf 7969822190145161560200) (lf 12080685108) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396149973103820822) (lf 52232641470535) (lf 16712130791)) (node (node (lf 12953329821) (lf 12080783412) (lf 12953329821) (lf 12953329821)) (lf 106115557138589) (lf 6778806339) (lf 3260687))) (node (node (node (lf 1286277) (lf 3408201) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 15436611686) (lf 102815948431523) (lf 102815948431523)) (lf 56629748359235) (lf 131407546245323)) (node (node (lf 99516071190675) (lf 3342703) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607919) (lf 5302214727) (lf 7449960495)) (node (node (lf 837756402579759250) (lf 15436128358) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184565) (lf 1108007568553853078) (lf 136905708208312)) (node (node (lf 12013838499) (lf 15436226662) (lf 12013838499) (lf 12013838499)) (lf 4228341791) (lf 15772442787) (lf 3473689)))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 131951596797976) (lf 125906229502117) (lf 125906229502117)) (lf 869299194305118368) (lf 1062977070778040516)) (node (node (lf 1695879) (lf 3539285) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 136353669906516) (lf 7315365933) (lf 7315365933)) (lf 1477224663142154308) (lf 59930565189677)) (node (node (lf 2080563219) (lf 3506553) (lf 2080563219) (lf 2080563219)) (lf 837768498751226002) (lf 12396716465226540220432) (lf 13577312605488510795824)) (node (node (lf 2214846491) (lf 12483354682) (lf 2214846491) (lf 2214846491)) (lf 105015911276699) (lf 1567303803253391388) (lf 210014103650366))) (node (node (node (lf 1351813) (lf 3473717) (lf 1351813) (lf 1351813)) (node (lf 126455045701766) (lf 102266661453876) (lf 126455045701766) (lf 126455045701766)) (lf 15235326147) (lf 135805324288199)) (node (node (lf 1812111379) (lf 3293535) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 128658162139236) (lf 4228259887) (lf 4228259887)) (lf 129207314800843) (lf 139104127639781)) (node (node (lf 101715094462613) (lf 1105925) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571364) (lf 1531274456545771588) (lf 8892402629997261095088)) (node (node (lf 12819095703) (lf 15704580202) (lf 12819095703) (lf 12819095703)) (lf 11658617006051033448476) (lf 14967054497) (lf 3178761))) (node (node (node (lf 237585) (lf 3309885) (lf 237585) (lf 237585)) (node (lf 10920724719606218129416) (lf 14631256122) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 97926681115943859833552900) (lf 136355549880550)) (node (node (lf 29138736029715) (lf 3506535) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 14027432139) (lf 9298226494919463764140)) (node (node (lf 10404224882845128286226) (lf 1572997) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 1540282755446358038) (lf 2039929)) (node (node (lf 2617548835) (lf 1573009) (lf 2617548835) (lf 2617548835)) (lf 139100905971885) (lf 6913024035) (lf 3391763))) (node (node (node (lf 1679517) (lf 3539273) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 16913006716) (lf 129204361715875) (lf 129204361715875)) (lf 56630687883331) (lf 130307900137643)) (node (node (lf 117110136283283) (lf 3457393) (lf 117110136283283) (lf 117110136283283)) (lf 1080969475564863632) (lf 7449862223) (lf 132507192090855)) (node (node (lf 4093878299) (lf 16107217008) (lf 4093878299) (lf 4093878299)) (lf 136352328261812) (lf 16711885015) (lf 68726792364093)) (node (node (lf 8338730055520019054755) (lf 16107315312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405471) (lf 55531981545509) (lf 3195163)))) (node (node (node (node (lf 1597575) (lf 3195179) (lf 1597575) (lf 1597575)) (node (lf 1026919682631049348) (lf 12482723880) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1597507) (lf 1062977070777794724)) (node (node (lf 927837191354318982) (lf 3473751) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 126458199326806) (lf 12684992683) (lf 12684992683)) (lf 1477224663142137864) (lf 62129722662989)) (node (node (lf 118207768879251) (lf 3375485) (lf 118207768879251) (lf 118207768879251)) (lf 11363464596172608782372) (lf 16174948557) (lf 132507192107241)) (node (node (lf 2080595991) (lf 1105992) (lf 2080595991) (lf 2080595991)) (lf 855787295844221082) (lf 6376054863) (lf 3219847))) (node (node (node (lf 188423) (lf 3408183) (lf 188423) (lf 188423)) (node (lf 31338833174565) (lf 117659824472116) (lf 31338833174565) (lf 31338833174565)) (lf 1613893) (lf 8781695141208057757862)) (node (node (lf 5570224147) (lf 3195235) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 128658296356966) (lf 7449468971) (lf 7449468971)) (lf 1053962173398221003) (lf 139104127639725)) (node (node (lf 119307817394325) (lf 1187845) (lf 119307817394325) (lf 119307817394325)) (lf 846777897163456660) (lf 1531274456545656852) (lf 811091)) (node (node (lf 1318945) (lf 16644104312) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 122060287901856) (lf 3195149))) (node (node (node (lf 630789) (lf 3195205) (lf 630789) (lf 630789)) (node (lf 58827831894059) (lf 131953878499386) (lf 58827831894059) (lf 58827831894059)) (lf 125908377247941) (lf 61030211084331)) (node (node (lf 29139004497941) (lf 3441003) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 15906513101) (lf 7584211051)) (node (node (lf 120407194837147) (lf 14228168788) (lf 120407194837147) (lf 120407194837147)) (lf 3825541145) (lf 122610110881991) (lf 25233924152)) (node (node (lf 2886000675) (lf 14228267092) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401697948) (lf 15504023779) (lf 3227925))) (node (node (node (lf 385041) (lf 3293515) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 15301640264) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98531217821735768159698950) (lf 1071986469458690250)) (node (node (lf 117110136348821) (lf 3359091) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 16040730831) (lf 132507192058031)) (node (node (lf 6241394717) (lf 16912523388) (lf 6241394717) (lf 6241394717)) (lf 34638710399019) (lf 14564368537) (lf 1711436585126035516)) (node (node (lf 55528088969251) (lf 16912621692) (lf 55528088969251) (lf 55528088969251)) (lf 105015844126878) (lf 1603336999258325028) (lf 3211553))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 10201137176) (lf 55528894341157) (lf 55528894341157)) (lf 106115691323553) (lf 128108474425509)) (node (node (lf 647215) (lf 3244369) (lf 647215) (lf 647215)) (node (lf 4094009387) (lf 16912449608) (lf 4094009387) (lf 4094009387)) (lf 963883583311200390) (lf 1941613)) (node (node (lf 7822230220957885309060) (lf 3539315) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840803) (lf 16040714439) (lf 1080995317913600174)) (node (node (lf 10537361557) (lf 10200743943) (lf 10537361557) (lf 10537361557)) (lf 11584825526706189451290) (lf 14899962058) (lf 16980476092))) (node (node (node (lf 1089541) (lf 3522863) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 1785896) (lf 56628003282983) (lf 56628003282983)) (lf 5033746499) (lf 1612349146651181094)) (node (node (lf 663569) (lf 3244381) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 15302606948) (lf 12684992677) (lf 12684992677)) (lf 120410416455883) (lf 68726792429613)) (node (node (lf 963857191810515078) (lf 3539325) (lf 963857191810515078) (lf 963857191810515078)) (lf 103916265447603) (lf 5839151171) (lf 132507191877809)) (node (node (lf 6375858207) (lf 1785863) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 14967070879) (lf 3350935))) (node (node (node (lf 1368199) (lf 3359035) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 131953475846196) (lf 26940786647049) (lf 26940786647049)) (lf 55531042021443) (lf 136904835916005)) (node (node (lf 12013707411) (lf 3457381) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 136355146301546) (lf 11879702699) (lf 11879702699)) (lf 5436448837) (lf 139104396091565)) (node (node (lf 7969822190145161576596) (lf 327685) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3422871575) (lf 14295793812) (lf 2023603)) (node (node (lf 12953329823) (lf 327697) (lf 12953329823) (lf 12953329823)) (lf 139100906021037) (lf 1859683) (lf 3162383))) (node (node (node (lf 1286289) (lf 3227975) (lf 1286289) (lf 1286289)) (node (lf 96218878664867) (lf 14362869846) (lf 96218878664867) (lf 96218878664867)) (lf 1026937276964839556) (lf 13355938164705535279146)) (node (node (lf 83418980732527781374738436) (lf 3211631) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11216124826914660876304) (lf 5436465223) (lf 7449960551)) (node (node (lf 120407194820755) (lf 15301640197) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 999917878962077846) (lf 136904835801273)) (node (node (lf 87650737709102135901454371) (lf 15301640209) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341807) (lf 15504007363) (lf 3375385)))) (node (node (node (node (lf 548899) (lf 3375401) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 125354526933016) (lf 99517413499043) (lf 99517413499043)) (lf 106115288670369) (lf 130307766132901)) (node (node (lf 1695889) (lf 3424597) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 126458065109076) (lf 7315267629) (lf 7315267629)) (lf 44535120453701) (lf 62129722712109)) (node (node (lf 2080579607) (lf 3424633) (lf 2080579607) (lf 2080579607)) (lf 12148170899) (lf 62127843434569) (lf 62129722499121)) (node (node (lf 12684861589) (lf 12080021511) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 122060489179290) (lf 25636487230))) (node (node (node (lf 565253) (lf 3375413) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 16107044904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 97322144410151951708749891) (lf 128108608643271)) (node (node (lf 1712273) (lf 3211615) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 16644784248) (lf 1433647) (lf 1433647)) (lf 129207314784459) (lf 139104396091627)) (node (node (lf 10330428900450345598984) (lf 3441023) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103916265447573) (lf 51132995624981) (lf 132506789224625)) (node (node (lf 10671579287) (lf 15435874311) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 122610245099679) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 3178813) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920688686960707141640) (lf 12482838586) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55531042086981) (lf 1117024664621465828)) (node (node (lf 801725406134829203) (lf 3408231) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11745452199) (lf 138555109113976) (lf 11745452199) (lf 11745452199)) (lf 7315497029) (lf 9298240007368016167084)) (node (node (lf 1269787) (lf 12482723845) (lf 1269787) (lf 1269787)) (lf 1396146674166186006) (lf 52232641470487) (lf 16712130775)) (node (node (lf 12953329817) (lf 12482723857) (lf 12953329817) (lf 12953329817)) (lf 139101174472885) (lf 6778806307) (lf 3293455))) (node (node (node (lf 1417349) (lf 3424585) (lf 1417349) (lf 1417349)) (node (lf 129204227498147) (lf 15705047146) (lf 129204227498147) (lf 129204227498147)) (lf 47834058006599) (lf 131407546245291)) (node (node (lf 117108257235091) (lf 3375473) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 6375989323) (lf 7449927759)) (node (node (lf 981871590655615122) (lf 15704342533) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 14564384981) (lf 1121531562716496056)) (node (node (lf 11476983971) (lf 15704342545) (lf 11476983971) (lf 11476983971)) (lf 516143) (lf 1876069) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3506473) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 136349643374616) (lf 810742502000967812) (lf 810742502000967812)) (lf 869299194305052832) (lf 1062977070778040484)) (node (node (lf 1433759) (lf 3359063) (lf 1433759) (lf 1433759)) (node (lf 90673421238059478307651620) (lf 138552693194836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12101424440460528091144) (lf 68726792478797)) (node (node (lf 5838659603) (lf 3539321) (lf 5838659603) (lf 5838659603)) (lf 1482805) (lf 14027448525) (lf 13577312605488510795824)) (node (node (lf 2214846487) (lf 1572871) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 1567320846287667228) (lf 3162371))) (node (node (node (lf 1613957) (lf 3506485) (lf 1613957) (lf 1613957)) (node (lf 126455515504774) (lf 12886376500) (lf 126455515504774) (lf 126455515504774)) (lf 13624729795) (lf 135805324288167)) (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 131956697071716) (lf 7449485359) (lf 7449485359)) (lf 129207314768067) (lf 130307900350669)) (node (node (lf 101715631349911) (lf 1089543) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163571348) (lf 1531274456545771540) (lf 1085498367919390896)) (node (node (lf 14966579351) (lf 16107044871) (lf 14966579351) (lf 14966579351)) (lf 11658900734477227884572) (lf 14966988961) (lf 3211529))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 125356808634426) (lf 1400875) (lf 1400875)) (lf 117111747289283) (lf 136355549880548)) (node (node (lf 46730922074131) (lf 3539303) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 13758980293) (lf 9298240007367613317292)) (node (node (lf 1270031589472165906) (lf 589829) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 3825639465) (lf 1540278906820018198) (lf 3080313)) (node (node (lf 2885984291) (lf 589841) (lf 2885984291) (lf 2885984291)) (lf 139100905971869) (lf 7181459523) (lf 3424531))) (node (node (node (lf 1679533) (lf 3162443) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 14227767368) (lf 129205167055019) (lf 129205167055019)) (lf 56630687948871) (lf 131407411962059)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 14027448523) (lf 132507192090831)) (node (node (lf 6241361947) (lf 16643981317) (lf 6241361947) (lf 6241361947)) (lf 136351858458776) (lf 14564384921) (lf 208915598770268)) (node (node (lf 1351717) (lf 16643981329) (lf 1351717) (lf 1351717)) (lf 105565935583406) (lf 59930162274341) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1572904) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 1892455)) (node (node (lf 1187857) (lf 3490135) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 128657222615126) (lf 15906218155) (lf 15906218155)) (lf 1663051) (lf 62129722662957)) (node (node (lf 118208171548823) (lf 3391869) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608782356) (lf 1080978823360118928) (lf 132507192107217)) (node (node (lf 4228112411) (lf 14227767303) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 6376054815) (lf 3227907))) (node (node (node (lf 319495) (lf 3424567) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 14631206964) (lf 22542605918217) (lf 22542605918217)) (lf 42336097181763) (lf 9076843046387410583718)) (node (node (lf 5570256915) (lf 3228003) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 131956831289446) (lf 4228243495) (lf 4228243495)) (lf 1679437) (lf 139104396091621)) (node (node (lf 119309428007061) (lf 1089553) (lf 119309428007061) (lf 119309428007061)) (lf 4228325415) (lf 119311307415701) (lf 811059)) (node (node (lf 1297054836638056464) (lf 16912449543) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 139101174472891) (lf 14899937440) (lf 3244301))) (node (node (node (lf 368669) (lf 3227973) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 136351925076026) (lf 58827831861283) (lf 58827831861283)) (lf 954875284410613892) (lf 59930565173291)) (node (node (lf 46731190542357) (lf 3457387) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688745) (lf 15906480325) (lf 7584211047)) (node (node (lf 102814874558611) (lf 14362001413) (lf 102814874558611) (lf 102814874558611)) (lf 8120639529) (lf 135804653084887) (lf 25233924152)) (node (node (lf 3422871587) (lf 14362001425) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401632412) (lf 15772459235) (lf 3277077))) (node (node (node (lf 647185) (lf 3342667) (lf 647185) (lf 647185)) (node (lf 1053944578930204834) (lf 15435874376) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118211393151171) (lf 1071986469458690218)) (node (node (lf 6641530511650192507012) (lf 3391859) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 13893198023) (lf 131407411994831)) (node (node (lf 4093878293) (lf 139271) (lf 4093878293) (lf 4093878293)) (lf 33539064487979) (lf 136903762026649) (lf 2072812)) (node (node (lf 55528894275619) (lf 10200875032) (lf 55528894275619) (lf 55528894275619)) (lf 106115691421881) (lf 13134568224772871192612) (lf 3277089))))) (node (node (node (node (node (lf 286727) (lf 3309861) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 116558433779736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557171377) (lf 130307497681093)) (node (node (lf 9961593105864873607174) (lf 3342673) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234859) (lf 117661971955796) (lf 7315234859) (lf 7315234859)) (lf 1035941177349128326) (lf 62129722712165)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 16040845519) (lf 1080995317645164718)) (node (node (lf 12684861595) (lf 10201653272) (lf 12684861595) (lf 12684861595)) (lf 11584834533905444192282) (lf 14899962010) (lf 16980476092))) (node (node (node (lf 73733) (lf 3178801) (lf 73733) (lf 73733)) (node (lf 6912548903) (lf 15301640232) (lf 6912548903) (lf 6912548903)) (lf 5570617411) (lf 1612345298024710182)) (node (node (lf 1187977) (lf 3277149) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 15436824678) (lf 15906218149) (lf 15906218149)) (lf 129206509478091) (lf 110016382146554406048989228)) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (lf 101716973740197) (lf 5839151123) (lf 132507057856721)) (node (node (lf 10805829787) (lf 1785991) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 14967038159) (lf 3416479))) (node (node (node (lf 1630343) (lf 3391803) (lf 1630343) (lf 1630343)) (node (lf 31338833158153) (lf 136351522422836) (lf 31338833158153) (lf 31338833158153)) (lf 46734412161093) (lf 136905372803303)) (node (node (lf 10403111059) (lf 3506533) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 138554169589866) (lf 11879702695) (lf 11879702695)) (lf 6241787981) (lf 139104127590605)) (node (node (lf 7969822186296669536392) (lf 1089576) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228177943) (lf 118761551593620) (lf 1859763)) (node (node (lf 106113677893785) (lf 1187880) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021021) (lf 6913040483) (lf 3211535))) (node (node (node (lf 1417361) (lf 3342663) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 1786048) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 13355929156955920744490)) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106114751783085) (lf 6376005711) (lf 61030076833871)) (node (node (lf 120409073901723) (lf 15301910628) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 1108007568621101206) (lf 136905708339416)) (node (node (lf 11208532131) (lf 15302008932) (lf 11208532131) (lf 11208532131)) (lf 516155) (lf 15504007331) (lf 3408153)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408169) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 126454038577176) (lf 125905692565667) (lf 125905692565667)) (lf 7121298999747529801888) (lf 128108474179749)) (node (node (lf 1302663) (lf 3473749) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 128657088397396) (lf 4094009381) (lf 4094009381)) (lf 40136939708425) (lf 68726792478821)) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (lf 12550824099) (lf 62127843418185) (lf 1657386792662171728)) (node (node (lf 846764701413228692) (lf 12080701492) (lf 846764701413228692) (lf 846764701413228692)) (lf 103916399583387) (lf 68725718556749) (lf 25636356158))) (node (node (node (lf 1122437) (lf 3391797) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 16643981352) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 135805726957799)) (node (node (lf 1204243) (lf 3244383) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 16913219708) (lf 3288719403) (lf 3288719403)) (lf 120410416439491) (lf 132507057873101)) (node (node (lf 10330428900450345582600) (lf 3473791) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101716973625493) (lf 46734814781461) (lf 1085498367919587536)) (node (node (lf 12819095707) (lf 15436144742) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 1004422578034032798) (lf 3547567))) (node (node (node (lf 79791760605864921497911300) (lf 3195197) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724715757726105608) (lf 116560715481146) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 97926090784102505085681668) (lf 131957033582820)) (node (node (lf 1220629) (lf 3424615) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 7315628109) (lf 8855504637150434525356)) (node (node (lf 32437673631771) (lf 12483338298) (lf 32437673631771) (lf 32437673631771)) (lf 1396149973103722518) (lf 52232641372183) (lf 16577781975)) (node (node (lf 7084274890716363292816) (lf 12483436602) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472877) (lf 7181492323) (lf 3326223))) (node (node (node (lf 1679493) (lf 3457353) (lf 1679493) (lf 1679493)) (node (lf 129205167038635) (lf 16107700336) (lf 129205167038635) (lf 129205167038635)) (lf 56630151028807) (lf 130307900334283)) (node (node (lf 99516339626131) (lf 3408241) (lf 99516339626131) (lf 99516339626131)) (lf 864788446912544912) (lf 6375989319) (lf 7449927727)) (node (node (lf 1286173) (lf 15704563818) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 136903762043093) (lf 136904768684216)) (node (node (lf 12013854883) (lf 15704662122) (lf 12013854883) (lf 12013854883)) (lf 516127) (lf 59930162520133) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3522857) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 138548666662936) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 869299194036617376) (lf 1044961022799544484)) (node (node (lf 1695903) (lf 3408215) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 14631485526) (lf 11879686315) (lf 11879686315)) (lf 1477220814650114056) (lf 68726792478765)) (node (node (lf 5838725143) (lf 3187075) (lf 5838725143) (lf 5838725143)) (lf 33538661834789) (lf 132505178595533) (lf 1657386792661942320)) (node (node (lf 4228128799) (lf 1572999) (lf 4228128799) (lf 4228128799)) (lf 102816351084699) (lf 1567320846287601692) (lf 3187075))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 12080185396) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15235342531) (lf 9076870068535266394310)) (node (node (lf 5570207763) (lf 3342687) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 136354743648356) (lf 3154468903) (lf 3154468903)) (lf 981897982156300482) (lf 130307900350637)) (node (node (lf 119309428007063) (lf 1106053) (lf 119309428007063) (lf 119309428007063)) (lf 828761849185206420) (lf 1531270608053633044) (lf 1085498367650955440)) (node (node (lf 14966841503) (lf 16107233392) (lf 14966841503) (lf 14966841503)) (lf 106115557187765) (lf 14564335777) (lf 3227913))) (node (node (node (lf 630801) (lf 3547567) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 126456320278586) (lf 58827831877675) (lf 58827831877675)) (lf 125907840311491) (lf 1925227)) (node (node (lf 29139004465171) (lf 3359083) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 15906480331) (lf 1957999)) (node (node (lf 1270046982769180699) (lf 1089608) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 3825639449) (lf 1540282755446259734) (lf 25233924152)) (node (node (lf 3422855203) (lf 1187912) (lf 3422855203) (lf 3422855203)) (lf 7084401006900703232156) (lf 7181459491) (lf 3522835))) (node (node (node (lf 918828892453732484) (lf 3195211) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 14362001480) (lf 129205167022243) (lf 129205167022243)) (lf 98530627489893313900199942) (lf 131407411962027)) (node (node (lf 117108525703317) (lf 3506545) (lf 117108525703317) (lf 117108525703317)) (lf 434227) (lf 14027448519) (lf 132507192090799)) (node (node (lf 2214830101) (lf 16644087928) (lf 2214830101) (lf 2214830101)) (lf 136352328261784) (lf 136903762043033) (lf 208915598770236)) (node (node (lf 24741763391523) (lf 16644186232) (lf 24741763391523) (lf 24741763391523)) (lf 105565935583390) (lf 1603340847750594628) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3260715) (lf 1597587) (lf 1597587)) (node (lf 2751782947) (lf 589864) (lf 2751782947) (lf 2751782947)) (lf 5033730115) (lf 56631493189671)) (node (node (lf 139273) (lf 3539287) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 131955757547606) (lf 11879686309) (lf 11879686309)) (lf 1486230763086635074) (lf 68727060930637)) (node (node (lf 711652314142883974) (lf 3416479) (lf 711652314142883974) (lf 711652314142883974)) (lf 11363446580124630417428) (lf 5839167571) (lf 132507192107185)) (node (node (lf 6375596059) (lf 14228185172) (lf 6375596059) (lf 6375596059)) (lf 846779546229620890) (lf 1576312102153994270) (lf 3260675))) (node (node (node (lf 581639) (lf 3473719) (lf 581639) (lf 581639)) (node (lf 31339370061863) (lf 125356405981236) (lf 31339370061863) (lf 31339370061863)) (lf 46734143692867) (lf 9076870068535266164902)) (node (node (lf 82814444134824463330082835) (lf 3375461) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468967) (lf 136354877866086) (lf 7449468967) (lf 7449468967)) (lf 5167996997) (lf 132507057823949)) (node (node (lf 119309428072601) (lf 1187973) (lf 119309428072601) (lf 119309428072601)) (lf 3825524759) (lf 14497259716) (lf 679987)) (node (node (lf 10805829789) (lf 16912539772) (lf 10805829789) (lf 10805829789)) (lf 103916399665325) (lf 14899871904) (lf 3260685))) (node (node (node (lf 630813) (lf 3342661) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 138550948364346) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1026932878448541828) (lf 61030076801067)) (node (node (lf 46732801155093) (lf 3539307) (lf 46732801155093) (lf 46732801155093)) (lf 62125695672361) (lf 1062963875027697860) (lf 62129856897103)) (node (node (lf 120407060603027) (lf 14362386518) (lf 120407060603027) (lf 120407060603027)) (lf 8120639513) (lf 119311441649815) (lf 136905775456473)) (node (node (lf 6644097059) (lf 14362484822) (lf 6644097059) (lf 6644097059)) (lf 9298010295745849426076) (lf 15369789635) (lf 3211543))) (node (node (node (lf 647175) (lf 3457357) (lf 647175) (lf 647175)) (node (lf 1417261) (lf 15704342600) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 1071986469458493610)) (node (node (lf 7822122132367603810436) (lf 3424627) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 483379) (lf 14966972619) (lf 131407411994799)) (node (node (lf 6241361941) (lf 1187847) (lf 6241361941) (lf 6241361941)) (lf 11584834534455804051498) (lf 16711884953) (lf 16980476092)) (node (node (lf 29140078370853) (lf 98966247473176) (lf 29140078370853) (lf 29140078370853)) (lf 106115691421873) (lf 1603340847750348836) (lf 3359011))))) (node (node (node (node (node (lf 286739) (lf 3227943) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 117657945423896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557171361) (lf 125909316706469)) (node (node (lf 1302673) (lf 3375445) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 14631469140) (lf 3288703013) (lf 3288703013)) (lf 1035945575395639430) (lf 68727060930667)) (node (node (lf 1677910035) (lf 3375481) (lf 1677910035) (lf 1677910035)) (lf 12550840499) (lf 8781650092566125297862) (lf 1076488969238724782)) (node (node (lf 10805813397) (lf 327687) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 122060489179290) (lf 7449862207))) (node (node (node (lf 172037) (lf 3211569) (lf 172037) (lf 172037)) (node (lf 6912532515) (lf 15435874344) (lf 6912532515) (lf 6912532515)) (lf 6644359235) (lf 1612349146650951718)) (node (node (lf 1319057) (lf 3342685) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 15705260138) (lf 15906349229) (lf 15906349229)) (lf 120410282221763) (lf 110016824881924623630434348)) (node (node (lf 10330428900450345598996) (lf 3383707) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103915996995733) (lf 1744981) (lf 132507057856689)) (node (node (lf 10805829783) (lf 15301640199) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 14967038111) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 3440955) (lf 40134926082057) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 138550545711156) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55530505183301) (lf 136905372803301)) (node (node (lf 12013723795) (lf 3539301) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 136355548954736) (lf 12819243183) (lf 12819243183)) (lf 7315529805) (lf 139104127590573)) (node (node (lf 7969822190145161576584) (lf 12080021509) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396149973103820838) (lf 1761367) (lf 16510632114)) (node (node (lf 10805813401) (lf 12080021521) (lf 10805813401) (lf 10805813401)) (lf 106115557138605) (lf 7181475939) (lf 3244303))) (node (node (node (lf 1679505) (lf 3375433) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 15302393956) (lf 129204361732267) (lf 129204361732267)) (lf 47833655337027) (lf 13355938164155175485482)) (node (node (lf 86321931657363) (lf 3309935) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849709) (lf 7449747535) (lf 7449960527)) (node (node (lf 120409073868947) (lf 15435874309) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703129) (lf 1108004270018969750) (lf 136905708339384)) (node (node (lf 11476967587) (lf 15435874321) (lf 11476967587) (lf 11476967587)) (lf 4228341807) (lf 15772442819) (lf 3424537)))) (node (node (node (node (lf 1204357) (lf 3424553) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 128653061865496) (lf 125906229436579) (lf 125906229436579)) (lf 869299194305118384) (lf 130307497435301)) (node (node (lf 1433735) (lf 3490133) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 131955623329876) (lf 7315234853) (lf 7315234853)) (lf 44535120437257) (lf 59930565189709)) (node (node (lf 5838675991) (lf 3473785) (lf 5838675991) (lf 5838675991)) (lf 12550824083) (lf 12396576851988690042896) (lf 1657386792662171696)) (node (node (lf 1302559) (lf 12482723847) (lf 1302559) (lf 1302559)) (lf 105015911276715) (lf 68725718556701) (lf 210014103650366))) (node (node (node (lf 1220741) (lf 3424565) (lf 1220741) (lf 1220741)) (node (lf 95668720124038) (lf 16912449576) (lf 95668720124038) (lf 95668720124038)) (lf 13624713411) (lf 131407277777095)) (node (node (lf 1543675923) (lf 3277151) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (lf 129206509461699) (lf 132507057873069)) (node (node (lf 88520954929301) (lf 3539327) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 51132995510293) (lf 1085498367919587504)) (node (node (lf 14966579355) (lf 15704342535) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 14967054545) (lf 3383707))) (node (node (node (lf 79174032212100) (lf 3277117) (lf 79174032212100) (lf 79174032212100)) (node (lf 10920724719606218145800) (lf 117660227125306) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 97926681079912863791333380) (lf 136355080093924)) (node (node (lf 15944596496403) (lf 3457383) (lf 15944596496403) (lf 15944596496403)) (lf 16040452267) (lf 100344827939109294114947140) (lf 9298240007368015970476)) (node (node (lf 32437673615379) (lf 1572869) (lf 32437673615379) (lf 32437673615379)) (lf 1396149972701069334) (lf 1540282755446358086) (lf 136356019618006)) (node (node (lf 1335331) (lf 1572881) (lf 1335331) (lf 1335331)) (lf 139101174472861) (lf 6913024067) (lf 3358995))) (node (node (node (lf 1417373) (lf 3490121) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 16644571256) (lf 102816082649251) (lf 102816082649251)) (lf 56630687899719) (lf 130307900334251)) (node (node (lf 117108525670547) (lf 3441009) (lf 117108525670547) (lf 117108525670547)) (lf 1080961229026328720) (lf 7449731143) (lf 110620845065368920025317422)) (node (node (lf 1946378261) (lf 16107044869) (lf 1946378261) (lf 1946378261)) (lf 105565532881048) (lf 119311441764505) (lf 2072701)) (node (node (lf 12013887651) (lf 16107044881) (lf 12013887651) (lf 12013887651)) (lf 106115691405487) (lf 59930162520101) (lf 3162395)))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 1335431) (lf 1335431)) (node (lf 1026919682161262724) (lf 12080021544) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 869298094524989600) (lf 1062975421309026468)) (node (node (lf 1695919) (lf 3424599) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 125358687682646) (lf 11611234469) (lf 11611234469)) (lf 1477224663142154248) (lf 68727060930661)) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 29140480991253) (lf 16174948559) (lf 1657386792527724592)) (node (node (lf 6375612447) (lf 589831) (lf 6375612447) (lf 6375612447)) (lf 855787295844221098) (lf 1826911) (lf 3195139))) (node (node (node (lf 73735) (lf 3359031) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 116560312827956) (lf 26940786663461) (lf 26940786663461)) (lf 1017924579749298371) (lf 9076870068535266394278)) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 138553766936676) (lf 4228243499) (lf 4228243499)) (lf 1053955576194228418) (lf 139104127639757)) (node (node (lf 101715631349909) (lf 139269) (lf 101715631349909) (lf 101715631349909)) (lf 846776247694688404) (lf 12544200348022960848916) (lf 1085497268139327664)) (node (node (lf 8191210140627843104918) (lf 16643981319) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187757) (lf 14899937488) (lf 3178765))) (node (node (node (lf 237573) (lf 3391811) (lf 237573) (lf 237573)) (node (lf 32438747488291) (lf 128655343566906) (lf 32438747488291) (lf 32438747488291)) (lf 125908377182403) (lf 61030211084387)) (node (node (lf 46732801122323) (lf 3391851) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 14027432133) (lf 62129856929895)) (node (node (lf 102815008792731) (lf 14227767301) (lf 102815008792731) (lf 102815008792731)) (lf 8120639541) (lf 12617996332616565440534) (lf 25233924152)) (node (node (lf 6644080675) (lf 14227767313) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401697964) (lf 106993846205060452603936802) (lf 3178773))) (node (node (node (lf 253969) (lf 3244363) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 1785928) (lf 837765199746654370) (lf 837765199746654370)) (lf 98531217785703672605851654) (lf 131407411765419)) (node (node (lf 117110136316053) (lf 3539313) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 14966989007) (lf 132507192058063)) (node (node (lf 4093911069) (lf 16912449541) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 16711885013) (lf 208915598639164)) (node (node (lf 29139809902627) (lf 16912449553) (lf 29139809902627) (lf 29139809902627)) (lf 105565935485086) (lf 1603340847750594596) (lf 3178785)))) (node (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 14227767336) (lf 56627600613411) (lf 56627600613411)) (lf 5570601027) (lf 61029808136231)) (node (node (lf 270353) (lf 3178845) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 136353804124246) (lf 12685025453) (lf 12685025453)) (lf 1486246156383649867) (lf 68727060930605)) (node (node (lf 963853893275631750) (lf 3441021) (lf 963853893275631750) (lf 963853893275631750)) (lf 11363464594523139899412) (lf 5704933443) (lf 132507192074449)) (node (node (lf 4228112407) (lf 14362001415) (lf 4228112407) (lf 4228112407)) (lf 855786745484361882) (lf 14967070935) (lf 3285391))) (node (node (node (lf 1122439) (lf 3506487) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 126455917625396) (lf 26940786663433) (lf 26940786663433)) (lf 55530236715075) (lf 9076870067985174806694)) (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 138553901154406) (lf 7449600047) (lf 7449600047)) (lf 6241755211) (lf 132507057823917)) (node (node (lf 6789122479188201341064) (lf 10200743941) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228276263) (lf 14497259668) (lf 203416228479026)) (node (node (lf 106113677910169) (lf 10200743953) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665309) (lf 122060287901856) (lf 3293453))) (node (node (node (lf 630829) (lf 3162439) (lf 630829) (lf 630829)) (node (lf 10994736874783114616866) (lf 1572936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1026937276495052932) (lf 13355938164705535475786)) (node (node (lf 46732801187861) (lf 3309933) (lf 46732801187861) (lf 46732801187861)) (lf 11215841098488869093392) (lf 1695823) (lf 7584211023)) (node (node (lf 120409073885339) (lf 1785861) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 122609976533143) (lf 136905775456441)) (node (node (lf 3422904355) (lf 1785873) (lf 3422904355) (lf 3422904355)) (lf 9298023808193998979228) (lf 15369789603) (lf 3227927))) (node (node (node (lf 385055) (lf 3178833) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 16107044936) (lf 3288703019) (lf 3288703019)) (lf 127008023044291) (lf 1062978719843958954)) (node (node (lf 7822230218758660702340) (lf 3473779) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 417827) (lf 16040714443) (lf 1080995317913796814)) (node (node (lf 6241624093) (lf 1105937) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051482) (lf 1117012018962530456) (lf 2072764)) (node (node (lf 55528357437477) (lf 102264782405656) (lf 55528357437477) (lf 55528357437477)) (lf 106115691421857) (lf 130307766132963) (lf 3522851))))))
set_option maxRecDepth 524288 in
private def p2473539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32260e485ba98bf120462f4c878ae22a5a642c57114e9320e37c87349903029c05589dd0ae216fa63ec77b0d8a1b1c63e4c7f8bb21852361c77b0d861b0463ec075079e1dfa63dc35f18f3011c0964c45834e06c4209482d988a20b263bc5a50b6d31d607b8579028531ce0148027183d31c6590875289cf0d5c2734c6f85921cb2444c95711122f02636c53511132224635c7a518d324243a94c678f1a31964958c6397aa1d4a436c8f310d931865bd875298bf1bdc31a4c5d8d06184262dc6d517d1316610d863e98af25ac346896298ab1d5c5e08c53970a2422627c36b0ed130de4b98c4f186d31465c28538989f0d4402b893f0afa041449c89310046253c0e5804f028d31363d789250f21312e1a8876898931ebc449854e988f1dcc620cb77123130de61b8972987f1ebc4648624986f30dc4a38029004e31043a4896705ea0c7441687a5101a30fc4a14c4180ae24fc6208b3e988b24744064c43924e22f2620c36d129d30fe0148025187d30f65a8854e912f243444b4c37986e015c49f8029004a253c61e8bed0e9230e44b38957178222243d2880d128630fe112824c987b015c2be893e9877249c4494c3981ee14fa61bc95b0e96015c49f8c3586d630ce2ba876898632d1445e4c2f8c8a191c6114057821e015a5c0c5090b79213648b884c91531734408c46f0c411ea62ed874680af015c5c0897306c6139e014802705ea2e42123c4e509cd015e4a38025004e2e044b9835d0216253c5f9812d0372015c49b8757120e243c3d787a9124a2044123878b0f1a13c40dd87f70f2a22a42ce4247805200941f0834507ca252c1da841305b2091a616c30716091f3618383b506611e8e04287a30f991e7e3e4879f115e16725c0c10f170130ae1d3837e985330543c44c279192249c4334b8b8a3a2e2a612c7450cf5308e4b38c0d12c52e064ad857112b604143a58b80984310b42424c1f85ea0c7260ec3c10f05306e0b3839e98331af403a481587961dfa3d6c7ad1029305e3758788901f24344074c1596ee22f2609cc090eed30465c68b42981f1a0c3ba4c0d805600a45b54c0b8d7a1cda5f0c6c117c1302656a882e980f1b6c602c5c50c41300e2378c018b8a18925ffc5c50db6188a5fecbe310192fee281873497f32fac3f24bf785a20262581cb0312492fd6322876497e71fac3d58bf192221d5a273c4e70f112fbe42583b297db0da43b44beb923a20b25f4cb650f112f9e2cf856497cb21a45f1c91d117d2f86361807497bf04b45eec91117b722dc3f54b3b8e962cea5a7cb4f0f152f661d0839897af0bcc1cc46298dc618a25eac7a712151fbe48a87ee97a71e9c485875497a306d41fb4bcf8f1a13c43c54bcd87421dfa5e5c30707311fc648b87f097931d5c5bccb790f192f1e2a784ef0f112f1636f878897871ebc492878c848f091c4a14bc18056009c5de4bbf921e233c3114bbd8a3a14d25ddc831049a2ee63d48810976f1cfc415892711f12ed6229853c97671b1c03a4bb192122ebe48e891a975b1d2c5cc4bab96ee20aa5d4c56d0ed12e9e2cb878c973b20dc3d78b9c974b2b9c4154ba38f4a232a5d0c5970ac92e7e5ac824c96cf2d9c4084b9d901609325b0cb61106d2e6e5a58318906b1eb441a4b998ae21d925cacb9511112e5e3d789250f152e563d28b9392121d5a1e6c3cd00e92e463ac8909123a20b418e4b8f8f56223a5c6c5351187230c479888c971714d418e8b89911e2e1e45b8832970b24744444b83961a20c25c0c5650b3e257a5bfc6bb0ef92df636d875b16f71e2c5bcc90716ef249c4924b758d2e258a5b9c62116e32d144834b6f921624344774b6d88da18825b5c5c50bf12da64368b6791e6243a5b2cb611249201e482880696c70df4421c7af10852d665ac881096c31ebc5afc9070eb12d7617b87c58052009c18e4799810a1e643e24b5b8c861d92437c7ab10dd2d663d48b57921e1d6a5aac6b10ef92d4e239854f09e218823ccc7990fe2054a5a8c897169f24344954b4d86d21d9a431c90510c52d2e3ac8b1f963e20b25a4c3cb082d2076472881c968f0bdc1d38318968b249c4644b43889217e25a0c5c50bed2cfe2be8768967b116429d833707920f1c03a4b3b8ada1592156c2ad04b92ce630a861309b61afc03a4b378c2a184c26d845a9657140c5954b3584ea1a02599c5c70d0a1982598c6f10d012cbe3a48746965b171c346865e91ab249c46a4b2b85aa0262594c4d50b112c9e26a877a964b0e2c2c24b238bca1d1a590c8bf163f24744844b1d822a044c58c4b1b868e188c41e88cf91e6233a58cc22704522b6e56d800c962f0c6458ac1f30c2d2c4e1cc81b50b092c460b38584961f243c2fa8b0d8f52230a585c10f06912c261128346960f1e94416831a960b17843a34b038f5e221a580c2130c2d2bb6006820315d92bfe1e286b695fb19ec34082a709aa01d257dc7c515f301843dcc7990f712bde36b862295eb1e5406b8af38f260032578c5e7096619fa577c00d15db01843c989150f6d2bae3ac834715d3241c573c927106d1ae635c87c295cb241c3a94ae390e61ae648a887e8d6f1ae435b807495c30c1c1da839895bf0f943c54add895a10da56dc0850f2e245c3e24ad98f8a021256bc77315ab1e9c48f4ad391f2249c4834ad1886210bc33c4acf86b6286a566c3571465) (q (ReplayFast.packedGroup 6 0x361e36a867a9b0b112429c4d8387c21e2a6c0c54f0c4235fe467889897eb1d245fa4d7d93d21b8c4f64d7b9a4e1e226bcc3070f51180e30187469aef34543ad4d75925a1c54478c8f311e1314e3a98c530a6135ce1858746970f1aec05580a90c8e1cda447c88f170e0c6a6b8c46f180935be3428c6a9adb1b6c2378d6b987a1e226b4cd1b06912d2605480a706d22d226b3c3450c4d35961a48b1d068d1f1e3e380849ac7043c6b0c46f0aa52dce5b987529abf19043084d5d8daa1cca6adc6870ee5356634285f69aaf0d442068ace9827304c18c4d558aee1da26a9c3a70eed354608280ca8f4b1e9448d87728f5f23243d789190ee5353e112834a97531d2c5d4490b8eaa1a5c4854d4d9a4e189a6a5c70d124b24946a4c92711d5351e38286789a8b03dc0a44d4398821e226a0c90b0ea934fe36d8d3d98ca1e2269dc7ad04a134e636b85cd0c4134d60668d349a6f03c419b437186e203dc1ba4d3588721502621c201168120de62188368ceb19d41cf4d338c861c12698c6830be934be06e831c9a5b089439f862317472e8c47d4d2b868e34a6495883b921a20ea693c92b1a4b24344664d2384020c645c18b42994b32943ac4d218bc219e268fc3bb13a13476032893d03d2084a68dc89b116e20fa47cc7af11f21cfa68cc895123a23ea67dccfb120d345e1b287589a2b30ec4834d0f9a1e0c6a689c32b13da171c05580a70afa15dc4e089d513b214745a188bd0f5e224c6608c709a2314742984ba5974a0d22687cc3b105534364f88d0b8db21e22684c6d50f1130a62e386850db230a42fb4d07917a33ee3d7889318e3043c2a847a7865627b42e380cd0f4e27042bc89d918e215d44ee89d50a3a11246084c7193ea27b419587a7138215e44ec85c713aa2b566388b428f4f033419587a719f62b544fa4cff8a3a14ca56ac9ed0b8e0cac56a4cfb93da33e62e38cf798e217da677c75b164217da676c51d15a71cfc569875895ab15c456a89dc98d7171c2fb47a78f4e1a0c4f6868d0efa27e23d3c9ed0f4e1a344fc8ced18d627d41d080cd065633ba3d3cc6b13ea0e84066832b0f4e33be4e4836319c72d2c19047a7874227b42e385f711821e9c48f8ce299bf32dc2248b8c98d70494045806700c624f463589dd0ada33fa635c3a118d6337c673c6830ef5337e066832b13da171c56a4cd3924a1ebc665c8bd0bed32ee371862098d70cac4f685c713f21a34672891f0f4e23042fb4ad58aee27544ec851d08922e342fd432b865627423c9c79519c90cae3c989f506560da44e2820113910cae0f9832b0f4a1e4c4fa89c5040227243e689cd107202a4053841507c20bf456a83490ae215f44ee810f13812b561ac88bf8afa27023f5c6d50f5708943114237846e1c3a3cacad511811e4e635832b93da171c45f89c50402272465d8ce70f260cac4e883cb13f21a3467b85f48f272714673820113921e4c67c89c08f27332c4fa8cef138a339c1a8875912221eac3f589070f5e20dc65d8527040227240fc88fb03e627b42e3897d1272341c19b82f319be148c292810f0696003467d823b0f2604ac3ca817519a5341e66589f519de271467383510eb224443d587eb019a043c67d4d05888e17d2681c43f08ce1252680c52315e533ee1a88129008e2752673ccbb199627d46778547138a08044e481f319ce27041b28759120e24443d787ab106e1fac67d833106720bcc066810f069608ec0944cfd99da272267dc3a1138a08044e4891b19c733b46714ce7814e0294043898101ee0cd409f830b0245338e67389ec997733bc4e28201139223ec45f81f313da171c4ec851d19be32ec67d8330997727b447d89c50402272467788bf13b2171c28e8cdf03e6022c0338063127a32ec4fc8ce319fa0cdc67fc0fd003a030425b858913c133f64f688bf138a08044e48cfb997633b44fc4cbb93b2171c65d4ce38276338c19b4cf986ce274265dc68d197533be67789dc99ef10e42a14cf58d061e0a679c2250c4933be45f89ed0b8e33bc4fc868d0ad6275465b89d899e3147c2908aee99df271410089c90efe33b61e589d08d1f171c347844b0be932b665685bc99a3090c0964ccb917e27b42e38cd1199533ae0958ce9906e249c3f14ccb999617d2673c9f919cb1a343ba4ce387822734670c2fd0e7d337e179873e99bb0d1c66dcb4f107533662e38cd78d0a17d2246c553091a04a23cbc9170f2d2bee57d808499ab043c2a94cd38fae0392668c9d50892333e2bb89d8999b0bd41a444c18cce1984260849c99971a0c3468cc98ef627e2663c51d13b9331606c831a977b03745de4cc38dc6188a3dbc7b700c133062cb85bc997f165c3c84cbd86ae1d5a65dccb713a932ce2cb8cb295af328c3bb490b95ae242a65cc51d01ba14ca65bc4490be932d61b187569967160c4f04cb1971a17d2579c79515e532be1f083a1082532b62cf89e0995711bc2a74ca995ae222a653c75301ba32964888b8f0a65328e5e9891e9943037418d4c9f8bea327656b88c099371a1c64cc773192f31ac48d48e7810a1bbc3e588b311cd2b8e06e820106be0c72439cae30939118648a887287b310bc269846087af0f6403783d6992b1ddc649c91919231ebc4928ade9817146460540c7818e04721e6c3cf0799323e37c822d0c6d322e6458c8d8d8a1dea645cbb30ef5) (ReplayFast.packedGroup 6 0x82472c999004122ee4c680209173261401048b7935a0082459c9a9004122c64c4802091432644010489b934a008243ec981004121e64bf8020811f023c010408d811a0082022c0450041010e0218020807f00fc0104035806a0082429c93100410246048802080830104010406190a60182006c85300190216459808490eb22cc43c4857916622c23dec8e50f791e8647287a08f3b23943ce47d1920a1f423cdc9050f35200e48288028fbf24143ef47d9920a1f623dac9050f69175e48b85d690ab245c4504849922e21d240cc9171031205e48a88168fab24343ea47cb921a1f2a422c91d11f510ae48e842a817b247405e4823923a21123e7c9270f9d1f0649387c085832154160429390aa0a4a0f1c85503c51f2642a87c89043215442447ed90aa1fb23ffc8b71135133e47984ce8e7f240c39f47fd92021cfa3eac8fd0e7d1f4e47f873e8baf22e42eb47d19176175a267c87d099d10ae42b842a8583208c160429390420a4a0f1c7ff03c51f3e3fe81e2817b1f4405e47cb8fa602f23e4c7d501791f063e780bc810b1f2c04247bd8f920212030c7c100c11eee3dd80608f431ef4030400d8f4200323cec79d00191e6e3cd800c966b17a459a4b3d80662cf26dbc5c51b6d2c7601c8b1c963300ec58c4d8b8032362a6e8c5c51ba1390e2ed8e429cd31b5c45446298b9a18a2647c5e5191d045e01c811685c302841704b318bc22cc2171c0a105c506ee04f81ba81c7009c07140e5804e039216fc0a105bd08260148208840b00a410242078052081a115c03b045511d601e847488f300f423c4477807a11da227c02b089d1136015844c8a1f028c287404b804a012a024c025009114460518510809b009402640e1804e0382610c3690f99146e0228c20818f01040634483808a120a243c045090d12260228488890b0114242445f8066117a027c03f009d0bc6055851a81f700bc07d40ff805e03fa07ec02f01f90406017810085df02a417742ed81520bb2156c0a905e1073605381cc84ff09fc1564b2b808a2caa08ec041023904860208120823f010408f4233808608ca117c043045d048e020812288b700cc22d4103805e040a10cc031043108c60218230846b010c11a445d80661172231c03308c508560188214842f00c410b42138062084a707c02f1c1d36e62698db887b300cc1ec4e67890218fa732c5bd0b6e072c2bf4925924a1e2a731c6ab0ef9398639784f90e6d397e245870c9cbb086c5754e5b8962160a72cc4c50e19395e25885e10df619e272ac0e70319394e1aa8b0a91b723cc46d491b92361d5a728c3eb0f15317e3a68c5e9c9f241c726cb771a1520be486882e9c971d343a34e499212235e48e88d69c8f06042084e4584ca0b5a721c6b30cf2134c308491b92362422720c1af073138fe28c85bc9c7b1a0c28c87329c771ab435780748f031adc3c04e3982fa1dda3e1c7c3010938de14d82789bdb11bc6f64451892e126420d84509c6b0afc15e83469c6703641d7831a9c6305f418d479f8f3e0212717c1e7072d1efe03088b30f7d38b663188ee9c571a1c3ba4e298b6a1cda713c72f09b21cd2712c2f5021e0d541a58d1b0aa9388e18387469c430eec3bf4c338e9630ca6f3cde70e1931066858c411ab5387e0e484129c3b171454447978f2e003270dc2df0f7301843dc8826984b30941cb485b920a216a70cc2b1055e0d1a70bc3a1072d38561d080cd0635216648b88589c270c3c3a34e118d0a2a32707c0c103060402706c1ed03d60e5a705c7450bb6177c704c279072d381e492870e9c0b043c5024e0396a231c2700cc410ee9246e48e891b0ee937fe1cc839b061a09e26fec2270ba2188a6fdc6e30f1137e625585828d731ae40424df784ea0e5a6fac307072d37ce3a5876a9be3070c0b281b69bdb37b43104def87421dd26a4c6970ee923266a488c89bdb1ce42a94deb92561e226f4c70f1bcf1dd45d788ec9bcb0e7c1cb818515f9306634187168d971afc60c46c98d9201cc365485f922a217a6f1c5f70bfa17242264de185fa0f941bf4ddf80e201bc3664ddd8efe0fd62c28583054e0614593807487e70fd404983f29bb711bc3a98d150aa937661f68dd78b361e325a7cd4b15bd23365a788cc9bab01c403983d49ba71a1c3864dd18eaa2dc43124dcf866a0cc40c580fc966f2cdc6e6c0330c2923ee47d873e963708942e68b1a9b972f9424a4bf780862fda6e4c02f006615026e3c9a50131371632386189b8715b429f4dc1840236ec6214dbf8b8a171c55c4d19830a1622670cce11a3231c26decbfd04992e8e237873f174618823e1c9150f8536ee5c183189b7310bc25b4db78c4230c42fa4db5805e062c5f04db38e7e34642a74db1805e00cc2a14daf85ee0c626d6c531118617e26d5c68d0ee536a634187729b4f08943134893924e224c2a94da38d2e368a445c90d111536961ca87469b471124654cca90a611e9638687a511d936862a684969b3f1d243b248c1921a23026cec2f30e8d1f9e48687e69b27364c4964c078ae227723d7c6970f5e301a6cdc91f10d724344354d99815602a434187330e6e1bc432089ed0d1a27926cbc5cd0dc61eaa6cac83b0691210642a88409b27233c3104d9187c2104a6c7c6db0db227a42f089ec9b1b03240b44d8b8e9a007423f811d0ad136262e28697196d))) (q (q (ReplayFast.packedGroup 6 0x20bc4218fbf06fd3f0e32e825e9f83037c18f4fbf85ee3d7418d8fbd81ae054a7ddc8cf0fa53ee62e28d22978f16645e34fb789de153a61ec599187a305a7dac36105ee0e9c4848907175e2fac4118d530eea3cc46d78f5d063613340fb80d70a561edc3dd879b11f21fbc40b85d302a6097c1c14f3d8ef61dfc79e83f49f671d2431f4fb18b8e29027d7ca430db628fa7d6ca410db2290a7d5c44909293ea62e28b429f4f172c2e487969f4b06841a4479d89e214742cd88f90b9617243ce4fa38a3e14843cb4fa18bb6184a7cfc6470c862b2455f8ef58db6089477a878a9f3b07ac13b4f9b907224a41a4878d174304145d04ccb91f2332a7ccc4490a693e5e04e80a104a13e5622485310e722d0a15ec2b3057a09227c9c93b013631f44f14f8f884221123cec79d0f361fd43e381531f1d3e464ba89f518fa2ad27c7c2b907093e363ab8909170a329429c8f2708961eda75dc3491c6a3aec08b4f8b8872185a7c4cf6b04bd3e1e54d8c33141d3e160a585849f07178433d4f81889217f27bfc44914bd3df65bb8e829ef71b6c5344f7994d6342c5364f7795661b645584f7594d61b645364f738b8e2a6a7b8c0dd1edf257461989409edb282c54b8c3386da30ca7b5c51f0ba61f527b4c5e91ecf09ac33d4f658e921d9a7b1c51d0aa13d8608789fa9ebf14743ea4f5d85ee0e9406f831a9eb706a42094f59803200540214f57808e093a783c6150c2207947834f558fe2206412f83831ea702c40a94f498bb21aa47a44f5188260b6438b4f4f8bb61ad430b4f4d808e12627a5c5d91e9319043094f479daa2b2a686c6b10d7634344f64f4584023d0e5a58dae9e8308042fe4f3d879e0f3459384db0b123cf42a14ddd95921b6c55f479985721e621fac77f07ea1dea68cc77f0ef60a9c6d88ddd1a321ac43628075030a062c2c485431e7f13f46dc4f339e660dfa68cc77f0ef60a9c6d88ddd1a32062c03a8b270b123cf60608e7e9a330a9c6d8854309b6117403a842f1a313cee2e785d115b53ce6374878a9e6f1bc431a4f358db22b7a799c821125d3cc61b08f0185ee3c02797c31d1e5b1ce429685f89e571b6c56f47e990da1fa2794cb8306393c9e28f852115e53c963b287691e460db450586431dee2832791cef71e43299c3218a688f7320bc4078daf074a0e8c3dc4f1f81ba27ea353c6a700c2238278ec56d0e961d9278dc9e713562bea78cc2011a6b2f8c5f585f91a6a0c7278bc0cd0a813c563aa8c919922241a789c6e315bd3c46111821f15b53c3e2b7853c9e1b1b8c5f44f0b8ea62aaa784c6150c223c1e15282129e0b1b645544f038a7a1e1422c83cc9e030e8c0fe83189dff233c4968ade9dfb1ac43bd4efb88c21eda624cc49120d3be600f81e5166d3bde73a83e506a6089477acd291d4d3bce2e68ef188de3602777c6470c253bb61f28b089dd7190c53d4ee986da1db2773c35316113b964d68ee387ca0d22770c46f14ed3b7e2e686e3108a24a43c44edd8a06120a76dc5090daa1cb276cc5d90c861d2431a4ed788ae10da76ac3611da71d5c4838b771ce93b462ec86109d9f0b6c38a4ecd87d20f9c57d4ecb86c21d52764c97513ea3af456147b9849a1ee41284ec78f3a1f6a3dcc2af0f720b82762c6450ecd3b0e17e8eb69d7f15ec75f4dc78fb21eea4f0c9e11b8d3b0617b88449d7f0db43b44ebd8ef61dfc1e786b69d771f7c3e34eb99cea3ade42289289d6b2c9c21b8eb389b61dea006c03d09d211dc00688649d63112c2984eaf9cea3ab64958bd51d571d54754c35b06ae285a753c2fd068d3a96133867c886b3a2c21a85669d4709d46f24ea19762339274fc10f0aa93a761ae835b13f53a6e1b2804704a13a66365807508b2185a74bc2cf05a607c274ac22d0c7d3a4e13a8e3b0cf53a4671d86789d1f025c27e8e8d8d02245413b4e8b808a01042b34e8983660482743ce7513fd330e2e68cc29d0b0254280811d0acd3a0e73a8a489d031b5c32f4e7f835e05a273ecdbf1cf71a342fa4e7991e622cc73bc5c70be926d64da8ac10d1a2aca6e6c0311b9939d61f2878c9ce700c401783349ce317a4737c3090e8d39b62f387469cd706cc09149bd8bc618d24dcc33306720c2410a404f814a013a4dac6870d2e2ac24d8c1690b1126b60878a0893530bbc15089a5852a19ea4d0c42f08a62602498c01b061624c24cecd530ee61a5c51e49998ca618da4cac3a70d2e24d44c8cc090ee926360388168931300c40178338930b0114021863e930319e448a86d292ff19ec4bcc617121b079c486493d8bb619ec30981ef121924d61008b46926303c4493c33506660a8c10a491d896612ac22e853c922f12cc21b49158cf20a6c340490d852e084a482c1ff168100864b8802092072574481490192b2240247fc95111fd23f64bc88fc91f725d447d48f392da23ca472c95511c922ee4a488ba9173250445c48b792d222da459c965116522c64a288b091432534450489b92c2226a04cc93d013121f649e887c90f324ec43c403f805a00fa01ac9330069214e0118852809f00b4027404b813a012a024c09d0091013604e804c809700dc0254049806e0122026c0370099026649a80988033006404c4017802e026200ac015013100864da8020920726840104901933a008247fc995004123f64de802091f726e401048f39362) (ReplayFast.packedGroup 6 0x16ea76ac0a7015616f2764d0b912da31f2614ced5213e2ad41008c291daa3b2285fc86f1065064e0c981baa17b061c2e050bb888a124285cd0970bb61ac401880330c2d42de01780330a8a256285ac0a701561702859cac92122165c4b889f107ea2aa257ac5c90b962bd2858c97113e231f2857c74d0ac142861fa8aa292c332240078961214216140e18168a15b25744ee8c7ca15700f401c8552a1531b643c550a78f62012a852c251049a0abc17050a38b9a2112850c59f0b75427e2f58f90a13b143c030888485270e8c0fe82dd04aa1a2c1494fc185ee0e947e04af585ee3c047ae831d15ea1eda84dc44b0d323d0284bcb55079e322a849d093179a3d12849cab112ca279475e50919daa2b1a831c36117253e964b889f10a3a2a3c79e8aa88f03424484d8a6d20c629bc17b87551212241c5c28beb10462b9c5bb8f0107ca2f3c3c589cf1326297c50086d90dc229ac3c0879d9f4a1e7a3c0c993139e0bdc3e2859706ee166c56c8a650f02298428e8f5d0f322be41d0844516aa14d453380d70f391e062bc8780a0c729b48488a6f05ee1d54484890f120e24445f588f110da2ddc5ed8f010f8a33148498bcf0f161b6c37089cf1326297c5348da114c61d34831909714c1424e4e7899314be011c84a9092a13742441bb8f7d94de1d542ebcf7d120d078650a81cb0b2e0d845f58f0110462e145f18ac9150625dc4fb89bb05ee166c2cc8aad07ca1e2c5be86d90dc22b143de8ad90fea426c549851d1eba211457c850d088a314c2488535099a119c06b8f410bae054c0f08384a13715e42c185b9096212ac178509986c23c044bb89f71376011c6628da115424254849878b16fa1b8455f874d20c62a4c84bc0dd18f6065c3de87fb0375418e02385970ad615842b28465020a125c095850d032e418a84ac24709da125a6d0ccc5008e3c042cd859921261e2c37087bd15b21fec81c81bb0a1a368409550938f0e3b34286870d09963d32848c36114dd423e5668754a11b11bc845c6210e72153a844c23f093135d637082db1ae9421e1d587769b4f0f946d3508585ba1c5a841c3a921031a7c3ba423797fe1a5c11b8b40a0ff0a3c3ba507d87521dd2143c24f049a0a1c170507b8d2a1dd26bacd750f15369e3c5892b1a4a369a83cc6430c2541de1f28b7ca0eb089475350738ba2087c31150718a7a41be217906d89a611726f1c85915f207fc6f14f678e823d9a835c58520d3407c2a150678ba61e6a824c467209141960578116a0c740e456c50618ade14fa82fc929175e3fc282ec19d1f8d3f160ce8fc4a0b71fd440f85db15e219fc255904d03e60c7c06b852b02a61f5403f8fd783c23f5a82cc2f70f1a24a482bcbaf1046354c3ba901106fe1a740b98feea0ab037c2228ecca0a716342c790451d99414628787129fe71efc40f83a705ee3fca7aac3e707d2403476686891ea9413e16f87169f8f0bdc48c884306fa0ae41bf891f105e410c04287bd15b2207c3fa8fc70a423e8c0a981f71f81413622d8616981330246a94fe58f7e3f2c40f8fe4a0970d7c650503d98120c6a7f9cb471fe640f26c9c6eb08da364c60b50498a46153a823cbeb1f35411616e869f0e1d410e0138029063d410605087149f07094c36a86e104be207c3df89eb1f06279a81fcc3b10cd40f61c181f704bd37ce2ba8df2a07714742a74477808e40ea213c42708ed40ee7a68497087a11e281cc35f198a3c0457c503781620e1281acdc32067407c2c2503189f612da810d0210b0540be3548610a05b243433f502b8c82176435d86129f171a0c7c550299586171c55a50279d962b2a344c50d0d121c32812c5e90e8d408e0238494a04306bc2c45009808e402280fc183018203ea80ec3e5044a1d545748ea69ddb3bb455247819b6214f429f85850b0603340c180c102d210bc269831b012a021c1d08781096d406e17b901a8f330bdc18d837f06fa035c0ce8798a0370e94718501988ca405e24b89d2a02b07dc18e50138d62185a662c2f7074a33127e4c3611f9140461d48775050a0df2807c1991bc13b3e3708ecea01b0fa41f38ad8a0170f9417e83591615402612384ef092d401e3518904a00b0d44801c2fd1dc54006077818c95d708945754fff9392005400c8017117524f649e87469ffb1d5c5554199833202dc0a94ffb808e04aa7fcc46f1b4d3fde158824e9feb067c0ca812a9fe7066c7e54ff185ee0e9c6a98775099a2d8c7f7817302fa0dfc18d882f108d20b617b83a71aa61dd4266882d1fde05e40be8e3317f204b27f7c5910f422292416c1fd1e020a2c41682509fdb05f47f5cb4b0635229e2668591114e3f240304fe986aa27ea7f3c01711613f9603f825e9fc7005c47d4ba5986e2e943e24b6385ee2d8a6e3cdc701c53f863ca87749fbf02bc29285509fbb1b8c55e4fdb819a14fa7ecc29f02da0f727ebc65b04bd015e013802500ae04a27eac49913a53f4e4198bdb02513f466d78f011f9f07dc5774fcd88ae14f27e5c2f71e020c6c3d080b10fea054a7e4cb4b1e613f1e17b891f123220bc3ea884306fe0df40f0865d04be016c0fe815301ae0c7a7dfc2f7074e3f145e7892b125220bc5d788231eba3c046a9837f0b1a3efc3f787b69f8b0bdc1d387bd0f861fd47e28d530eea16342c787b716c73c041428b6310553f1617b891f1232)) (q (ReplayFast.packedGroup 6 0x165c17b83e506a625c44158ae716ee0d248638ee499033ae456c4971840225dc4fb89bb05ee0c74066853f1526147406e90d1142a2b640e590d31ae91fa64bb89f7137615f42bb8571142a2a4c5508a83084203742cd85991256431c56c87bd0ff61fa44198b8f17b632e463d817903751fa606e835f1eba40e40dd850d088a31ec3f48f4c925f2d6c55f83e506a63bd23cec59705ee24bc3ce857d0aee15c44b88c8b1902321c5038a8512ba08041af80dd1d7a0c7454d8831161a35ba645c9710f3a15dc2be85970b36166476a835319161b647928831105620cc58688f117722ddc5c78bdb1ade410486790c714162a2453c8ad901ba32e4344885518f605e42ca4f2585ee1f14792892b1182203c6b790cf2186282c544842114f13c9617b87c50db2431c3c58f25040235bc6d788bd06f223545994f25934e278c5058a8914f22b6481c842111de1a22645cc8b1e8e20cc5c78f25141e250475e4f259e4a3af44ac8f2312a93c965468a7d1e471474662c0dd1f3125c63ce85710afa1d4417b897106be0f945d290ad0b2e3b548648cc5125525c64e0894118f91e761a982f712e21d44791879d125623044178f251ade42d42cb896521411e763a8897107ca3c8c85a90c715be2f3c36c879c9e4b42d464582011e4a0c7475e8f71216d1e76645820105ee3d1c418882b17722b9c7cb90cf0f393c8e85a82f70b3616641f28ba51e4624ac417883b06923a9c01c854b0226088410e87d51e8e171c2e989e315b53d1e645877f04020e846d74f2387ca16642cd82f7218e2b7c36c8c8b04021dfc1d08daf106220ac5dc8ae71f2e433c1a48ee595b2152c0898eb99f4e23e2645c9651d7a2ac24b8c35316b6165c64490b512e224ac41d83e51d4e08944b48c8a96b71d245ad4cc5907617ac2cd85991f263b241f283491d4e00e42a58113044208743e390670fa925c685a90c8925f0bdc4f889711d7a2b04497857d0aee28445478a7f06be31f43bf8ab30742171c691492f92e227c475e8ac105ee0ddc1f2835321622acc10085c7125e1d243a58abb153a1b8c7d28b8b9d6e1e2a497c3e505ee0ddc5c5882b17d623e47d28f9b15390a4e0f0829314e229b44a789cf132624bc2be85770ae228045308a6314be0d7c06e851d084224ac3c687891d721b7c533900d0892409c8684421808e147406e835f05ee222c3f3882f0faa14d4094831d198a3c04222842102123f3a75cc7891a161b5436d8a6b14d2176c3588ed90cf2367e21984fb090524be1bb892f14ce0804741892b06a620bc5c5cbcd1b5d2bd62dd85c109ee0bc2497c5eb1e463bdc3b2874914d11ee6692889721190a4e0f082f70f720a4c4978ab704022bd42be85770ae228545498aa117162a0a57ac92f156e080417b83e506a639d477b892b157e20bc41d8749063a0d243b480cd06da285406e810f1526370c550492f9cea24ac44b892f0afa15dc2b88a1515262a84571c51d18e124be1f283531dee3e7c6cf8abe85270bdc7728af51cea24ac496892f118220bc41d88f11d7215f42bb857115c61b641498d6f2082258c53c89a714162a24344835f198a1eec54b8f6b112e14747b187d5021217543cd4ae39562283c5718a8c9d732bd417b8eb91e4a35bc54b8f6d0e960d7c1f28349020a2f9c5514f2595623e1c1008353063a033406e853f15193ae617b8f471ade3ae43a483e506a60d240878f249adf08046b74f4785ee3d1c3a483e506a60d243b4810f06da283a57ac2f71cea24ac4178af51f223af257ac82f05ee25544b2820115ea15f42bb894112b20d7c6974af5840224ec4998023105e230485b909b16860d4c57a4b8b86be03742248b8aa04f2e2429a4ee585ee39d4495882f1dca3e4685a857d0aee27044ec8bcd20953b9649688f1125620bc17b83771dca31f468c8ec90efe1dec4ac86d907421a0c825870d128214240e5857d0b813b964958ee51dee2a92772c643175a42b417b87490c861d9c1a887650afa20ec7724f479dee2ae275ccef7155d3abe3c48d0b0db62ae23dccac912de27bc4f8897114fe3af45608eaf153a2eb46198a1106be011c73a892b1dee230455d8643156608042e387b9088e17e2757c97113e23af456082f706ee3e947578ab30b8e3ae2757c3771f4a25c44f8909715823b7c55d87490c861d9c1b68e751c0628420f0c1e1145e28b44a289c51d5e165c1fa8a229e7b21fc2874c2999b230546854bb3819a14d23c0c945138a3cf451141e183c21e0453841e1a1662ecc565902715063d1c484890f120e24442cb8beb11e221b45bb8bdb213228540f081cb154215cc2dd4bb385ee0ddc6148597212625d44fa8a811f222a7c1a98bb31522427c55a820121aa2b0c36c85c71686348c45e88d516ee2ccc86bc3790f1543564fa89751d79434e28485bea1a3080417b8f011eba0c7457c80d721363e9c865cb0d0fa52ece2b58bb3191216ec2db853f0a7a072c07d84d7003a11727c8c9f512ea165c2a38aab1f223cf4548851d1cca142475e8ac30db2171c34287d311e21c32849c3610eaa241c5bb8f352196424a867c0370076269c100824ca19b037463d509386c2424a865c5971daa0d843aa890716ee432679a8ec8a083028c82050c787ce3c0e370878a976715ac7818c890d8b1b145d950c588923362861cf970402278a860c1cb0af2) (ReplayFast.packedGroup 6 0x2ddc825837f0f16260c82e4005874e0bdc6a980050b1a163c415904b1306281c2cd8f3280fb0d4c03e4081874e0bdc82b407d924a237c5d283a705ee01f45b188df174a00144158080800b354c2c790830b1a1efc40f83a70eea1a1c17b884316ee3e441be90c7000a097a040c8df1aa6163c8418ba50b1a1e8445783a700fa0bdc18d852b1b2a3f2c799859d06fe00f401c8847112e154a03ec08100fa020c7df48df974a249446f4ba58ea20bdc5d24925932a278c4928b5b13cd249636d89252081237e1d382f711be3fc45b1c91f123220bc41d884316ee2d1c780837d06fe431c3c581f7033a1b6412f881f010a00e41a448dfa0be2f3a453c59909da13946428a07008e412c85f8496905b0bdc1d38bf9140a266c5428a73008e20b448f892112321f9c417886b11e22ddc6d044cf8a1a133a15cc421136625bc4f783e5114e15f42bb8a11151e0d7c15c48a793de25bc4d988a706a60ae61d382f711be247c48c882f10862ddc5a3831b1e020df41bf878b179e07dc06b819d05721f1c042879b103e3e2246fc3a705ee354c3ba858d0b1e2d8c3df8af911be3c9435289351056210c5bb837d06fe1e2c5e7819d05722b62792c2f7186e20bc7b5831b01ae3f4261bc84712563dc2453c353151e0e9c17b88a7123e20bc3c048a793de25bc7f84421874e0bdc453857d0aee15c42108bf907ca1e344958929105e225c5d788232086354c3ba908306fa0dfc34e868702e61e843fa8f2506be28147a38a0697f3027c4df89d717f2274a012c027004a30dc3e28fd3127d3bde3f6889c884326cc4b789ef14222a3c54e8a7f084224ac73a48a7874e0bdc45383e50f1a24ac494882f175e208c8218d530eea420c1be837f0d3a1a5c34381731dee0d4c7aa4ef780ee01e403d89e31dee2d6c78d4f55905e3c9617b83a7168e07dc0b990431fc9366e34b87169aeb076412448a7874e0bdc4d9896f13de0f943c6892b12522ebc4118d530eea40441bf835302e613343df88df0f7620bc1d382f7126a2d1c18d86a503ee02c43cd8f6b1fdd10ee14983a71e4a229c7c18973136e27cc7c98d7508760d7c50985730af22a0454f8a910b36166412bc00912323f1c5cb40098a3a0e9c17b8d530eea420c2c7858d0d2e1a1c3d087bb15f21fd456c90c7125624a444b87d510460df41bf825702a60664004855308de1f4221dcf831aea27cc4db8973074e0bdc6cd891f123220bc4218b771f222d1c18d837f218e2f3c54881f7033a10ec56c4d9b9f0635d44f989b712e60e9c17b8d531fe2163c2c68f911056412c7998a130b3615cc54f4d7593e626dc4b987871b360d7c50985730af22a0454f8a910b3235d448f8921111623c482290531a22415467f4d9b8f0e27cc4db8973074e0bdc7cc891f1242246441788f110862d1c18d8f0103ee366c548904b1eba284c2b98a81153e16647aa4d9b8ad6366c2cc8a9e9f330fa44f989b712e60e9c17b8d530eea420c34e8f991aea163c2cc87a1153e1fec2b981bb1502284c5fcc0dd20962fe463d4f9993e625cc54885791502284c023882c9f270d4c1f288a71f0627cc4db8973074e0bdc7c9891f123220bc7c8831b1fb62a427c9c8a71f0627cc4db8973074e0bdc6a987751fe21a742c78f9110563ccc6cac19d03420dfc6ca88469e670e9c17b8fbf1f963ccc8634f91874e0bdc4218b7706fe431c5e78fc49f0f1a5c3864f83874e0bdc1b087551212243c4838baf17d6208c4788b771aa61dd484190430632431c80d86830d3a1a1c0fb8f8706fa1e2c36d8f829f0f406c17b83a720861e1c8208ff2914f0e9c17b8ac7136625bc4f783611e8a3b2c7e48909120e2ebc5f5882316ee354c3ba901b099a1efc46f86a5114e3dc61be86590f15229e4848baf1aa60e9c3ba8beb06c2406c1f483e71f6a229a7b6c3611eba16647658909120e208c5bb87990f153d1e0cc8f629b370f9c1f489f3136e403421dc7c713e626dc4b983a70af22a0450980d120721e6c34e850d08761dd46cd8f4c9e4b0a4c1d382f721220f943c6892b125220bc5ea8baf1046354c3ba908306fa0dfc34e868706a605cc17b83a720862d1c3aa81f713e63f926bacd532106163c2c68ecc98931d5428e8c48925f208449147819fb60c6a149c2f706ee07841498a2f138a251451587810b2e24bc2be85770ae227ec50f8a21143a037428e8a231aea31f475e8a25145211242e38ee58a6a3b7e5c787fc925f165c1bb892f0b2e25144e282f71d7a28a436c83e50f1624ac41d8ee506920d5476f4ee58b2e04147728a211deb1d2c2b24ee58b2e043c76fc9fb1dab072c2dd47819456286c4a289c51d7a28a4685892b112e1e042be85770ae227ec50f8ae314411e064a289c51d7a28a4685892b10760bdc1bb83e50f0228843a5876906a20d240828be714451e064a289c51d7a28a4685892b10761e041a483510ed21d245138edf0a3a287c68c8a228f0325144e28ebd1452043c4fd836d0ed21d2451387811dbe1e7628e8a1e85270784149879d14e2165c1bb8a651aeb1dec3bf8dd5054e0f540c281890b0e16f44b8c4f305e124be2dd877b0efe06243f4c2a707a91e763ce8ac90fd224bc55b820112e22a843a582f718661da450a835107ca35d4823831c9aeb033406e8dc31525322e216845c92e316642cd87e9125e2adc4bb89f71376)))) (q (q (q (ReplayFast.packedGroup 6 0x1a43a28033006218543218955116e22c4023846f021e335477b8128a16311bc02380dd0a3a20c4415883310da30ec5ed8497195631ec84dc5092133165c833c1b90b7926464c8831a9fa73f4c18e4145a1320512771c6471f7225920a2c57d001e00bc0168149028a07040914c0fa0a600bc0168c0f128215f4833836b174937262bb8dc8981f426c00780110026414c47e806912ba1d0c179874500da00c44c487670ed20e842bb895912aa3b8c443891921622594607904ca163147449d893300260044011800f089242c44b486451162008434b88610b92172c85985fd03fe14d468880db01a616345774ee3821e0c1c4a682f315ce3b8a859c51d021e24ec4998023117a23145738c3b171e0d246bb8c7119aa14d46d080d30f2d42c62e2846f215b1ff4850c7ff19a901a600780110026414c3a1806b00d20d448508949060e26241ed8bed0afa22e41ac8944a1430d44017802d06aa25042be814903962542687c51d01ba343c638509f840222c284dc36912a142661b689509b5b11241008daca12f089445850938c4a04347885091835a162a846c69700413ee60098011001e191445b88b11f722552833c06b00d20c1c1b583db1311417e225905d88862bba82dc6830d2e185c4b25047a08e1dfa82cc5851135415e2e68d80a0ab13f42c450538efe2544823c011001e0f2c1dd8310a08715b46e44ff38ad614fa635c20318d53fc635a86b300e93f9611285cf0696044c3cd4fdb81ee0cca7eac07100de1b427e8c5531afe18927e5c46f008e1894613cc27092d3f26238847315b50f461e883d300e93f1e420873e9f8b34643bf8fc18ef60f0c1e284db00e93efe0af85889f7b40cc29f4fb5923e1dd27d2c51d01ba223c29a4f9f9196188a7ccc349160f2c1c41c4f938e860e641cf829907bd3e461cc8299073d3e263868b6f0ea93e0e15a81d904b93dc65e5839d059a38da7aac5c7219635ba6f1c50f1bc622027a3c4c51fdd3cde460882f1cbf17dc5ffc73b0631247629f901f123a1622576c77b0efe0a9c464807509b216dc2e08407035306a40e648c9831614fa430d0cb0be921660fd8aec90a3178479b47af875a1a8c3ba448b8b960be442242378d2e171436d82370f16232424586211b6e1ebc4658d25005613245f18baf11de2d043ba90410e1e05fc14687bf1052214416f8c4307ca0ec2245c6db046e1e2c3c485c50d2e00f424584ed1cbe23bc47688c11a4a2ebc5a085f5181a2ffc3b9841b10b2218423a85491e8d216626481d110b21e5c22685211e8f0cfc3ea4f33807a3cca72fc6db046e1e24276848b007a1e2c46481a30b8a1a5c820870d0f8621fc72f85f5161a24843b984c50a1d397e27684c30a1d08de36d85c50d2e24ac494892d118234945d788f1168217d46068bff046e1dcc3ba90410e1e0a3426482af02fe386a245c6db0b8a1a5c2458789125624b446088f11cbe17d2245c46f08ca1b6c2cb848b2082276c47788c117aa36244eb875313e63d163a5856d0ac1122e2cb846f0db61a5c7a2870d09161424606895b161a243c3a989730ae216da7a2c03d0db6171434b88ef11da23ac4608baf16ee2d042fa8c0d0ee61dd43c5828d088e05fc4648f3395f23682245c03d0db6171434b870d0e1e143424585f5117a2c345bb89210f161dcc3ba88c91b4205fc1448af891931b6c34b82bb05622ffc464870e9e4b2b9c47c8349068e173c083810b16312e2618d8b890a653c061b387cc9d5b06ac08e4e8d8bc617944794da189da36560d18ad89aef0d2415d834a88cf148c23385529ad7034417d831a95ef173457b4c778c16183426e4c4b8e8a3a325fcc017003201025d2c1cb02912d8e1b08f44963f1bc431b493d8a2e31da492c5670a02146a46fc4591abd20b6051809d1fa9108628c85c0852702fc07d408185d61cca004c2f705260e9c00289c31286261c51583e5084202044168753145a2c7c2be85710f1a431c3c58bcf13f6288450e859b0db203740428009103e247c48c882f10860c7c140837c905b0e9c17b8909120e2f545d78b771aa6420c3c6858d0b1e2be446f40819286270c50f85790aee27ec5168cb501022422210c98713860e9c17b8421124a28b458f878d218e1e2c5e786d50db21b6c5148a27105a247c48c882f10860df41bf819d12792c7e293894313860e9c17b892b125220bc5d788231aa61dd4841837d06fe16342c786830d2e1a1c1298a230f421efc512905b14512496210898713860e9c17b843b124a247c48c882f10862ddc1be837f218e1e2c5e7819d0db224f656c87f110320a0418f8fc11f7924964c3894313860e9c17b8d53210616342c78af918c6237e423892b06fe431c5e7819d15b1229e06e8cb5163e0c6a21dcead0f1910864c3894313860e9c17b8421145a10ec0408929218e1e2c5e786d50db21b6c5148a270e9220b448f8919105e210c1be837f033a021440f828118962d1a140c1d30502097a416c7490bc20e9c3ba86830d2e2894321893c8877250c4e183a720b110864a189c3010231a215cc6df08d635aa12bc31f1f7a0e0a03ec1d7040d009628e8d770aa1001614982f708761d4421082b907ca01f42be85770ae2001449f835f0049001617b83a717f200141af8983140a281c50188a70b36095a002c2f7074e2fe441688a7000a247c48c882f1086) (ReplayFast.packedGroup 6 0xbc016835106aa0d5c4a0897521d315f45d243fb866a0fec19b441d883a1272873c8410695439620085baa1c71e8442783b0a1c312142b450d382ca16126d8c04b005e00c46d850c991f2241a829c3a112352efe112835b177e1d52823c04b005e00c47c6c3cb066d39ce025835106ae39cc4a44db186d20cd2572c8f915c926261da8396928b1b5c2e68d2c914f0b24177478f86c6229a025d053009501b636f85990f1d01ae26184c51a2101a60bf817b19fd012e0078013002223f44c488a1060e22ec03488fb06ae36c44ac804b004243244838b7712122ebc7c6893b1266008c3b9877502fe16341d68af900d601b42cb87890f1a1b8436f83ed15b101b6007801300222624450806911f6012c7c6830711760d5c8648909175e23fc6d889590ee6226c49d8775075a008c0bf858d15f2241c5bb85850b0605944a281cb0962411a035c0130022003c03488fb009623f44c488a1060e22ec1ab90c912120bcc3a2806b006601b401886cf0c2e4382823c955002600440078021127624cc036809905e20aac2dc857312ba14746ec8ad90573166415c4945801e004c008898911420c1c45d806911f60d5c6d889591f1a43244848baf0ee624ec3ba83ad004605fc2c68af90ff224445ed88b901ba25140948193025925164aa8047128926268238f8d06a2434c4848baf0eea0e841d38988a1bf0e9c48d505b992e1dd2823c0130022003c8648909175e3e343b98db112b216343ba817f120e2b9c5bb882300960084179893b1266008c1f290111cea431c5e7834915f2068456c4f8d80260044007804b00421d14019803120b526264c4894891c70fac71a878a8bdb09cc33d452d979e1e7a025c95100961c240098011001e1d1401980311b62256482388fd21be185c4a2896500260044007806911f60d443ab890715ce2ddc4848beb170a2f8c17990e10caa14b447c8f8d0bda238c48d45ed8b1e16342e585c906a20bcc49d893300461dc435185ef0bda1edc18c853515e62524069836712813e365d790d90ee514b60098011001e01a447d8757120e2b9c4848beb175e2e145f182f3127624cc01190e50ee61ddc35186a121c617cc296831d12920c1c4a683ab07ca3e3410e8ea6a1c71ce449d8933004614e42fc817b21c5439639c893b1266008c2c6858f0a5217d42fc86a321c707e467850e192ca2ebc5f180130022003c4b6868d0b8e1dcc73c85291089437e0098011001e01a447d83510eae241c5bb890f119e242438482f30e8a24ec4998033004600c486f89650c2a1aa4320896d116222dc66185cd0dc61884111821f108a1e2c3c48fa31b41437e0098011001e01a447d88fd06a21a0c48d875712122ebc3b9890715ce2ddc5f58be300d601b42f586d10caa22c4471c17f0b1a0bcc49d802321ba2524183894d075239d41f28adf15f213c47538e3511c6089437750dd9e82080486dc52f063943665c288450bda14c2864c0130022003c034875711f5012e0098011001e00cc017804b0a8624026e6cdb1120105160e584148097004c008800f00d223ec0a288bb06ae00440078013028a22ec869890917d62ebc1798745006600c4458804b07420c6410089650c2e1a0c35d877511f9012e008800f0026051445d895121a624244878bb91b9a22c4025891117b6105c0dc90c91172037463d88e4a1932544008800f0026051445d90d31212243c5dc8dcd11624354025cbeb175e2e145f180130022003c1798745127624cc019802300620b64393861712ca080418c831d04a20e8406e80d701be3cb43be88fd0f5e211424585c91f4e2bcc3d987b7009616347ca4dcd8022003c009814511762544869890917d60bcc3a2802f005a37344b288b104020c6418e83a101ba25040e58411029204fc8648573024543560e58416a1a7004c008800f00d21d4c47d50d1840233ba865c1b5035e0e6a864c02f005a070482cc1b1027d31a63c68bcf0f3105160a290c900260044007806911f626241d08307129a31a40098011001e208c82c8de0a1930c1c4a680130022003c4c483a105e624ec011859712a20f2c47e8e75125624a444b8baf104640443bb87751bc205cc2668db10f6e25643f7889b0332167c7b1895c828b0c1c1f2894c80d305144a480690e86004c008800f216623fa82cc14b20b142ce2b88beca13f18d4821c63b0df208ba6aec5c5044a3a9c41c883d17c62ee443688cf0bea093c24c86230d060b642848d5ca04f17242e58af29f7308047b7414592a2004c008800f028a411c47e4f6f88922d0c18e8739204d3a1644785389b932f3418d41458026004400788e500d2410c4ac8e8512ca11246e4854705e6004c008800f028a23fc7b780dd1162427c10087711e5217f20a2c069208625647428965089237240a282f3002600440078fb900421a5c45882011b7736ec7a04e85a1660514321895100d21d0c0098c331d0a15942b080c7012a1212742c7430026003c74285a7090a031c2b350bf8db637a2859c57100d1427e2248539112220d418e8ef7840225126e4cdc906a21d0c3b44dc980d2004c008800f0aea0d5445c4c0f8e7214d20a2cbad00d30bcc0098011001e25740348dc912b2147460788bb028a22e406e8ef712ca25542248535112220d484f831c9def00440078013181e22ec6e48959028a22e406e895d0a3a)) (q (ReplayFast.packedGroup 6 0x88c15e8622832f04342a88197024d425e2a89099024d42060ff81f915dd414e0fd82f90639411e0878126a02714747e7c0dd171930266048b469f73178437e85ec9f3f011c7a6895509293e6638d85bc971b11245c68e189edf11bc7b6c44920452d860238b609deb166460b4e73846e008270cc2011f721cec5a14dcd8dc61e2a607c43f0b9217e25d2c5170e592d86234849492eb14742a9496d8b06141433c4195832a065c3c64969838616e24b2c5db20252566180852110892556271851092a3414c19b470b8e16126249dc449181e32da447c047107a20fc4368bdb0ffe3d34095909b1ec5201e1e08336801f003c4a847c981ae1f222cac803040d14b62768620891b201c11541e185aa0fda025c1fd1f9d00ce2cc846b0a9d00c63d088a50b2900be296878c8047037428e8fa5063620ac4198c3b17b61232009c0dd111e32e2008cce70be9003e008800f0026008c4ba89590022003c009803103c2008c4ba8c2111760bd40178965009622e41aa80dd12aa24ec2cb80330c8622c445b8047044a2574082810f120615c477a495d825233a41a540338a4e00cc0098011001e00c463f8b37175a22dc2e185db12ba25b428e88b10dc634b24a4c2251f3d24ee4aa8033002600440078031116224ec63f8bad116e25744a0c22508de389249dc0130022003c458804706aa0bd43238643004222dc36d82250f1224ac3f3880f105e20ec63d824f06360d1c499c1b905b232ba025c023009625d2017c011001e004c01881e1004625d461088bb05ea00bc463883511620d4c100831d01ba24ca017c02312ea00bc499c941009715f45d2402f8022003c009803103c2008c4ba8c2111760bd41aa80dd11623ee4472402383c2012c0178031004625241da8336805b1b64599402383c2004c008800f116200b44b28e21004623f20a8c6e70f85008e1ab82f5127624cc01980130022008c00780310eaa24244878907175e23c45bb8ae71dee05444b48c7f0bb2190430b895500421a0c68a87730eea0ebc5b086df1c6a2b6457c858d1b9905461ab8755120e2b9c5bb890f119e24245d782f5127600cc00980110046003c0188225068e330c1f588f30bb6185c34186a90ee61dd401083af075a1b6c7c487890c4e1314799402d86ee004c008800f005a23f41dd815110fe212c0078011002623f4100835705ea1d54484890f120e2f8c5f588f117722ddc18e831902f60ecc02f8289052209447a08c6b11e6004c008800f1cc6008438b8247091e143a0a8c00f0022004c100835705ea24cc011875512122fac18e815121a2172c2e48af301ae37320a8c00f0022004c67a88fc805b08041ab82f506ee24ec01187551212243c483891317c62ebc5f58bb916ee2b9c3d7831d06320ebc6d88af90f6e1eec41387ef10b63bdc01680dd01a20544739873921a217e434b841f089a3a6c70c82e09def0fb41a481a10f1936c63508f41013313243b9402d840200b41ab875512122ebc17a8beb0ee60c745f180991e5a436204ccdb1128100b64a0835704020bd43aa890917d60c641d783a1063a2ebc3d7890715ce2f8c025893b126600bc01680130022008c007877121a243747a085c70b96172448084c911e62bcc57c80af069235dc1f08ad9072e0e6426f8273039615e404c81ab028139ce17a89330046211424585c915e6041c06887c89b9335dc56c4d15875a42025e6c3ed02160d225b0c93b1266008c3c4878b0e1a068c1f5850b0a1a2bea4b0c757129b34542a9479987661e8442741e1929a1e644b081e11282004c008800f11f623f482388bb06ae36c45b081cb0022003c009904711760d5c1f282fd005e00b41a48105028215cc458895d0eb224244838beb16ee0f9449d89331cea2f347b64db1801e004c00889010af242da0f0c0130022003c6e6800f0022004c47e88fb06ba411c45d83e505fa00c406e8b61068e07846d889650d763d2c84b88b683c3004c008800f03c222ea6d8cef717212586007801100261e6447e8011001e004c82388bb129a0f9417e90eb1b6225846e485710afa257445c810f01ba1dfc1a483a1160d3726008800f0026411c45d8db121d62e9445c80dd1ce623e44158dc89ce736c4008800f0026411c45d8ba51172037473988f31dfa2594458895504020c745c18f6e9ce7171c2e6896516b625a25d2c36d174925866d880130022003c28e8903113615c42cf89609b63004c008800f12b324042bb90b68f3325343cc894912b236c44ba49598f32252473983e505fa24ec49987571212241c5ea8baf10462ddc573878b1cea2f3c1a483471c6a0684042881f12b13b8e2c6877292b30bf41f29011009600bc0098011001e00c419b83a111621dd41be821d186e097a3ccc0130022003c875895911f60e9c1f282fd127624cc011891b0eae24244838baf17d6208c5bb8d5320221e2c73a8bcf203613343cc8fee92b343ac1d383e505fa004c008800f1dc615c42bb857d12ba256445c810f01ba3e62771d0eb06260f9417e80130022003c87688b1000a004c008800f06da22e487582fd1dc6004c008800f116243ac18982fd00662eb43b2895d0e82043c784834912ca20e45f589349dc70e9c019802f002600440078ee2a1db0e9c019802f00260044007876d00123b8e7718541120100261898008974b00bc0168ba4a1d7) (ReplayFast.packedGroup 6 0x17a42f3887d01d6270403189f50116022404380f11ffe0d8c3a9890917d603042c4866d1c2a1e0c17b8d1f139917fe654892b00ca27e42ff866f13e2019c04585db0bba12dc4f68cb31a1519be05580a90d761cda2ffc5ff00ca332220dc1670739019633780a7015601942dc41e38d1a17da032c66f0112021c045806700ca176c2ee84b722550196337806313ea0224043808b13ca333c2f085e90bce21f43a980ad12122ebc5f581e306a201947ff841b13b2356435289dd1afa270406e89e11622273417b83a7063535f63a0811921c135662c686a10ee51a9603189f50ea624245c28beb175e1ebc6ac80df0a3a25f404d89390d4a21646be46a581be2f8c2e1897d013624e42fa85f90d2e1a926acc51d12fa026c49c905319fe14d42c7858d20b919ce09d81028837022c0448087199e17a420d85e710fa19bc6ac441b80ce44fa032cccf0bce17a443e89e500c627d43a9890908362ebc3378745015602a4044808700ca022c10a8337074227842c1866d0ce61dd4399869713e135f603189f50ea624245f185c31af9078e4f2806313ea1d4c4848be30bce17a443e87450b86078c20d833503e617e421c854313b235f65a189d4883719bc04480870116030489641e393ca018c4fa85e113d21d4c48788cf177224245f58be31226179c2f4887d015a19542e18089010e022c7ff8d7d0d421a8c4e28361126a08042fc909904c2078c20d8cf283c724e404d87bb12fa078c10f879a84c32fac5d783af1c720c820f1c97d013624e43dd87b70f36205c17c826103c535f603189f50bc227a43a9890917c6310c4e24d5993c2150c0608584999f279403189f50b8635f2337c06313ea170c6678d5913ca19bc2f08d7d93da0cac3468cf68cdf018c4fa8d5913ca165c05580a913d208dc3a989f11212241c5f18baf16ee1e243c68c170daa1b8c4f6873307c21d142e1897d013624e4341866f0ee61dd42fa85f7074205fc14684c9072e3b344e64d5980c627d42cb8d7d1a79333e66789f113aa165c2e180ab01523564484890717c62ddc3c486d51b1e14f44ec8d7d13ca32dc34187329afb17642ed8d7c9b1f02ac0548067227e180430287309ab3018c689c75313e9333e03189f50b2e31946c74cc78b3e2782654c06318c627d264fc697193d018e03189d496931a1c654406380c627942ec89e90bb627b45a489f10dae42d42e18577198e27625a4c06313ca176c2ec80ab0152022404586470e0e1cd2031d0b50aee27644ea806313e2271485a8449169227a42e180ab0152333c39986830bea231443785710afa27747b789c0999f42d45a489e90b861b54663c0ab014e15c42de89dd0b2e301e28e8ef080c72d2403189f9046e27a2031c063117e27225a4cb4913ba42d42f08d12969315c485a48bf96922742031d0b50b86018c60385e1117d301e4f6832b1ab122fe4f480630bd642d403389d5227e22fc3bd89f91b12333a45fc313216a170c044808701161a0c33685f5089227642bd8543203e3f12031c9d5216a22fc03390b50bd6018c66389d9089223145c780dd0a6a14746034cc7a27e150a031c8c5171e42d42bb80630626275406689d9020611242ba8cc70a69363e6c78788a28b059c2c451439a4a1eaa8a0c449193d44fe218845ca27b2f8c44a513b886243ea89cc2fd1f7544de422913590722c2a899ce0d045d405617c9014a2632ddc5e242c187d61b8416d822105813ae656c897d1272044c1a08eb898bb10e462e87728c7b1d0431e512f828e052405f8122a25b16144f0512b8b062782894c5f90e760c72893c6850cbd41b6568906ca24b365c52b5123803a03f2890c2750cfd446619a83310316446288fc307066244761de83bf00e9446e18485df066a0cc430986150316136c88cc2a700e9445e139839705aa19ea849c39d0b0219fa781c2b11e05422e3b987770d3a0eac3db48e1968a30ec470854f0aaa1bac39c85230a4a424a470cb451876422a352c28f062e01843db884511c217bc0eb86a50ba62bca88ac5df0c2d444e2b6853ca2231dfc3bd83c517c1443e35b83d30efd44362a1860f066d34163508d04a1671d2c85948dd90422372885c02b005217f2884c95905fe1e6a883c06111c21a92882c5ef17fd440e3aa8b2119b131661f28adf068e1b5462c5055a0aa1612880c9c1002e006400a88b8a1ff062c07d50fda1fa0d1c1a48225021e283287eca9920ea293a7e2c58913c1003e0078fc49f83003c7e043d1801e0f425fcc00f17f11b1600786c49fe3003c7f84aed801e2bb21fac00f07e93d660078f589d33003c74c4e93801e3a4a751c00f1d45023e007808e9d23003c748408d801e0232020c00f0081024600780908087003c0214e8b801e3a2a022c00f008926160078984886b003c21a46cb801e1b2a6f2c00f1bc938ee0078e3a9b9f003c6e74be1801e2f8263ec00f18f90f3600783cc8d87003c3614b39801e2ce2580c00f160101d6007807495fb003c57e46b7801e1ada57fc00f15fd43ee26d845ca1f311742a150f789a612d287ac18502d143ce6328adea1e30a5c13b50dd801e4372877c5e11c9543b60c3841297370d5c17a8b9a9b2b13946ca50eb90f6127286ec6d50db6261445b50d98e9a18fa75ec00f1d792166225844310b138563c18e150a8542de0e685bca137154c2768550a133))) (q (q (ReplayFast.packedGroup 6 0x108e35e88de801b108c0064e8f8a0a3a3a65dc5cd197536560518d949b4300f46d04e958bca3a52890c5e922413f5e1428fd69daf177476b4f9d85963e72054c4fb01511816302913aa1e3079c8784ead818a3ab2746c5e11d1945260318017002a006445b514780c6005c00a801911fd44fe03180150032005c4c24bf780c62fda7acc0171eb144b63f68890a25717345df50b587ca3a9a82ec01b041e373a7e5c30d0e8d3f1611285cd1f953ede1ab831a9f4b034418e4ef19b72160a75cce2d0e19397e0f2863a9ca724341cb4e39803603ea5ddc047177634ba70ac7390a65380e00e81689b33191c5a64d9195f236524c8c3a71321363e06e8355063535f61aa8d2e9ab3115c2a14bd987c22f6268fc3a70ee9347614682890491344e0f6822e9a1b0a34683c2891d3527e64fc822e99fb079411749f593ea120a67dd0e711a5333e32187490ed5332628e8da2998f3e04659c243093132be0f38214995b07cc29c8ca9819a0ce25e3c2750cf52e765f18beb1cbd27e60f6874693eb007c11749f185ea0d2a4f4c10b025527762e581d10bed2766376878b057624e24eacc970eed274648485c517c617d24e6cb9d0695272617a8e52938b3afc5f680fa9383007407d49a18a3a23e24bec215066124e62e286228bff1a342e38ce50bee0e840f98330899f079410a40ab8d361eda054c4330909029e355877a813715e46a2408988ae2682043c7050cf5018e04389d900c627e405580a9014e42d42de85770b2e27d404489f113a21d4c4848907175e2ddc3c4878d0daa0f84399841301171a0c6f7408993a2018c4fc80ab014e16f404389d9216a15ac4ee857713ea165c2bc89c10ea6241c5bb878d07c224445ed8909175e02a404d893919521054209835107421dd434e869f1fde05f40bc9046810f25f426780ab014e0224043808b0a3a17fa4bec4cf216a15f44fa875312122e1426790b50afa27d42b989dd00c627e44e889d50ea6241c3d38b7712122ebc5e38cad0b1e27a44f88caf12f915463c6819f0aa125f63a989070f4e2ddc4878bb911e224245d7897d013624e46ec88bf15b22be468a869f210627243ba89cd07420a2414683070e2e0ccc4e280cd0a6a123c1ad8250995f25f404d8089010e24e404583671ffe376445f8d1515f527a603189f913a2133c85a857d13ea27543a9890718762ddc2b989dd0a4e02ac05480a71cca165c3c68cab07c227a420984151b320e841a8891a995b133c85a857d13ea15cc4ee89d100c627e465685990b3632bc4f88753015602a40538909120e2ebc5bb87730eee1a0c1d0873308261b546c14caf899e15f44fa857313ba2f1c03189f912fa026c49c87531212241c5d78b770ee61ddc14880690f6e22fc3e14cada16a133c2be89f513a2018c4fc8753195302a40538909120e2ebc5bb8777195e1e325e3c06313f216345e38773123e222c26780ab014e0224043808b195217fe4ee85730bfd32a603189f90a3a31744ea4bc780c627e42c684cf099642d42be857313ea2f1c4ee4c998b1e1dda62ec58d088a14c25e3c51d18a52e1e4658cf293cb190c3b344cf899e14744e080ab0152029c5c389f10b7a165c5e387890daa1cd44f28cfb1a25279626789c112fa026c49c86470c8a27544f289c513d23dbc470c46f11c2219a5e3c4cf0156029c2de85970a3a380c4e04b87899e2e1c29390b50a8e15fa5c3c06313f2133c28e89c1015602a405385bd13aa165c6b689e90e9227445c383690ece105c20a864307420f844f2878d0d2e38025c3c51d0152029c044808701163ffc0878c7105ea0d5444e802310820e846c88b0a93db143c38b48bf8dc23942451c0dd06410436086859b0aa121f634f877505121c3a43bc4f11f6d1e9e61d8b77178d1a9610783368cdf1a5c64c4593925624a44458baf18ba14c2267c9dd0156029c656432b81fa0cda052c4e509e21c32033c4b30b05018e05580a7216a16f42cb877b00c627d4033835106ba27042b9857913ba27544ec87530d06029c0528909120e2f8c5c28b7718763d8c082813f019a24ec68689e480cf02ac05385bd0112021c04584cf0656019a267c06313ea1dec05580a70b7a165c35d86b113e227b4250cb651a150cae3bf8cfd00c627d44f280ab014e16f43bf83a10ef61a0c2cb90b516be19bc4ec8579138227543ac8909121e24445f18beb17b6397c6b58c3b20922ddc341876f12fa026c49c832b03f6080c32a86ab0f2e1e6c4f8887722621284267831b0e7a1e240cb86e115b1133e45189d9013624e406680d90a861eec2c98439099d19be03189f50eae02ac05385bd0b2e42d43bd868312122f8c4ea84490bfa19bc19586ab13e119be28e8c3b0aa22ddc4be809b0f121e3437086df033e3ae2031d0b50aee27642b889dd0a3a15f44e089d50ef61a0c05580a70b7a165c3bf806313ca112433785f5138a0e84044808701161cec45f8fff06be3e92337c51d1a0d0c8e5bb8d0880c727544ee80630112022c5c386b113e21c0c4f686d90cde3bcc4f48ed90e92120c3b3842d0e8e18541918d1c8cdf190c77989e88bff331c2dc4067998e2772032c335017e373a031c5ff13ca018c4fa806713b201944fc85c30ea624245f189d519ce32da336c753164217e2033c0670bfe44fc04380890116278403289f90bfe150c4f2853d0f4e) (ReplayFast.packedGroup 6 0x2b2a7edc3671fb5497e74e8bc89fbb3f74561525d95621b8c557525b8ea62af292cc0972499495e3c6892b11822f543a98ac318d62ad2925c30d012e492c82a839324a648ec2ef860d2499495611291c897df2adc4dd89f7157e28bc52382f517dd494e2f28b2ea0af2a7455d8ac1249e1b8c82b525195764724560524f957611bc53f4dbf9b7e2ac42e68aaea49b08cc0f8524b861a48ec2ef860d20aa0e4c3a381f10c66194291dc01f247649262d08582a48f007c22f52458e9e1d1a921c5c70cd94906319874698532b245628c29156d48fe1ec8582a47b0bd4575523b8946117291cc4d708b5437686e86db0db23a3445b5237811e02340488fe30e121c0c36a8753120e2ddc3c485970b0612ac8b752358e9a159a919c70f0e1a1dd43b9850d02fe48c61448feea45f094c43c88530122023c71b827911e609f403982990db212dc3c185832296165c343878912522ebc46b86630eea1dcc0bf84bf1fdd3cee0af818b07393c9679288f907d63cea916cb19068d48ae136827304ea1d343a08071095648ac91486790d661adc2c4816502ce00648a4914b1ce739cc459522b84da16a48e7522980ea12ac7485227860e19ec3568e3b230744748c1522585a20fda091c1ab018a048a911c5c710c14886237851d092221bc3fe521f80e201cc1ee521d809e0522904d2091271486e187839ea433235c465521789ae1702403c307100d485682a8db90b11484e82a85891b72150a908c73305860a54176520f8e823a4471d906ca41b344454a520b80ea47448e9520996e21d62903c30511f148163a3830906160112901c5d9045e18fa900c11b17f147fe31f86390bb2194a497c3a71a3e24bc1bf51fd874e38aa8fdc47f008947e67ac863aa3ef11fc31f51f585e217028f9c2c70e6547c637e86fb17f147be39a872d05420bb28f6c8030f7547ae00c8015002e240a8f4d1b1227e18ac2b4404d8f6201324aac49512aa12628f3c07508b214f28f2c071030e478e17885b8a3c3373c07e806f04292f761b280470eb62f740944b9f86ca011c5cf51df853a0bba8eec4f50905476e2bc853ea3b3083c19a51d78422018c30b518d8b4646328eac51d1b6505463748150a17701ac85d4ef38dc63bca4a6c51d129a1d4a8e9c0f3066547461e483c700e9473e2c2858302be12ac03a4d6590761f542e78d64a39b0d7450041a98b8206a42db51cb870a0e04181830507560ea457751c98dc635ec66151c78efe1dec36083d09dbb18dc76e863a86f724ac49488d70faa0dec33051c584e2005a8e1c4830c7d47061dc83b700e946fe3c191bd878a0f0c03a437186620dc419b51bb8f162f3c47351b984d20e5a8dbc6f30dea005288cd1190bce17a445851198cf219fc16786f31fcd018e0319118a23f018c88f511180c6444288dc0632235003e031800e9f83018c7e043d180c60f42362c0630d893b260318ec89fe3018c7f850b980c642e2576c06315d90fd603183f49a33018c68c4e9980c63a62749c0631d253a8e0318ea29d23018c748401780c6005a00ac0630029006603180188d97018c3654de580c6379271dc0631c7536d60318db497c3018c5f04c7d80c631f21e6c06307991b0e03186c2967b018c59e4b3980c62ce2595c063165501d6031807495fb018c57e46b780c61ada57fc06315fd46d614890e2a367147c2908b18a363018c73e80150032005c0228638829b1eec0a687c683c7171c0f151af8bba177c47d51ad854a0cda7f1c06300323f8a8d5c4db0a8546a65a28ae719e61cec1a5511d80c644728d3c2a7054a0ce28d2c0f306ce26e28d1c0630d6e19ea7f3c06300323f9a8d0c4ff0b05467e2b2919d817e0472720c1b51c8142661f28a71184229726decdbd16d52fbe1a982250b8a08042fc88bd118e2d1457387ad106a24e43128347069642641248319063a13bc0cf828902f61f0c5f7519b85a608ba8ccc67f0cf20b3c13b519780c6005c00a80191141465633c867d0bd2464e1668276a21f018c887877a9d7b018c75e519188de39a46bf8554a31f13ec21984b4895f007c2578278a31b018c255807502b216128c5c30f061a22ea8a9c1ab22a546263438a40a2fb06d48be51878c8218da8c2c4490921460e0af839ca30309b433d517f8dc629028bec1ad0b0945ee0e585bea2f344241a38349108a02bc0ee8af2a2ef171c56951758d061424396517392522b7a6b4c3e505fa35a28b8c3e505fa0d3a8b7c2f10b6d45b60e185baa2d708dc521516980c616cc0e48e3b0e65459e2b88560a2cb11246db4d439a8636aa8b1c2a3072d077e0ef825ea2c3166c3c6819f0aad39ee2e38e7aa2bf12c42598482a2bb11248adc46f1b6d456617e8a30a2af294c1008a18a2ab296434b8a52a2a703140b44d89948628dc51f8d8914692fe6031801517f145462e285f4a29f062c1ef514d86da104284bc2f50a3a043c06e8355161620fc5ed87ff212d2c1e5838b0aa297018c00b8019002a23f28a0c6830cf226d27acc2d31cfb018c7ac4c5985fa3162687c2f51a1d31ae32a8e7c8e031a4463544358e8210d231ec063030601d231cc63d0c711bfe37f80970e01378e0518de2a2131cec884513b8b8a4502840c0292101216601488589f9300f47e44f1180763c42893c36121a1343e1aa8d0e811310c40444f1b92ce3c6a46fc5c7224d)) (q (ReplayFast.packedGroup 6 0x115496d4ef1802a13f48a2443b9202240c47988e51de622da1fdc77b25860fec95a89b107f6116422b83f32586183449783e108760fe40478d371de2165c5bc878d12522ebc3a98fc594b62b0c5658ac723fa291221dc9b107f6116422b83f32586183449783e10c820fe416a82c7011e3bc42cb8d370b3e4ac4399853f0a1203ac21d8fc49a6f47441858d369de34b0c77883f8a5a729f45148ab915364b4c50752719b9a295417b83a7186e347a1fdc3f3258626c43068601125e0fe404b8db924e2191c32192d50e861d2c2c4927f07f64a6a96ac0c925aa167c94d52d58b2e4b0c1fc80971b720f8421c836925e20e848e88455011e0c2c1fd80cd01d2167c96492990f1a24ac494888b175e14d43ba92790a3a4b52975cac5157e365c517529ba5d64a6c51c52eb85ea002452b927314aa28644a28a58a537290c5188a41146e285c94d8a3ea4e34b0c1fc80971b720fcc4d8860d07c24bac3a185830b12165c93f83fb24e22de497652ef8b3e1d3a976ceab25c94bae96183f905a20b5404b89b1125e0f84976859725de167c97552718b2e19042cf843b24e13bce28e8ef29f8b2b0c5408abd145a2a7c7e28a12a5e30ce493f8588a5df180431f842d0ab2120c2af8be6a5db1804064512594aa449450c52eb98ce4b42974c703227d4b9e8a98586a5cb296c0048a44a5c7160c970c4d3085e116a96fd1d1066d4b7652d8a4505ee0dfa96dc2a900e94b6652e8009148d4b5e527800914714b563438a9aa5a711bc81152d195862a0454f8abd1b9a11bc967cd2719754b3602b893ea597295c3438a58a5932a345428a73151628148c88a8ea58f49cc5278c7113fd4b165358a6314be29a47348a6ca58702546dc9090a56f49c49318754a4e32a4452d8ac3153e2af452282f70a3a3ade2e68eb71b99498e4838cd796ee31325aecb5d129531365358dcd14d103263a385850b06032495e49b1925e0f8421c8cd722fa4adc90a8167070e057c3c192bd0b06165c4d883ef24c616842bb8019229614fc4e288f311661d246359149117a1b8c62652638b2e498a4d8ccd7256e24bc90a8167257a160c2cb83870f06057c1c9917d07c210e41fb81e1244a0b1c047842d08a610c403a82a90b3e26c47d981f324e14b0637187909363194c2cb92b103e626c410b52bf8ada3a2a931c43924c54af66dc842f01214ade66b917d256e4ad43295157a2ae28c25f2cbe51e994aee4608d250bea49a2959d2b30b0d45fe8bf8a3ea56f335c8be83f905aa3bc416392b6a4c71e3449588c117aa498a95ac57725694ae652c899114854ade95892b5a42a4ace93f853ea56316bc39952afa4fe4852778c0971de14ab62168482a5572b143718abea55329e45588aaf152e464450552a7a0de160a952c5a1003148fe00a802099af335c1ec9091247e168494fc01908bd49861128af699af4a7c1ec892f07c20b5416882c70b12160c0b38cd7011d45065668a6e99af10c494091410872165c3998cd71f66193266bccd70f1a24ac5ea875320512f0e5e1878d12562f543aa9260a53f4a7c1ec909107f14a8e23791d4a54343d43c14cd78f1a24ac4608bd50ea62ad45618cd7158d4a7e04983d9131b26342c4527f818249fa94ec8210e7d4a6e17e851d12894a5e0628ead24fe0522949cab7158a335c5645291936a1dd2947c237158d263622f8463003a2632940c4d708c5497e26b8732a47701c403983daa28310b422f492fa47645f400b892f24be4a448a0525f8bbe18349475141925e48ec8be8017061a0b1c16a914124a6007c923864ca4af082c15452478e66135c22e5141925e48541c38783247636e42c1917d002e0fbc1f0914114e210e42cb9256a28324bc91d917d002e17949479215070e1e0c6dc85830b2e0fbc16382d5003e0f8421c845d09ae1ccc0f98c290f1a450449588c10bfa299a4d8c53f01ee26c492f8aca936326c45bc91cc93632ad4561878d182a078a497d23b248e45f400b82c7059a0b545fb801f07c24a042ef860d0cf607c49498db905e61d0c18492150b0626c40a581850302165c3c185591d2a4a5c323857b0ec615b420b892f25332a0c5628abf15422b248c88a14925f28cc4a08a6b0d0e24bc5244941957628ac53f8a1112822a7294bcbf7002e0b342ef81f10e860b5400f85591d2a19ec16383e10b2e167c2bc85af0e66319c5638abd15022b0c54f8a132323043c8c845598ab2120a94ac1c900e94a4e00d853f24fe4852945c9b525162ada940d281252317a494252818126007c00d921502d201c422e5247a476007c94092470bbe1834947801702ca06d42c38db90956116a947c30d05a24a3613781f0a5172b143428ac8a39b47343aa52899b9a4a1e6938d96a50b0b54166867a97872f0c45e528385fa2182940c01f08b601c426989b1936242460da90909363006c4d8527f830605a291dc0952476025c1fc4cd9956e33645644c2b85ee30aa66cccd9158949f651f8a39148239a451a527b8b9a188a93cca8f0a3a2a7293bca8d0b9a2a2a93ac3cd0f0549ce527851d1499492e56291c9157d48ee04b830d249641541c9923b0bbe1834320924ca4e349bc6df88c11a4a17e4934526f92561e32936c8c11a4a49a4935cdbf24c949a65588a97155e29e4933c46f197549962fc8c6b1482080451452638ea649865618ab51cf6) (ReplayFast.packedGroup 6 0x4b649728909121e241c7548baf17d623c44368b7726d220b45f4878b15be292c50c8a3114b227fc91988bf1c66011c34e8f3309294dee9bd92ed120e2ddc9c593918b2e3a0a9bdd37b06e14e3e2d18587034a16f29c6c0f523b54e2e7ec85790b6d25b6258896ca7133aa462d538784ce4e1617282a8a7070bf499ac35b26694e061f292c2a0eb471483a531ba696451a7bdcf7b14d924c6498927e9fb31614614c5bd030230a21ebc6490c020e3c1eb86511cae0e8421c93590a4e11648e8915925da4b649728909121e241c7548baf17d6208c4368b7715ce4da498d85850b2e4e0c29f85b10af220b41b993811fb210521eec29f07b94c6e1d087770eea13348ac814b105a4e040be8feb263628c29acd2e120424d629c1c18b07ba0a64684867aa7031dd43bb84cd1fde1a7c1478b9b14854dfe1a88be8a6fb406c7f7534fa5c2116c75286790cfe4d2c038801b269e0254382535f830a36327bec6010e8d0f5e324860d0c0248ec1eb935f1cae116c9bd87470c5a19ec14c807501f2061419a858506a2165c7be537b8e860c241858ef126f54d7e91d86490c1a180422d83d7247649249bb935f06120c2c9bdc08f228d4d7e3a3935f0e9e03c47f953798e8e39c418588fea6ef49242d189310b0949262589248a6bf41d48e2829926bd41d633d8f5920ea1c129bac5a312d14dce1be819b02a54dc654c8c7114194dbe1c1837f056e097a9b6cd3314914dae3438a6aa6d31f144a34e47830a391a9b3c8cf19e54d962378cf2a1db062c876536381da4b7a9b0c06f02ba4d7e0478276a6bb0374636535b838a05029acd2e11d4a4d2c00b4205a3da08129abcc6d02fa314a9aac2fd10893a5689f8e9513094d4e0898fc8a6a341bc99640bf817e0102324c77b0c914d3e0b491c50a0a161a9a6d34b09564ccc33d8267265d4d2e33c82cf0cfd4d262f086fd266619ec133932f0a7d4d1e56f8a52a68b4d0436d8e7514b14d0673a8a549ce700548a59149002e39ca5bccaa11526291c5de8a149263024c3828f688c9324c45bc93410c91058e0b1808ca6871a5c68f53419cae1784837845d254e19e42c480710dfa06bc9894b79926210e4953859716f14c8e2cf8560985316f40d281cc982b08dc5364b79985230543a9890926462de299fc51d10c14cf69539215264e14fa99dc9b112554ce68379020a66f0e9c1c1533587ca2baa999c5e9238a19ea7b4c15902c63da403a49319a4224c2998c22524112c865908b6aa65f01d413b80ef011d4cb62c193270b113486837864f0de234827b4cf6901194cae93f8336a6532a8455f8cab1505456617a9158a64f06bc93f4931a64e4a9c2cb906f08ba117c2c480710f061b0c0a58e7f0742375449883511d0624ac4948bd510461d6c6f08a5a97a70d445e95327a54e10e422f8bc38b2e2f0a992c6f926292f0e60a8bc3264a15e474e4c1594b62ad45618acb0d1a39d460a8e76a64b2f0c74e8c391d512f0e5e18755263e2424991cbe31cf54c8674e8754a63f0f9452e4e7b87ca39ea574ca5d15962a8450a82fd07ca1d4c74e8ae916154c7652e8abf1e262b1273dce7b14a54c6e17e83e51bc22b7c8018ef720222f3c1d58e3500722bea73dce7b14ad4c662c385b9034a4aca98bc201148d4c561748732a62700540b453118402490a987d30f0db61b6455c530f95761b8c560530d8b42141a97cc30725f14c2e323845ca6130b3416382a896932a445618ac7153e2d24565530794d61a1c53653058c5a1d1a981c35714794c065148a7d1e9a283a97fc26d0cfd335e66b88bca5fb1d343a3830f061a3a2a7b9cf73152d48f655c923d14514bee7568562a5f30c3410b52f79542291c4e48a14a1230c1c84852db94b6354c522528f86b62baa941ca930a3a2a825a4c51d16912e5e5cb8918a4fb293c08789fea3e749f4521517d958a2a0c5508abf1cd22b2285ed08f14dd41d60f8808ea0db29340048a36972b2e546884ef19ae639c40464d33874e28ca67cc0cb011926c641d8bd50eaa296c5169075157924be16a91f287f71a3467c43938a3a4a0a1c7c3e1125e0fec4d883930c0218349428d3308ae45f422c928f1de2024483686470c860bc4382867b04da0e3c03a87a90eba42f429f528fa50a2c448e78585012209b41c383910cf60aa43d487210c5a1c12699d2e3036a26c41fd83930c024a1449783e125c24a3c28280191a6641b296ac6db18c1424688e8336872742444d892a725aa0fec497917d1de2165c1f0906f251e162436a85050726006433f88e520da170c3a085e122921e444958d2510224afc8f552d593620fec16a906f251d4a7e53691fd8d2e299a848c9b107f624bc1ec9091228a160c8fe928f0a0a4a7a947c67d072616228fec2d515a2023a4d8c9b122fa0fec300928507f141b600a92c29a67191c6994ea5a5c23a9422d49b1936245f41fc49b187f60b5483689b0a32b2ad4565928f15793a96039919893630b54752919487f724bc4d883fb07c247f422b9215256a059c96186470c864bd2961c59725a947f649789b10c1a0fec8fe92c307c24b6c323864325c2451497a80190b424ad297ac8f3004222c445b926125e7349c6e652db925e26c430683fb23fa4b0c1f092b50b2e3bc495292d58f1a319447d52b596224af42c151fd812e0b341638db9228a1624047838702be))))) (q (q (q (ReplayFast.packedGroup 6 0x38ac55d538f8c1a03241c783d9228a0c1c9d1845b00e2135c195938ea74b18b43d4538f8c1a180406491450b6e4e3c2d087470c6623fc946d28d002d4e8e0648307071e0f64300923124894e864678d96a73f086c0f888fe86570c1c1da8f0106554e768908091257b19e49a5870487b30c1c26983d9223a18341cb8bcb2122059c31e826d04d24af29cdd32d0a7d4dde0478091011a39ca9a6c23714a505160048a3c819305149a685770a7e03249a8534d8192117a94dc225143503263bd80c89a5700245218a3f142e27f411286db06b21ee61f28d2b15bd121636d862681934a6c22c81450c86191c306860101924e6c2428577272e14fa242c5770a7e25b424287b90e964c8a498c7ab142d1ee64b689310b0a165c06682f126ee17040e481cb00ea03ec00a934d270e1b541d0915925ae1e24495882f0f72002418d835314311ee651a87b9147d4e6e06481450c8e175a9cbd32d242a36e49a7c09524fd032694d8459028a1834064836923a20ce4198853b0e862fb2064d29b028a190c32386010192351c9a7537985e2025427b92b2a69f183490a9021265a4de49af853f0ec60ce26a3d34b12da351a064c1450c02191c94d8459269e36e404a84fd01924de630092150e8e49fc3ae853ea69f12c417893790eba14fc61c80f903514a6e0a286430c8e1834300904d269e4a6a858d0b1074e412a973d2e70ac94a6e03892e10c86191c306860127164e5c94d92e1271618341b4932d06694e662be8beca72f01c49c586430c8e48ec9cb929b8e8e1d2c94d5397a7164cb419b49419282290a9cad38b0e8d4e4e19b833106d603f29c5c5892042363269bcd3725be0c2447d538186c22fa28bcc7530db245e29b0c51d14c1156e2ad8746a55f1b5456f51ffa2f21d4a0a2c77b02893a967bd87888c933c4431245d794920f5e0048a32828b192421c83d71d4a175c3208145255e47fa98ed2eb1a4e4c72978cf13087547fe8ff936126f63aac484890f120e2f545d788cf16ee449497592f1157228fc938c3e524e14bc6978843aa6c33a743a9890f120e21b44678ae725a644949788a99141a4cee0879002a5e31d4c4838b771e2505169788144a56f296c5618a2d157a1b8c77fceff1b2d34f669e8a55144e4d041f2835b267534f621d86e31a7910ee52b9383145105161eb86490bae190421d845b09ae3a941c78145243e4d8421d8eab121e233c8928ea907ca4ada21dca5b158628b455e8a91153e0bf46cb85cd0a3a3eea0a2c3d70c92175c320845b09ae3a941c793811cca165c2d0843b05d21ccc36a8be906a2051474e538188b64b843068601247625c29bfc72b08292dc63718b7110214dee2bc8c38a6eb2a045488ef3153d4d8673285970b4247fc21d82e90e66103c36a937e8877005c00a843aa6b329ac995c6e314d1175e75283d70c92175c957932aa69314042424b698ea62da47a652afa55e3fca995c5d725e34b84918c59f0b054846343870ea2f3241c5bb8bd395be29224b8d2f106a21d544838b771d06165c2c380c92655175e8bc84590bae18343008bd314b600245228d3712e223ec2d083091b724cb496f4bd388b2149c90891d112e2165c2d08c591b7224ac5e992f0a423456497692d91d524c049978909121e1b645d78beb11e24da4820923092e311644b88b3d01931d0c18480c8a2f3116c25d860d087248445cbc973136e27cc52d8ac315962a445638b49153e4b9417e83e50db2163c28e8b9715be38ac841892b12520e843db87bb111620ec7b58535019a45e41a88338a4234b8c2cb8c6518b339d462c8a56a313033419b45d78c1a175a4b8c5b712e24aca2ebd18908b229bc2eb84392716142417884f3256615e49088752a3134b8422d807109ae29bc2eb934925b2462452445d78b2e175c3a953498b6e16f42c3857f027204f46c68334a68b28443438a0ea65f29640048a42a4631a1c7158d5b0db21c3c386817f098a48c2980ca5700122902062c0c5008146265668d330012246c8c48a4291eb21bc47a5211921e23c4436930124221b64386868714e1484653f8a2b1e9a2842752c3d71d4946de0d991b6a3ff296c1f292d0a36f06ac2c34f69a68a1e22752c0951b72408262ccd0b14b10f5e324860d0c020e3c1eb864118b211644b68ea51ed246dc33d933323fe48442c251b78dea46dc00b9149232e3f9c9c188fa9ed33a94324860118b20f5c3068f689d4b192462c84591d4a0f5a908d21101020a6417585b30825484613b932f05d24ac429f4f6992da3da433d933323fe161478a853f269a451a78ac5af1e2947fe9b08e9904ce4c4a7b4c6f5228d3c56908867a9d4b168c2c28f69034a1c7c2de4c598c920f5c30092e11d4a19e433f86f3204247121ebc6490c1a18041eb86511cae4d6422c93752692395c178937b0e863c5497692e5120e3aa45bb8ae718b219ec999913f05964e4c9a691ff0b0a156429f4c598dfa18bc62c91969e2b1d0c69b8e71240a3a5445088fb11621b541ad8f14a693395c178937b0e8e18b433d933327024bb44838b77272616142cb8e75232e4d249c3934d0b62063403a5393a6c201d49c39312a70334dc96f80f902d222849c08584a6eb1924300860d07ae194472b935908b20bc49bd84392042395c178852726ea168c8c685790b0a09f47b486d50c5a1d1c77882f325da) (q (ReplayFast.packedGroup 6 0x4c2c25880c90cee17a494690748cef134c98584b1011e369433d86011a110e263bd838f019219dc45d8cf9071e032433b83891192451474b8d098bc24dda464d06f07130e3c064867707b204e4300864312da3a5c970838909a616043d491c10eba23247c94cf987b203241c784a119f21e0c6848b110b06473c047809104da30946d2c7050c8641ba684ccf9071e032425083d91a1241bc8a2858926ee1d242f08da50cfd342667c838f019212841ec86010c8625b46a392e109a616041cc839b061e09b4139808d00ea0bbc8a3857721da14fa67cc38f0192128445dc3d90c8e03248379145116622c432288b7087204e445d820116d6231c3d688bd16ee4a9c2cb87890daa08941a9824905b2491a33bd1210b022c82325cd09245112861868df687b312841ec864e87130c3c1c48087811e021a1ecc60d0c02192c67c84a1019204e41c786771e1a0f6418682751c1a07c21ecc5971e2a134c2c092e107320e6c187826d00ea167c9c683d89e2b45148108679223223ec45d86d5270119de300864b19f2032409c838f1e1a3a5c269858125c22c842cb867718b70c3c1c488fb1d52316c33d46779d2e16041cf826d0cee01d41dc818b1e2a14fa74bc589071a19fa590c30d2471192e9d2813919f203248e7826d0b0a05942c184b109420e3c21c864b16420e5c61292f90e420aa2590cb11164a0edc1518b210bd23a8c74b8016964323ec45d88b3116e22c4847820116414e960648cf9239e09b4300867b0c1a12849d282a90e4219429d2ccf90192160c258858502ca473c13686010cf63d643068b11164a0edc9dc88fea7134d643c45311944e1b8c5145259872e09bc2d08016a46f4c3c3c44cf999f212843274cf9894218043068cf901920c343a392371e7e48c43a75237861a160c72b8db904d24962786c4a10ca1395e2c1858509a6057c03a4cf98942032409c92b50b2e3cfc8a288fb117622dc47983571e191286064838f0942395c7dc8cf9061a09d400b8165073d0f0e06483c3239d33e62508cf90192178409c906f254e451433c8597262133e625085e101920e3c67c830d274a3a8a67cc77b094203247dc85e10c82395c09c838f246e165c9c484d30b024f0c3a18399073e0a6403a83b90316451c0d98cf8a7871ea418788fb00423aa486e8be8a713451433c9311a71223ea91bc4a10192178432081391622160c8e7804511f622ec020803510a621e401088e511fa4b8413e826d1d563aa417a85270cf6242448789070daa18b45d78beb11e22ddc5738be90ad222fc77b89030b3248cc56c92370d3a2be42bc8e331171128625080c9254e41bc8108139228a4c4422e807304320c342d0928ca7632b0c5588a41276228a29e0c353008e043c4e6531188724c429dfc6d91f114ef668586d91c0d4eee28085050c7d4ede186928d8bca4a3411680168943032409c86010c1a19049db921508b205940b3815f00ea4ed43a38633277212821e1c3c30f054ee613481f089434ed404892b50b2e12829dbc0c90c021904306813925c245148108583276a165c2d084a0a76b1d0c18693ae89431d1c319928d11f600844798ea909414ece321845ea62323ec45d88b311624c444795317a62e28ba9d8c20117354ebe0478091011a4ba2875c5d321d54eae36c8ac8a60b31544ab52d39152297a954c8d70cc148e613a839e91c327ac4d78a7d157225ac5078a2911c24b4a09ed2a9156504e609c813d0aee14fc07c838f26f6032491c906f08ba4a9c810807309ae16849828215184206a2982c307002e09bc1cb83b5035148e618386010c1a11643a3875f223d348618383b51fb504f609c813d019214ec91c92a708ba135c039906f20423074183838f08724dec98286531a424eac10a8927066e0ed41ba53ab8b42179400b93ab264a09bc0f98397074229bc74e931b156e490c562531b9236156e2ad8a66a60b04e4064813d0a7648e432743d98b2e0f6291cc60d245f11648484dcf941629e451291d9152d2bde53e8a9b141e4764514455b8d1a29aa09ec1390a7e03c407c80cd187203241c7813d0ab62bdc837845d254e408491884d71b9e23ec47288b91162240c8ecc10f17b9373e2d09305002e0ba40d44af7871e032409c853f027a194a2adc53f027a193a1ecc8fb11ca22e445b8903021e376a09ec0f101f2149c183860d08b2447c88e807506a20e5c5e5826d04d2059447d88f3256a165c9178be900421b8c32088b682730e3c06483d9060e451457b923908be116c300860d00e201cc195855b1b9e190c320857f055a4e3c47f8307027216f42d09304827304e409e91d88ab7156c2c14dcf95ee117c30680c9071e0f648a2830726361d8c2be8dcea6370e3c06483d92462451422f845b00e2183430092390ca24c6c9d78b7191f6239445b890316e223ca9d7c307271e4eac2c153ad866e04ec1984b718ea617345b853ab8b424e9a98dd38f228a0cac890809126352bde57b845ea7532ebc9485305860e179400b822d04de4c1416b47938f2631aa9d3c017251a3a5c1628732a73f276457d538f82ca168c2c35099819a31b257bc0c9071e0f648a283070bd61804306938f0c8e190c826807127260e846109145183a0c1c918939d0b120e349cf930f14d64e8c3c58a6d213238ac790891f1a4a2bda9d1c92b125234945d7917d1986) (ReplayFast.packedGroup 6 0x5942c55255a15e15cc6c552518e9615a2926c75d0b75491e5108a991536089493d5241a23a0c1c9c952399a4a4b12919c74b22cd42f6467890f217948a61128a1ea42f145c98651b985d6470488cc413081e072c1b950f5a1220c1c14b8f7c9cff29a46b88a669b6f01140208562938b0bac8e082a8931b190c23143c38c8e118a1c7d1c107350e2653387730d2e29b207dcacf0ea90326064842f0ef603ec2c142ad8aee16ea07dc9c507860324217843101f60e241c790f5202610bc1568093131926866df92ba855b404c217801f003a115404b82f10c86268437f85891cfe01bc13d82ad1b6d26862c48e7f134206043b185c0a1eb115c2bb933ca02716842d180189c9b0c1c1da836916052716064842f2042168400c843101f60e3c1c4859f0b12057c1e189c5085e40842d080190b3e16240af8597086210e47268597182a1d243a383071ef2395e945892b1182299c6f5cdeb1cee290260aca6914ce30545384e4d803e190c22a86ff046201d47bc930f04ca24ac49682d71a4a23c416c917d14da4dac3874d9d85920b147d94ae98e9236724e2c9c515d137ae73b8f4114512c0e1cb82c3081d2ba6574801f003a2c0c18383b506560e5c14b8214960710c4574928b0b2e37ac3a4874705e60e2c58187630b621042581c4630872485c3b481cb06a22c0c72785c71cee218445e8e4d24f1393e53e8a29153629045469013141d2c0e5588a89152e2acc51e8a0b1a162c0c5de4deb8c9a2ba630684552382395c03a49c5803a15dc229853f138a099403a49a19c8e39fa1e1c77b01920e241e1842f0b46191c4c6857727350f0e06485a30b4200641c4842f0b12057c1e1838f08624d2c32286471b7e167c2cb801f08722ba42d985b11bd6118c03982151c9e07344d0830706d6249c0668a6114c6147429a888716ee30ec47c878d06823d8a4d0c3df072e0ddc6df82f317de299c9328a6114c6268445e4e4f85d2072c61087330daa1e24495888b24da2de26f5c377003a10e4229853f00ea0b9c13287330daa27140e6937b17de49b46f549c5a38227146c8c743072d2ba6217858902be0ddc322859f0b46168400c86470b2e10c421c8d91250217043ae8747060e0e2c5f78ae924da391649593889b23191400f857708a6170403a82310e561c7c7224389819210bc1c485829a7b3c0c1448d9092e329f45148b9f141d0e26064842f003a0e244b8858920424a825e1cac326ea2af25cbc0cd25bd2d26548851d153d25c621c838f01920e24217843101f6162400e8e7f12e201c45e1846295d3168420982e9003125c600e842f0b1239fc81090f50b2e10c421c860d08ae34f457490211c9e25c45374ae98b124cb4918804f1c9e0ce41b3857f22322ba45488b490b1a2e5a727d2ed265e393c980511998b2048c495935b17aa4c8269ec01d085e162473f8181204243d42cb86410b42006483a8d3d14dd41d6174841287131dec1c44f93946e080450f496d92da29f2684c38b0e8d0e26064842f086203ec2c49021071234227bed11d072d3c5697c83969e1b1dd474bce97123134260af8d090ca53a5e5bb8f789a130e3c306845500ea3a5c183911d1a120e5a74bcf0d1d2e29ba786c5971d56241c5bb8f791d2f4a9473cc3b71caf09949c24df794c629845718a009b6f08c416b4d0984ca4a924b6ca8d15722a6c22fc51d19550e26064842f086203ec2c4815f20420e3c1c4845f1a120c1c4b683a1076a29bc567931b14e125b6218839712da0f0e16183c292db007c4b682789a13117c064842f0b12408421880fb0712057c1c78d090b42006437c8db700e6135c98a83de9b6f117c064842f204216240af843101f60e241c78d090b42006437c838d071601d414f924105ad342600f8217086210b4684807509ae36dc37c873305860b141cb87430c7d36de00f801904f208bc1cb874327753426218896d05ce0f0c154496d8032232414a83970e86344c9dd48c989ee1414399445f819210bc2c490210712193a1ecd35917d10f0e13282cf24be01d21c4c15f0c1a190422a80750b42006413282e705520e2c9778f7c81f740844b6934b003103261ec80c90712232407d85830b0a4ad472b8b251b720e3492982a3012e4a9c300924c81f71dec07d41398f56289207dc0c907b223241c48f3f0b120e2c1c7813907420f0c929838d0b2e10e407d845f1b7e4c3c3c4892b125223045d792912525117e2cb83a10c021834321874703e249343a5875f04360b149288d092496117c8e0841508b2072c9648da51c5624645bb8eae9b4b2a6c6878a0e9a1328fc8e48a4088bf494475793a314d503ee1c480c902720f6446483a107863cfc2c4838d0716057c81091450b2e0ddc21c86470c8a4c2c22f807309ae0f7c10c80fb012e16a492687411d7e2fbc936891f12561dd43c4925d0d1a238454d40fba74e1d0475f80fb0cef15dc29f43c39e7e165c33b83c291930e241ec80c9071e1e0c46492b51cae0c348dc4cf988de1b546db48c99e7e408467c88c907873cfc8a28597087223cc429887911fa008436c868707864ddc73c93b3161a2f8c4728527124223b491943c3a28a190c1e14cf99e7e40842cb867711930c3492c48bb9bf628a233bc645228a23cc1e1c8b724aa22c21c4c3d9019233e41c48b110b0616148e783c3164a05941c682a309a6))) (q (q (ReplayFast.packedGroup 6 0x3fda4bfceab120e2ddc4bf8aeb14a925fe2ed897f15bd2bae8ac8ea91d5624245f59369120e2b9c48788cf0bb6263c4e58a1914620894575834b07d62c544bfc6d512fd2c565f4862320e6189c6d085cf0f2e02bc58a831c8987125424b84c30a2149962cd879088770f6498e927107b21c242f5843a9e272124806443ba56e10ec3a9480186b6286221dc3131212243c4838bd5175e208c4678b7715ce4494789843b13ce26ac53d8ab905fa0d6c1f28ef715be0d1c8088151043a20041049265186e1dd2932cab9120e2ddc56f89ab13ce0bf4789835b15ce3bdc0a888250dd224244118baf07ca40444b3890f17720eac17092a10f6e3a6c932858d141a4dec545443b9b2e10ea952c60901913c4e5138f1314514a864f389ab12ce2ae434982fd1dee2b7c0a887b6a4e30f6498e9271157a2b0c5228a5b07ca0e9c9688dcd0b3e24a42c2882302964b72938ceab1212243c4838bd5175e233c5bb912524e2290451f8d97142d49c69789271157149b6987878aa4c70edc14d8396a48b13542c143d987b21942581d23912550f6608e860b0d521afc35e86cb0e4e057c1ec91c1248a498c183909115c2180c72080f907c20fbc00b85a916064b42931d1c102be498c0da83ef0b12415400c84b6a4cb24244878baf119e1dcc9755263881e104c0e2837287b349141ec9091223e03cc1ba43d98b2e0f64537524582be161291ec4b72289482e21b808ea3730ba416b51af950611bc550411d8ef604721eccacd07b1106e187841aa2f744741cc516384da473a865c4b3086e19e428192bc988f311c3c54ff9962223fa7f1c5850b06057c25380749787126c2c1411d823a19424b6c0c90c2d192e5d78e2a8b570edc70693b8823b04742ed85ed178603244b6864b16f605940da85ab16423f8c18392449fc706d44bcc617121a49b4109464b92da04742ed80c912f20c1c30b8211041e192c2d592448c97165c2ed85ed1786006400a92c307c21d4c4838b770c96057c1df8bca98b70d9c90549798bb617b45e1897918b535ee941932898b7165c578867b0cfe1b542c08d7b036a432c5908c5b073d35ee2cb8017002a3ffc9c088b092db04742ed85ed178603244b68b7b02ca35ec30b8211231a162a6bdc5db178617b45bd861702ca243457891cf054608341ce830f11f52dee00a8fe292db04742ed80c912da185c10891ce92db04742ed85ed178603246bd85db0ea6185c48788cf121a2bc433d867f0daa2dec1f0890d12da452400b801523d622c47fc88e48bdb1bd42f64d7b81921d4c4838b771af5360e2b9917a9af7176c5e18617121a19ec36a86f51b0616140b2890d1af6005c3a190e1a2c6084a6bdc01917f243825e1c4b10de619e24b6c16524da463208ec11d0b2e03248d7896d178635ea85ec3ef20e92f0e2cb8b031786289c53d8a9926f642f42a14b03860e0c4c2cb85a10b462f0c4f389ab157e29ec55c8a8b1532496c8a4851d1212241c15587a7170a2ebc5bb8c3b18ba1e243c68f6307c2067c0a887d72372049491e858f1e361a543ba83a114d20d9c581523d99fe1ddc0bd80af01c146e654c851d26e125b68d7811d0b2e25b46bdcabd15022b0c54f86e31af622a24b6c0c90b2e25b45e18a2714f62a6429e85430af242f606691d914192f0e3a9890f120e233c5bb8c3b0f121e3460b86e313d625ac53e8a9b145241242378ddb217a32aa4b6cbc30ea624244838b85175e2ddc61d91b90f121e344b68abf14f62a2c51f8a99057e1b9c28e8f6318ba067c91e858f1e3641ee1d6907aa47b33fc3bb80df075a3c6a8dccb7718761e24371896ca35f167c08e50bd833e1ce42928648a11f1f0c41282e0823b047406485851622160c29e85430af215ac80f908f235e185c108820f0c7a129c47d508f860e1d3c74e87470eb617742ef890f116e23cc9d088b092e3365c47947cf83ee0be410f87ce90af12b400c460397960e741668278823b2c4408e86031cca14642c2815f00ea46e4108832a8c07047458880c9246216140af816512e2215c183908f0c060caa42bd2310152161442b8bbb9d5a15a242bc7410e86185c0f98857157a2a445168a81148a284c5b8c35305ea08945dd49718ae63b5242bc58502ca057c9188ea91d56243c48388cf16ee4bac42b83e107de1e2c36a917f247a1b8c8a485170946020403a48579d56241c5bb890f119e242446b8baf121a07cc2c281652462126c2a38377072e0e8415191c10eea084c26884a303ca16f400b81cb08120b5c36a878b0f12068c42b8b9b147d215e42b8a29044a25c242bc5cd198632ec333869509da3e0c2ce8857103d047658880c9023a2dc485e83070e8e17742ef88fe96e32c443a087430c2e160c2c2815f24c608441078075094e2dc2931c90d251a0e5c1f09262823b2c4406492310b0a02a40af8165023a0c1c847856924ca1d1a847c7410c2e07cc108820f00ea128c253808f11f636dc45b88e5116215cc1128b9f220104762c2816502be48c40548b110192423c2b485610ae60472949c0dd17b9423e3a087430c2e2434946839707c2423c537528d85460f7a8dcd1b907c20fbc1f892d11d521d544838b770f161b548bf8081247a145c6e69148a17b298c53590bd26564b4c534526d85460e6a932c5dd0bbe0102931d2d1211f498c847525f94d6171c53352598032) (ReplayFast.packedGroup 6 0x36fca2e88cd2273287453e8a731496147489c8d96919b2334408546385fa294aa30ca4d24520bf41a7854b0fa55176a2d945d07b21b8c28e846f28a228a2a2fc6e3153551763718a7ca8b71b8c54643939b7e295455c8393157d516614e82a30825515e0be803087272abc5458a9914f61a342248392a8ab14648e8545386a62912a28c2fd289f3eec679544d821e0d641a5544b90762c2aa24c2110c2d511e27f84b6a88b2a6c5858a0ea8872a5c54e88df15321b5c54e5441812a007425681690b1550fe151943d830a01d2a1dc3d5287306142c2537589924dd2a1bca3d0b8a28faa15c5db28553a062e68e80a86b272c87143db95fa0a641ed508d802a005c84688b2a86704546665355a4f24d52a18cb1101194c4e5888090834b16f40d28181262549fe0d2927ea85f29349148ea6a85b3ffc1d39196a85719ec8788616a8530d8449a542793ce4f6c4e95425802e00644595423a84629e21a1c625068623e2a11caaf1512117c54b542194e629d451a851d27d5507e17e837ea83b14bc2fc541b839216f2a0ccd330ee9505e95394169fcf00548cb8fff1fce22cc1d38b62a82f161493f8542a82b19ec3a2839ea8271d0c1995411896623faa07c119008150363bf877b07820f4426d84d528174cb42a1433f867e2112a03c5c5280d502657f877ea80f2d0442c85f4a80b407c90a5403859607ac11a54018b8a33da9ffc0f50a7d4ff618b85f8999b0d5c66653fb830e062419953f9951e08dc54953f7953a08dc55053f59b6a1dea9f9c0b501c5481e793920715e544863569120a7730c349dc53f1861a0e729d9c72527662f827adc1b51eb54fbe17a85c504020d4c6cb8f2f11954fb61668398a7d70bdc47c4e3f9c7e47029f4c4a327d213728b4c2e90dea45a29f4c7190a0d4f9e420834ca4271dfc053877b17c236d40c29212a7cb235445e53e3a3820fbc2094f2f97c62fac7978844a7c3006c07e4c51996a03746288908a7bf29ec6fd8a7ca78b275c224882c8f671ecc9e252cf862e31b26a1ca9b12b6276c37187891a864b3a9eec28d0ee92c7658e8554a7b7028c04e89db08de125a9ecc46f1d3d127e8e09358885711242e28be3175e2d0c22587af193207ec3db87bb08c23c9c24f884505f61e6c234842aa7af167c8e753d59a0a1ce462e53d3862e14d299ec6ad01924cf2789cf1309394f4638087950f5d33c629c853101be33c283ec6a320f94f3e04884b6a79b41bc2a153cb838e01d29e4c7af0f6d4f1e9e38016995307cc65453c78dea4cca87fd0ff0a854f160248498a7871abc8e753b3831216f2890c4ab22414e9e8c184ab0cfd460e183918300e94cf628c933ca74b0f443bf51439196365a751c5e9061a3a8a803d121094212ac8e043818dd611cc31041dfa28624aa0cecbe31046401c3df8af9103e2b640ce838103be0dfa08ec11d0c9d495e1359256a74700547f3538587a21e0a843c58f210d4e0e37a82e907de45a42095381a23a0c1c9acc399072e057c9ac42bd857a1e2c15882bb0491245e2f389169273088c3768938a6eb13342fa536b814202749adc225049d4d661368074a67b1ab425584dc81332ebc5f186a101324542995c03d00761892994c6ed1ca14c862658772a63b1fbc57981550f9132661d78c98a63710e469880c8995f0a5c657531588ca04142b1530b8b1e01a43bb444b88961a842fa4efb89d610726a1c7891252235c5d7892b1182350c0f18c6b19ca2cb4264828d02fe13a477d841c8bff2f8c5d785fea5e306940c081cca58b08040f14bc391ae2f0c596464b8ad614f21bdc92906f6192a8ffcabb19862b028ebc07323ad324628c807487b329543718a5687a703c42a1411da54a0f641e986b10bb6185c962811d1d7a1ac43c185d705461ac42ed820f07a212ac8cc43d387b20f4c63e8a6e87a74bc4962811d07b247fc362860b07a640749878c9111f723ec3aa501d86a2407474e51ffa61e1e0c1e591fea5e34b14987811d07b231f497852f995be2962978cacd25df2d945e952ed8b46161208ec3d9023a1b141e2877ea5a7236c49652d194521eac55c52c587b24b0e35d877a98c7318c46c52bb8b1e16343db52b793b6267c3cf512b8c161acc031501d81e60ce26b3c5cf0c41354605284ed11de349465d4c9194aa28648958a5693630a24799497f88de359c6f643d987b2194247dd30f192110ee1ab8a3687b310ec35485db07b24a944bf861703e608441079199095612cc03a89b1145a2a0452d88fb0616057407687470196041455e874f05fa089408c8a13008e0d644e649b1a54a25fc21d86a90bb6185c10883d9041e46642558075096607cc4d88d510e9e40749c18d73116140766b988b69aa307cc8cc84b3095601d44d88d5111620bf41f2830b02ba03b43a980cb120e041408c8ae71d3a0d226a8c35b233212ac03a84b303e626c43aa890715ce407445b9003061605740768d50a03b46642558075096607cc80e89b0a54303e42a15271820a400a4d8ca4b14aa286445088010616057407682250eaa1d1c065890f0e9e2ee408c824d008e27fa4bfc3d908761aa44bf89b11595130e3d18885098526c65228a5b05ee0e9c2ed83e51b0e28b41a989b09b0f211c495837d0f16094c6c3497f87b210ec35492a512fd3fde27284969fcb0e9c17b837c962b17447f24aeb8446)) (q (ReplayFast.packedGroup 6 0x6741e9800914a9031e0ce83d314aa0474063930f21ae289c53490b32732283417e83e519522b7a086cecd0f15031e0ce83d3157e2a2c52a8abb023a0bf41f286b91dd6031c5138a99219614740b6921d057228341ac8b0b107220fc41d8b85175e1ffc4958c5d210604348638f1a8d73067432645d78f3a2874510933914510f4e8ad811d0d724a948be83d3033a4b641e9811d033a23349aa85d6919b23349e0800914961b6c9a653c1a2b24d866958a30a6ab15f476a53398b9a2e8a466ca4314b22a745478a2b14fe2334508531ba63645f235cc6b9023a45f499c9416a54f043c011524fa7ee08dc9fc8a7f249e459219ec2ad046e2a2453c8a9724a214741f2846f13c6269c4b1934712560ae419e52878892218293fd32f25b24a1c15650b192ee27dc5648ab715062a8493f90b0a50f08dc0a2527f8db62b22928c6db15653626536823714cd25266c48a3c85cb0b9416b43d3823a25241e991d7a54a45f2737c5df1cdd432e9528ff123ae432a1e9c11d129206741e986c9247f03248be43d3a54e0474a2b819d254248fc1e993771ce21d7429e523f922e5104244517d8aee14f28b3c46f0a3a3596112842a9a73005c91f49499292359408e819d0e964c3c859916708ca45f45358d39119e24b45e9517d958228ac94392f8a27347449fd8410984f309c31049499aca04740ce894915262a84541917d0a3a11bc46890d70ffe29c466a9399142925266b2811d033a435c4a48a7514fa173489c4949a61e25249a693991491435e3ae85831de316dc734c4f31a4f13441784949a61e25249288e691536491c6938ef09cd311bc7348a29151a29ac112851d27320f9486b52518d0e28a45468a9b14d60f94112851d08de4e6486bc42b141d252652c8ac10b9a2522778c7890f16431c6a883e9256d39a62e68e691196233c5d788d7125a38ac86b86609acb047435c8d65018f176c3a5946900ce3bc43a38575240a031c9284d65833a1ae408e91d7254a432c7f8921d24fe1b6c3418d6514962d3c52f85092835359636d921d1aca4d365279273143227fc237822519aa35fe6bf86269acb1b6c90e83e505fa2d3c56f80a30a12142c49585bd0392298c50d8a61129e264c500851d06b2359282ec30920b949fe52c8a9d24f228ac9278a11044a0f94215521d86d615f407981c72439475e08e85db009e4a943a1875f0eba019c8eb912b0c2e083c8cc84b1095649fc03a8093011e4fec076815d225e048406550cb8bb6185c8658211041e4664258927f1ae6023a93fc7052855456ea36811c8d730474a3686b8853f0a7414f83368d731ae4549915b154145865f68a70a2b72adc0ce8ac913ee25dc36d8a83216314742248d7122b6232c34d869924fd1ae635c8a89152e147452989e3033a2acc4d389630db629e423782b9268e0f9417e892b067b225c6928d650aa60cf431350ad94b22a7493c924f142233549aa88948d7317140ce82ad046e2a744d989ef151e49e453f924f089230f49aa82fd112a232c4948861244235c48b086a10a221bb435c41df83be1e224a4ca2b26aa252269ac01528490ab69a68a58833b0474156819c995324ac1ac883b21f9067608e8647033a2abc53d8a8b0892289c52a946d07ca0e4c7b78a688727295417e8a99141a0d64087888f21f9067608e82ad033a2a4c08e8647156e17145418a5d07264cf4a368aa10a3a32a4a318a709953291c98b82f728c9067608e82ad033930e669a88ca970f15ec61c48cd85ee42c20cec11d28da191c0ce8a530c8e2a2454b851d14f211bc51283e5044a10ac5058f6f14cd10ae66a810f06b24f9c44e419d823a0e4ca36842b119a292452f8a610b8a19542248a6322b20674910857d0a1216da466c3930856292408e839328da10ac52f8a6307ca17142378a6126c2233436a8b87195227ec17e90ac995311246ae8a00970f0dac2be8ca9189e1d041ed81c70b7510ae2e2811d28da4cf432a93c11296272c5278a19149a49cc4c78a4b08de30f4a0e8a3108562e1aa0ec36923a230429e0c5c5023a51b499e865528c64f0450e8a73284228d445e891910560bdc1d382011aa6507418f53c1a2b23dbca30819d8b8a11bc9bf84490a3a30f4a3388f9033a221c5de8a16a6ff287c9148a371f264f045024f6f809e0db40e5857d028e16fc89781b126fd30be1af8d22833b147422485c51ede21a44338be3170a3b045a28c3b185e34142fa8d111316271c6b889391956163c3b887870339519e4fe89fb05ee0804a32c8f9117a2d0aa31c5c5009e0da48e8945128c6280c50e8a7314ea043c28e82fd044a3f1c8b85463995251865108a85140e51762248d5ca8a3072c2be8147225e06c42084ca98b8a11bc654879d0a3a51c467988d3119e210449694611ce932a62e28c1128a2287a608c44918220bcc47c88bd110e2d0c6548534982311241998331019a07cc608479d8f3a2882a2bd4671e891e563ca8e769abb011c1f283591ab949fe5c294571a2139ee73d927ea4d711249354393823a191ca3682ad07262a6493fca7515422a6c5428a9728be1124a378c6a872739ec1c942ad8b0a15dc156927f0a7d39ee6df946528ba44e498f88111196233c5f18e7b28e2147422494630fa551c61f28a4ca8af515c29a546f917a2d14923546d8e9651ae2b894698ac2519e0548582a8cb) (ReplayFast.packedGroup 6 0x44c9164de3a216378a61ec59922612bb62bb8aec88e711cc61e51e9929650d27b7cf6f1cf5423e050908ea35311fc92a51a58e8a4ed2301c3070c0516ae18685aaa31706ac94b4e73803239ca8b3cbf923d1446e11291a8a1ef01bc8d24f71860e3dc2002c3130009423600c908c9c9b0fbc726501da03a3aa24e2c073138943d603990f4a19701c49b1499185ee26423e4c5210f911f3e2e887cea02b0bdc99b4fa18ad64c8a77dc36120293a4e2f48e92897b12f477d45598a021562257c097095d107625e841c884717642114f8587164d7a702c307231510be21790f69ac71ac47d04d33809a29ba680c0b126dd336e30f861296f3135436643d394ce29ac8628a5e809b01341e9877f0ef60a9c654943a855b3814542404da8da0ab40638d33009a0da473d8b4d0e821d0c5bc91d10b064b8426a861096f30ccc07e8584927f29345458a85140a51c45398a1f2452043c2379171085620f439c9366874714946804259841e446a026cd33055a031c8ac8e7b009a29744bb89f715262a845238a1506aa043c98f9003160e20e41d183a5170a32e45bc84c9006101360638e7b22b2013412c8a99150a293c54e8a39140e0e9c06e8355063620ac5bb8f2a84b301340638e7b22b2336c12c894b139629544c78a3114b227fc5258023821e0d5436d851d1ada11bc0118ba30b3633541d683af0b9e174444a889d263a2e1462e87b684b3031c73d8cdb0a3a096451f89fd1f5e2b7c4958a35112e358a12cc0c71cf6336c8ac83a704b20e9c28e83e5160e28344df893f1929336e5458a37151e51c450286db19b627226fcc3e51d6d09668658a10809b031c73d9159205a01345428a4f1472281c1f283a701ba0d5418d882b108637e2026c0c71cf6456412c89cb14aa29344c792731462295c4ff90a301ba0d5408787e5107222540948bcd1aee27c42a9909b0f860894237804c84b3031c73d915904b23e1451f8a0d074e432e1f28b069f0b031c73d82590a3a45647c28a4113fa428c08788950aa611bc51a4f85874e14740638e7b07ca2c1c50785cd0e7e20846fccf8518552c1e06e8355160d09668ac8a8b12ae275c4cd8a3728e22a34a2d8a05074e27241aa883910762fac41190a3125635ac5a38fe50a461e440e982590b32166c56d4c958db60f943c5892910462ebc49583a7192a163c2c68df89a6729c469980c71f762924856c3e514d229845318a0114be459c50d4fbb8afa0dac3b64d339f7629246998a6914da29844a789cf14c628cc7bd851d07ca2b7c64a892b1252163c2c68baf104637e668a8df91a3d3eee7dd82aca05b176c35486110c264b848164fbb818e298c8ac8fbb0e8216147078123215a29245308a0114be28cc699810f06aa008a856c57d009e05040e390398d964b8c3084fbba2b21d9c3b283510afa29245308a0114be28cc69992a69dd7176c35486110c264b84108820f233130363d688f6919b083c59b461fa5c20e4e9a590f10cfd0ab60638bad055a2adc5498abf14ba031c5508a8321620bf419ec51d0b8a3eea156d46d0c3e0ab45578ab314a60bf419e42ad8c3e0ab44668a8b181a29ec22480c7072639ee2be8ee887270f945458393144d30366068a669bf31e843df87f5103e20ec17e8de10faa0df40cc8fd7045245c2156c2ad14a9303653488cd8c3e031c606857d119930362e28237215923363b6836b24fd187e063861f06a237e4865836906da2eb48ac88cd14a62a5c51e8a0b14f2043c1d38022919b456491d88cd24e628c450c89ff190a292a466c5c5181a29d451c88cd144130362e2851d11f2211490e88bd1056219c44a88cb1cf6112c606942721562d4c775900d143a40e451a523b953228fc5138a0d1aca29ea865c0c7175a29245348a670c3e298c2e28df9018e1474865836b22b221144658eeb14bd432e1a880c724760f9417e8e7b8a3a171489b4df995162a24530836906da4564539937f28da2a1230fc0c70eda15c42be861f14aa294c4ff8a4f24e6292c2e2846f14aa286408782251fa1359628e8c8586be3f3a30fc61f219530be6178a20963303741d382f70a3a23e4443891910562ef468f85f3063d187e063876d0ae215f430f8a2715162abc53d83e508920e4a30fc0c70eda15f430f8a89190e282c53c8a250a3a0f942378d648c3f031c3b6857d0ae239ec58c923b190a187c8ac8df928c53216642945d1441187e2e2851d0e7e1ff442288410ffe24a41f2810f15be0d3c30f8552a4770bf490e4b1992ae275c5028a73150a51c417e846f021e2c64914834e9633171441c883d10762114467892b0a4614941c08c011bb22c6290ec5c51406281c28e8fbb9f763baa865ca67018e2984534876d0afa48743b387432196161290ec76d0afa15c48ac8a33243a0d54500521d9a66171450080dd063620c441588cf28423bac5315175a7f22a228add0031461435e94e8de0a19703f41998335247650fa775c51d0b8a1f4c58684491ae248842fa86d522e903f6060818301f91ae62e286b8919b0e9c69146b988922332063c0c70d721dfc3bd94390d893b7e3bf8c8d07a11ae606386b90efe1dec9d982a7195237541ea86cd030a06242c385bd09620bc2654c77f079a2c9c2c148cd9dbe14c235cc0c707a71dfc3bd924507a1031e08e80c723ae1ae20ced3792631031e1e980c7147e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c840464d87812602546c3538f8efe1dec71083c5237a136459385bd0b6e4e3c2be81cca6f32d048cb8b53274644048a4945d1a6945ae51f8a4722d628f29b3c07100de1b4a9b1c2d30d01492e55f8a2f044a492a9afd45b151519ce1878167002a032c979818b0ce54d4e4b589af13d62bea9a6c963134e278c57d5337808a01042b45323948e0bd45238d7d14294c7655f8fa9156d4c66183939302be4bca7e5c5df1f954bce9f6839ca5c71cdc39682c905d94b6e39e8c8497df2a4c55b8a8308922fba953c68d148140961869024986330c466152a3a006292294ed2f319754a5e5348a3314364fbc535527f808e03744ae41038316040a92ac2a30431491615383de96530a9c594522d89b6118a913d4090ef547562ed8d4722d2162281ed03d0eed45d62588588a2d3057c7f8516586021e6a890c3070bd209d489c92270de6005c0b2839d2242447289cc6f504e6489a856ccaf042a0a8c20d502fa2ea2a2a594cb290da51b3e038806f0d9d3f16037821116713d562ed86b30956351a789c307223a447c199821101e601d276fc6170192184a6b3cf9104f111c62388d669d93191c7614da58efe32348de4d93807a00e401d8fd09b0f12cc92c4d4389661a0258ec04d0b4616841b486470eda3bac2d885af163a0ba420a82d50e692c7638383f91b0d0c4602685a30b4220541b48597163a39cc1888a8b15322abc55f8abb0a3a1a5c9a0892b1252225c5d78c710eea28341d081cb082e0b1c2084311902a0c44699d3f7152d0c468ba851d19520c42617c11526a52c7602685a30b420da42cb8b1d15162a648a4851d19c236fc6d24b1d809a2c7402685a1102a0da42d18597185e2a8454b91eb1a86338617486f522d2105c8e8933d1c4d30be0268597185e171453c845f16a239d25d5ce3b0e652c765448a73150a165c23785c512ae275c73a83111b2624ac29188971a4a2c74600461d809a165c51f8a39146e18745d58faf0f1224ac44b845f14692eae2ab8a37147228fc02685a30b2e48747649159148217345d5461d809a155c2d18597286e28dc51c851d243a33844fe4557949228cc6998edf14d23d54789804d14c2298c53883e50b2e3a944948823175e24ac44b883b0e7640442e885cf129e264c4e78a6d0aae044c579879b211616342c787ba8aaf1ce42ab861d22e13d56026859714c230bc5314f138c8e3eec8564d3394d2298c6998a61009a165c6174ec38bb640ba6d2ca551d864d026c3c64706d22d3439687430d7a44e43654c2f8a3a0c467618e74829f0ba435486f50e5d00460a78597062600441888a4f14aa29342e285cd14a6295c7648a590db61e24495889708be292a188c5a30b2e30bc6c38da5157e0e9c54c8a8b0b2e0c426d2cd870e7617142e6922d1b4a0022654c5c50e7232a454b4da5862648747898647205a3692789cab7152e29e450583a708be22545f5904b144936ce0e5857d225d32a65598d6d14f130be53483130b8a17340048a670c8e40b45354011829e168c2cb801115162a6452a851d05ee23e445e8a69185e2afc63e8ebd0d862abc55c8ca9157530be5458a9914aa0e9c188d21d1a1e2832008c14f0b2e00445268a4f0626292c237915923a900460a7859705ee0c443bd877f0d063f1463e8ebd0d860f3425d84d9185e00444ed899f14ea2a7454b945f153643142249165117a2184212846d16ee23543c88f132885004628e80110ffa1ffc22f8a7d14f23d5450e4c2f950a516c617857d259130be2e0947103961e44502892b06aa512a58cc36f0ed90c4617b814f0b46165c7e2922d16320c445504bab8a3a1ff46d987ff08de3d8c0878a029633168c2cb8009074e0c4c7e2922d05ee487458c8bab0a3a1ff43ff845f185e191c53c4bab85ee281c73a8bab1b1d30be28e87fd108a36cc3ff892908de508c81693de96330e9c17b8c2f05ee14746d98b1908de280a617ca07185e29d2916c93f243b072c1b6857d009e44ba7e2ca6114c6147417b87fd0ffe117c52f4ec98c8e40b26d2cac5074e36926c3cc7d1d7a36fa699c5c514cd32a68628a7a9683005400c8b4096a7005400c801711c900465598a7f0892117c00888949683005c480401197c60042188d2a31505095e00e801f0621053e02680c7157a34cc0a78257158e296c2e28ab50b9a3b245658a9f152214744f989731929095e2e28ab50b9a2b0c189902c829f34cc026814f156a31f4026814f156a296c17b8a9f1522147455e8acb074e23e439f87d5123220ac4108b4116a6176c3ba868304ad2d4e1898fc4968301345488a5b05ee2a7c28e873f104223e441589190faa053c55a8abd1682176c35482579256296c1d382f7136e27cc4b983130eea4b6c64c8ef51b0e1634766900d07d20a3c14287f104ad2d060268a9114b60bdc54f851d0faa24ac47c8919157a26dc4f9897315860e9c3ba8c991b9a3bd434a86931d99053e699804d14b6031c654814e8ef3236c3e9414f85ee2a7c548851d157a26dc4f9897315960e9c47c873f0fa6211445e8919108220844678895243a2b1c34b844b16821de42c78af9280e2d4c8068113069e08a4615814f15b148765488a9f067a2a025a0c69b04062d021bdc68706f5422e841908a960f0bd458351a5861e46928b3c74d22cd43de1e490f6a1970c2c86547c985f61f22898c349022a) (ReplayFast.packedGroup 6 0x31bc28c9111129216140af807505ce1cbc16b92451c1a08c26c0cea3122e023a580c023160231bc28b93b5228d359615292409a1f0bd49104c6fa7ce3f62581c487242d2c062d089bb8b46451a4d4caa115262adc5418a47145e359450a4857a2024e8c69a91eb16a62d046b28ffe8baf02549d9870684f7008c32385d70b42168c13d914710ae26a40f082c7059a302c39786bf230526a64d4815f01fa1b2c87a80750a3231bc60549a9860e2f2c1cf911d0586302a42bc5a30c8e0dbc58c87670b5e215c0f08941858e1cd213dc5d70b4616842cb80230c8e15f47dd8765205a1d0413d885703c20b1c605872f0d96057c2c492e1096e24fe00f8f0890af1d0c3a0911110ae057c59c928d1ca5215e3a18741073e09bc2c492e11e11175e01185d70a2e215c7ec45d78046434c42b85d7228e2c4449f9319041e08444a04949962209bc13289419fc6023a49fd11d077e146485b45d790ae191c1b785d70ecd215e323857d0eca175e3a0858502be40e213dc27b16811396218845a84f7006400a801723d62d4c8a48ef311e504f65508a93157e27dc4dd8a83158a4aac8a58a2f142a147423785cd0556011c65d8c271b022344272859b10de130a011c751004600442ab8087027a0c4440a8a5314aa296411b8a5c827b1d440088557010e0da402685a30b42165c63e921d20ba24fc09e930f1b264a6413d85d705b2103c1f087911256225c69292470a3a2c0c63893710dff365c4fd45d78bae2a7454d861d8d0e4ef22ebd30f0a3a415c757892b125a225c4789211160509ee49f930f0dfe08c41d083c704f6175c16c82d707c21e444958929112e34945d792470a3a2c0c71590568baf175c54c8a9d15361a1c85f45d7a61e147482b8eaf1bd224ac34381cd912e2c0a09ec5db027a07342eb82c7250a105c0e48ff08baf176c208840f03920b241618ff10cf507361fc87051352103a09ec5db23a20f1c25586b32331021e30e8a308047021c2d085a3039a12242cb8e21004639cc81783ef1c9a42c4699851d10ae4134638889517c62e145f58949177a0bd406e8d0f06aa10e4422831d074217c409e8273122e128420d88b28047073471080870b46165c011921d1b26393490e92c9261e0ddc58089411d5e24ac44b8d2523e6491c28e85d726e1364e2d185a10b2e404c00a801723d62d4c8a491010042464447948b786da36ca011c1cd1eaa4704011830718420da4726821123be0ccc03a8187082d008e0e6808700463d548e085db0b4616843a191d5093e4b842c083ef073a005c13693c0804707347108f552382176c043859706ee013c654894123aa12cc3a38fcb05e60c3c70288b911ca22dc4818853006a21e447e8023120132a61b6945085cb176c1368ff10cfd07360438597039a0b924a2c57d0c9a1d920e6c1cd010e168c2d08597244e39cc817827321623a946998ca912561474183889718e241341b58d930e82251488e9183223e0a948494945860e01cc25593a70d021a0c0f08e171289364e0438597039a489c81790b1195234cc28e8ea51256225c638904d1af715f46274ca9a05e3a94699892b0a3a23044a482f50faa32a453441cd810e165c0e682e496072a3455c845f14f907360e687430e82369404385a30b2e3d548ea92e10b024f7c1fb928525e61a0c1d089459d4a24ac4948897175e1dd46bd41cd810e165c0e682e596064e220e6c7a9204a47541879410810f4e3c172902f2162021c0e683771b2616149aa80fd128a0ed41b494129b274e3c172902f2162021c0e6837710ae19345a689459a6614746df928b128a2abc51f8a7b05ea4a1a4a2cd33209a14749878dbf2516493c4a28d9314f2258c4f18ab305ea008a42bc64d1cf50b9617287410b0a160c0af92e10c2a1d7477846158c2a184426a80748daf0db40e5857d02850b960e6808705ca0f841f883ef16223f2c2c1885725e90b9658881cd010e1bfc9c78fcb0b060b9424d85c30bba23cc47e8021116e22c436b86871b2e486432f4945a3e628d44fe8a3911a211bc85045d785ea175c4a28a9d15824ce453f494585ea251454d896b135e27ac53e8023141d2c0652382f5200d0b965888fcb0e8e16142c192b504620c1c0b2815f072a2c0403a93cf05ca215a580c07309aa2c02803cabf158a4aac2e693ec810f4e3c043902f21620734588806726ee0c342f4900707c20fc41f78e7309624e742c38b350d060e1c36a84f90b7a072c20080fd209a0ccc6999097146a28f48ae8a3e9a6734cc54c50079622019c9bb830d205e42c424f90070942136434183a1076a16dc2be904d1f6a230441789491b1f0bd46c7504d941a284411b8a0a810f07342ed8f5500ce116c82684b105e216f42db808703921d7430a8074a09b019c58885db273a45a42c341cda71e4fdc9c790d3039a1d043a1904d0b06126c538930f14d229b453585cd0d0e197c91c88d8a09b41341fb928527f31ad48e7504d9eaa2c449ac938100ce23fc590815f1fe24a3482641cda71e07349fbd02f216236266c48a68a7db2a845498a830a3a2e8a0e6cfcb0b0a057c2c18b1121a623fc25684a705e216f40e693e78afa16da9efc5db16424e047c8839f278319c4580408780ce2c442ed92490b0a473c7e587a9072a1ad404346158c2a0a9430853b582ca4bb2858d0b1157d4ece6c381651622)) (q (ReplayFast.packedGroup 6 0x155c5474985890248ca20dc3110202396c9c78749130a190c36480c915ba106a4c2c31102021d24317c4870b0504061888749020219143178c8f21a6005a317c3110202191431748d9a39e1c9613686af0cf5040658081008daf078c46c4101a71e0c443a4810116224ebc36b8643093e085c3648725186216140b2839525d23f8c2c182a908663672392cb2518611b5e188862f8e922c44581438794fe1b6453e410196020c443928643271e1d241c391cf093e01bc6378b110202261465486fd0c5e47c491986d710ad32a64c286fd228d26164c284b3130131be6c394308e4b4e3c1888749070e473c6378b2b16221c9458e86b50966006437e898098df0c443a48d871c260232618cb2f0621306e22485c719612cae2818bf7165618da603c2d50e052fbe36c86850b8e2d0632f92d30f152c7602180450c752c0e2c1858502ca140c219804495bb11f456e4b01861a494c18849c5861a494a4a4c019002e4cda4a0c5e30bca4cda497ca6714d61a1453648d99f0229f23c9c2f514791c9658893b31f72006400b80450bad0b4e31d863505a61c0a339cea30dfa005a2ebd1f91d29155e36c8a8c8a0718ec7ac8634893f0c1c597448789fe13ec31a44638c6e140c31d441ba34a1d1a201c49f070f01cc8e7431180221d2c2cf946a839b07844a083f6827b1734330411fa5e6106c186808e8207040c9794087861e306a026c22500471b6c66e40118ea2008c08f8011009a155c04385970b42168c1b48b1d0622293c52a8a4d1496465c52985c519c20f64603411f804604f408f830718420ed41b48333039a0e1c1e1c0fd195e0e721c3c04f195107361b481cd07e20ed4610921d041e084407e86030b124b8476441cd876a2b8420881cb01f9047e09e802322220ddc08f83e107e20fbc0e6804f17de118c42b82310ce6145c1c386f32786121c1e14387870e45fc4e28a9b212e283a0e6c647243a07342d091a1078507360e68b408787145c2d08735080616f20e6d10123d62d4c8a48fff2746043c06e8355008e0bd4112895c823f008c888813d023e024c90e81cd135219cc1e186d50dea0e1e6df83870bae48ec93588bd168a204492343c3804604f408f81cd012e024c90e91110ce626a424482e911b20f0c49786830e4a103c1a884e5138a25243c9821b04a60b5a4e2d25d0dc648ea392c68307421c924a4c3871b7e25242eb923b186249aa392c7251f69252655c8a9b22ba2ac2497c2e90e6614648e093e3039216cc03a8949125d23661748e270e6a47049f185b50b661d944a48d90839b0ba432381cd18160b3c8e093e3072e07243a186cb1c521d92339ca3705ea19ca3c9cdbf0e4a0e1c46c87930cc124be78a89c48f2736fc34685d7952e2abc51e851d04f70bd45d1411f8046047c09e827b009e118c11885d72342215a392cdb3070d1b4654b8a79155e4d9451244e59c9e2ac21c3c4e5146909ee323902d0e0e16848d0411f804604f40e6804f04f6118c1188b11023e37c442b8517090e1c9c1c391c1081e1d8c2db4673950a2a2c539937f1511139653d8a7d14f24fbc50e438780e60e1a243c517010203247f185bd090e07249f4807488c73dbc2d188b684f707348888e7b04622c4413d811f1be2215c28b87350e5a0bac36883879fc6128c581427b84624ecc42b851727861cb2118c5a10b46215a0e6c6471cf6073428c91c104f61cbc11882eb121a084c186839684f714648e086cb0e5207240af90ed031908c63238dc509ca184a0e6c72d0d7a1b2c8e081c902be06342de85c108224bb407f919d0b4219ca09ec023222209ec5808231060e04f437a82cf05aa36fc1cb83a1223a14646378597039904f6011827b04622c04888813d07c20b1c16684630f260e1c28c8725223a460c98481f31b7e299c52f8a6119ae2d0a1c3c02322222c04118827b027a0b3416384630f2624bc34183870b2e299c52f8a61089223864d08e44870f0c1c1c392f30b6e16f42be92f0870f44741c384d50b0d1e4e89c9121267a179c88e841b011d118e713872f223a460c20d806f1ac904f604b848908c60e8488e851918de165c09e83c31b7e07364708a6714be29842248a6327121e4c0e6892a91c32a845498abf15064aac603413d88c6447428c83071f7604f2231c30717960e5c0af8167195e4e4a09ec0970912024c3848c6f0e6a1cb42cb82c308c60e5c1d0813d14be2984533844914c61e4c47042319602008c888827b06ee08c436a86f517de297c5308a6714c629a42ad915c846308c42cb8d0f07c229843c6892b112e297c534845f14c536961d08d819c021e32687c2310b2e2c0404b8489009e008c888827b06ee343c2d985190b5e360404b8b190eca1d0c6c98da5003a48f26d2ce6b0282383c080818b25e5364e3a1874104e63792687c2310b2e2c0404b84890046444413d83771a1e36061e18bef14be29849c48db312550f0e139933d08c60f0ca0a81671b01343e39a872d05860b9c2318fd50da2491426a84db072e106c3a2830d2415118e3568e3b08c6057c90d8d8084632c04011827b046237a41668da50e4a364c284867b0b86298452f8a67089229a45318d0f146536966d2892e9bd32c0404b848904f62c4463792811b02364a6d9c8c11a4a49ac93442319602008c13d8231058e1cbc6d2d3c31b27298494b8a668463) (ReplayFast.packedGroup 6 0x1dec26c85c095df13e428285be816702cc0bd8aeea307159408d8948a2d30c1c199911f01f20a9403a51458e92176432184631de544f61888a50a27341bc9cd41ed83da1d0c3a284630c6e1bf43349121a042005a88ac5d91c9543fe2e98844a1bb0fb4a1950bf9eaa2a427e3ca6714020bf47e349a58d5e269439748d98e82236285bc2110c2534e600c8d38a16301ac7c484cb099a2e52856c81f04b94286476871686570ed41958fe3072d425e34986950f7523ce00c8015002e23ca771c69d1dc5424e2ec9204a0bb1d0476f50578866120a0b4c5850b0600540b484b69f8f298c5358b0b0b8e3f1a826c7ff0aa51cc635f8730a07317643208634929300544a44fd9a1064aec84543e385fa37f423883a31fb22bcc11483e302260d3a0f5c1eb045d40b62e38f5986ae3d62803c7bb0f6e1e6c7ec81131aed40060a983829ff317944934fe3852e09e24bac03d007225d44cf468b8d160b743874fd98f862bcc089909a9f0b00f401c894d133d3a5e8f580150032005c8cb8d351ffe147474b88f29e1b3c3452b4f6f889231b27acc2f519d93d56540844915693d3e2ec91869e2b43145334f0d949643145294ef38bb2470a6b1c6430bb2140a617c51d1212241c4228c3b0ba240ec6178f6292db1ac44b68d629d2f171c9f54e7994fe32dc55947e98efe1fa43bd4e7382ba4002735c83913e1396e4e390c31385301655b8c05157d389601d8e25133d395e55f8a3f21be2952729c35706ba27f20b4c071094e02340b44e4f841e4452726c25d0cc539165648a43074e2962714d38507a246b270bcac50b8e2ada709c5e30bca023a601ca831542300c55b4e0f9496294c6b88a4e9c0308447a74de98b7a15e49784dc5809e04fa6d9c5df041a184a4e8c9d10ea50f7620883dd08291fa66ef87e89b3b4ea44844d879f821dfa6b3cab7148e449c51746cf8bb2121c6dc86110d9e18526b2c5e30bca0232566cacd1fd5343e6728a5695bb178c56e80189a130ebc7f74ce195862ad43468aca99af47041cb4ca98b0612dc2c2807122a5003e064800f0d9126f621989bc9873171417a8cf3040230e2637c5770ec92ca62bd836e8c0b41bc33e906f0c0a1a02581c00f0a792c06a06877f001e43fa57dc94108de1ce466a498d916617144a0c46f044a0d640878cfb19e5240e1858b2e91ff120c28148e5966e3c24109807308b522e624384330a0519ce188898d0191106e8f08926846329349398a4b14a6295c2249222839b1bf43404043808a010c0478b1d0c72178438141039d4e2962080c4830c71021e18881010836178c2f285e1010e05940da8940810f0c4408186450836176408087490b3e1d942be8087169a19cc118408786221d2408081030c8a22c42d081cd1172005404382c3190522e618888ff0835040e57d8311083617642f287450202165c2cf85a1009e22dc09088b902ce42b400a80cb1842040a45cc5d90bca178c74680211206240447288b311721474638913d21892bee08085a10622106c3a288ff02ce005497981010622106c2ec85e10b2e0e8457d928b19512bee8de89f9964e451247fc5e50bc623fa4ddc3f71621106e20d85a302012506049808d061e2c4224fcc8f002d106e20d8311093e19143a48101128219cc00b89f88ce71be41748c831c4e16cc9f1449f8202168c20d89bb02020c4424f8ebd0e92167c2d086730c862ca402788b710ad19ce2d08b2b0a0619cc2d08afb13f126ee20d8e210622271418889bb0c86127c10b86c9083604043a4859f0b424ba41f78e7916024ebc2418c6f010d2c0620d83110e9204042d092e907de167c24f89bb0c861b24064928b009e165c58184330b12057c03a84dd0b5e16cc6188f850ed222dc209835116020b649de84e496070fbc63784370b02129c1c749bb8622271418887490202250459592e90c5e021c16485030836011421989bb082616c43b249bb86221d246848588883704041888749083619144a089bb191e168c00b49bb8622106c08085a30e9219144a08b2b13762c7400a862f010d26ee3a486451282006437c82c911621cd24a0c5010a0a18d220dc311138a106c08085a3244e0c443a48e130e8e25049d7498d89b626324a0c77f237a3e14253858888370c444e283111282190c20d8101160626ec594cfb90dfa09cc340858109662ca408f4b0382020c444a08643093e165c5338a6116063de2654cf0d14e131be16582cf1f652c466b3839e92830c4424f841b02021d242d18503165627e457d862f1282021c022842d1e112bee37e82730d02021c259804493f3168c8098015163925061888749083604042d18b2b0a06127c974862f010e011421684330592085c36481010b2e0c443a48e9714e24a441d085890552057c03a88b109b90b2616482c50c6d22c62d787648c5f0b2c1678636883704041888749012e27e49dd410186221d2408085e30bca176431786450eca15c42be841b169a4c4c588808f011a215a317d38f062204042ec85e50bc61d249898b111d1a2504047808d004223f4429803510f2240445988b123d6437428e8bc311da24a45a99211208a1e2c6858cc905721a2415881a30b1e2bea20dc5e50bc63fe2080c3110e92040420d86450c5d2c9651e8a971392282a580cb0114852c0e7bf8e5696032a3c93c8ab3142228ac6428a7e8aaf))) (q (q (ReplayFast.packedGroup 6 0x22844479002808710d400c8017002a3a5c3a480429d2f15dc8484c398ae200643a58015002e3a2a21ad1470032005c00a93a3086a3ffc1b482c51872191c5a988b31d2e47ac3a58c35257e4de4702841a9d2f45242e282250032005c00a846f180223443ff889b06222e1c88089410e7a335261cc019002e005421a8fff06d21db4162889b131b15dc1884435886a263404389e0931b4e8c4c687490e9645248f58b5306a611bc68d910106da15ec3b68c390c8e34d268dc22506a60bd40878afb1a3627c24c6d3a305ea006400b8015257e3afc8f5910116a615dc3b28bf50c8e26348a44435a7460d4c17a8313002e006400a88a107ca10d474b92bf1d7e47ac88089c910722fac361914b285a443618d90ff819a19da74bc019002a005c45083e506a60bd43a087490d8645248a58225068e20e441e8beb119e2d1c49a81f31a6a191c30986a91b2e23ca21ac4350e92424221ac0170032005448093a306a60bd418980452122482c322885111661d9c100836d220210d46978e97105510d600b8019002a01145fc8e7d0c8a15c421a50918622278281fc0f5038e050221ac4350e9a18ea6dbce7b203e2f661b4876c92db005c00c8015008a2fe48f5853f086a48d46db853d1d1645242cb84590e8639d46fd88a111e6451c8e08be90f1a34fc36a83e11a721c9431e8398922701bc13691a28427006400a801706ae47ac3a8874f0daa011473e86390eaa24244838b7715ce437448988a1062634d432080210db223cc81d821311e634d400c8015002e22841ab89e10e861d048e7905d12da165c3418ff122961e3448d815f17b140ee3a08fc78d6a4602489c2f51c6a1b5400a8019002e011473e86390c3621e442980351cea0f9480184f10a963a9c0898ad9010a211440481dd1f4e08ac69a8641000913068f5890716ee13042cc8788898347ac4838ae721ba2ddc47982f512123ed41ab8015002e006443c8853006a13041a5834702260fac56c87970baa21142a58788898347ac4838ae721ba2ddc47982f512123ed448983570e86005400b801910f2214c01a84c10e7217547e38ad90f2e044c666900307c22284588814b0f821f2406680d11202476c8804fc796ee3942260cfb5108a130456c83eb1aee152c3c84fb58a4643fa260c84911ae2114260852503b21e5a7ccc74d22920ed41cb87410032005436a86db0dc634e44798f9924564d627cccae102d601c40c184b5212232bc35486789efb135c2de4ed98af23f32020c11b0232127c020455f8e9a157c0d98502986b1d2c61a4e5f8e92176476c8d65a33618ea687c73d06c60c6a66fc74301f244325bfc3cb16fd320e73d81cb2499306e3a1917a96a306cc0a34b1d9d7e39ec3a4864c93773cdc7da47958bca35947098091236117ee2f1842d213d0ca65a8903a858b471c1624325819a306a162c7490c8a0b1400f85e3213e10cc19286f10c6e08bc3178680864b19143a487650aee2d3419280871f762e645308b1d247a1d9c1a88cdf14910c963a48645163a2d3492f8b1d0c8a3eec3a48b990eca15dc162801f0bc6427c2328419169a40e41928a87154629dc194889514c6133e66a8a08865311245f18b8512b23174906858f1346277c5119223210217ea192ca83142a28bc5498aa1243a011c66a903f09290b16322874917322d344dd8795058a179472f42c58e92191458e8b4d17321d944dd8795058a1d9c1968325065232bc42883510aee3eec10a8073053e0a94a2387371162160c0f08a871a1e29420f0c39d072e06b40f042c58c6a18e42f2822f099e0b14152872e9377120c8ee809723dd1e5632287490eca15dc5cc8fbb163a2d344289217213e1d148e38795010e320c37b86f91efa2c444dd81b1011a486c0654f7d81fa4bc490c8f99035e16b2641c639045e0b1416882cb1c4e3df23cad1c70e92191490b909f0e8a170c428876706a21d942bb8b991f762c745a6879507420cdc0668c8314c2343e91e8cdf94c614747e34c8394a6292c5268a5d14ae49cc3468cde8f2b2c7432287490eca15dc4288c8314a6292c5268a5d14ae343c34684490f29320e58e87490c8a2e643b2857710a22d347dd876706a248ec0a5909f0b8648e49208639045e0b1464188b10b0a40e2920c6f70df2298428e919125da47aa91cd23d05fa1cfc3ea8841125648e410d86390daa2f4a91dd23d2476086c31c86d5248224a45e95241975e208c6f08d0ea47b0f94524523ba47220e45d78823283e343e5298d0f14b948e6753927d0699486e066921b24472a8c556868d154d48864d68a94a43b2a0c2248ab6a43740e460dcaa3150e2a9c60d8a76a4330cdc84883bd0a324b8a90bc30924a52c7632287490bb22c7400f820f0eca15dc59b51ef8dee47ba81cd191150d2c7658e85d90c8a1d243b39039085a31fc1928b2ea0870b2464150398bb2410c81c520b8e9240e437b8d62963b19142ec874912062c72902c5a70ae2159228dc9250a3602548ce51f9844a11b436e8626a29f3e448a78398967747e48ce49258ada1d2c4928b3aa3f302540d9851b1e8947ce59d93490acd02ae34c80aaa3e308944f851e188d211b456d51d58baa21128e1cf77268d46b621991a5890e12da8d0cf9d26c5465e3a28436a323147454a4fa586c60bec7d24d0997c61c045d785c71b5633949ba8d08a30f) (ReplayFast.packedGroup 6 0x10d43d487cf2296003c5bd8753121e23c414a86d5274607d48a48017003200540b483e1120e2ddc3c48597086a1bc4010904506b60ddc4848baf10f2214c459908d0cde1dd47c4817f098a438a21ac6d5002a005c00c8377001e2dec3a98909175e2f8c0fa91492746011443c885311e61c0c21a909f0c8222cc5a98ce51b56078c2e38d0502fe07fc871443591e6003c5bd8753121207d48a48019002e00542ec843506572f0c4594295802a3ffc00b801907c2451c0b483b51c0a0ddc0078b7b0f9e452c3a98909175e2f8c0fa9149008a21e44298295227e480c2e18e8d0bc222cc1cb827919ca36ac13e817f26ea438a14ac1f52292005c00c8015008a39f431c8fff07c2451c0b483b51c0a003c3a08ae1072e160421a82791c6e057c0398295052e032482e832b096e14f432992b10b0516060fa9149002e006400a80451cfa18e47ff800f13c209b48e7938102be160499e86791fe2194a0b4c019002e005445083e50032005400b88a1001e2dec3e7914b0ea6241c5738b7712122ebc0fa91492746011443c8853006a39f43c58bcf0f1a1b542cb863922ce47ac2cd889b0fbe3ffc0b4865506b60bf471a8b0b0f8646ec8808fd926f624023efc019002a005c450800f16f61f3c8a581f522920c4c00486411fcd1f3e8a387cf1d7a23ca3ccc31d063205ec14887988f9f1f3c9d1800f16f6005400c8017228e20547ff8ecb120e2ddc3c583e511420eec3ef8c7d1a691f7e9d1800f16f620547ff85c719ea449a3e7d1470f9e23cc36c86c31a711f3e75e91468c9304243cb4475808e130a0fad14708ea005400c801703ea3af447e44758032005400b800f16f64e8c0fa88fd102a3ffc1b08759121e233c4b841f5a746003c5bd8019002e00543a9890715ce07d4450842586b6089485a41f5802e006400a800f16f64e8c3a9890715ce2ddc48788cf10f2214c01a81f500861e345e786ed06b60894947834d11461cec18082ff068606847e4879e83eb003c5bd93a30ea6241c5bb88d90f121bb400b8019002a1094480887910a60d6c0fa8025068230ba0fac00f16f64e8c3a9890716ee236460b87890dda006400b801510f200d41f68ad9044a0d6c6fd88f31a7e34e436a87cf10c61f7c212890115ce243c4678bb91212214c8f589490c4a2564324873d1f46147c1a58475022e011c5cf824f03ea423a324c00f16f64e8c3a98909002e006400a8901044a243c467862510a600d44228649221125262e1872527ae226a46cc017003200540078b7b27461d4c4838b77121e233c43c8853006a1e1c0d183eb044a1d7442b879e8f9f005c00c8015084a24040078b7b27461d4c4838b77121e233c43c803511b225243e7896d0f12068c1f587c71623089442b496d801e2dec3a9890716ee005c00c8015084a240446c89490f9e21e401a86eb0dda0fb43e34949801e2dec4848baf1ffe32649d18361120e2ddc4118beb0032005c00a8879006a2284a1683e518d2010a46cc425001e2dec3a9890716ee243c467861b002e006400a804510f200d45fc88d900861e346e68bcf0f9e1b6c376859711e634e43e3859b23d6226c2b1811d0ae63bac9bc48d9a746006400b801510f200d411283eb07da215c3e347cf8032005c00a8879006a010c3c68dcd179e1b5436d86ed0b2e23cc69c87c70b3647ac44d88d9129110960078b7b27461d4c4838ae716ee243c4678019002e005443c8853006a0d6c1128857084a1cec17a82fd06020bfc3d58fff11421bb469091010f9e1e6c3e383ed02160d323e7c425001e2dec9d182250ea6243c467873b0c4a19262348b52884b003c5bd93a30ea6243c467890716ee089442b835b084a2b9c4848019002e005443c8853006a21149478ef70b8a17442e783eb1a6a19243e387cf0f35215e60b86eb09da189a3e7d1eb2746003c5bd8753120e2b9c112835b06962ddc08391010ade25b2324cef7162a3bd43e34425801e2dec9d18753120e2b9c48788cf0e721f3c324842519e51f3e39e93a3001e2dec05c835b1a9d192632487430e82003c5bd93a30ea6243c467890716ee215c479873d15ce186c00c8017002a21e4429803516221e2460b878d0daa1bb41f0874f06b63bdc73a87c711421e6c6f28f9904a61f3c7ff4b11801e2dec9d18753121e233c451c73d0e721eac3c3928e8c931ce40078b7b27461d4c4838b77121e233c00c8017002a21e442988a323d63bd429285231622166c2a486489623003c00a80170032228c8f585230a4a2dec9d18753120e2ddc77a890f119e1ce443c88530f1a2d4c2378ddb0c4a067c78848a3802e006400a856b1d15215e6cb93a28ebb241c573822506b6243c46786230e760d2c1a3819f0b9e189c8398c3b177225fc08781131f922bcc8538aea886b006400b80151ffe3814588816b00de0efc704441b913e13343db8591051e228a021c00f18c22dea01fc94923d5003e8a38043187247ac0078e7b0eda44041b493a31ffe1d943a491491a362d4a007cc3923d6010c00b8015003210d4022803f17da1da47ff836d274644045a98d1b2292358c42b889b22fa2474007403f9872005c00a8019007e1d2445b8017002a006421a909111362c048eb9376808730e48f580170032005402285770afa24048808b5300861d743b18e971ac622cc9d188570892106c183810f06b2)) (q (ReplayFast.packedGroup 6 0x13fc38194470126384c45c49f99a320b460438b030efe15ec8de89f9160108ce1688232a2c729344ff8a4b143232145294407a43e101c8fa514b93fa00244ff514986de1da25b8ca09154a2a1c53b8a3b16e2288a82eca4320ba28f28a3c311150d44fe18591fb1ac92bb62bb8aed0ed10cf6361833ca213250451c5101a4ba04e2662ccc513f5437639e873914ee288c504894115490cf6532833d0c8a484c18850938efe4fd429f4fcf954629dc5118a0914a22a1ca2e8aa48b03160451c4db5946229345298a191f9e292a1e7c09501261c1a19ec33d0eca15f419e91c70ece1dec5f0877f079e0dba3e9c5e311711b465148a1d24ce288219ec77b17c21dfc6da83cf238e44443558683258619dc8ac87491b7e1d2c0089093207221143e988cb161a29a452f86d10bee0cf47c950a78196023284fc5c714d5424e51c8a8514422a5c54c93ef15353ec67d88a3ca1232a1c51d8aa3141229dc44c8a22a11b0f94960505d946a431451b487584ba207c43a84bca09b01c48b74b7f96fe43dc5f04fff94521a3451245d188ae185a0edc5d1108a076c3124d659aca18d26b4c10f06b235a463846cf9d5a1b3c2c34fe788fe424a466c01f0bbe23327ccc6111ddf115403a4d5f8bb2357a775c3091dbb0c2c0464e5f861603b419b48e581da023223ec5d91e12397c472847d25593b1610d893e9d3f0dac2be8cce9d2f10b472f4e9586d6474a746c5db0d523bba745c18703df104420b82c705dd047e08f92f303de0c3e187808c97f7120c8ee8bfa8ffb41343fe4e7d8bb618443098393121a10bc27f867a9ccf176c81287a91e120c3c22b808c9c2304ac09680af01c924fe231863b1dba4ab449f46f38de61bd400a4e09a31a4082702c7491d8920de1a9883688831e5c2208af8906f0bd46218837161137ce183839c9bcb1bec7334dc794fe2a0c53c823714f535f61ce8397035a0fda6b1c087150d353e2bb91e70a7e3f3469cc0ef011934d617a8d7c9a63176463f861309b6018a67ac27527e131a637683e70f1530e600a822d238a1bf416b49698b4e25a2617c5e308fe157e85785a5246a157c8574bf98c2618441088bc388b201d25d0c0f90a7d2e0e36c8a0e96f70a9410a48f3921e241c4788b7711e52d4e3a48b4c963f442c4b149e18e860cc24b8c3f1072d25b637d86fd002925268c982cd12030fc400a48fd920e2ddc61d878d07ca4b1a479c70f25f123663a2830906164eba047c6d9158d0236046808e81231fdc0dd408f8122023c00a48b382b21622450c6ad0a321cb244dd1c107e2104a44cc0dd04020d4c17a8d2f1706386243cc36d1be5214e2be8bf48df31be437b80148fbf15fc2dd47cfa01a499456c470b942e3aa41128dd08baf178458f4581940e288453a8a85190a2a5a277c2fd149d130607c8074886b2ddc5738e750a96400a201cba120050f0e0fd800720a60c640bd8dc6865700e401d89f0857f1e2415f878c852b191400442799d7a1dfc1d08d8f10662e3c4188b0d01ba297c22485350ef61ce4698421389b614f20facd4b17a505a61e18332808b1b6c55440438a7a14fc26d863c80430da452f8a0114c2286c02383511bee298c44a8899113a043c5f18bb910da1fb409480cd00420c1c40381f300864444536404394be0944126822514d200fc53384490e163e0201fc7490bb21d1a010cdf7113a21045008a63021e4a8a00cce11151100560078b7b0f9e452c3a9890917c64e8c13c802111e600fc9628d35008607d48a485d9002e006400a80450bae1904974404383ea45240078b7b0e9a130201fc02111e609e40078b7b0f9e452c3a9890917c607d48a493a3002e006400a80451cfa1b5436c86391a72190496288b2806b163434987728043003c5bd8753120e2ddc10987890b2e05a401f87cf229609e40078b7b0ea624245d78017002a00640fa91490bc205a489f86f1004239f4022863b0426010c1f5890716ee1e240d1859727460d841898b8510f2214c01a859911362b6414a89010b0619a4064906b0af214f214acd15193242c457c4169801e2dec3a9890716ee084c3c4859700860f840b491470032005c00a87430806226a109c1f5229217849d1800f16f609e41b087cf22961d4c4838c3b15ce24245f58baf17c6005c00c8015008a21e442980351cfa1b5474a90d923d6437417a8e35052a084c6d887af0402098418e8af90f6e1eec7ef8ad90fb2409c2778f2f1d3e038a109c2790daa07d48a485e1002e006400a80451d2a003c5bd8e7d21b2084a14ac00f16f61d4c4838ae727460d8417a8e3523d643744848019002e005443c8853006a1e1c2788ccd15b2044c2a588451f4e084a13cc169001e2dec3a9890716ee07d48a48017003200540228e7d04f21e2c3c686d50b2e18e444d829511e60cac746913e86571d048e787252076194a14ac00f16f61f3c8a58753120e2ddc13c878d03ea45243c586d50b2e459c8f5859b002e006400a80451cfa18e40b4837712122ebc5f193a310f200d485481511a72212c32088b319ca36ac0f1817f03fe0ec213cd14702d23ffc1da80191c0a003c5bd87cf22961d4c4838b77121207d48a48017002a0f8414a86d50f12165c21a87410c5a0e5c44d916311e61c0c13c8fc5065510d63e7914b001e2dec3a9890716ee0a5436a87890b2e00641f081691c0a) (ReplayFast.packedGroup 6 0x241c5bb8baf0a3a00ec3d3827114aa2afc4f3830ba18e3b8c8418f1b1d9a375a138c757120e14743d38909170a30ec48788cf11e200ec36d8b7d1a7e4104858870d03460aec3e1887f12fe143a12bc96f04ad008e06580ff002e1ac4354811f1fe205b4341802312de26cc12bc9ef15922a3c5638abb14b2328c3ba8773075216343db8755120e2ddc6348a9d061e3b346eb87c281973fc4918859f0196161425981ed82ba0232011c01701fe008c55e8a8b1946005c3588abf023e295407f8abd1fe205b4771908316be259c4f389ab16ee2b9c56f86df1d9a3a9a011c6b101fe047c7f8816d0d06008c5488a4d1526255c4eb81818eaa1b6c4848f89175e1dcc8418f4680471a0c35486b11fe205b408f80ff0045040612c88e50665008e08082fd07ca008a080c94b1396296c52e87550db62424487890717d223cc5d788cf16ee3c0c3ba8ee30c4e26c43c540ef819603fc00b874e819703fc00b811d0d6a047c7f886b30d52176c2cf92490b0a18f40c08ff3019615cc8f140ed8012285c99a8a3e8197007c59b88cd03e6452c972906d22b23aa4755890917d634bc9b040178d621aa407f811f1fe205b435986830bb6032c07680ef096219c433481ed002e0aac11681010a8e167c3a690d90b0a0bc4737863708ca06042dc92d90c1615cc0f882f325ca41b49978ea91d5624244878907175e2fac478886d16ee2b9c7718ef72296095c8018a1914964a4c5184257a6d200e40838257139628645258a31008e34bc24a843d0095095e7698009014a271c3cf4101802e08b400f8ef30e8607c4305810083db03bc35a918c81df032c2ed80ef24924482077c271039903b60658ff10bb6492407688b31906005a076c6b524923fc49c680cb003e176c8c686710cd2005c11680ed0a7a4a84835856b0ab23bcc31c87430c1607c2076c5db254a183c0f681f081971ad408f8ff10bb603b49c69249024202340ae80ef0b1216142a18ff3231a4a9447f8e890e86032a090c4b308ae502a076c0ff0d6a047c7f885db01da023403384b32026165c2cf932d0b12468437e81850302048448b92a50c71048608f86b50bb612cc0e691931fe21acc232812104ae296c5488a9f065239d212bc2c30a0618bc3a18d570eae241c61d825718b60c2a281c60b0ea60ce480e89071876095c1b3830b94c6312453042579da64b1a090c42d023e176c12b8f090c6239b2076c6b524923fc40ae858501fe1ac4354811f0d661a0c2ed81210c16140c07692e5219629ba076c59f0b2e05743aa8909120e2ebc5bb8c3b165e0c2c0768e5f01960e846464b2fa5b241b4597851d0eea31c41d08e87038e3952281c6a9023e0d442818ea925c9140e185912a824305742c285a30b3e165c2818743176603b40658121038e316c0c6923d074233e45678c8c99f336045654c8d8b46167c2cb891b19192ece78492e520da4b5c75484390a3a1d5c0128909020a2e145d980ca965f28e452783e5074e3602281c7470a060c2c23292e520da4b5c7548c4881ff1ad47f885db01fe006c00e815d0b0a49246a7859f0b460c443a4864311fd03fe35a85db01fe023403384b32026353c18887490c8618bc0e640ff9fe233e407f8b2f062203e433b4b2f8612176c5974cf98d6a1acc2ed863d0cee0c443a4864303da1d1a641d1c5039903fe35a8ff10b121614924918d0cd2167c00a8c8306224e3407f86769907007c116914481ff3fc40c392490d661aa407f857723e9047e9fc85a30b423fc40af80150b1212cc359811f23821ac42cb8c8314e132365508105024200948ed8a9299071a0c2598671061a0e7c1ce83e11b490c3e28e87a6861b0c341874b158e721dcc29485f490ef0b1c8ef457586b6243c483875d119e2b9c61d911b19e6045439c873b162a21dc71a87c6811315d40448c8c8ed7013c874408994da43ec2bd836d01121dac86b8fe0811339ec3a58a9d1c2643ec21c8a7f0aea2aec55480c9254a1a0c55986c919f202225a8c74b06da072c45b8b51190543ee2bd853ca1af4a945544fe19fc239ea78cd06f1e31384e2bd8e129fc315d432640898192022487d4f19811243ec33c4ef985ea17141a98f18927308944068839119624a41248ef71272215c8474e1396062aa22baca6d0aea1d241b68ebf13ca2a3c93c8ab314fe15f45f68a431456013c1a990e9019a2e326efc8c31e81332e17a8201199511f623e8ef9127d27963a489e48aeb29b42ba89bd86da1d243b44119937a18ac08c9234991b0c445544b019bf62c0465d4b258aee1db2580c59708ca3d124fccfe10bf9240e37c863891b350148be47e98e8a1e56184913e80430cf44fc83110e92021c010857d16b61da4627836d0fd10fd62cb8df6846342a453540218f2a00744fc83110e921dec01086430bb2323436291a51601008619e89f906221d243ca801d0462021c3f488d90ef61dfc1538b79265a240c7fc83f50b2e48c40104231867a27e41888749010e31f43bd86831bbe1dfc40a83f507420f3459385892716052c3a392310b2e456411885c321ae1e741f28de1108e208c460883b12522c943c885f704023eb23cac9f9062226f43ca8749010e4e543ca8b018b1206143bf49bd8bc6179404648b980e2377c9c247958ef60cf44fc83110e9213543ca86430d9a0a9c3bf4795917226f43ca91a49173)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83c6a74c7193221d242bb8c70963b39c4046488f9322223c52685770e922c74638cbed14912f962bb8bed22262e840d484f589ae13d25eccebd14b92c764478a4d0aee26445ad8a3122ae2c7452e8d1914a12c764c8888f149a15dc3a48a190ed20d445ad8a5314962fd44a589cb22aa26ec52483ad02fe2c744ff8fef099213145f28f40965f15ec4e04ae99a76231a447cb2f1492223c40a8a5c911f292c5248991165e0da44f28a5308921d2450c939913fe011c1628527216649cc5278a591296272c4c7915505722f640878359111e042463885e115d131c64308fa7179a37225ecca531496295c78685c7161a30444908dee978b3bac3a341098212034c5d9c535225a04a2597c527132228c45978643176649cc8b18a49137b15f44de4bb393222cbc32287490ae229442cf89850b6e413417884d125cd2cbe5978bad149d2cbe597857d16bf28c44ff80dd0a3a151c2939159021e28c41aa8a4b13221d2450c8db5008e1764762895c965f147451885271492264473d8b5b22c52c3e2cc8bc49323264489e47ab96121cec3d54af58c8e1d924c8ca49161e26442bb8af517b12c3e52a8a19146229244d889ff1322292c68d8a4f1e3a2bd68eb8a50959b15ec77449e78bba02324d8c5771d7e013c5a84991a27a15dc52889178a7e4d448be48ff94ba23ce0788a5091cb07ec31e848a916723145c78d1090ef2c3c3aa469b8d3607fc7c041a7834e46723b0c58f01b63292338c75712122ebc2c693211729192604c939e8c7b1ce439e8f2e88833e9c2fb85f503f61102305cff117f117ee2b58be70b3e46dc95945938a7e03d47e686c523ce36cc07545038af214fc27bcfcd01d513d617884f50b4a1582059c0270165101e1898acc8653007c2fd430b8b4637c20aec30902b905ae77e802081e33af4010408d81e202320adc15b011905860b0808c81cf039c04640eb81d60232074c0e90119059e0b3808c8187030c04640c181820232056c0ad0119007600e816a8037006c0b542ef945e2e7c54142d7942a28bc5ee8a8283130c343d440cba6462a4a044ca3b00122942031c08914210136511804d15490116065801700c61aa451d8aa5008a1e2c495883b14460bd477340cb8312140c18583e10196018c00b8ff10d52072419486b50d661aa42ed91c10942104c78482ef114e0b0c97086808313032c03180170d6a3fc435986b10d5206248e081c903de1d8c16b418987c206240e481ef08261d8c177809723e906260c48593082a1d8c20385c109ee16ea2c9c2ef012e024c17885c10b7a15c42d64503809e0f840658ff1038a0db4208818b21d10ca68ac8d2b14a10c2e0658ff10d661aa42bb82d783922bd20fac27305ad06f651d899114a1060650083591435057610781f0824335cc736808c80c7032c03183070d6644747f886a906d230849fd80ee81db183c2a140cb802e2992031c01714ca1acc8e8836900c61ad47f886a9169a182c745833880c71d0c00b8ff10d661ac4354868301da018c30792a10e864fec06591d101dd047e52e8aa1145e35a450a40ef882e21dc20840cba47a29c407785970b7a14240658aa881df1d2c3a18f691b0224ac1d088971d2a37da076c74b002e3fc435486830bb60da43b0875f17422aa406585090b6e17044668e8f037a16b2065caa50db607d2011c5db0e9a1d1c7378edc802f1ac408f86b51fe21aa434180ff002e032c011938d024249240c0830b1c12005415580ed148a2b2c4db897313e6296c55e8a9f1502284c68f86db08de247c48c88971a4a2ddc61e84710c4e20446f687cf03ba1922076c02301fe1ac418586a91fe2047c00b8121271a060434180ed011a05742c285971d3a34fc72b40ed80460c2c35486b11fe2047c07f80170242032c0c0868301da176c077874681db0bcc96b8ea90ea6395c484890f17d623c436d80ed26d241044c7875d14310c2e08f80230242032c07f80170bb60c2c046874f1cdd0c2e3a78d7283031a0c5648ac714b21d4c4848baf1a3e1dd45368a430742072466f8e731cde0232011c0ff0d52008c0c08ac704af0d6c5154181819603fc00b811d0d62047c7f8816d0d06176c0c08acb136e25cc4f98a5b15222af454f86db145a095c13883290f1224a44968baf11e2420c386851d08e6164c2c6909c84e3431c16d8e0684af2a7c28e86db136e11bc6b68329218e088c6a64181819603fc00b86b1023e3fc40b6818114aa2a2c55f8a9924b6259c4f389ab1212241c5d78b77061e0c2a0c0c1811f0a266a0c0c6db192e06048798a5c83031b6c0b686830eea06044a589cb149a1d4c771890f120e34fc4788b770e1a1c3c69e878a83031a0c3b986db210606042628eb883031b6c0b6868304ae22240c08e2d2081095e36d816d0d06256c4ed818195f21d4c086c90f120e23c45bb870d218e1e246ca878a8047032c07f80170d621aa408f8ff102da1a0c011803b04ae06041388aa112b6276c54f8a99149e1d5436d8909121e241c5f48baf11e22ddc0528ee3210604320c0ca91149a2a4c4ab89d703022a2a138c6830d521ac47f8816d023e03fc00b80cb004600ec12b851d04e22b2c4b989f314b62af436d822906521e244958929125a225c5d788f108be3b8c8418af911021c34239850e865327cc4b9859b0b321f0c6498fd884e31d5c4848b851782) (q (ReplayFast.packedGroup 6 0x2566a7876f048237243aa890716ee39d46f78be90daa0fe43a8809502ca2b849d883a1073244cc3a28743061a18fc219901324b10ace47183eb05fa1e2c6f786e905650fe66e5868d154626d43b782411b921d541fc83f1002a241c5bb86f907c21e342cb8683019213ee28b8bd909f633e26e5c9b51ffe1dbc1208dc90eaa241c5bb83f907e21be400a83e11b961e2c573890f1772186c38489eb0566375a6e5c76f136a1a0c6ec8c9f244612045ec42b39562300c4718221057a0acc39e82f5049e07cc2f98c71008e0ed45d883671a420ce484c8c9687f30f844da8fff0ede09046e48755120e2b9c5bb861b0e1237bc6e589af13d60fe4753822123750fe60c783f89b9737bc6da82fd07c21d541fc890717aa063c5bb8ae7186e2f3c47183ab1a7537263b789b50482186c6da8709055637241f083ef0eaa241c5ea8b7715ce2f3c6f782fd1dee34f402883ab186e375a6e4c9b505d2024c04b876f04821a0c3aa890716ee2b9c6e48c9f0e9a372c1f688f30f1a31c499285970a3246a491191d1096e104c6f685b503924b9a6f7ca570d1a294a6f6c30717960e5c3a3826f0bc6059a6ebc9af2375372e6e48c9f0e9a1dbc4da82410eaa24445ed890917d60ba4155809318063ffc6da8683264a14646e58d3d02da223c03a8c71078e06ac2098367037216cc2da8bb1233e011c29f812d01b6325a6e5c9b50d064c9428c876f0482024c04b8c031ffe372c2cb91a9244612dc2c14dc98ede26d41208755120e2ddc17482ab18063ffc6da86831bb24c9428c8dc91a7a16646e5c9b50eaa241c5bb890f10da0ba473a8be920121b9c5d88a5703964f8a6e4c9b50eaa24445ed890917d605b4447807518e20f1c0d5841306ce06e45d8810f1ff536d63508693156136962d285a70029368e37c8bf70c712d6e3978e610e0d1576557868d1571004e4da855d0c8a004a2aec76f191a15745d88aaf1b7e3ffc1128b5b19f742cc64f810f18062504237873d1fa12d6e3b7855d1ffe09045d88aaf156231c43c98b5b193e346c6014b5b844a15dc29e89251b2e041467d455d8ea21dbc6708c8d1362299a228c55d0ede1a0c4da8ba50026338460185190a122ac434989e312c61cbc1208fff009e0bac03a875902da243c84b886d10b62d6c64b8451008e2ec42bc903f036643025adcab10d2605b464f89b518061dbc1208759120e30ec5738b77009e14640e1818f0a3a2d6c5d88d7318e200cc17a88e31a7935ce1b391d101e641642084ba58df22e946b94b5b86ba327c28e8ab10d261a544f18963134e1d5c3b089070f6e2ddc61d830f0aa234f40a88e50802715743a48e7b18de2ec464b89b5058a31c43b7801316b61bde043922280273ffc3b78241193e147455886930d2a278c4b189a7074e0bdc8258013105620bc2c78af90f4e403461b455d936a1a0c37b84811ae6070c6ab8da30aba16ea6d1c76f0e9a151c2b292050ae633845d8835d031e278c4d38757120e353c5bb8ae721a6294c9a382fd1cea13c471a879e8def1dbc34189b51aae48cc670874d0ad242bc2b986f69aaf16942d38d728def2ec44da86830dee06cc2d28d728def26d43418d570dee2e926abc9b50d06355c6b9c6f9002a0ba43974d57820a0d743ab89071a9e2b9c869900314a5353e3b792229a9b0bfc8ea404188fe12043a680409a7b34ec55886a326a534ee34a868d26992f6628b930d0b4202042518bd899f3137466fc08117b3506c03a424184823ffc5ec835b19c132e634686a313d6192455c45518b36154264fca9b0d1a2a5a5eccc9f17b24a2c1628b871919327e1208fff06a631c264bca8d0d1a2a22601ca7d0d1a29e2120ca2f04820d4c5234241945e2f64945835b19c22e1c1628a93186a2afc5418aa108de2adc90e8c97180608e41208dcb2639325e46588d117c621bc5b5824509293236188922298e34a9c51e4bd997b228bc1ac8a1497b33ffc1ac8bb1941e1a3450541aba3a2104420781c9018b0bac03a401b818a06ac00d40c5818a06ac00e47c18ad612042b040d581aa1f02375c7b70156080c2fe452d982e1bac29647b380be133426284411e821eca5afc4490e7219b465b8201040607ec79387b10f6e13342638539093203740244991832a06ea47fc75317623262479c35705ea3bda448c6eb16d9223e17a8357075e38c456b488d8be2436a0cbca49032e22344798a4d1322292c3218a5308922d6c52c888f0e72327c47f488d91e629344c881971496190c529844916b629644478531111a2c347868da317b1065e4c8874914922d344798a4d16be27fc5d68a4f24fa49cc44789910c36272c4c78a3122b203741aa8cb9110e22445738c3b0fda20d44f88d77213604a40cb8d3503a21f1c11d848c96bf39ec5244b5b94922d7c4c8864511e629343a48b4d14621db45ad8a1906da294c4ff889914952d7e2be8571149e2644162864511e62d7c52648f391e62922609c57717e923ce47989910e92304c3218c6e982731c45188a5d191a27fc44789910e92294c6098a590c8a1d9c78e8a4b1432455c1a89159008e49f44e6821b0bae295c3468c9d2589304e5298c711432455c8ac8c8d13fe31c4518835f14ba1a5c447894b1396263c3b98c13123e0eb41d788c1105e17f42fb831d01a2409c3db8447149532364c887491d7e2922641c6130422) (ReplayFast.packedGroup 6 0x190c7bb86c9247e167c919855708ca3eaa059c2450db24c3c58386430d9202cc52c923f010d02ce12286d900c629fc9878a2b008e2c1c3218f7727564a2c364923f0a8e1b644f789b30b8e155c93c8449196239dc43088c5161a0c0c5c7886f12423174681877520fa02ca122d30f0c862c1c7bb928b0d921d245608ac50dc21b7c91f8557048a283c4de8a6a848b021c0cb8a7d089228a44f5896b135e011c27d8a9b0ae2167c9198465092a21a45f1824517da37aa27dc449199214742c6858f1626247c46084fb0d361eda589c51d1fb2420c3e184fb1d9a166c9374b079e0a2a9a56ec57717d9279e1d38d8e936b112473b499d8c863b42339c74b0bc21d1c7758795096611fc3399196928b1bc433d48e791ce4bcc2c2858909fa0052473c1651625204636c88de8fd70eb483f8bfe800f038c0038d008c573564775451b8bbe279a25cc21b1bc904ce08c85710e9604cc91985670b4e46746e141339b861d2c78e81330232444c2168c8b0a3601c431584b8805b2b240168ac4897338e40618746826704643a58be4823315c43a58c4f186615c43a58133175a1fac3b489450232204425c8a33052a065a25cc5710ef60b44916922725fa11fc8578eb5086e169425c48118ae21d2c7f981370b8213d488947eb986604cc3f5819725b2002408647eb8ae204cc5d6864d023215c497e847f215e167c53241338ae21d2c3b2874b0ae230cc0998be714c904ce3a585710ed204cc3f585970b751fae6198a3318661d2c2b88643020a1da41a882f51d4a24ac41d834b253629a23e0c0750b6e135c29e455b8d061dec9454545907a233c9308aa68a2b28d44fe9109142d0f4e0e18014864746f42a28137230d09165f183d314c1090e1a9835913f906f650480dd150d04368b5874d147a290c34b89c71316251c1bb85152832156c086915907ca30cc3b489fd146a0d447cd8be3170a06f41918a36837b0ddc8898dc320de03342fd81bc821b290c28a855b147a1a5c3ba83ab133a41f48b5874d142e29140868a17146a3aac2938697138e251c484890f17c623c44368a3b1fde3e84264850d08ca17f438b8243092504365228a43147a1a5c3ba83ab133a41f48b5874d138e262c4a38a370b1a2be451d859f0ac228d42328753089224244878907021a2f8c4368b7715ce1b8436f8f81196e125456c873b048a3bda2adca3d0d2e271c4c589470ae229143a989090ad615cc5f18b85146e28d44fe8323996e3f64191893a8a2b247c5ea85150ea615c45224515923e2f5428a8eab148914565d7837722d61d348ac83e50ed20d447cd44fb9182222c2fa85350647034c813424197c617d421c9112835301c428c81a88027004c2ad40958e9615b45f640138ede0c8c6708095191a1dbc4da832319c2145404a8dbf0e12004c2bb868d0d4626c44d78bb11ffe090411284fb0def0bd41008ef912710c8e1918c028abb1a546fd8dcd1e6632ea191c0950ede09043aa890f119e36fc28a890716ee14b4995886d17723ffc1918bb1136a1d446da8683008e193c2ae82d905d60ba474d824f04461bdc39686d517d21e2c40881a31a7a01443cf46f7851e142428c85171e9a01d400a85f302da063c9a6455d8eaa243c46780951b7e14544da86830fd61cba28ac0950ab90c8e1918c9721821a0c4da80950396165c1918c970af21d443b7824117d21b542e085790a32145c327804f0e5e0bac1748075002a06cc81f43238a2a1dbc9118597136a1d4404a8683023a168c2d0801505d21d4c3978323120d14560e589b50ea202543418753120e2ddc6a7811d0a2a01cc1758b5b0e5e4f8c36a8adf1bdd145604a8753120e30ec5bb890f119e242462b89b50b7a16ec28c857300ea327c7c2926902da14741878551197113ee67d8c7088a30bd45db8d8e812b1dbc04a8ce108a2065c4da8c130ded11464da876f012a33841f2845110a62ec2228c76f012a33844da82c518e20e9c6098c970c8a1d245838b99193d025604a855a87f31d343e0430b821e167204ac76f061602541fc82410ea90fe60e189b50daa241c5bb8adf0f1237bc2cb82b38b7a070c391851911350256185818f012602543b7861b136a1c24341872d0e5e3ffc12084510a320bac3468075135e27ac3aa890f120e2ee45bb8ae7056646ec1f083e51bde47040ab8dfe86171a0c4da8ba5012b26d43418dc91a9e032404a859709f60c2c55886a312d627ac04a876f136a3ffc1208c030eaa243c5dc890716ee2b9c6a782b307f221b44848beb0ea2186c6da8709031e375c1f28def11ce31c49d882f5075e080469e8f33063a16641239185019a327c7f98c96861702542cb876f136a3ffc1208755121e2ee44838b7715ce353c15983f912122fac5ea87511b6a1a3428a818f15ba34f42cc86e7193e4d1c0e1830b1c7e239c208811b06e52b764478c7111ce37bc1f282fd075630da473c16515c1145604a8597136a37246a78683019213ee37c84fb002902563b789b51ffe09046e48755121e2ee44838b7715ce353c159868301920fe44848beb1b6a2fa43c68e7507da37bc04a86950d1a1b9c9a6816d111e31c41da830715c20e5c0b28caf002a2b740b385e50b5601d428a84a309b902563b789b51ffe09046e48755120e2ddc3c683ed17d2243c5dc8ae70566186c38489af13d6025400a84df11cd))) (q (q (ReplayFast.packedGroup 6 0xa44118de1152226dc7f98a9f2676043c41f8bdb0ffe04ac233819115e602423ebc063145a0f5e5f58baf074e1ddc1eb835720360bdc2f7800700522ebc1d387771a3e133403e8845051e2fac658831a87af001c5d78d1f051e0e9c3bb84cd00520f9c2f78beb05ee50a41b0831b2036441c65887f2800f2fac17b83a7063e009c1f385ef10462ebc68f8777099a05f400385eb0fae1f6c3d091070fea211432d83d68fe72ebc68f882305ee21141f2865b1fc91f6e17b8baf10460f9480847d797d60bdc1d3831f175e1ddc0be8d1f1b5e17bc411852b016a1f5c14290110706066c0a987f30fb22cda3ebc0b50a5605f426680270f421f6c59b400797d60bdc1d3831f175e1ddc0be80271b5e001c29580b50fae2cda402c6f30cf51f5e5d783a70eee347c26685ef10460bdc3eb87db0fde1e84142901107060fa40a9400797d60bdc1d3831f175e1ddc0be8d1f099a009c6d780630bde2114003836301a226dc55a90272791001e17b8baf1a3e004c32a8beb074e0c7c6d780630626001c9818ab4800f2ebc1d3877702fa347c26680270bde208c17b87af09161e843df87f50fb6207c0038acd26dd0f9e1f38527175e0e9c3bb8d1f099a34542f78beb100a33e40148ccf06c24df2667c80519f22ebc68f8697074e1ddc68a8e2b1046333a67dc5db1dbd20161bb831300c61c2497243e7975e17bc0318cfb12e61c245488fd9102e1fbc64c83a70eee347c4118beb05ee001440283e7063d33ee5d787091a3e1a5c68a83a71c561ddc4118cf9000a333e4028173202a333c0e98595103520160148baf1a3e1a5c1d38777099a345471585ef10460bdc3d087bf00fa1fd4402881f108a081c66780bb03a64dca566cbaf19320e9c3bb8d1f10460bdc29580d7108a054c0cd8acc99f32ebc1d387771a3e133468a8e2b0bde208c5f582f71b5e0c7c1b1802702fa1e843df87f50fb6207c00383e78a56035c4228acd07ce0fa47eb9000959b3f946158acd1fad33ae1408fe4999f0e9c17b837f202a0adc1404cb18a563fba56dc9b712e62b6a4fac72d0e5e18dc31a8517059227d2650c06317d62aac5119429154501f614791ed00f91e0689c853c87af0df41c1819b1ea5018e5f583a705ee018c2bb878107ae018c2bb83510ed2013c5a88c9487af328418983d69943018c2bb8beb074e0bdc6508cb114ce191c3b68351221932c66508beb1962286a650c06317d60e9c17b89b1221a325618982431fd1187e4ce861f1dbd2cde1aa80e280c7325418887490626018c59b8a890c862f962ec8bad08f92cde0318be5192a0c445f58baf26862a3c3228e7b140a33ac1af8a1e80c72f9464a8311175e32849a18beb166e0bdc1d38f650c8a018c8258a2a99432f9464a831117d62cdc4f28313194219140a24ca193ca39ec4f38a0a966f0e9c17b835106da2d1c18d8ceb03e6037450586430bb22cdc63f4be5992a0c445f58baf170a29845f2934314da1914650876d06a224d450d4ca18ae215f452f8a631e4628025f2ca610622186c5f58baf074e0bdc1bb8a671e4217646508a6d1a3e38ac3418be514d53286702885306a232845004c9594ca333c64a4b37966e007c74b4ceb874e0bdc18d8b47062624d478f8f92999f2fac5d78ccf06da39ec4f2864515464d0c5544ccf99d62a1a64ac5ef17d6333c5438aa3154a299464a8ceb93ce282264ac95f150e39ec6198647207232545544ccf954a0e9c17b85c5108a2a1c5118beb17c60804796831e997317844a24acd80fe054a2f7c9cf0bde275c65c89f3013a027c5f58cf9199e2d1c4e1820113c6191c78e8acd13b626fc0878ceb267533e667c80cd13de17bc4eb8cb913e62fac5d783a71a3e38ac341869713d6278c2ed8cfb168e07cc76f89de99f70d544df857b0a7d33e65f583a705ee0c6c1a989c2999f26c41aa89be99732fac1d382f7197203347db4cb98bde275c2a1843906ae32e43ab4c2788de1b8c6134cb9921e2076436882c8bdf2ebc6a9852717d6277c2f789f306221d2440e80dd137e15f465c89e315ea002265ccbeb138632c61a98934903b149c188807b00f201dc02a805100a60e9c17b831b063e0d444f389bf0afa333c9a68201138517be40e89c280fb17bc03e481d975e347c03c807700a2208c5f583a705ee0d841f2831b1fca30ac06b852b02a621143fa881d1fad107e20f8f8e8c33516430c4c9f9f72005264ed2b51e7e162264bc75316df2dbc38b4c8d8b960c0e18188f8962f1d141798b16991705dc0bd812c8abb1a4c2ae4c718546062c03a4c578d4232742254c4f9a7214fa61bc30d0e8d300e1068074826304c44924be599b626725ecc0eb0a7d2ede39e89409763070c44d4b8f887245f2589c67b0cfe13fc25a4b0396060c42576c6431759025e04b92ac8a03140431c4323962602cc1918ac881672bb42ab8b1301663eb45608b8f00c60d5417a80dd0ede065c72292b913ce0f944178c3681672c4c987874901662d345364b1381664c3c3a48b13169a3dd25c7c087160d2c4e57686d9154e021c9804aeda61e1d240598c6e937b178c2f2808c8647008458342458aee1da46c3877f06462bb2059c0b300422a9c05980211e0902ce9878643160e3ddc12286c925161b6453f80b31cee112491f8a8e816723144378b07048a1b640598a9d261e28ac53f8063008e) (ReplayFast.packedGroup 6 0x14c03d805500f2014403b800f26a617cc1a989cf0e92028405185ef13de0c8c38988ef1182222c6b789e30c8631fc73d8c6f175a10e44df89d7177a276a2f7c645013a027c73d8c13137e275c06e812d0fca17bc4e5808713bd17ce03d807900ee015402886831a76176483c4219843227cc658821913e6003c2f987f311cf0b144f747f38e120c8c82045f38be626fc066809d013e23bc3f38359025917ce007821913e6014c03d805500f2014403b93530142028c1b580f7058a274c4eb89ef06461c5447788c1218a278c3218d30866b0d945f9809d013e0d94096421980a6015403b807900f6014410c934d001e17cc4fb833526a61fcc1d08331019a239c4e742198be627dc19a80cd00a601ec02a807900a201dc0079353013a027c2ec89451a620d443ab8219122227bc5ed8b39025a03cc4df49458142028c32089ef0d0e325a473c09d013e0d441b3875717be26fa2f9c5f3066a033404e809f0ea624445ed812d137e2cdc1988367139d17ce1a88b3706610cd619a89f71f1a273a19ac335137e0d94007875712122ebc029807b00aa01e4028807726a60cdc1d0891b1c561a0c2f98012866b273c1b383348fe73a843a945f39e9627ba193c0131a81003e050809d064e003c4e78b5313e60d6c3aa890f11e22ee443685f3049e086c31c8465013a028c80b45f38142028c36a86f10e2a27ba231c10f02550bb67a581f30931086605080a309321d540f9890f0c2623c460c400f85da27dc050807b00f201dc02a80510146014c10c89ef001e4d3434b8717138e003c477880f06a6430a1cecb6f0ea9003e00783270bc2184c00b89de8433003c10c8f4913c5086610c89c70bd60e743a489f306c23b2c5b38e5a873b0c9c2f085d70c5e07aa10cc6f1138e0bb44fb83270bc201ec03c807700aa01440298813269a08041ce8219074217cc231821b0bae1d245cd89f28be720342f789cb15fa0ee44e7439d80a6015403b807900f601441938813269a0bb44fb874310a2175c598843304360c3423189cb000e203210cc05300aa01dc03c807b00a2204c9a686f1138e0bb44fb85e10432086c231880d0bde272c1ce867b1c76057c4ef44638402028404e824a84330c9c378800f05da27dc4e385e10bae18e40f887490cf62cc44f986ad1c76463c21981ed051e239c4e5400f938e178403d807900ee0154028805303e624343f9934d042e086492a81e903ca0a94007894513dd003e17689f7064e178405080a30d2e17cc4f987490c6e118c36a86fd0e22003c4768063139e25c44e547f38fe6273a409c6a919711fce48689c7064e1fcc4098ec313dd204e4e3890d0fe607cc17689f7064e178405080a30be627cc3a48f09133a3c1c0f486830c6e118c36a86fd001e1c4c4768baf00c61dd44e583a112e11fce0f9860f197217cc4f987490bc2277c5788c370012272a176c2ed1dfa278a2f9c36109331d545b38f9685db0bb42f989f285db0bb44f785eb0142028c1ad8755121e23c45dc87171cb61a0c59b877c85db0c9c2f086f10d5619ec33c872f0e5a269416184d105da0f347314327864e12644f9432786b60c9a24cc4990be7273c07889de893327dc19387f300a6015403b807900f60144566934d064e0d4424c80a1014619144f786970e2e23bc435876913a615dc9e24327984e27cc32289ef00a6015403b807900f60144566934d064e396c40788ef199e17cc4fb4327984e27cc32289ef00a6015403b807900f60144566934d0142027405183270436093c40788ef0be6366c4fb45f39d7a273a193cc2713e6274c32289ef0bc2027405183271026203c43788ef092e11947d986d520810c9e61389f30932014c02a807700f201ec0288acd269a3e5c1938b050c8a27bc2f9886b11de333c3bf89f6999f02840518d9a8be70c1c4e589d30bc20274051882d092e17cc2328fb30daa2d3a193c9d30c8a27bc5828327199e20b421c844913ae15dc2a04ccf874221a45d789cf079635244fb4cb1866a0da44e74c278eaa243c5dc8acd0ea21264050809d049e086c3ac890f10da194c2f0809d01461bc480c863e969303dc4eb4499959a1d243a689f313b612644e94b378796273a24cc35b00a6015403b807900f601449a6809d01461d644878911177221b45ed8e5b093210e422489d70a86027c06680f7208e26fa566c64313a6190456689ef13e61784050809d01461d6448788f1177221b47cb849903e610e460c8616959b190c3f9c35b13e51f5e3c5878903461f5c4d189df15b11f5e2cc8a9487bb3c0c16f43d7a55630120b1c16325d90dfe2ed90b6851f001c831419b8de61cca0c8c36721a9054e0b3858881774e34365400787ae018c0038a6e80fb15e42b98b48800f018c1f383d7136e064400380290bde208c5d783a71a3e1ddc14784cd02a60f947f281d300fa0804883865b000e00a45d78d1f074e1ddc266828f0bde1edc17b88451e4e3fba03ecbaf1a3e0e9c3bb84cd000e00a42f782f700fa02ec422415390462fac1d3876f05ee0c4c1bb816d02e6406c1bf835103960f841ee40bb800e2ebc68f828f074e1ddc26685ef00521efc40f87bb10061e843fa882305ee081c672936f0176054c03f819b19d5064603183d7142606443eb47db8b9a309a0c8c063074e001c5f582f720960d7c18d80cd1502011c6b58e3303ee)) (q (ReplayFast.packedGroup 6 0x267c10c8c3513060d644c342ed91a621041958353130d08664db821906b6261a10cc987007600dc01e8759121e2ee443688cf049e08643148c010c4e0b644d989af134e1b543548733132e142424b424b819a04a44c14219807600f4242421795ce0caa051c0a3134503962ed80451d921cb428b842f0cf1028e05189b7132e00ec01c803d0ea6243c48388cf1876189439c8d608147028c30d80e483d30c442bb8b0281cb039408ece7b132503961888b2506a219dc066803b006e00e401e898312ba04a439e88930fc5028e01d803d014626dc07289a70b8a300446588d117c61ffc05a899b2636268a072c0a3136e191c4d9803b007a1b6c31388d10ffe02d44cd91d7134502d62a389748147186c3a8811d1345028617f9164813f003c61d8f6302262ddc187878d057e0d04640409d84ea09b40b08157095201d204acaa9067a2aaa03dc58d1d6101e635d927480ef001c7cd40558732014e0ad807480a315e48ed80f523cd00fe0038b92801f270c00789f306b6003c4f98b59007d003e04f89db012a27bc00789d300ee01e4029807b00a2015478d846f013a028c36d904111de277c435831122fa10e4249409f813e21ac04a89ef00ee01e4029807b00a201540078f1b013a028c36d904111d62ddc4e98789092e165c4ef84651e8a0c4204fc09513de01dc03c805300f6014402a800f1e36028405188ef0db61c5204ac00f012a20b4a1384392226027a04ac095138e21c43d6807700f2014c03d805100aa003c78d80a1013a0d4c9ad409580ee01e4029807b00a201540078f1b139e274c112809500ee01e4029807b00a201540078f1b014202740518d990e96276c9ed87db10e227ac3d68e8d03e6092a04ac07700f2014c03d805100aa003c78d934d0b8a08944e789d3016a025404f40b593b64f6c2378c3f10cd027e18889de807f01dc03c805300f6014402a800f26d63c6a007c9cf013e271c01f805300f6015403c805100ee003c9a980b513e603944f78219269a2bf44fb897103d2085a10cc0e513de190404f89c7016a27cc10c803f0e860bb435d89f7051e12644e581f3061a0ca463f42ed81ca27bc05a89f304320bb2072c09f138e02d44f98219007e1d14029807b00aa01e40288077001e4d4c05080a3128a1d5424c890f03e623c443687171f1620b205ac09f138e086401f874500a601ec02a807900a201dc00793530142028c05a89ef06462514321881d1f2e07cc63f861308721a0c41688f50e2102d604f89c704320cf42f789f6813f00fc3a1809f016a27cc9cc89ce816b273c04f83670432039405a89f681cb027c007803f04320bcc029807b00aa01e4028807726a62b3424c875513de07cc4848be3175e03947a5934d1a760c9c2e385f519ca21141d0852916920ce2072c75512122ebc5f1807b00f201dc02a805100a61a0c3ba83a1067203dc07989d70d964d342e38b1515c902d605080a307961df43418b7f073a27ba04fc21900a601ec02a807900a201dc007935307f627cc05a89ef013e2b344fb409f87f627cc4df803f1dd608643a28bf117b6027404f812b021e276c23f8eb5274902d61fd89bf016a471c4fb40b593e600fc7758419001e0c4c10c82f300a601ec02a807900a201dc9a9897b0142027449b84990eaa2424487891117c62ee45ed824f03a2118c320934d13a6171c5728335016a34ec65b8ec701c9118e3a18745013a027c3ca846313b50fee47389bf139e003c3848323007e3bac20c83130432014c03d805500f2014403b935312f6028404e809f126e028c1b489e5269a274c342863b0e2207e447788c10fce4314096812b1c2202bc7634219933a00fc1a989c7139e0d6c4f98743273100fe029807b00aa01e40288077001e4d4c05080a3043207cc01f934d0b8e0fec4f786850bee2f8c85043fb87f627dc36189ce87f7014c02a807700f201ec028803f269a17cc4f9821903e6003c1fd93528be7003c029805500ee01e403d8051007e4d3410c81f30be618ee029807b00aa01e4028807726a602840518f97101a203c5f188ef03c627dc19e89ef06461a1438845f380a601ec02a807900a201dc0079353007e4d3410c81f30142028c2f9864513de0c8c342871111de230431d45f380a6015403b807900f6014401f934d043207cc00793530be620345f1863b83c61fcc4fb45f386a200fc10c81f301420274125821b0be617942f18217124e03a44ce45f38e92014c02a807700f201ec028803f269a08640f9800f26a60274051863b0c6e119436a85f3202d26761ac89be8be70284051886910d62f8c47781e30e2a27dc19e89ee807f17cc01f89f28be708640f985f2903b303482045f38ea6243c5dc835b1f2d0866029807b00aa01e40288077001e4d4c10c89c70be627cc4ce89f715fa20744f14afd86c208049628bfd1f2d2076029807b00aa01e40288077001e4d4c2f989f30432271c1b0899d13ee2b344f7864118fe17cc4f98219138e0d845ab843910392b3605080a30d0e0e724cec219138e17cc4f9836100a601ec02a807900a201dc00793530142028c4b889ef128a17643aa890f11e221b441684390c2e1a0c36c871092e30d84029807b00aa01e4028807720564d341008498928b01ec03c807700aa0144029934d21862ff46b745f38be627dc00787f38042277a2f9c219138e) (ReplayFast.packedGroup 6 0x61e23789fb1452043c2e687fc81cb0fec40782130c8e00443a480e5008a3a34486818687f7084c40785770e822e841fd421380221d245528213002229da109c7f30e86133c1b48213066207cc405822526f61d2c4498a97140e011c1ac8b8f1b79084e2bb8ba1101e00443a591d1078e10843e082130386102446485ac912700443a490dd10e32824435c46f044a043c1ac8cd51fa2227439d90e6899f00445118a670e921fcc9bd801110d6133c53b486b8e96298a267c5c521ba11bc67988d10ffe133a3f9c57700221d2c3a48aa3154a299451d89b1192a488451182250fe5084e1098074901f203c433c01114c921665508a83142a346c523482d84022f8c5d78beb1b620c740d980d1085d20763a480111549203e40580110aee1d240278b51154a00443a58749044a2a5486e8ee11552282466a86db1afd202e0088a228fe73be473540a1821e0d641a64037806e028204fc037013d003e0078ada8fc700dc0078b5e8f6700dc00787b28fb7003c7a3455d801e1572375c00f0dd500be01b800f005d13ee007803709f51bde01b86f68883003c01b84408f9f00dc49c4649801e00dc3244575806e003c2ba40ab801e02aa1e1c00f07851f1e00780370f9d012e007803700951f0e01b800f23c11d7601b800f0eb91efe01b800f20bd106e007841a8f7b003c6844799801e1e6223ac037001e11d2102c00f04090f8e01b800f07c51eee01b800f200d1ede0078fd88f47003c89843a3806e0e8a3d0c00f1c351a9e00786a68f3f00dc9034031801e00c23cdc00f21c51e5e01b908e8f2b003c01b879e8987003c01b84c28efb003c01b8cf08ebf003c01b91ba8e23003c01b91ca8e0b00dc8134151806e003c0a846bb806e003c792414d801e00dc0a6463b801e46d22f9c00f236517be007908a8b7f00dc007908089e300dc007885889df00dc6ca44c1801e3682254c00f1f9112660078f32892b00dc7d14493806e3c9a242c0371f4d118e0078fee88bb00dc3cb442f806e1e6a206c03715e50f3e01b800f15b10e7601b800f0f8d0a8e00780370f850a6e01b800f0f4508ce01b800f0f79021601b800f010907c600787a083d3003c3df4061801e01820d9c00f0f75058e0078af881ff003c3db4043801e3c42008c74b0e9200443a187410cee45f42bb80ff242a4e5c0b281630d06010c15382a505360e5c0d991d71f9a36dc060922503e106ce8be843904664ee40b392b52026165c1f788e082c71d2c3a4801122fa03fc90a84390aee19dc0f4923f1b6e058c83785830b2e4e24925892b002626820b1c1831f9a479c6d980c081ff1d2c3a4801122fa1d040b180ff036641bc6a341b381fe058c3a4874b249200442bb917d03d21d0c26d86d3054e06cc382866905aa4d649cd41b382c61d240f480ff0e9600448be87411e3103fe0b187490e964924008857722fa19dc3a1874101fe475c22c8cfb1906013c4868c710cf61c1488b819722b200246958b511465058e3a58749002215dc8be8741036603fc8eb8fcd08b23a34641890d02c506ce3a58749002215dc8be82a327fe06cc90742a38e961d24008917d0aee1d0448e906f174240843798e90830f1d04308845908ae058c30985770e961d243a183cf0546479c29f8f3b030e0e72151c7490e860a8c14e81e1072e0fbc5ad41638e822c4c33d86f302c636cc70441b38e9206cc37943fb8c8e1b2c5fc439d95de16b42dd41b38afa013c3a5833d0daa0f3c0e0839d066a1d7c2dd874f0afa013c5a881c10e86165c2d181b5036606bc0a0914f247a1e444958d2514c6297c73f80451cf90cd60e0857d028e0cd43b6439d838215f41b58fbb028e0cd638f81b30b7d0cae26090f8835306a429e4329801e00dc2378acf0aea1d620d4c1a908b90c9e17e8a5a8543296c5278c491499050e77582a08037006c2b340b981d2503c0a140b7801e00dc41182fd15be39d41f2900311c63bdc2788ebb010a02e405b881f108a37841c282831f850a8607483328147003c5e080a28497007c8cc42178a1e42120f7cae72006294208ec4ef1ded04061be838502e2066205acdf505861032051c069236900f620b82a103dd00ee2d283f880733bac0804037930e00f44db835b007a26dc3aa80370076243c5dc824d12222f6c4838ae7007245c44f8834b13160bcc0f9898f13260ed401b8039066e3c04125403d932e02d405189ab007a260c3a48ebf132500f605a8125007a165c4d18677023a40ca01ec03d1316047605a80a313561d2456e8992807b00f410b8e24816b085c4cf8037007a266c08e80b5134d04761938983014626ac321811c864f028c4d5832906a2279419389a68653085c4cf899b0a3a00dc01e89930656269c22484950652219a195c99b042e267c05189ab0e92190c1958b4d13150cae28e80370072037409487e3065330ec8554327842e267c4cd8037007a02d6224849510ce30ec05a4217842e264a176c57117e9085e4c38571014626ac3a48bed042e262a10cc0dd1c31085e10c82ed13060d7c867821710150bb610c89a7007600dc01c8c3513160bd44c383530402273210cc0a315da26aa051c0a3133e08643a5803b007a0c9c2e289a705da189c36d89b30c8e2e62193d32b05db234c42087ad043200ec01b803905da262c4c38327049a07cc1a582fd032e30844c943278146)))) (q (q (q (ReplayFast.packedGroup 6 0x2a1c10c8a768797002c0cb8a2318263bb219ac0451546004475f8e7b150e191453b8fa915490c7e0b48aad0016065c17b8a23008a2a8c1008a6507422d1c18f835106be03343b58a08864b002c0cb8709001105a653283a10016065c5118045154600443a8809507963af451d8aa7040235bc46388351b5e0d441af87690afa2822005ca65064a0e845118045154605a451d8201128a2ab40058aa90d2e0d4c4dd400b864a47041d081691476002c4a28aad14460114551870907fa1514202833511421914552872184020bd41a983191b822fac35187ce866b013c53b8a23008a2a8c00886f30e420cd4637876d14122a1c2b891911909151635685190e661cdc37981c3082a1d8c21043fda3821ab41f883ef07fa1bcc416432582d228ec511804515460c9453285450d0622dc1f08837154a19146098e7b212122de53283250016151471d81c9217a0044899841305b21c9c45b89258bae2a922a2ca65001624942a283ef04e63092492ca65064a002c37986f107e2070c552841305b222da2a2c00b02d20c945328011105a0b6445b8aa50c8a1784609854513e922de0b48a3b14460d4c17a8045154608042e28225049220345f18f2f16d62e3c543482d8e66145c28c8bb100290c96532832507c20fac45b8a09128a2ab40b48a3b14460114551820115521a5c1a989bb075a0ebc17a800b046e2a942f0801112be29dc84880470aee04cc61b9221083227347e9821d019a0344416854108ba24a478c86d50fad22de0e5914c864b251455681691476288c0228aa304022aa434b835313760eb417a801112be0c942b88a771f362f8c5d78f811b6220743b94325928a2ab40b48a3b14460114551820115521a5c1a989bb075a0ebc532895f152a0c9450481cb06da104402783f1116d0c9610089c910722f8c2fb85c9124905a60228a65060e00441b483b518424e6456e81688017251402280112446002c51d830714ca0da41da8add21660ccc81c832480172a9c5328045154625145568a2300162aa496288c7106a22f45a282db1b2e2a9216dca23008a2a8c1008c130c8a29dc5438e7b14120d7c96d8d2e801701145518945155a0ddc511895f0db235bc9e888bd161a2f8c46a892111da2ccc4088d5b1c5648447c384bf075e0b6c27080ff102e118412e800b093925167108a64924b0d7c39d85cb105921e600890248c8f1b7c1e74545808a191443c90908313444c4a28dc2809b2434870404594ca00440268aa90c8e1d9c1b68a09169a28ec4c38aa514461d4453b80451a363c7454a404d80221d440228add147600443a880451d7e261c5118353009a28ec0088a2314120d7c4c38aa5044a1d4453b80451a3615dc54a853d124a115c08281890a8a27c2022c04513122a92022ca771556159c02290b312b901360cb82fd07ca01324aeca09144640e44358a948acf004423dc36d167d011651d8a77144628240228d1b152901165558045175a191c0444045955629dc50480111446011c51d835f037a186c2b88b71044a0bd40f9895d020a15942b385970152472455380110bb60114746818908f64af24c4caab130f190c4f28b5306a20db451d82f51412190c2ec8a23002231bc5d68a77037a488449f8047043625724c1c30713110d0e39e8b4518760d0a4bdc5b501dd25d61ac8b0892e30d6499d8d291e69251659d89249273118407f49378bb6182a493c309164523d6046853e91d7115c18648e790920f3a470c0110aee2bd2398c56523ca0a4a14ec06f0e620a7459c489d8fb206ca449c0f90a36512403a467785463cf2274ceeb16790cee2b58aa08007000c157c5cd0db635443c4892b1252349446b862109d23a02001cc651a16318c15792d503460a6c43d83cf0db63a0409e8003123e34945ea8cc306761d52001c7750ee605fc14184bf02c6000c24e42af8b9a1b6c157892d21523c0c15b867724210abe36d88f1119e1c3c1578cc2896f3c0c387419d833a12dc27985b68647059c64e408f8646023a438c1fd075a2e6a433d11d25e52166146881d82fe118a407d101155d202e0098772811f023c56147fd9596339455a47f388ae062490a474b87c233723a4c6950d2603fa33bd2a911d916b67549453145914561078f0086870d0c2a944cf84d601d2215c42f0739061e5528cab14ed018e70e8a8a8023018c027842b00221d2c81c8749154a061c511887114ed10ae433857d16a10fee20680fe8427287c5028a8510d629ca0c3c74b00222a52072c2a301fd018e3a08577101e084c3238063017601443088db308ae2f62031c06307f6203c10986470aee2c62031c81d07f600443a587491362133c511822500c628e44fe8a3521ba11bc21540638e96004410983fb103a203c4d8833d0a2a133c5118647164a0d443a482f5161220e441e8063119e065c072818714ed145642c8a2e899f1d243a5801107f620744d883e5032e039428a84cf11a628ec0c38a7514fa43742e6873e830f061c5108d971535145617a8a3a899f0f940cb80e5136220741fd874b099e29042e68514899f21043d6880f136220741098647164a0d443a584cf14ea280c50e810f23e1133e40783e5032e03941f089b1103a084c3238b2506a200443a587490e82061c5038a21008e0894126824f03e60b6433b90ed1671061e86e846f030e346ca2785cd141d) (ReplayFast.packedGroup 6 0x321c558851d06f6470a032c1810ae2005c168800b0a4e021c0cb85e101de0db405980130b86019411a4181802e0b440058527010e065c2f080ef06da004c2e1836f00222fb45338181046b08d44608f7f0be908d64958a5f129e29b45318a011436431c28e84e48303178c2f0801108162f9c2cf8ca881df005c29385d906c1005e1b78527002e0da407789e506c103be008836f002e42cc9cc836d0a4e03bc5598a971416002c0438067032e2ac44b88a2481df002c00b836d06de149c03380b300c9019e043801117da4e641b48235030203bc2d88067186108d68e883c909564e52032c527010e065c1b7801127320da41b6801300ca230436b81f303020e84649877483030ce419882cb1dd501962938087046a065a00bc36d06de149c0088017030215c408c800b0622021c5f3859f032e42bc339847f01663bac5338065046b24ac56f4065802604141b78527118220ec36b81f3200a01920c0c0170302002c2938087032e48f45318a670a3a1a5c52f894f1436112466482b904e2163c2c684fb075203fc1518dd90b3608d227dcd8113f2166c0ff80e483030db4536401786da29b41b782d10a4e1dbc1b68e9f0302002c2b886430022005c5f3859f0d9d0606531836f05a23a7c293836d030214740058087002e065c91e80b315be24ac49482fd111620ec5d787d525462f04a2287b70baa174c089840c86db0dbc293836c88f7005428b85a51b05102e2d2898486df00441b7847b08161d8c29387cf0a4e1dbc27d851d147628e4043810d032d13ee4fe8a35148628f434b8a17128e1dbc293800b010e065c08682710b02139615c84fa8817002c3b1852706de1dbc0088311010e2fd43228e05032e45642b883510bae13942ac891f1232324c41d8b770daa1b9c3748e751dee102c95b85c31ebd156600991591a3e3ec44fe8a3907ca147489b440b802219145fa85710bae381431a863713ea3f54205801f086608bc04990431c0622c42c3440b8ae215648ee8bfb081616f22ebc5e10de2175c42889a51f3a457c598436f8a4e1fb43d5800b06220dbc70247ab8f561fb651985270f9f002c043861e8f57149c42983608edb4174520476b802245223b1c00b0a4e0c44321801117c905ae2ec8643175a05aa30fc009032d15f651a80dd1405005e18885d9002d1516486839a88fb1fc41e742358a3a1a5c49589291182222c44b8baf0bea14d411a87b6802f021c00b861e86db0b141b042d18a4e0d82165d12300de3a2a14accc51439008608f802105a2002a010c11f01e2008213cc34919d204a20b5c0110c8631bc23e40f181e2002a010c2951402002c0b580211a32299c8878a6104f228ca14ac00b002215f43b4836d1af60cf401082d10efe1dec6ea86b7038e16ec2e085a105e1090e217881a82c305841cc42359fbe1c1208fc2430afa002c11a8a93142a28bc1ac82430ae24a0c165921d1506011c550810f1766036c0848ab712ee021c0cb931f023e0bf480191370b3620fc2428bdb0ff206ec0954243846a0ff43b18545048629c41b68197052a1db23b1ca47002245823a8c6e104423372121ca15048629c22a2c23506c1090e54182cb156e08d45498011145e22645f68a46846b2a0c1218545046a0622121c2cb156e08d455f85c50a8a28545508a2f176e21aa11aca2f048619140088a71169a291c1658ab704020bd42a28a1506b2090c322897700223c745418aa1008e043c4e68fd30436087406c85d7158a385c3a888c70e7e17e438083a304691d4650a8aa1021e0bd418983590fda1eb441a88410256094418c893325ed090e16581330a8a28541658ab700222a845178a7115ba2a0c52393170486011c08782f521fe3f4a352c50f00c222122a2c0111d7e29c2165c2cb14e110160ad90a687fb021c00542cb80160b2c1e5c01123ae31ba165c2cb15422a0c0088a930622021c32185d9169a39ec5178767148e24fc50a835122b2086c087927e85972bb416583618622002a165c01118de475c00541eb859607aa184c3090d49019e0338eea866b20641e7432581ae037c1fd42db8eba1d6211ac44701fd07be1b081ee843308d4a0186f50cf507be1008b9083571b6c3d54169950e002c5558a770892288c1ad8095120e2ddc0e5836712be2a5481c8dd918da027c06685971b8a399408285170a3207bc8e881ab217a240204acf0b001729941928aa902d201145518335150e002c51d90b306d20b1481c8aa514ee1714608400b864a0cd45438aa914460114551800b154a191416d8e7b106229dc5048b0d06be0862005c00b032e1d441928095155a0e9c51180450e422a8a19ac751012a2ab4554800b032e288c0228aa30022304c56e8aa514760e9c39043258e12004419a83cb064a2b7453243cb82d20114551831f8d2e0c7a19ac00b01110c96384800b002202241928a0927322992192c00b032e288c1388335152a40e4192433580161c2404490b314c90c960228aa3150e29dc0b4800b032e288c4af82b909f60c7e3bf8aac82d3002c0cb8a23008a2a8c008895f14ca05a4556831f1af62b748598a09150e2a5481c8a77064a2aa434b82b909f609c63708270864b01145328011063e2b746bd800b058a3f3a18fc169155a29940058197144601145518a3b0402328417b8839064a2aa418f8831161a0cd4504835f0796)) (q (ReplayFast.packedGroup 6 0x243c467810b03860aca085c6f30df208aa05ec10b006e2aa441a87cf00162aac189895f0eaa2424487890712222ebc4368bdb02d2085c0c88a0909f60ddc05e850914ee288c0238b69092e11941178683105a42f40dc85b50b6604ac0828563244108be3aa890f177224245d78d410eea13240bf8d0d0f3502f60058aab106a1f3c3aa8907006e2aa44848baf042e064427d830706ee282448788cf17721cd439986831a821dd405e8aa30c821aa4511822b954a365c55340bd82fe2f8c189895f045607cc146879b07624dd442587390e76172c2e487ef081a05540839189017908ae0bf800b1556257c2fe84c90f3629dc6838a22842f0e848e88e3d0ee905a60058aab0f9e1d54483890f177200dc554895f05b20bac1748a2314ee08ac10b8a9504ea28241b387ed02d22a8c1178aa51dc215d2117c641119a1cb411786bd1e9e1d0c62d427580162aac0928e9b021e13ec0f98bdd060e0ed48c4422b806e2aa402782e905d6002c55587cf0eaa241c28b8519002a474403a81c31ae613ec0ab83f11795085e01b8aa905d236942a38a7714460b640058aab0f9e1d544888bdb121e2ee40858d831412011c2ac8221005e0d14833812a8217002c5558835006e2aa41f6878d03421e2c36a8dd9152a063c3e78755120e2b9c77b9003069a1cec528821b042e042c00a83ef04e646e210bc00b15561f3c3aa8909175e2f8c3c586d512be2a9c6e68aa50e9a3d3c53b8aa30026202c0f1937519ca048e65b8858821700dc55483ed0f1a165c6ec8a950a2e360c50481a10f9e0d340858aa5044a288a090c1c91c7500de41a87cf0626002c55582db154a1d544838b7715ce048c5288853024217841f083ef07e21e3400a80371bb206841fc4037906a0b6c189812310a604841f08a5107de0fc400a8275150e00dc50481cb06ce002c55587cf0eaa241c5bb878d0b2e1e2c36a83b5060e22fc48788f112122ebc5c2895f005e147498580e50d3e1dd4144828d0e2e0d2c2848aa30b723c4c9d68e43094a31da01bc00b15561f3c552875512122ebc771890716ee2f3c45f8c3b15ce243c4788b8512be042c01782a3010a0e74585810f0a3a4c2c43f8809006e0bfc1a680e50456119c34f8216821717846ec810b07f32a541a6874d097109d60058aab0f9e0b6c5528755120e2ddc091812107c21e342cb8a5107de0fc400a8d21141209d46ec83f9152909d60058aab0f9e1d544838b77179e22fc61d8ae712be00bc1ce8b0b021e00dc2338a768247002c55588350f9e1d544838ae716ee24245d7895f06ee0f9417e900309f62f3c77b810506ce072c63a87ab150d04860058aab106a1f3c16d8aa50eaa241c5bb88bf121e2ee44788909175e2e141898a5110a62b844c1826d02421d3454a8123161e3764151884b10fe227c13a8d410eea05fc1d8805f05120a342c887170a3a143c51182511d36123c504853506ce072c0668dc484eb002c55588350f9e1d544838b77152a2c3c45f8dd905460c1c4848baf170a257c34186970d3e1a7455180ff02da288c9858a871a42479c13a8a77141248842a180cd17b904865288313106a0b6c55288530bc20ed425083070241214e0058aab0f9e1d5448788f112122ebc384895f154e2c1c3438e2b1ab648447c4817f051213143cd4851814a1e5216dc00b15561f3c5be86db17d2068c3aa890716ee243c467895f117e288c16d8225106f215c3ca4835902a2ab227dca5115ce2ddc0058aab09f60bf447147f3976a23d23f6c1cb0af2013c6a247cf80162aac1ad8a228f57431c15187b68ec71544151472180162aac1ab8a3a8def2944003890901291236246839c8d9f277417f834683a7074c12e467382f61e6a321c00b1ff90d2e0058aab0ea624245f186971f0229da11dcc7d1559038629a935701c103963ab89070f4e19c407241d785ea1d5c4838ae716ee238c4848beb175e21143f58c9906960d240eb8a070ce2258424c802483af1d5c4888bdb12122fac17a80dd1a6a3294094823b03ad175e37c8f4e8b4b16ac03a44059dd6048213ac5db0a76116422b8b1304da09d420280748b2b23ac58b43698016246c555420797021c320ebc58f0b1a2fac5c28535063a0c6c44681d7075a16540d941d5950e2fac69a800b15562a1c06e8b8512be14d41b480dd170a14cc2c7858d175e0d8c5f58d150366216c40181630ff203fc103831b1ad607542064207996a24445ed80dd06c62fac5c285330b1e163429a8315108a22340eb844f040e31ec0c9c19317b9161e5f5895f150e002c55580dd06c61cf428f85211c660c742d284450b0d16965c28beb00162aac1b18a8701ba257c29a85390e7a147c290858d0b1e0c742c3c04b144515c647982a28ab30d947ab43e792120f9c51d44fb941229441ae933b07ca0bf4272cbcd005d102e0bf803086df0bd46bb436d810a20a21b4c2f5083d0d864838ae716ee242485a821d016d0b4645d8a26846b232c4948b00808b29a411a857714360d4c022870911c2299c39083ad0ded011611a876f182a00240cb8045059715dc008917d0fe63f347e58166846b005c8a34181a676282a077ca4101ba283a059c037110501962439056802f03bc1b7806506d6005c3a2852700160c442f285e301d23fe2032c0170b860db429380ef05a21784059800b010e065c0c080651566) (ReplayFast.packedGroup 6 0x1c3c05281a305620db41ee40bd8d06014c554801d0daa243c4788206813b014c554801d0daa00dc51d87cf00162aac6a087551212243c4838baf11e22ddc68a8775075e05ba029c01d00162aac01b8a3b12be014c341871b017a2ab43e7809d02ae16f4a0d81c31c761b2c37c8755154e2a8c6df891b19ee2a94484809927a2274440e83150a522b920abc597003a1f3c36a800b17d22aaa05ec71b0e3a1b045f083cd0392104c2de82d5036a141400a409d8f9e014c341800b1a822aaa029ca77006e28ec0298aa314460804005809d155a085c555878507420eec7a18a50813b002c5558aa3003a1b543e7875517d2243c48388cf16ee027455286f1017902763c581a30b8a35c44ec852d0f29014e11d809d154e007436a800b155600dc51d87cf02ae2a943208ba50386014a0c3c2f511c5055e3e7800b15561d542e687cf003a1b540058aab121e241c4678b77115249ec310846d17d21e2c085c1a305761e5204ec01d0daa002c5558037147642e43798aad03861f3c029c75517d224242cb80070566294200ec0371476042c00e8aa904562ab40c3805302ae2a9c35485db012a24240038a510942309404e867882af02541178157154a288c16dd3a1121d055e085801d1552061c0298a2304562ab401b8a3b00162aac3208ba50e5a1cbc28c82eb00ea0a3c52881570a8a3d2a117c00b155608ac556810b003a2aa40c380530d96072420987270e520ba432a8a230f9e00dc51d8755051e241c5288b770b7a165c6d28dfb154a1afc705822f0e86344c49f422f872e390471b80151c1a1402029c22b155a2a8c53b8053017b02f45534053806e28ec1158aad021600745548aa3012a24240038a51121e2ee40c387cf045e3094029827304da145c28c882d002a01d416c872b02ae288c1cc8201049207ac3a182251249014e61284a11546002c396873305b2288c32782010492178410d867900a60e643a1830d086618fa117c037147608ac5568a77012a24245d787af17c6257c34187750ee6288c1008db11f0220720c3c22b155a007455480371476061c28c91c10ded061e1d081870d0608ac55687cf06d1061e1d0801d155208ac55687cf00162aac01b8a3b12be1cb4399840905d2288c3aa8ad7051e2424487890714a22ebc5f588cf16ee30ec2de91c10eea165c6d284bb152a061c55182010f5e441467182610cda14bc231418780162aac3c6895f0c8229dc55281871bb6412460b846f0e7214940cf80430c4908ae117822b003a2aa4085800b155600dc51d87850d061aac5f08aa70392171c208835121a2288a115c00b155600dc51d83a1077629445b18a22803b007410bc0370e4107760058357155500760ee8aa7003a2ab40058aab006e28ec5118755121231f45f18d6f1545077600e8ebd1559007601b8a3b03ba025448483e7175e2fac52882171a2a007210bc7cf02da0ebc3bb8775193205f43418697150e0c84551859503e6176c3d4861720762f0a00ec1dd003a042c01b8a3b012a2424487890707ce2ebc4788b7715ce294475182170d061a5c55185db0cf219ec139822b05b61ddc1d0809d80a60e641868ad112f1014e139826d013a005425284af00a50b6e4af869d02c62fac3b88463117e00dc51d83cf09be1b7c00a87d712d2363c2b98a088457002c4798aaa842f2ebc5f1800b155600dc51d877302de1b7c3708217099216342628a8711e60214414904f00162aac6d88aa314ee2da42818a08842f002c55580371476257c2b880fe82df002c55587cf12be1e243c58e59096e05ba0eec00b15561f3c38480371476257c5538687012a2c1c484890f120e2ebc46b88f116ee34547158d5b2152342c1d78123056e39640b7c16309de3e22091c6610cc6174c25f84eb1272127200ec01d012902262c381d4803b022455685090e12243c478801d154e2c1c6e9401d82462a940448aad006e0f9c5288909175e042c2f0816f0eea0e840ee81c90386007428984d9193d007603a891504da13cc25a801d073507760448aad12122ebc3ba83a1121e23c4284810b1ea105be2f087090d0639a433c412381122ab401b83e714a2243c4788509021608dc36d8aa30e1a1c54341868705b22a9c2ed86790cf6134413691c11c3e01d2044c7090a1200dc51d800b15560d5c0858089077631f410b91188217002c555803714760d5c01b8a3b00162aac0918aad02de0774554851704ea042a0eec16f0a12002c5558123155a0f8401b8a3b0e122df455286431212243c48383e710da2ddc5738a510f1642a43c68bcf04ea2c1c37084f30a26178417a8ef7199a29dc4c08347073a00bc2a685eb0a962b9424881dd083e1f420b7c00b15560f8401b8a3b0eaa241c5bb8ae70f161e342cb85bd05ea3bdc6668e35039626b4017412382de002c555877f07c20ffc091416f87c2002c5558037147608ac17a827514a21dfc1d083cd0a322aa47f587551212241c4118b7715ce378477b90c7179e33340b7847d033109d61f78900845f31f4551422b8a260f343bf421795460b640058aab15521d5448788f1063e1c5a0b4ca5107ce1d5a091cb6519821e32085c03f14a102f62e3800b15561f3c3aa890917c62a8c6828baf12be2a9c009880b19ca048c0f140378f9e002c5558b65006e2aa40058aab017a1b5456f8a5114461e242cb87cf0eaa))) (q (q (ReplayFast.packedGroup 6 0x2b1a0d4c011159506760088a80832f004454f4189802215fa0c1c011152105ae0088a4482c30044509415380221d3a0a2c0110ca104ce0088abc8263004455a411f8022194a08cc0110c9d03c69ac800a80cb019431a40c78b92172c3dd408780222b2c5628ab715922a4c90e910280ef36fc3aa890911ae19845148ab1224e2902033c0cd03190116186816080470a6c47440218a6214cc06d87be802f00447bd8c6114dd0046008802300ee2b740118077008a021c0cb8011004242cc9cc8017150a281450f947105fa0ab41ac8349107e20ec3ff892b15f62a2c00582c5151e42a454685e100cd01de0438021018e005c83680c7067a047c00b802300ee191473d8a05010e065c51b80071072287c1af80f126762a12078c2ed00ed031e03b8c13010e4cbc00880c706a23552063c577010e031c30f8a16818f008c0788131010e065c08f8995023228e40638023010e065c0088ebf13fa25c4520891d001504c60638087028a065a08cc0c700ee15b45fa8132818f05ac03bc00b062201dc47080c7131a002a063c00b0622021c3c0407780160c4400883cb0c9a31ba022c023008a29cc00b80f1023d01160228a750ada008c0438197002200848598ebf22b228d450183e506aa01da022c023010e065c00880211d7e2b742bb87691406456451a83e506a2001c89a40238042005c5308087032e00442bb802318261d943b48351008a0dac91e8131023220ec4958e750b2e031c0054119810e065c17e90fd20063d8453140458046008460980448047002c50d8a6d02a615dc04381970a7e475c0118a63001228cc5c38ba10a362804305897114d5008e008857722fa11647e680870232167c7d085fb206a067401180a882a7002c0438577122d01160228a3282632ea4609856d0a7e444c098818881930d4c17a89f1179a0dbc10e842a810f021c0d4831302a60ff42bb800b11b214fa043c1a90042005c064804505ea060c0a980111d7e021c81c927726be2a2c6968a1e8353008400b8213146629845c3800b0042005c1098a610aee28cc183876f019200448be82cb0e8e10c40d48c148427008400b80c902a6159c1098a41147e28dc2bb8a17044a47242cb8fbd0015084e01080170192060c0088add010e40e41098a8a846b079c7f1422b866a09720c1c18304fe299c13f823502a6060c122833d023e004c0648dbf052608ac535429384fe0324534427f84fe08d6122833d046a047a13fc0c918660622122c2450ede0082122c1830192047c00b902f0306054c364801118de48fc005418383060ff211ac0171ac5060e2b68fcd00223f2c0058183017e15b42a092a51e39060e2b680c9002247ca064c00b07fa304c008824502a645f416589c5256a0c8c36485a10bc610b406482d282cf207c13f415387fa00448128153047608d20a9c01102ce40940a94167802239b4183823502ce150c29e8183165d059e0088e6d060e115c14986b71c7615dc29f89c11d7e047c0b3800b276a492400a86fd1b110a4e0b3866904833efc00542358022059c11a82411cda0c1c149866b07360a9c57f82b108a6115c03a838f0da6062c38c853f16521d9a158c5430a7a062c59742938022409411a81670482054e005815315e109061868675186d006e136839707361d1418692ff15e210cc00d4167846a004475181670016054e139826d276a473c00a84fd20aa054c1ca8e6c82cf08d475180110016059c3a28d430619059e7368167073d08d60088235072221e4736823b82ce002a11ac00b276a08ec1fb8235059a37cc88e84ab0b1108ee8ba8274846b00448128589096608d42bb876a846b15ec5ec422fa23a45a2115c2410469085e01380290641081e0cb8a5a83bb445c6be41d5883a198a0dec5e9178d015625482fb00a906d628d8607245d05be39c85f118d905a612f810082af17742e8413585f610ba061c74d0bc20f8413a8e5d1bc902f608386ba813b1a54146891a812b1a541d4891a8113054456f400b80162992029c4490fc64d746368c5301ae1ecc0184037a1e23d2a00ec4c709962da2005c00b1556007402985970daa00dc51d878912562f540ee875480ab14944224053806e00740298aa902ae2ab43e7809d0d0e2a9c0b480c3017a025402a81cb0b7a104c27c82f100e6229a02ac00b155600dc51d801d00a62aa43e78687154e1a5c551816901861a7434f895f1412015454381bd196a24245c28baf17d607540448c990a3e343c030877110ba113c29c405580162aac01b8a3b16960152061c00b15560f8413a8b7d0df62a9202ac5db0942030c09a845716260c341368054826b185c2a181f3019a407c5eb831c818701c422c85431382407c0618398812b00dc00e86d500a6055c5568aa9013a1a5c5518687154e176c0b480bd147647041dc80951212243c48388f116ee1e2c1f08a7702de142427c84d109ae1c5433f934b05b20e3400a81c30b7610540db8135052628242a1808882df055c556803700a62aa404e869715461a1c55385db02d2470404a890914ee28ec1d08baf0eee1a7434f87cf017a257c2de81cb14120224293845908c6185c0f9826082d31f3c554800b02d22aaa0abc77b017b002c55587530d06027455680531552007436a8037147624244878907017a2f8c4788b7703921adc3628aa7154635bc68590a90e02) (ReplayFast.packedGroup 6 0xbd40ad825d0d2a00e40c18293072a0fc41d7878b19ba1d24495883b1a4a3dac1a4810506fa058469a810703a210321bec25d03960ab429784b9174a0594218837c87e30bd463e81a90d261a5434183951b1e0c6c0b081cb00960fc428e807d032e10ce20f85ba87e30bd45c5404b8ba6012a1cac377052620c441588db16ee2b9c3c883470692165c082824311f217340998641174a05940e1837d87e206da121c7390a42147c1af849b0cce3e0c0ec8242862b3bbc11d42eda17a00520b8d3e311362d6c41680150e3e23242de415b8956004c12e82930d061b540088641174a1cbc396818f05d614640a8807502da1d2203ccce703520c5403c827f064e081c01c825d0d06056c1768641174a0e542e985d50cae196c2ec864107ca2b7c0c182930d0624ac494888b10460e141be81710ee218443a48439081a02c429b4395831e0a4c39f87d5104224ac1ca83e5070a0df40b880890e910e563ea892b0cb22b7a176c15b040e0f9412e83271d6e04ca12dc15906a5056e01c81830a3a065c20f8739040e0f9467381a9062a01e413f832704ba0a4c17687410e9a04cc008835f08a6126c0a5815b072a05b43a4849304b60e1446e8666872b081c8a9839482b714646c1815a872b0f9412e80750866158c1568573072a25d40b04395907220f400388cf02d612e47e242ed8a3a065c20f84530a3a065c20f832705da01c40e485bb06be15cc2198bba85db081c1f2825d05da454c0b585690aca0e542b981330022056e156816106b2056a299c41f08a512b625c82ac86ab15a42b08573020a05841aa8348886710cc81842ed840e052c8a98c2b0aca211c2b9882f13ce0582049c59708a501e613f84ad095631f40d4404b8baa0c9201cc27f0d0600e4255877b035100e602580390a79012e34184b70072357c0ce825d0ad615e40cb816100f21e140d48693012614cc3c281a90e7a148c2928543019a012c449816a8097043c0ce8355009620cc5ed8129008e0ab2025ce33063a012c15640798af205842b5819700f21dec0d482ed0a671cf439c857902c215ac0cb8423026609264a082ac80f315e40b0856b032e01e42118093826621ac15640798af205842b5819700f247048e88249035100e625b868308b201e40d480930ad615e40cb816100720bb68e091d10493081c0b5800706aa20e499d40398af205842b581970a76116422b819d00723d2c176813302d6346c15640398a761164306824905d601d40e4818d0c1a00e40ac8ba48493398439787371b7216bc2da841305aa00540d68352812712dc341853308b2024c099825d002200e415682251b2e234c4678841125a092430085410a9a01d415485450386072c0b08359216a081c132882d002a1c7c46485b68a9b07242a2c4130b760f8465f454185d61cac74c81c90b81092622c84570c26177c12482eb189e01d2124c72f16b60b54167841305524a5201cc6070c1a07cc099845908ae097415682251b2e234c3d680390e5e2d6c16a8413081e07240e58bf9048900e616c82eb049201d41a880390695024e22b86411e962e940e180930b7617047ad8d570e46477467e86388a6712dc341845900f206a48e8816b2382081c003892904ba14fc6388f4b026642342cb85b72182145c80f8db906a5139e1588332893f0c3400a849f0c5e139a298c16506a514be156813325120972289c0111dfd1416003917282b70f9458d404d8846190427d91c11e9601341f883ef0df233f448191dd0e59013632084fb061a3d2c71784fb061a1764026839902b62fe2280c225289913f6129898284570adc11544fb8bba115c30844f986660cc407e823489cf08ec1cf44b98c8212e226bd3e10611131e24d835e846b37cc97982348973365c09944b799ce0c5225ac35f264e002a259cf3f1b724d3c22944b18bca4bf2257ca9d15361a1c55044ad84ba084c342813085df0bbc50a44ab84ba1a1c10944a98b9a1b945b643f797ee175a1eec5792125031e39c80c680b301641fb42e387ba0b8a1e1c2f907850d0e39d8342894f1cec44644a588de15d2251c0731c51000e343800288fb1d0c3f4437f8e9a0dfa172c06f05c9002e2c4800a88a7161400541ed83da002a227c4ad001505660ac800a82bf057c005416582ca002a220c4a7001510c62d1800a88571684005441f8b3e002a20ec4b10015106e2d4800a8813128c00543ff8966002a1fec4ab00150fe62f1874d003e11fc6b240c78e76031a1fbc4c90f65085e10b841a878700041e1418786ae061a1f3c3eb0ea10f2e88584408213148408442ef85de06a216bc2d703510eee385816a8737359c0d443958e9a3f9a1c8c36518f10c960138324809700a4025438f80561efa102c02904090e361b387ec86ff178c8fb41cd8bc207321bac6b506fd05762ef815c86e722241494371a60a0a4a1b7c801040d0dae273829286d33154149435f8b06002a1a9c58b001500460088fdc869b00448a0434b802216b21a2c0110ff90c9e0088326801f0044007407d802201f2150c01105410cf60089028866b00443ef4323802242fa18fc0111ea90c560088ce08623004473242ed802234da169c01123290b3600892dc859700441b842c580224b92159c01113310ac60088374855b00445164293802225ca13fc01114dd09760088ac2848b00441b942138022)) (q (ReplayFast.packedGroup 6 0x640c281830426097401c813b063e04c473b88bd11aa2044198c49b054b107c1af401994d604ec0c280190457107c2b8878306be114c8de83c507164b84220911505aa177c0a28614803306141bb8a6d054a006436c813b083e0d7c24d822b14f20d3446f8e490ea908ae3a9890917c63c5200cc019151228dc2e3834d0eaa33bc484890f120e080c0fd88d711e22ddc11542a5860e0f0409d8185083e30741af845309aa0f7436684a3054a03f419885730b2908d60d18794827709fc5358a63030a1d4c4838b7714da0dcc09d8d0b0b2e15c43c183a1046a29845738909161e147468590a903462fac1a58a3305ea061c6a68fb50c060c6a2b8c5710d89180e1e780d708b90f761ee8c1c846b04ec18383c1183a1b1c362815f0c0608d4184833101e60ac209dc377030a09fc09d827f14ce1d4c4848be30eda427c3a9890716ee243c478890911ae2f8c49785f7040607ec315822b14fa32dc546422b9a1642a436c80a5034608aa315ce79151d04ee533909f030a1d4c4838b7714ce0f043c1868312122f8c18385f703e60cc4403813b0c56165645c83c10f06061432881370b29194689193e105a904ee09d8188824f03440838126826b0be409a464d83f619b2317c0cd03dd0c660bd831889631d34857856508fe12c4a074601a7220d7a2c9c3fd001612ce30081650de50f760af86c487a3150c837800a830b06141ee827f030a15e4259864d0b260f445aa8dd50d62176c76c85790696476c31780eb04d619ec327c6d525dd19361e8834b0eaa241c5bb84b3030a15e49138e830b2e1826838835e896706142bc864d0966164e29e859308b218248df464d87a20d2c3aa890716ee06142bc853d20de0d7c315c5971ef10f5618692f2830b0614888827f247a0f441a58757120e2ddc3154185830a09fa14cc50d1f1106161e8834b0eae241c5bb864f0ca22d542ed86b10c9a3a0c5e985970daa114c33d818505320f52328c3d106961d5c4838b770efe1934741859708a60d7c80f93cc84632ddc118418b831606142b385428c9f0f448e6890716ee1dfc326923d046308c4536464da37a2c9c7e09069001508ae1158b328c8f0c1422e463f8e9a249a259c4b30a7d0f463bf83d10c7e3acc2a1456780163cfc22944b3896a12cc29e444f889e159a322c8110b2e131a321c543087239da31fc77f164e0f0425a446b8b3211aa31ac5c50dba2db2317c0750a7e062c3c1462b974e188e3bd877f054e0d7c2298b272879188601c825d033a04c40c18323116626d22f4c5db0bd225f21c9c393096a0ce230fc62b0665184e19887450c2e4b8425a41af80160d7c0d78d8c859f301c38182cf1305182e1da84b91f7209d400a8165179518060af85e71d2608ea219c1cb0ae610ca2f3c3ff0bce19e22c5c4b907fa4664005835f035e162a2fdc41d04e908a64ac82288b9f37f411485cf085d08a66fe86230c4208a43e145f18ae6167a2ebc8bf0f1213bc3c545d1839617041fe91c101ce01d22e0d34b002a10c41af42df904e22ac16f807f010616720dfd3150c4d06de7dc85b30df609d400a81bf023605940db45b39f7217840de8679083a0ffc1fe8275002a470402245af8dc2191a25cc5e10df612e22d6c3e104ea1d4c63389070b2e2ddc3c5835f083a3eb22d4c573083e42bc1af85b90902349a2d0c5a10cf1168e33c87250b430ff403a459f9b4a460a2aacb77061e37641e742058bea17f42e5828d040911ae23585548b2b16e41af84f309b1162e00a91c50399162608a8113001d161e28586df1a962c3a2c2c7c908b9039e0af8cf5031a039c2c1c3ff001515fe31c8d9f06bd136626c82f08af7147417a8d0b188224ac494858f112e3dac5d78d4d1ec6345408983fa8aef10741af457580ea15c60af84528adb10742b3c42b06bd15362dc82f109e62bbc33e4545a3ce03d47f94541876e0ee48f3453b86da0b8a27fc3fd06bd12e620e8678895b2aec3438abe88a309d41cc4395811a2e840ae826323cd0df6217888285ab08ec22942c7858e0b54397430388620cd2126c59706bd090e181879e82e3178c23f843682b710c42158014825b10c45d2407d8a2e13fc66f40798c822e9201cc683007201e413f84b718fa06a4255815b00fa093c0b0817107e22e941568133044a09740ce927b11a2234c5ed87ad04860b64605812c82e30ab41da830704ba19042568133033a234c11287ad02e201c4039824f02c2011c1ac824d03e60cdc07e93e10c05093e1da81cb06ce14bc13a84108487011c1ac824e82e3190412e84ad11a22f6c09682eb05d201d41f881c90a5e0052096c19d055a0ed4183819102e205840dc81c9008e0d6403a812d04222e5a03ec16b05ea09fc03c84b718fa06a40ad825d0d2a12ac1bb803903060a4c341837d07c20e5403e81611b1e20c446788db07e212e40e484ad174a04cc2e684510a3a065c20f845306be090c756862908ca15a43a08537a5c2185225cc3f10a5e00541748245082901f60e5852f097206740e582e927c61464210932500fa15cc0999339032d14be28b842b0b790e561be83ed07d60f840b5827f00f212dc63e81a90956097414983a1075e1d2415184df072a072c85e84b9802a0fc60b2843108a50e561ca801503860914208439585d20914207437d8d0601e413f84b718fa06a4255834b02d6) (ReplayFast.packedGroup 6 0x24245f18baf17d61ebc7198a1f1f2636c47d28b9f181e0fea006c01902420d2c006802b0de2071455b8a0b0f261e3c53383a714a6030c751841f03a70d7c1ff82d4838b003401586f10bc204841a5874d038a074c3ab8909000e27fc50085b3186e48b40b8c3ff02e1074e2f0874d01ba0d2c1b5875712122e145d78beb0f5e3264829874705e634bc0b78ad30a42124c27880ff0b1a14e20e2c019142a2a0c44c8a2e80570064090834b0056258c55b8ab11416004c3ab90df1236242448383ad075e2ebc5f588d716ee2b9c40580351a6a23cc0c381e901fe054440f878903a6048a015c12106960714009836b0eae246c48483af17c62e140158692838b00644bb8ac5142a0374541840b0ead048600c834b001a1c245238a3d146e1d5c484890f17c62e1443681210bc21bc451a93d5146a11244fe89470a8e186c50b867d16d23e7c23284e310fe220486c885f043611e45cf851f03fe4d5c0b14121946a006451e8a4700263ec465b400d801a0096098816b0306058401282ac80cf0ee40e2402591320672006c0190696186c00686f1004a04845448a0515262a1417a875714c22424483800715ce29344e485b307c2091450f86ad1c76391c0f791c10392019a090c019004a0d2c090896303ae2ada090c295004b186c006834b146e27f451c810f0eae0094483859715ce4cec5188a330de216cc0908334801b00641a5800d054e2a24546838b15261a348688a1e854f0d2c17f80130696246c1b58757075a0ebc4848baf1016163407f82a703af282c54b851d021e075a153c2a7141e40b450342a78eae24245f58b8501ba414c2498535094e0a9a17fc0191c2e4a0c32c400d80320d2c5238947147a3ec45208a3713fa28e42a58013021e19c43b0891b0eae33b44b0890905fa0c0417f8be311ae1e6c65b8283001a199214ac019135223fc729875312222f6c966890718762ddc4878bb912122ebc5c2863d052a1ebc03d8581040203fc2a887a7057a0a8a153cad30ec20be417d838e8033006463e86350c461b0c15346238ca61b0c3118131030605ac19e862304260ab412e8d6f117a235401c881109361bbc28e82a5032d1bbe66582ac8dd709d400a81c3082117e610085c717c62fac1e285f91b5e0c7422383a5113a4fca372ccd30bee4f9427e463d8f3a080431e46dd9b7e203a366d15d03391b26098818306464cfa361c6c30031102e4848be3170a2fac34787011b0a102c6c741c584ea104a0a4c367038a03cc0a446c788ae07b2362c4450a711b0622b906887f708741fd46bf8bc608ea35ecda50d291ade3a68747023e11f2358c74d0c2b047c30a44fda1521b641f084fd16651aae4de8e4a82732abc36d81388cff19fc54746a591fa1d5a34ac57708a6059400a4693956229f4077893a8d23294c5268cb714951a161af845301524bea33fcb650cd1156615d85588cd719ac29a433f83460cfa33ec9fd142e3db451a467588923dbc335c6eb01ae1c12276c1a309da0cfa334ca8d28e242a2333c2f5219232f232dc70501fd19163228d0a8a9728dc28e8a3884571d5c4838b77218e2b9c77b83e51da62b7c801802f0b5e044c2a5822a8cb30bd456946238c46194e75e80188c4718d41a58759120e2ddc3298c590b2e188a329ce21003119463a6803b0ad61cc231ac81500310f365598ac10b8e21da153c0191c423af43bd8c7d0efe0a9c5bc83cd096a46aa315c7790cc118562f0847d0e8d13e618382b109f1180e57485f6862f1bc418b45f396ee2b9c05342db85b61d5a2d0c21b062f1d347a7402b97c600ac3808b850b8e2394249884505f60e3c29a831724850f162e3869103fe17da19fc5f3067d00ae34783c4805300ac01380292252251a1b5c36b128d16565e0895a87bb111421e824301fd0f1638080fe878310ac38341858862201200cc01904fd029e471875e8033006420f8622803306140538018830b0064961818487172a342e38a88863f16f49788452830b061418f8a6114d6299c531902d14650c7e8e38018852f2a3c521878f142101ae03586a483cf0fa43ca413b883e1582081ca5912de040c17e8ef70be6211200cc01904fd02ae5f18b85108a4f4c5a1409f8a1a133438b40198032297c04f80ab247a006452f831f013d02ae2ed86b1030a1d4c4838b770f161e3436a85970cf219ec9708965052e079c1ee409f94ce02ac91e8a67015629b43a9890716ee243c46783eb07da027c3c485970276165c3ca838b0c6a29a209dcd71071629a204fc3ed030a29844a786d51ef61e1c2f08913013e0f04531409f8a3a027a055ca6d0ea6241c5738b7701561e2c370813b14920bf40178acf1ded04ee3a9890716ee1e2c0558a630daa0f147bd40ab830a29842248a6d0ea6241c61d8b771212208c5f1894f0caa147461e8f6f26ae1e2c3c685511ef61b842d78597054620641c580ab027629222b8c43100290f762ed86b10bce0f74251c1ed08a50e2e2f084a312260e2a251c6fd0df600540b2835307fa19a48df43c58bc20f1208ec11d090b166c08a802487bb1adc2d043c592260f0620f838b86be0ff41ff91bd00ea0b540af8cf4863f176c358856d0f0617041fe91bc8047008c3774019803229aa140c2fd1dee00ba115c48515c904ee7c08cb705021cec81b8484803309fc00c917914d900660c2813b0456))))) (q (q (q (ReplayFast.packedGroup 6 0x11bc2ce40b180a602bc006834b004a00643aa890917c6308c4838b77121e233c6ee8abf24121e2c60287890b8a13b2029c34b003200340298ab7015e29e447f8ab30ea6241c5bb8909175e34544b18ee302c61fe44c8800714a624445ed8ae7121e23c40588547117e23cc9a685af0a161e2438a8f89083e0b7c3418013219a06dc50540b180322adc00688ff15661d4c4848baf1a2a258c4838b77152e02ae28e88bf01c1014e1a5800d015e1d544848be317d600a4029802500321d340438ac90bc20bd4115841f0e8e297418683ff0a6246a2029c019001a1d544848be317d600a4487886d170a0094541921d15924a0c9ab80ab00a6017c33a406b8eae243c4788909170a241c28e830f00d63b3c07040af803200345238947147a290c34b8a350ea611243378909120e16342c78be3170a2ebc4118c3b20ba32dc49d8f810eea172c2e4828d040a058c07f879b0b7e205c138810d016202bc12f8a391ec62534260871081871d544838b77117e24245d78775121e23c4242830f01c20a8c144887f13d900963ab8909170a2fac5d787af004a2f8c01480c2804b1cec0124117803229c2012c7390b96009206fc6f10b6500962e4807b064a05bc18e400d804a04c4006818302d6067419182f50696006409985c503520a4c38481410a42147c06f812103f610bc08b820305fe16340d94117875e163c74240df80321c2414981a90282147428f85210a5644ec06e80df0d461a840b183250fba2394113883913e20d1c0cf81168283171405586b903ae23e44308ee510d2232c2c688bd0d46035c4488b4303f6050217fc52109260e3c07f85391186112a17dc58d18ad0be61d7858f01be40f2153c3ad040626ea0ebc3af0b1e037c5c441d197c62e145d788e5108a1ebc64c82fb071e4ff429a416d82da38ec20f84b308a5050603080ff110a1034288843f08d21242021c753121e233c4838b7713b214b44848baf0f5e21b423786670a461494600873d00c6192415184c3008601743d883630091018e2cd8c67033e376a012c025146e0034031843b15122a2c00c8a9312ae1d4c484890f120e2ebc4678b7715ce1ebc29686670e7a01740a040598a46149402c405d875e3fb456b405980c203fc42e840d089a1932012c00d004a016402e81d1141615cc20f8ed514cd074600c8ab714f21d4c484800714a6243c4678beb11fe2abc4b1841f042e07440eb8dbf052b114c0e9c15f1c7612ca0e8c01901ba0d8c55b89630e7a343c69783ad01fe124c0e781d11986074c55842178b1a111462841d786c61d4c4848beb170a23fc62e8ca726ba2b9421e82f905f604d420681b3075a085c48d405d94f22abc54b89630ea6129451240598e12003401281d700ba1d4c2e2890917c6308c02c834b11c901764b38a7b08921d4c02e89090e72172c2e48be3170a2ebc7b793d50f5e0c920ebc0190e1225dc541921d157e171402ec75315aa2424487820103f6080c5f18b85015621b439e87e3092601743d8887f0efa25540bf878f009107162e2852d028323cc32440c38eb2242447280598ea624245d787af17c623fc22580ff09262b9417d838f259e19b2012c00d147a28fc01280590ae6107c76a8a3280b328fc51a8753121e233c51e844913a21a0c4fe8a35147e50dc50b893102323b6c5b440258032291c4a38a390a961d4c2398909121e241c5c28baf119e2ddc61d930b0aa2192435193dd28010036012818302d6003402c832306960bd406141219e522d0a061c2ad003206742b9816b026206a406187391a46107c1d384b1040d030e0618201171a51942e585c902410166012819702d60d2c17a82ad00320c8c0ce81830a3a04c40d48b8d00b2172c2e480c302430c943508ddf00f5030e10086a3075a36ea02cc019033a04c40c1851d035236b469187710d91009600c8025152628dc1a58a8912ae00343ab8909121e241c5f18baf17d6001c5dc8b7715ce1ebc5268a1f1f2636c413082bd01fe01645428573009e23cc60f8b9b14c20a8c06683a10396137c0a090bd240101661a587571212241c61d8b77121e2ee40928a7300322a4c51b8baf0f5e2fac5f18957143e3e4c6d88261057a0f0c07f83a300661d8a012c0c30696003402c85730eb224240908007004a030c1a5800d00b21d644848121000e241c573890f10da15cc3a6841f027600ac2588465020a292c8c292a30a12360a090c01917d62e145f18ab7150648744728019145e4c5c70c8f4116863e546078bff099a0a44192405981860d2c02c8121152e19c47ac84850eae24244838b85175e2fac5bb8ae7061e4c2c3f581872699048602c80c306960dac3ab8909175e32643d7890715ce2ddc5c28be30c7a239403d818701c2288453a8201171a303c19240e18eae241c61d8b770aa2039202cc01901860d2c006812515422adc94182f5150648743ab8b951212243c5f18b8517d6122c422886d0a6a172406f80d700b20c941018bff052217f2061ca3d001a1d4c484890715ce030c3a68573083e00ac25881050696456a061c54b142e0d2c00c8a47170a01ec5bb8c3b147215445d7930b15ce251c0928be3146a112406186a303fe17f2061cb850366031c3ec895901c100960128a5280830104015c41f0ac9009620f84b0801b009400c834b024200344ab8a89140a2a4c17a8a730eae) (q (ReplayFast.packedGroup 6 0x243c467800d015a29a402c8baf0f5e001c524816d0389016604c8709175e1ebc2938a1b0402098453180438b8a010c02c8666804b1bcc396872f0a2e0092056c1d10e121d544848be31846241c5bb890f177202b42e280e31442010c50e40e38eaa24244878bb9120e2ddc5f18c23015a001c621868301c6293c08c812081c724245f18c430d061c2461180070232038c090c3f109661bcc229872f08560092071c5c50086292a056c709175e1ebc0038be30a4e289c52a82011b620af41f886f314f6303c130814102c606cc34188270fb204d40de85e705c207bc0568e9b01c502c600c8077003a45ac51f8755016228c40908a39146600342b5890f119e007451f943702320eec49884650daa22848e081270ac21d043928c890f8104863aa8a17128e129451a40b1803a28fc3aa8907142e2b9c212407780aa0074006852700ee004c6df8755224e24244a187bd145101de009801d147e290450b917f0eaa48245f480771212241c111821f17c62ebc46b8b7722a224143ba8b2d0f160de443a40558032007455f85c5145e291c3aa839b1212243c4838be317d6233c5bb8055016237745df40b18032291c5178abf262e2dac26586550e1202c44bb8120816300644bb80b11e621a9a02ac019157e171429689d912ee4aac1eb8be90f1641cc0d180550f29037e17a8319183d02c61d28b62803b0064058800d003a1c2406f8527056e17840db83ff089e0d7c005843112da005433c868126ce09cc70141b7803217843aa8909175e34543848009036e258c52983f1061a25b412886831a821dd4533881d09760bfa0dbc0190bc21d544848baf1a2a2f8c38480090d2e242c88581b70eea207425d84c51b623e2450c86d500520c3417fc9810da6107413a9262856f00643aa8909175e34545f18709001a149c945929110162c7c1d7881d0fb613247c48deb1eed00b600c8ab70e122b1466c802d1022342c85482b709d612f40d188e685df006454140b18032003400e8ab70eaa24245f189070e1225dc06f8527145e4c5c96c8d6f07e22b14128868307363d045ce82ef0e721cec19d857903de1e9c50a8a8302f6034422380b10cb50bbe00c8a2f156e00341cd8f410e7610e478b81ee85bf2b9c5bb83e508061e32145c3f104a312e464f42038eae009e48480071491007600e8a67003a29b400e802683a3107c2b58608825f04bc2dd402781be00342938117004e06de3aa8d4112122f8c5d7910b0f5e1dd450d8db11039009e00685270d06004c35186a1036e4db48ac8ad7080e01740138462836f1bc425c85e71f7206f42b882d482df0f9485a8bcf0d9e123200ec00d01be00745598019144a2adc4b1852714f21d54147890914a62ebc0b78d410eea0e841d683af103a1f6c2648b691416072c860852f217a15c20b7c6830052004a0a0c75712122ebc3ba87730f5e2072090c2f50f31007606f801d0032003406f8527159225bc9978a2b0eaa08044848be3175e2fac3de87af1b622b0401486830ee604360868462805316cc7dc896d08621a5200ec00d0a4e1d544848baf003a001c0a087730eaa24245d787af000e2f8c5f580290242246c02483a1103a170c25d84471b6237ac50c86f10e4a01d40e4852f01ce42f412286ea8283003434180130bc21bc433c85b320de28642a191590c5d04863aa8909175e1ebc00387bd17c6287453e8a4b040236c437882610b66118c6d4401d80321d544848be317d600a44838b77121e2ee451793171506303c0a08121142a0bbc74d8fa5003a27747a08b9d085e111c14481b2824300640e590c10a5e165c2188b9b1cea00541d090bd14b9007674d828b003a04820a0cb9b02f6307a022c0450029049e9c18da4824300645f58be30a4e1a9c0f481b30b8e20a48528a83181e011c09a87990bf223e2086c17d02fe0c82033c1c900cd037e51e800d0a4e037c00c8a4712161d544848baf0d2e1dd44a3890716ee22fc573890f11e2208c5f180af82fe1a5c024873b0b8e172c77b80af0fe2206442688550b22017c12f83b107ca040480140df94661d5448380df0032291c51e875512122ebc3ba83a11a82290c4838ae716ee2f8c4a3861b001a149c024873b1f62171c77b88e30de21d7c1f28a310b660fc471d856d002a072485e40df8032290c5738b77147a291c30d868300261a3437885b314624564053c3e51dee029a058c755121e2ee4478890917c60a3416e85fd0e2e09442478de280f71a0c06f8012809305fc2fb9375051a118a012c2e9002900361a580250262060c0068213009220e44768929003206a434b816b05260bd477b88bf05f202bc058891f1182222c08681630796148403d410d875a080c79b40b18f5e3b8c0b140af879e16bc1238f8680930064012813103520034109818302d60a4c5d78ee30d2e1dcc64c8be3162a2fac5c281d1094e19aa012c025151228dc0068a8f06ae00645498a370d2e255c485875512122f8c5d787af0eea0ebc50f8db108c50096024802514cd014e00c8c14804b01240578053069a0092029c01914e2012600c800d015e014c0588963156e29e45598aaf0ea6494469f88ff1212243c4838911175e21b44678b7717b63454771878b036601840f8816303461ed445a87fb1322043426084ef269a173c24b91f900920d5c093410d8f16068c04182bb0c4e) (ReplayFast.packedGroup 6 0x2b421980ef043e04bc65a40ef8eae2424487890712222ebc5f588cf16ee2b9c5ed8c99259a03bc17a831b075a06649888a1d1452173447982288333365c53e8a0f042e061686681630ff22642075ca1f0eaa243c4678d97151a02b62ed86a90159018e013806303520a4c0b581330306081c17b8007112a232c494819d01d6065c28e846f0066075c0c2825d007200442e686290c5623e415a8255110e1f1c62e8162830b001435485db02d606a4003892907ca1e2c36a867b0cf22434970861681d7151c0b58207035202a6003892910720bdc1f285051dee38d40174063804e018c0548223037a07bc17781b7067604841dd87591212243c4838b8517d621b45bb8c3b21763d7422f80330b36048415b8c69079e049c798816281531c243ab8909121e241c5c28baf104621b44678b77187602a44a38a37147e28c451c854b146a4c2c634867108de11cc2a88d6104660f3c14d80e103b61fd444283a90332144448d8491050a10f4323838281531d5c484800724e629544a58a4f04022932031c54700c602a451f8a31146a45fc52085cd16e61d4c236890716ee03aa054c063015205363ac812f921e233c18c40eb97d21e2c63481e68153018c3aa8909121e001c467912480c7009c00280630d52176c20f856d06be114c9708617121a19ec37a871f0349018e35485db19b63b0a013c06304fe018c002802701521d544838b7701d6054c9c48fcb0b2e140c22986c105a903ae05483f10bb61aa437981530bce30da054c56b1fe6107c033835f015204bc2b140678ad6107c342402780c61d545198027022d018e002805500ce018c10381a902d604cc0ce8197000e11bc43488cb19760974354856d01d61aa42ed82ad033a058481184390a86185c80f890d030a114a031c00500ce018c03ec1bd02421d644838ae7084a049a031c055000a1d540338063128e28fc51c8a35094a285a031c75500c60532033c05507e201f400a82e900ce09d436581531f96140c1228415081e15048e085b50b62116426e844105a901f628b842b28360d7c365840900f9018e38480e30d5215b403180eb8af2430476c853f08624f1c07540638eae24244878907000e2ee44368b7714aa292c5278a1913fe3bd42378063008e11d43768aeb0f150536484890f000e233c52a8a4b149e0f644548a56815b074c0a683b92382168c1fe86f5015905360fa814d05d23692077c90f119e037437f80ee83eb074c0a68cf50836369410c82750dea07d2113c1ef000e2932100c757120e30ec5bb855112122ebc64c8beb26523d643f580e483f7124c1138628808b074c590867b0cf2168c2f38273083a0ee402241cd88aa10da0a6c1d306a60ffc20e830d08a100364a58a55149e28642528a4a800b010c13f804302d604c40d48293001a149c1fd8197000a00e412e82a70f7a23b4494814d0426023c6858b0f0e1e166c78182a3104a0b8c6b788bd11aa19120a6c709001a149c021816b052604c40d4825d0f7a24a44068039054e0cf41568201258a26ec45e8b0d11aa24846d5881d097e197c33286e90dce332c6ec85230a4a1e5c6ba800e800b010c1fd814d05a600140b7c5e107e215b44b6801504ea364c0e64005808606a4098816b07f605341098697046e081c17b9343000e001448f8839125223048638ef702dd05360a6804302d604c40d480e3040e0e9c0fd89bb04020ab20fdc6f10bc204c40d486830cf60ab4129893507ca20ac4218fe4829b1954021819702d604c409982cd029a038c103414d83520a9c2e2829305ee001c1d38d1f119624a44dd891f12320e044ec81fb11821f5442185f50a4614940ce8447085e206c0a6936e859b010c0998197008606a409886a10d4617140b5800d0a4e038c10382f7000e232c494838113b20ab4100893507ca3024415878d059a23e42a48624859b06a40b58207074e0bdc1498463203605cc415884311f2405416685230a4a07641f4800e87f7074400643df9bb20a8a0e6c273039a0ffc61b43db8dbe14ea1ebc1511ca20a8a00cc01909590f2e00c84ae810f006404343c380324d9a1a2c01906890eee00c91ae874b00649d543a3803237721cdc0191e310b5e00c82d68197006406543998032371a1a3c01924390cee00c9282864b006470b432180320f6a18ec01925550b4e00c82d286330064975430180324c7a17fc01925b10b8600c8980856f00644bb426180322b120d4c0190351088e00c8a46843f006450a41ef80322a4a0e2c019159106f600c8abe836f0064550416d80320f7a0a0c0190da504d600c8ab6824f0064517412180322972021c043147a00740908a6700322abc5599251156e1d544838b770f12165c0018ab116fa0f84484800714a601de1af869507fe0ff413980768243010c5338043003a28f4006805500322adc3aa8909121e001c4678a5324d2038e0e980e3021b17ec00540e381c6074c8e083990b060c32071c6ad0b2502c60e9839925e609d46d2841d06a502b66d2835280ef0c3466b40598d461dd414685f680ab15ac20f90c10d09010e00c800d0a4e007402a807701621d544848be3175e2fac6118059015a08dc515820116d610e4021864b1a65010e1008099046e2ebc3d78be31846149c1308042815b1ebc55d8a27121608046d8810c80b300743aa890917c6308c4838ae716ee))) (q (q (ReplayFast.packedGroup 6 0x151c05d80c9004e107c0cf82f50eaa289c487890707ce23c45bb8ae711e600bc1f080770031076e1db84a105a9006655c8eaf003221420e0cee302da06b62d780be833f02ec02180c90eaa241c5bb890f119e151c00186db16fa2fa41f08107035a067c033410796fa1b6c5f481a30eaa24245d78d15120e2ddc48788cf11e22fac7718c9905ea0fac3e287951622041a0d6c1a32452215c1f58794833f15cc20f80770a8a4b44281820d0b8616aa0c3c2f50f8a041a0b6cd151dc632640b140bb817603240b6875512122fac0038b5d14aa286452786db0eb905b606487551212001c52a8a19120e2ddc48788cf0a8e1b6c5be8be90346456411283e7106d041e36d88bf017d03260138abb14860d5c3aa8a2b120e2b9c0648a11020e079c54e414f87e215b400a4107804e03245088abb14860d5c3aa890715ce2ddc48788cf12122fac515896f029e2a3c06e8efb05ea08945e6932913e2215c1e78107092a1aea0a7c0670193009c55d8a4306ae03244b7814f153a05b45479279040105b60138a4306ae010c0a8c50302a63f2a0a7c125004e2aec52183570eaa241c5738b77121e233c4848beb1456010c064896f0a8e15cc17a822510e24a3c44789f107c204140cf814f151e107c2b1932910ae119411983cf0c4a1f840b1873920ca1634652414f8ae615142a091ff003701bc13686b51b22006a096c59b07d21e3206bc4c51f1103460a28e66819329641478a2a818b13dc83040bf82c61e842eb871481770d2c0138a3f148641dc51840278696009a022ca6914c6297c1948a1a80832ae44b58a9b14fa28a42528758806f286c16d8a6a8067169c0e1856b0b75009e0028027006600dc056827e806f009c01981a902d6081c00388390082058402280372676065a01bc431035205ac103800710720e9c17b80050c8217643a680bb0ad6060c06e831b04fe20ac01b81c3108616f46f0851907ca052c1aa91ad06a502ee938802a808300cc013804504fe00142ec8641007e07040208431035205ac103800710720c4428c90b50436019438d845306be05640d692e10c3201d2032c6410afd01160198207004e1be401981a902d6001c41c8005008a058499d90b50b42065a022c033004e06a40b58007112a20e400286410bb200fc02081970306147485a821b120611946cf824d0a9d00ce002802700660fc437c80450c82176428b842b0176114c211815f053a01d2022c6f90bb2190400a80ad008a02fc0af824100ca367c3a186391b4607ac1cf40bf8c821764365872f058e0b2417382c30e8605b41cb40bb8bb2114c1af815f0a6d02b61f880838c821be405681c9010502b632086f90096020e365872d0e5e1464062404b877214bc17640458c8217643a68c5f07f20fc432085d907ee127a019c0270066012c5198a391462001401b8a41008a27f403fc0ad0eb5011651c8223128e00140228a370a961d5c04a8909120e2e145d78b7718764c2c2a880e507ca3ce2025c0050c8217642a3803f13fa1d5c4838b7715ce28c48ac83e511c61392020c4230af202ec29f8f4b0a0603d46014033804e00cc08b80270066080a01fc74d0ae60102019c07f000a00fc0db80370242020c0f782ef06760bdc13082b7024e1d5c4848907170a2fac7da8ec115ce30ec7ae8f310baa00cc0258031088a14d406b9003216a117408a8221079d012e67f8d11088a012a041c0050106087c05f8d17024d02fe0028083043e06dc056c90715ce4cea041c6410396430405d8ed90a0614bc2188f4b09060794481407f972602b401f8005006e2e145d78007044e165464c8a5724e6293c01a907b0eae03fc070890700fe020c5bb83d6815b2e4c0028045007e00dc5f5800716ba292c52b8a4f0eae241c5738c3b22b23ed450c89ff24fa018e2358bdd01a20322022c641218202ec096403f807e048418080050eae0bbc20f874d0e12243c483886d16ee2b9c80190b5020a086c01585691e9e15cc23286d50df2049c10f8791031e011c1108ff7098500fe01f8b92808301042af403f800a19040228063007e176462f874d0a8e2ebc5f58007006a41ec64c8b5d149607c407f81630eae1fec4878907122221b45bb8ae717b6264447983d7030e054401782470f12130450c90cd092227fc21c85f1191e3c22031c2271725011620f874d218215ac7f98c2f005616ec05f81c91c7100fe002803704c200fc52b40378c82204c354814f006d009e056827f004e02b40c1813302d6018c002804504ba00442e682ad03b6065c28e827b0339079e17a850083b7011401c825d034b107c0ccc5cd2286061646b84c70cbd02b60568063146628fc002804514820b6c50b40ad815a29a40568117030a02b40138a610eae241c5bb938912122ebc64c8ae7121e233c4a78a6b189a0bd40c3803520f6428c24c81fb01fd061600280630d5215b42ed85ed002a10c414a40ef83a614ca056c063004e001402280ad12ce06f455c8a27151603bc54c851d0ce21d5c4848907175e2ddc61d830f193241ec2a8812f87ae03fa077c1bd1516011455c8967086629ec50687551212241c48888ff175e2ddc5ed803520f60612056c00500c6011401380ad01d61d54484890f170a233c2ca86d11b2e29f42528a9a81d7287c16d8a8c808b176c354856d04ea01141f886f2815b018c013800501d6) (ReplayFast.packedGroup 6 0x2400c4051803605bc00480270589006e004816b004e006c0288133032e067410981830a3a35b42cd82b908de1b6c14981a9055a0bd411283e70c4e0f3c4658baf02d902a62ed86b307fa15b42e040518012009c09982d300a20ab4013800904261b6c0d4841f00c612ac0cc825c80c7107c00e82e507fe107413a81da803b107c27f85748037002401382d30036065c00e82ad02a200240b0813302d6346c0ce401b80ce009c004821302660ab4169856b00a215042a386db02d606a417a8545044a0f9c66e83e107da006c255825d055e1e548e4405180120076013821302661b6c00cc16b0352141410340098696014400c82ef004e07140938755120e2ddc00481b7161e088c57388f3117e0f3c17a890f11e224245f582ff056e05bc13083a517d23ed4344868b0b2e058c22980df029607dc22e852502260352004c051003a07bc01381c5024e1d544838b77117e088c57388f312222f6c4848beb00120bfc00c819305de087c06580471b1e07f40928c8b109a0eca00ec0510eaa241c00c801d017a0312028c34b00a202a40138063128e290c51c89fd142e034451a40d78d3e030a068c75b12222f6c4878bb912122ebc0f2804701a2322c3bb817902fa0e42068c90716ee2c3c023813b01a2058c06b40bf88320b52031c051003202a401387571212243c4838911175e2fac4788b7715ce30ec5ed92cd01b205bc0318d1501ea2c3c05f88f3117e223c1e781630d3a3504262870d070e04ec5c140f58eae24245d78d1512222f6c966890715ce2ddc5f58a0714ea288417a8bcd117e223c0df4063804e2a745088a2b14fe2b0417a810f1f6a018a06cc75712222f6c966890716ee24245d7802700124cbc96b8a1913fe292c68a8b0f008e034409d80d702c60ebc06c877702f20e4206bc90716ee243c5dc85af079e1e2c781855881a31d5c4888bdb0b360342028c1cb00320074054802700a2251c5218a39142e1d54484890f120e2e145d788f116ee2c3c45f8dd90546035c2a58a3726161edc0708a310d3e411448d86d51f5a0e840eb40d7804e014452180a914721d544838b77161e006400e89091bb222fc1e788190fe22b9c41185d90af214fc28180f5039e479c13e820d01ae16b42d540d7804e290c8ac8a3107ca3cd40b4900280a3072c00c801d0152009c00480510eaa24244878907175e2fac4788b7715ce345463982f511e622fc44781ad01ae009c96b906d24e603820d6c0270eaa24245f5888f120e2ddc45f8ae711e631cc5d78d15121e21b402780090396006400e85d90af214fc29e8503019a03d421c8459183e01d40f981f107e216ac0d6912e83e3009c96b8a19149630f41e781630d3a14346598c9681af035c58783cf02da01740b184bb0d3a47046a084c50e1a1b542ab81d78b66039c7f840d7804e1d544838b77117e2b9c479890f11e224245d78019003a1764542802f02da0f842d785d7079e2fa438684df0b2e1a0c1e585d125fe0ffc0ed40518396006400e85d90152009c99780d70af2013c28183f1225e014410685ab035b4edc21590e481af0bd40138a9d12de49e43aa8a8f03ae24244838f59090a2ebc5f58b7715ce1fac47180e4817f1d5c4838b77117e2b9c4798909175e345448788f117d60dac44780bf01ae1a74286870d07b6325a06bc163035902fe45f802714fa0e1c3438d5b01ae02fa0e0c689103906b647988bf0359037698580e081530d2c06e80a9003203141b587571212243c4838911175e2ee45bb8bdb038228d44fe8a37117e3b8c50b8047032a04940f281630b1e322c56b41e58d3e0b743ba828d1d3506560ca89e88383006406e80c501521d5c4848baf1a2a001c4888bdb120e2b9c5bb890f11e22fac1b5801911e622fc44781c102da01dc3fc85af079e26445f485d7014a1c54341868703ca07c4064828b141d07c6501857d19a234d20f2c9ff0192292a0e0ca05143e29cc0dfc047024a058c09dc69d0a1a35042648b68824b1d5c4838b77121e21b42d783cf020b42545f440dd8ae6049400c801d0e9a151c09d802b08fe503c3aa80dd142e0d847e58a3081bb009c00c874d0ae604ec01584810b3e1d544848beb18e6241c5738b77121e21b44788baf039603741558105015200240c988f313e2292c50c906d02da16bc1e787890bae425411f871481bb107c2b98f0f09ea16e2054c02714860bd44b780190a8e02a453f8a59032628440628a8f052e1d5c06e82f9075a24244888b8517b606fc0f887fb019228aa0dfc58d0d89064e20f8573096103467fa8c66819303740c990cc818b107c01386511fe502f63a6856f05be048405dcfcb018901de68a81c0803300640938027037a088c03b821f06c61d544838b77121e233c15b83a317d21e2c0d18ae716ee0d8c17a82251146215c05e89f080ef009c00c822306ae1d544838ae7121e233c09381bd056e0e8c5f4859700ee1d740db40778ae608940df89f080330d2c00c8a3f0192009c7d780bb16fa0f840018a4117d2165c03b40198032079454c80bb00860324013815305ea01743aa8a27120e21c41f38b77161e376478d867103ea2a2c068930e83eb1a7414c8a7a83cf0ffc76b41e581921d544838b77003202ec00186db16fa1e241f0859700ee01020cfc7db0e19061e3aa8909175e34544838b77121e23c45f581868033)) (q (ReplayFast.packedGroup 6 0x32a00dc00714a6005e02c879a801b01f400d800d247a005a00dc00d14d2006c04080f506e2037200dc10b02a6003400d864f020f041c002410b8a8e0374006923d0036176c3548b65083e151c5e98e83179e1b5437685e70cf619e43ca83fd083a063c00a91c504ce128c03a40f58eaa241c5bb890f119e242446b8baf170a020400680dd14d64e2477a86e30b9a330c6e6859b14c211c415d829b006a4c2c43d855d093a197a06ec00d0eaa243c48388cf16ee4e2453585cd19863734296810a810300149bd80670e1200345348757120e2ddc487886d149231a45318a1b1402297c77a812d08de11d2006c00d00f9010600281cb06ce15cc0a3400d801a0374020801b02a602043aa8909120e2e145d78b7715ce006403780f5025a0c3c3d58abb084a28aa040c11311f501c600283ff072501be2ca89568083001400d80dd001a1d544848907175e2ddc57381530032020407a8371210e01042ed81510d5201c403780cb1c9e46643a3815587fe3baa0a8c0050bb61d1c77580e587fe06ba020c51d025a010456f80950dd20392040c00502260494365813b003e393c10785df1dd6116474c8b3d23a20bac15482630102145c00a843122d9020604083c10b6d04ee002812502321b2c04c85430a3604ea04cc00508b2115c30680988277001430b85431126023428c844118ed049600281c9079203e40c6854306121b1a08cc0050d962fe427d87450bbe146c47a85430c0e2cf2089c0050bb639c42b684050912079a083c5db0d52040e2f38bc481eb2a2ca38942e81bf001435491d100ea08441758e01270e495c970845b085a369489192df0e86312c2b48c450de503763aa89070a8e006400640d981fa114a065d2e10496116a064c0050c260ce2062c0050ad62e848f38073078e084436582eb02ae0aa4775940325be0e546d2893d07a616ea05ec00704124292006c0bd001a1d5205ec755120e2ddc48788cf0a8e295405e8a590db62df43c481a314964ca43ca91f9143102f63aa891117b6241c5bb890f119e2ee452a87091432292c21989ff008e4ca405dc225032a0a1c42b836c81333bac04692de80ef1b6c43e402f800a0d7c1ff83fd065643e43578b1d1ece023200dc01b005e06f40908135036e1714021c2fd0eaa24244838435108900be0178aaf14a60bf41f2928f144900be017801b0086259c52a8a991516121417e83e50eae33b411589070b8e17ca021c02f003617143aa8909121e241c5f18b85175e208c4678b77184601644ec852d00860176527927301ba2932017c00500364dec0178a55153201fc506402f8b8a1d54484890f120e2f8c5d78823119e2ddc61180590a5a00bc021c019025a19241d580090eed00be002937b003627fc93e8a4f18762b9c5258e0f27b211bc233878706861e8a00dc02f003629242a38024805f151c01281208037151c00d8a53004b1d54483801987ca0bf45bb8ae7003239d200dc54700361d5c4838a5507ca0bf45bb8ae7268200664718bcf0031006e0e885470b8a08dc3aa8909121e241c04c886d119e2ddc57389d90a5a010c028801b07ca040a00dc75512122f8c61180990036004c341890716ee243c46789d90a8e0464012818f07ca00ba028d4710501010e5f185c51846074452689590b8a292c2248ad5086627fc50c81f916c20df47cf40278d06066c009401b8eaa24245f185c5175e01644838d410eea45441d5881d088603fc58a824280333bdc3ca400982e63782003c313000b001c002827e800f006400d8005069a009c3aa8909175e29b44a7804314c205b43fc8007149224445ed890715ce2ddc48788f105ea017400488bf11e6155403b85af079e298c2eb84df0e9a3e2452f86830d0e03245358a011f7217c2021c005069a010c00480270eaa24240038a4914da2ebc68a890715ce2ddc17a805d129e22fc47980bb07e2298c5878051079e3dd40b18251029e1a747f8891b02be09041d083ff07a90026002800904fd014601380050f12165c1af84531cd237a42db4009800a0d340138019003601440048a69129e3dec53080bd0eaa0bd43ae867105f2061a05ec005069a29a40838a6080a30144002834d004e29a45318f7b002e1d54487890714be233c61d897e80a315ac002834d004e3dec5f485971de20d7a00dc005022d00660028a32801300140138a6c800b0d2c004800503060ab405e8197004e0144047801906ee0974109816b0352006c2cd859905ea0f9c17c80ca8037002405e8197000a060c013805104ba084c0b58293018a06a2002c009055a006c002802700a2023c00c825d0bb2084c0b582930352149c0ce82f501aa165c229835f02be39a406c901f0a86116422b91c100ea0c3416a8269041a4ee41cb821b0e9503660e585790b7103566858c410c3a24a449682dd175e23c40e08e2a8197147417a829303520f3c3f8816d02aa247c4918f6b0faa17542c48584818b31042c6857a817b006c0028009004e0144047801906ee09740d484ab042605ac1498547083e0ab417a83e70176060c17c80bd018a24a44968baf11ae06144788d151dc6356c09185d50e1e07a40b340c5a1520fb43ca8247014a379c3d288ed075a163446b818503d2048c2ea90ac817b342c620861d1252163416e88d7030a0d7c0f485d50936207c72640bb8e9a15ac05d80c48033) (ReplayFast.packedGroup 6 0x295c01a86d910fa47a2046ca7f145628448ec8a9c80ff001404b801b0a4e04949bd87551212241c4888baf17b64b3404686831fe235043ba817f00fe136c09d407f800a025c00d808d0d0635043aa8909175e1dd40bf81251fe24dec4888bdb259a241c293853d0ad602641d487db00fd02663aa891117b64b3452c8a4b143227fc0688a4e811b00149bd801b001a025c3aa891117b64b344848baf120e049429385d917f20474081808d0132393c6a0877508b205fc09dc07504fa1f6c09d807f82ae3e245c1807f0031055e0b48018827729649df8a56823b00142a1853f0c1a115c2744099800a003400d8125012e1d544838ae716ee4dec08192cb15be400c00c810f170605a2046c005011a02640ab8fcd11260cb4197844112f631da081c0050bb22fe40b384b501ea01d41ff809904d62c74319815c81eb00144498542812f006c0068025012e039600280790d9607241e48641119a0394027813f01ba14bc00a82e908260f8419a85971791028e0038a4d0146293a03cc6410bb21844970807881cb19042ec841f07f2060403c835303da1b2a03cc6410bb218440a880790862070c07a8f7d00e90366003875512122e1456b86730a71025e006801b00d7001421191d10c82054403a80f9061204ea012c64102a21bc44098f491d863e748788317012e18e200fc53f0a7a033421c8e7714f228941c88a0a8037007c009802501021d546a0817f1212243c5f18baf11e22c7c00d8a6b02b229b436c852710fa067a00dc025003e03643aa8909175e241c5bb808117c6006c1d48013163e35040bf800d0c3603940b6806b0cfe470c862811c81cb151c00c40d9804a007c3aa890917c62ebc00d8013163e241c5bb80e50206470a012c01f004a03645c9815980262f8c5358a5f14ce26d453040d9804a007c0098757123624245358be3175e202c58f8a670113149c06c402582e6056400f875512122f8c5d7801b00261dd41d483ab07422c7c4838ae716ee003402787090c36029c00c812d027e009401a8088827f00141b3819103960ba4175852f082200540d88431027e0c440798c9083031d341fc91a50a3213542de81c3174905ce38480e5803e004c3ac890917c62c7c4838ae716ee2ebc293891b00360e840b98025803e004c6a0800d0c36029c01280e5030105ce00280f721ee3f6c2a1906f035d05666518547003e1d544848be3004a006a072c75512122f8c06cc5c70091022604480fe8037004c58f880b0eea05fc52b8a530b8e4dd400d40c796ea2c7a020c00d0c36029c52c401f801a007c3aa890716ee010406380d902b23a0c2cb86090aee114c2bc84d9185103661e180050e9a178431f874701ca1012063c01f0eaa01044838b77001a178406c80c702b329243aa8909170a01bc5d78389120e2ddc5f1929f14da1dd484190c702fe299c5308a63162a038206cc6b70009031e00284b902ce0bc49bd8e830b2e0c7a020c01f0eaa241c4848baf17c61954006861b008203643418b1f018e007c3aa8909175e0364341877300821dd4006852717c62c7c0b983a9103a12ec0bf87db023e241c5738b77121e23c42f086550c36029c38686d505c2367c31c821b030d0366020801f0eaa241c4848baf170a1954006861b01b201bc063c0c7023b2b9c5bb8019025a029c58787ab1512040e17e822a818f1d544848b8500de241c61d8ae716ee2ebc5f18a59149629348aa8a4f14a61a4450c811d1dc64c2c34d80c680e3001477583ff00e20f240d740d9801a007c3aa890716ee243c4788909175e2f8c29381c10daa4d1c97c890b0d2e3e1c43e8b1f0eea131440e40938d620012020c005001a1d3400f8614805f00141b385730396462c020401f800a024c3aa8909005e00345d78103035a1a0c3ba83f3247a0e843578823003e0ac435289b90b2e036200fc0051c7615b491685e1038e03cc0c6814b02b2007c1ff8b7b166210dc1af833704a611942cb82f3070a0a820acce3b02b20054378848303da08b461c87270c7106b600680930de2178425c867b195e030422980930eaa241c5bb9390818300142f38eeb0cf20ff433d819b00ea0c8413580c1066d040e002800d005e1bc42f0874d020648b40b88bc482070014081800c8337179c0ac933303d900be0498755120e2ddc00686f1272200ba049c00d037e073c0498e3b035a062435285971911024e00281bf001a073c37885e10cf219ec2f383fd195e3bac8e8819b066e03f404986a4839f001437881c10d5a38ec35791d101f215b42a190f90392181400f8277129241d20e0c0050bc2059c33d85e7195e3bac96f80f9099e02320dfc199001906b687b80048207178408140a785fa029a0cdc00523a20d9c19c80e901e6133a0ccc0050e9a1bc42f08e71080a0dfc1ff81eb1661064e91e87570462241a0c7c4d70009061e3aa8909175e1dd45f18b1f120e2b9c6a090b502e7001c3aa890715ce2ddc48788f11212208c5f18a5914a602be45f80ae80d70ea40bf8757120e2ddc48488d700d6048e36c8d0b21520de4091406b951a2a6c0358a2882db2acc547927915820f348bb8c8d060a0e3a0b5cb77003204b40b48b0f0f5601fc502416980fe28420b3c5e100e6162a0a8c0050bb23f12085c1ed0acd03d6218825a81bb070c18140cb83fe1e6a040cd9d0ea901f68cc861109a6)))) (q (q (q (ReplayFast.packedGroup 6 0x233c03f805d15663b8c03289d50ee6202c341863b0c1605ec70a813880cb001400380010086348402d875312122ebc02e8ab31dc62f8c03f890f11e20ddc2c7806525223ddc43e879a80cb001c00280011a42010c02d858f00ba1d4c4838b77156622fc4848baf1dc628941ad8a7917c601fc573890f119e2ee4478811f03960d9c1da830706ee039c032905b0f3609f482280771a3a01d42f486d5155e086c1fe8637166a08544f04065800a1a0c34f860b155e06ac8fc83ed2699017600280430002348402d875312122f8c03f8baf0396019402e407f818e25ba032c007170a2f8c9ea8449175e00041bb80650b1e01fc0099291010a1b5a032c66f00c901fe0038b8517c64f54224800106ee01fc34b905b1f020216065820480ff00140038b8517c64f5400083771456095c03f8abb0c161a0c82d80cb1f0101fe2248be3044a17145b58dd112b211a42df405d873201744a98a7f12161a5c771858f162a030c2d48a7480b7255c544805b151e1d5448586971212243c4838be3175e208c4788b7715ce1dd400380ae80cb095c56b8d41052200041bb86a108920362021c005049e0002006c005076a0c1c058400180020034567402f943e0d94502400d80023a74021800d00020dbc00d825700b61d4c4848907170a2ebc5bb9083210e3b8c863802f00de058c1ad8555144101761ad8a1c80b70d6c50f4057800a072c1ba82590bb615cc0a480b91fe23e62028c12d0f5500be027802e8087000474e800106a2013c00281cb01350036000800d159d01069bd8004807f0d7410f403d8de62eaa00dc35b024d0036002800d00020d4474e81cb009e006486a841523a20f8428c8cc118cd0066002838d05d2056c09f945506210036002800106a23a742b981cb009e051c08d847b05d2105c21091d08013001407b8005023a187c1e481188003000400481c502421d54484890710462ddc57390c706020bf479a90b520063bdc5e78233010a1fd440f82fd0202076412f828300b6403a004c001001a0024012826102420c0408b82fd056e01ac09381ef0eaa2424483882316ee2b9c5e78adf11c63bdc85a900304660f3c10e87f5092a040432e88f880130004090800d026a1d5c4838ae716ee1c2430d8019014e171c0214001801a006c004803d0eaa241c5bb890f11e224245d78001007e29b43b9877502fe01045358a610db242a4685921110fa068c0528f030f2a253c036404182aa3a0c2cb835f000a0ff473492e10b7a16dc70093cb031100fe01e8001260e003400d8009007a1d544838ae716ee24245d78b8500021954020815517a61a7c03786e114920064530930b00d900f600d8009001a190400085d9007a1d5c4838b7715ce014401f8bd31d061b542cb8065043642d4524405192361d5c4848baf0ee605fc4888bdb121e21b45dc800d003600940008a6b120e1c242f592cd1492025452f8a1b14022984023858d02c606cc413888110063e7c05e85290baa0f7201ec01b0012003400086831abe4b843ab890716ee1802004c03d001200040c9403d800a000400d923d007a1a0c7f880f90a86115c3078eeb12a100f6002800d003600042ec8167097203d43aa8457120e3bac5bb91150f163a0c24186d50b2e19ec0f586390c1a03042294009800a003400d864102a20094211807501f2150c22b875712122ebc085820f0612022c7a540018eaa24245d7807f007a01743aa8909120e24445bb8ae717b60024000895706d2015c05b40098eaa241c03f80090d061dcc01e877500a201741d4817f0246025a017c1cb083e15cc017409796ee2a3445f80e0805f00bc2dc8e6906a5014601e805d00121a0c3ba83a90ee605fc03f80970eae241c5bb8ae700a10176004868300fe025c52c8a570eae246c64d8909121e05fc5d788f1027500f6004807f012e006c0068ff102aa1d5c4848907170a2ebc037802302d60262011c00503920f241b3803c8013025c3aa890715ce2ddc48788f112122ebc03f80090eea1dcc0bf802302760ea4028805d1e6a25aa02ec09700fe1d544838b7715ce24245d780090ee61dd40bf8023121e23c409d83a900a2431c070866880a325bc5608a8f25f2400c62c858d0dce06840974023812e006c006875512122ebc004877500460ea45c2807f02aa01bc4838b7715ce1954020877302fe243c43688f10032431c028806d01fe29cc50f94710fb6132404f90891d4d008e0028097003600343aa890716ee2b9c32a804102aa24245d780090eea0e8448788f100fe026402e836710fa032436a820f0bce050a004c097001a1d544838ae716ee24245d7807f0c3600249658c5915be0bf400c8dd9008616642ab8e3506e2195c3d580228013025c00d800d0eaa241c5738b7712122e1403f865500821a7434f80090ee2028c1d5815500de025c3aa890716ee2b9c0208909175e17bc028c07f0eaa241c5738b77218e0144070c01900db14740704051a18e51c4028806d07bd028e00287710eaa24245c2807f003600344a58a4d0146036488a843902e23baa004c097003600343aa890716ee2b9c32a80411212208c5d78b8500fe1ddc0aa806f00ba2ddc8638019025a2c3c151800901fd01763aa8909170a01fc037890716ee2ebc45f805c82ab001420f911502aa0d7a091c17f120e2ddc48488d7024504ee0038a59149a) (ReplayFast.packedGroup 6 0x56408d85428063002c01080c5005d00860058077002f01940004013921e233c00d8a0d0dfe283a005c00b022e01bc009800b064a098400d801703de04d400083f1007e049c3ac890912222f8c4ac8bdb0d1e0f1401d8b850036087c0f782b7036e0cec6a68021006205e406d90468027002c0098045005b006c01f814c8027002c00940178016045c0058017038a006c000801302de00fc3aa8909120e2f8c46b8b770059004e09a81bd0746004a00bc00b0036087c00b804501c606dc01f81270eb624445ed890718762ddc08782611bb20bbc16b801f808e11ac09583d702ea1fdc4c840178016011418e81bd026a004e00d8127007e4cc2005c01b00161d4c4848baf0066005c94883a1000205ac000803300161d4c4838b771212235c00b801315122a340b68a8e8027006c02980170ea6242448788f100662ebc405929107423a74024817f17c601fc00083770b1a001c1448013003d016604c92f302b6114a024c00100361d3420f82a507e2047c73484530fa630a411d85e5090e2cac0b48e0d056500ce00d805300161d4c4838c3b002e00cc03782b100360fd4000801b08a61a541af80fd1f720ff405e81408067014c000874d0291007e5588f7724222aca009c75312122ebc948828d101616340bf801317c601fc58a80591f02078c7b980c31581002e005801b0002026474e87551212007c1588a6701c229aa00fc00b002e006c74e80810026350402980e30065002e00080530bc2005c00d800b1d3a1d544848baf0eea0e840b780010036026415880c9195e07840ee868107fa03ca005c5e101ce1a0c0b980291f72059434a800b17a20ff407a4017808a004c82d801f003647344848baf17c60114009801714cd007e00d801f014e004c82d875312122ebc405817f17c62c7c4878bb900020ddc024858d000e0a2414686d71416289474d8a788077000400d874d083e114c6c58ead05aa15a42408275002a09bc09c401f814e004c00f875320b624245d7880b0067000404a80990066033404f8543195e41bc09c835f07de056a019c01b0ea624245f18b1f01d1007e02980130002025400d856b006600ec74e80150eaa42f4484891103722f8c5ed8ff3003e03345078a29072229f2074c0e90112373a074c01b15ed038e00080ab8e9a0264073817102ce178c11d83d0814f038c000402f803600bc0758a8a80a7014c00d8e9d0eb2243c46786dd0eb224245f18c23175e36fc009800106ee350482d805926ea05fc0034053808a01bc0294077801a0002037c00100d3053c02ec3ef04e604e2022c05b0001006e02e80010036011456780771a82010407480fb12122ebc3ba83a1014e05ec48788f1170a01bc5308ee302fe01a41bb8a1b000e09f4822807501523dd2053c15f014e071c0c64077803603a40208acf01f605ec530869f12122e14037890716ee2ebc096930b015501a60bd8069003647f2034c07702f601040968373025a006c3a98907187614745bb855112122ebc771905b170a01a4187890f11e22f8c000837714ce286c003869b05ba411464b86e10ced04b6074801b14c501de020807681d300040be818100362b3c3aa8909175e1dd41d085730132107c07482a508a616ec26a815f025a01d409b808b013d0606000817d0d0603a620f857301320a9422983f10b7616dc0af84d109e602e40968075002a04dc045826501d20aa20bec5730002107c258801b008a014a0bdc045003629b20b9c68304a2156a002c6e5000905c6355800482db13f4002416b89f200120b4c2cf0009059e31f800482bb139c0024159836a00120abc7f3000905266168004828f0e3400241439c02001209dc927000904e64c18004825f0c24002412d9e260012091c191000904861ba80048237146c002411988fa0012080c937000903e65fc800481ef233400240f598360012079c22f000903a614f800481cf388c0024007800e1e6a070c5ff0009036687a80048197348400240c985960012063d1d10009030662d8004817b469c00240b9a23a001205bd11f000902d63e6800481630f2400240af81f20012053c0f30009029657080048147001c1d8409f866e001204dc333000902661838004812f0ef40024095876a0012045c2110009021e1058004810b0d9c002406582a6021a022c0050002019402285d90c823f140428f4b1abe083c02092e100b6159c1208314810b001435486cb077e057c07983091ee1011600d808500821d4c4848b8500de0112043cd7900090216000806500362b3c3aa890716ee02143c586d5189a176c392801c810b2b3c00083e114d200dc002830703a63e4400e407780362982032c05d00362b3c3ab8909175e2f8c000805b0026246c009801b14ce006c00bca6b000e171c3b9817f00020ddc8859375002d017600d811680932c7c544838b0091016e002830703a6002c0a783fd10cd006e002836700020c1c1da801b0666145407481cb07e2113c13a80b50029010e48788cf143a29ec6cb8a7c803700140008d210086016c0f78135024e0d9c1da81cb00361d4c04382ef068e24244878be3170a23c4436805d195a3e5202ec2ef038a07bc34d82b700020174018817d26ae24ec19d8683029e15cc20f84ff04e6153202ec6990a1a331c04f405b800e001400080431a420ddc02d87531212243c5f18b85175e)) (q (ReplayFast.packedGroup 6 0xcf41f88059055a1be40058359008e007c3a08015005207cc65780870c0604e403a82d904ea14647138409085618c4283402987e2002c00480b5276e10ac297835f080210242d2401587e2002c04a8059013208ec2278275002a0e5c85e826500ea00ec2d88156803f039c09d86be8027006c46087e703c604a40f980128023006c000801d032e043c12e819d0262202c1a2817f011222f44628b7718762f6c6ec846b02560f5c048400d800209fc00082ad040e01040b0813100120674023832707ca0d640088197021e2c2c13c8839001a073c0668be30c860972008c00900821d342b5841f00563fcc0d385ba801b00040048683096e1bc40e04009800209fc000800d005204cc15680110012097400085cd032e060c28e8225033a11bc5d1929d06823f42004c0090062007a008c0010012007c01880108053007c004800d00650026000827f000200340cb800903061474099802904ba081c1938df8801300040148011003e0ab41038133064e0f941128cdd00020d441ac800902c100a600080290daa0ab4103800d032e04cc0ce846f1b4d00a600f800d02a6041a006c00104fe000415681330052003412e803900220692014c001055a04cc10380290a260972014c001040e0ab40998327044a0f940148cdd06b210cc0b04029803e1aa42ed80550daa19e420e83fd083e10cc06f819b08a5008600d801d0b1a163c0b1401f800209fc00f80210002016c008803904ba060c098813300521b340cb40298002006c09981310b8a0c8c63588bd11aa0cc432f40218002007c0c18133026217141038327055a089401481970a3a211446580210c4900a60008133000204c42198161033a0c8c6ae402188de067200fc0010266051c02a8161032e007c02d825d0072004415682251b2e232c46988d7108204f4050825307c204e200fc00100aa0c9c0cb814702c204cc09885c50492067200ec0010525006e00081a8802f21fc8284013819a027a005c1c90095000e057811b0d9603e2000c003022e000404a801d0006071400d821f002607bc01f8759120e2ddc00580170bb2026488a81b7021e2534232806904c242a41f080a501fa057c09780d900ea08ec22081cc803b002c0018017003e045a009c003022e000c00d803f0016005c177821f056e049c0238013038a1d6c4878907122223c44368b7717b622fc0ca801d04c20e94685868b0d124254151823301fe22bc18582ef043e049c023812b02ea0b5a009c001012a0264320842302a201d400980af009a03b404f40178006045c001800b005a000402e86bd002d007e05680008007000c00d8e9c8007007c001800b0002026488a80210eaa24445ed890716ee24245d78b850052006c9668b77000202645308a6b1402298c187930b090a0f5c3a487f70eea26441d08037208d00a600d80291ef2165c02140298036000404c86410846054415880b900ea02bc04d401f800600040058099222a0254010801b0eaa24445ed92cd120e2ddc48788f112122ebc5c28377003e00a401780351dc6011498580491c561b6443e800680931d544848baf170a4c2c28e8ee3003624445ed92cd120e2ddc5078a29117e034406b806c808b0f2c54d8d0b215222fc0d18850806b00041bb8557150a2a3443e8b0f1bb238ac6ad83d702fe212c051402f80361d544888bdb259a241c61d8b77121e2ee44848baf170a002c0008ac1153a28ac5479279142200d46ec830f26162b8c6a683d701fe165c3fb809d13220af4823839d019a034c09780bf085d00a600f802100060394005401f800600040058099222a008400d875512222f6c966890718762ddc48788f112122ebc293806b003e00a401780451c56356c34386d902fe21f43ed8f88808b28a40688a7c805f008400d875512222f6c966890f11e224245d79345141e2e0c5018d410eea1a2443e881c80531d544878bb911e224245d7801b140e0f2c54d8a2114ea35043ba86d90d12079440e401f80362b0454e8a2b14fe0234508810f1bb2007a010c00b0042006c00082b1005e02a405c807502be0162010c003003b000400580290d663fc4022815f0219004e04c911480071d544838b7700160004009801d246e000c2cb81530041000e00e80130eaa241c5bb800b24da0f840248a6914d6000c53640498002006c04a80a502be019c07e818f01b208ec03a84410549007600580010132012400580010bb60264031801d012e09b40f08fc68093054c3d4404581720264078404388a60d7c7348c28807711041af4037819a0572010c0e71f96177416a40138042004a017c073011602da009c013006e29a2010c00b00020194077800080271d540178021003624445ed8013259a00ec4838b7712122ebc5c28045144e2ae454c930b061e121408783d70fee26440958047008501164838b77121e233c48480451bf617346618dcd0a5a0cfa022c90718762b9c5148a9b044a2b8c3ae8787014100ee384802f0eaa0084009854700861d544888bdb120e2ddc487886d12122ebc01d8a271572011c01a8195008a1b9c0824045920e2ddc487886d07ae21fc288847710ca218c14d88ad0b3a0afa01dc75512222f6c4838b77121e233c5dc93290076011c05d403b920e2ddc48788cf14520b446e684a9046900c60068064805f002c0008021005e00c4019c15301ce) (ReplayFast.packedGroup 5 0x1f6c5a74005800209fc00a80010036006400f80090046081c19e81310022060c15682fb000a07fc00989211232236c5bb816c8027000400f80150006006c00e81311b564a442c780068023002c0008019002a007c0118207012a026409880cb02c202ac0cb810f055a0d640ce80470022004c48f4023802a006c00e80190012000400f8003067a04c40478f3507ca24a41bd8c4717de2ebc21484bf252241f41d5806110f612742708b4e803f0054000825c8033005400d8003000212aa00ac00104fe01a4000827f001600240008003040e00641568155032e067400f81830a3a0ae400a883b2016058401280231fe100960058025010a1784038800b003217843a3862d0cf20ff4970814301810096005801901ee04842f0807c803f002c00c81251fe20404081811c8033000400c8001003e00940cb801b0012000410381310d2e0ab4138819d0b0e060c19383e5002a1b24460883b0b92172c7c0858922e208e41a440258006024c005401f8002081c193800b0002000c08f801f032e0f940ce82ad0bc201040b08047021e0d6413c933b019a20ec2a1892b255e0e6a00fc00b023243ba00cc06904fd0056004801b003a247c4958050801b186c005c00104fe0004001801b00120074099819d0db6002c255825d0b9a0ab40ef8d971196233c6928baf125a23bc93688bf208a1a243868d5b1c5613bc010881c8017000c000813305a60ab4112800b032e054c089818300d20032005c00100060ab41698145009e018c0018001001204cc11286db05a6002c1a8835900ae0582006c0010012006c00e86db040e0c9c79583e5125624a441d88971a4a2ebc1a787b7022a0f8a005c001040e0c9c3dc4009800600041094003800209fc0008003030600340cb851d0012002c156804f00f21b2c05881c9027e0cd40b080dd0b2e35a40418206801b0024005864102324452005c00104fe000400d801d0262000c0c180090e12002c0cb800d02c2043c0ce8323055a005402d807b04ba0cf431089b50d92163445e88c5187621bc23380b31f3d0056000801d0036000c0c18359008e042428e8709040e0c9c1f2933b226e20e441e870517c62e14436887f27aa3e7a006c01b0002002c0cb8003009e006409180950162031c1938519062210c4013803d067a1b22005c001003606742198161055a011c098835900060c8c0c187090016097401c833d136a0bec45e88c516ee2f6c43781951e9a3e7c12383d710fd002e0cc80088007002400584230c82054403a80030a86115c006810b031604ba006c0090016016c012400b800209fc00d800100120674006809500820584098816f00f6))) (q (q (ReplayFast.packedGroup 4 0x4404c9115032e0ddc0478e2b1ab63b8c0bf800705060a2400b86630cc2174c010892d11e21c4c27088730a1d008600488bf161e3764473849c802f000c00a8001003e002400c808f11b6235c49688ed161e37641eb80168027000c00a800b0002007400d80090032007c0078183000a004404c9115032e0ab41bb808f1c56356c771817f000e0a0c14490450c3a23b447b85990b36235c16086630cc20a6c875400f8006005400580190036007400f80090002004404a8005055a067404c9115032e023c02c814b019605841ac810f008e161c293837701aa166c00987390e76174c2ea83e7001e08cc45287fb109e008448f89190fce1f2c5bb812b019e2642010c01f003600247158d5b02fe164402f80a28027007400180150016000400c801b0012007c0088005055a067404c9115032e023c29380d50b2e0d7c24d859b019605841ac810f008e161c5a0865f030a0fac46d87e50466248409587fb1c5605dc0dd401180060054000801b0012006400f801d011e081c1938f3507ca24ac494892d188e20ec5d788f1210638ac1d58011030600847b5858d0f6e06cc23082ad033a2d3c13892110a1612741e78b410baa10bc0889171047a400a008c003002a006c000801f003a002400c808f07ca3cd44948baf1c560eac8418c470a4e) (ReplayFast.packedGroup 2 0xf5c07f85d707c2163c42483971a22094c0ea4007800600540048019003e0034000800b000a004404c9115032e003c0c1851d012a023c003891f1242246444b88db16ee22fc5878dd90f160a6c1f08865072e094c33085d30baa109c2c48552800f000c00a800b0002006c00e801f001200640078183000a)) (q (ReplayFast.packedGroup 1 0x400e80090036007c00c8005011e004404c8095222a0ab40cb800f0306147400385870026247c4908919111623c446d8b7718ba1a2c3868dd90f16) (ReplayFast.packedGroup 0 0x209fc00180150016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473539 : (runProg 6 (evenMask 217) (s2473539,get4 s2473539 0) p2473539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h32 h44 h45 h52 h58 h59 h61 h63 h64 h84 h91 h100 h105 h110 h112 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473539 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z860,(R Z4019 u32 32),Z860,Z860⟩,Z1619,Z2570⟩,⟨⟨(R u7 Z296 7),Z3690,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1063 6),(R Z4110 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1789,(R Z2752 u125 125)⟩,⟨⟨Z472,Z3840,Z472,Z472⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2002 71),(R Z2854 u127 127)⟩,⟨⟨(R u70 Z661 70),Z3942,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1452 u61 61),Z2317,(R (R (R Z3208 u110 110) u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3534,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z903 27),(R Z4038 u84 84),(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1650 1),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3743,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4130,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1878 u5 5) u45 45),Z2770⟩,⟨⟨(R Z525 u91 91),Z3877,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1295 u58 58),(R u57 Z2074 57),Z2892⟩,⟨⟨(R u7 Z704 7),Z3960,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,(R u112 Z2410 112),Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3579,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z959,Z4058,Z959,Z959⟩,Z1699,Z2674⟩,⟨⟨(R u65 Z399 65),Z3778,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1132,Z4158,Z1132,Z1132⟩,(R u6 Z1915 6),Z2793⟩,⟨⟨Z575,Z3904,Z575,Z575⟩,(R u27 Z1334 27),(R (R Z2167 u105 105) u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u112 Z772 112),Z3980,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1514,(R (R u112 (R Z2487 u110 110) 112) u128 128),Z3380⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3644,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1028 u5 5),(R Z4091 u32 32),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1744,(R Z2722 u61 61)⟩,⟨⟨Z442,Z3817,Z442,Z442⟩,(R Z1187 u32 32),(R u7 Z1962 7),(R u63 Z2815 63)⟩,⟨⟨Z618,(R Z3922 u45 45),Z618,Z618⟩,Z1390,(R Z2217 u105 105),Z3088⟩,⟨⟨(R u1 Z811 1),(R Z3998 u45 45),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1534,(R u121 Z2525 121),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z870,(R Z4023 u45 45),Z870,Z870⟩,Z1627,Z2579⟩,⟨⟨(R u71 Z302 71),Z3708,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z4116,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1797 u100 100),Z2756⟩,⟨⟨Z478,Z3859,Z478,Z478⟩,(R u121 Z1251 121),Z2011,Z2859⟩,⟨⟨(R u70 Z673 70),(R Z3946 u84 84),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1459,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3550,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z916 27),(R Z4043 u84 84),(R u27 Z916 27),(R u27 Z916 27)⟩,(R u1 Z1658 1),(R Z2620 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3750,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,(R Z4136 u45 45),Z1105,Z1105⟩,Z1884,Z2780⟩,⟨⟨(R Z551 u44 44),Z3882,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1306,Z2122,Z2901⟩,⟨⟨(R u71 Z721 71),Z3966,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,Z2419,Z3335⟩⟩,⟨⟨⟨Z162,Z3596,Z162,Z162⟩,⟨(R Z973 u52 52),(R Z4077 u32 32),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1707,(R Z2694 u100 100)⟩,⟨⟨(R u65 Z411 65),Z3784,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1146 71),Z4163,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1923 6),Z2800⟩,⟨⟨Z579,Z3908,Z579,Z579⟩,(R (R u27 Z1345 27) u59 59),Z2181,(R u121 Z3027 121)⟩,⟨⟨(R u112 Z781 112),Z3984,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1519,(R u57 Z2496 57),Z3386⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3653,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,(R Z4096 u32 32),Z1035,Z1035⟩,Z1749,Z2729⟩,⟨⟨Z450,Z3825,Z450,Z450⟩,Z1198,(R u7 Z1971 7),(R u63 Z2821 63)⟩,⟨⟨(R Z627 u69 69),Z3928,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1414,(R Z2222 u105 105),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u65 Z826 65),Z4004,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u63 Z1550 63),(R u121 Z2532 121),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z889,Z4028,Z889,Z889⟩,(R Z1636 u128 128),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z310 71),Z3715,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),Z4120,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1820 u44 44) u52 52),Z2760⟩,⟨⟨(R u27 Z486 27),Z3863,(R u27 Z486 27),(R u27 Z486 27)⟩,(R Z1263 u91 91),(R Z2035 u48 48),(R Z2882 u52 52)⟩,⟨⟨(R u7 Z688 7),Z3952,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1466,(R (R Z2351 u45 45) u48 48),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3568,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z948 u84 84) u91 91),Z4049,(R (R Z948 u84 84) u91 91),(R (R Z948 u84 84) u91 91)⟩,(R u65 Z1676 65),Z2628⟩,⟨⟨(R u1 Z373 1),Z3755,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4148,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1892,Z2784⟩,⟨⟨Z556,Z3896,Z556,Z556⟩,(R Z1317 u122 122),(R (R Z2138 u44 44) u58 58),Z2908⟩,⟨⟨(R u71 Z729 71),Z3970,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1502 u32 32),(R u112 Z2468 112),Z3351⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3603,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u52 52),(R Z4081 u45 45),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1718,(R (R Z2698 u84 84) u100 100)⟩,⟨⟨Z424,Z3791,Z424,Z424⟩,(R u71 Z1153 71),(R u70 Z1935 70),Z2804⟩,⟨⟨(R Z601 u5 5),(R Z3914 u32 32),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R (R Z2193 u44 44) u59 59),Z3052⟩,⟨⟨(R u1 Z795 1),(R Z3990 u32 32),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1525,(R u57 Z2503 57),Z3403⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3660,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,(R Z4100 u32 32),Z1043,Z1043⟩,Z1760,Z2736⟩,⟨⟨Z457,Z3829,Z457,Z457⟩,(R Z1215 u84 84),(R u7 Z1978 7),Z2833⟩,⟨⟨(R u6 Z641 6),Z3932,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1423 u84 84) u91 91),(R u112 Z2255 112),Z3178⟩,⟨⟨Z840,Z4008,Z840,Z840⟩,Z1563,Z2551,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3519,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z897 u84 84),(R Z4034 u84 84),(R Z897 u84 84),(R Z897 u84 84)⟩,Z1640,(R Z2593 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3721,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4126,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1825 u44 44) u52 52),Z2765⟩,⟨⟨Z504,Z3873,Z504,Z504⟩,(R Z1291 u58 58),(R u112 Z2051 112),Z2886⟩,⟨⟨(R u7 Z697 7),(R Z3956 u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1477 u125 125),(R u63 Z2399 63),Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3574,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z953,Z4053,Z953,Z953⟩,Z1693,Z2643⟩,⟨⟨(R u1 Z383 1),Z3767,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1126 7),Z4153,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1902 u69 69),Z2788⟩,⟨⟨Z566,Z3900,Z566,Z566⟩,(R Z1321 u122 122),(R (R Z2143 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨Z739,Z3974,Z739,Z739⟩,Z1510,(R u112 (R Z2483 u110 110) 112),Z3373⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3633,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1019,Z4086,Z1019,Z1019⟩,Z1736,Z2704⟩,⟨⟨Z433,Z3805,Z433,Z433⟩,Z1163,(R u70 Z1947 70),(R u63 Z2808 63)⟩,⟨⟨Z610,Z3918,Z610,Z610⟩,(R u27 Z1383 27),Z2201,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z804 1),Z3994,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1530,(R u121 Z2516 121),Z3415⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3668,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1053 u69 69),(R Z4106 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1772,(R Z2747 u125 125)⟩,⟨⟨Z466,Z3833,Z466,Z466⟩,(R u57 Z1225 57),(R u71 Z1994 71),Z2839⟩,⟨⟨(R u6 Z648 6),Z3936,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1430,(R u112 Z2262 112),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z849,Z4012,Z849,Z849⟩,(R (R Z1586 u91 91) u127 127),(R (R Z2565 u52 52) u58 58),Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z863,(R Z4020 u100 100),Z863,Z863⟩,Z1621,Z2571⟩,⟨⟨(R u7 Z297 7),Z3691,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1065 6),(R Z4111 u100 100),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1794 u100 100),Z2753⟩,⟨⟨Z473,Z3841,Z473,Z473⟩,(R u57 Z1234 57),(R u71 Z2003 71),(R Z2856 u127 127)⟩,⟨⟨(R u70 Z664 70),Z3943,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1453 u61 61),(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z35,Z3543,Z35,Z35⟩,⟨Z905,(R (R Z4039 u45 45) u84 84),Z905,Z905⟩,(R u1 Z1653 1),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3745,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),(R Z4133 u45 45),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1880,Z2771⟩,⟨⟨(R Z526 u91 91),Z3879,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1296,(R u57 Z2078 57),Z2895⟩,⟨⟨(R u7 Z706 7),(R Z3961 u45 45),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,(R u112 Z2412 112),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3589,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z963,Z4059,Z963,Z963⟩,Z1701,Z2675⟩,⟨⟨(R u65 Z402 65),Z3780,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1139 71),Z4159,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1918 6),Z2794⟩,⟨⟨Z576,(R Z3905 u84 84),Z576,Z576⟩,(R u27 Z1336 27),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u121 Z2938 121)⟩,⟨⟨(R u112 Z775 112),(R Z3981 u84 84),(R u112 Z775 112),(R u112 Z775 112)⟩,Z1516,Z2488,Z3382⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3645,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1031,(R Z4092 u32 32),Z1031,Z1031⟩,(R Z1745 u100 100),(R Z2724 u61 61)⟩,⟨⟨Z443,Z3820,Z443,Z443⟩,(R Z1189 u32 32),(R u7 Z1965 7),(R u63 Z2817 63)⟩,⟨⟨Z619,Z3925,Z619,Z619⟩,Z1391,(R Z2218 u105 105),Z3098⟩,⟨⟨Z814,Z4001,Z814,Z814⟩,(R u27 Z1545 27),(R u121 Z2528 121),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3508,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z4025,Z876,Z876⟩,Z1630,Z2580⟩,⟨⟨(R u71 Z303 71),Z3710,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),Z4117,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1800,Z2757⟩,⟨⟨(R u27 Z480 27),Z3860,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u121 Z1252 121),Z2017,Z2875⟩,⟨⟨(R u70 Z676 70),Z3947,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,(R (R Z2328 u105 105) u125 125),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3563,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,(R Z4044 u84 84),Z921,Z921⟩,Z1661,Z2623⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3752,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,(R Z4137 u45 45),Z1110,Z1110⟩,Z1886,Z2781⟩,⟨⟨(R Z552 u44 44),Z3883,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1307,Z2124,Z2904⟩,⟨⟨(R u71 Z723 71),Z3967,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,Z2421,Z3337⟩⟩,⟨⟨⟨Z163,Z3598,Z163,Z163⟩,⟨(R Z974 u52 52),(R Z4078 u100 100),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1710,(R Z2695 u84 84)⟩,⟨⟨(R Z417 u105 105),Z3786,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1148 71),Z4165,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1924 6),Z2801⟩,⟨⟨Z580,Z3911,Z580,Z580⟩,(R (R u27 Z1346 27) u59 59),Z2183,(R u121 Z3028 121)⟩,⟨⟨(R u112 Z784 112),Z3987,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1520,(R u57 Z2497 57),Z3388⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3654,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1037,(R Z4097 u32 32),Z1037,Z1037⟩,Z1751,Z2730⟩,⟨⟨Z451,Z3826,Z451,Z451⟩,Z1204,(R u7 Z1973 7),(R u63 Z2823 63)⟩,⟨⟨(R Z628 u69 69),Z3929,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,(R u112 Z2250 112),(R Z3102 u122 122)⟩,⟨⟨(R u65 Z830 65),Z4005,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 (R u27 Z1552 27) 63),Z2541,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3514,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z892 u84 84),Z4029,(R Z892 u84 84),(R Z892 u84 84)⟩,(R Z1637 u128 128),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z311 71),Z3716,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1079,Z4121,Z1079,Z1079⟩,(R Z1822 u52 52),Z2761⟩,⟨⟨(R u27 Z490 27),Z3864,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1269,(R u112 Z2039 112),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z691 7),(R Z3953 u32 32),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,(R (R Z2352 u45 45) u48 48),Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3569,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z949 u84 84) u91 91),(R Z4050 u32 32),(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,(R u65 Z1679 65),Z2629⟩,⟨⟨(R u1 Z376 1),Z3756,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1120 7),Z4149,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1895,Z2785⟩,⟨⟨Z559,Z3897,Z559,Z559⟩,(R Z1318 u122 122),(R (R Z2140 u44 44) u58 58),(R Z2909 u128 128)⟩,⟨⟨(R u71 Z730 71),Z3971,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1505 u32 32),(R u112 Z2470 112),Z3352⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3613,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,Z4083,Z1004,Z1004⟩,Z1724,(R (R Z2699 u84 84) u100 100)⟩,⟨⟨Z425,Z3792,Z425,Z425⟩,(R u71 Z1155 71),(R u70 Z1938 70),Z2805⟩,⟨⟨(R (R Z602 u5 5) u45 45),(R Z3915 u100 100),(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u27 Z1377 27),(R (R Z2194 u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z798 1),(R Z3991 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1526,(R u57 Z2505 57),Z3405⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3661,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,(R Z4102 u100 100),Z1045,Z1045⟩,Z1763,Z2738⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,Z1216,(R u71 Z1988 71),Z2835⟩,⟨⟨(R u6 Z642 6),Z3933,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1425 u84 84) u91 91),(R u112 Z2256 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z845,Z4009,Z845,Z845⟩,(R (R Z1582 u91 91) u127 127),Z2560,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,(R (R Z4035 u32 32) u84 84),Z898,Z898⟩,(R u1 Z1644 1),Z2594⟩,⟨⟨Z315,Z3722,Z315,Z315⟩,⟨(R u70 Z1093 70),Z4127,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1852,Z2766⟩,⟨⟨Z507,Z3874,Z507,Z507⟩,(R Z1292 u58 58),(R Z2060 u100 100),Z2888⟩,⟨⟨(R u7 Z700 7),Z3957,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),(R u63 Z2401 63),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3575,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,(R Z4054 u45 45),Z954,Z954⟩,Z1694,Z2644⟩,⟨⟨(R u1 Z386 1),Z3769,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1127 7),Z4154,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1905,Z2790⟩,⟨⟨Z569,Z3901,Z569,Z569⟩,(R u27 Z1327 27),Z2158,(R u57 Z2927 57)⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3975,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1511,(R (R u112 (R Z2484 u110 110) 112) u128 128),Z3375⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3635,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z4087,Z1022,Z1022⟩,(R Z1741 u100 100),Z2707⟩,⟨⟨Z434,Z3806,Z434,Z434⟩,Z1170,(R u70 Z1950 70),(R u63 Z2811 63)⟩,⟨⟨Z612,Z3919,Z612,Z612⟩,(R u27 Z1384 27),Z2202,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3995,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1531,(R u121 Z2519 121),Z3417⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3670,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1055 u69 69),(R Z4107 u100 100),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1783,(R Z2748 u125 125)⟩,⟨⟨Z468,Z3835,Z468,Z468⟩,(R u57 Z1226 57),(R u71 Z1997 71),Z2844⟩,⟨⟨(R u6 Z650 6),Z3939,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1433,Z2265,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨Z854,(R Z4015 u84 84),Z854,Z854⟩,Z1614,(R Z2566 u58 58),Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z866,Z4021,Z866,Z866⟩,Z1624,Z2573⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3696,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1067 6),Z4113,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1795 u100 100),Z2754⟩,⟨⟨Z474,Z3854,Z474,Z474⟩,(R u57 Z1235 57),(R u71 Z2004 71),(R Z2857 u127 127)⟩,⟨⟨(R u70 Z667 70),Z3944,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1454 u61 61),(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3545,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z907 27),(R Z4041 u84 84),(R u27 Z907 27),(R u27 Z907 27)⟩,(R u1 Z1655 1),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3746,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),(R Z4134 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1881,Z2776⟩,⟨⟨Z527,Z3880,Z527,Z527⟩,Z1297,(R u57 Z2080 57),Z2897⟩,⟨⟨(R u71 Z714 71),(R Z3962 u45 45),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,(R u112 Z2413 112),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3591,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z965,Z4060,Z965,Z965⟩,Z1704,Z2678⟩,⟨⟨(R u65 Z405 65),Z3782,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),Z4160,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1920 6),Z2796⟩,⟨⟨Z577,(R Z3906 u84 84),Z577,Z577⟩,(R u27 Z1339 27),(R (R Z2169 u110 110) u122 122),(R u121 Z2943 121)⟩,⟨⟨Z777,(R Z3982 u84 84),Z777,Z777⟩,Z1517,(R u57 Z2490 57),Z3384⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3651,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,(R (R Z4093 u32 32) u45 45),Z1032,Z1032⟩,Z1746,(R Z2725 u61 61)⟩,⟨⟨Z446,Z3823,Z446,Z446⟩,Z1191,(R u7 Z1967 7),Z2818⟩,⟨⟨Z622,Z3926,Z622,Z622⟩,Z1395,(R Z2219 u105 105),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u65 Z821 65),Z4002,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 (R u27 Z1547 27) 63),(R u121 Z2529 121),Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3509,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z4026,Z878,Z878⟩,Z1634,Z2583⟩,⟨⟨(R u71 Z308 71),Z3712,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),Z4118,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1803,Z2758⟩,⟨⟨Z481,Z3861,Z481,Z481⟩,(R u121 Z1260 121),Z2023,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z682 u110 110),Z3948,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1462,Z2346,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3564,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,(R Z4045 u84 84),Z937,Z937⟩,(R u65 Z1670 65),Z2625⟩,⟨⟨Z368,Z3753,Z368,Z368⟩,⟨(R u7 Z1113 7),(R Z4138 u45 45),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1889,Z2782⟩,⟨⟨(R Z553 u44 44),Z3884,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1309,Z2126,(R Z2906 u128 128)⟩,⟨⟨(R u71 Z726 71),Z3968,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,(R Z2434 u127 127),Z3339⟩⟩,⟨⟨⟨Z164,Z3599,Z164,Z164⟩,⟨(R Z975 u52 52),Z4079,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1715,(R (R Z2696 u84 84) u100 100)⟩,⟨⟨Z421,Z3787,Z421,Z421⟩,(R u71 Z1150 71),(R u6 Z1925 6),Z2802⟩,⟨⟨Z583,Z3912,Z583,Z583⟩,(R (R u27 Z1347 27) u59 59),Z2188,(R u121 Z3039 121)⟩,⟨⟨Z786,Z3988,Z786,Z786⟩,Z1522,(R u57 Z2499 57),Z3390⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3656,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1039,(R Z4098 u32 32),Z1039,Z1039⟩,Z1752,Z2732⟩,⟨⟨Z453,Z3827,Z453,Z453⟩,(R Z1210 u84 84),(R u7 Z1976 7),(R u63 Z2824 63)⟩,⟨⟨Z633,Z3930,Z633,Z633⟩,Z1420,Z2252,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u65 Z832 65),Z4006,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u63 (R u27 Z1553 27) 63),Z2547,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3515,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z894 u84 84),Z4030,(R Z894 u84 84),(R Z894 u84 84)⟩,(R Z1638 u128 128),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3718,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),(R Z4123 u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1823 u44 44) u52 52),Z2762⟩,⟨⟨(R u27 Z493 27),Z3866,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1274,Z2040,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z694 7),(R Z3954 u32 32),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1471,(R (R Z2353 u45 45) u48 48),Z3318⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨(R Z950 u91 91),(R Z4051 u100 100),(R Z950 u91 91),(R Z950 u91 91)⟩,(R u65 Z1682 65),Z2641⟩,⟨⟨(R u1 Z377 1),Z3757,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1122 7),Z4150,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1900 u69 69),Z2786⟩,⟨⟨Z563,Z3898,Z563,Z563⟩,(R Z1319 u122 122),(R (R Z2141 u44 44) u58 58),(R Z2910 u128 128)⟩,⟨⟨(R u71 Z732 71),Z3972,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1508,(R u112 Z2479 112),Z3353⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3620,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z4084,Z1013,Z1013⟩,Z1725,Z2700⟩,⟨⟨Z427,Z3801,Z427,Z427⟩,(R u71 Z1156 71),(R u70 Z1941 70),Z2806⟩,⟨⟨(R (R Z604 u5 5) u45 45),(R Z3916 u100 100),(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u27 Z1378 27),(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z800 1),(R Z3992 u100 100),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1528,(R u57 Z2506 57),Z3410⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3663,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,(R Z4103 u100 100),Z1048,Z1048⟩,Z1768,Z2739⟩,⟨⟨Z460,Z3831,Z460,Z460⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1991 71),Z2836⟩,⟨⟨(R u6 Z644 6),Z3934,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1426 u84 84) u91 91),Z2259,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z846,Z4010,Z846,Z846⟩,(R (R Z1583 u91 91) u127 127),(R (R Z2562 u52 52) u58 58),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3522,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z900 27),(R (R Z4036 u84 84) u100 100),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1647 1),Z2610⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3724,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4128,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1874 u5 5) u45 45),Z2767⟩,⟨⟨(R Z521 u91 91),Z3875,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1293 u58 58),(R u57 Z2067 57),Z2889⟩,⟨⟨(R u7 Z701 7),Z3958,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1479 u125 125),(R (R Z2404 u45 45) u48 48),Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3577,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z956,Z4056,Z956,Z956⟩,Z1695,Z2645⟩,⟨⟨Z391,Z3775,Z391,Z391⟩,⟨(R u7 Z1129 7),Z4155,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1912 6),Z2791⟩,⟨⟨Z572,Z3902,Z572,Z572⟩,(R u27 Z1330 27),(R (R (R Z2164 u105 105) u110 110) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u112 Z769 112),Z3976,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1512,(R (R u112 (R Z2485 u110 110) 112) u128 128),Z3376⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3641,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z4088,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1742 u100 100),Z2713⟩,⟨⟨Z437,Z3809,Z437,Z437⟩,Z1176,(R Z1952 u110 110),Z2812⟩,⟨⟨Z613,Z3920,Z613,Z613⟩,(R u27 Z1385 27),Z2205,Z3086⟩,⟨⟨(R u1 Z808 1),Z3996,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1532,(R u121 Z2522 121),Z3424⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3675,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1057,(R Z4108 u100 100),Z1057,Z1057⟩,Z1784,(R Z2750 u125 125)⟩,⟨⟨Z469,Z3837,Z469,Z469⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1999 71),Z2845⟩,⟨⟨(R u6 Z651 6),Z3940,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1450 u61 61),(R u112 Z2268 112),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z856,Z4016,Z856,Z856⟩,Z1615,(R (R Z2567 u52 52) u58 58),Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z4022,Z868,Z868⟩,Z1625,Z2577⟩,⟨⟨(R u71 Z301 71),Z3707,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),(R Z4114 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1796 u100 100),Z2755⟩,⟨⟨(R u27 Z477 27),Z3858,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u121 Z1249 121),Z2005,(R Z2858 u127 127)⟩,⟨⟨(R u70 Z670 70),(R Z3945 u84 84),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,(R (R Z2326 u110 110) u125 125),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3546,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z913 27),(R Z4042 u84 84),(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1656 1),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3749,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),(R Z4135 u45 45),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1883,Z2777⟩,⟨⟨(R Z550 u44 44),Z3881,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1301,Z2117,Z2898⟩,⟨⟨(R u71 Z717 71),Z3965,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,(R u112 Z2415 112),Z3333⟩⟩,⟨⟨⟨Z161,Z3593,Z161,Z161⟩,⟨Z972,Z4061,Z972,Z972⟩,Z1705,Z2684⟩,⟨⟨(R u65 Z408 65),Z3783,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1144 71),Z4162,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1921 6),Z2797⟩,⟨⟨Z578,Z3907,Z578,Z578⟩,(R (R u27 Z1344 27) u59 59),Z2170,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u112 Z778 112),Z3983,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1518,(R u57 Z2493 57),Z3385⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3652,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,(R Z4095 u32 32),Z1034,Z1034⟩,Z1748,(R Z2726 u61 61)⟩,⟨⟨Z448,Z3824,Z448,Z448⟩,Z1193,(R u7 Z1968 7),(R u63 Z2820 63)⟩,⟨⟨Z625,Z3927,Z625,Z625⟩,Z1413,(R Z2220 u105 105),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u65 Z824 65),Z4003,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1549 63),(R u121 Z2531 121),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z880,Z4027,Z880,Z880⟩,(R Z1635 u128 128),Z2586⟩,⟨⟨(R u71 Z309 71),Z3713,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),Z4119,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1812,Z2759⟩,⟨⟨(R u27 Z484 27),Z3862,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u121 Z1261 121),(R Z2033 u48 48),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z686,Z3951,Z686,Z686⟩,Z1465,Z2348,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3566,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z945 u84 84) u91 91),(R Z4046 u84 84),(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,(R u65 Z1673 65),Z2626⟩,⟨⟨(R u1 Z370 1),Z3754,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4147,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1890,Z2783⟩,⟨⟨Z554,Z3886,Z554,Z554⟩,Z1312,Z2135,(R Z2907 u128 128)⟩,⟨⟨(R u71 Z727 71),Z3969,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,(R u112 Z2466 112),Z3341⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3602,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z976 u52 52),Z4080,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1716,(R (R Z2697 u84 84) u100 100)⟩,⟨⟨Z422,Z3789,Z422,Z422⟩,(R u71 Z1152 71),Z1926,Z2803⟩,⟨⟨Z592,(R Z3913 u32 32),Z592,Z592⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2191 u44 44) u59 59),(R (R Z3050 u91 91) u127 127)⟩,⟨⟨Z792,(R Z3989 u32 32),Z792,Z792⟩,Z1523,(R u57 Z2502 57),Z3401⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3658,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,(R Z4099 u32 32),Z1041,Z1041⟩,Z1754,Z2733⟩,⟨⟨Z454,Z3828,Z454,Z454⟩,(R Z1212 u84 84),(R u7 Z1977 7),Z2829⟩,⟨⟨(R u6 Z638 6),Z3931,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1422 u84 84) u91 91),Z2253,Z3158⟩,⟨⟨(R u65 Z835 65),Z4007,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1562,Z2548,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z895 u84 84),(R Z4032 u84 84),(R Z895 u84 84),(R Z895 u84 84)⟩,(R Z1639 u128 128),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3719,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4125,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1824 u44 44) u52 52),Z2764⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,Z1277,(R u112 Z2045 112),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z695 7),(R Z3955 u100 100),(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1476 u125 125),Z2382,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3572,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z4052,Z952,Z952⟩,(R Z1687 u105 105),Z2642⟩,⟨⟨(R u1 Z379 1),Z3763,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4151,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1901 u69 69),Z2787⟩,⟨⟨Z565,Z3899,Z565,Z565⟩,(R Z1320 u122 122),(R Z2142 u58 58),(R Z2911 u128 128)⟩,⟨⟨Z735,Z3973,Z735,Z735⟩,Z1509,(R (R u112 (R Z2482 u110 110) 112) u128 128),Z3372⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3623,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1015,Z4085,Z1015,Z1015⟩,Z1727,Z2701⟩,⟨⟨Z431,Z3803,Z431,Z431⟩,Z1158,(R u70 Z1944 70),Z2807⟩,⟨⟨Z609,Z3917,Z609,Z609⟩,(R u27 Z1379 27),(R Z2196 u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z802 1),Z3993,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1529,Z2511,Z3412⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3665,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),(R (R Z4104 u45 45) u100 100),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1769,Z2742⟩,⟨⟨Z463,Z3832,Z463,Z463⟩,(R u57 Z1223 57),(R u71 Z1993 71),Z2838⟩,⟨⟨(R u6 Z647 6),Z3935,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,(R u112 Z2261 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z847,Z4011,Z847,Z847⟩,(R (R Z1585 u91 91) u127 127),(R (R Z2563 u52 52) u58 58),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,(R Z4037 u84 84),Z902,Z902⟩,(R u1 Z1649 1),Z2613⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3742,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4129,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1876 u5 5) u45 45),Z2768⟩,⟨⟨(R Z524 u91 91),Z3876,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1294 u58 58),(R u57 Z2072 57),Z2891⟩,⟨⟨(R u7 Z703 7),Z3959,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1480 u125 125),(R u112 Z2409 112),Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3578,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z957,Z4057,Z957,Z957⟩,Z1696,Z2646⟩,⟨⟨(R u65 Z396 65),Z3776,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),Z4156,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1914 6),Z2792⟩,⟨⟨Z574,Z3903,Z574,Z574⟩,(R u27 Z1333 27),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z771,Z3979,Z771,Z771⟩,Z1513,(R (R u112 Z2486 112) u128 128),Z3378⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3642,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1027 u5 5),(R (R Z4090 u32 32) u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1743 u100 100),(R Z2721 u61 61)⟩,⟨⟨Z440,Z3816,Z440,Z440⟩,(R Z1184 u32 32),Z1958,(R u63 Z2814 63)⟩,⟨⟨Z616,(R Z3921 u45 45),Z616,Z616⟩,Z1389,Z2214,Z3087⟩,⟨⟨(R u1 Z809 1),(R Z3997 u45 45),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1533,(R u121 Z2523 121),Z3425⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3689,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),(R Z4109 u100 100),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1786,(R Z2751 u125 125)⟩,⟨⟨Z471,Z3839,Z471,Z471⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2000 71),(R Z2853 u127 127)⟩,⟨⟨(R u6 Z653 6),Z3941,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1451 u61 61),(R Z2273 u100 100),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨Z858,Z4018,Z858,Z858⟩,Z1616,Z2568,Z3486⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473539 ok2473539)
