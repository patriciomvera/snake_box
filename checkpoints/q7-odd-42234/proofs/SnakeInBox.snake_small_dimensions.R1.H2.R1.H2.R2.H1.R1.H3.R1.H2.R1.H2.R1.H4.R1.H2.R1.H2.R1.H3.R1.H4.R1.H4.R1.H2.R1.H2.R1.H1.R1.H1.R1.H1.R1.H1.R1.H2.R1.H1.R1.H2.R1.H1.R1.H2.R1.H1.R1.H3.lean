import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 801734203301724323) (lf 14362402902) (lf 801734203301724323) (lf 801734203301724323)) (lf 68723570860061) (lf 136354006220952)) (node (node (lf 9961593105864873607174) (lf 3162411) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447385737) (lf 15704850472) (lf 128104447385737) (lf 128104447385737)) (lf 6644359235) (lf 6376005665)) (node (node (lf 7822230220957683957892) (lf 3391829) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 16644915320) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 1071986469458493610)) (node (node (lf 2214830101) (lf 3375485) (lf 2214830101) (lf 2214830101)) (lf 1396149973103722518) (lf 5839151171) (lf 1071986469257216176))) (node (node (node (lf 73733) (lf 3178765) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 10201735192) (lf 125906229436579) (lf 125906229436579)) (lf 851282596235411612) (lf 120410684874907)) (node (node (lf 1187977) (lf 3359031) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 116560715481146) (lf 129205167038635) (lf 129205167038635)) (lf 46734412161093) (lf 1603340847750594628)) (node (node (lf 963857191877664902) (lf 3318163) (lf 963857191877664902) (lf 963857191877664902)) (lf 434227) (lf 7315529805) (lf 139104127639725)) (node (node (lf 2214846487) (lf 1106053) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 46734814781461) (lf 141303956185305))) (node (node (node (lf 1630343) (lf 3227925) (lf 1630343) (lf 1630343)) (node (lf 3154436131) (lf 15302008932) (lf 3154436131) (lf 3154436131)) (lf 4228341791) (lf 1135028616763637916)) (node (node (lf 14161191059) (lf 3440961) (lf 14161191059) (lf 14161191059)) (node (lf 4094042157) (lf 16912449608) (lf 4094042157) (lf 4094042157)) (lf 47833655337027) (lf 61029808365607)) (node (node (lf 119309428007061) (lf 3408231) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834773) (lf 6376005711) (lf 16040943823)) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (lf 33539064487963) (lf 972894631594852500) (lf 141304224653501))) (node (node (node (lf 1417361) (lf 3244315) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 117657945423896) (lf 26940786663433) (lf 26940786663433)) (lf 4228259873) (lf 69825364451359)) (node (node (lf 83417800140907063963435012) (lf 3408201) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 139652339056726) (lf 1433647) (lf 1433647)) (lf 1035941177349128326) (lf 136904835916005)) (node (node (lf 102815008792731) (lf 3359091) (lf 102815008792731) (lf 102815008792731)) (lf 101716973625493) (lf 16040714439) (lf 17248936173)) (node (node (lf 1335331) (lf 1187847) (lf 1335331) (lf 1335331)) (lf 105015911211163) (lf 122610110881991) (lf 141304358756543)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 15301927012) (lf 55528894275619) (lf 55528894275619)) (lf 8389107757) (lf 1558297154224275482)) (node (node (lf 1302663) (lf 3309867) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 102266661453876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 193520355377184)) (node (node (lf 47830836387863) (lf 3539285) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 139654620758136) (lf 16040583343) (lf 16040583343)) (lf 129207314784459) (lf 68726792429645)) (node (node (lf 10537361557) (lf 3473789) (lf 10537361557) (lf 10537361557)) (lf 3825639465) (lf 102157552558725185994768402) (lf 811091))) (node (node (node (lf 1122437) (lf 3293453) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 12080783412) (lf 125906229502117) (lf 125906229502117)) (lf 1135011022027194524) (lf 990912328639266970)) (node (node (lf 1204243) (lf 3506487) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 126456320278586) (lf 129205167022243) (lf 129205167022243)) (lf 97926090784102505085681668) (lf 1603340847750348836)) (node (node (lf 13745439023113) (lf 3490145) (lf 13745439023113) (lf 13745439023113)) (lf 483379) (lf 14832738507) (lf 16980484301)) (node (node (lf 4228112411) (lf 10200743941) (lf 4228112411) (lf 4228112411)) (lf 8120639529) (lf 1531270608053633044) (lf 140754200363224))) (node (node (node (lf 79791760533807327459983364) (lf 3211543) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 1917073) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8523341871) (lf 6376087631)) (node (node (lf 12013756563) (lf 3547567) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 125358553464916) (lf 7315365933) (lf 7315365933)) (lf 56630687899719) (lf 1612349146651181094)) (node (node (lf 7969822190145161576596) (lf 3539303) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464596172608782356) (lf 7449731147) (lf 16040911023)) (node (node (lf 1318945) (lf 15301640197) (lf 1318945) (lf 1318945)) (lf 11584834534455804051482) (lf 52232641470535) (lf 140754468831420))) (node (node (node (lf 1679493) (lf 3195173) (lf 1679493) (lf 1679493)) (node (lf 10920724715757726105608) (lf 15704719384) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1441185969646010416) (lf 122610245099727)) (node (node (lf 86321931657363) (lf 3539273) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (lf 40136939708425) (lf 136904835915945)) (node (node (lf 120409073885339) (lf 3506547) (lf 120409073885339) (lf 120409073885339)) (lf 828761849185206420) (lf 5436465229) (lf 16040927441)) (node (node (lf 6644080675) (lf 10201653272) (lf 6644080675) (lf 6644080675)) (lf 855787295844155546) (lf 122609976533143) (lf 140754602934462)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 1917063) (lf 55528894341157) (lf 55528894341157)) (lf 95509714816837451367415836) (lf 122610379350227)) (node (node (lf 1695903) (lf 3260721) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 119858847760436) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161633475) (lf 6778806307)) (node (node (lf 5838725143) (lf 3473751) (lf 5838725143) (lf 5838725143)) (lf 3288703017) (lf 129207314768067) (lf 15906726117)) (node (node (lf 12684894365) (lf 3383707) (lf 12684894365) (lf 12684894365)) (lf 466969) (lf 14295916691) (lf 1728691))) (node (node (node (lf 1105927) (lf 3244303) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1187912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341791) (lf 121510733455517)) (node (node (lf 5570207763) (lf 3440955) (lf 5570207763) (lf 5570207763)) (node (lf 1053944578930204834) (lf 139650460008506) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377182403) (lf 130307497435301)) (node (node (lf 10330428896601853558792) (lf 3309923) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3959840787) (lf 15906513101) (lf 9298226494919463764140)) (node (node (lf 6375858207) (lf 12080021509) (lf 6375858207) (lf 6375858207)) (lf 136901614280873) (lf 121510330785941) (lf 1153058409375531192))) (node (node (node (lf 237585) (lf 3375385) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 16912621692) (lf 127005338427555) (lf 127005338427555)) (lf 105015844126878) (lf 8523604055)) (node (node (lf 29138736029715) (lf 3195205) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 138552693194836) (lf 15906218155) (lf 15906218155)) (lf 98530627489893313900199942) (lf 128108608413863)) (node (node (lf 1269787) (lf 3309933) (lf 1269787) (lf 1269787)) (lf 103916265447603) (lf 14027448523) (lf 131407411994831)) (node (node (lf 2214830105) (lf 1916933) (lf 2214830105) (lf 2214830105)) (lf 105016045559987) (lf 1540282755446358086) (lf 69826438225983))) (node (node (node (lf 918828892453732484) (lf 3227943) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 98967321215016) (lf 101716168335525) (lf 101716168335525)) (lf 1441184869865881632) (lf 140202699612319)) (node (node (lf 117108525670547) (lf 3260747) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 15705342052) (lf 4228243495) (lf 4228243495)) (lf 12101424440460528091144) (lf 16712016041)) (node (node (lf 120409073868947) (lf 3408249) (lf 120409073868947) (lf 120409073868947)) (lf 3825524759) (lf 14027448525) (lf 15906709713)) (node (node (lf 6644129827) (lf 12080701492) (lf 6644129827) (lf 6644129827)) (lf 4094124085) (lf 999917878962077846) (lf 17249067261)))) (node (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 16912539772) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 121510733439131)) (node (node (lf 139273) (lf 3424565) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 136351522422836) (lf 102816082665643) (lf 102816082665643)) (lf 55530236715075) (lf 1876069)) (node (node (lf 118208171548823) (lf 3391835) (lf 118208171548823) (lf 118208171548823)) (lf 11879702697) (lf 5436448843) (lf 139104127639781)) (node (node (lf 14832607389) (lf 3506559) (lf 14832607389) (lf 14832607389)) (lf 8120639513) (lf 14698569923) (lf 25233924152))) (node (node (node (lf 581639) (lf 3424531) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 14362484822) (lf 56627600613411) (lf 56627600613411)) (lf 1040447) (lf 139103053717661)) (node (node (lf 82814444134824463330082835) (lf 3277117) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 15301640264) (lf 3020251173) (lf 3020251173)) (lf 1026937276495052932) (lf 129757741613220)) (node (node (lf 119307280507017) (lf 3457381) (lf 119307280507017) (lf 119307280507017)) (lf 12550824099) (lf 8707854109071898132676) (lf 1648378493358686254)) (node (node (lf 14966595743) (lf 589829) (lf 14966595743) (lf 14966595743)) (lf 136351858458792) (lf 121510330671253) (lf 25502392380))) (node (node (node (lf 630813) (lf 3490073) (lf 630813) (lf 630813)) (node (lf 1035923583015338118) (lf 98966247473176) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1144019321196232862) (lf 52232909938767)) (node (node (lf 29139004497941) (lf 3227975) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 126458199326806) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 127558852591782)) (node (node (lf 10404224882845128286226) (lf 3285391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996995733) (lf 13893198023) (lf 140203773452495)) (node (node (lf 88521357631641) (lf 16912449541) (lf 88521357631641) (lf 88521357631641)) (lf 103916399648923) (lf 1540282755446259734) (lf 1720444884026638398))) (node (node (node (lf 385031) (lf 3424553) (lf 385031) (lf 385031)) (node (lf 128104447402121) (lf 117659019165736) (lf 128104447402121) (lf 128104447402121)) (lf 5570601027) (lf 1004422578034032798)) (node (node (lf 117110136316053) (lf 3342673) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 15705358438) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 130307900137643)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 11437260579666500304918) (lf 6107603027) (lf 17248886961)) (node (node (lf 12013838499) (lf 1105992) (lf 12013838499) (lf 12013838499)) (lf 33539064504365) (lf 136903762043033) (lf 3162371))))) (node (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 14630469639) (lf 1351717) (lf 1351717)) (lf 4094074925) (lf 136354006204568)) (node (node (lf 1302673) (lf 3195179) (lf 1302673) (lf 1302673)) (node (lf 128105521225897) (lf 136350717116456) (lf 128105521225897) (lf 128105521225897)) (lf 6644392003) (lf 23623090256)) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 16913350780) (lf 16040452267) (lf 16040452267)) (lf 129206509478091) (lf 129758144315562)) (node (node (lf 4093911069) (lf 3391869) (lf 4093911069) (lf 4093911069)) (lf 1396149972701069334) (lf 5839151123) (lf 1153052362329948336))) (node (node (node (lf 172037) (lf 3195149) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 11274616849) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429913260) (lf 999920078253867210)) (node (node (lf 1319057) (lf 3408183) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 117660227125306) (lf 102816082649251) (lf 102816082649251)) (lf 55530505183301) (lf 1603340847750594596)) (node (node (lf 963857191810515078) (lf 3375457) (lf 963857191810515078) (lf 963857191810515078)) (lf 3959857203) (lf 7315497029) (lf 16980484325)) (node (node (lf 4228128799) (lf 1187845) (lf 4228128799) (lf 4228128799)) (lf 66524279119913) (lf 186922681647172) (lf 141303956185273))) (node (node (node (lf 1122313) (lf 3277077) (lf 1122313) (lf 1122313)) (node (lf 56628003266595) (lf 15435874321) (lf 56628003266595) (lf 56628003266595)) (lf 8523341883) (lf 1135028616360984732)) (node (node (lf 10403111059) (lf 3473729) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 17046683720) (lf 7315267629) (lf 7315267629)) (lf 56629748359235) (lf 56631493189671)) (node (node (lf 119309428072601) (lf 3424615) (lf 119309428072601) (lf 119309428072601)) (lf 29140480991253) (lf 7449747535) (lf 16040943791)) (node (node (lf 14966579351) (lf 14362386518) (lf 14966579351) (lf 14966579351)) (lf 34638576115739) (lf 990909030104334484) (lf 141304224522429))) (node (node (node (lf 1679505) (lf 3277083) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 119856968712216) (lf 26940786647049) (lf 26940786647049)) (lf 4094107681) (lf 69825364418639)) (node (node (lf 83418980732527781374738436) (lf 3424585) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 125358956118106) (lf 3288719403) (lf 3288719403)) (lf 1035945575395639430) (lf 128108608659625)) (node (node (lf 120407194837147) (lf 3391859) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 16040845519) (lf 16040960209)) (node (node (lf 2617548835) (lf 1105937) (lf 2617548835) (lf 2617548835)) (lf 102816351084699) (lf 122610110881943) (lf 140203773386943)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 15435874311) (lf 29140078370853) (lf 29140078370853)) (lf 8389107741) (lf 1558297154224209946)) (node (node (lf 1433735) (lf 3178801) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 12080185396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14161584323) (lf 23622975520)) (node (node (lf 5838675991) (lf 3359063) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959783715651750) (lf 139654889193596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416439491) (lf 68726792429613)) (node (node (lf 12684861595) (lf 3506557) (lf 12684861595) (lf 12684861595)) (lf 3825639449) (lf 14430150867) (lf 811059))) (node (node (node (lf 1220741) (lf 3326221) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 12482723857) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1564735) (lf 999919527894007962)) (node (node (lf 1543675923) (lf 3522871) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 15704997946) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681079912863791333380) (lf 130307766132933)) (node (node (lf 18143619768329) (lf 3514795) (lf 18143619768329) (lf 18143619768329)) (lf 417827) (lf 15906480331) (lf 16980484269)) (node (node (lf 6375596059) (lf 10201636888) (lf 6375596059) (lf 6375596059)) (lf 8120639513) (lf 186922681532436) (lf 140754200363192))) (node (node (node (lf 79791760605864921497911300) (lf 3227927) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 16643981329) (lf 96218610196643) (lf 96218610196643)) (lf 8523341855) (lf 8523604059)) (node (node (lf 14161240211) (lf 3391811) (lf 14161240211) (lf 14161240211)) (node (lf 11879686315) (lf 126458065109076) (lf 11879686315) (lf 11879686315)) (lf 47834057990211) (lf 1612345298024710182)) (node (node (lf 7969822186296669536392) (lf 3178861) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363446580124630417428) (lf 6375989319) (lf 17114718415)) (node (node (lf 2214846489) (lf 15301910628) (lf 2214846489) (lf 2214846489)) (lf 11584834534455803985946) (lf 52232641470487) (lf 140754468700348))) (node (node (node (lf 1417373) (lf 3227941) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218145800) (lf 136349643374616) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1441185969646010400) (lf 140202699612375)) (node (node (lf 99516071190675) (lf 3162443) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 138553095848026) (lf 3154468903) (lf 3154468903)) (lf 44535120453641) (lf 16712016101)) (node (node (lf 102815008776339) (lf 3539315) (lf 102815008776339) (lf 102815008776339)) (lf 846776247694688404) (lf 5436465225) (lf 16040927409)) (node (node (lf 2886000675) (lf 11274616839) (lf 2886000675) (lf 2886000675)) (lf 846779546229620890) (lf 999917878962176198) (lf 1153061708313116862)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 16643981319) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 122610379350219)) (node (node (lf 1695919) (lf 3309873) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (lf 945866985711370435) (lf 6913024067)) (node (node (lf 84023517438318590189256710) (lf 3490135) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11215841098488869093392) (lf 981897982156300482) (lf 16980484331)) (node (node (lf 14832378013) (lf 3408255) (lf 14832378013) (lf 14832378013)) (lf 991289) (lf 14698602707) (lf 1720498))) (node (node (node (lf 73735) (lf 3260687) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 14227767313) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8523341883) (lf 139103053766861)) (node (node (lf 1812127763) (lf 3506491) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 14227767368) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377247941) (lf 129757943210180)) (node (node (lf 10330428900450345598984) (lf 3375461) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550840499) (lf 14832738501) (lf 1957999)) (node (node (lf 10805829787) (lf 12080685108) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 121510599237829) (lf 2072701))) (node (node (node (lf 368657) (lf 3408153) (lf 368657) (lf 368657)) (node (lf 783718705347707014) (lf 17046683665) (lf 783718705347707014) (lf 783718705347707014)) (lf 139650796044462) (lf 6376054815)) (node (node (lf 46730922074131) (lf 3227973) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 139652204838996) (lf 11879686309) (lf 11879686309)) (lf 98531217785703672605851654) (lf 131407143297191)) (node (node (lf 50031738724379) (lf 3342701) (lf 50031738724379) (lf 50031738724379)) (lf 101716973740197) (lf 14027448519) (lf 131407411994799)) (node (node (lf 2214830105) (lf 1917061) (lf 2214830105) (lf 2214830105)) (lf 105016045559979) (lf 12617996332616565440534) (lf 210015244632158))) (node (node (node (lf 253969) (lf 3309863) (lf 253969) (lf 253969)) (node (lf 128104447402149) (lf 102265856147496) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 140202699579599)) (node (node (lf 117110136283283) (lf 3342667) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (lf 1477220814650114056) (lf 1117020816129425576)) (node (node (lf 837756402579759250) (lf 3424633) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228276247) (lf 114912791199888) (lf 17248919761)) (node (node (lf 87650737709102135901454371) (lf 12482723847) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4094124077) (lf 999917328870719638) (lf 17249067257)))) (node (node (node (node (lf 1597603) (lf 3211529) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 17046683655) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 121510733373595)) (node (node (lf 270353) (lf 3473717) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 138550545711156) (lf 129204361732267) (lf 129204361732267)) (lf 46734412128323) (lf 59930162520133)) (node (node (lf 118208171532435) (lf 3440987) (lf 118208171532435) (lf 118208171532435)) (lf 11879686313) (lf 5167996997) (lf 130307900350669)) (node (node (lf 8117414157133615939732) (lf 3539327) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825639465) (lf 14698569875) (lf 25233924152))) (node (node (node (lf 1122439) (lf 3522835) (lf 1122439) (lf 1122439)) (node (lf 3154452519) (lf 14630469649) (lf 3154452519) (lf 3154452519)) (lf 8523341871) (lf 1135028616763703500)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 15435874376) (lf 4094009387) (lf 4094009387)) (lf 8412670172895966150788) (lf 1062977070777794724)) (node (node (lf 119309428007063) (lf 3506533) (lf 119309428007063) (lf 119309428007063)) (lf 12550824083) (lf 1695823) (lf 1648386740299874350)) (node (node (lf 10671579287) (lf 1089608) (lf 10671579287) (lf 10671579287)) (lf 136351858458776) (lf 990910679573217476) (lf 208915598770236))) (node (node (node (lf 630829) (lf 3522841) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 102264782405656) (lf 1384489) (lf 1384489)) (lf 4228358193) (lf 69825364451415)) (node (node (lf 46731190542357) (lf 3260743) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 15705227350) (lf 15906218149) (lf 15906218149)) (lf 127008023044291) (lf 1071984270166769830)) (node (node (lf 10404368998033204142098) (lf 3309935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99517816152213) (lf 14966972619) (lf 140203773452463)) (node (node (lf 88521290514576) (lf 16912523388) (lf 88521290514576) (lf 88521290514576)) (lf 103916399583387) (lf 12617996332616565440534) (lf 1720444884026638398))) (node (node (node (lf 385055) (lf 3457321) (lf 385055) (lf 385055)) (node (lf 101716705222821) (lf 119858042454056) (lf 101716705222821) (lf 101716705222821)) (lf 6644342851) (lf 1144036915530088606)) (node (node (lf 117110136348821) (lf 3195219) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 136354877866086) (lf 12819243183) (lf 12819243183)) (lf 50032947060803) (lf 131407411765419)) (node (node (lf 2214830107) (lf 3539321) (lf 2214830107) (lf 2214830107)) (lf 1396149973103820838) (lf 5704933443) (lf 15638077617)) (node (node (lf 11476983971) (lf 14227767303) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 136903762026649) (lf 3187075))))) (node (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 14630838362) (lf 29139809902627) (lf 29139809902627)) (lf 4094074909) (lf 1794139)) (node (node (lf 1433745) (lf 3244331) (lf 1433745) (lf 1433745)) (node (lf 128105521160329) (lf 138549740404776) (lf 128105521160329) (lf 128105521160329)) (lf 97322144410151951708749891) (lf 23623090208)) (node (node (lf 1677910035) (lf 3473749) (lf 1677910035) (lf 1677910035)) (node (lf 12819226791) (lf 17047568510) (lf 12819226791) (lf 12819226791)) (lf 120410282221763) (lf 130857655943338)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 6107586627) (lf 1153052362061512880))) (node (node (node (lf 303109) (lf 3244301) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 11275477032) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022429913244) (lf 999920078253867162)) (node (node (lf 1450129) (lf 3424567) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 119859250413626) (lf 129204361715875) (lf 129204361715875)) (lf 55531042054213) (lf 1603336999258325028)) (node (node (lf 1253401) (lf 3408225) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 14027432139) (lf 15906676941)) (node (node (lf 6375612447) (lf 1089553) (lf 6375612447) (lf 6375612447)) (lf 66524279119897) (lf 186922681647124) (lf 141303956054201))) (node (node (node (lf 40134926082057) (lf 3293461) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912532515) (lf 15436226662) (lf 6912532515) (lf 6912532515)) (lf 69823216705583) (lf 1826911)) (node (node (lf 12013723795) (lf 3506497) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 117661971955796) (lf 4094009381) (lf 4094009381)) (lf 47834058006599) (lf 61029808136231)) (node (node (lf 6789122479188201341064) (lf 3457383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661720085) (lf 5302214727) (lf 17114718439)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 94902964506261946789871642) (lf 990910679573102740) (lf 139104127525053))) (node (node (node (lf 1286277) (lf 3424547) (lf 1286277) (lf 1286277)) (node (lf 10920724719606218145828) (lf 125354526933016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 4094042145) (lf 69825364418591)) (node (node (lf 83418980840616371454885892) (lf 3457353) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719399) (lf 126458467762266) (lf 3288719399) (lf 3288719399)) (lf 1035945575865442438) (lf 16712016103)) (node (node (lf 102814874558611) (lf 3424627) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571364) (lf 8781650092566125297862) (lf 16040960177)) (node (node (lf 2885984291) (lf 1187975) (lf 2885984291) (lf 2885984291)) (lf 855787295844221098) (lf 122609976631495) (lf 140754603065566)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 15436144742) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 1558295504352788506)) (node (node (lf 1695879) (lf 3211569) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 116560312827956) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 6913040483)) (node (node (lf 47830836371475) (lf 3408215) (lf 47830836371475) (lf 47830836371475)) (lf 1450033) (lf 129206509461699) (lf 1639370194458083372)) (node (node (lf 14832345243) (lf 3539325) (lf 14832345243) (lf 14832345243)) (lf 8120639541) (lf 14698586323) (lf 679987))) (node (node (node (lf 1351813) (lf 3162383) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 12483436602) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 516155) (lf 121510733455565)) (node (node (lf 1812111379) (lf 3359035) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 136351925076026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 130307766132901)) (node (node (lf 18143619751945) (lf 3539297) (lf 18143619751945) (lf 18143619751945)) (lf 417811) (lf 14027432133) (lf 139104127590605)) (node (node (lf 4228112407) (lf 11274616837) (lf 4228112407) (lf 4228112407)) (lf 66524279021593) (lf 119311307530389) (lf 140754200232120))) (node (node (node (lf 684626317392527492) (lf 3277079) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127004935774371) (lf 16644186232) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 6376087583)) (node (node (lf 7748434236364146507923) (lf 3490115) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11611234469) (lf 15705210964) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 1612349146650951718)) (node (node (lf 7969822190145161576584) (lf 3195245) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464594523139899412) (lf 7449731143) (lf 17114718383)) (node (node (lf 2214846489) (lf 15435874309) (lf 2214846489) (lf 2214846489)) (lf 11584825526706189451290) (lf 47834326425623) (lf 139104060407996))) (node (node (node (lf 1679517) (lf 3162407) (lf 1679517) (lf 1679517)) (node (lf 10920724719606218129416) (lf 138548666662936) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1441185969645944864) (lf 122610245099679)) (node (node (lf 117108257235091) (lf 3195211) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 139652607492186) (lf 4228243499) (lf 4228243499)) (lf 44535120437257) (lf 15638241449)) (node (node (lf 120407194820755) (lf 3252619) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163456660) (lf 5436448841) (lf 17248936113)) (node (node (lf 3422871587) (lf 11275395112) (lf 3422871587) (lf 3422871587)) (lf 855786745484361882) (lf 999917878962176150) (lf 140203706269886)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 16644104312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 122610379350171)) (node (node (lf 927837191354318982) (lf 3375413) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1342097980676988962) (lf 126455917625396) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1613893) (lf 6913024035)) (node (node (lf 87421443301523) (lf 3539287) (lf 87421443301523) (lf 87421443301523)) (lf 97318524526761) (lf 1053955576194228418) (lf 15906726093)) (node (node (lf 12684861589) (lf 3441023) (lf 12684861589) (lf 12684861589)) (lf 3825541145) (lf 14430134467) (lf 2039929))) (node (node (node (lf 188423) (lf 3293455) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 14228267092) (lf 1368103) (lf 1368103)) (lf 516143) (lf 139103053766813)) (node (node (lf 3422740499) (lf 3522875) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 14362001480) (lf 1417261) (lf 1417261)) (lf 954875284410613892) (lf 129757943210148)) (node (node (lf 10330428900450345582600) (lf 3391845) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12148170915) (lf 15906480325) (lf 69826438291535)) (node (node (lf 10805829783) (lf 12482723845) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 121510599237781) (lf 25502392428))) (node (node (node (lf 630801) (lf 3424537) (lf 630801) (lf 630801)) (node (lf 1035920284480454790) (lf 17046839422) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 139650796044446) (lf 8523604047)) (node (node (lf 46731190509587) (lf 3342661) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685025453) (lf 119861129461846) (lf 12685025453) (lf 12685025453)) (lf 98531217821735768159698950) (lf 130857454854342)) (node (node (lf 50031738740763) (lf 3162479) (lf 50031738740763) (lf 50031738740763)) (lf 101716973740181) (lf 14966989007) (lf 140203773485263)) (node (node (lf 270365) (lf 16643981317) (lf 270365) (lf 270365)) (lf 105016045559963) (lf 1540282755446358038) (lf 210015244632126))) (node (node (node (lf 385041) (lf 3375401) (lf 385041) (lf 385041)) (node (lf 101716705222823) (lf 11274879016) (lf 101716705222823) (lf 101716705222823)) (lf 4765294659) (lf 140202699579551)) (node (node (lf 99516339658901) (lf 3178833) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 1477224663142154248) (lf 131407546245323)) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (lf 3422871575) (lf 1728595) (lf 17248919729)) (node (node (lf 11208532131) (lf 12483354682) (lf 11208532131) (lf 11208532131)) (lf 4094124061) (lf 136903762043093) (lf 17249050873)))) (node (node (node (node (lf 873787397950718084) (lf 3227913) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 17046757502) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 122610245066955)) (node (node (lf 401425) (lf 3506485) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 139650057355316) (lf 102815948431523) (lf 102815948431523)) (lf 55530505150531) (lf 55531981545509)) (node (node (lf 711652314142883974) (lf 3490139) (lf 711652314142883974) (lf 711652314142883974)) (lf 797232803100295312) (lf 7315497035) (lf 130307900350637)) (node (node (lf 1302559) (lf 1105925) (lf 1302559) (lf 1302559)) (lf 3825639449) (lf 8043744303020015894674) (lf 25233924152))) (node (node (node (lf 1237127) (lf 3178773) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 14630920282) (lf 56628003282983) (lf 56628003282983)) (lf 8523341855) (lf 995415378645057692)) (node (node (lf 10403094675) (lf 3375425) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 1917000) (lf 7315234859) (lf 7315234859)) (lf 1026937276964839556) (lf 1892455)) (node (node (lf 119307817394325) (lf 3539301) (lf 119307817394325) (lf 119307817394325)) (lf 837768498751226002) (lf 5436465227) (lf 16040943847)) (node (node (lf 12819095707) (lf 14227767301) (lf 12819095707) (lf 12819095707)) (lf 136351858360472) (lf 8117540287063797563540) (lf 208915598770236))) (node (node (node (lf 9887797121271134814212) (lf 3162395) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 10201137176) (lf 26940786663461) (lf 26940786663461)) (lf 4228358177) (lf 52232909938719)) (node (node (lf 46732801155093) (lf 3342663) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 136353804124246) (lf 15906349229) (lf 15906349229)) (lf 127008023109831) (lf 130857387475110)) (node (node (lf 10404369013426501156891) (lf 3342703) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103916265447589) (lf 16040714443) (lf 9372022478413690945710)) (node (node (lf 88521290481808) (lf 17046683653) (lf 88521290481808) (lf 88521290481808)) (lf 105015911276715) (lf 122610110882003) (lf 141304358887647))) (node (node (node (lf 647199) (lf 3506473) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 125355600674856) (lf 128104984289445) (lf 128104984289445)) (lf 5033746499) (lf 1144036915530023070)) (node (node (lf 6641530511650192507012) (lf 3277139) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 138553901154406) (lf 16040468655) (lf 16040468655)) (lf 1486230763086635074) (lf 130857723322570)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 1396149973103820822) (lf 5704933395) (lf 1153052362330144976)) (node (node (lf 12013854883) (lf 14228185172) (lf 12013854883) (lf 12013854883)) (lf 68723570860085) (lf 136354006221012) (lf 3195139))))) (node (node (node (node (node (lf 548899) (lf 3293443) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 15301640199) (lf 55528088969251) (lf 55528088969251)) (lf 8389107765) (lf 1558297154224275530)) (node (node (lf 1695889) (lf 3260715) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 139649252048936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 193520355377184)) (node (node (lf 2080579607) (lf 3490133) (lf 2080579607) (lf 2080579607)) (node (lf 16040452263) (lf 138555109113976) (lf 16040452263) (lf 16040452263)) (lf 129206375243971) (lf 1941613)) (node (node (lf 10805813403) (lf 3441021) (lf 10805813403) (lf 10805813403)) (lf 466997) (lf 6107586579) (lf 1153051262549885104))) (node (node (node (lf 565253) (lf 3260685) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 12080021521) (lf 125906229469349) (lf 125906229469349)) (lf 1135011022429847708) (lf 999920078253801626)) (node (node (lf 1712273) (lf 3473719) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 125356808634426) (lf 129205167055019) (lf 129205167055019)) (lf 55531042086981) (lf 13134568224772871192612)) (node (node (lf 18143619768341) (lf 3440993) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 13758980293) (lf 15906676909)) (node (node (lf 2080595991) (lf 1187973) (lf 2080595991) (lf 2080595991)) (lf 3825541145) (lf 1531270608053633044) (lf 136904835801273))) (node (node (node (lf 79790579942186610048679940) (lf 3162391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912598055) (lf 1916945) (lf 6912598055) (lf 6912598055)) (lf 69823216705567) (lf 6376087639)) (node (node (lf 14161207443) (lf 3522881) (lf 14161207443) (lf 14161207443)) (node (lf 7315234853) (lf 119860995244116) (lf 7315234853) (lf 7315234853)) (lf 56630151028807) (lf 1612349146651181126)) (node (node (lf 7969714099905612644488) (lf 3506535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464596172608782372) (lf 6375989323) (lf 16040911055)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455804051498) (lf 1761367) (lf 140754468831452))) (node (node (node (lf 1417349) (lf 3178789) (lf 1417349) (lf 1417349)) (node (lf 10920688686960707141640) (lf 126454038577176) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 11806195463340117327904) (lf 105785658223678075989245982)) (node (node (lf 83418980840616371656237060) (lf 3490121) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228259887) (lf 15705260122) (lf 4228259887) (lf 4228259887)) (lf 44535120453701) (lf 15638257833)) (node (node (lf 120407060603027) (lf 3473779) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571348) (lf 1712209) (lf 17248936169)) (node (node (lf 3422855203) (lf 10200743943) (lf 3422855203) (lf 3422855203)) (lf 855787295844221082) (lf 122609976631447) (lf 140754603065534)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 1916935) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 12765570287405265141786)) (node (node (lf 1433759) (lf 3244337) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 117659824472116) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161600707) (lf 6778806339)) (node (node (lf 5838659603) (lf 3424599) (lf 5838659603) (lf 5838659603)) (lf 3288719401) (lf 129207314800843) (lf 1639378441399271468)) (node (node (lf 10805813397) (lf 3359103) (lf 10805813397) (lf 10805813397)) (lf 466985) (lf 14295916739) (lf 203416228479026))) (node (node (node (lf 1613957) (lf 3211535) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 589841) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228341807) (lf 139103053766869)) (node (node (lf 3422724115) (lf 3391803) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064430763) (lf 138550948364346) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840311491) (lf 128108474179749)) (node (node (lf 10330428900450345598996) (lf 3195235) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3959840803) (lf 14832771277) (lf 139104127590573)) (node (node (lf 6375596055) (lf 11275378728) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 121510330785989) (lf 136904768684216))) (node (node (node (lf 756683911430455428) (lf 3293463) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005338443943) (lf 16912449553) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 6376054863)) (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 136353669906516) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 131407277777095)) (node (node (lf 7969822190145161560200) (lf 3244397) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608667668) (lf 7449862223) (lf 140203773485287)) (node (node (lf 270367) (lf 15436128358) (lf 270367) (lf 270367)) (lf 11584834533905444192282) (lf 52232641372183) (lf 2089087))) (node (node (node (lf 1679533) (lf 3211559) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 139648178307096) (lf 97318121824421) (lf 97318121824421)) (lf 1441185969377509408) (lf 140202699612367)) (node (node (lf 99516339626131) (lf 3244363) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 126459138850916) (lf 7449468971) (lf 7449468971)) (lf 1477224663142154308) (lf 136904835899561)) (node (node (lf 120409073901723) (lf 3375481) (lf 120409073901723) (lf 120409073901723)) (lf 3825623063) (lf 12396576851988690042896) (lf 17248919785)) (node (node (lf 6644097059) (lf 12080021511) (lf 6644097059) (lf 6644097059)) (lf 1548349) (lf 972895731106496662) (lf 141304359002361)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 16912449543) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021045) (lf 121510733439179)) (node (node (lf 1187857) (lf 3391797) (lf 1187857) (lf 1187857)) (node (lf 1342104577880981547) (lf 15704948788) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 46734143692867) (lf 13060754226330580041762)) (node (node (lf 118207768879251) (lf 3359067) (lf 118207768879251) (lf 118207768879251)) (lf 11879702701) (lf 1679437) (lf 15906726061)) (node (node (lf 14832345237) (lf 3473791) (lf 14832345237) (lf 14832345237)) (lf 8120639529) (lf 14430134419) (lf 3080313))) (node (node (node (lf 319495) (lf 3326223) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 14362001425) (lf 2751782947) (lf 2751782947)) (lf 516127) (lf 139103053717709)) (node (node (lf 5570224147) (lf 3178813) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 14630469704) (lf 3288703019) (lf 3288703019)) (lf 1026932878448541828) (lf 127558718357668)) (node (node (lf 101715094462613) (lf 3424613) (lf 101715094462613) (lf 101715094462613)) (lf 12148170899) (lf 15906611405) (lf 69826438291503)) (node (node (lf 12819112095) (lf 12483338298) (lf 12819112095) (lf 12819112095)) (lf 101716906541208) (lf 119311307415701) (lf 208915598770236))) (node (node (node (lf 368669) (lf 3473689) (lf 368669) (lf 368669)) (node (lf 1035923583082487942) (lf 92369177608216) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 139650795946142) (lf 8523603999)) (node (node (lf 46732801122323) (lf 3162439) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 125358687682646) (lf 15906250925) (lf 15906250925)) (lf 118211393151171) (lf 130857454854310)) (node (node (lf 50031738707987) (lf 3244399) (lf 50031738707987) (lf 50031738707987)) (lf 103915996995749) (lf 16040730831) (lf 140203773485231)) (node (node (lf 270361) (lf 16644087928) (lf 270361) (lf 270361)) (lf 103916399648939) (lf 1540278906820018198) (lf 210015244501054))) (node (node (node (lf 647185) (lf 3408169) (lf 647185) (lf 647185)) (node (lf 128105521160359) (lf 116559507521576) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 1144036915530088654)) (node (node (lf 117108525703317) (lf 3211601) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (lf 1477224663142137864) (lf 131407546245291)) (node (node (lf 981886983818403986) (lf 3473785) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228177943) (lf 5839167571) (lf 17248886993)) (node (node (lf 11476967587) (lf 589831) (lf 11476967587) (lf 11476967587)) (lf 8389107771) (lf 119311441764505) (lf 141304291885304)))) (node (node (node (node (lf 1089541) (lf 3260681) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 10200743953) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971869) (lf 122610245001371)) (node (node (lf 663569) (lf 3522869) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 12482838586) (lf 129204227498147) (lf 129204227498147)) (lf 55531042021443) (lf 59930162274341)) (node (node (lf 963853893275631750) (lf 3277151) (lf 963853893275631750) (lf 963853893275631750)) (lf 1466419) (lf 5436448837) (lf 139104127639757)) (node (node (lf 2214846491) (lf 1089543) (lf 2214846491) (lf 2214846491)) (lf 8120639541) (lf 1744981) (lf 25233924152))) (node (node (node (lf 1368199) (lf 3195157) (lf 1368199) (lf 1368199)) (node (lf 6912548903) (lf 15301640209) (lf 6912548903) (lf 6912548903)) (lf 4228341807) (lf 1135028616763703452)) (node (node (lf 12013707411) (lf 3408193) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 16643981384) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 61029808365639)) (node (node (lf 119307280490633) (lf 3359079) (lf 119307280490633) (lf 119307280490633)) (lf 1482805) (lf 5436465223) (lf 17114718443)) (node (node (lf 14966579355) (lf 14228168788) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 990910679573217428) (lf 141304224653533))) (node (node (node (lf 1286289) (lf 3195163) (lf 1286289) (lf 1286289)) (node (lf 22542605918217) (lf 116558433779736) (lf 22542605918217) (lf 22542605918217)) (lf 4228325409) (lf 69825364451407)) (node (node (lf 46732801187861) (lf 3375433) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 138552827412566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 963883583311200390) (lf 15638257893)) (node (node (lf 87421711769747) (lf 3482023) (lf 87421711769747) (lf 87421711769747)) (lf 103916265447573) (lf 14966972615) (lf 16040960233)) (node (node (lf 88521156264080) (lf 17046741118) (lf 88521156264080) (lf 88521156264080)) (lf 105015911276699) (lf 119311441748167) (lf 141304358887615))) (node (node (node (lf 647215) (lf 3522857) (lf 647215) (lf 647215)) (node (lf 128105521160357) (lf 126455112319016) (lf 128105521160357) (lf 128105521160357)) (lf 5570617411) (lf 1144036915261587614)) (node (node (lf 7822122132367603810436) (lf 3375445) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (lf 1486237360290627659) (lf 130857723322538)) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (lf 1396146674166186006) (lf 6107619411) (lf 1153052362330144944)) (node (node (lf 12013887651) (lf 14362001415) (lf 12013887651) (lf 12013887651)) (lf 68723570860077) (lf 119311374647448) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x194464f8ced97821742675c975121d33a611f826899cf2d8c2e84cc99322242a632cc65106e26a41d98ce70f561eb42fd89bd189a24044068cc899cf33946328b550872327c4c78817126632725aacce5106e26a41d984390f5e17ec4de8c4d16aa327a62ecc5d04d133963f989dc98cb270441b89a9076617e463287ae99c72ed44994c9d8dca1bac6684c658de226b4012802118ca1b943758269139a32744e44ce1844e1bb435a4cdf89921b1a66ec58d0f25336e01280230642300a66cc2270dda335e38886b498fb150463e4cc5804e008c2d54859847e307a41bccc513aa0e6401180210f3625e440988591979202e040880b106d33160858cc499ab0ff41e44cd382e218aa668c9cd19562722662c3911989333e1c287ac991b32342d54ccd920226144924ccb8f1a169a664c877004a0084632826918f5331e24384e0998b27040818027004600840eb813510a62154406880f1202249c6618bab0b5626f2661c6450d093306190834a997f203448085aa997b075c09a4cbb882e1f3264ecc9d195532e60b883ec996f1c94038487f902a21fa65ac7110f0132ce39a87d290f325d443c4cb199521ee2657cbfb176132b638387b69957009c0128bd498e31ca46384ca996462262644cc891899329e5918902994b1a343634ca38d1a1b2a650cc4d1379327e32887d6993b31cc43b4c9b8ac21e1264cc673192f1d643f24c958d0a1f4c649cbe31245303e3f38c0f0fd1324629e84fc991f0c1404a4c8d92061a2c645c80f124d322648387b91026262a5aacb55131d321e37287a8990b31e445f4c83902625e43cd4c818caa31fe3448c7d8a861f4a63dc6f1135931e64c2889698ef30143e94c7591c231ce4c2893498e31cac0384c6f92562162636c8a118d7264445e4c69901e25ca42ec97d10b9319e4b989751181319637286f1139a08fc4d64c63838a115a630c7d70a9e1f5262fc33307cd20be040815b105e217e4bf885e98bb08fc37289cc98b7020441787ff10be192c0ad4c5998aa22525f2c79b17ca1f5a62bc5d10a9a1f4a62ac817131e1f5a629c41707cd31461b186b8989b009c0118c4c989f12cc0384c4d8aee169a625c3f70f713126408887a988f19a4287862a988b12b42dd4c438e5e01c2620c817131e1f4a61fc897101a21dc1344c3d8e8a1f9a61dc79d18731ee461bc971186b26144c14c33901a260c3dc4c318bea1eba617c5f50f592ef60138023177930b637087ae983b228440b8c1c985717d4614c58b0bdd309e59b8894984b20344a04bff8d1a2ffa611c64b0fad308632285ec983f00940108bc7978e09a260ec87504d1306e33685f298330dec60bcbd1114130565c38346982714443154c11902a227a607c6750e9a0252606cc091201302e40b898f0fa930264068c0792e21e6a602cbe50f35300e3ce8971130a225c1a54c019026241a5ffc027004a00843528933126a205c406896111c21e3c279857517fb12fc2f74bfb8b4e2fe649c895f12092fde1a58bf5920e2fce495889c97e323845f7c98512012fb61d887ae97d72dbc44d4be98f3e2f9e3ea8be592de2f8e4c8898e97c31b1c5efcbb512dd2f765c4879c97b719ac2f94bd9900a056a5ebc4c70d8d2f5634686a497a71fec440829490e325b443848ad902e22b25e8c817179f25bc3ce4bcd86462f2e012802306952f1e5e3887a97931b843d448e79026239a5e3c81112ee1e725e2c7190f912f0e26785d10a9e1b1a3edc5d10fb62f064878975132923664b688d8977f132427946598afe196426785d0977b15e42d34b878f3a221e5c38896900b218c402888705292eee4318959110d2ee619183fd068d2ede1908389047e0d2c3658895176b264449f4bb38a6601c25d8c4a50d492ebe34686a2975b066432085290a6e1c0a5cac52917292eae2c585f50bd92ea6190898f132a205c4078895117a22941a4846b024e0df25d3c6b70d6a14d43938070974b1adc35a853509692e6e2b08b9a97471d6c2b0809497430aa43824b9f849a1ba436c4b9d8e7a1c125cdc30901292e663f987e4972f264443a4b958a561f1a5c9c79107b218925c8c29907d12e3e227844d01292e363a58b8b8fe21f925c4c935170f26144b84b858222043c5954b8386f61b245c0c8a716ff257c4a24b7d819e16925bdc34716f3080c35c4b77818a1e4a5bac44f0cea1fb25b9c0cf06952dc60b8862496df204449c4b6d82160df25b5c4a50b452da611f837a96cf042c06e8b658baa16945b1cb5512152d8629b86fc96bf19c4337809496bb203444b834896b71ff40044b59901a24042d24b5781ae16925aac81711fd2d4e35c86b30dde08aa5a8c8171216174259ec00904222cf25a7c63300e12d3620d8b3496970ce419d801c96931bfc38282dd0a5601c25a3c82f104701743ff8822968b1fe40044b438a221c0a5a0c0df167f002459ec05d0ff225f44104b3b86f62ce64b78b379322228259ac7210e3e01c2599c50f0cde188a598c4430fa92cbe20387b6965b142c2494b2b848a091c594c00901021ff44bf882e964f20bc0404b258f6a2c8e407898696431e3c3cc8961132225ba58fc4890df92c762ca859700392c6e12686d896331e442c7859101f2007458bc21906d12c5607c85c096270e4c3cd4b11844e1ada587c173001601c2586c02b017a06240b9808300e1) (ReplayFast.packedGroup 6 0x13243654d81870a1e6a6bfc37b04ba11a26bec4a30d4135ee24c84c109e535e62c087fa9aef042c6bac42d06f935ce11f86ca9ae315ec2be8b3e9adf0cd419b801c9adb1b943fa87aa9ad704cc6b4c8a1132221425adc9e11346025c06980db167d1ff64bf87fc8fff1ffc24f8b5a9acf07545a3cb470101359625f85d69ac7042c2eb4d61858a0afc2384d5f86420df26aec1cf086e11ba6adc3b10521356606c83489aaf0fc42354d5581a22caa6a9c39f1aa30c8c1f883469043208402e4d4f964a25ca6a6c5771a9703742d24b45894a1a823fdc7fb1689352626485d09a8f25e460085a49a8b03741a44d43894a35063508bf90b45311e2c98c469a7f020439c88351242256a69ecbeb0d4534ee4be88ea884b122429384ba8847109403584229a7316343124d378f961f2431c8c709a6b1a3457d873d160134ce3dc8d31930234be40b898f16613496062811c9a3f14c429686b29a2b1d2412886d69a272e542894ce589ba3392683c5330969340e00d84db0daa1b643a4825299ff14cc25d4ccf8e921e12614c03d008217cc5004bbf80c2018c05387310f0d2d3e1d08901808a04d2472cae10bea2b4a43dc64b15d1204631a8b4e901f203c1b789ad137224044e083a9004a00843ce8977102221ec01388e509e612fc5df89cd04d208d44b78817131e333c36e490186de203c4d689b9075220dc4d48103004e008c010879f12de25c44bb8817101a20444c7890111ca13cc25f8b19137a169c5de8575138a33fc2f94b198bee30a249ac23f178d203e68f836f1a0620dc4d483af163227044dc880f06de34944de80f91a4a26f4013802500421e6c689896f12e225dc4e68817101a20444c7893511ca1b9c68389c90d5213dc3838567199e1df2683c99d003e089c1b486b7066e0cd4258801c99eb10b42354b199a3e20dc4d48d071631330e3228cf096330dbc58c89b1071a330c58cc36f0206009c0118b191a2a26f258ccd2f106e26a408189a3133a007c07c8b19029216fc67a85ec9a5f0dbc41b89a9070a0ebc6814d2d873e1e6a695cb890f2d330e66189b09a53240440689250d0934966928c4c9a2b34542f785751a4f169c692c9011a472034690c9710f2d34564dc84bf1a29347e1c9836e9a3b265468dcc690f2d203e1b78393101d345601380211a2934664af88e49a2f2f9c3cb4d139a262efa68ac4f31a2723944088d0b92ee1e5a407c36f101e340e66d89b099cb1d1c36a4cc399b60dba60fc7070d65203e672836f004e00843cf89771022239440789b9177e13cc4e684bf0ece1b9c4d68c1f046a1b72407cd0b06de340c4de880f10b33034626480f99ca0dbc3cf8971101a240442c8973101e249c4b78817131e330a681cce506de20dc4d481031346267400f80f91a0627043cc89771022239442c814b1372013c5df86e713993446323868490b30dbc3cc89771022239441b89a9004e00841d789ad10b2307c4e682350ece26e42798d0f897e1b72681c837135203e408189a3133a007c2c585ef0bda17042df855f090e14cc27084b70dc6013c0a38cf5832633d2672cd0319ca0dbc41b89a9133a007c685879b12de25c44bb8817101a2044450898f1202239462689bd01f226e45df89cd1a1e1e442c8858f06d2007467c81f513ba1d1436b4d0f8f260c7c19989b51a1a27743a286d7085a08d41bd4d0d8886327a5dfc02700422efa685c83713522704683c5f71a0e26f2684c2e908dd341e1b78027004632fe3cd8cbf12e134165f789709a0733941b788371352040c4d1899d003e1e6c4b7897112e6205c406880f131e24044c18927198631344de80f9029605240278b190b8216fc299819300e2088c1b683ef083a1ee44ec4cc38206009c01189c1198626f42d38bbd0aea27142f68cff8cd6191467889dc998720dc4d4810301f2162c0a485ed0392330a67dc2d900e133961b7883713520ebc4d68027004221643cd89cd12de25dc40b8811131e239466789b909e6307c25f82350db5333e399874513ba328621c87d498f708d436b4c5d8f961f2431a8b3497ff0ecc3d6489787661eaa1b7c9d5112e0dbc41b89a917fe333c2fd85f9137a270462e8c4c97ff0e143d5436f912e27541b78bff073631ea644cc650f692ffe1c2883713522ffc4e087af0bf626f467d8407191131965f1898097ff20dc4d48b558bf21eba1b7c9b1112e27541b7838516aa0dc41c789ad0dde1ba44e489cd13721a342648cab19c61b2a1b7c9c113aa225c1c289b116aa1e84081836f071e26b437786e9139227345ff89b896ab20dc4d487af0bf22d544e0489793aa339441b89a918ca26c467f89c1112e1eac3d68ca118bb241440889391939225e0128023076a26b4190834b112e2274406881310ee241c62e87a9194317ec6504d018e7e2e6267fc837135217e43d68837135217e463289b1004a008c1da89ad06420d2c44b880d10ee1ea462ec0250042317267ac1b903b533964ea8ce519e933f64c387b499f71fd44ec4ce598ca26c4012802306420d2c44a8817131e339467cc65119e133d64ea8cf5138133de4c8893299eb20dc4d485f918ca26c4081802500460c841a588951132227440b880f1026263c4c38907004e008c67a8bab0bda26f42ba85a899eb191467889dd0fde2764679c4070f7133c621c87d699d300940108ce899df)) (q (ReplayFast.packedGroup 6 0x3a2e4938975121e36d26e3c5f51b8e28e2744c7231b1d3a1e0eb868a9cff39fc52a880d1d0b1fc4741ce4b0fc93a062bf86471b6939fe510864b1b9938963768a2488bf040c70c8a551c4a192c2fb85fb147229342bf85d51216244c4c8892b124625bc4cc8685193e117c3cf4e259c322954325808313ca38940904e7d8e661e0a712c5f51c4a293273dcd250f25324e64986849cf30e943cd4e778e461e0a73acded06f939ce3a78a489c1b38344854e71982e0df2494c92b125139be18f87929cdb020c4f280f901e6047272fc06300be1904734880d13ca018c02f89a70c8616343c98b4b07be397a735c01902e2364a734c80d1492399e39f87ec8c3318643c94e65986e1ef2731cc0919e539863c8851116860f8c3154e5f8c5614445244e5d872630ea72dc0a301420ecc2fd8e349cb3080c3514e578afe36d2729c5750f25389e6588346902f242c40b89810f71371e2fd8dc69c370ff43dc4d239a46260a409c58f0f2520364098a511c4e386c04380831ca61f843f98679149a18541c9879b12e220344c18e57189628b46e48c5e9caf29446798a289ca7386c51c8e271026294405380a51ca6293472587830f2e1c1c6a74e539c96394a72accc91245394e52880a7014a1e143c186e50dd61bc43838a4514822894518823f0d1a13243658e51927e205c4c087b49c9f1c1c72587829c9b20344c187b49c971cfc52448139c36204c04380830c5e19e25cbc78f04d22e5c4b04e4987de30ea604cc091305391e3468d729c8b33c4721c4071c65390604189e5026e02ec08e4e3f8f72083c71ec98d18220d1a70dce1b1c4f389c3228087010619f430a8a511c772954042808308ae33c44c7881713021ee41f7840707ee28a462f8a2c9c731e543fb4e37814602841c2838d073228a451085f71c6b03e40a74e3398ca1ee2718c7b518ca1f4a717cd4f0f3138b60eb84071c571a143dc8e29986a2492713c813010e020c317867c9c4b37345104e23885a28b25fec10317f9388619083469c3f10ac3f34da5897e3692709c0cf1c252286450893f06f61b2421587330fcd3876079836a9c37017c031866b0c8238663f88daa9c2f0ee407c83bc9c2712542e04cf7841e2eba620ccf71141204e031805f10263104335863c9883377c4098a350c8a018c02f8a550c7a184c5248e13014a029c38987830e7a29143998e111882248c499896f0f2e293437886eb1462289452084a50d1a1a1435281d7041e28845148e158bf22ffa709ce110e261d9c37e4e118e26029c0528e090e661e1c3fa8a4d1c1f34747054e0d902e25bc3cb4e0b88721f62704c0a7014a1e143df87809c0f029c05287f51c0b1b943c24e038e661f4a700c7070d4137fe6eb87969bfb36f44914dfb96ca28826fcc0dd069537de3468df5847e1b226f9c81712c20c843c74c25984a258a6f8c43919e237be1bd8ded932a22964ba88a49bd726546f4c9751285379e107834717d62ec26f2c9991802168a6f1c7130eb9351e6a3879c9bc31c4c5244ddf80c6017c3214813810e020c409867e9bb31e6c6ebc96f1b7b205c4c78cf09027018c02f86430106021c33c8613102619146de85fd146a028c050808313ca017c4d387ef1bae376400b83350202048c6edc1450bfd37663f787ab14721bac5208a491bb21d3c6e78a449bb3021403087e70e0a0f741554dd7946a28e404289e50f4e17fc44b83b51462375c6ec82531bb629046eec7230d69376e2bb8db1094a29142d186d911fe2d4625f8b509bb328c451c8a35010e27944d3801b03fa137c5d286d9148236c45224dd780c2269c0fc822a9bab244c49588a89b7b36f43c94dd3921a26144b14dd1847e28926e7ca311b6315dc2648b63894a17445b185a29b5736ac5244d8187321e6a409ca351472360452688130aee19146e78a21073236c43cd4dcf814602840a68147070a033c6db4dcd8756372e0eb879b0d0a322e64589729b03021c041806300be360433f87ef0c8536066c087ac9b930fbc3dc4ce799ce366a6c0c8131b7a28d451c85770c8a360451483b31b8f28846e2c10b03ae370e2ea8dbf9216205c49186849b0328d405180a100be269c19f8b671442051c08080bf0f252d9e2bb8b6696cb075c3424813946a1914043808313ca018c02f867f0c862d9452687ef1b7e204c0904b659472040c5b280cf1b01204e5148103146a28e42bb80a30142020c4f281230642005c05d80c3018a053c1c283b5144a370c4548813122617526e1c08500c20dfc1be823f085610e42168a4514aa28b43f383ed0e9e0ab26dfc0a30142020c4f28dbf1b0229340908dc18766053a6c0c103147215dc05180a1010627942ea890b102e25bc0908d81029d36fe0818a39019e2d962bb8b649b7b018c02f86110c7936ee664896e9b6336c44b74db98aee36d26dbcc0d1b3536d608585d49b670c841a44c839906244a6d7c817020636ba6d8c10b102e36be48585d49b5b105c2284dab814e029439f87130f0536a61f783469b4f15dc2d14da58e661b1a6d1cc2706f936862cd81729b3f0fbc3e64d9d87621eaa6cdc5770b49366669586a29b2f2e243514d9580c6017c2da863c9b2714543154d918866308a6c7c7f10f9136363f887c6918f11ac40ac815118d362e28a86289b1319443e94d8783ae04ba6c2c32906f92c8e59189369b07) (q (ReplayFast.packedGroup 6 0x24e44a288950d421b1c36483490932131c6aa4f078e7e3c1c7868acc96bf2d7c789c6250c4e124428a4f0d8e8a1cfc78a874b1e1a3c4c6c64f158d1a2be2789cf090e5216342e1802f1e1631c4788c18b0c513c3639987450e7e1d2c6c68f0d15f23c445734c2589921e3c61286c69e232af426486471bc520b64be882c9e1f2fac1a34f0d9e121ca438385750afe170c24a802f18e23c2c0c58629156e2b942648ce29e17122428a4ce38d8e338c3504f09805606546384f078e7e2bc26e9c78f1ba61742782c7f10fe62c1a781c02b005e170a780ce85149925564be89549b9f290471b845f0c5e28d42bb890f149a373c6824eff86460d1a5fcc5a317f21a926efcb8106f5373e2528a3096971fbc3f2490f921e1fd46d5845f121e18bc51a8ea3148238dc5a58a4514aa19446e7490f9bbe38dc406890f0bf6288477f8a551d771944754c1d71bfa1a12487c45f1bbe2d2c71b880d1d521bac4878a55131f1fcc3d4490f901a117c71b8b4b1bbe3aa43758a451462132405380a5014602843288e5f0f021ccc6c48995131e1acc4ba89910b72243c49185d90d0a040c0eb8eba9d5329445208a450d1a28c42648ea90d8e250c4ba89951b12295477fce4b17313bf638387b49d531ccc5cc8a55149216340428061134e279475487070f6a3bee4c08ef99322263c67c4ef7847e1b32734c3ef0f75397e3888a489c23185c3c94b4b949220345a58e6914922d2c71b86e514aa19447084e3b8e7a1b525a5ca4908be38dc406805f134e27940318a510c8616343c98ef716963b6472f8a550ca238ea77bc5110c563b641f18b9c996b029c052873d1969397e524880d010a020c3a78e5e920725d448185a29deb329c2d14eef92ea240a770c3e30f2539ee2d18b25964a240a734c7ef1da524de4ba89369c6f117c51c8e37149a39ec2fc85930f2627944068e690be6020c6924e699cd2117c51c8593101a269c4f287931dc218ac76c83e3169629243898b429dc328e473489e5010e123477084e09cf738dc5268e6908be28e42c9880d010a020c4d389e50bd639ec3f787e908a21e4c1ef8eef169521564ba88549cf7295471b8a4d1cd21fd473d4edf9dbe265a777c48d0c5539ee406845f1472164c71b8a4d1cd217b42f584390f5a3b841c284bf0206020c4f28a451cf604741d983b514522894190823f06fa229c4af89451bc21b3273dc9e5010e00642704e699cd238dc5268a3900be018c2fa86429cd3294451c845f0b2620342f681031cf628a47778e69145a3bce2168edc9cd3117c4068a390b2617b408185eb134e27945a5848d0c560f7c7348a551de310e476e4eef88be3b9c51c4e7b88be377c71b8a4d101a28e42c985ed0106279472d8e7a9cbf397c3f64ee78b261e4a772c46b18da0df276ec32119e60e1c7734e398f1a1692471c97511c538de51c8ee51dba29545288e391c6e1e6c05380a512e225cc4c28975130626543da87071ddb1e0c775c73319413ba60c186849c733b7471c4ee7930e22941be4ee594723b7452a845f0b2610e40428061134e279477287bf07261e6c4b98975132a1f5452487331d513b9652a8de11a2d22ae46488aa9dc725d44ca87d49d531e4c37e86ff0a2207fc7544ee188be164c406808500c2269c4f2808700c6136c3c98b4b1db218ac28a87130e7a1bfc0ff82aa97c31a345f04edf96fe1b1a76ece191d993b6e08185f29d9b29443cb8971130a260c6258ecc9cbf397c2284ed98106017c76bc0c902e53b5600c84db023a17ca769c74f0fc93b4639986fe9d9f12942d54d6f934e27946b787929d9b397c5164e3780be018c71b86429d971e5c764c97312ea26546504ec788561f52762c7f10e8a1f9275ec4c91bc717443638bd196fe244249fcbd1127d117e6f1845f149a3af451e87f114aa3b0e3258dfe9d830e4c5f24de388be293475e8a3d1bc636ac52a4ebf89c23a0e00c8e778036382619e87929bc7192c6f08e0e88bf203475f845f1d06295222fcebd147a192c3e78ebf1cee290422f8de1190e291434687d3132a25d44a18dd1014e029404280871c12378c3c34dd18de237426f0c0a7014a378275fc7f51d7b017c03186409d77051c5104e8d814e02943838e8d0f013ae612686d69cef017c0318e770c813ade6048c4a9d6b1ccc3ea4eb38dc21b5a756cd2318953a964ba890f0ba139de51e8ea51d5a293473b8e090dda1fc45128a550c960ea46ec4eb18afe3522641cc830ba139de75280a7014a39da757c3a90f3d3ab67528ead149137466e886c89d5b021403089a7010e018c38c86ff0dfa144c00d848909220aac5a98eab86661e4a754cb4b055534163cb8d050b453a9e19b87929d4b1ccc51e8a490e7e29547518e9f14993a8e39180a7014a1fd4750c6eb0f0d3a7e3258e0e9d3b162c2f54bf3844e1b8c35b4907920e2fcc1a44e9b8992329274cc985052622bc1e34e9782160e446da84391baa0df22cec0170036167274ac3ef0f913a4e37186b29d230ddc3664e8f86fa2e141bd483190620202742cd4f0f2d371e5f087969b2b1b7c35948eb92fa23ac27e445f947a203405180a100be018c31e86411b2a117c6e38145070a3a3c7428a549d1f17ec52685f71472191c6ec4de18e66378273fc73318ed371e73f8a4d0bea28e42bf86471b8d37866f087829c0f381c746c73d1491) (ReplayFast.packedGroup 6 0x2d2279bc7070dfd32de3938cb69e5b032c3c94f27810220b444548d792fa235a792cacb0e9e2b324a1c97512861b22790c32908860f22786c58d0c5e1f2c69c8f058c460b740c58b9500e131ae31786850c8e2a4222ac1c1038a2eaa229c455011e114a485c39103ae36d42358c6b12153b8e26487971b76176275fc987124e3ba43dc4ddf889619943eb4dad9dc6250a6d5c4df0aa615843c04d5586060ab26a1c6390c6e01c26a0c06d00de10825efc79917be1b2a647c36906ca065407f4c7587ee2aaa5d2cba5185700bc35b45318a6215ca44fc68d1a851d8e44f87630112022c4f88c2b1b5a363c3898a1098571d8c3f987e70e7e2842607c38f171f0ca4587c42d06f524e63788d9c8ec735546d587f3181e35543f98dab0ec61d3417d8f270de21d8c17d874d0fe636ac6aa8f271e1a1e0c38987071272227c6158b0f1e2a2e3c4e78a9515ca2aec638841f1a6e2b2c25285791a812e3e3f98dab1aaa2e3c3b1874d05f63c9c78687830e262aac3f98dab1aaa30ac44f893908561d8c3a682fb1e4e2c3c78687830e263c541948c75047e274c54b8ae718e20e3c20f837b1a6e228c56689850af2258e4b1878e98eb1c4c5404b838bea3cb258ec4e70d052c3e3758f0d0f061c4c57847639b56355461587f3012a19d40e087e51a021d8c587859509c217c42fc8b83163a1bac5784b1d8fe6227c58e8d551b56025433a8d010f560edc6478ebe963b1bc43d583b113662a4c58e87231853086c35a4b839aaa36ac04a86750fe6340444f8b830de21eac1d88a96970735546d580950cea34046158f1503821fcc587859509c217c42fc87e50e662eac5c7842b18522a845658a5f14ee0e9c194823f170530a66d587f3185624e46aa80950cea1f946808c2904ae3c543c885750ec6377c3af8d8f033218f4034806f163a0abc63a82009bbf1fcc3d583b71bbe3afe6c78787083a0c726efcf150f8a1ca431e819706d631d61018f3317f130a63f98d8d0f961d7c3d583b7083e274c6384b0f8fe619d43f2873303822eac6808dab1aaa2e3c215893918563afc2f685f30bf212fc6638793063e30a46c7835706a222843d586f115e23c5463a8a81071e2c3a63acacb15ca2aec5338a7f0af212940228bf18b462fc42794c298e661c1c391875f0f560e141d88af11e2a2a045878acb1576299c25280450d4231d42794b0f847e377c36349399aaa36ac3f985c70cd6164c3f487e51a0230a43a68095037a0704312862b0be618cc782489f985635543f98dab0b8e0cfc44f866b0b261fa43f28c29171e1d3404a81c11d7d227e19f8c2b0fe62c3c49c8f21002600544d08a090dd61c8c3d587a90f8e363c2fa81991a0e227c20c863d114214bc115827b0f0d3c866aa8dab0fe6303c6158b0f127235546d58b8f113e363c647c72315e130ae6aa8dab0fe61d147628c870dca1f9c33a85e10db62d7e01f8c8e961f35546d587f30e261cfc6c787e71e4a0f4c5c78701002a344a49ccd550fe636ac78a89390bea1ea47968b0f0de20fbc79a832118562d7a49ccd550fe636ac49c87071b1e3c8444f49399aaa1fcc6d589391e433c8479ac74d1e6311343f34f2194222d7a49ccd550fe636ac587889f1e4217e43e58d8f0de214dc3d58573070a3cc449c4d558ce62e3249cca111e2a0cfc04a819d0cea1fa43f281c10e663afc2ba893906422a845598a3313f626f45658a5f07e235543c749399e2a24e4799c4a5157924e6350893912be24142d185ab0af203745314f3186321d343c24f21961e17d444f8d8f0e261c1c79087451d8a1b942f086d49e5f00fc18282529e430c847904b0f8fe6227c6c787230e261c1c6d58c870f521bc43af87e50cd63cb41908b0f1e433c547904f2d8b1634dc795c02b005e1702790ca811e42083c351893912be24141f88f2395422a7c5528b6b8af22daa587caa707e20c8c791489f9e4a1d343a5873f1b561fcc2e3889f161e19ac2c986330fd230a404a81bd038218ac2f98f05891a1452587c89f03321fcc6d58f250e961d3439f8b0f00de284404a86750fd207045d5863c985700f402089f9185627b2587c89f03320cfc21048a18dd61aea44fc7f31b563c941908d8d05ba1c8c394875f0f561ea41c285f9113e19ac2c987e90c4a06f40c58b0e913f1e543d98f050e7e227c578874507de12944508ae514ce15e406e89070b453ca63e3878703323c1e16a84208ec71d8c7834f259b561fcc3f287e70ce619d4792845105f63c9e3bf87850e5215ca792c7f31b561f9c3f286730cea1b9437586f11e1a3c92615c39b1bce30ac4fe4f2587de114417d87830e0e1f143898f091e320c84791caf11e433c5454083891e1e2b2c78fcde715753c662c585f50b7d3c363b88f078ae614bc3e34dab8fe636aa5afc095171e19d43f448a18fe236343af87ab070a1d9438387450e7e3c541f7889f094a379c3508933127226444af889b06920d1c06e820313d226ac52b804d051608d4450489f9b1a1ca41f7874d0e961cfc4dd89f914ba31c406e818b06922d7c44f8ab7119215e448485a49e0b1d143a5874d1e0a3c1c7868d8d1e123c643af87a90bea3c7639f8ada9e1f083c7878cf69e33285456e80950b163c642e14f1b942a025278cc0890cea331c3f48f17838217ca786c73f15993afe75f85f29aab259c4b0895f1322)))) (q (q (ReplayFast.packedGroup 6 0xb401583688cef19ec04886769f9b0234044867e9f971d9c3b786fc9f93070c0914fc7866a1e4a7e2c36706da0cd4116404f8142013a7e1c38f0722295a7e0c00b001a0cf27dfc10b14c53ef600d81ff0a261c127ddcfb90c8216ea7dcc5c1032e16ea7dbc3370b221e4a4fec087010619e2406c80d0c5a27f276ac2cb0dfd27e600b833713f132a665487b6943b01b40b94a19805a00ac1b64a15808200fc36e4a11922e1b2c2e6c5cd06fd283637f8a098d7226760fb899c940b1bfc35a81ff133928061078bb893fb184c31889a100e127e607989f586d20d9c16c822c93e3163428885090c2612dc2dd49ed86460e6c4f4c20f068d2796216838f08d1278e2c684b113b7144424949a18dfa0b44382499d859a08aa4c8c329085a0e3c11f837b130b31b4234497f841a2eba4bec5951da900764e1801c92eb26fc4ba496d93b625b24b5c9d712d525a64ef896892cf274c4b34965937625924b1c9b312c525864d5896092b3273c4ac494d93962532498c9af126124be4db892e9257271c4954095934e0252490c9a7124124764d2891c807700a401d4031933e00c245dc01f1175013e014804e809b00a4026404981320122023c099008d012e04c804a809300cc02440478066011a025c033009502564d08094802b005404a401380260252008c01101290076500801c92eb27f400e496d943200724b5ca15003925a650e801c92cf284400e496593f200724b1c9f1003925864f4801c92b3283400e494d94120072498c9ed003924be4fa801c9257281400e492193ca007248ec9e30039022e045801c8113022400e40418082007201fc03f003900ee01d801c806300c400e48bb933a0072046c08d003900f601e801c80bb22ec02e400991760022040c9210101201e4908806909f2484427484592422112413c959104d20264ac88089007256440148f192b223c246dc95911b522464ac8890903f256440f480192da2002435c96d10d5212e4b6884a908325b4420481d92da207234bc97f0d2d20d64bf8834923325fc4a648ed92fe23b2441c97f110521a64bf8868907f25fc41f488192fa2202436c97d10d9211e4be8846919725d446541f392ea07ca05cc9750171245e4c28962890b26142424913930a2462457c985115d21964c888649193264448b482b919220aa45ac8c91169216e464885a906724ac41948fd9256247247dc92b12251e3e4b5878e919b25a43c748cb92ca1e3a432c9610f1d20ee4b3878e8d2f24bc34b483992621a5a2c4c8fd0b1120d647d8588890b232c2424833919a12120f9c86503e502e641c80b8905720ec05c4081906a0202413c83301010176415805c904b209402e4809904e0172004c8090011201e40380089007200c0044801900200225d4c38b1751338e3468ce29a0700546814b85806a2e12595c037165536ae0208daa9e5b03247964ed5802a3b52735c59b1cd51fe601287f897bf1a345ef4bbf814a2efa629c33318a5336e1c68cda974701045d14113806a044a189c09d0625038e01180e281cb008c0724213804a084a10ac0250429092601b824889a300e426844d580721352269c03909a512ae01384aa8953009c254404980420122023c021008d039e01180e68adf027c2b7404b8042012a070c02301c114c60538530996b1b7c65a4cc78082331a683c02f1a0d33fe0178cfe9a4b00f469244df8082137a271c04109c5139602084e489c3010427044b9805e12e2027c03b009d15ce053857281fb00ac07e40ff805603fa080c02b02010c76052831c83bb028c0ee41df8146077a026c03b00992e6e0208b9a823b00f408e4121807a048208fc03d023d095e01f825684a700fc1294123807a048a25ac02f096908ce016823283b7028c0ed4255807e095212cc03f04b112ee01784ba896f00bc25b44bd805e12f2118c02d046108b6016822c845f00b4117422b805a08aa7acc02b1eb13c2e2938f0a884b00bc2124d6587020df411a878d1aca1b6a3fcc68d0d261a5400482150ff225f44334fb583ae0e742354fb38332190c7d8c06f08513ebe3258be49f5b143c311497392e625d47d5c995193d3ea628787029f4f137436e4fa58e261f227d1c50f0df93e862b185550f093e7e3bf85570f0d317662e8acc9f3b143c3a886fc9f37143c2b24f998b2617aa7cbc38b16d93996732879a9f2b30146c44f938df218a244cc97511313e4611286b49f1f1c6c37e85270d653e360df83e69f171c5438b80709f132cd43e44f8785420f927c2c4dd0ac920b641680809f070b441564f8189923cea7bfc5330d713df620787b89ef70bd4179837a9ef3112c7bbc6570fad3dd606c840f069120a602e892110513dce32d8f718afe17427b7c7890d413db6190810b07160dfc6ea85d89ed730d44864f6982060dfa7b3c6ef0f5d3d963468ac88ffb1ff400448d392da234a7b1c2e705ca0dea7b0c2a707c93d7e06783489ebb1e346da4f5b91ee23464bf88d09eb302f40c481009eaf07f40fd83e49eab0ab41f24f5398ca1eda4c1c98513061eda7a8c74f0fd93d3e39987ec9c1f19447074f4d848a1a543644f4b85420fa27a4c2a907c93d1e19983e49e8b19ac3f64f4390a204ca7a0c16f038d3cee79d86c69e7f1bbc3d5495f8a1a124a4a2c95f0e6625143664f3d8afe2b1a79dc7890bad3ce61f683e50316) (ReplayFast.packedGroup 6 0x40843f248598aee216480f48cfa02a2b2457a89c9140e2a4c56b8ae316960c8c2bb88cf17de244c48b85a50b46181c24180d70a3623ac2e88cc912461a0c29e9050801312ac00488d491d7168c28d85a501ae120c50389c90a8a4142467c5770646243449285d10d0614fc82d8865119a23fc47e85a30c0e11d4273851f095623ac467505b8d0614fc50389c90902408c47f88c90c12181c0ab851920a3414434a9030a0a32bbc3a78af0a047120429f85a50b46035c273851f20b5405680a8a77158e2b145468ad10afe0c8c5a5904b1e4b1a347925015a02a2b7c56a8a8f169615e4191903f11fe21943469022a02b10ac2bb9015138a280c51d8a7b15222bac1078323206b2d2c82888650f1e23fc44a85a3093e0e2481a823711560dea828c68d15ca1d3c57350158aee405454d8b4b0e6641748288329122d41464f789b10aee243449289410ba2175434186850a7e414447f8c0111921824303815708fa146482f88cca0bb1a3454a874f152d41464f789b10b4a168c05581270302129424f80e1107a235c3fd8f4d09a540562bb87950646407c5428b4b204223346009014a0431a3453f874f150140562bb90509e474014791905d20421f5c4ca89931dde33ac634906520da41bc2bf85d10baa418453b9015159d41864898bbd0b4a181c2d180ab08fa146c2529060a0df2b7480a8a78a0db2bcc80a8a7ca0c300e4830506b8646245a832ca7b15d2405680a879a9e474014791505da00a41745698ac914ee3164546505da00a417456b8ae115aa1f5c2bc9041a082264a82ec57720ba2bb457189c5140628ec53d8a910fae083c4c98389206d41762bb90651392281c5498af706461f5c4ca899313323bbc67588cb122624a42d18d9b0ba2120430386830a36139c06b905ca0cb15dc8328a9d136227bc3eb899513263bbc67589130b46366c2e885d50c0e1294253849f01564182832c79520ca1f5c80f8a86a0cb0c8c2bb903b932a264c7778ceb1196244c5de85d10c0e1514822501da03a1fa4802903b1e472ac45538aa320ca2fbc79150698ba2175482381a7122e0564192906790022182832caa1154a15e451589f3121a24944c985d10baa1a0c34287d70fa614fc0d082f5104e218c831860912363bbc7915063834202cc0bd8158a077401481d8a9d151a2a4c4d889ef144e2a44547857920722fbc48985a30c12181c25284a7093e05540ab90610ba223ec4cc87d70fa611141e18549164e245c34887fca0c31514823891720bf0cbc81850478d1a1a44823503ba00a40ec5698ac918b229da82bc545208e13f4251851d0d5140ee1919005207627245038af715ae2b8c2bf903917de244c48b85a31b36181c23d80d70a3641642e8905720bb151482dc4ab119e235c3fd869509a5416647d89991fa5415e2e884e720ab1a0c491905397c63f4a821c84b106140ee802903b0af2410c543903917de41462d184a514e9413e7e99049922e264a821d0050f2a407c821503586460d2c81a8efea03f15e4824890d124a17442ea868306de0e2404f853f0072083c2bc904f0d1e1a4482288ff1212232460886090c0e3bfc0a981570a32407a822c6910d1e1a3401c85a31b36129406b9044a09f15e4826c32320971e3c60889eca09331e44f6504780721514822c4d300122372821c57915c240e4820cbef207f168c81ec4a5156940ee8028aed14f62b541c48577041e28ec50189c5206e40e64c98fd2a06f0c8c5f78c79122e0d2c77f868f0d2240d606f80d707f21fec4109033894e168a818c4fd11df2004477502f8d1a245a42cc3230746083c3cd88591a0a25c44b78979094e127c5f78c79122e33244948d9b068e1a442e8868301be035c1fc8039013e2cfa816c9170d1a2b6280ec7e9203940ae3238aa2a0532a443238a8ea04f2b1c3238ac4a04b1a34323902395b61d3c56c501da00a408480e8a8315e62ab462c8a98a03b40848029023154227cc5158a89154a2a8c2bc87971d3e25c44b7897917de244c6648be31252366c30486070baa1f5c34180df01ae4072811d021200a403a810d00516122bdc4ee8a1b14a62a1c5588ae115a62bb454e820f0afe1e5c1d1832312e234145f78c791226245c253849f0b4a0d1c3048691015a05f480fc3f9167d31662198c5913d940760d381590a7a0bd480dc85f164d40664f589ad14461f5c22384450f2e405e4b8897917de244c48b89290b4a1824303868f0d221a0c056853d165140561d18a8d152215e43cb8e9f12e225bc4bc8bef122633245f189290c121f5c0aa8445151a27bc5138a91151e15e42e885a50d0a18242ea854d030202b40939013964e20fc07050118afe1752807cfd3201b2654634900b8f3640261cb838d14e127b61f889eca00b4014803c64b0ca22b52802cae10c8e2bb2801c32906f5400614d87009fff170424385ee9ffb19cc33a80149ff710b47fcc3f708d13fde1548f389feb2aac21683c89fe717540858a689fe3042c2ec4fef87320e5c52b4fed837e05d27f5ccb700e23fa625986b89fcf0c0c18382009fcb094436e4fe385523e2c37f4fe19f161bf27efc0930ab63f7638289a105553f6e03480650c823c0a7ecc041007a17ba090c1c302413f5e7e98aaa9fab06fc0b94c2b805a30aa7e9c4430fad3f4622183c69c8f2bdc5438e4715fd3f3e047867e8cf7)) (q (ReplayFast.packedGroup 6 0x3c964ef8a551e4a2c2a858c3f1069142be2b38782a15717dc2dd5021a04242ac54d90ad950a416c58350aba15626cc5148807152d42ae7e9899518d234b44eb8a4d100e2c02854c56d0d05429e10186baa14b1adc35990a385b608aa850cd1f0ae5427e1fc909d84160d1a810cd1308f93c964038b049d3f2b9c403c719100e350c3e34d138bea216637587a8900f1cbc3e482d9059e1ae437f870309621574689447da00a11f434c880710b22b4454d8a1713b22b7c58583231fa623ae2bb899513323bbc6758f251195216634c900510b223ac58489dd14362a1c5708ad320422a72475c859200a23ac56e8a7920b62a3a475d00510b223ac54c8a911d3e426e54b8733212d23ae4758ae90f2e25bc5f187d321331ccc84b8ae691d70c8c34c8fd30afe26544cc8eef19d631a446589290ba217543cb803906de23ac56750978e321bf43e387c9172a416242cc8590dd6424c582485990b21bac8498ada90b31bac8498a97212621645735095892a080c35b4859a126401442c90871501424e38c87c70f921acc2999059833218f242cd00520b215fc3ca86990ba2175425f836f10b220e436c83072123094c847c01b03ea2e9242cc03906462b2c42c8fd2a11b2f043e94859932a266477788cb125223aa403c47d200a201c42c8aeb15be2c2c2bf86eb1fa626546758db50f5217ec536508b902a266a843cfd308860e2411f908690b3216452a89df0dd62c1438c86b50f8e1f2416c8d42a10715ac5a34859a00a21645489083151d421e6f69002a10715fc2198c9f132a266467589290ba2420c843508986520e3c1bd50878f5217ec842cb6514b1420e3708a9509922a2a807c6eb0d6921661919005201e216453c500f8646167c8078a7b08660e6c1f88c9f210326544c9899b113222bc40a907f86920f247da846b02f602b40cf907d82b6038c83dc84110c141e6221837ca01f0c8c2cf857f201e26b44f5843307e2327c4ca89931336226467588cb115e20542e883c707923ed424081f102a6055c3fd883d01c641de1c38348a01f15fc191859f08660e6c1f88c9f132a264c4cd889919d6232c45788151dfe0d242e885d507923ed40128205015600e4240815320bd25ce2b084de90731b8436a480788fa201c54e8a9912e62a3a403c699200a0c8c8078b0913ba286c5438ae115da0e8c2bf879b12e225bc63c8917199217442ea848107e2354c1a482050156201c41c84c91585403e8029077201e2a0a83bd0051fa62654634907720e62ba283bc99b102a40e44578c790646167c219839b07e23ed41a483c9078e3bfc234815302ae07941059069861e2f4e0718bd3107941962c784b10925416e1d190538f36414c4b74c6b8aa615ca23ed00508fa29f45498af711df0c8c42ccfd3132a266c44c88a5102a10cc1cd83f11afe3bfa23ec677077e216480288ef08fa2a6c82d8a8488fb4014832900520d22a744d889ef144e2a64548857f18d61e5c74f897112de244c48b8cc917c60cbc19885d10baa1f5c2a681ad088a0f0c418860f08fa200283ac447088a2d1a839c3a30f3541a68029069161241c6543906f93da41b64438d2ca0d331645418973a0121e6c219897291df4014477906595c229e462c8a8ea0c3049c34248ef91de2bb453d8c591521417e07188031085417637287aa91df15fc4778a9d153631ac2198c9f209f2654825c329119531ae51389ef145226c44d9857f0d1e1a4454b8433193e264c4cc8913125240946358d430c0e1a0c30481d5056a146480ec157167d23be2bf832311de2a1c82789eb135a0c8c2cf868f0d2210cc1f88c9f132a264c4cd8899115e20541e48fb502a6055c52b87fb0bf620f43d680e3070a0d22477c3230afe1e54107842d203a2c2c64f899511de232a80ec3230afe412c107857f0f2a407431c890f11de1f5c4ef8b051a8627b459a88950f92232416790578c0e13e438148ef8d221a3c346857f132a264c49b8ceb122617442ea86090c0e00e41b7815711de415a82dcc591615407680e8b05204b1c4c3e3501d841e327c4ca88990f960fbc1c48efea02b21044124f23813e026c3444859a03a10ac7918859154226d44f98a73154e2a245528aa3155e15e43239015155a0e8c3cd8d0512e225bc252849f17de33242d280df01ae244c30490690c0d40565a5901515422a942bc902520a30c8448b5025969640545528aa30c8e2a842bc890d124a17442ea86830d0a0c8429f8aa1154a15e443288cd11fe23f42d186090c0e129c24f906311e3218c47884fca02b1a34554874f1555216642c9027206a4094814901515aa15dc80f50158af2191c56e8a79138228dc4ff9014a06b2b5c3238ae2a04b40a4191903515be2b545a58579204a219447f903ea06b0c8c21585770c8e27145018a3b14f62bac1079034919f28f400a8011002624aa42cc8cf10b22b2457989c914fa281c5498ad720430e8c19185770f3625c44b7897917de245c6648f2592521744475d0230d05216642c8a77158e2b145468acf0afe0c8c1d1879b12e2245c79287e490b3216456e8a79138228dc4ff8ad5151e0e8c107857911d521662bb885915322a443cb897112de2fbc66485d120c2175242cc57710b2407e4e28a03147629ec5749015841e0e8c475c79b206e25c242cc3230aee216454188eb10ca25bc69648eb90b2) (q (ReplayFast.packedGroup 6 0x368e3028c5c98d72a0c806862f0b1a3c0c5128f050c8a3f4a23ec1550c0a11f45688a85161631ac322865115be40845d581031b461bac57a4da387120c8c6d14c6b950a0e247e98c5d933620544c988af132a2264191843307e241fa23ec3bf08fa29541e18ad288fb0c8c302847d146a26fc53b8a3313f6405c32286570caa194456285931e0a18cc408901f18ba2b24397843307e2420463587d5118222fc44c88af06920f241e380ad213705f4417c2ef105d42061f88323132a264c4cd8899115e205483ec349079211a47da846b015a05ec18780e3108220c280fc38507421eb42fc8a5e98bb28d44df90170c8a194456285931e0a204431a863318ba23044ca901f18d71f241f782d508663ed43ea8a5f0e6617e43c18c6b0bd53c163e587c71e0a189262ec20f137e28d444c8eff07de317280fcb351599405e191860508660fc41cd90810fad3c46056907c88fb0efc23e83c38c5e1f2c3e382dd0b1a3c0c78683c30e321cb40388b958316065431485c3138f156c785447d8c5e1f2c3e382dd077e017c21043c38c5e1f2c3e382dd0b1a3c0c78683c3032a01c45ca8629017a3f521e1c2dd0b1a18bc78185c30a6a12dc03884891e2105564e3847d153a2a344d889ef144e2a6c548901f15320554549900b1522192c4b78be3213505562bc864b0f2e25c44b7891317c618243eb8155088a0f0c80b501f951a2a442bc901f152642c4548864b2137426c3e950b1932a3bbc2d184950dd61c8c359501f8652407a84cc4a51515407e32589ef13623f4c80cc579132a264c4cc8eef1196244c49485a30d1e1a4430486070d06129c0ab853d2061211645a899a88fb271c23e884513ba286c5298a8716162b4c576857920322c241d1879b12e22fbc63c85a3203e2bdc84c8eff07de2f145825099892a080c35c90378e322c1280fc20f206d40665698579150e0c8c80c8af7219229bc1d080dd1a96242460890b0a0330c8c107909314de17e43d489ed112a219434688598dca2bfa422c323138e11f480c88450746216432586570caa2b1c4e28a0314762bac80f8ae30f3625c44b78bef18f22f8c84c8831218e245c2d185a508f6035c40081e91aa5432e1d1909f8646427a863cac7140627142bd857d100208146a9501f87461e6c4b88c7918e61e54191820f203e42de1a5905b8f1216843524859a0b64062422c84515a22bac583864b1fa6192c2bc89951dde352c53685f918b2216457a4845864621147e9864b0cae195456389c5140628ec57490b715c64264593882d2192298c1d080dd218e424c6a5820b120a242468c8c1106920fec4108ab7008a12842b684f6a18f195c325857b0afa431a864c5f910b1431e50189c50ffa081442f8a3b06460e8406e834b112a22744568c0118de2adc2d58b4f0942074c411815b07f23c8284cc44521321f5285bc64b1476280c4e286550cae0c8c10790b72126298c2fc87ad070a2cc422189ed07e2225459b88ad10ca0df47bd83c90d1e1a4459380b30ff942de3258645064615d48638a630bf21eb485b85ec984f309c4f650c7841e0e8406e834b113a3004862c5ab212f129455b4903894a240a849c3a117ef03745fb8d4a908b264c48983bf108a2b3c57485790c96181c27c8c5915e62c0484b87190f921f1c3818199059e0c0c31e82ab0a6607dc35c4845932a21143258ac721262b8c3758a3b1406271444c8eef06461ea43d585f9070a298c55b80dd06960d24102820b07f6352c2d590c109422082849c995113227b2422c84518b22b8c8498ae6a1871b8435b50c18af615f43fd484598b2266c40a8993122622bc4ca8899064610cc1f8839b1f6a0f2477f8349078e11a45e5815302ae0814105830f052a2224442884501c615e430388cb090620045038a0f21271bac849501986462a1453b8a7b0c964304541900d0fa61ccc80c8a7d212e2a0280cc64b0af24062860ca7b14ee15e432589eb135a0c8c2e3843307e21f5c4ca89931336229446588af122620541e483c70c0e3ed40ab815503e2120c52b87fd0bf221243d68113070a0df285fc645147b040c5d549c788fa28f44e38a711522192c21987d7132a229485f8be5153142fe2fa87ad070a42e6801823f190e2a52838c58710012f9621983a917c9271e51e89c708fa41c485c83a320de2b8c85ec64b20a542ee387805d12a542e685c8ae315e6192c2fa8fd30f5a26544cd83851132229440a843307e211a477f825d200542e662c83230c8a192c57485f50f5a2eac85bc3850206368e2198da313d941c61918a3d138e167c23e8a7d14f6192c21983f10fae26544c9899b1132229463488af102a0f241e38fb502a6055c52b85f720e2402c541507187e20c8c3d6838508d23bfc1a482bf1ec608245e950218bea1ea2792ca4314162d1a74fc20f1c2528f64e3847d15ee2a1c5768a9d064628f432289ed073622546088b3712f61e6458485f51756040c3d683851ae92e0e0eb8132947b2a741918b0b150e295450d89dd15ee0efc51e8b090bea27b41f8889b112a22745b78b7f1252321c57f8ac30bea1eb41c2820f0d1a3c3c43286a50e0e148c5c185870b0a1f1c0cc8421056a2c7438786cb129608e43fd4e1398e631e43528e13069528f68388af6938f4084792864b138e28f474f8aeaa16b161448b50b3847a08e45945021a042) (ReplayFast.packedGroup 6 0x39e44b88c790696110c883511b83f60aaa874ca8507122a14191860522362c1c219912313da2bd48648adf193e26544c9899b115e205486c90e8a247225463c8be3193e2b7c890c5930bf2447e451899306fa1f5c610c1031841446e5278a170f3625c463c843310b3441c6a9407f88fa01fc0aa481d903a08e4024826880ff01fc543839b064610b442c8a6f222b0fc48724859885a2a1c88a8b0914a6286c4ee860507e22164570911b1dfe080c88f89ed15ed447e375911da06e1ad288dc3f10646225444e8c79166e22b460088bf06fa0dec1e490d908d611a4087823702f60c447e8815a90b30c8c86485f90f522bdc4f68895166e0dec11f8858a23315dc5705117920e366a88aca5314362774191860507461e6c4b8897b17de31e4457881521a2427c1f88d530692081406b8fd1085a4364889c15b07913f4643088631002126c404407f80fe3f4488990091505444e1cd8fd0a22331cc5f7910ca21f026404e826ca21b12942d187891761442e17482f304c943c63cd897117de43c2883c79b12de2f8c3eb86550cae1f544b88c7921a222bc5f78205004a0c8c80d91070af6168c884c47b122d441e401880110c620c40ad82ef079d44164168821094e16aa878c82d1062208424d8801203715f406b8d46893715ec24d85a29fa30c8c21983f121ca181403f8fd120361f5487886510caa195c8838eff182225ec88251078c0a01fc7e890f10cae1954328843320361f5419183f121ca35fc882c79b21ff0c8c5098a4b21fe225459b88ad06fa440e82180b3079143fe19190d10692035c87f4d7f92de25ec59b88151afd43fe5098a4b208643fc451504386fa3dec8218112a1ff22bc1e4882f078d43e62d190f3892a1ae2878c60520363f4a876cc7d0d05406e4ca8899213e4344191899b102a264c457843307e2436423483c9078e3bfc1a4830f20353f461918605144627ac541843307e23f443cd87d50fae25c432b865518f222bc868834907920f1c06b882e80ff01fc1c490ec9b5f36bc0a250ed80fe43b487f8323077e43cc88186450ca21f4487890f921de22c446091050f960fbc77f83c9113a054460086250aea164c81f5105a1de1c1c191863507e23ed47878c71138626ac4e785f9190d43c61df90f30e660c8c3e487c707de350431a8eff0842225463c82d5059e22b445f83c902a243ec8828fb521e144163bf87830dca15cc2a8862b0e0215d478a8864a20701fc87f90f9132a3f4a880c4a50d5143fe875820f077e3f4c322865121e643bc88050f380be018448784210f9543be87790f30e321cbc40890fea1e743bc56b85931e0a18d48795101877e1f243e38d410c6a10843e482d50f8e18d448783ef0fa21944322820f0e660efc8818c79117e3ed488051038f920b543e38635121e0fbc107873306460efc1a480dd220343c487dc6eb0efd43c60338ad721c62992875d0eb088e43c2875c60521d543b687690fb166143fe782859315b543f606e8ecea1f7265487cc8991aa143b68768b30a1ef17e44d550ed80fe43b432886550cae10cc4ca889921a2083c30290f7133620541f8846b01362e543918a06a1ef265444c90d1132622bc45283230c0a1f241f783490792035c06e815b10c243d6425811306f943b63e9899b102a43b422390d8a1e72cd457850f19336205486c50ef93961c644e950ed8c0a01fc3e990eb932a264c457899b102a43a644c90d1064610cc1f884691dfe0d241e483c7061e0c4410280d717b101fe86e865114f201fc1c287ad0bf2439e1ce8a5680ff28944d790dd0c8a194453c85931e0a204431a863306460efc03f87330fa20fc48718a5721cb03747da8c85990a0d22871c5930bf217b42f58119022e05cc3158559091a14547ec90e1966a437e14f86fe80ff26bc5128605144627ac86e86570c8a194453c85931e0a204415a843300fe1f5286ec4330fae0e1c7e8c99b102a264c457899511320fc421989eb1446181477f90d91fa201fa86dc5770ba943661f890d7839e11aa7e8c3f906460ae47e850d58216295a03fc995113243444cd8815132622bc191843307e22e5423483c9069201fc056889182b6218c4488312a1a715dc46550d186460fec856c0df0691406e06b81e517b12e564cd8815132622bc4ca8899064610cc1f883c9078e0d2423480ad02b60b8c80d447d82aa11f45ca90ad1615433600a8011007d42b68568129950a2c1c32a865707461e6c4b88c79219625bc59b89771a3222bc19190cd0fa204a41fd90cf869205f41e441298e6631e45428b07074627645278a1721a20d2c1be837b1ef602ac11a823f164e2bf441f88230dba038c56084bf0252433a868c733150a2c1c1d189d9149e285c1bd8f7b046a08fc12f8b2715fa208c36e8ac1097e433e2b684f4a19b2a1458383a31a5f1e6c697896ea1471adc35981f52145431e3888c6aa1631c7435c507d8ada405e02284f698d71b7c35a4b95877e31ac4ef8a55150e2b4c584858d0c5e0e8c3e587c71e0a0fbc16e908115ee1c645ca842098d731ac5678a77074627ec51990170cae19543cd8f0d92e225ec63c88af102a368e191843307e241f2635cc6b073631ac31787cb0f8e0b741f7858d1e060efc6d18fd30c8a3c3469c862300c6021c5268b0d2102170c52087191e154206107907f970e3bfa80fc20f0d51))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc6898b2710461c245498a970dd628143c94d138e661cdc54a8a970dca344a864c97120c330d46254d138dfa1df46729142900b44342528709040e35c42d144fb80fe20148aa8a8707122a1c1fe8e1b130222b4191842d15da0f240a9815721da2b4c4c589291192261c63488a511323bfc84f83491402081457b879b1612344c27d906106f913ee5298a1b13ba29bc07190c9107a210c57087fb101215fc27d86069a27344c8025155900a01fc8ae8389100a01fc8aa915d94f6110c8b24ea5932a13247525155900a01fc221916522aa1e6c574917922ca28ec50190cf14022b8c8be8a6322ba457a8bed1651c3626045f18c9f21922b528bdc58b0b814596325915e90f7261c4c08c6917c61e6c43d87d6a18714643414805a2ca2a1c1c4880522ca2b4c2c68a870c0a01fc21690c322f330444c68e1aa2c7069c059815aa187455c58490cf14a6277419183fd1dfe427c1a48a01040a2bdc70d89871302229447188ad07920f1c8bc90c322c545e605680e3107a21741be81a702b5430e067820315a645e44728ac3008a15b4861849509ed430e27a84c921862bfa8bcc5c1092a41f45614ef789923bda8bbc56b098a13d28bac1b10c9e2c9a176c2ed052945be44c88b0a2db2e1c1a45165900a181403f844322ca29dc8b6838522de1f5c4ca8c690f2e2a0c87391738bf61eb28b8c013126145be1c2865114f240246178a82a2db457c86789eb14460c8c1fe86570caa386c4c38981113222b45f1834907920f1c3ea80ad105d45961c49164a2d7004c4b55165a19e45928b1c82922c545a64519167915e0f22867c32307fa433a8b2c60506460ff48b28e1aa2c744d44449162a2cb261c4c08899115a2f8c77f909f06920f241e387d50fae081405682ef0cae2f628b1c07b052945863cd8a12a2430e2419183fd2242433e7be89871302226445690cea24344848afc7d722a6264a890c9fb1466181419186511c3645745628c352242297a8aec6550cae0c8c1fe8e1b130e260444c88ad17c60d241e483c70faa456e068882ea02b405407151598746455e3cd915592e2454e61a8e1aa2a3262c4948684a29f079415c8294a29b02ac2c185d4a297000c07151498ad61a228a3c56b164d45162fa85fb14c120de0118021106e04c28a1c5090ae5450627b8a2ea27f22746378130a27b3bfc84f913b840a2cfa89cc5830166175289bc4b10b7544d6191909f06922024056913390c6056a865cb872195201603f8805150e43b61c490eca263068c34250ed9c36261c63488991dde294c50d89dd06460ff43cd8eff21a2427c1a48a011612081406b80dd15ee29bc8648ae10aee369c465847b0ff62084871c4a11585201603f8443100942e619189871302226446588ad07920f1c0f8829500ae082c0ad80d7069942be42e88209e530c8c4c38981113222b479483c8900b386c4c08be30fae195432b87d507fa0c8c45683c705de0f244c388991dde18146628b57100a288c4f58827164e218c0ad80df069a16940f29092900b0e24402508581be0d32402c7d70cae1f5417788990c0a3bfc84f8f29040a2012794c32321a20d2406b815a96af15f45ab4e758d1a379a62bc66318ad302e2a685d0969f198c6768cb282ab1954876407f877e055403f8a9d14522a6c5a783c315192d3e54d8a71169e2a642198f2915260e3c60587d7132a26644528929215e2a3c73a9084a15f302c3eb8995133620544cc892919d615dc2e88eef126e289c4f789b1215e083485c87c907de11ac23486831b4e073c0ea830f0a7e129c5a350b98e262a5a857d10d151539d62fc90b8981728a44d986450ca22a3c2c98f050c6a204473a8a5903ae438c45e90af1815438e51489b308d60fbc63887c8a15f1ccc87187c907de0b5423588c5125242bc34550e38e422a5a73aca291366164c78288110c6a18cc1df85f921c617b439983291662040c73a50fb81b604d2794c3bf071e28a44d9911121f61f5c4cc89290e461bac79485670d0543ee51489b3222235041f786450ca22a3c2c98f0510221f1416a913114b2075c23588bd17c61f5439990faa26344442c98f0510220b643e286350bf2438c3d485eb0ac21b8466386b8a2231f2c3e4872f10212d3e54d8a2713de26c453883bf08662d3c3cb897112de2fbc59b8be30faa1f5c2a7865720124444103820d225e0bcc801512f905a2c9c8498d470b46129c24f8821225b03543fe5111a2222a2a895c4a509e5441e25290931a0943be3468bb0a1d302ac1be4b4f945226cc804879b12de2f8c3ea87d7193e1ccc32290ef0f921f1c6a08811059e0b543c185730aa21c0454b447d8d221a3c3fe43f98ca2436a03fc15508fa01fc5428b0b21d229b48838b0701ba0e844ec8a4f142e0c8c1fc8349112a22744568be318022d3c1028fd30cae19548948b27088a0f1c17787d4a253352c849c57b0afa1ff25a7c0dd06460e843029107160e0fe41a4889d18de22545f188ad149e285c22183c9078e1f5c3ea81ab05de1954593885f21262d3c56050938356074c0ad857d2125449e44e8c0111362dbc88643f987f2083c57a86eb0406335c58143f987420374191834b113a300444a8be3166e0fe41fd89d9149e285c22187d70faa195c32a837d06f63dec0828237224b20b4418880109362082883c0dd0742293c50b83230c0a) (ReplayFast.packedGroup 6 0x17e42f68103070e447c1be8c79115e22ac868882f13361f525e9c39d222926b61f8843313d626b419187d7132622bc48983c70526437453d85790c0e13e454087030e32406453e4b95825223bc54283bf172a1914325865114f629e42c6862f0bea2eac31285bf0376030c27d80f702e52e562cf88ef08661f5c4ca89931336226440a91ad172a29ec19183f1086622bc1e4815702a60f1c1c38df11dfe0d2417581eb05722f4a5cac59f0c0a2c361c38c5c91df04a4191807f161a1fd450b8a4f15a210cc1f8839b222a29b4477864b0cae19543288aeb15be448c2c985f921a22e54598911f115e20ba834c5770ba12c36191859f161a4384575864b08660fc41cd87d7132a264c4cd8899115e205477f8349213e0f1c1e491ad08d208140a9815720d146a61d083fb213e208a8adc64b19e1438603f87f50251368e4cd881523592c36094859f0c0a110c58691a5149e285c2c6859f06461f5c64f8c610c8a195c56f85f51756040c8708a6d07120df488f9123166e22bc45e8da2a1c31f5c32b8c610faa293c50b860506460e841f891ad1e1a230445f8899115e0fec1a4915b078d2c3622186050b3e2c348d287d4961b04a4302859f077e1ccc8d491a50b1a18bc78187d7193e19148a286231a7216fc2dd8527091213ec07b80ed161a05cc03080910112438478551a98c5e18142cf91a51e1a1f5c0a886451a71469e1f78348a337466c311412980fe04a43d987f6a3471c4435948599082038a094c129201a2a0c1c48858a1d71ae4843c99d0e05281606f8d9a90b32814094900d159e2c1c541899312262654777908710b22ba42bc860709f231645808af30e321c0c4ce90f8a10f04a4502900d150643ac567507383420df2502c1290b3e421c32591a7025226546349073025226546348e79210e1944325864511320c8c1df91a32012295c53d8a790bee2812843c12923522a0c58391af210e2bea8d7ca83132a22641f8839b18b23bfc57982031bbb1b7c6ee51ad886646ae1f88fb4a0e741cc54251a99a3a04a28d1d1a30251469e54191a5873631728d1c99518d241ca8d0c1530c11467e489860e825304a47e94d0f846a343a8cec04509e5466e0df86288d2f13e437e44fb831202f407e412989f60c8c1df86450c9604a45418b0715d218bc69c815108863c3434b51998312170a786c32307e23ed41e488af117d1a5e3258ae90b1a194456e864514d60e242fb8a0518f2447a094c4fb0b3e04a434b83a50f3625c4457864b0c8a13ec1918f0d14f618bc69c81510866465a786c697074a1e6c4b886550cae192c27d859f088646645018a3b1e1946664578645064618bc69c8151232f0fc41e45183847e1e6459c9002940b16343178f030b7616fc69c8623019e062405e81730912149c1a4809101060fbc28a8b350f991a5e27d86510caa195c3258323140a460c501869714f5460e3288645064616348cb8a8514da2b7c1d190730bee25bc59b84432305465e322862f1a7205448cb4a05813e026c5028a22a32f40243cd8971115e46161f88f20905f0c8c1a483c9078e035c0d5882e89f713ec7e988598c96280c51d8a7b158e2ba42198858a1ff1c643e64c8b945e12fc27a44fb9fa60c8c32b86550ca213ec51189ad13d62a0c53b90090f36110c598901b12e225bc5f78c79166e410c8018f7b01ba352c593834b03c6424a27dc6550cae18141918c8b074243fc51989fb159e39e427d8443166225c44b78c79115e2cdc1fd837d20063dec0828237164e217c441815b230943fe1d084432229322e32886550cae0c8c6458a3313f62b3c34bc3a308862cc43cd897112de31e459b904306fa400c7bd8003000a02ac05b823f164e0d2c48b820f0d2d322e64586510caa195c302919708860e2459883f121fd465e191907312de2cdc2218859232b00d401b838290b30e8c839897118f221626acc7190d710fee19183fb1ab1464e30185eca22b0c8c88a517f878e432e14986fe9917027c04d8a4b140b1a2c645907289f70e8c865407f80fe13ec54e8a05231e45fa502c07f140a463e8308992a30b0a541e742bd87fe1edc15e83c6a2bb111c2228b26940b13ec03f8a9d230a45745468a05130e22948c78fd2a3231c2c4bf518f8c8a194454785f517561eb4081838520f30ca483c518988664552502cfd3140a2cc28c2c4fb230a265463487971531461627d8a9900fe2a748c291891fa546362908b46a3170f1c1e5833102b5461e1d69186a313195432b8a71075a1e6c4bb8d19189225c461a8a2713de26c43dc87b507fe100422187d5230e2c9c41185210a46405c545518785d20bcc13580451515461652c8a9922ba2a342c68fd30c8a194454785f720120ca4221879b12de2cdc8c1c37d020617b28c0c23f1831457651389b122ba2a44325857922fe26544c98999186a244c49487b50f72182430382c90a3a10041e0805d119623cc24184fd0a7a1a0a8bfcd91152145768ae917d871e29c2502c7b90f6a0ffc2008a04a2bf14942b9515d944e27bc4d88a711d6e2a642218c4b130e260461a8eef114a2f8c64f87d50fae3184547865721da2964194837d20063dec0828237164e20c484988011516125c2d1515587ee450e0eb846aa1db164c2fc8329223d344e5148011002a004c4b14a058ca22a3c2c986550cae1c1c51389ef1362)) (q (ReplayFast.packedGroup 6 0x17e44dd89c3094a15dc2d188ff17c633e44ef924d1f9219c4927c1db028949365a587e9061211440e081b70289492e50c87cb121e204238ec70b08121ef238dc71d0e3601c2924c23f0d260dfc0878800a48f03e41b3524580da01ac398524387de0daa920c5d717a32f443654461847e042c26480451ac6244448a8c4910b622ac135813308c20e0291fc4cd099e2ca291ec41d083e01c25d9c7c90f8e107420f8bb299f71f243e386b5033233ea91dc3c30c5e1f2c3e38419083614d403852398af2352a91bc1690c5148d66d38ad2a467261c918c9370d4148be3278ff0a45b245c451522b821629ba914c18d07d52d765ae88a2a44f10b4558522587ce0b3c1f64f8398be0fac1808f82a447089c35a52218f2602fc19c8040a43f0df48fe84371059487649b889924371a8c90cc78b068d485e2528579239f473c35052158d220c944654b3d84122cf2909c40d0e161eda908c691064a245a905c0392415483e350920d96de26243da520b90464802904cb3710ca0df41bd8693020a041c595520787fa48161a48bf50b49480e0dd811ca403152c8ffc1b1164d47f61be82f106fd47ee2c084c10bad47e60688327069147de203839d113224dc1a7834701b203443c583250d461a94384870b09322cfa627c5bf0b82066462751f58d5a1abc29c51f38026005401e465f8cbe32ca840c3a3210147c639e86d6a3df261c70d51ed805600bc2e251eb8bde157c66351e9896636528a0c09f013245028f3c5790c11479605d80fca27f453c1e3488781ba39e444383488043008c010836f179644fc4d451e38266216c48a4c5d905231728f0c9811192181a45ac8b51319477e60088cc9a8b0e746a251dd8aee29da8edc487096d476624691d78ab2137a8eacde919d647128e9cbf50b4d47462648ab2a39f2dbc41d4c438e5a310a8e6d10f041e28fa8e5c4a109dd472601c80350bad43b640c804897cb017447c426393da2b8a03fc263153a29c45f2807f0866471c325865115222a3c625898d186a20548df8a59071e43b28e3c433231e1f5a8e2c4c923871b1c3c485d0a3831b943d751bf874e46228dec4010f7146ee4938ebf2152208203fcbe50f661fdc03f51b789321ff28d4c3ff0f6d44f64ae873897cb098c03f8a9b0fea2f92786c3a719eb075c2374be584c62a6c54e8a2713de26c45388a9919ea2a34786879712de25e44bd8b3717c624a440a900908662f9463087d5193e195c89e918786520df482191598afa02ac6a3513d8866075c6bf846f07ea0fcc1878b27104644d62b6868aa1c708fc8014f298d2a08e43644cf584c62a648048263153229c467a8f0d0f2e25ec40a897918de25bc5f1897718922a742198be518c21f5464f86450c96195c8d98a8f152218bc3118f2914b217dc867c5bb1fa3122429384b69e53167c51389ef008a075c6bf9187026a04cc1fa8b27015620fc0724f0d84c62a2a67ac263153240241318a9914e21e6c4b888af153a2f94322864b23662a44317862519ea0544714c3ef1e4135fe219914299eb1c8c3e6426382522a1c6bf838904c52806714868693cb45e45004263a2f22a1c8ac8b0904c62b4c70d8987114a0c8c1fe8a87219e29bc4f28645236e3bbc191834901ae43445298a1b13ba168c465847b21c644f24f2c9dd150e2ee41028e1b130e3bbc8688a53213e286c1fe83230692035c7e8898d102a40648de81cf13ca260446489871dde0c3c23091251e5214f42bc860684c746ec543915916120ff41918ac30b3e294c50d89dd04c617ec4728a6f0c8e194c3278f7503ae33d42b68e1b1c521a2a67ad1a9226a2c9c2178f0c84c746cc5dc83fd06460d240678ac3150e170470d8495130e2634471881513ca098c27b868119e946ee5438ac3213e46ea8ded1511c3546ee1fe8a8714a6286c4ee8e1b2032262c4c6856d0ad624a440a90e10d0a27948dcc823039e0c3c5934d7f825201fc58587f51afd46de2ba857715c217e42f681031ae927964f28a86a36b075c0714f7f9efe1ae435a876723632c7c25a51958af2168a6bfc129150e2c241d1832307e21e6c4b88c791aa610b46bf51218982448a870c1d50d0942e6055811296e7080c5b94f118bee16fa586c2e704d523be2c6862f0b7d04a619188ef0f660ff47888a2313d604a470d898713023bbc4568be3088645941e483c70fae327c63087d503560bbc3228a79164e217c53d859302a229dc312862b0a52190c0bc8b5702b504a678888ef0252110c8b28b0d0fae327c3228a791756040c76e4b0d8b3e2c32842cc3511453c4647783fd02520c8c788844322ca448470d89871302263445288ad17c620541e487d718c21f540d59195210a02744f250858646260445683c705de0f244c3889921c202044138b271112218c85c857d2126056c1029084a24345948908ac6a34b12d435c50cf87423512788c8ef07fa0c8c2cf91a50c96195c22191b10712433c70d89871302226445683491e220f228d8d1b11c3546ce2c5858d200946c61d091af931a20548aa51a58b3e110c8b291a50fad3b7e39a84c71dbe32ca891c5810ba1445661a911ea1c3008c012834ca1bb15b427750199c3638a43414c5d92a21c325caccc911bd26b6385882091df04a419188ef150a288c4f5843307e22e5453b89ad0c8a192c32a865114f629e42c98bd314ae) (q (ReplayFast.packedGroup 6 0x43dc3d586cf24b226fc3d48385001e002c00685f912c240ec4b6831f0ec6277c21c90e507de1f243898966a3a7083c2528bb106961e248e950f78d9e49644df800b001a003c81d896d063e43dc93d83ef250b1f2438989d2a1ef1b3c1c2839d21ee1eb2941c5f924ff0ed43d65275847e099281dc4070d9e49644df903b13960e1c93f831f24e949fe367800f001a002c93f83850f5e17e41c58960a4ff49fc44c898724d54a063478691167d49fe61589cb0d9e49644df831f001e0034005927f01ba26ac2fc87af076a24c420389e8a4ff0c7c2038348995332a41a4527d930e1eda93dc6eb24ea272a937c4c9119a23ec6b1525d876626aa928c42b16d9493e0a7814b036a076a781c7130df91b3e4e186cf13be002c006800f24de25b492e8f030f22493c3178f2b0bf624ac4b0857f24a149a611a8f6ca49f1fd44df857700d2019431e925d001e0034005924f12c2494618f8e96a49f26fc18f8067001e0034005925124d2258a5b3c4a5041e2fe2367c9c300160034007926f12da49747818065005600a403487ef24f61b3c19989631f92493c93e89bf0c7a2d9c33786711356025422692530fce051c3ad87a712b230ac4dd8db1139549f6927838513863c0c005800d001e49bc4b6927b0fde497418f87910c5e3cac2fd892b0f4e26ec4b0857f1856042c6da89cb122a22ac1bf837d046a10ac3f387330ac6137c36c895909921a346f1524f93861b3c781800b001a003c937896d24f63f2419989630fde497418f87ad24fa2564927862f0bf624ac4dd89610afe13246a4838b02163db448a823f115626bc1be8f3f0856272c3f3868d0e66378a927c00d0016003c199896300ca00ac0148069137e18f45b38671249e26aa93ec00b001a003c937896d0fde4172925c74f0fcd1b3e005800d001e49bc4b687ef24961f9c3a2800b001a003c937896d13863c0c93d925d063e1e44032806912b249f4338892b0c7a15fc79585fb137625846a4891511563f04367810b070a0ec41bf823f126149f6007800b001a49bc4b6927b0fde492c3f3856324c302543ab89d2a497270c781800b001a003c937896d24f61fbc92e831f00ce10ac0e2927d0cf23f049309251249625841c28ee4a4fb1f8c0068fdf13a549ee5a592798e7e274a93bc0950eaa274a92ec00f001a002c32286510c8e277c92e892aa4df3c0c4e1806500d21ecc320926f0c8a19444ef925d8fe64972937c9c31e06019403487b30c821e443218f2b001e002c00685fb12c249bc4dd903b139649dc4ac84c924f2261c6758ff0a4f31a34014800f001a002c0168ff112222dfc3658235047e26bc14683b124c549de007800d001649dc39e8966a4ef270c3c88065001e003400586d70daa08d425f84df0122157c2ac862b02e60ccc7b68962a4df40ec3d387a10dca1bc44e5800f001600344ac868d137613243d9831f126249bc4ef86511ba616042c186510d1a13244d2899f003e3b7c93b8927130e265475f868521521ed43e987d7039a1c2c17a8b46a4ef26944cf801f19d637a42ec92738d960424859526f80ce019492e866f0ce2025479a842714323f0292ec791001e01a45cc8d010fd21d343a58515012a06f4315503b805e00b493c4f038f223c0c4df800b001a003c81d896d138615dc017802d24de49744d5927312c60e1c2039277139649e637586b6a4ef0c7c007800d001649d43d583b5126226ec10784a5068e2fd65fa85a2a4eb003c006800b0dca1bc44ac89311cea26ea939c06700ca0ccc1d98427143149c6253849f167d49762bb800f001a002c08581d724ba24244c68d4b24b7312c92d526f80160034007903b12da270c935898117c633e43f989dea4db12944b2526b801e00340058c4b125e0ccc931ccf312c5497e4328980a077497c4ef89c3001e003400592632076258a931c7911e0626fc2bb8651063e3a5c4d5802b00520ecc6788995133233ac49490db0206499c0a2503ba4be277c4e187911e0626fc2bb8651063e3a5c4d58065005600a4007800d00160e1c81d892b24d649b40a281470f4a1f1c3e5870707de498a936c7911f92048c0dd8624a4d71e440ed81b324a61892934c6510aee267c00f8cf9132a26644758eef19d6232c49485d10d0614fc822503b8ca215dc4cf801f19f240ec475526783921a12932c55b0c51497e3f787cb07de1f1c38389c30f223c0c4df857700ca003c006800b24be498419983d112c61fa41c38fc924a6498c4b0810b03ae36d492e8914a4c70c7c0158029001e00340058147028a1e9c1da8c2b137624c44e5820f094a0d1c5f586a8a4c30194007800d00163f041a8924d0d9e258292fc7ef0f961e44007800d001619143238b4b0fd224ac1e883090c4a06f4228525d87220c7c007800d0016216c455812f06fa0374216925b93660ccc49752598f2217d479546cf8fde26dc18f800f001a002c21683910d9e1914772876300393b964d3800f001a002c085837d115223ec6da90db0afe25d41e1892a8d9f3f0450c89b7085a0fbc3f787ab063e1e44007800d00162d2c3f4830908a202440e08ee5003a17cc36784e09dcb075c1c8810b1dc9495e0db87e8a49b1fbc3d6802b0052002c92685f91f9249560a292538372076a928c3b32496107c20b862f0c66243c3e28071005a002c0078029005626fc8d287ad1396) (ReplayFast.packedGroup 6 0x1e6c4b78be31d9236bc4ef4c2b801e003400586cf072625aa50cc00f001a002c367896b0f2e3b244ef831f134a267c00f897112de25e46348c3517c62cdc49487b90f6a4a6c1f782c913961c240aa8c2b0cae3f044db83fd237a26cc4119075164e28643ea83851ef53f0676489df18d225bc5f18979125225c461a87b50f720b2494d89cb0e1230ac32b8155166e003c006800b0d9e25ac18f89a5133e007c1998963071a3df44118b271f4b11247bd87d4985705543e987d7134a267c00f87d105ea3afc61586849d933e944b88c351d913e96007800d00161b3c4b5839325293cde15386fe9d93178c005800d001e1fc44b68cf324b5178e93c8fa513be25c461a800b001a003c4b78fc112da4a4c4e192891396178c76487e70fca07141c286cf12d63f6c33780951e6a0c044db83f71cca3cdc4b34fdb80160034007896d063e1e444958fdb0afe4a844df52939d921f9c3f281c5001e00340058673012a312c79a892e9f83178c7648fa513be1f9c3f281c50c8a003c006800b0d9e25ac3c8806500d24a4c3358673012a3cd47e083510f9618f46e68f2b0bee26aa949c5e31d923e944ef87e7070a10ac18f8b3706f608d41be8cc90fca1914007800d001626944cf801f1386043c08892930ba212fc36e8959048e091491f52938f2200bc015800f001a002c2bf8577125625d431785c2a513178c7648fa513be1f9c2158385001e0034005831f005e00b435b86ed0dbe24c44ac823f06f62ce493c4fa5805e00b494c85e3070a003c006800b24f225bc59b8be312ee34644b88c3518e60c7c4d2899f1f4a10e41be837b25120ccc4db8cf1166231840d78f7b164e202c4ae929f12ea4a4c625896ca53f0e1459b8f7b06f6003c006800b254a4a7c49852a5870a26944cf800f001a007c00586e7075e25644b0824521264822944cec90bc60e14007800d00161b3c4b183b925120a0c37389bf13762564252868d0d421c1c3c1856709de1b149524fa5801e002c0068ec90bc649e44b78b3725521b5c4ac897b102a0e1418f8029005a10e41bd8967047e26bc145830d08de11a41f792ad075e258c2038fa512d94ab6007800d00164aae0eb8960a5530e1418f8235254f10e41bd52798bc60e1494a4ec98bc60e1494a927913be1ccc76452a5897e2cdc5f1800f001a002c18f879108720df43ec81030c8a173c2f9801ca5471c8c35c52a1986a4a743da529f847e1ce294ecbef122e1a6c2d1529b805e003c006800b005a1ae438387230f6a25b294ac00f001a002c367903b8f3625aa615c1a3168d178e007800d001640ec4b185e312ea30ac4ef9289801e003400586cf12d60e7c3cd897112de30d45f18cf312da36be9498cf0985740ec6159289252a40ec015800b001e0034367896b12c60194014874b0fca1914339866f24a6270c495857f1a5a37344b78daf13554a664e586b913a71c444e945e3801e0034005903b12c6178c1f78407250a25b26cbc20f1b2e1e6294bc1c5037e0fa294ac0951e6a3f02944c44f1f81178e006800b001e40ec4b186cf12d60e7c18f85e3110e25822f1c00d0016003c81d89632512277c367896b073e01940158029252a4a5c00e85e3028a495e929925703b5178e2f1811924ee1f9294bc00f001a002c367896b063e019401580290f3625bc4bd8b371992205494b81450206436c32287e908560df294bc1c908d610ac92987e8a52b01940158029249d4a26007800d00161b3c4b5839f063e221c4d5800f001a002c367896b063e00ac01484390f3625bc4bd8b37102a0df42359255820607240a2503b80ce01941998a19136e0fbc81d925513be109c9449293137e003c006800b0d9e25ac1c9831f134a267c00f879b12e225bc4bd8bef115e2f8c59b88151e420f1c3ea8c6120060df4235846903560bbc0f580b302f60adc89252938f2200bc015800f001a002c2e1862f0c9624aa944c00f001a002c36792599bfe25aa92ad03b001e003400586cf12d628641f78065005600a492a925924a60e4c94989ab028a178c9445293801e003400586cf12d64a2e0eb846b118231a46c05255a4aa496693c87e4a4ab270c81d8065005600a40058fc924b249544d552778e9a49da92cc00f001a002c367896b063e042c1cc8e70a0770ccc4db842b0886277c615d2790fcd1b3e367903b13660ccc4db8c2b14324a2c92c842b0886277c3f387e90e9a1d2c33a8094a517019c03287f5084d4966615903b13660ccc4db86cf24b226fc007800d00161eac3d689390dd61b942fc89bb1262272c4ac8961072a4a2a948d0c124d7219c1094c2b8d9e49ac4dd9259137e1e9c61589cb094a003c006800b207626cc1d889310766258402287a5066626dc216838500ce01a473e89cf19ca15cc94784bf09e6237c5f192910f0a1b5c17c831ca5231ccc3a28b3113bd4a3e36a928d8db21d24129526ba07626cc19989b7085a003c006800b076224c41d98961070a1b3c92c89bf24d61e8c37586e51376272c4ac928b808a129473ec68d047e400c45188a718e6312468c8b7f0d4209ac27b86c90e0e0c342b38e7ca4d71b3c3d4903b13660ccc4db842d001e00340058385063e1e443fa87f312da277c88f8c3524d54a26032802b00524a1e0a7814b0232076a893c68f0d221fea87bc20f224e0d2a81dc00b001a003c81d896d0fea)))) (q (q (ReplayFast.packedGroup 6 0x1ef41c385e70016003400784f113be10e403281db0f7a26ac1908387005600a40a3810306fa22944ca87d70c964c722f3c5c713560c844d2899f001e003400585f912d61e6c80d896f17c62cdc7bc87d518c2410a278c7bd135601940ed84f10bce3caa738c3e7134f1fbc21445e7805600a42ee85e7028d13c63de89ab1ce2236c03281db134e01a498c83ef25ea13c44eb85f90fde2d2c3f487cb17363e6431e44f1880a100c3de89ab11b626fc2e38321070e0cfc0158029001e0034005879509e21e6c232896f166e0df41bd8103028a0ee44dd825b26364c7649585931e554c6e3cd8979125225dc68c897117de406c342864d09a93cae2f1879291b717dc79544f18f2a171c3de89ab06420e1c19f802b00521e6c4b8897712de25e44bd8bef1a322cdc494881506fa0dec2378103039e05141dc89bb04b6406c26ac9a5133e007c0898849109a208c40f88db0ada42a4250849b008e1ff427882450a96135298cce7100ca076c989931788563dd298ac54b0d8d4c4e3de89ab06420e1c0158029001e0034005931306fa040c0a385f912d61e6c4bd8815220d4c4e007800d001622ac4bd87632075441e1c3846b039e11a42e387bd13560c8419f899f005600a4007800d003e002c0818147028a17e42fb83b912d626ec4df825b0f36406c4b8896f022631e459b8849068e0dec43482bf03c6441c10a4e7180ca076c3de89ab067e019c007800d001625b421492f51ce217e46e1896aa6234c344b852e590462122738c7bd13560c841c3802b0052003c006800b028e040c9728e7112d54b96007800d00164b92615c75918554bd62f18067001e0034005842b085a24bc1f292f50fd94c3e45f930d986a33ca985c87104914c261848456a60f0c0c04a5305854e11341f651a5880e003c034802d118222fc44c8c35068e2cbc1078707234a272a981c40708720c841c38995133622644528815068e0dec980c25d25ff101c23452fd828e048c7e481c10fd14bee1908387086e04441be52f9934a267c00f913b841644ea856c40521594ba64cf801f06ee078c9744c678f36319c23546638cc613142e852f78392051a6abc387085a355a97ac303012a1d5415652f38b8e0c841c385e3001e00340058103024606ec1be81c1085a4bc61f3892ea5df00ac014800b0296053c976c1b502454bae37487aea5d347ec3fe5285893e20028c6c42907cd370e6918cf28f7b003c006800b1b8625ac19f812507760c841c38029005a075c73c896f12f225ec59b8c6f102a1ef44b6918d06f611bc11a830d050e24c4130823f026a273c06e8975258624ac6e686450c963b144ef518d8016003400787bd12da370c4b5842b0872277c6e68fed8c8a3dd63f887e88f7b003c006800b1b8625ac73c897b102a25e4494897118f230d40eb8321070e101c7ba83471f6a358421a843703ae26944cf801f1b9a1ef434585412319370e1908387001e00340058dc312da3fb4973843912ea4a144ef52e7880e037496e52859fda10dc21a800b001a003c6e1896d080e075c1c392b9138626ec94289270d0a1914972cd0112cd4b8e3279148a50b042c19089a5133e007c44c88a519d647e41a3837f23f6078c3fe9175164e13147f84fed801600340078dc312da101c0eb8321070e4394235897511824ae44528b6d1385370e005800f001a370c00e8fed257226fc190838721ca0fbc3fa9284a5bf1eb496f87a89fdb178c032800f001a002c215842d087224bc4ef87ef0fce1fa433586730cea3fb404a830307d9370e0eb800f001a002c08592e312ea4b0c495857f0c8e370a971c10b03ae0e1c06e812f10a62fbc6a652e18806482a96fc6f1076d241e06e89071a994b761a4889925b7261c67950f781ba43da96cc065005e00ac03485c123da163432052d7826235a41bf52d589923db2969d093164d4b4612986dca59f112c1be81af0fad4b3638487b4a59702b40ac52c98896041c1be52c78f364b166dd85d693a7274c017802d0dda1aea961c02f005618bc960c58d0b854afe0a883e69173202445c52bd89822ca295dc443134a267c3cd896f17c62cdc64f88870faa31848c352b98bea3cae2c58f2aa56f1a346e94ee5936e110c19486511dc94ad61c69156a56737241f352b191560dfa957c57f16414ab636d89cea40f15e490352a99a922562898c65322614a9608885d4a53f13842f9529b8ce21fa294cc6710c45481e06e9206a52b37241b5529390ca25ba86cc70312cd3dde32287ec886310c486c4887888e3dda1d2c3a5110d4a26237818308d149e628f8da6a4b7496c23581811b35496e0c28d9aa2b3003c006800b0d1a259c3a789ce9fb708248494ec987ae0aaa6d7c1cf0d0930ae3ad80949433348c3db46cf894a34122f1c00f001a002c367896b063e3b244ef8c2b0f3625bc59b8daf137e10e41be8a190bc645647ed45e39d92277c2f1800b001a003c21c8c2b0d9e25ac3cd896f166e0c7c1bd8235005200b411b8245135e273c373828b0eda1b5a50cca19139636bc4df800f001a002c367896b18561e6c4b7831f0af61a3c4324fdb9d92277c005800d001e10e4367896b18561e6c4b78b3717c60c7c4d2899f003e1ff47bc87d518c23dec5934a19801600340078a1912da00bc01692a29f83084420183469b5f003c006800b0d9e25ac50c896d1856) (ReplayFast.packedGroup 6 0xac01484351ec647f4237810325ed3c9e11d837a98cf100c84e44c589aa13142fe48d988060d1c415c2bf08d1134e215879b12ee2dfc4b88bef0bc626944cf8067001e003400586450c8e173c8ba892b1b4e134c4e787ed18561d6c3a7816f055a0fb2269c99f003e1b2c34a847b0ff905761c3832109aa270c3cd897118f242b42bb896f166e4bec4bd8cc917de26944cf801f06fe436c2eb864722ea193c42f883102ba23644158da708ea2cac269482b81ae20aa262c4d51386003c006800b12d60e1c3cd896f166e4bec66487bd064226944cf89bb103e10d42628c670006160c087837f0baa175c32784c9261620c2633c79b12f620544bc892912ee34644b88c79134a267c633881b22b22c9a633c59f134a267c41f925525c63c9c633525583aa1174071834898cf20fc2cf89a5001e003400f800b18ce038c1a48407080625b441192c30ada24ac323868898cf015c202831308e11316005800f001a207c21a84d5138625ac1c3879b12de2cdc97d8979125233243de89ab067e26944cf802b0052096c1dc8c6722ea2c9c26292e324aa1762633c33f04b60ee4005800f001a13c4497881f0856167c26a89c312d60e1c3cd897912521ef44d585e300ce01940158029107e49ec0818c67028a076c0d983e721c24aee2148647258624aa93dc00b001e003440f842b09aa270c4b583870f3625bc6648b370642267c00f837f23f608fc11b89cf0ffa160c2ea8645249b1d143f64c6789aa270c1c3879b12e231e4005800f001a13c449787bd13560c842f18065005600a4081810f028a038c0ed81b306920fbc1f3481f801e0034005896b070e1e6c4bd881512de2cdc3de89ab06420cfc032802b00520df40818c67103e096c1dc8145234b07240ed81b7213f06cc9784c67880a0754633481f89aa270c19083870f3625bc59b837d021e0dec2cf92fb12f224a466489a5133e003c006801f0016207c203840312da4b0c495857f0c8e42a42e88823104a13142608b270482200240fc4d513860c841c3879b12de2cdc1be810f25f625ec40a89771a3225c463c87bd134a267c1a4881f08d113c626a89c30f7a26ac1908387134a267c007800d001610b41f884f112ea427c2fd896b13761e6c633897112ee25bc4bd81d5039e31e468c8b37102a3bfc1a4900306fa11a4055825d103f3d8c071883d108620b440f9159808e45da84fc00b001e00342788975220e427c4b5510789aa1ef44d58065005600a400592d90fde495c97e44f1885a13543de89ab06420e1c0158029001e0034005859f09e24bbc84f89d7076a24c4883896d1dba469408192f71aad441e278909f13ae0fc419083870fde49ec3d4509f867e019c03283bf08420fc421684d513861ef44d58387005600a43cd8c6712de072459b92f3028d13c626a89c300ca0efc1f887bd13560c841c3800f001a002c2788d2d13ae26ec84f88a317de30d463c90ad1dfe0d2406b8e1b12da49341da89311b4e128424b92f8a13f1ef44d584d5138613c469689d713760fc421683bf06420e1c032802f001e0034005802d20060df411a810f213e25b492687a7076a24c411f89cf0d6e272c6f391590dad427e2bb83f1134a267c00f8e1b130e26044c68eef1132232c456881524b6369c77f81ef078e128424b85e785722cfa278c42d09aa270c1c3800f001a002c4b8897712de2fbc61a8c791a322cdc97d900309e226ec2f38e1b12d9179e1c383f11dfe078c190834901ae42b426a89c300ca0efc3de89ab134a267c007800d003e002c92683b51262427c11d825f22ee4492278c4d50b3e17f226ac7bd13560e1c007800d0016236c4df92f50bf225ac3cd897b102a13544db842d07e24aec6ab92b513be0724989896c89ab003c006800b0f7a26ac97a85f912d613c446d89bf070e1e6c4b88bef1376023c19f806700ca00bc01685e7037a06fc0d9816f125615e42d184a51396135421c89df0fd21fb488384290f821ae2883c5e300ce00341f2873f05591356007800d00161ef44d592f50bf225ac278811911b626fc1c3901b067e00ac01481450772096c190879b12e231e4856897b102a25e4494896f166e25dc68c8bef137606742e3837d09aa0dea2f3c7bd135613c446d89bf25ea4c6422785e713bd1356883840309a94c66278833f0bc6019c03283e707de10a498c843913be19d47ba53198f7a26ac1c38321001e003400592f50bf225ac3cd897b102a25bc59b92f106fa072488352f58f7a26ac2788119011e0e1c19f85e300ce0194017802b0052003c006800b005a051c0e49253036e06cc2f884bf25ea277c3f487ed0e664c646ab892f07da4c6c15686f712ee1d3c35c8b7f12b232944e5531989e21ef44d58119005200ac0a381b700ca494c97a89df0fd2002c007800d03660e1c19f88c1117e31a461a931b136e386c98c896ca637178c0338065001e003400583e708524c663f7903aa5e30e1c2f1800f001a002c2358d5707de4bc297ac7bd135613c408c88db137e002c007800d00ca00a4015814724a617b42c9892b0aea07240ce8321070e267c00f84390c9633c44ca89931336226445288cb12262054856837d06f607bc30391e71aae120c059906702b145ee2fb917a89e31ef44d5800f001a002c27888db12e9179e21c87bd070e179a795c6e70dad13c627889df0872)) (q (ReplayFast.packedGroup 6 0x11aa33dc7b912d901a6005800d001e01944d98069065224bc4d3896d098a178c015802d0cf6277c21c836906d60fbc3dc8987131a31a440a879b08d6275c0eb925c8cf7002c006800f00ca26cc0348329125e269c33d896c934f178c015802d103f105c1b5467b8016003c00684c500ca26cc2f1802b005a207c4c3898b131a31a449488150f36275c1b4836b07660fbc4b081d708d61a14215867a903f01944d985e3005600b494a47bd893e168a034c0651366178c015800f001a002c0168069085a24bc1b5841712da372403289b30016003c00680690bc600ac01683690872277c21584c5130e262c63489290f36275c1d9896103ae1a1433dc64509e31fcc3f4406980d2131603289b30bc60e1433d406980ca26cc2f1802b001e0034005802d00d2229445588c112f61e6c2624069801e00340058069118231a481d806906f601944d985e30056003c006800b005a0da41b583b107de24c411f89cf001e003400584d312da13563fa8c8689a730cc45f44c593ae0da41b583b307de450c4b0406986fa040c03289b30bc600ac014800f001a002c016836b07de01a423540958af21692034c1c9028e4aaa032c09513be10e40328069098a266c40a9158898b13544e1809519f2277a034c4d51386025426289de80cb13544e1809513be194421c87bd13560c841c389a5133e00ac014801f09a613c469689d70bf626fc4dd857700ca228c45488a517de31e447d89291182265492d90db0cc642a446c87d9020604444118145164e0724684406586421ef44d584d3012a277c0348439070e0194015802906fa040c0a281c903b606cc40f899b102a4bc240fc06509a600ac3de89ab00520c8426a89c3070e02544ef843906fa040c0a281db03660724087837b25f613c469689d70bf626fc2bb89bb00d219442f189a5133e003c006801f001634343ec892f1ef60f9c97883ef1182226467583470cc617440f192bc89e301a404a89df08721ef44d58321070e0194015802912de25ec59b881506fa040c0a281c9213e076a269c4d5138602544ef8387001e003400584d312d61e6c77c896e89a7134c26a89c3012a277c32884390f7a26ac1908387005e003c006800b005a17ec1da87a7137e26ec498857709e20dec11f89cf0d6e272c25286d70e661f644ca8eef1b4d13c645488a511f626546a485d10fb2273c25f87330db5134e26a89c3012a277c21c8321070e08d41bd84c5914a05764ca8cf880d313140db87bd135600a401581c1028e0514047806700d20c741da815c80d313140db87bd135600a401581c1028e05140ce809109aa270c04a89df087219441908387134a267c007800d003e002c4dd815d0bf60ed43d289bf126201a42bb87330fb226544cc8899114a33ac4948c67215a0dec33190a904762d1a262c4d5012a1ef44d58065005600a400581db0246115c9848147028a024c17d815d0f4a01a603489ba82bb26ec04a89df087213542624069812a277c21c84d50f7a26ac034857302ba26bc1da84c5903e17f20aec33f04b60ee43d38784812b13544e187bd13560cfc0158029001e003400584f1125e057426284d3115223ec61589bf134e15dc226844f012a048c0a38145076a1e943d389bb04a649dc3f286450abe35249564c2b82ba1ef44d585fb220d269e615833f0016003c00684f1125e057426287bd135600ac0148e71028e269c0a24e719856134c455897b0016003c00684f1125e13541c3833f1f9206ec98d87e8934f178c03380650f4a1f9c3f489a7037e4632615c4d3115223ec19f800b001e0034278892f02ba131426a89c30f7a26ac01580290246051c0a285fb0f4a26fc4dd87e70fd215dc61586452551134e19f800b001e0034278892f02ba131426a89c30f7a26ac19083870bc600ac01492fb09a6051c0a285fb0f4a1e9c1da89bf137624c48d28e7112da101c84e87e70fd20f9c1f28563037e4c1a84ec321134a267c017801f005a4272738c06500d239c43e5842b089a113c31e837b012a19bc11f87e50eb2273a8d2c33f0016003c00684f1125e0574262802b0f7a26ac01484d3028a051c1da8931137617ec4df87a70f4a13544e192fb06420e1c4d2899f00ce0194017801f005a0fbc2148e71213b10ac226844f06fa0dec04a810f047614ec59386b7139611f46f34e718fce1fa42b19261134f178c0338065001a01a40478671037e18f41f687c70dee0ab2269c15d001613544e1833f00ce01940918fc903824bcc4d387e8898b178c033806503b606dc0d98e7124ad0576005800f001a13c449784d513861ef44d58387067e178c0338065005600a44b5879b12de25e44bd8b37125220542629159085605744ba84d3028e07240ed81b30d0a4aec1f344d3898a002c007800d02ba25d48f6896b09aa270c1c3879b12de2cdc4bd881522b210ac19f806700ca3f2497984290f861fa20aec00b001e0034278896b09aa270c1c3879b12de2cdc4bd8815098a456484e8cc912e231e45f78321134a267c00f8577215a134c1bf90db0bae05748ba8d9b01ae369c97484a125c20d1a269c4d51386002c007800d09e224bc4b583870f3625bc59b897b102a13148ac909d12f224a43de89ab005600a4081810f06ee051c2699266a2b31ef44d58321070e0194015802906fa040c8d28146a13b1ef44d58321070e) (q (ReplayFast.packedGroup 6 0x2c5a94071801601c25a4c00b16912cd60058b34969b002c5a6512981ba075c78781352252206c025518d833206341f44359a4ba4ae43e583590fea25aa1acc00b24ba4ae43e5879106b2469495d85c3007e010495686d912b22534383803b0f2e25c46398baf0406463407d896319ee24c43ba828aa31b002c1ac892123194ae6005879124ba0d648d292bb0b8624840ca918ca55b497495c87cb234a0d6449092aca57714d425b52ad8f221ca478492aca5731dbc1ac51a5a34a0d62956c4b70b854aae07b8600a553196c3e9525d80160d6449087bf0f8a18e492e525980161e4492c52958a4e144a764c2cf1d9149ee1cf8348a4b317d47ec43598016022401e8041011a0d643e387cd1b1a1fd41f7896912d610e492c927b0cfe2c644b0928b87564a2a93dc7910c4a2e4c933c18b02e549664b48439125643663258ec086b3002c4908791011200f4020808b011a00c448e88bb1a8618bc15a892b21b234dc6c792590fea25a433e894d12d6192c2f98359003a258c2bf8d2d12e225bc4bc891317c624a430486070fae055434186850352146421d817b168d4366005808d0c6e18bc28989211a860b3c86c5259801649644b1862f1256248418f8791011200fc01e8041011a34dc6c787f512d219f44b5864b0be60e7c00e879b0afe25c44b7891717c61a343e989590e661b7292cc00b0c5e24ac4908d4324ce10744b48d370c961fd492c52779a3a25aa1acc00b06661c8c1ac8d430c5e18dc31c841d0452144c5d38d370ef23f2c15982de86b3002c3c887cd247a0d6425985c2a4cf002c6c78d8d083a350a930c2cd055549767c48966a4af06340ba5255871a0c8460a51ff8a8247fa8f6c74f0db92fa621c8be8a3a70d9c1b583b10459469638c8966a31b2cd44b351798ca21a0a59ec4a7093e2cf28a1c68d213a40ec8839142a2b3175c2a585d4a0772ebc4bf903aa28742cc59382650586208a883c23d22161b2284fc1a5025d4276106903b840e2cfa787c209064a0d2a772c10b025d39c606e89a498b745e45dc4c2b8ea63cda5fdc7f10fcd26962528bfb1349277e2018211069d274e26489cf8afe191c2e849cb8cda17b24e1c311041a0992438c04510e126de1f883231e1d26ce33087d6935f1cfc3f349a7881e03641a748db8afe236a4d2c20f23a61e2c5d8499f89321a3c35248db8cb61752438c4c309e51b4e973878d1a9519ee21e8b468bc7196c3eb44c58afe191c2ea4261894a369a095c5770bad01a631180678ac61bf2032c7550cde1fb2017c1a3034a1f5a016c6d30be500ae3f687670fd1007e61a88be801b0bc4006400f83da078c1a3400d85ca11a2005c01f1396002c4e989ae8017003c005800d005e256403289b30bc600ac016836b07de08fc33d402f803e272c017802d0dbe1ada00fc00f001a002c00f896480530cb42be8916803f1314034800f001a002c033896b0f3625ec40a89df08d225c4639812b04c20b94014801f09461aa435081e304ba1a34124831310e2223a014c00f001a002c033896b13be04ac1308235098a01a43cd897b102a11a4186897118e600a401682bf06222ebc4d789cf0dce0a2a130c00f001a002c033896b098a1e6c4b78b3700d201944d99003125e399446d412b898a01a4007800d0016019c4b5879b12f620544ef8469058611ac4b78b3712ee346403289b30bc600ac016867b003e128c290870909ee25b413089a7135e0da44db83af06522584095837c803f003c006800b00ce25ac4ef867b098a01a43cd897b102a11ac23489771a3230ac00f89748cf7003c006800b00ce25ac262879b12de2cdc4b88c3500d201944d990030cf5236e4d3896c803f075417281cf0bc600ac016806513660da403389a5133e007c4108823105a2234189825b04c20ef446d9177138530ae007800d0016019c4b584c500d21e6c4bd881513be11ac4b78b3712e22fbc63989a5133e007c25285ab0b4606043c6857d0af6416c412837b03c620024efc0651366178c015802d248526fe0eb8dcd13771a2c2a0856e9357125c59f406980ca26cc2f1802b005a490c007800b001a01944d9842d125e269c4b680671cba25aa033c00f0016003403289b30bc600ac01683690766258403487a506d6131403389df135625b420b89bb1dca270a4ddc0651366178c015802d06d6002c006800f135625b420b89b7065210e41b483b312c20ec449883ef098a26944cf92b9137e26ec0eb80451afe230445f88bd10aa22944578be3026604d480192cf079231843eb810501b608ec62d49ab8872003c005800d00ca26cc2f1802b005a0da41d9896106d60fbc2628c2a80cf01a42f1802b005a01944d983690f4a019c007800d001626ac215842d125e1f9c79a87e924ee1cfc15681bf07d926ae007800b001a01944d985e3005600b41b483b312c20dac1f784c5135600743b1896d1857075c4ebc4d308d526ae007800b001a26ac4ac80651366178c015802d06d20ec4498823f098a0ecc4b0810b07022294738467b925e269c33d49ab898a01a42f1802b005a01944d983690f4e1d144d589c3001e002c00683b312c2042c3d289d7185639c6460836b1acb0fbc8a14c2b914a33ac6b249d7885630f24d5c00f0016003403289b30bc600ac0168369076625841b583ef00d21e94262876312da075c2698c3d0856) (ReplayFast.packedGroup 6 0x1e8448786e50f462914518868d047e374439a8737273e26548ad8cf919e2233c51c86450b26188c72085eaa73f10e44f080a30142025c4d188a51bd24a9c1c086cb06560cb408184c3029a20045108107106137463728dd11489017e5288a3d144a0e3c34c806100c61c1c398805f1c5e29325b9c30f1059017e51e8a250e0e3b6451484391bf6020c04280871912233c3e78457014e02945b987850dca2914518868d241e28d42c6805e9db30e3c1078321080e38f45974b73921e020c04280870e0e32244678b73066a4e7c3db898117c633e46788a390c8a164c76c539f87de0fdc7a48a2c9bf71ccc39e87d5148a26543468943847e250a5b9d3a30ec2017e6b7890f00be006428886230e0a18a47708fd4947b1a6405380a5014202140418061010e018c51e87331bf6293437887850f021fd4383873114a22dcc51483b1051e4e7c12c92d91912233c3c993a38b3616644904c899912456a5b9c43916e64e864c38b2ea73f0294050829103ea0a3a6fdc3930f3625bc5f18cf9010602140438a3d0e660e4c3cd896f17c6456c4678b3712e231cc4f08097134628e471b8dfb148a1a3439a8737149228c42c9939f14a235f47bc882d187610242058820a73f020c042808722b6233c38986fd0dfe144499d8cc30c494cee041805f2676005c1548172a6770214030892102e20aaa720c48d09c137ee37386d70daa08d412684db254e248418f85970f2528f651e8ecb149928f621c87d50de210e405280a1010a26544cc88a519d624a451e8b7314520ec4148828f043209646fd8a392676390451a4b73914a226448780a501420e1c19092ad273e4e8411a8a3514720a2c5b98f18947b22943788439010a020c04386450ca2192c51c88cf2746344c1c38321273e0df451e8a34a747164c4878ed8a7430294050838706424ab45b6823514420ed4147533b9cb628841c88f5d16d9390667586f10aee4cec2e84dfb8de21a647208a35273e28a45f685f91bf54e7e4528899014a02841c38321255a08d4145828f04060ed46fc8a20a69717f499a4e6d99d60572720c90f014a0284042806100c64c1c2c585f51e3212dc00d84870bde390473687af04621ba49a5539d8ca22db46ea8ff0a73747544ca5399880e36ca480c90106254e5e2bf865b1a914e5604380630b1a16442c78513174224829c9c7d7035a17529c8ce4d12194e3e2bb8d04a71b102c3dc538b8942168a9c4d30319e14e1e1c98380a70b08d4956538396561b2a9c0c6070f6a13e49bfc7070df9397e72f8a409c0b029c05287451c094df695084aaa6f7132493988dea6f316643c94c0b8a9e302a62bccc917c6315a5b8c59b16e14dde110836aa6eb10ec9b9c7370fa94dc6678936f932a264c7778c35183e168a9b6cca701292d6e3c4868f0d222d6c2d3535d8a224d7276cc6250f260ccc76c536b81923b6419c8920a6d30fdc3db5367881211a29b2c33306d54d8e21c8b6ca6c31444311535f8642344a9aec1e112414d6e2529352a6b32d145185357839a1a129aac2c308d14d4e3cb8b890d49117e317845ea6a305c41f5534f908203829a6c3fd06914d2e12c8286a69303b4300534783022f965f2856ea68b23dc2b74ebd8aee3af29a1c01f08d54d060eb8c92a67f05c43144dd19b5a3742727c0a7014a393a907c4a5241d4cf6639890ca09315fc82485e296ef031c5bb533b949212fc71d533989be1b5299bc4950d65307e24a8c1f0f6932d665a8a48a66b19442e38dd901460284041838507322884999c14d029e02ec0914e2599922f8c4f080a7014a025c4d184c91a9217648e187890b06160439987350fae1b2c52481ad0e2242cc7128780a66306b4418532f81f216fa996c6a50f160d2a995c48d0df934f61078d3d13d93d1e20b8f468b9b1e342e6532985521c0a990c36906ca0654990532786660d94992c413082a01c2991c33506d20d9435a86b7032a14d4990c2dd00e14c7e405895ca63b11343ab87eca6370a9c1f283090dfd4c663748beca4e72ed466491c30ba2176439a87890b02160c93951c3976a33248e1531391fa2662983c58b260d4c2e2cd866d02da1892983c5f50b754bf629b819900e141c62c29070a5f30ccc92352f788321f2297ac7cb0f8e106c63852f3966a107c3e55219926e226490c86a4a5e31b9c977c24f0dad35f63848d7c830742a434186850ad6060c5a35259866a0cdc92c52e98faa318401782e9164d4b865878aaea5b30cdc19a8a1506663f7424686d50dba4b0e37382528d53009c01286a8a57b00a41958800a4cb16349328d38999b037c8708ccd1b354ae65108013002a00444b052b786424ada956c32124bb0e1c1bd523da2460dec1be823f0216299a891cad921c62a8a5d9c4752245002e0058bb2a477002c91d5221801648f28f9c00b23e5310e0058c428e37002c38d4f8980163e2267dc00b19f5313e0058c4ea34b002c9104f0580163c12888c00b2221433600590cc9fd7002c7f548078016201a7f1c00b1fc53fde0058ff68117002c0454fcd80163f327f0c00b1fc12036005880c8113002c044403d801600f2046c00b011900fe005803e9fb3002c7ec40418016010250ac00b1429350e0058d42996f002c65b4f3980163ce27c5c00b1f15323e0058c8e9a6f002c69b4c71801631c2408c00b10212e9e0058ba696a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x294261fc045187e37e29e0c3ef24a94efe9b78d88a77b16743c953bb87fa32a29d8c38b1bf14eae986890ca72b1bbc83e535d880e4d6621c8ba919e1356e02f8a410dde02940508d5aa687195465952b181f2486e1d783689637137c58d4d5b844e356a907c3fd0f6d41f62fd8f6f876a1eba711c33b0f25381621c92ac9adf0b141608264998307f41294cb583fa1e4a2e6c5cd1b692efe0fa8252921f017c65a8a4085cf4ac44a4420d8dd61eba030c90f026a04cc067810b1e3228e202fc05f14aa01843f9820c84c31a34907420d85ce01841068a2100be29540428083010e35bc7118d131c0a2efc3788a45144a28c467b893b180233042fd85f9146a098451c4cc180be29540308e05148a1a346b78a3114a20b9c660920f146933061738087010a020c7118d131ade2efc03086f1144a017c52a8e05148a33dc49e8c11041e243c34c806327561eb4067838519813c062038ca89c470b9c02f8a5500c208345108e5b17fe28d42fc8a39146215dc44f8e0514890b9e173806100be1fcc52a4d4f83ee08b2030c05f14aa353c3f88060917322e4208409798d234b2030ca4d00c20ea4512907d1a4101865268f6f14a21e7c4b8907d1a9e3c0438587091492388c7e58a4d0f3e25c404b8c350ece1dbc37f869900c21ee462583ef145a0aa4199822d06d5025e61a8bef041a28844f08097010a020c4d18087019e03e40758a35271a169404a882121824d74467507d986a2fbc639820d14423dbc5288e230dce0ebc5228a310d1a1ee462583ef145a4be451a8bb1094a080c2d58f77819e0db27b7ca51010a020c0438d13149a0e7c2038c3b1499393e15486fe9c473c0402f8a55014e02943838e4b0f01353e5268d6f1a9e294270cc0f906d52f6e2c98bda9a9f0e4c3cf82e71a9d373e5f78c731edd36162168d84937f31cc63c921a841b38641068a5105ce48344df42e780be393c52a420d8d32373c70c89bf127a20543e583ef0722075c235820d082e388a106ce1900be29544df8b6f12ee1e5c526893d102a075c34c8dcf0f960e441f7846b08561fa4322847105ce30440428083010e344c71089bf127a30448fc89331992083452289e1012e268c1048321086e0d2406780dd146a3c6451c923f1fe138664df8b6f12ee017c52a87970fe629324dfc20d148a1a3402f8a551ade294470c8f770fe629343cb83ab12f620544df8a2d13fb10b48aa49bf937e017c52a8d6f1c320834522868d1eee1fcc5268a4920fa28a44fe8eaaa0fb294420392549eef017c52a8e4f0d453a36267922e9c33017c52a89bf1ade294452489fd03ae1cfc0428083010e38643c98e8d1a260e742038b2f13162634494881508d610ac7bb868493fb021404180870b16163451c89fd119e191c6808dcd14993a360eb8333145a0fdc1c8842d26861eda70cc05f14aa292439f89bf010a018404380630e0e1bfc37e8e1914524ec4289801b10260ccc1554e1980be29546b78a511c9e1fcc526879712f620544b88c3507561c2438581d7012e268c10784071efa3862739c46b08e20b9c1894e1988d611c441182e7111a0c4a4dfc05f14aa38644df4d6f80be386452a49bf946a0834522868d00be295452889bf0fe6393c9ac4bbf80be295434c80a7014a1e1439f8bbe937f28d4106812500be295404b89a3010e29343cb897112f22fbc61a892914921cfc74287070e161c2437e8dcd0c8a4e3441188f7137e129472086030b46369c2ba85eb14712f765978d12841b083451849218b2e16544904b5b86420dfa402d33b1a71083602f8a551c0a293410687f114a20eac3cf8971186a201451286e71d1a1ed2402c20d00be29547028a4d07561e7c4bc8c6f12ee31244b88c3517de31cc0eb87f114a21d147398045138604d4134820f1452201451a8c4b145a292419993950f2520164f080971346036c40287b4841b017c52a8e05149a1d1473980a7014a02143c287830dce1c1c51283ad008a35bc36e8bdd04a607f43ce897112ee2fbc6248d1904d208349dd8a35168a129483e8b5aa777017c52a8083010e1e4c2c5858d0cf21f926b7c4bf008a0eb4739879d12ee25bc4bc8c491a323324637826909ea13cc10793bb094a28a451c8a350b16136c6b74e058fe63812739c391146208d473986dd0dae12fc37386e5144a293411b823b008a1e744bb89791a3231bc27a84f30ad612645c189e1012e268c083810516514eee0858ff10d0204ca9dcc69103c61a8a739c05f1ce629529dbc3ef06cd4ed639b93b38faa0bc46fd53318ca233245f189e1012e268c3c68327064a327c3e98c570baa200417a9330a76316342888d6ea75f0fbc72e53ad92e21a3463986a0a75717142df858f096d307660e837e9f2f0c847cb53a9803203f27b7cf6f0b454e9e71987d4a74b17ec8e053a38ca215dc9c885d0a73f0b0c1648470a6d71484345514985820c4a703c655229137ee34686c88da70e743694dd18c961f4a5f4c3ef04060d9251ec1f50459017e51e8a25071e37446f08a4500be2fa45264de188721a3411f8dad0d91017e703805e9ba3017c51e8a25071e37444ca8c690f3229343fa8de09ba31a6402f8dcf010a020c043915b119e33e46788a49147219142c986230c4a14449b5879280bf28f4512838f08721f3c05380a5010a020c043805f149237ec3c087830fee) (ReplayFast.packedGroup 6 0x188a8b8c05f002a45c2a0cc55d282f164c3158bdb0c4650560c69202a82750442f6858b0b2e03faa08c0bb0239503e22683e506061fb27c6c1c51f195036263856b09e924f61c4823f0d1a083c3528933127a2cdc43f8c1106f6099422d8346a81737ac6fd54098c5a18a274bc6511d2d501e38186fd06060aaaa02c05f0026004400a892ea80710b4a00c3931d1d4ffe41f8848a7fb017c39f8fe0a7f70c0415553f980be18cc31a92211f114bce02f92f30f8d4fde0cb8366a7eb15642468512a7e7006c28682aca7e31ba436b53ef86760ce44b153ed8eb61fb2901c1bb24054fae3468b44a7d31b7c36b53e7894a13ba9f2c16907d54f8e0768117029121b64368866a597183430381ab25954f863a587e4a7bf08d46fd53dd823602229edc1c101994f6638385670ef94f5e3288db10aee26544c989991dde33ac61a89291b4e366c2e887b50f7245e42538185099e1c2c5f253d58aa2457a9e9c44306520e0a9e8c11501114f3e03f8a88a79b1ed46328cf0a7970b2c18e53c98aee15e4547866b15214f1e126828ca78b0b641f253c3a6d231947e953c1986a4da22a4cbe311921f5c3e9860705ea152469f53638a22137a671c4a50992338a9a5c577113d4cee19492e6a66f0ca454453358a521452998c6470d0535d61c38d74a5e315dc973d25f0f694af6553820f14e549860e08450a47f18ac311818d02e5481e0358642a407030c0b9520194b22a244fec39113f947ce02f801123e547fe34686a0a3d32a543698a66968315ec1048b40a23710943158623031a14cc3214d2983ae34a46a54d8781ba0e746c350f7832a10a2866c73f160542ce2bb8dd30f1e133c26688ab1d1d427633987550fc9411e1c38321021603740eb8b6d1ad204ba5aecb5d16d9411602f8013002a00444b6502397a629b27ffc2fb051d3f7e6cf8a569eff0c1c402c05f10093c963c490229ddb15dc8224ecd874243da094c33f0251372e1d48dca9d930e449b1463f80be0624038463b8c7601b431f4ea38f164af272fc02521392cf60128b3c88c30e3c2304e5b807248fa725c33f00fd39063888f7e82531f3c0944e25806e42ca710c323240d365e1d18d969c1f163c7ff4df9939a3c924dbc39b136d367e1ce92e698cf0e6c6334d5b8e4a47a2658c483208d2d7e2b18fde94ab1d249784a51813e47fa526c0392401292617f911a948b15647204a4183fe3b2251cc1f724c128d606192029463017c0098011002a2562512c05f002200540098a14944303b4066490f80be2d7a402c0132199117e5688b0b07f22b7a053c85b121102966588a2c810f31e477f40858886400a02fc05f1461020e2ba85a280c74cdc6d340618c961a1202fc063149a397c02f8a410dd61ad4101845f14a202140418087100a265444c80611a2602862038a2c80c3018451a8063149a356c5128e5f100a26546f48eef014a029c02f8a410dd61e0439980a1092a168c48787891bea2912030c063149a356c512838f100a265442a8e5b1442075c0228060945b0e1c710480580c6293472f8df90fe6295405280a700be29043758eeb0f01122e26f82530db1018e22f8a51100a28e43cb8971186a25bc59b80630142122c72f805f1482029c05280850106021c3c9831f14921e0437686df144a29141d4823f06f610b47128a2c9493392c22f879712de2f8c3ca8e5f014e029452a87f71dd9201622f87951cbe029c052880514aa1fdc3c187331c1d201672f805f1482029c052879712ee25bc5bf8cc91c961e0436f8a45099229246cf88050d95292602f8a41014a397c0538e4b0f021bb451286df047e2912402c05f1482029472f80a70f021b7c52280a1010a020c04380630f12352452486450c8e2c7c37f88cf100a12d271bc919164d367e766845f9cbe028424a805f14823a8c5268d9f14aa363471b845f271e28d26cfc05f14823a8c5268e5f01420214041808700c61e5c4b78be31b3e4cc43e68417145a10cc7e98b31193e191432587331472233c24586230c4a3c2c244933b0dfd4cc65268e3708be171c9a54d9f80be29047518a4d0f2e25bc59b80850106021c6898d9f0dda1b7c5128a451d4310e411f92ac8917122c2c584b49b3f017c5208ea3149a397c35a82031d42017c5208ea3149a0e7c3cb896f199225c463c8e5f0142171c328933522424cc42fe85b31b3e0d1a750ce3727821f32737c3390f2538961998cf31a25359e0e78d6693c324a44f04df980be290405380a51d4128a62c5879293c3192c34149a397de369a49ac20324a9248644b85fe8143028402f8a411cbe1aca050c05f148202843758a4c8143017c52086df014228e452284c900be29043768e5f144a0e5c49086b904061e7c11f89e1134625dc4b78c4916fe2cdc66486cb0d9a1e243c586951816442c39d924912ad248602f8a410ca21e7c4bb896f16fe38921adc5d91782327a050c05f14821bac3768a4d144a0e5c02f8a410dd6293436f8a450dda28946fc8a29126a08fc02f8a411cbe1ae411089210142040c3ce896f166e028e737837e8143017c5208e5f0d72088449080a301421e4c1ad8353028924d602f8a411cbe1ae41018a4d1442011449a4e5f80be397a6fcc05f14821bac52686df148a1e744b78b370dda289411f832106f610ac4b892a714aa392c3f3876f014e02943c187f1261a)) (q (ReplayFast.packedGroup 6 0x546e31195198b1a12e2a8bc41b00e154560b4819507d5544e595837aaa2352a45188011208a45ac4a688bb123a00c43cb897112ee25bc61a8b7f17c61ed43dc8c611ef24ed438482c9168d543e03885091fc1543619986ff0e2a3e2c9f2d32527c9542e0e081bb07d954261828456aa0f06ec0618122aa0b13242bb84ef11ce2332a81c20f073609a249fc93f1bf54d862cc9360aa0310fc2208b26839b073434281af026552a600994a896832ec45ab85ab1682168aa7fc41d0e561f2240fc333103d53f618f832906d6105c55845cd921a228c2e654fb8b1a49947858628a9f352241b554f78b86033c8b654f58c5e163488887c70e32310c0c5819524ca18a478585c2a9e71d043a191f2a9e31e0c3be82f705961bb418e54ef9b4e168c2bc8ad4a78f08649e354ed82de34e2a75c6ed264153a61988864a9cf1e4c19a833700815396067814ea9c71b5436e86e304a5538610d8ba4a9bf17dca6b80f90b7e14cc6a1922129bb088c1b654db8b5e53662fb932ea9af03e48bd54d58dc61b5a80ec1532039534ea5d86d4a9a31fc4a3954cf894a3bd2a66c3fd241e532e45a83c8a99305bc51854c790ba0562a62c74d17f5530e0eb84071ce553062e08fb901f952fe1018c5aa923005426b94909e571d1479554bd8a221bf2a5dc4db008152e600a8966a96f101c23554b59efe1b62a59c6e30db152c636e87470e92004aa57c4db0db952b617d8782a95713e430354a9802200544b454a790560c4413650fb83a243eaa52c5970b2a25a2a51c7470e9247ca16bc7850efa0b5c18e54a190d62092a4fc511280d52763a78966a937136c26e80110081526600a801100260072269c3f709a64552a4bc7550fd90eb61d68045178d4ede61a93b70f7152562a984dea92708841b454919ffa16542f9548f809e17f40a5548d95fe2a1c54e8bf315ed522e3a183190f01522619b833512d1521e2bb8dd2a39749e48e552c58aee4b143cb47c58f8a0d9c07a8c70a90b1de43b782dea90715e46a354819e324c1c0ca853500e151f6a3e8624a8ff163469c947d8c4605a4284807090db101c0068469068e236412e824910da0852a3dc8a511961a4c74754798e0a268452454778b32166c4ac54758bea3a727c3c4191f0d51ce69b946d28e31f243e3863724410f2e1e783cb065e0cc420083ff167d51be3e587c728db1ca4910507f9afe422c8ad49738dae25cc36c4f1d84421ae22d7c58b20fe16bc56f8f1d1d6e2a8aa35c42d078d41fe2c585910b1e00741cf83a9151e29e410c907ea8d30a94009507f8b161e4483f546786520f1a816c39f1fd32e1c6a945af8b1616bc3898ada8b5f162c2d78ad70b1a2b5478e8aa30b22163c00e87910aea3fa46a185b128b22a3c1cf83f128ce2b846c782cf05b2080419190810f3229e44b8824d2059519e2198c23012f025c4ca54598f22087420e836a9fd3162c2c68ad51e3a2a8c2c8858f003a1e446c68ae10866308c4ca889918d23abc53c8fe9012e2a3c3cd907f870a0eac1b480f914c13fa610182191aa62a3a2d7c58b1e3a2a8c2c8858f003a16bc1108a8f043629e41d18203043e350ca2c87cd07de41fa2d7c58b1fd251643e685af0d713fa62c58f1d154651945478fe903321c8c6c686b515c21bb40944fe98b1651945478f1d154616442c7801d0f223fa41678201073e08d43cf896f166e10b49565465a8ca107420f8fe8a8cb1e441b594610b62310c3e6546387d606f40ba54618f2203ec1b5545f8f9a517620d945b883201c2a2cc71915b551563e587c70836310a7f4c07118863fa278ecf1d162625bc5f19454a8af46cc3eb54558b162b842c68ad50b22163c00e8791200a308c3e9842b0e663fdc56d4f1d8b163c7456f944d8fe2514469b84191a853c76a268b1312e230d42c58f1d15b6514e77e86fea89b162c2c8858f289a0072a28c7f125e9513e1b28e1706d551361548adaa89713246e94d3f8faa318469f535585924d52415c2c5105551261c7832b046e4a9aa23c8af1e4151160ba8071037a1064a21c29d07c951061f093faa87f1d043a18010a5fb1bf438183030e8245c202fc05f25f94c9e02f9326a5eb017c97a532380be4c8a005c05f001548ee02f923aa443017c9104c4380be310a38dc05f0e353e2602f8f8899f7017c67d4c4f80be313a782c05f1e09444602f91108787017c1e14feb80be3faa403c05f100d3f8e02f8fe29fef017c7fb4fe180be3f82009c05f0025004602f8010802b017c00a4ffd80be3ff26a1c05f1a8532de02f8cb69e73017c79c4f8b80be3e2a784c05f1e1134de02f8d3698e3017c638481180be20425d1c05f17452e9e02f8ba6809b017c0264b9b80be2e6a038c05f00e12d2602f8b48966b017c59a4b4d80be2d3292bc3eb07ca06f492b4b218aee2c82a1ec57b0afa2caaa1dc211175e0b241a3543980be201400880150026010436d54378e261c02a1ac05f0c6218b4038543381f206440c992470f2216faa18c2d9046150be02f92210f920b6c1b5516b80be00548b54f1b80be19bc3388f1aa85b1ff4411832518cd4c8602f822724461adc29a9320a8572ed459b8d730f160dfaa14c43906f9509e60285e2a64b017c992542585b2508e0cc8426a8430b7416d836ca83f007c9b44be58d0643845f2541d80be2cd437f541b80be166403888110a0a) (q (ReplayFast.packedGroup 6 0x2a24203928aaa3b0fdc3dc95f1186a547454c5183955e2bf458391831509581e6258aa6a1c722946348799155a2a0c8718afaa95b0c24a56560188a657e4337959f2c0158163c996051f6e0314b0156058116048c19a9603828e0edab00c66f0fc61f840e294ad2bff0054afec0132b1957ee36e9540abf357842c684592bea0064afbc489097557d622c95f38a6612daaf8c79712e230d43dc928b14d957be04881bd2bdb3c2c31555eba4423822af4c797159e369c56e55e188b2577e29984bc99ab31d43dc44bb8c5606340de817288b310ac66a84bb08b2577cab995e1096255f4af495eb2ba60234af655e98b1a57ac3f195e90dfd57ae2c695251a715786af081c50976577cab995eb19aa10acae086fd0ac60054af6c6eb2bc557ae22c84bb2bc21f8c37e86ff0c3a57a61ee8792abc3116425d95c12bc15796992836aabbf579422c84bb0b1a3f44aef8628abcf3f4437e55e588b212ec66a84252ada4cfcaf095e50dfa158c00a84b8abcb0c2458f808aabc3189caefc3e10e051166aef957d097655ccaf08458abc7004493b55e1abbe55f425d957319aa57845af87e10fc61bfcacf82ab05961e0aaf0d5731a723eb40b9806b27f61bfc39f8458abbf12ecab98cd52bbe07145af80152b39577e25d8cd526c256727d6c59b1f5a0042aeec1bd0112166c312559dab82567425a4399926e31a4352879907322992aedcaf315321a94639951cabb31e5c55390c915e956760379406ab2f0c2437e44bb99aa12ecace9597096253ec0b88966a4ef25a43229276ab2f3354ace95c1267e565c4b355d792d63b044b45277a4ee1f5aaeacb712b56188aae9c0110ab64cfaae8c967267f166c99f55cf8cd63c6c00a80112b9b52649c78974ab97003c4364e1d866e3872ae4c9772b8f34648cecabd15022be456d919d14d1571658287d7132630d43dc8b02ab8717cc2f585f9146957062938489096956fe8f98cc70be5448e8918a78ab3b567422955bd955a2a6419183c8ab770b7c03855b9a0462a6a8cec4c9233920de41b89a8ab63022c228559dab3a1f8cad8866f2b3e1f84a568450ab6f55445518db514b556d62ba85990b3656ce4ba8d0512d556c60488f0b2ad9465e1919196aad355a454b55af80fe2ac25e6cbcd1369567666a959d0b32166cac2808908a156763128623037a3c2c0498450897712ecace94fb2b5b0f7c66e55ab9e16122404652bda57a2a22ad4c38d15395676ace8452ab4f2a9c57b8a7d14ca55eeabd8fd2ab4b121c26f55a3ab3e1e0c3d087f6ab3b12ec66a94fb037a567433787e30fc2567ca56958eab430ebc1b3559f8a5a15caacec4bb2b3716347e88622ab331ba496844bb8976109425c95978b3218a4a92c3df0f2528764528d5e89773354a9284252ada1164212959509762872acac66f0c46564e2cc859b01192876a9f958e897700540088a1d097556462649486ab1f0054ac6c01112cd562e93387ccaa4b023c2128cd52b0a54943145589817a559aac3c98926d156162cc859b0115556e58090090f3225c4639955aab072abc54d89ed1509549625c84bd00322872213c06d00de109a66accd52a4a16347375581880e2a4aabcc21d05bd55ae2038e64aa3f1f5c8068b0099ab547ca92957d00260c0418495790d5e1bfc78594fb2ad605440c587cd0dd6243c009830104020c2419a831f0dfe3352abfc5e109bd33562158cd4aafb07140de8d38aaf7422c8df5579aae6023ca92801b002e53ec0b9956f80da12daa92d51f003655bca9286af2af2004c0b781c50c4e3c2c28484b4aaf30ce4182957785460802abac44d089e004aab7d51f2add55ce18483010dfd55c65438b09153a0e8c5438aff23022c22ab7c01b097212d4357806d0a4e55aeab5956d838a06f4313556b802e004c4878173060218a43c88200aad304a45555567831205ca157c06b055d5596376955eaa5f01fc5574d8395c22bfc6c18ac299ab2c0ca978971115e2a5c66a8aaa996b32d436e551faa3e558e049809108a155860a5814d031e0402a93c3352a4e5544566857715ba4ad45475527aa4e2b32aafc07f155555562bb8adaaaa32a8c2bb8aa0aa7f19bc31355338c8a54caa8fc0930672547c93283e12aa21abc37686df2a7d5546a8f858d003610ac24a95510dca12dc03785270a5a4ca4a8d86230c8a557c1018b052ac2550449b9554aabf163431185630c8a4ca493283d50672557aab0c9950fad557e37286f1012610ac18e87830f460d9458287d7132a557649b955b95e255043528a972aa7083c54055518856554caa886450ab64ca4a995551aa3e163400d95510c455566580900b2aaf31a458192db152d55563528af0aaa7006ca8d95518a0212daa8fc09301225494a8f8456aa7b2c246828ad2aa3f19bc3a5953d2a3d546e337951aaa9f4d4c57a554d8fee1e0aaa5c3b106c9552657a8afd150a2a6c49ec3211279551e585865115bd55163288ad6aa87194456c55419e2a2bc2a9fc257040148d691a8ae0aa7b0ce4773553b8ca22b6aa9cc65115b954de04995358122115aa99cb050fae2654a98cc692a5f1e5c580552d9b4e2b6aa95c36506d60ebc07f55298fae2c12a93cd051601549600d84b8aa470e7ca90c3212301547e3578339003612d4293852d0c4e15941f084e30da20802a8ec8a312e21e5c5358f9715b9) (ReplayFast.packedGroup 6 0xbfc512567f8eb6093c36e4fa98fda3ea43115673892a58eaad1c22306c95466acd94fb2caa16fa7d4c55d1e15347668e8fd299ff3ea4a8c8cff2b4659ccb16806d0a4e5924314919b1faa50fc37e55a38b1a40942128fcaaa335464ad1567d884e0dac1b280cf070a59f45568d27154159f659884432cf7438c4ca4845908a0f1ab3cc3fd079959de2219180aceb51a437f55a3abe6568aaf3c29f0e05568eaf38fa92ce658b4036806f0a4e12e4b2486292cda466c7ea8017287e1c0415585bf01260c64ad1566582c605b4b328070ace759ac7d4567180fe2ab4558966fa01231da5c4cb8917a959b631196550c5159ae7e886f32cd31cf437e5667873200aab32d0df011159864ac8931125e25ac1c99660acc72564498892f12d659862169180abcf3ea439f95e6acbf2b7c57e8d491581597612296538ff646ea99bc321266d3ea624a8fa92ca615d42c685932a7a596e58096598f2e25bc5f1965795b6590464f5655837e5622b29d6491f525946322964f960a2c04b26c79712de2f8c7eb52ed829e27e4976814aac9710cc55356499fa212dc2998622ac8f10cc557564188662aaa7d4d5191f5157861078a9a99ff18bc67f551b8cde19c4aff5299802205ca8c1caaf160e2a141cb842d23053ea61cc8fa91fa212dc25c86f300da01bc29685332812546c94c862302a256240b992030cd6005c00882b10e9a0c641858783046a09dc13c87f11f6e494ca98c1452b8a54c445888c124020c841c395e11feb0fdc7fa55e1955a2a9c54f8aa3155213245ef55c595ea2b0457e8b0715be13241c98bde9f531d147e884b709721fb403694090ce23b5c3c94459914a31a4805900315590e6622c85331f52591c2cc84892c0257bc1cc86af2c92578422b842b2c820fbc1ea84190c561914ae255e18b3210ac408807102d2065c31595e5160a19143eb89932a5b30d42abd62316050f46a968acc87333ea41cc96470b321164af094352c0257bc24384890aae115c37882fb0f2657241e84557889a58ccaed8b990aae0052b24c5992bb6553ab23c39908b214cca8f5643ac861e4ab22c01312cd590e19d96318672259ab06c58d28ea58342f755c9866658c2a8fc6eb096d1f7eaed87df0ac90e66ae48fa90b325804af783990d5e1164a8f8811083259046c78456ac830c0417d82deac7f025c3eb551f87321b7c22c85331f52572424484870b325804af784b12c7e1bb4357842b0c8605a40cb862b2bca1914a8f9570ac7f16642269633002a1554b1ec62b031a190ab00c4890b321c0cab98b1f07c218ac0e29600ac772b3456d938f1601576e226866f00290e66ae484891f521164af094352c6e5724af08459286a18bc2d985b90c62121c24485991f5210ac24a95ef073254ccaa7d5250c550e662cc8019085611347cc9633002a076c091877b0eee155464b862b0de655041f083d505be080c1408223028e576caa7839926a6261cb1cccf3152558de1508702ac6b159400a5633889a113c00a866f0e961592b16c6ed096d583633491f2abeb115caf7c1c52bdd57b63c9833b06723f62a90ca9715f254845405571953a0c84ab855c988b258343178fa92bea1abcae494350b1a1fdcb198457012205bc0e2962d2bd958ce049959f295958c619c822eac5b0a843c986ff0ed60f42ae4d5f50dda1164b068fa9286a58ac7d484592c3a583422795f5009e18c40ed85b90a661abcaf283b9029e58b458086df092a5724805562f95be2a6c7cb8a6cac5b16343358a291a4a17b27cdc66f0eaa3e6ab15c2a12c531cfc37f4f998cd63e62af2c3332bc9589e4b89625986a588e6798a96ac43204420c911087a30f741e882dea5ab01fc5398ab115122a7c5548aa314b608fc32892d4ac3f006c25d8b5f038a0052b0ec5b31a0d3ea67d48452abf3362455155b180fe50127d4d5b12bf21164b0586eb1f51582e30987e30df954765568e1b15313ea622c95b109763ea4ab9960d0b7216cc317960b2c3a10ac22892612a3a06dc0a3828502915876ad895730856013ca8e83b924c2052ab05c4592b6212ecb06858d2ae657dc22844bb8b3212ea606cc0d12e958161cb9180abef1e4c7e3833701113ea6ad8957308b2164c3c984bb1a0e16cca1a85ed038203147d4803c8977006428884baab6356c422955c795a62a746948a6eab6357e4ad884b1090e006c00c95f7038a116430886af0a66125433587e10fc619bc3c9890f067a1b740058643032e06641b696050dde0ecc5668adb1b4e571c4825605870a2c043cf960b12e2418458155b188a61164b06862f0b6616e431895f92bee184433587e10f2656c437787ad009e0714929960508a156c60e296171f6e0cd4ad8561195a215dc56f55cf8116573aafbc4592c2200642cc95f6abd33bbc63495e8ac37261c4c08c6917c61e5c3ea8b08ac33065c0cc836aac2f2c043cb8971186a2c0c54b8e1b15555856551810b14b5584e18487e4ac231164afc960d0d5e5842b04d60923055846a1a862f0c621634af7845101260c0417d8f0b05be18ac2118fb702e5583e76b862aac1b341c22c560b954255446824c0d981a369ab04c7b921c6261aa93d527040158062b18014abf3580422c95f90c26565c0e284509f530a7c7d48012916b0ff470d88b5078d5476a8e8aaf160e2a6c53683f125155476a8e8a5b155a)))) (q (q (ReplayFast.packedGroup 6 0x2be44e88adb157a3b8c8908d49237602dc3fd56f78c461894293816900e159beb378b00ad033cb4ad98e6f2b663cb4aea89c72ba13e7679683992dee3e74615968106720aa4009970782de0fb2b35c6e72cd55c16ad98f2d28fa10643e65681adee5a0436f8f2d2b6610947e89649267e1bf4322896b12c625a43999703871a31dab40cf9d07325a043a78f4509bd5c0632295d31a2652a4822938922e15bf61f79552adef56cc79696f72df95bfe2af85630db95bf636f84b8adf70ce4abb825100255bdeb7b94faadf30a7410056f782e258c6b188792ab671634ad984b8adeb2bdc543893d153956ce37595b2ade72bfc5438ac315c21184537555396022a5c578955324a95b9e139830aabc3578454255b38b3616342ba84952b66164c2c695c11e5a1254b7356f183ae299a9bdc2a907d946765238a0f157a2be44e88a6915024dec8ce56ef8b1a3aaab76c21924355bae63b8968884b10942c68eab1e595ba65828dff160110967968333084a12e477386eb0bf9109621284b8adcf4ca4b1d56e5a76a2d1a212c6eb1e5a0e642128333092a5b9424a96e72bda58eab73c5932c755b9699495b50f2555deabb8012adc71cfca8744258666149c21293250d5e0f9462f95e502e218fc150829d2b553f3e0498fceadc32c14a049656adbf1634b3685beadbb265467856db8b1a59b4a7d8f0b2da30244ac456bda81257e2aaad55515995026b5e899a9e5b5b4422c858d1fa212dcb24806d28123cb47ea56d995de29fc4f68a94adaf10b455556d5912a5b4e59b8c0eada312e422cc6eb08b158261b58365076603fa67fc7910c52466c76b445988b233fc3178d0699ff33fc36f96089d4b2afc5848add2ce23a9464f56cf98965b364c396cb914a303ab64c9712d8f30d4ace5131a262060ab62caad1a6334c462556c38e665a1ab31c3a318ed5966b0c8642ac1333fcb2c8aad160e1bb454183f7071e10b4b044c0f847e303ab2cc45919fe341c2dc86af0dda460c3cb8971186a3724ace836b06da0cdcb31559d8f7255961fb8407151153f666a8b029c4b348c66a445999fe1b7c7128b0108b2389467f959d0f9a53f425992212ac953f635784952b8212d43768d4129fa59642c986230c8a59eaa7ecaff150e0ea4b6185932cda489ca7e9180ad872b4c9c78ae09c4b389436f8cfe9c4b33fc22c959d0dda1f1c3e683ef0d5e12543b38fcb0dfe149c28795c105260b3c910858d1fd6062c0ca862511de19147128aad16122a642198323108a3f4a712d00b12ee25bc4bd8d1916fe332440a914100fe2a7c5398aa915622a2471285f714b65b0621c8fb49c4b2ac44da86450cfe2a8c0ce8d49238a448426487890b061cd471286caab3b116467f959d0dbe1bb45808b052d7f5afc57c567bad7e2aa453f968f08860e5cb3d56bf955659dc54056bd902a5aee5558b03150246fc53456b988662a7ab5bc55f09c15ac6b588b08ad6b0fbcb59c0cf06d55ac65588ead16155abe061803c9837164c60d56ada23254f2b51c433155159c6a9c8b08acb72f8cb2b8b04a233446456955bbacb62c12aced5bb19fe56742c6806908b21bb4acf96a2ab7733fcace858d00d212cc22c86af2b3e1bb436f808f04ae16348cd87f72cfa1ccc3b586fb2b7634e4322866d2ce156ee0b695bb0112108c19a8200ad475a8c3fb967cad471ccc3a1943f280a52a48b8916b16620ea4602567da9e21bfab38d6712bf226546758de918d21e5c55f8afb238a2b72b38cb09150e1e5c1d496a312dd57e659895f8ab3b33fc37686df08b21abc24a95c1096a567437e87030e661d04a3481ff233615d42c9953d2cfa01fcb539670ab7759940b186fb2b755aae2fb8a350be501a62878068acef0ca41cb9676ad5351a410040678a1e019ab53c65115455a966258ab0ad4731dc57f8ae1158613248e156679d5a2ac222ccd8d08b1598631286290cde3c2aa93c3cd078e06a40ad43bb809a0eec143546b95b236d45334ff39fe62b6a176c3cd05da0f2222cc4590ce2599aa16c01102ce5a140384bcb979626c27fac4c9238625ba22ccff519fe1cfc37f82932a4e163459996750dda013c36f86af073212543c9802b1e8a0c7c3229661015202fc19b80c5002216fc1dc82e12d0a18048c181451fd607240bc942d155a2a0c57d8a99071e08fc2168d5708b22302a16d00b201225c44bb896f12f231e44578d19166e33244949141224651ac4da89f3153e29cc544912121524b8c97d942d164d51ae1fb946a9feb549c2c694fb02a21e4c18f8b010f2e25c44578b031fea2aaab50cb7f1ae55a7e1dc8144acc70e1418f83b9066a598ab4ec4c91ae5448e551842d2245549e1cc84952a4e15d42cd969d00ca5a7c3ab96752b095a7e8b580131a0a25d2b4ec5932ce55a6e5658ac51a922acaae7c06b02ce022c1555527aa4e2cccae756999d5a2a82ae7c73f2cea5672a93ccff2d321abc1cc84950f263ea43378f0b0c520324ae781fd03fe549aae7c66f2b9d549ea938b02ad3319acae08622a94352841095293a5261e5ab4bca251fca2852b4ac0bb007927d61de89f4ad271bf41818702ad232cc4553568f9fa62aa2b45c29b2d16022ab46c75720015a2e1258200a4f749ec5495689842e0802b43caaf16622c2ab42c75705361bfab41c16d01115a067a88f9d249619c43ee91ed0dfe) (ReplayFast.packedGroup 6 0x599c33886452d5a1f4caf48994accf303413c86132d26019c00a86710c5e2d0ca1a82cd059e0a84aae85b9163e1ccc322873d2c3a0db41c291d5a3aa2c1c63b8b0aa3ab4754b338b08a3ab33c463b8995157e2bec8ea8adcac3b58745838a9b2e062c2ab0ed59d130e26046348be30f2e1f4c5844c0d84f20e647968c0d0a6612d430a94351f3a489419d89669f3b0ce414e83ec981b09e41cc8f2d2c3a10943098611092a3e741bb833b27de1c0c4b58fd9071a0a8400e943518190dde308879284f30ddc2cc848904f2188aa43caaf15822bf456f8ad10992194419494869fab3f5454d56618bf64cbaaaec6690cda00527eacac115a22a1457a8ecd14d933fe6788b0484f309e4b458377091201a4aae82790de21bac2cc801b00325be425e806d00de109c67f8fd5045a5984b04955eadf30e641bb848904f201a4aae86f12df217ec2fa87a12dc25c0633786710fce1d3400a56f984f20ddc2cc848900d255743759518ad171fd43e355c98666499c582555d86ee12242cc82792336562c03484952aba2c12ac5c66f14820052aaec6e50de21bac3228eab24cd54c655c8ac915ae56445775267aaba5b7213cc3770912166413c8622862b20545818a69152e31d4b208fb485632af454083ad14d109e61bb84890b32006418a82790c52466cac54279ad1619bc1bb85990912466c00a866b003601a418a80190c523f5403582b1030e01b4933966d090e0e64ae4874d02a212f4b7c86e706320c2c11a827304ee09e41b695072a615be637986dd046a541c580804f0f2e25c44b78c35166e54643008793028a0c7c1c28cd525c15bde63a8e64ad0310b455355c98e9a006c36f86ed0fce1de4ae4567bacf6574655691c7160d572612a830aab672a341078a76a8b71f34256945aa477574455e431586ee1664244862902d201a4b45866b233619bc00a96f7090e0e6424a874d062a1b7417f963b0dce30f424485990c5205a4256807124760fbc9929552a4775724a4243158c8a5a04b7b874d095a1bcc0388315247656cab7bc495096258eab45c377091201a4b4556eba64a0f92ae4d5c907c908be00d822f0c8a125403882b505be0a6400a853b2a662c14580879712ee25bc6348d1917c645043e982f513a22c0c55e873912aa46eab45c6452dd15a0658095d5957a3834ae8cacd15f22b6cadfc5771a9156ce14c96e705bd510eaa08645092a19a45828b012a661e5c5818971226231ccb848af10d4a082454b44b984a65bfa225c5550ac61e0a034c599233601a4b49801486ef56cc79684b908963cb425c95b306ee271c314923b87b21e4a520c7f31e6912e61bb95b31e5a0e6425c95d52dee0ce4a2144b9938e39bcae84377ab663cb4520837708972e4c3c9437787323cb47ce8a4106ee56cc79686eb1fa212e431483db0e021cfc3b3923b08953b86770870294830e647968f4906ee1f3422589af8fe626ba225c3770dd63cb47e8933f0de21094046808b2b6659248cd970086ef0e64796968106ee3e7432295b3084a112c520962d0a4e4cfc314896b12c60f6c1c687010e661cfcb754f9da652187c5c4444b88960ddc32296811f3a56cc7968425073212547a48a412c5a145c293933f23361f344b5896311762474045895912ca25b44a6808d071a1a343cc897112ee25bc6398c351a322dfc5f18b3719921a8438595bf12d219aca4c84c91dc644845ef84ef0ad62e12adfc3210d1a247445d80311dbe4ed496792fd905a3df44104fcdadc6543c70194a89e930ce47a44a419f3a1bcc225c6ed0d5e0ddcb408f9d2b663cb42128399148243fc225833905523d5c100444b80d256fc270864525fa187cae083e706764fbc4b5803d006222ec48e8959126225a44b2896d2012402c93b823f089611246348c770e6a20b47e68b1912c246ec10583aca5fb4cfc8cd86fd25fa25ac4b189690e66598aadfc6450e7e19c433587f92cea00744b5895912622594264879712ee25bc5bf8cc91ae61e246a44a4186ee5a04ad98f2d084a0e6452095bf0c3e2e2432287931cff0cec1eb896b12d2402473f86feab7f18a49bdc3db0e052906ad980691e5a1cfc33887f90dfe59d40458a410f252e2619c937a8ff319c419d8171260a574a1bbd5b30c46149cb168377084a5a0479695b328fa0a84312816f0c46143c7ce8399092a1fe41f286ff2b925c3a3fccb7117260b643fc8ff71fce004a3fcc96b12c625344ac89312016083c5c44377884a5a04b828f2d2b6651f4150862502de188c2878b711f3a0e6435786ff0e665be4ae087f907ca0b7c19c93ef061a0c54adf896b12b225b44b28393003a1e6420384c912ee25bc4bd8b7f199220543668f8106ee11a23fcc25b0c46143c312816f28fa0a8437f8f7f0e660ad45b883ef17265a2cb44916b1462344c018896514520e7c3cc801d12ee25bc264925516fe33247c086c7021e1fe2b7ccf2d2d0256cca3e82a10dfe1abcb7c970f8ed60b7ab7cd6811e5a56cc311850f0c4a05bca3e82a10dfe3dfc35784252e0a2dc41f78b932df225ac4b1896d12620e6c61d4e3785ea283c387843d1c6d5c360ea8e72ae17092c1855131aa821e5c4b8897712de25e46398d1917c624a48a08af10fa61a849a982f50e1600945078adb22622af2b84cb030f2e25c44bb896f18d230d468c8cc90f6e4504578870b141e)) (q (ReplayFast.packedGroup 6 0x25dc5bf899d16861bfc381873317ce10ac77b963502de1e441f656358a12267477b816f0c4a58d48c686429def28c40098011293224c477b8964acf71d0c79b566f8dda019c3cb896f17c659bcb2886b9133a1bfc39987431d8e26742c9963502de4a7ab37c6ed00ce59bc35c56738232180ab37c5932ca2267437f87330e861f54215929f02de1894b35cfb307d14f169e2822aaccf29142f9529f802a47cc94f56518a1e1d0437e440d881a1ee2b27c5bb0b8603e430056438e6e20b2b1ed225286958d669c83e905b250d2b0ec50b0119585e2858014a40f01bc90355eb960a57ac580560d8ca20072af5c6ed2bd657226aacd5529e157ae2c986ed1d565562af4c62b0a524c94aefcc5f07d60c0415655cd9002221261fcafb159e2a0c55f8a9914d60e24190823f187d5486215952085632a0411f82b0ab9310e457c8abd15b62a0426483a90f3a46044bb878b2d4156ee96d8b029e5b2bf45428b072a462a6a25ec3932a41109616c84288733258c4ac896b2a4624c213cc2d907d1019e0d986e50732019c01582788567166400a816f0c5509e613c84250c5e14cc15984bc884b06cc033827905661094796966b2b755716221961aab7714cc8ed8599091218ac0c69203003205cc60d95ba884b10942c68067036609e429982b323b616cc2f58399286a16e4632966b0dce2c14aab8a83160e2b7454c930319f1555eaab8796ab3f551467842b38dbe06ce0d982b32bbe09e2933c407153139063288ac4981b063431544598c9e2e12159c1b304f2499c60684590d5e006c2448811003218d42cc80670c5605cc04782b31c822d0c704c2cf0f910ace35782b30a663824af594850015556e2219226aa67013cb4f5267981a116424485990366019c13c85332c794756b628b089f3b45ac00995cc981b1abc0d9806704f214ccae084b50b32121c315818d02de01c4606841922221ddc3b391d5290930360d9842584f214ccae08067096a1664b1e43cd847e29da0d9c067073200ac212806704f214cc37591db28ea547c00c86f1009e3f4431794350b7218c42d9858d0732125431583cd181a480c0b981b32a6530366328c0d16093196af28333059a5baa606cadb0ca2499a1e6c4250dd63f442c680670c56054413c853323b651d4378804f2a3e18bca1a85b90c6216cc58f8b432d2658dc399874105260b3c1668015240606cc0a38c6506d60db41c283cd15be2c2c3288c0c879b0c7c1e68f9d132a264c4528de9224644c4aad8c351d36581aaadca7f15fe10e491e4f9dabf23e721e6c7b913022f8c45695f9079a2ac2632d52f2b5e567463295f8a43310b45574b918e7e2c7a212c399084a019c015442584f216cc2c680670a6610945c891db0bd5475614c96349723109413c94350b66163403384b11e5a2e44b1b96429b83010401e85f0972329142f5442584f218bc5c894350b7214cc24a84251b8255045818b010f2e25c461a8cd515e24d4c1018cf32bca2a5a6e0c489163e2d0cb1b8733059e0b346e0836d070a4754b388b1312e225bc61a8be32d0e57e4b524f9d87ee2ac26e0d61d2ce21e5c4b8896f186a2f8cace95f91615109613c8b910a660e6424a8f2d084a58b4aad9435054237025c8c2790b1a0e6437684b11e5a10945c896431b8350d4381861b1f3a48941f4833b1cfe00743288968972312c4a1a858d0542590a308c6e1097908be167870280cf08bc13c86150c2618442998399092a1bac37886e52a3e476c25e804f003216cc31885b9286a18bc5c880670cda583470787932d264864aaf811d24a6370290cc299066655241f483ef15e21ee454b898715020e24107921897231fccb80406784f208bc3758533097a18bca1a85b90c6216cca8f80190de2013c3728615073212540338b911f92494ca99c1472dc12e4632295c92449019e13c822f0dd614cc25e94350b7216cc378804f2a3e1b943098645092a2c7c5a180671f961ccc15082cf059a19fc0e181b9028e2e441b68385181a2bdc5618aff150e2ac49138a6f2737011473e4c0dabf226544cc88a519d637a44949123181a44c654f8a75181e2aea606d1c52de21a125c8d5af00fe57e454f8aa327362aa2117d5e9226219ac1cc82790c2a08bc4088c0d2aba2e44b285443ada625ba5c8c419172108be13c8533045e12f489886692b3e57a43358c0d2aba09e4299822f0c86066430a864507321bb436f94432cf65ac2a21c66b07d20bdc181954ca26308bcaf4967286a3051c1de422f845e09e42d98c0d2bd2121c32283511f32593a1a8d5e904f218bc1178c0d096250d42dc86310b660064308864524a61e4cb0b8fc928860d440a49130a887510c373804f028e44c2a21c6f304460db41d7913196021e5c4b88c3519aa30e66e68a6c845f09e42d98c0d2bd2121c322822f1f325ba2117c39904f21854a1a9225066618bc60684b12bd208bca8d874d062e0a6418583e9046a0fbcaa986e716021e5c61c95c4845f30341cc82790c2a50d491283330c5e12c4af484870036191424a8b052a6608bc04791310dce510a898cb0516062c048988e5ca8871bcc12986dd0e6659ba117c2790c5e50d433f822f05aa1fdc225422f84f218bc1cc8615286a48941998631181a12c4af4853307d20b2ca2186bd0dce08baaf4cc0d04f2184c24a8b1f00ce5a4c399955d002a) (q (ReplayFast.packedGroup 6 0x2044a3e55158a1214e29b3c31126cd47d629187b49c03125470081b2a1af208c45c90d7164d353e1668d4ea3034e3433d502d8cae44ba748c4a70e121a8223fc54b0b9211fc2684619820604ca1bbce91161218643bd91810e320ddc35c8ab104063f348168a9ca3033a4458250e381e64b027e6cfcd0452204487f4fcd85b21c6411092210a12501a7c0cb3115413a4630c877b0e460ddc7488f810d7208a41108811280e43fc28492209f032c0430c872306ee1bb4b5f4e918c321c8c1bb86ed0ef6557c39186b92d0e1f1c88882d9102130fe315818d0e35305634986c6962b163458a4a0d89923a447c046198c321dec61f8711141a305435c82290442501c288948912d23b462cd8792982b2c2c55886ed0e221dec54e832307fa1ae45848a87153a0e8c1018c14941b30fc38886190ef6283435c82290442501c2888fcd1da225aa7e6c77b141a30fc38886b90452186411086ed280e14447e690e32cee3b4449850e3a8ee3a9c4ac4ff58b1a03ecaf54fcd925e3b462cd8ea6941b186461f87110dda28345838a99155a0c8c1fe84431da22a0c1c490e29da322c44ca83c70faa0a4c7684a0d8c3230fc38886ed0ef628326aac3fd06460f1a5e5c83116f31a549244b0d847a2c32506d00b12de2f8c5068b79155128365068b3096f34cdc804900b12e231e45e5896f166e25dc5bf89f3145629cc544823f23020dfc2248b79141b1ccc5064b7998ee1b2479486cd149a1a4c3fe80ab16f20d2a61fcb050c321bb4b5f8b008ef71aac0d946ad87d61be499f86290f2216641f583e70552575a30cc3770d5a1c443768725196e5564af2932701ea0ef2212c43916110e66a1a8d3885630e641bb80670d720ac41108425089a113c30c8769aba62dc230cd16b2971109603386b905620884114833307320ddc21293250ed21ddc29c86191f9a0fb230cd3250a0208840b8816f07b618623b4c3770ed20fb41568d552b0a1494314476982e205bc1ed916b0c331bb412a94b90e9a022c18585050ef647d2212c3331f9a0f92158c0670d72080c1cc86ed06ee267430c822b002e0ce43b48ff5084a05a4a8a83ed0fc2113c3c98d390772164c091948f056230fa93bc32115165a745384ff58456005c4ce9277089a0f547fa831d2a7e1d2c2a88782a4ef0ce41f6816908491da619c80672d3e0fac3bb81690f2601c431085388c331bb44ce820306ee0b4c16c821f26a209548b58ff504f200ac30c81bf0fba0c2c3b48d13208a3c6c20392769feb10ac226844f1fe945aeb0e95949feb28c48b591712a46344a30cc99d26a209e401581bf0c8a112c3358f350fce28c48b59171002a526439983970f3a3fd44b244bd8cde4f821ccc6ed06ee019c35c84bd0ece0e641998229044250d4b50836306ba1864b19844d089e1e4c2ba85990b26166ca3b959312ca00f4498801d291e118495c563386660fb430a87eca0cb2b042648ade85630ac457c461986663f321ccc6ed133a0e64115943506723ecc30c83ea87331bb44ce82d9043e481cb4593510b1a10ac3f0844d089e0e643c9801507be142c31544bd80ce1ae4376837720ca08a411096a1264a14bc2948d55097a1134227831d0f062e6c3a596332b1912f619984bd07d95a8619986192bbd41963768377133a419411594351f665a7e19c83eb07ca05a4226957500e20c743a585710f054196376899d06ee0b4c16c821f240e4d44b45842b089a113c1cc80150e96142c3c1855320c95a2e13c84bd8c2a00aa1bbc06706ee12f435c95c92a425a1e37687672c43267437f5521ac421f1a25ecb0516021bb403383770d7257244ce84bd0672087c0fa88110f8e1f343bb87670ef2106c03885390a02548421583d52d0e18743c956878c4a164c805966312dd548619c83ed061605bc00944bd8dda0ddc03386b92b9240244ce822b05b21f349a884bd0c2a548413c535186764d42ae4ccbb0452204225ec06706ee1ae4376822b05b244443bb876712ce57243b4842b09791da611582d3133a09e40b78768ab93142c2b284d72b9159be2159663aa763152aebc42b2bad57aea1a85c2abd30ccc0b895e916e155c62cc950b8c4a188c0b4850500e149de92a89629f9b0ab4ac287929cff05c45b8922507ce18aca1a819917cf14a4321476984aa0c2c00a437780ce1bb4af583772ca259eca54966f2ca259eca54816f0ed22e2473f4769885655c21bbd5eb2cf65944376806717ce1da4b1a816f038a2e247e6833318be48941bb4fcd838a39fe35c8279933a09e4115476997ce57ac37680671cfe0ccc35c822904423f347c68377882a4c94a8785090ed20ddc29c4fcd8c8a59ecb288015002249dc215879712de2f8c7e68169082a317a73fd67b2ca228243228b430dfe1c0c399861f2a16071494b8b891cfe0fb2a85c64500260044689966312612f9eaf5967b2ca21bb40338be72c6a542cb37c3330d720884b37550baca259ecb1a86b902de080c4ce8b430e065a1c284822b00e25a2c19c8b892a2a51fca8581b72a6630fab45c99d2d0e08ac038833903320faab43c2d9043e0fac19d896aac6b00448b54be7abd6019c5f386b904420ccc77b96352cdf1e4c2cc859b011158d6b3d83332ca228c400a8011293225943cb896f19921e4c2ba86511a913bde2c98eaa97cf57acb3d96510dda019cb3787970d72) (ReplayFast.packedGroup 6 0x44ce3c6857d2522078c0f28dfb0fa21cdc1e783c7104e05fc899543f8b1a50d41cc86230a1218fc9604be18f2e09f48648be08c4359443108012a1bb065cb0c827f06cd3dde1018f769acb006ca4f4be1936a27cc515968b155118863a1967487f709f41bb95d900d60ad4033827d2e1250fc2c6862115fa2b04aa3868d0ca2195432b879712e225dc4b7897b18f234645bf8be3166e20546d28be1153635944b680a9155e0c8c5278a1713b2591c598838d06f6410c39b83fb0d8a2cac593849921ba208a6b2d0df0e66591c3ea4be18446535c5368be112da0cdc079836b2c8e0e4c6b24da58a22124c6d28fe097c35b0c86f462184fa50fc15a970917c21e5c4b8897712de30d45bf8be30f721ed438486550cae188470d8401152a289c4d889ef2dc918864da8a8913e628ac3108aa897c3088c3cb8971186a372470e858d063601ac033972d0a22124c7f084bf0e6654445f08b12a87f01ac15a827d0c8a5c2412d92070f2e25c44b788af17c62cdca1f89d9142e293c57e8ac115a2551c557868d26b6194432a86570b2618943118151240629142f886032c8e04941948b3100520f3c821886503ca0e34948543f8f2e25c461a920726c25c2418d806f2e5a166c312862302da143ca1f973aae5b372493696d3842e0a7c16f494f93b2285c57e8ac115a22a6c34684a526b61e5c682820912e225dc2be857b100243045f78dcf1a32253c40c85ab0e1e0374b965639808e13dab06c511134154466258aa8a7d7312c54f53df866e5b4a936cc4b125d09f6322837704fa1c1c38b947f0f2e25c46398c351dfa498e57a912f95fa2b049f58ad09d6b370c549427d86ee09f457a97090f2e25c44b78c3517c63ad4b1c505b8a124ca275acaf50c8a0a0cb9495450f72164c1f7947d1d6a0aa4153894d02e218ac62393db1cff14240cb807084fb1914b84827d28fe5ca473f8afd1b862a5273fc64528fe0a8473f833921be5cc4b444e7f8c8a51fcb94831b054201bc15a858d0506416c0b8833b1cfe4d4431582d90a1e1fdc2b994ad27b603b412c83baa0b7258c01888bb123a25b432a86570f2e25c44bb896f186a574c5bf8be30c433df4b72427d8f2e25c46398bef186a09f455d8acb15fa12943dc85a30b560fbc067905b04060d149b28a9484fb5c241bb86450f2e25c46398bef186a25dc5bf93df12de2f8c141827d225e51f431082a924c518863c886ff0e061ccc31087d508560fb2897c79712ee2dfc346955f12e231cc655896f17c630d45f78645050649b415482a724c6544432185090c5605c44b1897512ca24744b6838d0caa195c9ad93b52426082489752638b26166c9319546aa23065c0b4862b0a1e5ccc9edc33b1cfe4f6c008526d8c8a0a0c93697370c8549b60bc8169033246341f5935108560ce4b28967b0112544213ed7090c8a1e5c4b88c7317de30d44bb8b7f27be0a0c13e8b7128fa164cb9c82a92c190a0e28896512cf60aca13ed7090f2e25dc5bf897118e619145f78c3527be49b43b5827d05065cd4b9ec06d2a1d5cd60389325032e0db29fbd3f700e13ad619993e507ca14242158eb50e0149b6b84879712ee2dfc4b88c730c8a2fbc61a93df2e720aa4b9a859b24da25d2b9ac2a705521fdcb84879712ee2dfc346955f12e231cc655864517de30d49ef973d0a1214bc31587830e825cd2b9ec0712e7a56d60b4862aa4db166c93695b4ae7b143c37d973b8ae65532b9cd3e52e6f1424381573582e205bc822891d2d154f9619993e500e14f7e903972926c22dc49ef8abb15962bf454a84a50b461ee42d5834520b54f7e15097330672437cb44873327bd5cce4b18cf312d95cc63998235072624fab97d67b00255cb6023852109ed5cae16f93510406085c9ad8964ae53104c18d82a104460b7a356c333264a1ab2b93c3a71afd5c968708683104614fc343c8f70d0d5c8e19088caae433fdca5e896aae3f164c0b8833b1cfe311c1f6866d054e00427fbc3391fed5c6e541971b15e55c7619d8e7eae372a641078b0724ce0292b8cc43b23015c5e39a84cf0d8d5c565b28a6a9287250c4ca4687964e15bc0e78686ae274ca40b8896a9d8f5ac47638a4b142627543998737164e208c0bc80710c86437c5b8896aa41b1c249068e90ae23228c607570fa3222c8c38e570986ee1bcaa3fd43528fd5c1614f9578ae073fd403857018136027423755679a724d8487192c12cca559ab7cc07f154d45c60089170a68f20442d286850d060ad49a356ad8d0a1a0c017882d11ea15bc25385210d41545eb568f872a2d5bc691087ccadd732cc83a87d6adc323d42b756d3817a0daab62d1bd20e95afe17b8700ad634c9419996ad87ce0f940b495eaad4330d4ae99180a9931c4ca9182a108322d0c9a889590672594498d94c907d540b632b8655164e20fc4bd881512de2f8c4b88bef251240b402c80032d3e038488252898faa1cdc593882d1046222c1899288ad3f25e4494897118e6075c9b5868b0a3e47fab45c97112ee25bc61a95d316fe2f8c3da93b50e1658cab43c56f0d1559de04f809b0d1558ce32a8657164e4e34411423d847a1cdc6fd561d813a026411f826aabd70a8403855d792e230d49c655d3986a4b32aafc039006e1b2aaaccc0f154d54fe3899523054210645a19351129a0ce47a496512cf60fac0de8012aa47))))) (q (q (q (ReplayFast.packedGroup 6 0x121448689930fa61f5c399894f17c33f4c556494f88562b3c5838abf04c256fc3838add2e3e5c82242c4a50d1a31cc61a8bb11d22484c7be82091042209469d90c109fe245c19388010986121233dcb07159e19ec8e38aac8cf72c1c55f867b121a264c3e987d70e6610acb5887152e4256fcb8f8adc8cf72afc3468edf094a31cc5f78c3517623a443508203058e19ec4cc89290f721a142d583ef019e0db40eb83af14d519ee5258a1313aa1f4c3eb8737230109f60e983772e12096c13e8d2b0cf62f84695868d129e427c9198aa1256a2a329f3c20905d948ce3468edf094a4d6c3cb802512e225dc4b78c7317de30d4ae98d1916fe2f8c5a291412abe1f5c3858d1d2d8a2a2284fc9b913ee28bc54f8a8b0f2e25c44b78c352ba62f8c8d48f7d2dd534ae52189cd15762bbc5658afd152a1e5c4b8897712de31cc5f78c351a322f8c9098f7d0fa61f5c17a8d2b1042255439c854d0a864f9a695cd7d0f124e2a33dc67b15722bd4564879712e225bc61a8be319921f4c3eb873308563fdcadf8ad72e3e25342888efd0df919ee12d868d0cf6253e5608ad115364d6c108894e8cf71a343cb897112ee25bc4bc8c6918e630d4ae98b7f17c624a465593b52abe32cc3eb8f231a56427c5468ebf242619ea84fcbe30fae32cc639868d26b62d1416396a09a575ab45594d1d9efa082441090c110ca0eee1a185a684fb074c1bb83bb04fa285c5278afd15ea2b045688d2b155e1a3476f935b0f2e0b1c4b7897917c624a43eb915d1232111e854870e84fb0eec0e9837717c209f45218a0b139a2aec554879712e225bc4bc8c3517c624a48d487d30fae0bd422381830f712f8668e8aa684fb0eec0e9868d17c23b7c3cb897112ee25bc4bc8c73186a574c5bf8be3125232ac9da955f0fae3c8c13e8aa11aab46a4b62427d8fae31cc346827d16892f861dd81d3238e2a7a50ec02f0d090eeeb84943f03a61e5c4b78be30fa61f5c399842b2e7a5ac213ec70b2d41074e13e8b0104fa2c1c1bb8af315f61a34322970917c216340e98a9907762ab41918a1d286a0e649b0862302a21424287807102c6059cb1a896b0e860c64152970b0c4210ac38394cc943b2ab454c837715e62bec3468abf2a3a261c49b8d7d130222b44c388990cae195415a8afb1496284c4ea952b06460ff42218d331e42355439b817d01020d34444914e87772a64583864528fe1c5c18d806705063b1c1f782d9064210941c392db143a226445288cb0b960d249568add019e08d48bd83ba83a72f842c6864506ee074ca1a93610c465924284970283a709f4b84864517c248cc5568b0706ee2bcc57d868d157e292c50989d5056a1c5c18d80672ce2195432b94d714d6427c4c3898b126e24a46be952b03a6571434587330ace5532a95c82120ea20b439b961aa13f4b348de86570caa292c50989d5213e20844ca882d1bd21cdc1238dfaa46750fca3f4be184fa2c1c1bb8af315f61a3455f8acf094a2f84a958a992c86484c3859232ac8727545098a4b155a0c8c3469643130e24dc77788cb1afa2ec42be857b0412200441280df1d9d590e70d8aacaa5709f45f08aad159e2c1cb848abf06ee2bcc57d8a4b1426275412d8605067e0f2e252868d241a0984385952b213e261c4c089371dde37a445683caaa5712943468995132624dc7778de9115e0f2e5d883cb0b454ece3998d3287974a442bd81e303ca37ec3e8854f079606ac8994be184fa2b3c5838abf06ee2bcc57d8a4b142627545f08a991683129434686550cae483413093b30e16261c49b8eef16814ece34692131efa20844168737293e25044c993b2a93f12946398bef168135c62d585a301be35c25f0c27d159e2c1c55f837715e62bec5f0870704c12f86199827d157e0ddc5798acf094a2c1c57d868d241a09843858be1132a264c49b8eef186a2ec42d587b904065ad2a1fc7172e51427e32a8657237a5b1441096430fa93b1e15093512da625aa5f0c645050659c432a86570b263b1c28497130c5509f61bb827d15e209f45818be104fa0ddcb84909f0f2d4bf62c685baa25f104c111833306c9427eaa0897118e6380484f8971186a2aac89791a98e1646a2897c96f17c625dc5bf8971186a291c50789d115f22aacae993b50caa195c8de8b46a13f25bc5f1897716fe25c461a858d0c8a291c50789d115f2574c9da912f286a0e645b886232a1605a40b7896700e2140400983190496427c54b921325f9427e4b88c3504b6086496080cf01f2013414383850e3a427a897d12f056a25bc5f1897716fe25c461a8a47141e274457c8a972ba64ed497ec6550cae4bf2897c06f056a096c11195e5264e033c07c8385213f25ec40a897918de25bc5f18971148e283c4e88af9087229a4ae98c61251206bc84f4be184fa0ddc5f08af09a5734ac8974be184fa1e5c5818971159a2fbc6628a47141e5a2c57c43fb96e201ac1998413044654aa13ec37704fa1c1c1fd8e8515e90fee13e8f8b0e2e1c1c322837707f61634a1a83990c4606247e892c087f71e5c4b88c73186a1ed4897427d87f609f41bb95d887f70fec033827d0c8a5c2412d943f17c22bf45608ad10d1a4d6c3cb897118e644bc163949f067e253aa4fcad115822bf4346935b0f2e25c4639912f058e25dc5bf88af094a2abc5278a1713b2181432a86571a0a) (ReplayFast.packedGroup 6 0x1d9c37f41b18686349a061c1b12a720ddc0d88af315f606cc32287132e12164c2c493610c4a188c2848a45204a1d9cb32862112d6030c2f94589957e191413e8acf094a292c50989d504b6181440882b50caa195c23f8aad0b12110c34687d5132a264c49b8eef1bd222bc35285ab0b4637ec058878d0af644cc0f18803068a037c43191128b131914408827d159e2afc32b8655056a18cc34684a51496284c4ea87130f66096c39987d10e6e437c413880b01022c9c431884312a6222444983130b1222c445989371dde24a435286a10b56168c38780b1212601649b582091443075c070458988fe2ab415a8abf04fa2b3c2528a1313aa18142c48a9906460fc44a783c7117e0a5400183f1232e11b40ea815a929f31cc48b8fdb0d49162623f8aad0b26181491094ff04465214149829b06520f3c1e3815107ea311c315815b2c6a1444054808888ff0c6c389828308323b1a0d8c3770366191413e871300ce5c240d88ac92a8a2ae43cb897b102a25bc5f18971115e2fbc5778a07147e272432285c70b2654fc5538655129e20442c482b50f121a4c34a85a51a0a128423f87d522ba44b483a447f8e261ccca5e847e929f19142c9953f154e1c4c31185092de22a4c4a787d12d21162632285932a7e2a9c2e3879712f620544b78be312ee2dfc31a8da52d2211fe40882b50cae19545038a3f0e26096c39987d10e6e437c040894d11260c4c23f8a93090b0fc41cf846888ff20443198b37140e28fc4e4922104460cdc1b2838506524a9ca1e9209230d06c632281b104fb1c4c033858d0c5e34e431187cd26c21f1c96085090ece18fcb3284192b1106c638980670362550c346879712e21c4c242827d0aea1f1c3e689170ece3f2c37f8509059e5bc4038841b0ca22a8c1918a8e85e3194455a427d8f2e1a344b78be312ee2dfc68c86450e261ecc13e86230b1211fc28487d50d8e37ec27a8e9b2de23e041788a8f26b62934108812d907e246409644858e26019c40884850c2e3f2c7048702890b194424241b18c8a1c4c2c981b10c5e34e431185bb258214242fb96f109f506c60d88abb1596129451087891a09288632b84a50b261914a648aa90f2e25bc5f18971115e2fbc389935b1942282c52185930c8a1ccc3e88d3f05c20bbc51093610c4a188c284850f2cca28c2510c2030b26204468285ab21be1e3406783cf078e05441f78345188e18ac54a8a310a22022419b836a836319142c9868d04fa1e5c4bb8b7f2abe25c46398cab12de2f8c68c85c708fe12140d885898c8a188c28487132de21e5c23f868d04fa25dc5bf955f12e231cc68c88af0f661f442a787370cae1624252935b168a4504163882710162c9c42189530259162631281511542465c54644858f2e11fc322868d04fa25dc5bf955f12e231cc655896f17c6346431a8da5090a06c63ea86c71bf606c4178854b1f0212949ad91411a0a078c969448590221e5c4bc89290e261ccc3e8854f0e6e437c32b967710220ad4346879712ee2dfcaaf897118e632ac68c896f0f661814413880b164e210c4a9812d154225d40548485151a0c8c43285890932130c35084ef0ada1c3a242c811056a18cc4bd881512de2f8c12d922104460cdc1b28385075e4a24b4f8a5e825b1a343cb897716fe557c4b88c73195625e44948d1917de12949ad8b451a0a16ac387857d212601642b6936b041213dc09680e088ff1914346827d12ee2dfcaaf8971115e25bc3898a2f15662a7c32a8657090a188c28496f115160c8c432894f0fa21114363880b11ba11fa4a7c6250d5b05448cb4485953e25bc5f1881116620ad432b8655145e1a344bb8b7f2abe25c46398cab12de1ecc39b880b164e23744a9848515160c8c432847f2126328c0f193b90d4a148c38744858e6e1f4415a8a2f04b60cfc1c9902c84fb1c4c141952308320c6c15096d32e564d444ba41b383661ab458041d3899250d415a8fd3132a264c4cc8ceb1bd230d449491c50bb21ee434287370342060a0d9c6ad0366074cae841b38d5a5c2455f81d3160e2bec1bb8af30d1a3b7c5258a1313aa09f42c681b3132a264c49b8ceb1bd230d47008d7d129e28842428add2c9e47146a4912115321cdc2c18f7d242620944108801105a07840ce896b0ed23f3c5b8448584fa1ab457d837715e61a340d989951bd224dc700894f090a5c7c4b5909f24651216b84837704fa1ab458381b3132630d457d8af30d1a26546f489371c02253c51084850e821d0cb1a81c529d91216215970906ee09f43568b070366264c61a8afb15e61a344ca8de9126e38044a78a2103a634ac4b5817116e24c2c99f8c472bc614242b98319090a553454c92b58e0e2cba510d4350f721c5c18d83ef1d8d06ce356827d0b1a074c1bb87d30fae1ccc215923302e20cecb8e971f244a3f3ca1a87690366070c510860125f948ce7fb858d2e4225ac38b8f8b0a2250d491b4b8599d637a46519121170a17628c0cfd31511427e5c4875f02de1882695c2a917420ce47f186ff0a1e01ac383947f175e19b4101890f2aed253e2c685111b4a05a431886288d5b074c6ff44f5813e026451b84c909e919ee2648ff0836706cc7e892371f151216a1f94352d624f9403883e11fea1ab40d9427d83a60ddcb84860504fa27545098a4b15f62bcc55f8b07159e1a3476f867b1532)) (q (ReplayFast.packedGroup 6 0x20443098d1d0e5658da6c1c0c316162c243cb8971186a360cb5240b18162038a6c1c0c306ee2bdc13e86452e122b0c584879712e22c2c57f868d18e61fdc700896f199225dc5bf8c79186a31a450d89dd14a6416c54e95a9080e484c83b8ae11b063524890800f0b06594a83bcb050cd219b4a5483190e860a9c95a90758f06457c380505b95ee19145618b090f2e25c44bc892916161a346398d7d20b6163483a964f286a50fc582507595ee19145618b090f2e25c44bc892916161a346398d7d20b6535c6e68a6ea0b730d45f78b09161627745298ad321c212949868dcd0e3a2094a9e85ab108240062be80e09fb72dfc7234be199e62a724a7c821218253a43fd488d897e328a176c71520b509f6061837715ee2bfc34682ed111a253c7ed8ab107de2c245f08a9d2b520c8c3cc916d12e2033c6398c791c0250ec960827c97c3223417680c306ee2bdc57f868d129e3f6c5f08b049fb72c2431786331022488415a827c929f223417680c328ba1ca420d8419283620445b8896920b62c12446c2ed111a253c763c7cb0ede1f324a7c0c306ee2bdc57f868d161218bc40882b51d8e09f21d2c821104620b447b81cf2d0d09f6569879712ee34644b88c7917de2ac450d89dd14a62a74ad483f106462d5c4f68d5321a20e9459e82091586253c13e8d709d8f2c24569879712de2cdc15a8ab115ee2bfc3468a1b13ba0cfc3798ac304b612949ad8d05244e4a441c981e32005223617680c3111a2c12714ccbb0ede4bd268ec0c316092f9e14e821d290922363898fdb102238a43b387c885db030c5858ec7130e3724176476b9b922c2a176cec7130e230445880c316160ddc57b8aff0d1a2c244ee8a5317ce400455883f726d21c1c58287090e1634742cf8d3902a246f4410882510462204420888d0ed62a74ad49081064645b4a61914b05d91dae2c686230a1234e49b080672ace1dac37d92c121c618fcabc89689a3b0ddc0618af716163b1c4c38ab126d21c2c38483f711622bfc3468b0914362774529860515a64e34410882510ba21ac3798ac304b612949ad879712e225bc5f7902d1a3a084a816c003065e0794a93500186ee030c57b8aff0d1a3b1c4c38be7160a3f6e5b8936112d20aa419c8f4907d606f40b48f8b0c412f9e5858af716122c146258be715613b1e0618cd39a362c225f3cb0b17ce1c1c7c581970f2e25c49868d99153a080c9b24be785062f9c3108ec712d2143cac98cd297cf05bc5f3839905424d441f5833912d12f9e0b78b0b0f2e25c49868a9d0666317c1f581c1055225a42cd80cd0c56065c5f34ec78c4252a44b482a726a138de19c83ea9c530a8414190df26a225a2704c2f70f052fae3528beb145937ee18083e69b43188c6d086269b9f22ac1c045898c5e34dc29cd0250f8e31c4784818b29f64b0223fd2030be5111e7c58743200104b66398c79216e245a061c0c3025a2c021a1c62f0b1a4bd43b780670f9a32ec2dd92c1083617dc0d9ce2301f904b61bb80c303665c240968af106861914b2643438c8a55043d983430b1a18bc97a876f00ce32ec3e692c107de51740678517157a2be43cb897912523c8c4b78be312ee2dfc4b88c7918e632acaaf8a97073e53dc78789df064e1f5c3e98cb3087a10ec71b8b27236e47fa1a1d54104b60d0c3cb8af90c8a2af44bc892912ee2dfc4b88c731956557c5238acd0a724d6a1a1c811056a11fa096c0c306ee2bc40618af90b12030c22383772e1206cc0968aab0686163469c8f0502a21e5c3b789710f9a22bc71443439556550412d8acd26b61e5c4b8896f18e62f8c5a282c71fa618141a1458981862af2223c0c315f206cc1bb9709018604b45b88447157a16242c68d390c463c140b7876f0ece1de43e6841928ba0f6c1ea950b0a02259cb8580128b1355045238a0f13a22b349ad879712e225e463989290a732d1438382c719762a5c854949e888f06cc1bb9709018604b45b89541088e163469c86231e0a05a47e8876f0b764b0465d80fd0f2e17dc4bb896f05e2598c5bf87d11d362b6a223c25b157a1e5c4b88c73159a4d6c5a282c7088d04b6aa0825b102218bc15a879708fe2bc44bc892912de2f8c4bb8b7f0f66096c3028af92abe0d0c79187d719662af45668aab025a45721a1cabd159a25dc5bf8d1912e212949ad91411a0a1e34aaf8c73195622bc55583430caa195c19f913288ff1e5caa08af115f2111e55e8acd12ee2dfcaaf897118e632ac68c8bef094a4d6c8a085ab1a0a080c067878d103e0d0e5f784a50b562a5ca4f80dd129e09f62b6881b2c71030e0d987b306ee1c4c03380c30b122bec5798abf0d1a09f41a18aad08fe14e44ca8999113224a45f08a990646111c56787cd25820fbc0679076888f24dc2528bb1088e1a825f0c71300ce5bc497987772a29111e1638a1313aa0c8c10488cb2182252c223453986862f8223fc62f08fe2b3a1a1c71300ce34ac29c87131a56517a13ed7090b122afc1bb8af315f6030c0d9871304fa2b3c1a18aad08fe2f844ca899319d622bcadf8add0b26189431181510a125bc48c28a9888ff129452589d50f66204415a8fd3132a264c4cc8eef1b9e24a42d590a90d0a060485d43438e260a0c23f881116e20d0c4b54d2b9022184cb1b48b3a67e25d229cc5090a721ddc3e34589818637fa1a1c7c70552) (q (ReplayFast.packedGroup 6 0x22463b8828701861e5c4bb8b7f12e231e461a86f304b61fc42118d2b0b1a019c39f86050c6250d415a90df1aa24d349ef8afd15ea2abc54d868d07e20e7c1918d531b4a080c9fe948501520a4c015819d12f620544b78b3712e222bc215846908d60f147b181d511214f7e143877126cb5b243cb534d8f2e25c461a96511f35354669594350ee20a1c061879712e231e43f884232616080c1c996c7155e354454d530b85365212931d6652b124b023b8c0c30fe234ac143873f24c61914338866b0c421e5c4b8897712de25e46348c3518f22dfc66489291e461dc43fc806912ca258c4ac8031129a22ec00e896d099235241cf84070642484c34691210d96160c1a381e32ca51dc63b89434a4c71cfc7c9c77128fd27a6695858d050e030c80590091f2625c4a1a947d18f21fe403486710c42258c4a6893112da101c4f452099f5a19bc2b94e1180da4822695c6f301861cfc7088d2b097a3634901c8110c660c6c7ccc5730f0534ae061873f1c223a3c69582870f2e25c44b78c351992510c9f58fad0c8a3e627d6c73f0fc93846695828701861fc43cb897112de30d466493eb1c2200ac322866b28863e66ace8afd2b7e2b42034c51100d1384614380c30f2e25c463c8c3517de34ac3f884230eee019c39f87e11c2254549b08f990c42437c0489665036e0704b7184e103360e4c99b8bdb019e510c6cd8ad1151a4d345504f9981861f8414386f31a561fc43bc8e1126c21ddc033951508561e5c4b88c3512de2cdc21194211f324ff40499585060213843128393266e3d640b3920300e2076c5ed82df288617f414081471f5943765dc92009f5b2db413e4e118e7e481c70893fb0dfd34ae061873f1f5a1fc486e87eb1a56363286ec7f10e7e113422786210f2e25bc66493de9f5b0a1c061873f1f5a1e5c4b78cc90fce1cfc226844f0c424f7a7d6c79712e2437439f8ff70dfe0a9c015866f0ce200540088faca1bb113c3f0862105063eb42cd8e229f5b25b498689629c231bfc37e81ff1c2127a619089e89f3700547cd4f99a6c200ac9fe95dd1f593e4eb1580c28ee30a8437f428781861cfc3b8858d050e1dbc7c587170e2a18c47fa8f931fa212dc382801b1f310a1e3b880670de61e5c1438ff580d63fd2143c0c3050e01bc9b2428780e20c6ca1f873f12e230d49858287059e2d22143c22321be0b7c14d8259050e0dac19b94c31fb90a1e07c80f3009a4ff4143835510253e6e00893fc991f004400a90dc8ee3030c985873f191e1dbc747879712de33244b88c3518e61c5438b8f8b0ee21c1c37985fd288252f49f592630f6e0fbca4f801b066a08642718f9b0fce1f94338890f2d51527ea648e8f28861f9c3f293fb0c8a19c4a668103293e07740cd861f0e09527e1d7949f0295533677190db1595532607794c90b324ff2a64c0ef2cda530e28893fca97b1c5c3b7873f0fce1f9425e86710c261c14a3493faa93f0a041b654418e7e0ccc0b496b127ca4c1415493df889e3a3c3f284bd0c8a576c00890dda93228c44ba95bf12c93e669fd87e69d1f19ac3f249db8b32276a647d0dd01864c2c39f8e8f27be01ac6b296510dfe1bcc270879712e225bc4bd8c3519922054a4f86031f32474400b8335043218843388c8f00560e14215944115a22a848aa8a5ea8831e5c4b88c3528862fbc6cd80cf28820daa8e8d3fd01de4742a4fc06b1aca4c2c07a91d1066a5bb28e8c06b0556573c9fe9585066e189406686450cd6040ca2190db0bb24744565544395be312c551544187de57c2a10c6712bb94f7e74790dd01861bcc3cb8971186a5b8c985873f21be088cb2886ff0dfa5a1416793dea837510c75753df8a224f7c9fed26d12d94f7e2cd93df002219c43124be59e462f927cec96d1d5a24ba747d0dd01864c2c39f833327fa01b40bc806b02d25ac49f293050856113c37e82a90ed2143c288896d12ea256401888bb123a253401e80410f2e1a345ed839312e225dc4b7801d1f3a30d45bf8b37199215dc253849f0e3a2f0c4128ea31d1d4ff60619365287e1bca9b2c73f00e2142437e50dd81864374985c7f120ed4a262279575002a00444ba50dda40e030c39f86f32616359494481990dfe4d9419a90dca7d74fac56053f995be4554551536583320aac045833721b94c2e19992890332437297ec64525a7373495c52b5822e00f2944d2072dc5482628493fca36f0fbc3dc9044a30f1f84a20862aa2670a848998b4312d1461606b8b3ca2bb1e3485651418d1a45028a5cb350c6a2d343e55141975e2cf4350513385424d42896c63328ba1f22889c2ff03f60962871c171011942de31987c6a13f1a346cc4f9382d23e4c9f25077a7f24bca82dd2c7099a2cac1bf4ec7934251fa6c1d4212869347602f947c8a730e346af4377855208021a1c18f03220d9a13eca5b189629b2061c0c31586360c13e864516122bfc1bb858d0c5e3b1c1f785390ede019c3cb896f1992347454e95a929ee1e341918d4915620d0c5704d1d9b060ddc3178ec70a721dbc03392c10ef21634b84827d018634741b190e32de2593c07c835f2cda19a4336804d050e1414a54824b007d14e6317853886ef0ddc0618af715fe1a345618b0915a609f46c1879712e231cc5a287b30c8a25e449490a926b60b1c4ee8a5321c242ea714cb6514dd34766c1827d1c52) (ReplayFast.packedGroup 6 0x2bec579868d01860dc456787b913022844a4f8da494232c1c567868d155a0fdc3dc89810ece28447a28da595ba15dc194886494232c1c5678aad07ee292c50989d50856253e55f87798d1a1ee44c389371d2226044568eef094a2ec413085a30b561c2c3c6857b07920f1c0be81e5129d0dc61438aad01862c0439f87791f5a0dc43f348b587ee30d44579369078e1c1c8654371850e030c78d866f0c8a527c56e873f160e2bcc57d8a4b1426275417d8301116a22fc486892512822afc83a84c91a9244843838f8b2152328c2ec85832b0e05e4122837116de1fec7fd8baf057e208245ac287225d1de6061828716021cfc57d8af30ede480c4a088b50ce219ac3f08f1b0c421bcc56e87790ede2afc2648ca3046a0c2c14d94351aca380245ac0c3050e2c047338287160e2c043b780c315e6480c6d289411146019c3bb873f155a2bec50888b5181e2a0a45acb01097650d486f896b15ba019c2c6868d157e132474d8ca305e622d4111833701e6486c30085c0942301a4a8a8a10916b2ab454c832308562c0450989d5286a12eca8e88b5056a437c4b5898703d602a446582950b0257326d2c94100ce030c39f858d050e2ab457d8af30d1a3d1421594410c42498c54c8ff51b4a4c2e7db896aa4c722fc45191ab064629ac2fb85ed020635d2901caad225f41845834e018eee1dbc03395150b1a593c211930a9423498c69c455792de2cdc4bb8b7f12e20e5c11f832914210fee52184f5145d0a1e2ab80c307f6527c14394bc8aaf030c1fd8557293e480c143954115e21e5c4b8897918e631bc7008adb0b1a1bccb2794350c5a088c89795e5070a0ebc06793fc8fd7004c00a894c8aaf030c1fd87eb0aae1914a4f82872ba9155e06192030aae5496a2888110e5610646c754bd95e24f7e5668abd094a58ea2abc0c307f6527c2ab47eb81860feca5e8589050e1fac32295250f2d1fae06183fb0b1252f42abc2870f2e25ec40a896f166e25dc5bf8971186a31cc5788af916062a5c55e8adb1d360e7c39992130fd610aca92864f27bd0fee901828701860fec322866b0aae54e4aea54eda9da2ae2a9cc33301861f84335876f00ce1634b27952d8c2a58f2a92c97912523c8c4b78cc912ee2dfc4b88c3518d255045788af916062a5c50789d1157a2b6c26492132242352436585832cb9542e00c8514a9232a5c203955287f7030c90187670fe21dbc03382872a821bcca8585572a4a1e5c1fd897118e62fbc61a949086eb1b2c1ba8864aa4b030c2c6964f0b263d14a9286248aaf030c14385570f2d542e06187f10ece480c14395412a161e5c903897118e62fbc61a94912a59549e122837aa9230ccc19f8af11606291c50789d1159a2af438e8e91271a12943dc8821104a0f4468285ab07de4304420859316ea15f40f080e1281e57a4aef8967024a28d4a48550b8de61dbc033876701861fc49018287286a18b4a85879712f231bc2ab8223225e57941c283af019e549aa95cadf27f629b2a93d3fd15b5155e4b88c350fe2155aa85c62d286a18c437980c316ea3d14215844d2a16535c11195e50b6a504aa85c58d253e14ec15a83930f3225c44b7897b18e62cdc40a93dfaa822bc457c8b03152e291c50789d1157a52dc6be92ad048e359a9a6c9ed14ed480e06193df269a16243cb896f19920a1ca4f92030c8a48eaa76caef159256fc56b54e995522a8c54f95511a914a66399874d1462004c00880152932259474d894ca407030c9ef949f0de64d342c4879712ee2dfc1439541299a204439594ff07264cdc94c92030e6653a45778ab919be2b5aa74c79712ee2dfca748b2115b553a65658ac51d362aca94cc09101261d2c22887ea9b274a6400a8d92a99b1f943af8d8ca93f164ca4f54c986520f22a61d55914f952f62c6949f8cd63a3c25e802b0e9a4a7ca20c66b284307040de96670c554ff653493fb83ae3b929efc0c30fe24d361438d518f2e1dc44b84bdd955e2a6c5dcc3f1073e0c8ca7b4771986a53f2143c0c30ee21dbc5dc8f350e7e1c4c38382870f2e25c461a87e50cde19c45ee90449a5711347fb808a97731dc47c5817901861cfc3b78e8f0e261c1c14387e50c8a1e5c4b8896f12f231cc63c8cc912523c8c4f489d9142e2bf457a8aaf15822a6cb2f8adf0d1a36648ff839f064650ec2c085830412128c59f49e992e230d49b48971186a2cbc5444963ab3622462c686252b12170a3b8cd2b050e030c39f87711d1e162444889e9177201a43f286450ce21fe4310879712ca24744b189590062253445d801d12da25c44b78979073e101c190868d18e631e46648929068e45b4a1d8d7d22420824870914d167d2ee639f94350c5a482418d87829123030c1438d2b0ee222446a880690ce2188433786451c221cfc74786f30ae61e5c3c1897112de25e46348319186a31e46648929208a3c8c5dc4d518e7e2032448c0c31f5a1dc66958067050e030c39f87f10eee1dc421186f31122191433786710cd61f84310879712e225bc4bc8c69186a31e466489291e463544034951526162ee4822530b81164c2c03880f125814c2e3bc930b05365b9a5dcc011280a344c518949912ca00c44a688bb073e2ee48908d49242646ec10485830ff53546338866f286a184cb468f9a91231dc43bb8d2b0b1a019c061873f11224d84312951524c5)))) (q (q (ReplayFast.packedGroup 6 0x1294aa18ad91b4e23fc5f1968e9bd7030c0e98d011bd62c2c55886f1273a261c625539dad962a1a6f5c0c30de21bac6f58aaf15824e74b158adf09922bd4346957915094e766f580c30dd62bd43468aaf03a63404378807f290e467693987a71f8937ae0e980c31a021bc402786eb233a58ac6f58aa72a8a01fc97695a69bd71bc4375868d273a2a8c5398a9f099219446f58cf0a73b013c03f92ed2c7a4e7453a82f12af62972b1eca7914c246fcb1dcc6d181d4e7622184c92c76295c1948fc3273958ee264868d0c394bb607c83b30bf64bb2b1ccded070158ae2fa9272ac37384c4a04dcf9ac6042c1ca8dcf1229577653c8a8f07360c8c6f34f77894a5772657c4a5195e0c7c432893311fe2ec47bb85a6995f12941b38365019e080c65755d183ea00faa0ad545238d4676061919d282a566c34686f12be2110c1fb95e32ba215dcaac55f185e2471aaf1c3f7086633bcae8c9c1146e27fc3bc8ac499df1324677559b95462a84ae88a9eaaf334346f5cdeb1ae547768ee8a78a82b030c37581d31a021bc493987a70bf23f1403f89b5145627cc54f8a89257a296cace91f7130d3f162c98fc71f8a29143158623031a481c7c59406a4e7164cacd85ec9f8b164c7e3911b0be6570c4ed94150c4a5a5428492070c8606647e2519d81861bac3788a7d154e128eb66960683a72be45819579160a030c37586f12af2578c578858d2a8257c455e8aab13a2283c5238adb0ca23b7c0e9807f2cc22b6c32884c91502291c50789d114d2467493984a3126626048c88d55237a327c410899519d637a42ec823d021220b2af8d475097e573aaf1caf91606030c3759579160a2b34aa08cd5130e24dc6f48c9d2abe2bc455e8aab148e31d4b208778abbb011422183951cf957463288db0ab9f2aac30e8a80ab9b006408e55c588862a82acdc5eb148a5052abcc0c30de21bac3f9949f0fca1ccc57c8adb2a8255dcab3898719a9559e4528de92acd55de5578ac114122a12ab3ccdf226155665598a0914ed42de39690b6a82b188ca0a862aaaa7042c1ca837eaa9b0e2462d46179022185c39095e6a99710b45e9518581be4612978c32925e1412e8258986a85b0ca41fb9369085a532a869d0d315b95066442914ea8072cdc9fd53fd8aba1452628cc510f994fee57c8c0f15014c7656d8b6d14d14aae0eb8a68a4932a8c9fd8a5aa47709149484bd99a26354ca0242e3815a067e234846b05c6067c5ec4bbb9776056a919ca930d1a2a527d1c7551f4547462b09418987f4d84903851126c230fc6b250cb96f220927ccd675285a022a4d0c50f134136861949402829b06dc0e0814c96c314245b042b180da14dc6d0428795a22b7c6a68a9a8187030c1588f9927fa030c1438f9923a20ac4865923b2a9a474439f8711246548ee14382b101863e6425e90cb818647443b7876721964924919d31d05061bfcb1a82a92a59432e3b780c323a259449244f9985620a1c06190cb0cde3c6c3a692330e461fc46c68d8f102218cc16a8f98a0c3418448650cb8562030c865923385622c1c55682870dda48265418c4b130e3e4e4528c8f981e2bea504c4c90c3b303c5c08d7285630a1c061861d23a23e4c322866f0ce219ac158879712de332491d871124665cbc64742b1818619ac8e886ed0ef6163450482b10e4e32dca1a8fb925564b028e8c72323a13e4e143861d1f26030c376920924925536158875f0fc949263b782b0a4131cfc388931d05061bfcb2882a9241254b4a4c801114621e5c48e803112ca24c445d8975099208fc1cb897712de15dc9628b7f166e33246a481af1ae61b343c5869524923dec2a78830aa5b113c04495218b365c72904c59316ea4a7a7c9c0c31f3a3e4c8e8c7f12a413e4e0618f9d1f260ac27cec727196e05a41cc4f938e7e1c447c9461d850e030ca9686450cde19c4335861d0e461fc46c68d8f102218cc16a85730f2e1e0c4bb896f16fe33248e8461d818654b4143866b0c8a1bb43bd861d1f3a1e5c4b78cc92476384639f87111c224824b3e4f9d94123e7458151d18e661d34a4c80111462004c00a91c512c93e76335858d26ca3fd4a9f8cb70d7128262c6866b0e7e1c4437f880d2a991876061952d050e19ac32286ed0ef61dbc3b3861d16065754143858d01861deca96876f0cd61e5cb64953f0d71187633586710cde1bfc37e96750a221874309954d0f2e3e744b8896f002230d4664829b2dc64744504554dac9e2822a96c2870ef6030ca9687231b1a363c40882d90d7154b6061952d005554fe11494352c9d54b6143877b018652f4a968b02a9932aa41fb94c8aa5b030ca968286aa7b14a4315553995420f3480154b9802652e2a96c77b297a3892a8acd1307fa5012a5ec73f0e2244baa20cd39258206f4ac4512faae61bfc51c86b886e3204439592f6850f0dc414380c3225e4ff678d8b01246759ec3b78f348ff33c6c3a6844d24661fe4931c33b2a5944be061802b050e030c1b8844d089e58d489784bc981b143c5088c0d16653b1e2878ec6a25f030c1438371089a113cb1a876f2ca22c025f3c41317cd0dc614380c306e244bc86594c51e3544be14380c306e21fc48978f1b0fc62c04901c301286e184c812512f8186432e5808fad8fe23eb2700c74d0fcd36962c18653165528467c5965086e30a1c5568b0707ee) (q (ReplayFast.packedGroup 6 0x31b46bb45e7a6d2260445683f7085a50b41e380ad0bcd592e4c388a51aef0ca41c88d76ab37340457c55559a022b6a738c3a11ce1541634688a3114e229448b8b7f132a16042c197171946377c5955487955e2a6ca658ad0a7b327f453051bf931a20544fe43cb9b3e296a15fc2bf0fe61fa425e8b990e9a0f0c91d8d012a8246fc5578afd15a22bd456f8577065220ec5bf83cb158146fe15f87f30fd212f45cc874d078648ec3d5838508561ccc68091bf07624f62a10c329245a303a9eccaf92a8233544c38981114a37a489195390aee21941948df514e546fe15f87f30fd212f45cc874d24763404aa091bf19a948ee2c99421253d46fe99b91bea3d333548dfc9872aaa232a5ddc593070a2bf457f96a32a222eec61a85f907664cdc88f4bd397a60ed453651af91964b6a835c387223d413eb258a9ca09715dc7e2cfd320d6264a5a0ccf30d1a497a15fc2bf16822bf457f96a32a2226045f18c9f2b862b625a0c2bf2b862d027b7c2d900e12d065a08aaf15a22bd45858adf2a8e1a342bb8caba09e3f4a5bed65b13012d065a0904b15612d06acd91af0f1a50521e5c5770d1a20ec5b784a51d365414350873327b103fe05e818901fd0afe15f83c315fa54444c38eef2d4a2b2c1e5968723d2128e2fc8f6e87970f2c3d7838507662eea1e5c5f917760e4453342bfa90e49cca4392070bf20afc5508aaf154e2a7c1308aab0e0e0f2c5a08a88879735942c98fc71d4e24ba15fd4870bf2181415f968d168246fc03f8a8b153a2a6c4d889ef144e096c1e591c6857f0afc65594870bf2110c2518af52c0e2994b62898c8947128ca4385f9057e0cfc3468b7d13b2285c5278ac114da1294194839123be3f1412d9423126e22943508bb1254e0b1c91d542383ae110c4608927132a35fc23781550d16221c59883f307ea0ba42b68b469f8b1e947e28b0296fb128c9039423290e1e9422182bf0b260fdc625898713023bbc4568cc505860f240a88b7d1f8e18ac52285110be65a5401e833723a52df655e8a0f148e1de2161c31f0f1a2df41b342bfa90e17e425187a515a228cc4fd8ac915a62b3452f83f71896471c2198d311f8a075c4c3898d0a9e195c39b825b126e2054416846d11160c4c16182bf175d596672d85d0abe30c8c6cf55e3951e597454d5415abe2578ca0a564b9b3e29ba5a0cb4115422abc52d959d2c07329c3694b41a37e2d04811cb0b2c8e408a5a0c3232b3a261c7778cc51b3e279c52e8a1f14de2d048e351afad5a5b0cb5691af15ea592cb5a51afad5a46bc56f95471b622b028d7c4332d69128e1e187ab070a5a843d485f909462eee5548afd15fe5a8c53391af2a21128e3d596a10f5217e42c992070c0a128c5508ab1155e2a9c54f8a5b04c22aac3838d6517760ec4adcd3371b3e2a225ddcaa7240e29cc1db8de11f8e1ccc116892f0efa0cdc297965889470e1425183b12d1a1a348df8bbb21bb489c5378bd315392eee22195b908864cdcace83f7130e26044c6889911962f8c45688150afa221c3ea83c70792480486e8737229e43445dd51bf95a22b4c52f8a8d2b3a007c8d644a3a37e128c655cb0b13ba286c529960315ed128e2518af5150a2b047bb8a6c894732ac2518a7c9957110c34683f71896261c4c68937114a37a440a8cab2262557cb808778a37f2b44569842d14ee297ca9c8c6d237d5a86b529487a90e5a82825d04b16155b1640a839122a9521eb5696a50652521cb61caf722322b0cb5cc68d094a477aa43d6a52d5a0ca422196b515ea1a34a4356b5abe2505434684a523be0fdc2bb89c1146e27fc3bc56ad95a22b4cb54d65d15895a965548afd15fe550c8e356a1936a28ac5518aa115622abc5539663a7ae33e2825caf72232312c346904aacbb19448e3559bab362a9ab01d227158653361fb8778a6972a845648ac50d1a55626edc5370a5e1e1a1e1c0c303a604042c683c30c5e1e842df8d390b7606240338b352db5040606186f102011e9e54a8a8d15262a3c9a58a8a820359740e980c32cc62d2c3f787e906121d8c7d6804f299a18cc31a845124c206dc0de96910202376c3d396029bb7376c3d656918032166c9fe862aacc7030c3759662aceb444485b9220acc7030c37880c32cc6597493985f92cea5a1ab31c0c30de25974b318aa915fe2bbc53f8a952a863162b46caa715262bdc5648a6508662f4ab45ca9f15165ae45e98a5cad0f01fc5545675acea5be28efd1df0b4559d6346807f279e2a845398a9f257a296c2528ecd0f1a2fe2826c68d2099598eb2e96632df1599e2528bf8acc756bc03f959aacbb030cabe81d2aca715dc677557d8fea53fc408946ea8db51b43e54985930a4ab2ab0d1f3002255822e5c5cb28f5258eabe8962ac9b08240cf544782a2511ab21c01112995536107954ca39f12948e755c38b2618943118a452b8559065578ad1161658f65368a9b2c57591c5e94287850e29b2483cad315c2241c5375567aace2b6aad3c4a5158555e616982d506d5250e4a187d2a33b33546f5c987114a4fea3f5c0110fd5074e06186eb0de2013c0e98d011bd62aa453f8aff233a58acaa1807f25da5a3c221832914ce26541ca88a5247946766f580c303a634048ce8aa901861bc403f539d9b4e329ca88519d9bd6074c06186f10dd6467456580c31576340457f86eb15de) (ReplayFast.packedGroup 6 0x40eaa8cd5190b7554fe2c6953ea7b705c49ed47df889e1f7a974c09d25d143961ce90e49e4b00e47924985870e261293bc78b24ed5116a228176969f133c5a75291804a4a42aefc3332bbd50be037942ea85708fca154f8386663e0a606c66f181931960378c64adb716e4b6d54df8b16537ab86c01b251d505e3359416a7770c8c9dd4d75864235d2223c06b088d34ae3ab8d2aacf30c8cb3c44bb89764d82aedc1c52bb5520616e9480a9b7171ca6d53e38bee4f8aabfc55f2afd524e19a9492a7e7024c9f953ef86664fba94ac4892529017e16e805ea4bf0c8c92f8e1aaddb026c04e8470ad8b1c6435a5659839e1a04b2c48338ca636ba27fc8fb1066174432784fead335a64568410dad8a50ec001810d21e11f6621d87370fb15aee3469292ab7b27545098afb159e2b7454c8b092ce215dc19183f108663f4c4ca8993133233ac46588af12520fe434986952b7a43848b1913920cd11b6189846cad43020c58050818b0634b44b88c791aa625ec40a8c7307e20c8c1cf9081287608246bc883d11165c3407151578106455cb5056518e2259428abd15715324d9454d515787860c8c1f896bb073e1e6c8ab897115fa276450b8a4f15be31cc5f78c790aee354c1a490ad0406035cb628cd715e95b16819943b21764502b5dc32307862bec56e8b070aee386c77a8987092a434c34691a315e55a86567968795a2370c546563da4be5672af8d68715a1437656990dd1561556e38c92738d665bb435a523b8e323f3435a4f0594c20e446bf4ef395c22ac45379119065248b46bb4e9784521ad218ac4a52261020e04183c3062a379e3fa8b5d20492f4e3fa8cfa862b020c3fa83c3062a2d743fa87c71e0a1f2c63887290b32062c3d586271e260ed49fe80930aa20b5a5aec6330c6a204463887c912170b544834315810655f43fa83c3062a164c3d58f05076e18cc31a8811063631c4483c7871f3e15ca18ac0832afa4cdc18a8bd32ab655f45ae475dad8a550431a881118e20c6c3e4877f1f3e0fbc16c87330eba0c1c1448385120e2a3c52c8a9d0aee19444854907920e1f544ca889911960d242bb80dd14c12f4e551955115623a5c52d4bbb958a2a3452f91ab18da3e5a18ac0832afa3eb43b183c30fde1eac3f4842b266e33ec5dd831516bb2b3454b83f116ba2b6a5ddc385076a2eec5e98aa9154e2a24539893d094a2a7a67dd0b70e4633ea5e9cbbb152e550499b83f115e22af46f38a8097774d2c565431595422a8c544904714b50afe42e815a81932e0436640838192020c5e982be803f312c00f9188857f0afc1e183152e162c0c1e182bf062a0324041970b187e2aac1d883b3070a2eec9fd8dc194de489c543963b22a92f4e3d29272862b032415f83c31cee0c543d287f317a50c561e182bf1cee020c3d485f9187e0f2c18a8aaf2c7a2b4218ac315159930fe3f287e9097a1d3491d4bd3987e2abc5688a9b161654bcb238bd283f3164c2f687110f261ad406281f91b8130fe06480830b2617b40818c3f076a56bc77893ce987f0c545508ef315190f2e1e58ad28193032415f83c32e162c0c1e182bf01925c2c55583c3057e020c3d785f901925c2c61f93fb809a5c7c9fd8c6d2d7530fe1e180830f5e17e461f94cba37e29ba61fc3c30fe61eaa064c083057e0f0c3d785f92e42032473b83cb062a58f455743158796567418a898c87972a745858ab12be229ba064d72101060f0c3d785f901922abc54d94cb14d9032604182bf07865c843d785f9266e032461f83cb152d30fe99b83f72d4103262c983c3187e1e4c5d281f9067a03240628c472e5313845ed572195a22a8404183c30f5e17e452f89fd2d8e22fa6bcc5831af14c8e110932296bb29a406e838b16b9421e2308a849cef39dc843571f844e0ec4b8ed3232e2f0a44146831904b15c4e35a82031459421e38886b30d6a570484347b1876a1ec2acdc38707222962041c08315fa2b4456f85772b362c2cb238cef15815b2684a8da6ab37020c6808b028107020cacd96a481075b2404182bf07865c2cb898aa315621944b2b8bc129d15c4e1e182bf2d92020c03196acae171c4435986b52b8208a4110940680c7018c625898716fa22943888c0f244629e2031cc4b130e2df4777871100c55b2604182bf07865b24551955115622a7cb84c43919dd5b2603f96c91cef1c4435986b52b82089410d940681070f0c0418deb931e1fcc4904083810634045554083857e020c1fb83c31a022e643f9874d0e961fa43d58451076a06f473b859b0b3242840448ba5043e0c743c387071bd61eeab81c22117495bb6ae096ebad2628e438145cb870e0c8cace90191dba261c32785caadcf0ed43d556cd95461944aa89370a37f46fc62556cb95462ac477d959cad932df4ace56c5958a2b4c5468a5f086646b48458c9e9deb3bd4ace56c3aac61fb2b5ac19b036e0772b50c7b9130e263444c88152402351453456918f2607e435a5687885a297c1c8968681071fcc3f4842b057e0f0c3d5838517321d2c3a68d0108a206f4b438083055f1fcc3f483c30f562e643a68d011272095cb4887910b3616640448221174e0abc1005691abde5a363c983530d6d020e1fb83b71cee166c2cc808904361ad435b8707092a1eec4c58c01010539de312862b0a521454b488e76ad0f2b1452f91552cb7))) (q (ReplayFast.packedGroup 6 0x18e34690230dd61e2c3c4904b244610b4375806313b2293c50b8b0b150a3f4c5a7838f28f62652825c7070e222c0c9e18b04a0472bd48e38af69f8b3f145e99232a033020c322866f0ce2408c80c8f1f8fe624e4825905f15b63c7ca4c505f8fe61bac44b878920be3c7c6da8a68a0bf36d495c504b8d1a1e2caa08af514fa5a0439f8c0f116a228a80cd233152e3c7c689448181061914006848115962b645548577203232ac57f501995962aa4041864515b22a5480c8afd0fde41dc57c4481801a1204654ca8915462a8451589b501061914abe8aaf2e6a2ac467893d7154e1bacb664481801a1204654504794ca36d66da8dd51aed0b0e5f78c35122e372416150198aee312c4c3898b1dde33ac4658929189a369c6cd91c917660cc419790e10d0a1fec0eb883d01c1282640a93d88b97075c8a844818106191450484812afa2a7454791810aee172a240c645085a120456f8b0b2ca62b02240d34b065212027e2d5e315392826041866f0ce21fcc504957d1a2638043a69203152d28263f980830ce219bc7e2893920321fcc49c8deb0dd62b5c53e8a09157140663f99019206f55dc56f5019a33a1cfc3f3845105f60c0483a870704c24bc455a4fc5a7922a6c99b963c995300345468ca92afa5ab2654cac50fe624e4aac400d801a2bec7e28b010d1a2bcc5568acf15ba455c322833f0c0a56f478d8ca90e325a14408972a99532ab46548b069f8b00345678add155a455c302833f2b7a15dc92f8b071e361d343f88b011deb480ca624eeda06e2bda5bed7231329172e4ca9337119512062bb88cd122e23ec4c995bf1fa62b0a0f8cd4514c900368ab86450c0a00343c4878b0b96282c56589cd15b22aa45be83f120462bfcb518fd3199a26544c98ceb115e0fe42e883c9078e120489c916303e2419a5bec5cb15b22b2c3228afd155227343c48cf3130e40646548eef19d6174429f8eec8b97172c346833f16fa2a9c5e996cb155d39de51c86fe96fb172c3468789067e2df45e995412df21bc46f34b7d867e01fc3788ef51cee2df470d8b029deb2bd4a0a8af699531e2419f959d1dea40644c380271dde33ac79285d08b973f14338866f0c8a408c2e597351545172e3f9868d208e1d3470082fb0bce2bd42e58ad68bcf1bacb9b45318a621dfa2e5c33f07ee10ac34a86930d1a1e2c3c49541140e272451f9573070e172c3838ccd1dea32a462d851f0bcd411e3f98011002a004c4b38e111299408e3f98bd32a821cfc81287132c161f9a7e2c6710cde1a345668ac90eba3c7e0108e00801b455c0068ad9159615dc55486451e3e3f1457f4f1f95b219c43378a3115520fc41918acb0aee497c57e8acb1c0210ac823838714ce2f4cb738aef1e3e29fa782d05112193bce6da8a6e8ebb004400a875c9c031fcc7004bbbadaa27b24dbc011002a004c4b24779876a3cfa3aec01312e9097e1c38a2d0692082482f400da2ae1de4322800d15462abc5508bd323d22a9a010c7112ae500368ab8bbb0ef2191419f800d00fe0084b738adf20962c2a010c323067e408c5e9807f0fea10b43788de70eba3bcc3e58cf107de26544cd88cb102a15dc782400da2ae2eec3bc866f0ce21fcc00686eb17a61eac56f973f076a55da006d1570ef22eec1918645067e00849a396e7001a2b5c55a83f12bb90036322877906462eec3378671268e0c8c1f889b7140e53b455c89c9147e29f4666890d12222454264839b17de31e468c8b7f102a0d1c63391cb0d9610c4410800d04be503441649b78fe626dc3198635102236c42b98c7114ea363c4f682d511361e0c5bf9298a68f2b7cac88ac080431fcc338866f0c8a5cfc3f9832307e25d0c2ff898f0f5a1bc41c28021268e53b4532890d18f235129a3d741268e225466495beae87526453094c5085643929a3c5772e82225444e8cc9180224a42e88f23099e26dc8199346936f1f1c8128707136e2a02ba0c3f1064635144f68a56ae7f0c8c536904507e243943a68e1eae7b0b543c14bbb8ef22b445dd833f00fe1bc46f38acc97772eec5e9c6eb17a52eee338866f0fea2b245dd96e714ee27b469e889b0e0e2dfc3e38d8f2532184c40882cf286e2b32b73c7f50de25b9a5ddc33f085a2eeab9dcb5722815ce600c801b06791de619f877915462a84b6597358c8a1fcc55591e91c222a9a8f4cdb1153d1de6322877923d25cd49a5d1c715c147a632291c715a51de68f4866f0ce24d2c3f9873f0fce384421583f724be15dc51b89c113fe2b5c3bc8ab4a6971fcc39f87e708a20bec70897370de24d2ab9bc77f0a621e12b9ac57724bd5cce2c084cd1ba547a619191e8ae632d6c36185d6ae5b208441287fb10d6035c1a4834d07360852b50c86322c5455e0418afb2d422c043468aad02020cfcb9687b322ad5cbe06f85a4ad43020c56e8acf0aee2ab492f8083067e5a84583572d960e556c57956a18c0a020c55695bd1f5a5a822f3c0250bcd5c8601c972097cb008c5f255198b1a54623efc50b0fbd59f6388967ca88b005ca22572b8e263632a6fc3af29bd53d62bc860ca903017ca404807a9ea201ab92c74f1d1e492c64c87e50cea289418087052ae614ac48793f50db9544e1be8111021e544a2f3c3290bcd44a61ce9128a1af5c0486b57219e465c92417c54f105d596604d965883073c8c0c1503b8d52) (q (ReplayFast.packedGroup 6 0x33e285bc99519d63fca4acc7950012050c6a683330dd65944a2587112cf61ad4110822912b25ac499280712c02115c7c680890b3603bc9ed49598a1212bc299933f12ea25a44b289590aee5c227a0c3b31e81425637783b126413d061999325264e0d9c11480f500e135361999675082e42dc6a68f410f7e18cc31a88112b925824993859b02e24d443d18c53053257d435d4f41882e32ec621872d0e5e05a49f28c531f060a8c22b81c501223c4a6a6c7192b921a1e35c80670d69050e0a18a8f0d0e353456f8cf3080e261c44c8adb0dd64d1a6a6cbd30d0d1afe30d83e882871a1c3ca800902862a5435f90b715f234ac6a6844f146219bc3aa89a10a1e1f943828ba128ee461a6a6cd2b00ca480c51846bf95fe2f4c6548afc82871e54004868702862f4c399934b1a9a3d04a068407212a1afc3228b98a12b0ba417a82f313091afe1908577212a33ac2e886bf119542563e78733124e20cc3418567212a283c3f9967ca12b3c8c34185431f474c7c39d4f418e6629043f98b99097a19c48224d4da6961a1c6a68f41153a101c3758cf3130e3bbc44c8da7212a28b27a0c5770ca21bac9b84d4d8d0e050c5e987330dd62c0c7c7944b0e2246c2369c7052b26461a22cd2250559050e3ca80091a9a50343ca80090d0e353422c86d3130e4d2c7d18387064233cc26490b70aee2a14230823f14da1b344a389490dd6263c52087f311f622ac25e87ab2b7e0dec822813b028619142158f409f471e5400486871a9a42dc369898719e62b026c4c3b70f55353636989951a9a1a1c3698995130e2f4c6c48e0b99e62c2a22cc6d3132a1e540048459281a35366c48a9c88b31a1c377934b0da626544c38fa31c1617fc4c78d890dde4efc22c8d4c9c174e74705445991fe2ed422c4f3b96ba4bd2705cbd319e6382a22cca5313ba132460a86cd282a56fc22c8f3aa82b24340318bd316153e8e3ca80090d0e1b4c4c389951f4636245614e0b9616551c7054fa38dde42dc5608b2f0e0e2af46958fa30d6a26dc10d919ca77f36245374c15899a3052978c92922f11b4e9a585770d0e1b4c9788a9d0dd62f4c9df8a9aa5e34d2c3698eef0aee1a1c626941517a633ac45292f0a82b3bbc6d38495282a512e37591a28da71e5400486870da64d2c7778da7092a512aa36c4351cb5512e37587f3097a1adc35990a5133a32dcaba833902d20fb2369cceb269615dc369944b153a19446a48a8aa8971b4c343934b17a63bbc6268ceb114a15dca2592f1949e2c2caa392f0a8971bbc7778da7092a468ca0accf313022f8c6c48b048da74d2c3438795001242dc369940d94821fcc25e8d13279319c422787e88da71b4c9cec7f30ef11b4e42a86d314da03741ce952a8da71bbc77786d31b4e12548d18a68a6971a1c3ca934b0011444653b839b079a0c8495350b78fde444485b945ca6972a3494d8ad302ba2f4c56884070dd6226456693478e225c4a94dca410fe612f4859929b0eb94bc62e884cf099a4a261908439070e544a93cceef10aa2264894512da25a1f1a91dc44f240548568f492030fd634ae695833b02e24c12901c16f171246728f4c44d2aea113c00a9642a33b023c338952d230b14441594d2b8eae0a9c69591578a221c12859c44d2511417e8c28a2c8d0f1e54004868706e31fd41b892f4a097143c3a0937917420232508c33b1f1a489487b80cc8d0f28443438a2713622a545478a8d15262a6cb318a9c8d0f28443438af515fa1a348258b0a8d0f284482f90b30d0e28dc4ff8ad915ae33cc346898713023bbc4528be30da6445e1908439070e307c7bc837d0faa318405b90428d0f42cc508905f0d0e5514679898719d653b2343c57719e6261c4c08eef242a2f8c62b8da716ae327c252843b0d0d436e3eb87d308561ccc7fb50d3acb21a12859ca111d49417e57f8af70d1a417a83bcad315c2445c5298a1b1dde226491a9067a30a0d1a82fd119183f33ccb91898694231e540048a410fe612f460f86450ce2562c0088a310eba004ca4c894d1b6226da3ffc50f2b6a2842343c6510aee33cc4c3898b1dde33ac49490331b4e31348e48f230ffe1a1a825cadf15fa2b444ec8a17149e551c21c8387064242ca811d045002228c43ae8015002652644a688bb123a598a80cc08f02de189431585291f66481c32183eb032e4f6c7e6851500360ab27e6c51105520222752cac515a22b4c654ce4319f1307e3f98a4116231fa46809575089e563a3bdc111021e2ca2240c68d090104061c792a680c72fbc61a8c1f1b4d00260318aad00122b745848afb159e15dc2198ea4801b089cb8e400980c6003454c8afb15ba32a43468af31602002438c8fcd24761dec35c400995f61a345798aad159e2c1c0048c4b0c8a261c0808eef114a369c647849516222a0a6b4c1d7072235dc6b48ee49953018c0068a9919522c1c7e2c7f129fe2044a368d8c9953018c5678aad1896261c19490d289030ca4a254063801a12043c48063152a2b645658aa901061914abe8afd2d4a312c3f9939d130e262c4c689391dde33ac494881514fe10b46cd85d10d060e3c9b38b1d24f214fc5f24063801a32a4240800d00c5002634a86930d1a1e241fb87b9130e262c7778ceb1252369c6268d9b2b7e472486d8683015649e400440638106191480c8fc52afa5ab4031934b15bd) (ReplayFast.packedGroup 6 0x1ec09080830cda19a43fa8de7204a1bc44088613088e56c26fdcdfb07d539d657e8a9b1d422a12459c7870efa0bf418e428392524efa090c07b1dee0dc4090807b05062a1c54e8b0b080e2bfc561839b15a60c8473a8af71dc22c12141c8b305060dc499a48b386e20a0c58188b30c8a49e467848b382420dc4141807b160617e402785930bd617b425f8a450206046431581691eb2076c0a783852c4654b44c08a95285629c2141c12100f63b8445994f31faa0a0c4de8a3313f62b2452f8ab3151a56cc8fb92da850701ec77088b31faa164c7e1954b0c8a0a0a766c3211d990a0e7e1955d1fbe2a54545911704c21c1c1414fdf864251ec2038fdf14ce39d452e4fd595a229b47ea8a9b15ea2a14560878d1ce153ce459807b1dc20484027954929e61914334866d2ac20e14aa58a7727122a32ab0c5f90f5e1eb4ab0876f2cf5552e21c8cf1279a26544c9899b126e37a461a881519e64e34b8089ef152a29c4549923315161c240148d731762130c72f54f380f617e42c995c30bd617b49038a45023253cc31581692a1d55265688af515821294aa448b38fea22ca79dc64516c9048603d8ef70de23cec0908b0b15a601eca7fc4a3209d048603d85931d560482646ccf11326266461a89290f6a1a0c34287070ace075ca4592b8824353fc3788f3b00f632342518120aa5b0c842038439070e5436619911e824354b4566825b00f6171c581812124f358944c94c8d8de23cec03d84a32a5a1bc479d807b094632344de8a3313f62b2452f8ab315a22a349a5868d0872552c96d8c610faa47dc49b8737042235f414b4c8d80f61bc42518f3b04b6543403d85930b8e32340908993186a1ed4383828319e6445e9f78792a10b08c4b8b4121aaba1a34842927904c24834385947b144e27bc4d88120a10b296450f89e719e6421488b555d94ca51ec5494c8d93b229b454d8af51582293c06e83210d1a12940eb84391d9e323487289050ada100c2028b6f21761a8279dc7f51e75556647c856ea4f327dc4dc8a8b157249e496d504fa09e2a72a86c64519e226644948993186a5434342554b94be2b445468407175154b65658a67152a51ec57e54ff80f61bc4251804d2e3e53fa768c5931da153fe03d8ee129fd3b462f585ed148a3b42770c59328961c44ae0967b1dc218ac314955d1a0d54360eb8a5919e629b2a7fcbd3266951ee1908d9ea8ef32dc3595415981e29f2a06ca731bc22a9a9fbc3b316a94efe5b28a68a73b33c4b638992a6970e4452f53478dde5c7a99acacd16062a5cb11960314d14a1615683e8a33b18ac99a8624a09f0c8482746198c3217ca8bec38722f9357e1c38d5ea297037496b512d8d661f34257945ca09718d44088c431f213b4651a862a84670b6c1194def8b2617ac52286229a9b38cc67848c785ba10a2459d14b225922063e1945d0a124cfa35fc6bf2c6d16a66f787d488db05a4321407b8f2a0024459814300f50d86901919d2931050e52087f3097a4f24a4c407b916601ec56d4115844e552a03dc8b315c22b6456289ff146e27040a18795001255f456f811515ae1a34176807b14f25c3c6f0838f047e483439a8737052e26544c988a5186a4a9c9c6878d03e6209214bc4391ef233c45939633104626340ea840b118d01ee21c8ad915ae1a3456289ff146e270419983bf04b60ec4a1f807b0f6a4f344c389810cae19544528be30faa1cdc418884b03e610e43c6857d287a0e0c9538391022507ce77788cb0b460cb4195928480f71a34384870b024226544c98eef186a00a43dc938d07de209441091d306ca2204067820300f616a4465849f1d4501ee42588a508721e342bd8801048a0e0c95381f307220a5c03d8112824310e43ea8c611ef233c439b9633164e02044c68823112620540ea840b08d9045645987950012050cabe83330dd65944a25871105da412c8d886b5293205bc768801d0b36353408a836102413b4625796012d6122ce7688acd1da21e5400488b314821fcc25e8e59a79257fa459c8b3028655f4768879500120ccc57c8b031cb20ecc9908b0513a2291cb31532195ee55148c38a64a63f1fcc49c4e59aa822bc498f8b030f6a261c49b8eef1b36033c72c8368a63f2bc42bb954116062c14384870b0ca2274452382c31b624f5c48689250fb25c842e8529b865a2002811ccf916093b4645987950012050c19982ed1da234ac94d87f31a021cfc9bc84bd0fce191433891e9002228c46d8896485db0ccc154904b2a1a1d04009816f07d60bb49924ed182861e5400483331da2408a673c57719cd35360b8859b0666024408a812106c64d447c68d4c824305c42cd80cd02424f6a08ac0eb022a0332811c7950012050c199957d1166408a825c743054e5432811d379209625a404580892045480e69580132aea480a6f5cd4f045a0b649a84b6196c201c26a6c1710b360ccca3e95210c560f4c28493f69167050c45986eb1bd52566338952c86ef0ccc110837691671e5400481431a9a256437588b2a30f15dc6e248b3866646c4459801b04422e9c0369619082a05a49f28c5f0546115c04885152ad922ce8d888b3230d46c60358229174d461e992807102d2577a459c7250d6646c44598725230d22ce29384af0a6622ca8d8c527095e14cc99f8968a30f15dc3598527095e14cc99f896d26de))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x40fe3ac84d90da93ece02f87809f2f22946af4f7f90223eca6c5cd15002532e671987d29423353c1f543718466191403d86e506e24064508801b06723454009866d02de07147c683ed171209441f781fb0e661b6425f8cb90aea362c5824f6b921a17426c5c7d3132630d43dc958e99733aac7d98ea51b15284603d82330dca40641b8864527463aac65c873d1c76117c36b84bf2a1e08d40b48f7f0cda284401f85110dfa1c1c7cb8ae122322a7458585d11ed62cba7cbccf1132a264c4528c350f6a3e5a7bfcb9b1efe50e265cc07b0dca4e8c7558371046632e4047816f142200fc81f848d2336481c7d982ad252d40fe03d823306e21b949d18eab0c8a1b5436c8733046a2c143e989951326229461a96231f2f381454d4cb98dca40645cd8f97007e00441818cb89f2f1b9480c80191f2d40662af85630da9184629a86109f2f19fca5d95489423070c0e28a1088b311641f64f7f8ea60a9c3828cb90a220102735c2fd05f21b5a181c2ff06061b5a265cae1153a3e5c53741f19592545c0f8445f85421c5c37f431182e239ac5b8423380f61b947bf903f1a2a54d4119807b0dca40fc19c801b06e23dfc2158b9b02de40642ba859320be137c19f833903c21b941df86d5173e1b6439981fb07d60fbc9928517160a1f544ca89931332266c6758c35125220543dc954715be27645278a17150a117c87085d1071e11a4087830f0622435c41084cb0ff5417e81f8f7f06e20ce403d86e5173640642c9857502de08cc2158fb107d607ec36c86d7097e1ccc58287d5132630d458296232b1d3ec67d98f131d4b01b47d84233a07e0ce41b8807b0dca3dfc21582ed0e7a38ec1548fe327f61b5c25f86ff02d208d412687070e220fac11983ef0aea164c7528a9d16162bdc8be832120ee4e82752cea521c61ed47a989872a8a3bbc44c85a50b46194451b89ff20be2a3a871cadf2a8e2a6c2e88dd5255940fe03d86e5274640fc3a3952f0daa18ac26c90e2a07f0dc47bf807b0dca2e6c0e0816f207e10ac75590192bde18ac18f833b0112123436a970d0db2306c3998ea52a7a2c143ea8adb2ada264c2bb92a1160554f637286b70d6609c43b087aaa07f0dc403d86e5207e564c3ff503f80f640fc5cd53fb8a1e1d445d0429d853a0faa735d53d1cd508ce19c807b1d56406400996fb046630aa80cceab20314e8e2cc859b007d40fe0b78bd30112166c81f4b9baa92243c5cd86d6a07f01ec75586250c563ecc29485110c8600fc0cb833b1bf64f6a7bfc07b0dca40fc2c98ce51cde3dfa81fc3712a4201ec372958b01261d1ca8886d509b2023419c8ff7049a07ec7ab83ed02d20fbc25f86e527f636ac3838cb70f2615d4582958f0f72261c4c08eef19d62f8caa59591274640faac8ccf91589563eaa394b515bd562e03d86e51efe006c19c8d15002605bc1f681fb09be1b629bdc11f03be071a7bfc3712a4201ec372937b007e1664ac58f7f091a0acc315874902d21b5c32182f90a6e14bc3c0403f807e010436c558b8c4618940b795492af71234020537baa4230fc9bd873d1f16289450a81692b0a304a7bfc371240e01ec37286d90daa00fc3a48f7f0b320ab40b78eab2cd52cb626c8b2caaef00540098120aadb2b2456b95451392281c54988eb2b3d4c869908ac8aac32f8caaed53b19e1545e1908a92a96b17445e08cf09ce32b4c5618a9d150e29bc7388af6a6f7548461f8c2b002a004c020937a9d4b3a94546537ba96a5a5a128c6d704a207ecb8394388d7f18cca2e88110c6a2cd415086be97272e4c3c895170e3e14243e6937b0c4d2e4e3c9952317261c843e6554b95922b5c57b954520d1552636c8f7f0da954be2ae85590da9544636b85610db153ce26492b6a9cb0b449a84cb9867632e2a66c2930615503656b8ab915de5a7453e4f539ea61f5a9fdc31d05960b541f253bf85b608c29c4c01b21494cd6388967aa4f3421c359852b00e1445e1908d44a1df00bc23550878d6e0b6c3594fdf86420e1c96e4dc195be2bf4560908714d930fe5e9816f2a422e240444bd3811e02448c24083876a3d9a03dc07b010619ac3f98c3e96bb164c3c9806507be311a1a6c0dd06990f2e4e88a0f148e2d1a19ec9c9140e28fc5a34121808200f42f940838242020c322807b067a55f41e58b5d0dd62f4c9fb8dc115fe29fc5338aa92af62bf27accb0b191a3b866f68cf09b832aac5818ee11f863702770c6eb27f52d760278b5d19e226544c988a5186a44c47ea8ee10bf20ecc7ac4fd5aa222bf27acccf1133224a44c98c35132a22947778c8d1eb2571453b838f2a713d66b038685094a0724a7285aa9def37045584ee199e226644948993186a379e5b2827c991b2abc6078a8497a71bacb8543cb867a55f403d8121010619b433486450b261bc475083b1009a00345ae8cf107961dc63b8899296bb2ac49138aff15a6277450d8a5315862c2ca668af6879733c44cd88150796297c56889fd15410f2e026800d19e2264c61a93eb132a24dc7e397170406323457e90ef15e90cf603d8121010619a432283cb17a61fd46f3833d0c6618d44088b5d0ae631c437887c905aa1e0c39995af00fe5034554433d8b261f2c3e38d4118e2062c31485150032006c19e8ee687970f2c750952f2b5e01fc9e7938914e53a8637884a287970f2c9ce96409bcf) (ReplayFast.packedGroup 6 0xa640b987451e8a19ac4b1429982e61d147a2842b02861404335858d20be2dd451284dd0be617ac08185f712fa28d4a08811d0c4a0e6400b862d1e62578c3738b01201625bc59b94911abe2a6a127caf51536365c542416d82da46720b9d0830e9e093c2c681731ea21f9425d8c0d09be47b436a890f060a1b9c3b781bd0dfe0e6414f825282e7420c3a7824f028619bc3388299101a295493181732a79498e3a792630a22137c8f6890f05fe492c3b786fea4c74a147e583012495461604895dc96372c6c04446ab8d56019a841c24f028614045f34fe5812206f48ce862b003612349684be79aa22c020b9c04f0b1a00649d086d52cda18a424385bd02e6541cb2783b90c02061c0a24b2d92e225e461a892927d6335479189d9142e2b7c34286831066075450ac56d21051b46ac18af48a031fc42c4430ba32e2aba127d185049d0a6633786711449093e3a282990fca093c015844f0286417c18594350dbe1b9c51285010c36156436e8253198207ec5f396fd07d5140614c824f00561634aa743d5965a0052185c58d0c4618945b8816907aa0f84b0b8a25142a156428094b100e25744a424299849e163433786711fca49eca1a861305325634226926301150a663a295db2b3e30f414c83170ede0c2c03386d1092549ee338866f1fca093c93d958d28a2050c2c68f3501161dbc19d8171267e019c6fd85152c9e3a9293dd451049e1b9c36f81432bb630f43b780670b1a593c3c992c1063e033c93d53499af246ea159d3490b75093e2c6824f04a253941594251896239bc12887928567417cb248fd105655396b00824f8b1a093c82f87450fda113ca1c903f29ca54bc31154e5a8721634a1a8e6f1e6302340b8862b0aa2156436d825306361e0416e94e484a30cec01f424f828619bc3388251049e1d1479894390fe21f845d19602ac1715cc3c056038b1a593c96080cf0f26295418f927b96020e4c3cd897118f2580c57a958124f5580e805897118f2580c54d95e10695580e54b8fb3880e45b25d1d4350c5a185414c83170ae63ecc1f4424f8ce219bc0a190870d6e54f4aa4953f0456567c5d1824f29a956462168a5aa30b16343c9874f1cde34ac19d9591142a567c8c2553d8cde19c4a4e4143aa7a050a159d03f0565580633786712b4a5522a9ec7f30dca1d14a9e87e50fce19c45cd55f583aa11aa798cf312871578e19995e508260b341f555dd8fda06f48ce862b2b9f123436a55c98eb25b0aae1c7f320b956f612793f0ab6b1d145cc55b18736295aacfc66f0ce200527efc4071fbd48be08591fb021648bc5958b5aab2319bc3aa8ec6aacf076c0c781930b7d546634683211ae6083cb0d42e3904208246bc41e583ca0b8aa5cc42d2809527eab18064a83f16cc8434fffaac611444878ffe82871fcc0a1524981da17026c1c5fb0b1a4cbc07c83b31b0617ec1d98b1500ce1eba2e6c987186a33ac2e68ff09307260c45151e9a83e27f281bc04d268d3a3eb2d89fc9cb34cdc4c3898d11322054aa592009c234bfc90044bd8f521eac157c5fb076d050e1578589097a396439f8d010fce19c42158143263e1bc44c787ab2e6e17ec1c2831925724114a4c8d1303ae042c2f3c3212a31050e157873f0fce10ac68086711cb212f42c4858d1c2229040a19045136e28c48b884c9047e3aac6898407255a2614453830d16fe179c65191e89c230abc708873f0fce10ac72c84bd0b121634747830105f641d438387171f1650d49e48ff50b76170c06785fb2b6a56f4924868d206d4926ada95bd0d1a49249b48aa314e62a7c78f8a5aa493261c924893714ae33dc52c53c99fa21c1269ec5fb24fd0abe25e8d3d0b1a0abc9e48e2329710abe72c82af0bf6263c375954117fe49fc2c48d3d1d1e074c81b87330ce2564496d8d129cb3527c81042af9a7a3964157551986fa31b4a5b4f1f85ce1e3423042af8b1234f42c68e8f055e4c7c37893370f560e1478f87e90ce24ae48229499280a10b48aacb6d18da455278fc4510fc606f4741919c855f34f474785892ace1bac3d583b7055e1fa432286711462501478f9518855f11443f182aeaacf34f474787330b12550481b956719a9546651892b9136e5264a02917106520b9a747cb990fce19c42284d3d8b123cd43a68e011d1e0becb9b86eb0de2550481b959f0bf62ffc3d69519070a18b42b994ad0e0e56c453f8aa915de34f454a55b1aa8256744c388a52b62448aacfcf350e9a3a3c70082fb2e6e1bc43758fc32b3d56f65328aa71ad22b5aadaca6715b235a455452499f86261c4c68855102a4554924559f8b12550481b954119aa261c4c688a5102a448cacf95b1a2621324ae75567930e2634ab388152b3f299c4fe8aa8a06f40dc57e5591aa822264ab3958badb22aa2ab6c40725b9552e2038346aa7b19bc64b553585ce13243c48d6285cf132411f839502160b9c6b950e38dca438a977d0192a5e18aa3a9c75325dd527626f9548a7db2e94852822b00de12d29d0d52f091a5522308c07b0c22019a942c7530e093ec61b893a10fe64f224acc16f089e19c4047809112b211642cc83330c4a3ec49039284a7430dc403d86e50fe6290425e90e38e8a50e27f2c01b0026137c3ad8fe483e307c454950d7a3da259a128c339002655d43ad825086870d0c0ed5077a93a289282fc44d27d9)) (q (ReplayFast.packedGroup 6 0xacc383824b2b0e2dbc6be424b8e0e3e2cac3817916de1a8c10882e2846f05cc335866f17721254338864513c608dc3cb89770496346400889b7002652641fd89e88497092c4b78b3712e230d42c681f90c8a19ac3378671028605cc2808bb9092a0a6411b82c713c61cfc0618bdd0ed22a7c9b487070c42259419b80f30b7e180440691308497050c335864512f224a4791896f166e25dc68c8971186a16340fc866f0ce205cc2808bb9092a0a6411b82c713c61cfc0618bdd0ed2092c383862101160cdc07985bf0c02203430f8a790752448a30fc64509923b8c27781030ace03343c0861f2d7d092e9b489b504962a8a11bc7970a0205cc57e81f9028619ac337873f01862f745dc84950ed22aa43388a3113c60a64322858d0c0a25c44b7897b18d230d44578b37102a3afc9b487070c42022c054833701e616fc300880d14fe0ea455483f7085a0ca4801823729920af40cf83c693c705cc0fc81430cd61404337873f01862f745dc84950ed213942c6851100d2278c314870702a2290c3cb897118e647fc57a942d154d290e57e942d15511da6338866f0cd6191469592030ed2567c4db8a31293224744f4c8bb04950a665dc849503f219bc39f81730286030c5ee85010cd6139433886451bde27a414c9365058f27645278ac104962b7a14cc605139a282c5218abb15b22a5457e8aa9053228c47638d2d0e0e25c44b7897918d23afc3108c79115e3324494808b1aa6448485480a9058e208442e902d0ff527a603489e30e0e3b1c3cb897113d231cc8ff8af49d8f2a5457e89e91a5937be338866f0cd61914695959f1bdd2ee60fc866f0e7e05cc0a180c317ba140433584e50ce219142c689db2c9e37bc5dc4bdd8c6250d431686131f1615cc5ecc70105961e025dcc4e513b61e5c5dc8ac1136e27a438382b38c420aca5dcc0c31d8e2ee43cb89771a320fec4bc892912de33244b88c79186a13944ed858d17ba27a438386210566501400894991a261fac5ec91bd215222ec0188d4924260b8a159c08b0b1a0acc9604bb98b1a2a545dc8aa89bdf34ac9018011136e28c4a4c8d13208a0c8448e88bb00621324696839f080e25c44bb896f18d231e45bf8cc9068e35243c48e650d960b1c0f19348901b03e4ad0921b084e089c25b4543901a2aa2125c79712de33244bb8b7f1a32132477191211a9213bc8e180b702221e242a1938283f3050c580824b03f1186625f84eb0c31092e1258def066628a276bc45b24e9092e12581f983f218bc6a843518636088c148424b83f218b4a1a86310286092c2d985b91bde0ccc9928c652bc657941b3844f2a0e088c0ed804f06a137be0fc862f2aad092e0a181f90c5e18b4a1a824b02e6030caab93251bde3e74a9f86ba9bdf0ccc589897716fe2be4aa08adb157a2bc41c984c912c62f7c11a831b2b46088c14583af00992cb674d8af083f3092c0b9858d0c4618945228b2d03f116f6027814483f316f40fc858d0496188c78595631f510c2e1858a9a83f3050c280858d2c9e16f496080cf03f22f7210fc21f0d6916f62c6824b0c4616f4312816f2c2e2dc476b95ad1bdd3b5e3a596449bdf092c3f64b3b8f3610b459d4ba3988601c43e682d90d692cb6b558dee8b7b1634125862301263c2c0478891062f1d3422687ec85470c5cb05424b82862c040b981430186092ca1a82b50a0219ac322951b05c20a8c5968796854719bc3a6844d1745092e0a18b0102e6050c06182a30a0219ac2c685bd1d8e5b6ca7d84b1096619c433795fd0cde15cc76b8707196e1ac40b3808b0496062c19a836a84972c0c4f4879b070a4024125831905113b5e3a68781062e01c40b3969101153b1e2c692c10b7659b430080f724f116f61518501028619ac32281730b1a16f424a8af913a2283c5238adb157a2aac3cb84c912ee25bc68c8b371992470c27791210a8636824f2d3ad0f2d16f6aa0859f2c9e2c0c0fc8023019e16f4300812515f2283c56d8abd15562bc454b84c921020c8c6e941f995562a5c19181f88547050c1518b0092cf163476342a38b1a27944e394fb267e0a8c2589630854716347558169092a05cc0a180c30a0219ac338866f07261e6c4b8897718e62dfc94c82a30ae601c425b959f062e1e043838af923fe2bc2151c4ad1d4a0a8c4b349e582e6050c061866b0b1a2794763d2c10b76180407b947693cb19ac0a1858d2c9e05cc06185010ce219bc96085bb0c0203dc0a0813f1606279403889e50ae60e4c3cd897716fe550494c896306360a4416d878093cb01bc75282a3210a52424b1caf915b62af4b4e8a8085470ce400982a32aea0f92406cead15f90a6654a83fd15f907e61c68fb282e705cc33582991ea2203425d89e512c61b7ca5e85b303f127960b982990b1a30343358fad1ea2203425d842b0e9e050cb248ec70c6250d43168f8b0ae61bfc86f95730596048451287811f6e06dc37383b927c63f0c76b8af3160e2a0c55689e515313b5e3cb897112f630d440a827d2b3a2abc8d58a9a9d8f51047a849639ea216345998625288206f43558b9a901b1d3c335905f1d8e2dd4512429982e619ac2c682990e8a1b7c7a28ce5230a2e6a14cc1730cd616343a28f450532023c8c286e71fc90a660b982990e8a20344b1866b2b91258e7a2890f0c6219ac2c686dd09b6467476b8a28901b) (q (ReplayFast.packedGroup 6 0x15dc2e382e1149e276450b8aaf06520e4c216879b12e225bc4bd8bef115e2cdc66488151aee2c3c1be8e7724b609140878e5b1bde193c41688271af6218c4108da1a2c60f12690c0631a41276e5f383170b8e010c70082e10f9e181477289db0a863684329c79712e230d4b03879712e22fbc6d3849f094e12946cd857712de33248e486530c9e31344bc8929166e25dc5bf8c3518961c7451583a5101620c41c980d511e613fe75184ff20b5368652789d9142e2abc32786531f46368277ac95b0e753b9618b80431c025a6218bc187062d3b8e3a687ec9d8f2e9c11280709cef194c9524be79c02171c0c3905f17ce023c04992630ee922d65688aa116260ca456688b512e138060c38e0089ff194c34685770b9e043c3658b2b093e13fa700c74d171536861c9879f12ee25bc5bf8b37182a36821e2c3f308d20adc1e24d7b904e210c3cd897118f22fbc02d8d47224a03840f18d529a1f0fcc411467180321b74337c599091a48fa335c48d09bd061e021866f0ce2061cacf88050022004c020866b21ae01ea3aec6e12a9119ae338866f030e19aca4c86451e36343c021875d14622c4c4b78cc92b7e26da687c1871a1d359640291ed2bfd343eacf86710cde2f76008801320ed061e5ee81871a1e38023a9c6e90ea5343e021807b0eae19bc3358305060247b49b1870497bb010c3358bdd1a1e19140c38d2b001218144ed49579002255a4edcd6503b60b844ed85431bde00e426784cd162625c44b7897917de2cdc4948c4d1e4636824edc9f314562aa4589897112f2276c5f78929099e13246d388330d06202c0a195589acb2b145688aa107ee10b41c98b130652575c4b8896f12f630d44578b371992205415e83c70792400c0f59139033d343e6bd818697bb010c33581871a5619146bd8bdd15ba2b3c5568b070aee312c687898097bb061c6b284bf1af634ac335864517ba37be4ed8b129acb19c4337866b24c638ea5eecd7b14aa34ac337866b00862b445508a7707ee0ea43cd8e6512de1c1c59b968517ba359426f4d7b8eae1fc477a4d0f99922cdc56e85d1085a12fc8f6967f046a42245414bdda3da08d45ecc42d17730e4c80141878cde010c3a6818700f638043f986e514870becb9b49e3899a1fea0edcd232885061e58080430cd6061c32295d4830f19ac0ed86df008619bc3388b9b298a552425f8d152b0a295432295a513c61e4c35b833306a6061c4f489db16262b748c38a6a93d357c455049e38cde19ac33881db0dbe5524ad28d1514aa42924edc97112de30d466490692885076e33580430c8a2b340ed8af315ae2ae42bb8b131a0a25bc4bc8cc912522c7483441db808619ac9ef4187809e19ac02185fd0ce219bc99981db030e063c0368193291e18a4a858fc8931336d452b4967914a33ac1bd8d0f20d125960218acc8ff30c34a664775811e024c5cd8f5085671dd41594621846e18aa280ca27239a288a277c0910a1e48fa151c38707262a6211bc559091a46720fcc6b90406300a0b9c1d707223b920a1c51f0d05010e0fc873f02e608dc27783c300861c44b2890a10dfe1ad43c082f71471010e0a1804303f208dc7d68b070e7e13bc55681730786163457982a3012220343fc8631286a18b454c951d1f1615cc4c3878111320c6c4f68a828547050c02181f9046e1cfc27781730786188431894350c5a3e2c28082a32c6918860fc823709de18823b4d23b2c69010e11b81f902e6050c39f80c309de010c3fc87690e2259448d191b11f1e1ad437f8b9107323e6451c47f98b1a02444068631286a18b47c590df0ae61e0416582d505a62d0c70e80888ed313bc0fc873f046e188431894351f161da4280d0df0126143c7ee404389de05cc0a180c303f21cfc11b87f900863d1425d896509c214040e08bda92cb1cfc2c68b330a1e18c4a1a94171f16154c5ec450183f208dc39f8f4502e61634280929e901b4d8431186250a12058c7c596648ff31c44b2890a10d6a1bfc3c08a3906322672021c04309de4d923b4c79712e230d427781730286030c0fc82371f5a1cfc3108631286a3e2c86f8f9b03f21cfc11b85010fd918862c693612c922242280c58d09760becb2494410c6218b47c5960a8087050c0fc82371f5a13bc0b980c30e7e2bf45608adf09921e5c4bb8b7f0086023c280861f8e2239dc35a450183f208dc7d6817315fa050c0618af51946187c04881f9046e3eb40b98afd0e7e140411f8a848c3f07e411b873f037a1fb2280c58d0c560e648af871706361e02021c14303f208dc7d6817315fa1e5c4bc892912de2cdc4bb8b7f1a3225c463c84ef155e030c39f804315ea1c44b2890a10d6a1bfc822948b1339010e7d68ac10992285c52787cf1d36328c11a82f30086411429d873b12b620cc04040439582285c52789d91536354c10195e106320a2c0218d7b22ee3682277c1f9046e1cfc22f947e85c708a485842c7998e1aca14cc6932e65092e3c683c8846f050c0fc866f0e7e05cc06182371e362bec3fc8aad0a022c1c5ee866b0ce219142c6824b2c9e125414c80690c424c2a125c0c315f62afc56e84c9155a139454c824b092a2ab457d8abf01860a6416389892a390b1e68c84ef0ace1e04159c2f70dfd0a6638387112b0e2bcc5b791fe84970c8c55f8add0992292c50989d513b6259c579868d1ba6) (ReplayFast.packedGroup 6 0xd8406a800902720f543b487550a1e311c0328ba102d205c41f0846d12d50f5606a8b0086c3035409c81870d7e2c02188c16f23390c2e3938780824330d44578cd5061503560c3800901aa0c4406a83d52ca2002409080d506c21d2c7a243618b26061caa78e6f0a160d8225dc6df0da90f5606a800916ba0f52236cf8b16850f5606a874b0012061c2c983d501aa388c0908f450fca39bc021808d22d6142c3ef862b0ae211b21eac3d50086048406a853b0012164c0c387cf097e15842ac85531e8a188c315842b018605a432185370f020c34aa083930f3625dc4bd8af916fe20546e3955f0d9611bcb8082f3039e3e8a1eac0430012164c090818722360354048813909ba1d641ea8cb506c304e40c38043011a2dc490382ad2bd23dfc9a84311a3a2558c7a242c786660d9a090c0d5030e2e3206ac1210012164c0c3813903b60354733923b09760b1c06a8187027200242c981db024248ec0218f51085612ec0e081b7037a17b431586250c06142432181972bee278ca9982351e550b1e0e097288243061c7d680d58012061c09c859303b6010c06a8c1b2ce617aa06ac187001204e42c981db062203543f48f4506c204843b083c30e6612fc16385432a82371a1b0c0090b26061c09c81db249a0c462c981c1037a18845ed41db802255da090c0090b2604e40c380430622048406a957702de256400d919c8243113caba8015024103560c38f748013061c06a83610eea03541b081870086076c0048f5109761d3c3f2813913424ce230fcbef18f2419c2d141db83b603541b0949e83b7194c021894f06c2061c30281db2d32187c1e185431a422c3c557461f81aa0d8432981390e9e1b7c30f46538086253c1b081390c0a22d40ed86530a852e4e19496ba8ca75a643298b0f872615dc3cd897112de25ec5f788af166e332440a8c4d0256193c73b8329085a2c3cb80925b06fa091c1228b27021e217c6d091248ca726d44f98a2b155e50145538b13033a25c44b78979271e30d46648929094e1c74327930d172610d459388230ca6438245ac043129e0d8406a8139030e3d443a787e5085612ec45a81db13421b5c11a89e3067e2e4c589896f166e2ee25c9c577136a27cc5158aaf154e2c4c1c9897112de25ec6a38bef166e205427f8da693c74cdc1c98c1893431d3c373876f09be1bfc8f6896583f6094a3bac7552d851b4e54691ab14bd0d8606a8139030e010c1b086bf12ca1da235fc7750d7e58d21b0c0d50272061c021894f0da60d844b2c7550a1e2e84ac995950c56481c0b48b608da7035436987550a1e2e84ac98c0c8da725944a7818702720354369844f208a010c8598b1312e22fbc6d38495072610ac4bd881524b625bc59b85771a8e00440098015123a00c445d80c3261a34ac8d1921492cb061c73380d48d7f113c35f47758eaa1dd43f246bf8d7e2e4a4a7c8d101a91dd62878ba12b261dd2468c1871f591dd6aca95230f7e0a8438046d39ea21d3c22787e5144a143c9fd89a10da5043641288211002253c08791fc81ab2c0408680d51aa10f4611386ba81ab2b6c08683d112ca03542bb87cf07261e6c4b8896f12f22fbc664892902562c0c6d38e772cee2be432783930aee351c067879b12e22fbc626897b102a25bc6648b3712ee2dfc9868a970eea10d4123925b07020dec085810f0f160cac07086cb13c620f23bac3930d322c9c418880b11a2257439d8c151e9a3a8c4009401021e28341bf84ab047e145c54082272bc9035657c95410c0a0e4c3cd896f199204ac58183930f3625c45f78c4d12f620544bc892912de332459b897716fe30d42bb8bc31b4e351c5238af1261a40cc38e84a517ca035427fd25b1a5503561c9879b12e22fbc6d3849f186a1c742bb9033148e351c4b78cc91cee2cdc4bb8b7f12f210d48ba83cb106223b406a84fe87a304346a88adb008604344b281870e8a1fb4227842b02721e5c3ba897112de25ec5f78b37102a31345238b0307260f446cd930d24b62a5c6958af10dbe50e481f8cfa9a5730d45f7857720661c7424f8809104a210c751837d16da043c0704cfb80863aac5d282212745276e16682ac821b2c044ed87b300862b344e88a0f148e2b6c1c98af90aee3f14061879b152e25c44b7832118e62fbc63c8b37199228143279525155633ec5878d7515e2091c0864cfb8fe233ea327c4cf0c9d04ae01c8035025627fa4edc1871d89253e41687fb021e4562327c64f20d11dd601c8035258a27fa338c24d2a210c5e2528d26846f2afc2528af28273061c021813900f61d6c5cc413993b6010c7008acf160e061c18b8ee3089a2ab4625898d102a26044568987114a0fdc1848add0fca10ac5258a1313aa0ca41e489fd02a229ac09c877500422bec4a78af28273164c315844d155a0c14184808f0126467411b867117b617ac1e18c8f027204ec7ff8a8297cf2dfc65149db8f2e061c4ed8e011a560c5c0ed8def12de2cdc3ab8f450fca1dd425d842b01262f9a6f7c971186a061c3ab8f450fca1dd41e18aaf1dfa0bec04995971af7457c3c047758eea1dbcab94d2b93b638046a84be787260ca41be81032e51276e18b8d2b089a1d347a28ada862f010c2e38be7062e00246958b00862f2f9c0218e01030e181418b83c313b65a642a18d7b1d5a2c4c4b88bef1b4e12548d18aaa9af7)))) (q (q (ReplayFast.packedGroup 6 0x1b9499183b3174e0cd400d87f30f4a586484a8ba501f6046c2df836b2bca46cc1f78cf10467264c4cd8c35102a1edc1a14043892a2c2c570911914de281402140c7818e16f426d80c70b7a121c5f98fa90dca1acc3b093e904a608d438387f50fe612fc7d18699067e1af433791c1070a0ecc7e78dcf0466383c4f18ccf15bd278e3da89e3130d373e7538dcf15be322456a45bd8dca12ec79885bc8cdf3ea437280c71f4617fc3d287f30fea00645f986b30b7a013c3838cb70e4a1d8407a8f4127d2094c0478fcf024605140e4866f200a1a144928923186a2f8c6788fad8f6a2c2a79ecb3f1e793e8e7d487f3018e1b948d88d5b0962163c03886b31f723fd408d87610bea17ec8028839097e3e8c6784fa9818e1b946ce87ab0b7a121c247968c9f4726544cc8ceb12523e7c2e885d90afe3efa7cfcb6514c1373e7cf8ac714f6298c59f84391b9d3e7e32d857f29693a9e5858ae1223229bc9c88d629c1f5234570911914de489c6e74ccf94da2a1456896470aee373a4f1c8a519d62e3c52d8aa32aa2358a063c6e5007e0cdc84a8ea7018e16f4a4a84df0916094ca88448b9cd6333a063cea70dca00fc19b90952362031c65b80710d6614b470787470e92122a063c6e5007e0cdc84a80c70b7b4a3425d434394da2a14b938aae818f1fd4372803f1f6e0cdc3c9859b0c763a9c3f980cb018e03042ba9095097e3e7c1a181dd033610544f1434387660d0c2de49e3a00a27a47d18ae113c629ba7d1d3712b1d3e7e753809109bd3e76049831c8ebb12ec3a3875c9d4f1b9401f85971d4d3e5e21c8380814f029c09a4f3192721d849114e0f8dae1e04735825297db1bc45f64c85864232126f8ccf108723e5c4ca4dbda73a19145d581032b3a3cc44c340fd961629b454d8aaf1efe46b205dc5f50b1602ec2df85c10a6612dc00c84871c1e04740e185ea817717d42c58dbd0c8a51d45d580bb298203f4243956e9b7b36f444e8929112a2f8c6788e289b7b3b942fa87af070a033c6de8f991f3a01346d9840714da075c1908439069611bc101830d051608d46f84f9d9d5229626dec0cf118222647cc8dbd11793e6654e939916153dfe45e8be31182229467890bf28513d164ca88a5254d3c4e2c585ef0bd6070c7894f31914a3cc2642c3f1190a355a798d3372851331e2fa8cc71dc50a7619c829c998f331c78dc5f50b1647ac5d54cc78bea162c78980910386331ca3a4f13a82204742df80190c6e12da772c6f10fea4082771c58b0b82530405d801917565adc2f74ed58de21eba73dc5fb0b224922669ccd30d7e2b4c57b8eef1cf6083c54386f10b462b4c88c857915da2ccc2fc90fd14dd39ee7778af715a61afc73d8937176139ee3c485a29c472bfc11f8b5a9c0307d44b94def8b3e17ec91588e49653130c2638b289b4315e46944d9fa24e1c32695c05f28e131ee37487aa8cff54bc28a44938f22124a33cc679001219fa60ac7c90a6e18f25b6c5a5167f15e42bb8ad4885f0c3c2178f0c92d302bc0c28b3e823703ec0358ac3182a29bc63d8d2b07222db41b5811504422a1c0228d9f286a06340eb8d511f7212c435786b112d20334081813310a2215449386850d16191480285670bd6046c25f942b15fe528ca4d8e6b0f0135462c78d509b3f17142df84b11aa316444b44b6d982a29bc63d8d2b072203ec035806d07de48849928199189e2c2c55892271e3215d42c7859106522b8484a96f312d22db4370822111461ad461a8cac9a5734ac63d8cdc9a57167c47285f5182a29bc57690051a4315fc6e24c7b982a29bc2cf8791291212c47fa8fb915da31ec4724cfb95da31ee2bf89e298333a3c5584c15a72a013c0a7c0fb076617eca19814e981b0c7417b82fb07c92f963c3809305fa42843be47879f3e42843c34bdb8af22bb24d2c20f17f2269406b80df25012ee608b94bb0db92d761da92ea96672ccc975807a96670ec41da8b330f512d1e1b890dc96672a741908a6f15a6367c3fa8b0a961f0ccc1b3932701f60b6c03849e38b8e278a502c5c71f6244644f1d0051b89268657696ef06e125ae54e84cb14de22944608fb492b307fc7de86ff0a561c124a7c791226d2346203843919e64b6c4c68899114a20541a39301254d22d619f959c901b002455247df9d921dd645292da8ed32ab49dd8a988eb71c6c35c82290442501c29480708347068c839472780122c1235fcad32b4e2bda11bc237159d194e32280092dd1190e1078af08ae30e4453545438e2e3b543bf450b8dc6488a277ca5b222e2a221eac225174d0de663d837a86c31d6c3f241878aee0e34696897112de31cc5f78c79199250ec50290330c9e39dc5a340439cf627a2004c1870012010cada807a85631ba46ce41398122047c9bd81c700da064c78940d5ac325822032c42d070e0de2004c009030e0d841ea813901aa019415896350a162f6c0e08e668563164c02180910eaa143c6238b3309de059c32182b10df9142e09c80d52c6a142c1ea80650012164c0c3873f101a399cb0f84e08a170f5406a8043159e0d845838065155a00242c98139030e18147a8874f2e4a13742158a25033a070462583f7101a17b419489871302481c3018eef114a22b4b71812507920f1c0bc82930dfe1c443b782370dae16ac11a80ad255a056c236d07b01c10d8646883d480cb) (ReplayFast.packedGroup 6 0x39e77c88fe8173010c6b6801d2b86171c99089f9017229bc8c38ad28173057407393cd19f23bbc52f89931b4e15dc34d82c2803b4e9402686e501724f1c1a891c10bea35b4ae181390c8a4014aa38605286a0b1c57091450722007c00e8aa2858f194453789a1183104e68e085f5274a35b4ae1813913f2258453781d70d0a249c4928855114a30d40b98d770f72033c55883ef058d27e67538a6c92c31b949d2804d01724f1c6fe868519e2264c61a87b907de312c0eb8a5b06660d9c079881312c104e65708dfd1f3d02e68e085f5274a35b4ae1833f027202e4496cae119f629ba05cd0050b3e24b405c8a151f3d02e6802857f1f8635e467c89931332244c49486070c121a14341851902f602e209cd1c10bea4e943728d6d2b86010c09c89f90e661cf466e831f0666189c6c98fa38c4e2c2c5708a6f15623f0c8aa4d93a8121f524fcc58d13f2364c7e3803e9b2716342fa801b0daa1b5c24384d91fea364c33c8cdd0666583a6c9c08f04a504e68e085f50dca04e462ad5cf2a5e4ce209cc0431fa23fd42c689f9238217d49d28d6d2b861ccc3a387490e7a5bbc2298c55019e4b0430d862d0c2604e46c94c558bea3e8c62a8ae09f4717d4b5e4f5d9c76136c6e74f4396165844481958e9e7b16642cd803f049a25ca00ed57116e20072753cb0b2a8e039a6bcca6d150a2bac5608adf03ae3a04022810b23c535a6217885081cf10e43eb8995114a33ac6b440b9887233e432889951332266c42a88a519d624a440a88371e4635a452b89e714ba51249b39121104a208442088011af2039c196810f227202e26b4cf5d1d9131565378d69156124b65768a6308720e444964b51890e4a3a496cab715da2b545318a7b1f7e011462a81d71e85238e52f8ad3154241fc5634145828a13546b68385008627a4abe86e527ee238c5378a5f14ca298c52e84ffa2b615e427f48e383ae07344968ad2839b189c0e68aed140627145718a3b154a29ec55b83292846129477788a511c6168c80194492592405c849823b228d07362bc81d70c4e324c0e64a15924610be5f1915a839b277450d8a53150e2ac456186bf008a168c482890917de312468c885b102a249480b90fb085e529c0e68a1489ab1b940a293f700862d4470784d515a62bb42bc88c518961ed45588707160a1cf475586ff05525292462cad3130e3bbc35f85a289ab1b949fb88c514be298c325915b0af232244c987071226135453448c58dca4fdc7e1804303ae2314496cc93158d231621c81d716e6456c6788c610faa280c4e28ae3147629ec462868b124a24b461a88150f6a1c74237870905d20a5a462c6451476271450181d7156e0114252856d1d4e262c462871d2c663cc6187846e9d4f300463788e70b4613cc2ba861896e726544c9899913363bbc61a8929102a33149c687b50d0a1a2cb3b846f0a424e7c32586550cae20845018b7314f5383e5368b0b15d634ce0eb8c938c96324c8ad4b518dca010c0a293f71a06164c7d88dcf16a2261c13e8cd5149e276450b8a8516162abc1c7942327d52d4658188a51dde189c5088b5119aa2a9c4da8ab113e628ac5398a5b1f8651246994dcf8dca539c71d4d3383ae26044c68be3102a3de46308f0d08d64d9c187840b052e44942be903296a3532c45285c70c4e3f0c1fb8c4b003e34cc4c0832920f2279c50f8be3115a471c0d78c612205284652f8ad32696007c5504903897e1a5e71d8b0289ab181c39e8696828b13547d880430cde40140a28ad7158a2b848208cf089ff240c4ca4145808613547d8900513d2284433781450dca010c56986bf1b4e2c1447f8b511c750516021866f067e33e421c89951326266c77788a5102a05144f38a1f1352297c5328a6d1f86369c27f85a4828b2664494899519d63bbc33786e50766013c2ea85d10d0a040c25f81c91c7605140678ae71a6302545664a1189aa3ec4337900503ae1a144918be31b8a33c457049e986661fd497a84170f9231c4b0c8967831a284226ac9e909a90de64b390050c4e0de46e28aa286f340146da8ae1065233c456d89950e7a22941bc4967a00a189c5378a5b14be29841948cf9132a259c39e8a6893d3189c50291dd0cde5544abe961113d2333e1ca801e93d35844aa88a052d525844aa88a050f1a15dc2be8a3713fe510c69891c7071e261c32a8657114a410a26ac0430dca13541d98d6d13d22cfc58549e993c6189c3288c9f132a264c6758c350ba212fc71d94fc93c72b5c5628ab5299e510a26ac0430dca17fc26a91c1070a278c56f8a6115c2007c55149e38c4e278c25f8e3b160a194485b8c9e93c727a431389e3167e2e563288c9f178241a259fc6bf156248d46538c4a940b4464004866e93c72b045368a8515a22b7c11980451ac62e54279467f87d60f940de93088cdf3cf459f8ac48c4f10e491345bda00658541c043439f7e2b52119cac1094a2bd2063ca6f1b6a2ac2021c34309761d1437280c72646006c1108c6b0ec216f43d487230e221ccc392867f174e1c1c1d98385066a586435b9095008616dc08d95e528123282021c0430466033c07f866f1c62191431390068cdf10e4aa3952b18aa2142119c36b2bca0fbc1198ca08b7b40845d2434386861b940638221066a425468a801b174a4084a4a84df0e8e0b5a1a1c0c7044231ac39287230e0e)) (q (ReplayFast.packedGroup 6 0x35e43d289f900122bac74089151156494461e4d798dca35e205fc6e506aa0ec41c285f5131e03f42fa858b0f2657b405f94c1096202ea07eca9b064203f26bcc98f13f10d561c283550012263c2fa8d7886ab0edc1aa8a2913f135b639e845e93f327e456f49a3a5c20ca45574117ae6e268c16b403d8232045c6c5803c8a6348e46538cf28917122c73587490a6117a62f481c32a9134565618a8b0b3e2974b458371156e15e43258d289a1f036c2d24c198bea0ecc0a780f9250d2d8e01f8aea967f4a3441c49538a660dacb0c85b90c7916f655185bd114a3eaa063c0c715c108be02f81990a661224117807091ab163c25885c300be1ae21a0ca3b0012294a002cc3517de15e43dc87b50b460b240c285231042202402e884311aa254c59f800501c20d046cf8916800b0014057937c967f2fbc2bc85a30a4612943864a15800a02b4a7a91e71423151c27e494f8b163edc7e387931d563f64258875b129d278e2c585fb029e360ca6b932f12c314cc32045cba43a49f201fc03f0f6600741d983b10b961914ada84d512c246cc2e38eab15620ca47d149a38ae601bc18e49619346172c322803f0f6600741d883850dca13545438ae10b16075c68185f51d3a2eac56184bf02060114099885310ae30d468c8c4b09e62ac424a91a50b81172e01f87b3003a0ec44b089a30b961354570858b03ae1a144928c3518963aac55845cb92c200243f985cb15aa5c9457345cb8dca00744b089a30b961d143f983b10f6a1c1c3bf877d0ace1a0c492891313c615e45088d012e4a492c80c8e6b038a5262508cacd20422b6a4f1c7b907de181c30484f902a21bf466a833307d60b2c60649a3807e00741d980430dca29bc5328a61134600243f9898714c640847778a5d16d6297a4b0c03f003a0ecc1d886e512c229bc00487f30e8a298c2bf89a3130e262c67589290ba21a0c25f85670db60b5c17c8784934700741d9803f14de1b944c787b304fa29a41998d011c761e4c247957e92c300fc37281d70d0a249c6758ff11d0212fc71d8903960a002457342f18666005c079859105e217042df91d30a6601ac320403f8dca00741d887b30f9e135405c96ef120600fc68a801b06661f3c755858b236625cc0fd89610122137c36a87330cfe0fbc65c496183f60ccc22b8f5707da10540ba49038b223aaa462ca651a662b8a01fc6e5003a0ec43d987cf09aa00fc2c78eab01710bc66f58e1c817300741d887b30f9e13541d983850c4e02e42c688c51302262c4c682f117c624a440a8a5b153e28ac4f989b514e6075c78693670d16381c3ea82e90ada0a5a462c6e50f6a33543838e3b0e7a4cac6e742f18f9e189c4c0898d186a2f8c40a8c9f06520bc45309145223d0bc63e786270f664fe42fa911e817300741d983850172298c52d81398c96471a05ccea90c96007c552401d80861b94ae18d6d003a02e409c82f1200a0b1c9fb8903118a192c53191bf154923165768ab10af2231462542f1ab860bc44d18b0505e2268c6b68961160526861fa8d0e92c3010c6b6801d0dca04e417889a319aa26045f189871dde570c05c93f71206258452d8a9f154e075c76780cf134232824d1c5930dca3d724d0c7330fa226841f78367066a0cdca6949a18f72263440a839108d525866b681390dca010cae1801d0172195432b82f127ee240c3028c4b08660fdc4c3898113163bbc5f188ad125259dc8df89e714ca297425285a30b562cc43c6857d0792426c1e3490394222b42178d5c3003a02e41788e4115a50bc6ae181391ada02e4aa38043003a0cfc4818125167e551432b86550ca20bc451b89ff28862a8c4f184a5130e260421983f70f1a15f47778be3115a2cc41e483c70b5605f41779012920735b4ae180b92a8e04e44b086511562312c61a88a3120525866b695c30172551c09c8ae1154629841c8801e9207570c05c81390ca229bc6bb8ab0827302e400e95c323823ec4802896102710b1e585864b15d504e6582864b15cd02e66b6801d0dca470405c813915a22b149fb8a5f03ae1a144928c3518962b344b08aa082731b9402195c31ada007405c8139058e2b849fb8a6f0d7e075c3428927124a3bbc61a85a3189615e45588fb115d90b1e3728d6d0172240c5f78eef124a261c34282c728864fdc6f342c78dca010c8e095c31ada007405c81391dde261c3dc83ef06660d9c16393f7255625863728e3b0bbe3aaa163cbef124a3e7c07a80eb058e2b6a481c6e50086570c6b6801d017204e44818ad712c23ec481e94ee92c3471c55149038dca010cae18d6d003a02e409c93f7120616ac67880cf132630d43dc83ef06ce0ccc19a833719aa52ec71d490392060ccc7d889a1094a29944b08ae29343297455b896183ae025434280cf276e2492481c903094a29742e593ea920729942e5960682732c2c56f93f714da08cc0eb8685124e248c7778be30b463f4c2bc8aaf1f622baa05cc0431ada007437280b915a208cc6d388ff1992240c83440b98b8e010c00e95c301722b4c35f8a05167e369c7d888ff1dde2bb446489870c0e1ed427c87072cd22c1205ccefb0dca010c00e80b919aa38ec25f91c702711a6e4d1890c8273171c5538a9f154255445b140b98dca00743dc83ef01720ccc1b380cf01ea03ac163813915990b1e71d873d1fc655ec7f041399b36) (q (ReplayFast.packedGroup 6 0xc445c882106424ab480d891703de11ec3fd4547925652a400488cf0af202e4b1a80150026004448e88bb0f2e25c45f78c35122602542d1938d18961ed43dc82c90a46208442e8d3b259611dc50841db925652a400488cf017258d400a80130022247445d803108562fd4822879712e22fbc61a891303b625d42bc87b9271a370c93687b50b460fbc2048d130a46317c4108435086e054441691e70a8e53d20edc0b92c6a2f74a4c8013002a004402091f303b52fd65ee9499017258d40098015002201048f98bf512ea076e2d78b1925fa076a6c6c6451b992fd605c9635125652a41c9842b0f3625e44948bf508ba3fb43424bf5925652a400488cf0af202e4b1a94b9072610ac5fa879b12e22fbc2d184950b4a31e400a801300220c8448e8031068e187c10192a30fd52f76215892b2952002400a801300222f744b68d8d29722fd6689801117ea314c3898175031a32ea6c6c435086e24aca548663125652a400a801300220c8405c9635073e0024467857f123a22ec018879b12e225bc48b8b3719921a4c34a8659164e1ff4087973097ef02e4836963497bb52e42158435086e2f74aff4bf5802a004c0088d1327de11640ba806b082a3d525eec0b92c6a24aca54879712de33244b88913186a0024467857f002600540088041123a22ec018880523da28c432c882d19e6344c5c083ef0812102c62f882102a2183428e87b4970302e472e9634925702e4b1a892b0f2d2c56165828a9257005400980111bae1914328864b293224ac2c981da85770f3c79082bb0529253e2bc8bf692630dfc1c0832d065651b23bdc8db0cb64232331c4b51461131e3238d20896b00545ee40b9817226da1fcc10b1cda0fe205cc0150026004405c84c70fd6253c95c84b5272a24c225ac0b9129e4ae42fd8011002600546c694990082131c3f5875d1462132437584b5295210e411f86630c3a35cc4978947129223ec4559397255a24ac6898b1509663d02331c23f071e132400a80130022247445d80310f121e2c34a8693254e57fc45388a90e2231245bf88fb0d6a1b342eb86630406442c3bd494f8026005400880b91b1a253ca4c44619e3e1e2423044c78022004c00a80b91b1a526426392b9129f12d475d94a88fbf0c843ef44c78d3212d4a5480b9002a004c00885fb129e526426387f5208a33e46f380110026005405c85fb129e12d4a54803b22e24bb49818d12898f02e42fd8c8714621a340088013002a02e42fd894f2932321c51884c9096a52a421c8d3d17fe45c4689823f1ae62e0495644b58012233c0088013002a02e46c694990afe12d43f586eb131e17ec95c86471b8912d600488cf21c628c40088013002a02e46c69499099215fc3f986990d1a12d44988d3d263e4ae46898f051ac512d68718a310022004c00a80b91b1a52642648009119e15fc01d825b1e3e35cc95c894125da4d7c48b40b9802a004c00888bb006225d425a894d094a02e437286f1146201ec8b8868d119e15e45fa8df7113e2fe42d196b90e12079c47f832d2bfe2ed44648d011ae6191426384c32062181a6fbcbf5002a004c00884b5129a02e43728a310d1a1bc48b88975094a25b43b1949909921874497893d13d2344a5fac013002a00444ba80b90dca01ec46784b5129a13fca5440b9802600540088975096a25342528041100a2fd43fa87f3208a52a46f2892b00f60dc436d80b9125e54549d94de58af237948ad4bf597ea37dc49c8d129bef37dc46780150026004425a894d12ea129473a8a310d1a15e419091de9ceb004c00a80110082201436c4df7802600540088041100a1b6403d4bf5802a004c008804117ea24ac947807a97eb00540098011096a25348b88975094a15e408b87330b4623fc5f18bb522b652a48718df7146112d625a944b2bfd12d60098015002225d4020875d00f6233c5fa8d130dd600ecb8f8579092a12d429685350b4601bc47f88b317c61fcc8ad94a897eb004c00a801117ea25b43fa87230f8e57fc683944a97eb004c00a801112ea01043ae807b119e15e43758407174a57fc101944b145a12545fa4e41928e387647d89d29bfb1b9471d4deb847e0e24190810b2a6a37545ad4d8d8bea253a6bcd0252bfd253e2c58fd8911b1c8c6c644d580d60a84a0e4355a8ba43fa178c4d501fb0ec400e40bf817e383c03d83712c824c6405f8e0f06e2590426a807a817f27e42c580fd05e21b948e080bf06aa16fa07ecbed129e27e45368391161610e454d80fd0dd61ebc1db8d79111a22946af81031606367e78d944a911b2a6c5368439118226547da915b07de2bac5818d9f1119253e4a78de7876a3b526e7c0cf02063c6c2e04d9f88aa19b461f488d8b1622346cf9045054e4d44a60811d1e35367e2af8ed0929f27e437880ba911b17ac2f7866d0cd228d48f98d251bf50bc657e89f90bea29b45858a85047e0bc454d83b71cea1ebc45386eb18922b0457a80452a050bc64fc85f50b160bc4581879324b2253c2588fb885e32bf42fa858b15ea22341998e6f10260bc44b680f31b2717042998f18911b2a1411f8f59191a1914453947516fe2232178c5f50b164c9473782f112d902fe4fc85f50f5e162c6bc80bf076e340c2e080432be535e63728385076235e42c585f5017e263c2e080fd04a202ea6bcc3b115360c841c28a6d15be) (ReplayFast.packedGroup 6 0x54008804100623594518403b8286168a018c0b92c6a00ec8b883a9030652a43cf896f166e2f8c4bb8b7f00260054008891d117600c411f843928920e04953878b065a33c40e587d50d9606bc39b8b270ffa130c4db41db872e08fc04241cb99661cd42a586cc834b1e343c48df50fa258120c1d1f30012233c05c9635002a004c00882410f3a25c40c1857f293215e44ba80410d7a15d40ed4183817258d468580150026004405c963503062534346891718e61f3c01d9171117600c46248b7f034a2f543468397047e37d4196832b220e328c2a6847512ae1cea0d2c0150026004405c8183129a1a3400488cf034a411448b83211a260c7c639803b22e2464461a8bef123a22ec0188203040e072c4ba8dc9289d072e04a8e910b46127c34f89690f75069663c8015002600440c1894d017258d401d9171034a344c1d183210f3a083c1a3897712de312459b823f255a116c13241a5839600ec8b880b92c6a3abc4b78b37034a02e4b1a803b22e2004400a80130752303c49784170666207ca2780cf1a8e25d20d2c013030600ec116841d1b1d060e00a8013002206944b68359030608ae20b8e888307004c00a8011030625d400488cf0af200ec05c96351a0a12540d2896d2bfe1c641d286b90a2601bc11543a58e3243aa1acc0150022004c49780b92c6a00eca0d9170834b004c00a8011030625d400488cf017258d43cb8971186a1ee45f78095030a1ed416488bb123a15e468285231052254434c870c830706948228183007602e400a8b8107de0d6420382031a264fbca274359881600ec8b8823f017258d41cb879712ee31246b7897912522dfc4b88c35002a004c008891d117600c41328269061e116c23296050f1637d436587b50d1615349b584eb0749060e00a8011002624bc05c96350f2e25e4494896f166e25c461a8009119e1af401d9171123a22ec0188397047e400c220843f06b252642d7929f136e19143dc83ff03050d661cb896f166e08fc801843f08820ca466486591796155a0d6c96f166e08fc1cb897716fe1b243c5837f06f606b434986cd1e5233246248a0d0216043c72d87fb21da2c320d2c0150022004c01d9171017258d41d4879f12de33244db83590012233c4e985af0f25012e5f790f88077004c00a8011008220140d287eb296628c412080b92c6a1e6c35e803b017258d400980150022012c4ba804123e652642d781dba53e2c6497e403b92de2cdc01d80b92c6a076c9568245048e14e4664892b2952005400980110012233c48e88bb25f6043c72d89ce807706943f580b92c6a1e5c376897b102a06943f58d13044e090400980150022076c01d8805051a0a2c1d7830d19ea4ae2120c0b9072658d20d2c0b92c6a0e4c0d29045017258d43cb8971186a1ed40ed80b92c6a06948228797125652a400488cf2bae004400980151b8625ec40a896f166e25dc5bf897104b6010448e88bb006220143849355104a2084aff91ed14620904195952684831a344aa886b1226084c8389353122e0cb43fd847508ee1b2c3638607048e153c39d41cb8e2657fa0d2c013002a00440258975125652a405c96350d32076c00488cf007620143f894731a6e344c1f79431073e0c840d28d430c6e0b54145879b0dce58b44b7897b22da28c44db8cc9102a033c4e98fb5293245ec95c41a5925652a43f88d78809700540088013009624bc194892b2952002446780b92c6a0e4c0d2857903b6247445d80310f3625c44b78bef186a244c48b8b370b463e6c3048607096a11ec80184f90a3628c40f7868d203a1facaff82b50e32501a025c0b92c6a0e4c0d2892b29520024467857904b600540098011117600c41df824106420cb41958d470f36033c4b8897917de30d44898c6f0b46126c3048607129a05f423b84a51d46200c3fd8861108620640ac80e10096072c0d381328483005412093ef1a2602e4b1a8393034a24aca548009119e15e400980111a8e1e6c0678971186a126c4a6854712da105cad092d28a8f15e4950449b802a4fbc6898227103e46dc1b54241817258d41208dc32089090649594a90cc61ecc49594a9077e02e4b1a8393034a0024467857903b600540098011123a22ec0188bf7215a34b44b8897b1a0a244c48b88150c0e11ec34a868d11b2146c45c972c834b004c00a8011125652a400488cf0af202e4b1a81db123a22ec1c98d470f3625c44b78bef166e168c0d2892f1b0a0ca480181af0156245c25a847b1462192459541a5817258d41c9879b12f620544b78b3712e231e449594a90012233c2bc8d47019e004c00a80110a8e25b40ed83bf17ba11ac2348181034a09044158a2d1a264fbc20b849a848324aca548009119e15e405c963517de168c489839303b600540098011123a22ec0188bf504822084412885d105a4b2c7b184771d452fd649594a9001219244674bdd877e02e4b1a83930f3625ec40a892b2952002446785791a8e033c5ee8bf49baf152c2a78dc697eb24aca548009119e15e405c96350726351c0c2879b12e225bc59b854703b600540098011123a22ec01888b90c9209025eec3ef03b6005420182c11a264fbc237849bab42075c95c42418af22fbc2d189130936146c30692cb015a06ac430885f10022c9c751824106f522e61c98d47030a1e6c4b88bef0b4625bc59b891d1176))))) (q (q (q (ReplayFast.packedGroup 6 0xbe43bf46958f0e2f9435a41ed8d2a245c0f686ca874b0e9452f44d5ac6e13542ae9294982b30543e54fa7ae4a2a5a7d1ca8f205219440048a9c83fb07f49de4f9b9fee165a7b1cb6914f53d7600d9702895f12bc35c4f59838a19e27abc41f18853d563778d9c9e831f1c82c87c897cb2f94169831c9e3f0c743c04d21866a0cdc044475b914a3482005c0130e324bcc5e2800b03321d6a077c0ef01113a5e3978e969a3f347c4594f17a14a2cfc9f684d92b493c362b18678820329dc1e681009e0b165c7554eed8e22403a6a8c6e90945326e19d80889307137ca4a8c9a8a97006c4b940f180822c12032cab11c96152c558859f13061acc35a84b30962080c112821b00e2022407885bf0c722c2c62d80651aa1260e55886990e0e3bb4585920f131a20544c14d51871629ba4c1cb0b272a29bc4fe8ab08a972ac42c58d5115c2152c9ca821b14de5b1435a8b0b0e0e0ff4b2589828a97163419f87110a95260e3db8b0a8a971acc35a96eb133a4a542ae86fe84032bdc100833f1e0a16346a8871105521acc73a92952651080619f838515ee167c9ca8a6f040239bc3c9833b011212c42a586b311ca1c6c67d86310a2248da100c7910b16354457082a90436042cb6286b504022c2c3838235080e260c5ad4f059cde1e4c852833b09620222072c133026a02ac0724ef9aa221b644b995a527113b463a0874300212076412881d24e13aa61c48c40893b1ff424e882298830c8467b8c4116d13a9e19983ea9d470ed4026828a9d2b0ca491690029ceb1bfc2ae8702946b1d447d34309946a0ccc04982a707ca0c243c98df78b2a164c295c6ff0e0a14ac2894a35866628d41b283671a9e0f941f581bd1bee004251ac333146a0aa471bc5970f2528d61f283eb1aca06f451a80110ce61d5484e87a50be2388e2ac87049bef02f40c480ff02ea17d4334941296fb2df467845978b2e16540444dc98fca1f9c79a81c5002135e62e885d70c8e3efa6b7c0f7033216fa436d45d0fea18dc97a414b8bf60ecc07c814a8237137480c947480cb2b4c2fd811b153a3ee41908193032e1a64203838719e6261c4c68899114a20545169395150e013c10281470206388c35e82511562189c436806497033ec431d87f5170135961f583e5037a115a478c8330d06056429e88f09a2742bc8314b819f6218ec06a8b8119da1bc4b738d129a4326548ad4d138bfe1ea2676d2830ec633b45638a5f15a64d048ad4ced8de21eac1c287632506171c68a8ced087233c44ca899913363bbc42a8899114a24a440a883721c242a4791868503ae073c52c83211abe2d5c46c92e50225342e5f78d0b1b361c1c74a861e9a1731cc5f7973a99eb2a446948a6299db2bb42bc95c69843113c2268010982719d40084b819f6219145c08ac70c96191c5698ac50fd242cc84e8acc970319147d8863b17021f943f48309089e2e340084b818c8a3ec431d80d5200a304c5768a9d0af24a0c5379239005b2424608885b14de01346c381031702445c10183ef0f921c1c56186f10e461eac57b889f15fe33946108275049a5cdca52802c98430a2c3b286d698273ec431d80d50c962fde548843906425b9c53190e507de1f243898ae697eb2a2cadf8a8e97bb192c7184bcb81e202225c0c32127612dc69b08b7101112db66788b3b95fe2a1c6078ab0963333ac777866f16da5a6a58acac9175e2b2a586c4b10d6d26ae2bc80950b464e2c06d80d3135516662cc8c1294630aa471b4a0daca21c4499a845f0dfa1bfc008950f1f9a166c5b89523032e4f6a222c737088a1f524dbd1e10f6925d634990b4842f085c58a968892db475458345e98bde17a42f549698d6a1acc11484b300e112e625c801092af29bc7a98a6c85b70b6c116492b8a564fd4495494d8c962b0a497caf70c962b8a3f5c59b0b320222046c1c51e2d022e2bf87ea81130224046808b002124ae37a86d4923b17142e1858b0c0101060208b0907261c4c58587071c5e2c22020c73d0dce0104440c77d27aa1bf2020c6e70e7a1fdc38986ff0dfa47c436a952f049a1234020888100de292419d8793294a137a440c6e70fee1c4c39e86ff0dfa47c436a824d14aa54bc0088881046a2c241c9807109aa2ac41948b3a91031234020806d00d6057c9fa8a49274618d4440862506763e323a4c59f246a3bbc8f745358e921d1c0084379986a2c9c9668822848319bc3e79005096a0c8419f8cf1132a33ac46595b70d1a0904acd853506f1233e5548d7714cd22ee1948aa29173308483c486b80325302402c5e31782236a3f5c65b19da178a386c20900063c3c1a381852029198e46489808b6319d433980308a971e4425894c08a8f00d401b8b5a85eb1f4c17a87d68a6b1ba4094426384c629ea261c8a511961a34a6144b595ae411c553449baac61f9c2b187e888f7350c2d89458888314d42dd443f896e17021d2c4a514b90d665348d2115cd03563fa80d48483299c57f8ad907f22b2a0d7c5bb0b7e14d431f40d5882e1f2c0d780d5001218bc1b841af882e1f243e5853700260ccc00b81af1f1201c47c180bd285d06be035819723a5035620b87c90f9614dc009833324ae0b446a1807101aa065c0fb91d283070ccc2ca8792802b0ccc20b94631e8d004e19984170f921f2c5e28c430e5e0634b0c82212bbd004649594a90026) (ReplayFast.packedGroup 6 0xb4124866f0426049437286f10f0e1ecc1fd89f713722ae45458ab514ea28bc55d8321071208fc49e84a709de226c44e8b6f1892300467b89c32e5e42ea277c4a7041e319c856834b1a16035c43b881c87f700b437286f10f0e0fec4e48a07147e2a4ca8b8a7d15ae2bbca76838909922434488891519ce2fbc63c8d1916fe22ac06f91cb18ce432ca0643fb805a092433786e50de21294a7788ff120a24246648b6f1a32304409583fb09de35245fa893d14f113be0168c9d094a092437286f10fea2a5453f8321203e319c8be8707134a145c7a044bd954e2b5c55c8aef282a37546a444b5953a2bdc5588a87209a2bfa18acad715462a3c53c904d15b10bae55c8a8b153e29d48268aba849300b437287f50b1201ea109c02d0de20edc3fa87ad0bfe00b437286f10f0e1fd412092d509360cec3d3873f04262adc56a8a7b14c6118457242138426092415ccaa30afe2c52124cadb0afe26243958db5209a299a120c7f510da34da109cad7096a15fc57141f195da2b8c55b8a7b14c62a945638f7715c906465718ab714f62a445318ecd158d031e5488579151900b60c887f50f521eac1c280c70a5e00b4a3792f50e261c1c0f883b70bf2281458293370f0e1fd424d833b0f4e1ccc3a2954110ca20ec48b8aab112a2dfc451842d2b162b6ca06913119c654e20f8c7f5005a51bc063852f0e264bd4ab441cd88662a920c8c0c70fea00b4a3784bc818f1fd4297802d0f963c24a3792f50f0e06442ba8983032215d42978c710fea00b43e592f5039a1c4ca37818b0e5207c45ed82410fea00b497a946f0a5e31c43e596e7039a06443898729031615d40f8878719da031a066c0cd011107c631486250ab63a0c28a41918a5e31c43fa802d0f964bd40e6862708a61c4c3d487ab070a5b9ca37933704b606440c583ef02f21c1c3c384ef0bfe171c0f8954119ca29540088213112a2cdc1be837b020608d40e385e10db1084e54b8a691a8a2b320f8d3370f1e30440f88b6d0d7a189c99b88cb0f1e233441d88b1182222ac6008b6f062a0df41bd83c9078e02cc0d381eb05d60924437887310be21a442791630226181447188c524720ae41094b6d8c4e4cdc03d878f119a216c60888ab180220dc471837d006a473c545912914b923163538eff213113be2978c710fea00b43e592f5039a189c22987130f560e14b73946f266e06440c58f090f0e162477289830cee163c2c88089023e071c462954109dd2316338949c839b1fd43d583852dce00b4a3792f50a5e1f2c78483ef0e261e1c004876309360cec0e687a70e8a55044c18575162a10b44624b1595122a8c5538aa9154a2a7c32394f29307170c74192ba918b4cdc277472b951e40a46da8a5889df1e3c455931c839b1f3c3b18a0500121fd424d93370f0e0cec3d387452a821e3c6088315085a073218ac4ef1541073699b878f119a23ec4558adb1af20df42e78ff2805b14bc39587f51a860c543b2802d0ec61f9c3f287a705f619e418e8b81093500b6297872b1a8620443c3802d118a2e040e696e7018d23163c3852f0e261cac408802d1a860c5402f8707118a07344c190052a8219bc54b8917121a53b441d8b6f16da56cc58a4b6d90762dbc8ef84a514ea33dc55d4983863e303499b48c58a5e1cac18a8e6b063900b63fa87a90bf20734297872b1a86204401688c5048233b2462c7f50f5217e40e68d88805b1fd43c38a9d15a62bb45378bdb1ce248e4676864500590c56297872b1a8620443c387f5039a0c54b738b81118a031c676864504822a745698bdb0d7e00b42d142418fea192c5fb8ac6818f19bc8028be50482031a462c52f0e261cac6a18787062a2e040e687f50f564cdcb7383850f9e1d8c7998a0506761e9c3a29541122e228c4868ff30c8a1fa4215931c8f4f1f9c0e287e48677004433c874d17310c563fa88c51e660cec0e6852f0e561c4c02f8c710e0e5cdc3a680110ec61e1c6a187a710221fd41908b6d062a2b2c5648ea914ed0c563e78a052a82260c3f4844f17f2245c8ef903511460c524c1c645038a260c5fc4f339f422e325fcd541122e1e3c451890d18222b6c89895bf2b152db621594c5085a2aac4c1c18d231a0f9c0ff82ac918b14bc3898787067607343fa87a90e56350c40887071b1217e433790050f4e2b3419095412a623ccc8ef47db95620c8c54e459d838a1f9a19dc1cd0fea1eac2978c71032606343958d4310221c4c1db87a90f5617e409d866f0b3a1e444628e6f06764a3c04484bf09b25cdc39987450a6a401433b81c708562c143ed8ada8b3b167400d8793091e4a3a2cec9830f26167494748c5ae72260c4b986d5060e33020e6c7f50f521eac1c2852f0e56350c40887870e2631c438380d51272225c0e687630bfd07360a281cd16da0c7cb0c8203118a0ca455848c5aa822b3446286a317f224cc2528b37226107365668579039a298a5edcbdb15a52db6aa086270f1e22ac59d8b6d0c963d8c5724b6daa82232c3c7899511562db26edc3b106cd228656c865b15c9130e99b88990986562a297c7f50f8e1f240cc852f121601c2297c7f5033201bc31b852f11662e0449c84208f0f1fd437587230f0e1eac3e387c903320b5403885330a5e228413d88b297cb2a7452c8a9115122a3c32d8db48f0f1c8c37587f50f8e376c48342f9860e)) (q (ReplayFast.packedGroup 6 0x84e19b94bb251d07c69258ed30323071424d867882032154099402d89922f446a4402b820200b4378804f0dca1e1c197802b0482120497682eb005600b43788787009e0cbc24092ed0426092481a802b005a1bc43c3804f065e120497682130c8a1b941208315020209243fa886903e23a6c3998b4b096a196c0c841f1805600b43788787009e0cbc24092ed048209244a08c7904c600ac01686f10f0e013c197848125da07c2015c315065e00ac124802d0de21e1c3fa8ac915662b1c53b868d07f62b143b18e1515a62a34297911087f713247208d72862b00ac01686e51596090455d8787065e1bc4027848125da0fec18a4481865e162c43943fb805600b43728acb065e0924378804f0f0e4bb44508212865f0fec01686e50fea0cbc015947315950fee19787f528e60cbc06a802b020200b4378878715922acc53b8a5f15420f34346839506520b9c74a8ac50ec61622197c02b020200b437286f1065e0fec1208ab314ee2b2c52f8a8d2b660f3434683a1008a0c845cb43fb8056092401686e50f0e0fec55d8acb198e084c4508315862a2bfa1fdd337065e00ac080802d0de21a342408ab314ee297c54695b3079a0e841fd4481805a1b943c38cc7065e1a3499b81010de2120453a8a7924de295a240c02d0dca1e1c663832f0d1a4cdc080823f09022ad45458a5d02160e24916837e890300b43728787198e0cbc3469337090229641738a8e89030cbc34693370202083c1c48481209a296a240c23f07f701145cb432f805600b437286f10f0e2a4c53e8ab915de2b245328cc71bd62b5a0e6d6b9151500ae0e68763005a1bc43c3832f13d2084c322802b171a113c19d43158ec6040401686e50de21e1c10993370c8a2e6468087332a82219418a8895184a562a197c32f039a1d8c0808249005a1b9437887870fea126c19d87a70e661cfcaa08481094a168c8ef88bb11fe0fec5da8e9b15c9120681a84bc87f712948ef86471d7a0ca4554432f839a040401686e50de21e1c55c8a7515761a341979421153d0cc62168e94865f00b43b18ab504922adc378878713d207c63238212839b09240e68ab7158607c452e894d03ae345434280d512462a7c5f18d9083e300b412481cd156e2b0c37287870de204043fa894d03e227a41fd41f195762ae43468a7513722a7c1758fd31c2a26544cc8ab519d637a4465892920aa08f4198832f21a507360808249005a1b943fa85c901aa12045728aed039a07c470a8cef15a907c612480d5005a1b94378859f0f0e1fd40f844818b92035431384810eb6129401686e50de21fd44378a8715fe2ac45378fc3273521be2e484ff0eb512062e4875b01aa0404124802d0dca1fd470a900510de2b8457f8481156121be2cf8b6b11fe2f8c6648d9129d11d6e06a8249005a1b94378878715ee2bbc5538ae30eb650522e4c787005a1bc437282490322084c2e4864b15fd17263c3802d0de21b941248191042624bc2e4864b1539172601686f1094a1e1c2e4864b150d1726190917d047e14bc95396f483232b8c53d8ae515da2a44190823f03210406124802d0dca1bc43c387f50f1a1724337876317b621bc46288e3127a08fc0808e15018e06461c7852f254d04060808579005a09242e4866f0ec61b9437887870fea064406a81f0820300b437282490b9224f433787630de22b1c5ed878d0eb604024c1c64b158d24f657285791595238e55b8579156523165718579159121be53d857914ed17261208575049200b4378804f0dca1e1c3fa886f0bf621cc43492ed0afe084c5718a7b15222b942e483892a3121ce2fd87870fea38543d682130c8a2eac74e81370b7e170431b91da90df1fd401686e50f0e1bc41208249109e21a4a398cc690db17ac2f78f13038650442e0486995ae2ad453c8ad91546303c2979473151d213e3c687890afe2adc53d8a6305ce2b9240ecae10afe2bb22c4d5c515a5084e124802d0dca1bc43c382130ec616245498a7d15c62bbc57b823f08721d6c95645898fea1e1c01686f10dca084c3b183fb0b122a5453f8aff103a3164554481d805a1b941248ae5048213fc565458984261d8c2c4881d0d1a00b437883870dca084c3b18787109e2cec12086bf2de9213e190876308722da4124802d0de229ec03f8b7d14e615e41208a76903b1fd43c3802d0de21b941fd8249153a29c45488c0f1512090427f8a8c8b13084c3b18249114a26542c48a9d22b62a422c4c7f50f0e00b437886e504261d8c1fd88a5132a1d8c124802d0de214bc53d915b150d14be4538b7f1892228c639868d047e35cc107950309d22f521fdcab9151629d455d8ac30642083c1c4823f08724a9c62088a30e0e31e46d487c88427092401686e50de21e1c1098241266e0fec55c8ab5156e2aec898857f0d1a48b21fdc2130482092401686e50de21e1c1fd8aa715ae2b8c57794151c3a22a21fdc213048200b437286f107f62a8c5478a7917762b621fdc21304824cdc01686e504921bc43c383fb152a2aa4572958b085a15fc1f88895115a232443283c72a820a4c389905687f71e1c01686f10492084c12083fb09921a346b98a7b14e213be2bf94f287f7250463c83fb0afe098e548826315490fee4a388fb1a91084e01686e504921bc43c3866f04262b145648ab314ee2b2cb4d823f09922f9c48842138fea) (q (ReplayFast.packedGroup 6 0x1a84104849c82bf057c0664c8389ce168a63dc7ef0fcd3166079879298831a3401640a7814e1692417d0d1105d21ce19f8872984b1f3cac7458981b616225cbc5c7172d0d6e328835a96a300248994b339d7633ea588c3871909165600d8b5085fb165458842b380122cca0dac2fd056505de2c681b4829705dc0a54853866a214a606c73d1fc1051607e81448c2f398419b45918e9e1bf20bbc6170fd503ce2c78176811303cc044416582ca02220afc15f011105ae0b5808881d303a404440ed81da0222075c0eb011105c60b880888197032c04440c5818a0222060c0c1011105de2c88088817b02f404440a98152022200cc01902ed05d600c8174823f006408f4017802e05d208ec017023930063888e7497f31b149c34bf796ca297a5facaeb0c8e2b7a032c20100c92f9e067809497cb08fc4b94bd188722c2a588cffd0bd516c62d88b109777075c5364b9f9a922ada5bbcb77023d2e6e07b85fb028d2e5ea3585d51a92042c52e4b81885a134c52b4b79885a134a5b6c0cf163233f25accad11542134c52f4b5791fe3bbc59b89871faa1ed46464b3f9f6e204c044416782ce022258dc577190501960328a9c962f18a42888b158f260cde19c8c9a802b065c6a1862f01e60b3400a41ad872e25dc4b781ad16fe2cdc664942b1ae604443c4878b16f2302c7bd8830836b03dc31885be8297163c31b8d430e42579c14f8e750a25048e07c83b30bf6013c0a78e35029606d458a8c1902464bb419b84b3248e3dbc1b44b1582960ecc2fd8e35036a39eca6b8122947f17ec3d749e986421a341c48e9e939708fca8149c3911e39ca4c4c68d047e0e3c3dc8987131a24dc6f48815232237d4651846b08d215340ea91b892e71dd4956493d811e35921b8c38f06e124be4718419169a350c3e348e38f9618e47c448d197921de437085fb112e3c5c8478ef8918b101c1908e2686e3101c1908e3e82370dc408d95ed09b617a245dc01b09b62cfa450c1c5173521ae3468df28ee303e4927476d8d7a002403d87710bea1db456d47718056002476a83b5076202fc5828a97070a4aac21c94b72c4a22fa3b6cb0505162af43288af12a821cd42648a4713a21db454b843906420e1cb9995052a251db60908d830e8f3aec534428f8bea3a84771828d8bea2fb2145c0fd02db0484175816d009a17d4374828f0a960a343d28747009a0a2c18d94350b1a1b5c4b986d90a6a12348cd474784f64efc118806f120d0a36374828c851f05b409082eb046a17d4004828f0b9a2a72147d59b0056002414788a52b750a3e1908b5b254e37ba146c28f051a152c18d82308ce310e454e45cd94b23aec547416d8ce21ccc09086e925d60e1498c82eb0b1a00ac00480bf0e8e14d43b8816d0db21db44b9416d801208d40b686452c4626045f187d314de1734570416d849a21ac2c6816d0c5656aca60486b82de2282338c1210ee256f43384771a6320bac3748009017519c609086e925d600ac98c82eb001202fc1c2858d0dae1b5412682750ce2024426f876dab4a21aa338c0090b1a0044a84901909b202246d595210e0e4aec99b85c1019e3c0454b42eb8bf62d72090c07b0eda56f4004837100f61ba4175801101fa19c4ac9802b00123394977815102410bae004807b05d621bc3748371005603f458288a10c8a1dc46784121960a189c0908993193e2b6a450cf3d012205b47418b1a8edb00241b8802b0e661db2437c5930bf204644e5476d960a1dc465042eb80120dc4437862700560134175830d0eda0e14b208cd5131a205470842eb809a2284004837110de01ec374802b051e0a2c1c2820305d65902450c00906e221bc3139337005622823b6c00906e201ec4378627266e1ba4015876d051a228611a964119aa261c4c688a5102a4974900476d80f609bc9f8876d20b9166e36b82750f0905b62cd8019012205b2439cb2f080e566c71e486f81fa01ea109c335042521a62f69253028d214e1d88b168feb136c36a47dd832a0b641b184208f4f0ed463d43618fd2325c1b08787889e00423b1ce8b0d111d6e1f58dfb0559177ea2a8d430e5e4bda182c30504ad1776375898e8b930c84278c39b11a1125e2cb8b9f0bbe4baa13fd36d19e5098e13f858b0b2e164c2ca857503c200ac2e4826314be2b4c4c18e2d15a1098e0f0802b0b920e941318a6d058e34a21d2ca6f1c16329c6a5426383c200ac2e482630c9651ec53142638056098c0f085c919ea17741d2923916ae168cb978cc519e61baca708ba513ce125c4c0898b09e2080c40088c91252316c43086090d0a073c0ac45dd91fe3bbc46489870c0e567459784f90e0e4ca4b1145c9944e27bc4d88a5915222a345458a9d1536192c5b28927124a3bbc61a89ab08121ee21d2cd4b0b460e945324589a1f62d6442944f189e256c452c44f1873a0e9c538427f805609fa25ec58b159912065318a5d242e299213fc5970b26162c13f87f3096a55d496f85dd1a02120225ac67327c109fe13f867309e112061fd959d048309044c3427f84fe13c21fdd48714d9029620380a484ff165c3c885dd0cea00441fd87e70f521eb47f3827f076d0fee2c586750c8a15d43ee832f152e2b346948a68865f165ca348df6862b1d543ab801085d7396466a42639a2a2aca124c6ef094640da120ceef159a29a45739239152d) (ReplayFast.packedGroup 6 0x1fb421587e512f224a4b3b896f166e29a436a86e70eee2a047c2823b1fa24e1ca6b880f1b7d14f6712800915ce370c54b8333162625c461a87b908160fbc188853512f224a44b78b3717c6244c1c98da90d061a142b381cf08ba14f40088d9f0a7613742b28d150daa13e4373860715021e34793453d9b520b846fd8d1502a214f430543119b9e2b6c6f58a6902320244589896f17c637545828d7919e22b9c32285931836136c1884deb9b9e2b6c0ce8b1312f620544bc892912de2f8c1c98da913fa075c5558dd5160a10e464095d708de1f541748d149bab1d145ba4dcf962625bc5f18971122630d467c8b0500122b9c323857f1b8633543dc8609152e0ccc22783ef257d36fe0028acc9af3192c4b7897918d22f8c4948ebf02aa36a47bc8d789b7b15e43674da98e122bc26cfc645002219cca944d7985ea3452487c535121e1b6a4c2c57f27561742321c66d0cd20042090c12119662a041fe83230c86389a090c3bf130a2c14b2e8adb1af22b9c2238120930b002457387f30de20ff419183bf1af2261456d4d799d4235e41ce8a68930b002457387b9130e1c1c2bf88cb2a821d14795877f046a0c34b6b89849af31bc41df8ea114d2388456685f5131e111c5824d6b8fe601fa6b3cded1a19351606e80a69a6f002403d81451f620484695c07f010500f626d84dd00793456578870b0795331e578870b148e326c57c46658cca4e4a659c38f15010be69f482f9177d30de61b81bb002d30deb5781bb02e9206634186850a42359a27bccb30e6a4c52023c4a50f124d4c5a2820f042208248608819104214842d584f701ba011a5ebc6e301852d5e3cb8c371ef922d61c68321259d203639a8bd682db198421e87d682bb156c7ac408382ba1b940158aaf02da22d40218a89131e20345588a5b0106172453948b580562abc0ae88b5007e2a2245ac15d101a296c553816d00562abc1b88b5d14e505b60158aaf02ba1b940b68aa1153e22d42fc8aa32aa22d5c55388d10fe64dbc67c8ab096af05b455084a51b4e3bbc4c3802b1a5522d652d880d80562abc0b68aa102ba00fcadc416d805605740b686e1198e296c5ab8a89155e55940eb88b51316263449488151f6a34542fa868515461944323880c9a2b263c313416d96ae34545578d371512057445a816d154d345669b8cc714b63b9468a8aa29a6f2a9c5ab92bd0056331c52d8b5715122abc6958987136a28ac4f991f7153d34ae5ab8a89116a2aba663c15d05d629cc5ab8a890bf600ac55783710b922a9c55886e1131d2d5e0ae802b007e2aba50ac5fb275116f6690879282bb05742de8a89266e0e1c0158aaf2aca331c71345bd9a562ac42de8aa100f62a940ae931f142a1fcc375802b16ae1c1c34a4d2b8b7a2a8403d8aa522b626547778a14998f080c7768aaa8b7b331c539815d15521bac2de87f3131e408469b8a9f0bf62a8c5448deb14b516f66638a731a562a241c7862715622aa411f815d153e048c52d85bd008a075c5558d9f020635ac1c04d3782ba1bac5548cc714e640845518a9f0246118452d4d2b80562abc5548cc714e608fc3138972998f05743778cc715463b942fa8aaf131e111c5584cc7998e0ed452d8d159d762ac400484c71549331e0ae86ef15522a7c6638c3115461fcc55886271d7633bc52d857f1a2a2a92663cf3f02b90ae672a89d282bb34ac0ae8009154a331c3f9931f0de2408415c4d2b94e605746638aa700561fcc5578d2b0bf62ffc1b88a889a5705740048aa500562abc6638a9f14e62aa452d83a703ae01145c28aa30b1617d469586450d0a249c42a81331b9e04d2695cd011756335408181018202261a5c2c6471b7e274a471c8e31a564bca0e9c23f1881057654f81d315462ac43288aa9154e1a344da8a2b09923b7c5c28ab103a6057455149f1930e1c7432889952376377c41641d380562abc5588cc7088e074c53944478bea3a8469b41d383a62a94558864b155208fc66385f50b162ac45538447020617bc25f8ca316fe265c6784447955208fc558862719e20e3cb1c41d3998e17d4553802b15622aa46a28a73047e35e40e986690cda501455589f12dbe111ca1a4d798bea162c3d783850c4e35e465184bf28ea17bc32281031b1358e46784d7992922dfc45589971a970e0485f8cf09a8b17d40158aaf1562345469bcbed2b3636f2663c07b198e2ac45508aa5154e456c4ca8eef16d62a7a663caa700f62a9455087f3153e12942bc8aa9113e168c38388ff155633244648d010e7e19143f3860729d213e4acb8cc699c7338c5574d15876a01ec2fd8ed49a17360c03d46c38f161b0c1bf416d953e261c6348797155a229434c816d1a162a920b6c6e9151200240b68ab123e24cdc11a8387254d342e4c38c690f2e2ab4374898b12523bbc5b58aa105d6296c0eb86850c8e192c5518ab119fb1fcc810412d841204b49084cfb8caa1924406c80d156133d62a782e9105933b6690836a99c726d42bc85a50f7206142d187b50a4628ac16488211a762174303847700f928562bc85a3092a2a7c2528aa728962aaa255c4ab1eb615ba03ec5790c12181c50a815900fa13f2663c6730cea5012653d465044203ca64ec0cf0199326eae996e4943b195c50e4c858cae4d5a002cbef000a025224ec32701ae0d2a096c7890f1a04b223ec47d0d46)))) (q (q (ReplayFast.packedGroup 6 0x75c01586eb15361eac3f98a9d0ce221c65b9915a818f019c03d80c715222a345388a95047e29648be8a93151611842528a8f1bca168c54e88ff121216c459b8815005648044d1406794e245f41db8a95047e29645458461151e17d47718f1b0f5e1eb4081876f0fe6019c54e8671152258e48ad48398f9e19c468b4217849a085a21fd4112b9a10fa3c3c19507d10b4616883e88edb36d4536465d866a4ef2138c6e10e8a3cac41c82712b4a1ada30cc389072a29622ead0911df113d653180dd158d0cc611f8330897b1d2c161c7870fd104262bf865d02121752147c471061a1e0a03cc079157904862058c3a80f30a3c58281d116021e5c4b78be31ef204841478b0512de2f8c9ba80792a8225dc5bf880d12e230d46d4938d1a290a3e0048ae7051e01e40e88b01024255044e88da925261e5c18f897112ee25e40d08c3516fe24a456d87b92abe59dc20582c3000a28a456642c383a22c0403c879712f224a4637897716fe25c45f7828f024255046d483ab03ae3a1c6e6856b0c8a193468a86730c32320c25e428f80f2074458081212a8236a42ba84f5051e1e5c4b8897712f230d45bf8c6f12520b0c582800915ce15e456685f714d23a1c6e686490756075c3dc86450c9a102c30c8d150ce71b2c17986c68cc310f487744f580f2074458081212a82274456d8797099215fc4bb8c6915ce34645bf800909ea557c66f86cb160a0bcc578880d13e10b0e0e88b0100f22c4c4bd881512de2cdc5f1897716fe0e4c3c681212a8236a421c880d259e3e94aeb935507950a3e3c6807903a22c04090954113a22c4c1c9897112ee25bc61d8b7f17c62cdc205955f051e2b9c0048b0509ee4b3c663428f83a22c041c98c3b080e2a5c5898971186a3354199878d0af22b341478407152e0fbc0e88b01162625dc62483930242491c07c83af06d62a041018ed72c090a3e03c9541024207445808b1312ee2dfcaaf83931876102c1648979125225bc59b89d11b5229a43c6857503ae1a14b3b86450c9220842f68103243d07463398adb0eda2b9c1478a690722074454b8263080e0c841618579159a17d496f86610fe62c12161ca97064201e4aa091ae83a31db4573867315b601e4aa081d10bea2b34438857907624c7c1618b051326456a0e8c28f14d20e443b68ae70ce62b6c0908bed150221c42c581d10f1a229c2058661160a16c40418c0f085a054c8b44661887254320e8c67315b60a3c0908a81047e29a41c880792a82198420581d1120616c4582843913ad229e1478a69150201141c8876d15ce19cc56d81210f1a16142c388a7160a16c45bc8082914f0484540823f1b522bc495388a7141e291c6248e5f04d119860908a81047e0a3c53483910eda2b9c3398adb00f255046d48af10e16240c2d88b051bc210e439b8735079619840838d889207020cb6b8e948b631fcc52084b50b6121c61478a69150201141c881210eda2b9c4e88da9159a15e42c4887115e113fe27f91de90e31c2c25296b9141e291c41084ff8b460cac19689050ff63464438428f8eda2b9c3398adb15e217e41478a9717da2ffc09187f3159a13fc582428f824201e4578867315b617e4aa08903092a129434f8acd0142162c14785c111362a040678c49176e13a44e54903880e01e4578867315b655045f5820f1d422a023b6c07900f619cc56d8a25260e50d415a890300122c1409089d11b5210e43b68cf10faa261c5078a470e6e58ca512c7070ce62b6c03c807b00122c140908903268617d44e88da900ce1ebc1c284390eda1f544608a0f148e1cdc9aa8296920726543b6c07900f600243398adb0176002458284391bd22294090867315b601e403d85f50b2655045408cb3047e35cc5fe838081771bc41468ea1017519ce09080792a8213243398ae7120626546f48d7315021db459649038012408a339c121099201e4aa08673139e26144888ceb152e2dfc4ca8d7319e22a0498f8b048ce7194432389028343191c4b8896f12f230d466489290f720b240d043118ce6304a0d0c9130afe175477486852cee245c30481a1016a20841e094c682432be403cc1210e8a2c1439984390faa264c61a962300f200fc580412180f22c040908b05144a2b9c8ad8993186a33cc1884a2580f22c043728a2502422c146898a691d762b6c2fa87af051600fc1db4d1380f22c045128121160a10e437282eb147e2a041d98a9700fe4c0c0418cf922b61f5c56d8ae70c8a46cc3fa94751cde05c43104a2580f22c040908b05028a34dcb118ae7085e2602407c5fb190d14f61db905c862300fc54b412180f22c0437287070fe61df41b0808302422a5cae18897062229a21b0c7f306c215546e44311870a2de211dc31308dd01e66d48b1312de2f8c59b8e25062201e4582843919f235e47bc8cf12bae1f546308adb15ce191468a859305c20bcc008938709ba3b6a03cce25077e2c4c4bc892912de33244b88913186a36a40048ae70f7259dc164840b00f22b6c323857f098a1a14304880f1a2501e60048b1312e230d457387b908163894188853512f620544bc8929072636a4383853d0c8a192432687ed1a2a10ac03c81d708de1a2c186830f0ace1e043738a8080f336a40048ae70a7a19345898971186a1ee420586491a2a01e471283110a6a0fbc6e18a9706661914a078a2509ba) (ReplayFast.packedGroup 6 0x1e4c8f8831f046a09a443a8b371355226e25f84c91bfa2bfa032ca8711aa048c54e802b16160dc458288d515ee048c54e8a87041600ac58585fb15c22b0c03287111dda2bfc101899d047e132444d80a0934b12c458a49458b1e16fc2dd80f7166a516a44dc6ff128a226a46ac12504162b0c01585890dca05145858a9d25b62a741058ac31dde334c91a849521463be22c4c02b16162b4c5708a5313ba286c57f807b15da274c002890c89ff03e446a420b84160bc60158b0a8417013c27f820b15a63064ad782f109fe082c569858b0b11231606781b9028d16262fc86e51a0657b2178c04f09fe082c5698c19150e2bfc11f8a9d07120c847ef8cf3019e261c8bd88a514e1082e27f8ac3150e294c4ee8a1b0b3e00ac58582f10d3216247d88bdb118a2bfc1028a9d0dd64fda102c38f1fbe33cc20383211c4e037c4c3820504163bbc44c88cb27161a4cb9648c58056167c54384ff071e0bc458586e111764fdc5d28857953a080c4624589950e13fc2cf838f00560bc458580831896261c4528b3b0dc222ec9fb8ba5297e2a72178ca8715ee167c0158b0b158613fc1788aff00f61a345768bdb16ce2dac54e8eef0766261c3dc83ef195d0bc6543859f00561afc5828af716162b0c52989dd143616245768bdb16d63bbc1788987153a4b349098389134916267d8861101062a7470d8cd3130d13fe42b8a8700562c2c53783a715a62b0c022904f028a2bfc03d8bdb1dee162419984ff0dd63d7471b44ff95a62b0c52989dd14362bdc35f82610d1a13fa4d6ce1b153904ce0eb83a70265215e2c585f510ae26b47dc86eb28ed26b642b84b309622a1c53783950b1617d4015951f16161ebc1db804315fe3aac77b48578b1617d44d6885728ea17bc0e194111b25215e4d68a8715ee29bc1ca858b0bea2b0c02284bf16e64c1c2e08637019e2c2c0eb8371026a2a7442b803f1fb52dce25f8ac314de125429984f31e3223a4067885b197926b64d6843f8b1617d4a3a85ef038610fa4d6c9ad076e17d48e091db1dc526b60158b0b150e29bc1ca803f15fe3bdc9928309160913fe27f870913590b9e1738afe80cb2a7457b86e100ca30b2173cae116e61e243c682e696e72b8408584c9047e358c92089150f1622ac4d54b4b86662cfc1548b4914612cb637f87030aba144a538cf691e3528961d88f6693e3024c047867920bd1a6e34d906893c32d2c4508c7a9397157c5a549abaaa62b82453c337114d17966d18d908b7b136c2f285bc92fb17ecab380ed028d236e4f0898a8ee3042c46d414f876617ec0a7877091771b8445d49318dc21aca308cee71a42084c28884db0c22124a482c73d0dfd240e07780cc91ab107c1148c4f0b820d9c2588d20883f0da420f836c914f33747d848398b1a5ac417685090e2a18b4314806902e115a685286b70d6607d43b08eb2883f2354690437986f2072e6a1841d03950de66538379188603ec20f85c30d6212c467643798ad20de46284569994e170c1bcc4b32de1072e31c8d43188608a40e5836b1a420d3e25886b88397350c1148639188616e435c41278666329c3c94109970e0d3a063c6490ad21a0a033c0671532049c548890502122a6c53880671532031c54a8a5922fa0de40e546c38fca1f9c226831086f31ccc54c8dcd0c8a2e2a0e5c23f14b2289c4d889ef0f3a25dc4b78b7f166e37d43668f4d0f161a4c361837b020a10d43fe8a4d1b99049e0638a9500ce2a648be8a7100122a74338823f14b22c4cb02897712de1e2c5bf8be3166e33c436583810c8a12fc081810b151e164c2f9410994e2019c54c80c7152a08fc52c917d144e26c44f78b1312e225dc4b7897b16fe2f8c59b8815181e2a240848a9100122a74338883903964dd454b95d726ce0e043998cf1020e19141bc8a0d152504264b78cc9166e2a6411f8a271362049c547810b0afe4b1c0848930824f2a646c68a9912ee2dfc4b78b37114e041c082810312f620544b88bef047e289c4d889ef1206575c1bd878b06561b2c6fa84bf0a9a049c546858b0be5049e9b38095224a049c7984903885619c47338a96914f08fc1c0837f085619c43c58d8d1e9e37d2063c0671532031c589896f17c6229c8ad8a9c914f019c54c890315362c4c4bd8815240229640338a99018e240c54d917d114e2c4c4e58a8f1b1a25ec40a897117de417c52c917d14e2289c4d889ef152e1d3c7a88b75085600444be9367146a0cdc1298a2903c22a344d58a8a939725bc664810b0afe4b1c72b88db097e191454e89cb08563d4454b49cb8216272c1c04903818e019c54c8a5912062a3c08584c511f625e480549cb846a47b454b4903818e019c54c8903120b2a74806915a92071fc47d348a780ce2a64438c8ab12f62c4a063c067153229648be8a711522031c43888ab12f63602438ca5902162a640048a9d107219c451389b113de3b24a2483810f1a0cb41798b1312de2f8c6648c571bbe2c9c3fe91fb1515031e5488067153245f40048a9d107219c452c8a91151e1e7c4b78b3717c6002454e86bd144e27bc773831f1ef64b2469f4067876e019c0638a8f2b8621c454883b7238217d403f8fb1010521c61db806722fa031c54795c3153a19c452c86050056470454d85f5151a075c43840c7ab86296475d8a9c80cf29640338a8d018e01ec54883b722fa)) (q (ReplayFast.packedGroup 6 0xd1452782e700ee01d4039805500a2014c211833d09a211c423382670a4f08d48f8446787de027404d88771892454c4618a2b1e7210ac1cd846689a3014c02a807300ea01dc02882e708460cf41a28a4f1c7647c45ce848d046a0cdc1338a2b22a621da238c05300aa01cc03a807700a20b9c211833d0e7a289c1a28a4f08e208d4133887722a628ac1f58b9d0dfe3e2c0b4892a84cf083c04e809904cd11c617391f088471c4448243d5ad8a3a5c38c86b32dd6149cae08d432de10e961cb879906a325e44949676868b0b9c12d802b14960d143f88a530752027404d879912f6205421c846e868b1cf438982f18dfe1dfc2a182f706390b9e1c782e70dca292a173c79912ee312404e809904d608d43ce89771a32026404f873d19161b72159cf290472328c2a684d082e726ec34240658f721ed4205870910510036006806500561bc40b98ad305662f6c1a283a517da2a720b9c173160908061da80f9248e4cbc6c185c11ade25820b9c06500562c2c378825b13ba286c0b98aed068a29bc17382f103ae2a74068839d080e33cc4eb8981131a189c21a8b33064220545708e2708e230c46b083130402222c4478209224e41c46f9434580ca00346f342f180562c2c1738fdf15390b9e032828d125905ce032800d07aa16342df80cf02e62ac4b6f85090a220b9c53781d716222a7407d80710762116a173c02b1b0605dc07684231f1601c418d96d282e7003403281731bce29ba0b9c3d5001a16342df8065001a04941ea8bed09f62c5a006c065001a167c2fd88e514de2b0c0b986e905e22a740158b0b05ce3a3c5998ab107aa16341458e6f16e247c444d864524d10bc603280fd02e700342fd82f102e62a72178c02b16160194378800d0bf601341d883510b3e23945618a6f03ae2bfc5c28aed0b1a0f542fa87271d1e2ac4a3e88391f9e318a006c00d05e2261c1a242f195860194669885705e10d160158e0a801b2a74561800d024a17e40a28588801b2a74561804d001a051403d400d80ca2a741d88ad315da2f6c01586f1028a2bfc0068af716d61a347778caf130e1daa0b9caff14de2774529859f0bea23945618687124622f444a885102e60284178417394de0e2c19f806504b6286c52981d702e63584971834512d611c421a84370102224c18946878992042c1c58b3719922d6c6b191fb0cf63a346d242e790ae17ec2cf88e50bea2b0c19f86ef080e25ac21b8a6f166616341738e8f1562101c1c583210f660cfc4ee8a5310e62bfc44e8f99145a033c10185c30d0e53ec0b48ba6913b13241c58895113a2cdc6648c6f245e03440b9487384a224c435b8707040621ca42bc6ef15a60c8442b8ae1080e33cc1c389871c4e3bbcb64485795a60cfc37794fe8d0f1c4434348118d1a2b5a3a4d019114103265b4823f0191186619f861921cd1cbe5c884b688f311e488443d580120194173802b0de22c2c1ea8ad300f605147d882b3153a2ac439785f90d7e1d22397c009168d116e3788d83009a0d421eac00900ca0b9c05d8ae1286a16340158b0b07aa0e141da83b114de2a74747810b03ae179c558842b160a1c5c73782a116860cdc22d43d58012019418d802b16161bc451f8a6f009a0e441a8885705210d360b883ea85cf002417383d5069a1cbc585445b82e248921eac00901862044032434d80120b9c57f834d07aa2c2449d8a9d236250d4569879b12e225dc5f78c3518923bf467086870d662a1c1018495047e099461d85a30f1a116cb0243d5801201941ea807a9277002419f87b305ce0d34203893b00f626b4584493b801218c41ea8ba700ca080c92a8b0885cf00241a682e716121b7c397893b135b2a744d5ce6316150b9e00480650dde412c5858043153a101c190834d13560f5471382e704062e943b086b7090e1b521ead4350c620f524d5c00900860194377904b16161ea43d3904f15a6507ca1a493b80122c241a68b0b0dbe46c4a1a879b12e22fbc61a8efd0d66142c24a92351a06341a46ac33707d5204637780c2869b0d3400488d4869b002449d8a9d13561a1c1128811286a2c2c173839f16110b9e0048ad30d0e089410d8203153a01ec5a98fb1092a020c3ed83fd05ce261c7778899246a0d346a88a6e9357019454383a3161124ee1c28009127626ac1138065150e0e5c58449ab93560db249dc385001224ec5848065144a16d400e807a9277065c3ca89ad045201c429b853312761aca4d6c00911aa1a1a4d5c05f0d0d269e910836506d60e140678cbe8e5f2044397821f00121a1c8258e9705b256bc5a88b0492771b7c06148d58e222c1240ec64d1b5d08be2df85c1045e12da1d0c31f16f50b9e4d68ab0847b006c596420b8e861bfc14d950e82bf08f439b843b1b59029e9ee815e80cb00ac58580a7153a00fc1058a8700ca29bc1738ac2814f2a1c561806514de011410583a1103a2b4c50280dd03ae029a40ec81d160921f64828afe903b2074543806514de0cfc1058ac30e223bb44ce86ff0e7a0b9a40eca8700ca29bc1d08ac3008a294c4ee8a1b15ee083c0158b0b103a24ec43e889d133e09a44d3823511aa33dc57f86e523e12356384870b104a101c8fc800f1001207647d8ac304162b8444d88d5200a20742e848d595862a1c0328a6f04162bdc2c682e7150e083c0328a6f07422b0c022820b0dca) (q (ReplayFast.packedGroup 6 0xcc01a80390256286c00487f32b86280c40783850afe191c4f385d3122a216c5c1412b803a27fc01a80390ca239b42ec40a5803a27fc019803913f602940958a06814b0ae44f780a513ce00744ff81011416234401587f3142e32a450d40a5803a04045058125014a0e140988133140d04c62ff8c2c814b00744ff89fb0202282c0998a07014a15dc019803501ba04c44288cc9239104ce00e89ff13f600cc01c812b894a13cc46f8cc90255007601980350072007450389f70712279c10689eb04f627ec25284f311d2216c099427b8202282c13d85f5190d08361c489e70202282c13d8037006600d415886e913de4084acd820d13f50e260808a0b04f600745038037006600d42fc8e1513de0c841ca89eb07120e2a1cac6e90f610e2e1078c1c84f700ac50b8101141600d43f9803f14363bc44f7401d874a00741c2827b057304040218a0a84f727bc3ba8546803b0404505801d014b010c4f7401d8202282c3708c31003a280c7d889f316aa279c4fd80dd064600dc019803507164b5a00ec10114161b8461889fb0af22d544f380370066007447088e917de21fc91c85a313de12545f986b713d6080c1ca8268803b040450589f70dc200cc01c84f3092a1adc015801d0406285c05289ee841b0c848a54101841a040401b803905721a345078a070e22119c36687330dd63bb43bf87ab04f61a521c1c7e70fca55cc18842b989a2557c2338a07129222ac4a388e7070627dc15c89ff041a040401980390a011346aaf8467140e251c47382b913fe08340808033007227bc26883b113ee1406617912b13f513464f7955f129227ac08082b913fe083470a89e7115600dc01a83950a01119e4a488ab057227fc1068037006a119c4f784d10a030dfc1c08329010610e42d88a1a89a3040415c89ff041a38544f38f55072a27aa233c949115608340808547070a0e2479f89ea87070e142a3420d9426083450d8797020200dc01a803912ee25bc5bf8b370d961b343c587330fce10ac1c1420d872600dc01a8c171f2d04060808037006a00e4233820d12ee25bc5bf8b3706fe1e2c36544678726284a19ec33d0f310f2e3cb8a12867b25bc59b8546841b4584080c20d0fe604045038a1b006e00e4651894911563812106c7f30202281c01b803913de283c6518a1b006e00d44a48b7f1156265c10693d313e5083615c89ff1d56165c2c990db0c96280a080c33d041a04043e782b913fe1bac03f8083141e1c448d18eed133a1bfc381874109124a542c98b14841b08341d2c02b142d0836106833d8fe6286a106c2b913fe1af419e8a030b2601ec6c185f513ce0e943d1820c874b0ae44ff8037006a30c41c2843907022294460918906833aac041433d8dd604044f582b913fe00cc01a93f713ce35a40994101857227fc37784a313ce00ac50b86bd006600d40eb824913de33cc1ce810085730ae4501857f006e00d401c86470bb62434488891316fe328c3668a070e66283c38882e6860701443da87b90c0e1824164851d02fe3172173d4ab0df90ae60048a1b1cda002450d8651006a00e42ec412b8b8e04aa133c79d1b76472204fc32b253502763f581670199026e39f86fc81330aa4150816b02c2141c038407780562ba203ad6111849014e02983b52b8501ce35b84871749015656f8bf515a208cc34d40538dd21d3c02a875300a60024039807515be131c575407580e61ba43a786d5097e1b5c11a875300a6002403a8ad5068601dc07e8a9080ef075c7b684670c8a10ac7a8407580e61d4c02984c700ea3e7c32295b480eb131c4928c3519e603f454740738dd21d3c36a84bf0ea6014c02a800914c2298c536864701fa261452c40558daa272c4f04053862256d2028c09d0682014404c830280a3287c04c8a3700e601d4029807700a2015404f8df90136099c5c28a2e84cf027c1738a4b1476342c51383a50681027604c8a3700e601d4029807700a2015404f8df9145e0ae419e4099813e0b9c525809d14460f2c1c283b1076a289c50f8267149e3b9403d80991475099e04e8a2305ce292c13383cb85ce292c04e8a23079611c63788c308797027c1738a4b013a288c519807b147659dc493892500563bbc61a8a4f012a312c3dc8cf3019e28ac1f78a270666376a04fc09d14460b9c525809f01fa289a04fc09f074b0e94527809b0795119e1c385e6879710e41c3840713ad0e96173802b14950c0e75d8a36813f027451182e714961ba404d809f14a60d041d28a4f0fde1e9c6ce87ab143e289c1c28099204228dc181857f0ec50e9652982e71496570c1738a4b013a288c133c3850762289c987826686a3072c2e184b309624884676434582ca01c219ec6471e450c0e323865106810b9e1a8879684d74ac410c80f2813b02741d28a4a813b02740158a4e8133026404d8a330af23512133c4072dd902761c78267144e01cc03a805300ee014402a809d1bf209acb76970107de0fdc2158a2b066610e452985b10fe61fa43f38f8d1e1909ae460887900e601d4029807700a2015404e961d1bf1099e12d833f0736101cb7688c110f21404523840707365bb446088791dda080c887409d80ee01d4039805500a2014c1e5809d04ce292c1d4809905ce3abc4bb8c490a4e09aa133c34504ce00fc527426784ce0b9c12d91f106062592133c73d144e) (ReplayFast.packedGroup 6 0x4a9c21589af001913fe2fd83b309fd23b647684fc944f4a5c33e490b8c6e350c3e1890a944b03e46a187c31425288e07985c288f711ec0794a1f847e27da50dc58b1e21285e049874b1e3d284e1d794dc941f02242df44ff81f213fca4980f29417024c047949c940f12c419b4a038cf20044b0987e893ff1e4413548ed91da19ea20fc0f9075e089c20f48b39166241c7ce85728e4b1c94079413b896604ea35dc6bb268d27ee53384c715c927de7a2915a93e7263c05f459b80a62c0a138d5c30fe61d1413884bb0aa6166a392c24d0a951aee113931907622fcc2db841e8ca71f7435c4621950e3644539438ba3022a72168c0f7033506ce5488f47154904ee39286ba826f366457840c38b1a3aac4f9816f018618bc01586531a71030e4f980c3027604dc322838b1326053661a82d0826f023c0b789f302761884004800d01860534048858d1a7218ac3188f0b026e2c0c10f8981036617ec0ef966f038d06ce004821f13022f8c006858d0b82033c0d9438b801233c40064137801a047c2fd81371daa0e2c58146218b1a190c3109474827727cc061816f011e163409d86430c42002460d810313ee2c4c4b8896f186a2cdc10f8a9b17a214e24fbcb071532109476e49f3829a16345e98511233650d4150963705ba4a5a09dc00901862c04151813b2a8e1aae604821e82772c0428280790275141654d8bd12c7e2c2a09dcb0105463014678956b153904de09d81370b810b46581821f80f21ed20dbcb0915ee24fc57f41b399f2027a0a6c58d1629030e2c68b1501861c445a18069054250d2061c4b100360534061816f011e116419981b3036e0e620d9d08717ae06ca0dbc01b011e1634a1a82ad2336170c94b850528ba43da0a6c16f011e1634737814d286a0e648cd81b70b862c54282851100e20ab40ca9296836f16344d2414d8b1a26940a641b384f21ae416e82d0829b1bac84340c382de07141cc814d043e421c061858d038a05bc1cc814d043e421c5eb85c11a7227cc0e081b7036654cc300421f82de07141cc81c10b1a1aacaf784b10e220cdc10f80cc8367306c3c984db066d05360b781c51a720e644f985b50b72421c0d98bd7009e0ee40a641b38b1a05bc69c8631036527ce31695e304524c9c70b85b917ae1ada4f7c7eb02e218a24f5c2ed264a0a840b88ea693d304c443249e7a7ba03324f0cadd2ce2191c0048ae8857f07540e782bf0795272e38e938d079526ee4b78cc912ee2dfc2ebc3750bad26b64f488a2934330d44899380932f2e7c57248cf919e2b621c4c3891569262624186cb10c525ae0e7811292d31014afa49619eca2b2a408c81115b1252634383ca928f174c1e5427784ee2bba49dc57f16f9027e56f8fdf151d019698d8d64803b007404f405180a20192496c05118b9011e00e8051008d206600e80511031081600e8051040911f6028801d08f923ae028801d19e923a6028801d1935239e028801d131106b600e80510359001600e80510009239602889a08e1b014438648e180a2007489d48df803a014459448c3803a014493848a180a25282086c01d00a2043230fc051003a187a0c3c01d00a2061a12fc01d04bd227602890ba913701449444297803a014414b41f3803a07ca43fc051003a355243cc051003a4502439c01d2251216e00e929090af0074028971890a3014400e96329073014400e8d709063014400e8d3e905f014400e9500905b0074028901c90530074893482780a24f5a412c0512879152600e80510a91208e00e907090430074974480b803a014472f4809803a014459e480380a200748a14801803a29423fec051003a40ea3fdc051003a487a3d8c05114991e8e0288e5a8eeb0144905476b803a424a3b1c01d21811d4e028801d105d1d0600e805121e11c9e028801d22091b7600e805120851b2e00e88028d3700743fe4695803a2002343c01d0ff519ee00e8051164d179e00e80511061174e028801d1059162600e80511015151e00e8051104d020600e805101011406028880889e70144414405d80a20172268c0511049119e02888228797014441043a5803a23aa1cac05116550e2e03c87b51df60ac21c4cebb14b90cf66f48ceb0cf63a6c53242bb8dd632dc4b442b98992339a064ca8515fa419406442b1951e29e42e48ade84f72a4ca8b8a7d09e22bd213bca9514fe0dc457e4273926e2f52133d3290a5208f2106c783295a0c72099c41724523052098c329155904ae69086dd0fea330413b827306d90406b478afe814b1c142ad852a81473e6c7554039986e17ba01bc051003a22bc1948b311fa6110c83c8fa5259e153c82180810166222415d4035954a338c5504033878e0f3c0bf9162803b00745098393006a00e40194035803a284c1c98c17003a284c1c98037006a028a01cc01d142616bc2ba8266806700e40198a1b003a284c01b803512de2cdc21c9386807300741e5403393f600745098037006600d40048a030af200e44f580a513de0e5c4fb879d178e25c44b7820317de30d459b85a30b4a0dfc24a84a5019e0c7c1948a0713e61ae440f836b0e0e39a450b40a5807227ac00e8a130746151c01c89eb003a284c1d18c1680730074509803913de0e3419e403993f600245018579006600e44fb8bf10202282c24a84a517e6281a00ec9f7014a00744ff81011416)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150e33c87ec89af023c2278458897b1224359445b866a4dda1ccc399069a1fcc80243c381ae037c4a44399801200342a186f1073200fc7d1930d1146381411a91f109ad0e662a186f10786020c03d907d07323e8c98688bf097a4f621ccc5430de201ec83e858d078619141d8845b009a50d49a384d71f8e4d841cc96492d0622422a1c3c30106002400685c900fe00fcb67954287873ec426b858d01861914a3f8ed11cde01bc38b960d0c2e27ac0b88fa3244a33cc2158987114a357c7ef810319390d3632284d71a0240141e18083069a3ec21e1c4d70c8a340400683bf07861ccc8c795f88787191426b8d01001a10cc1e183290d6a172449c8fa3070e4c342a188a3117e264caa19079171e4b3c63082470bce3f7c42584bd13fa42e235ac64509ae34041fb800d07860e3c2a195431322303c18688a30d6a1dfa2a1c3bf23e2150c11a8a49010a241445186b58e0e4f022e4c4bd14f1135e56d84bd8ca2191c006800900590f0e25e800d0ca2401432286e5078601ec1a68ada897b1914004802d0c8e555224bc7e90fca113c3a58a02869b030c2c6947f1cde3b4438b82a12c1a185c380834d27aa5cf21d6cb0915862bfc5378a87047e0eb2230c4d712bd0fe631c8c70853b18dc6a1862f28ba511414e43a38c6e350c317829f04790a5e1d18296873703cc2df436589e6224a14bc20f18050626204939f1cc90576016879715d1039e2168aa4805b2b9c0738a7b005a2a441cd815d15c6083c0158aeb00ee1fcc39f8d012a9a020c79a8dc90aaa0b5c19080a10dca22545728b37135d00b60168083156e0574571818915ca1a340158aeb00ee1fcc0738a7b0486187453184c91c2a2b52016cab702ba2b8c0c48ae50d1a01dc3f980e714f60efc79a84bd0c8a0c4456a8461005a2ffc5314243ac7627f20c4c02b16c503fe199836706ca353c753893d01fe062400b817501d501de0738243010601fc0af8ac701ce0a5c006879500ee2bac121808301ce333c53d42438f2a01dc57582431522057457180e706e229ea121c24315cd0a5e0918a6284870ccc3ca807715d6003401f815f158e204c58a85750b1646cc0798ad521b62f044cb415f8f2a01dc575800d01ce29ec0af85c91521057e0af8ad5200a167c0068aeb02ba2b8c4e2814515ca209c678415f801a2bac2cf815d15c6039c53d89c5087217241c78a91028a2b94346970f02be3784906873511ce2b9c14b83ef07ee102c4ca89930106134477788a500520c244208b692892230c09280e11995039e0738ac707f234f45318243152200ac3788aeb20422b542038b3303ae3a3c25e86451c550fe61218a9101ce2b1c01586f10fe62bac006840719e6263440a907d2d82298a1a9c5290df9090e0738ac7051a24e40738ac707622b5437887f3147e2ccc53140e786a6039c49c8a9081cf090c53183532506293c57580e7001a05745718353156e12942cf8ad50cde53bc47f8eef1992261c70d8ae7097a014c322899681cf0574571824314c60d4c55b84a524fe17e456a80e729dd0d4e55b8a4f15d61fcc006835315ca03f45488cf3130e3bbc1218a63076a057457184a529de17e424b952c86a71fcc3788a4f15d6090c531815d15c627143468ab704c21c2c384835315224fdc56a90051b610d4e2528cf3130e24dc7778bb1041220e2121c243149e2baa121cab706a62a440ae8ae3138a4c7c07e800d15ca1a34130920d0e16090c4938925124637a461a8be309ee272c42b8f790faa1cdc2e9424384c21c2c346920d03ae12946428b651c0e0fe42d585a301a6036c2bd83cb0d0e174c21d8737048613d6a0587d487f323fc7778be3130e214442b937286a703740ae8ae30f2a2adc767835300ee2baa1a9c9091822101c88b43418dde086e38886b50d66086c2588263866e31620aec15d04c61fcc0064263949e2bac27a8a7b0872098c0218a91260625cc3ea82350e664fa2131c6eb04c613d453d8a4f15d62b941a9834127ee29321a9c26309ea29ec5278aeb09fe29321a0c7cf08722b5464f899519d640141a04263949e2bac1fc83530086098c548435387f2293c53184f514f62bac5728353149b1aec54847df933a4f1235dc43917c90d4e3e786eb16662b542c58c310f2634841a98b0c87f3293c5318aeb158e51ec54886bb0442293c575947b152213d453d83a7003e020c19983f91c6e2b5227ac4f51522089c35dceed15cd13d63778a4f15d613d42518ca915a913d635d8a4f15d613d47ef46bba72a01345278aeb04c61aec548426394c60e4421c833f06421f7c56a82630bea445467943418cde265a0aec79500ee2934531815d06822ccc56a43418dd605740068a4d15d629445488a63072240847ae801f0b2e0d02528ca630fbe3f7c56a902109e929365288a4d15c929463bc8a7b02ba003421c823f149e2bac4b98a910dd6225a527c79500ed12f60418a41097a1f92526cbc90bf22342016cad5047e11840168a630bf619ba0aecae70e22057439f83828e931d24769415d9a021c4439f87e702ba1bf23a4c7492495292e24983368cf3024c04786788baf1e345da8cc90bad291e70086b49477244c4864a3794ba3a3c55a4a339fa642fc83c411d8b1617d421f85b10bde01bc213811d282234948e94a2f8fe62e6408b855505ad28ae1998ba1264a474a4d7c23f16d2) (ReplayFast.packedGroup 6 0x14c198859f06820e640a2800906b200243a7854303fa1b5a021c04300a60cc40a283b72b85014e198834107320514004802d0af21ba402986990086018c2988cf314c2261c4c583211dde33ac494852f8a5e232a029c14500a60cc41a0839900120d6610f898b12520d647cf4341868205122a1c0090a861b5c1298cc1277907f60fe8f2e866305143f987a7028a1b944c785f90661166e28d88f08483167c120452fa0d231347929330894720448348c4d266244e46588f2487f71c4493943038406335a0afc579130e26044c58eef119224a42d2860916ca438405680e0828b167c181815f1f62020c03d800d028a01fc9ce959d2aca110c1cc8987130226349d38ea1113222b440a959b0ea64802181c00d07f6264c61a864b0af2244c25186990a5e009c181452f87f6265477791948a4f02b40be8158894700342cf84a30a5e057c03d8fb10a4e020c313898d186a327c40a85a10b362b5c19489fd0b2629942fc911f070e051454945a19f62189c041807b001a2ad419489fd0b2629742fc911f070e0514545459b801a14bc0af8527131624a44c088ad130e3bbc2cf8fb10c4e020c25184a502aa328444385a30b561e342be83f707920f1c0be82ef0ad3056c42f867a8a5f0fec251c993186a149c251802c8a4f167c3dc807b1f620514ab244a38b3e00344c98c350f721ed41648913132a3bbc2bc864b0c0e182428e817f0a4e2dac20391c71516020c0a284a28a4f272449644a38b3e00344c98c350c9618143dc83ef133224a44ca8eef16d626e455d840716ca209c5458a5d156a3a8407fc3b301fd12066788995132626647778929177a1a140eb800487f7456c006406394b22a3c031890d1b710b1e13f802c817f297c532868d090101de0c781de80eb264c48989951dde16940be860880e705b417a867a80ab2dac568403d80ea01cc01e807b028a01d401e8fb1010602fc039807e807b01dc16380730bf2551c03a8adf007a2bd45608ad100aa36c425f8afd0dca1a5a163c03d15ea2b0403a8ad1017e2a145368ecd153601dc2ff859b0a4e01ea05fc073017e383c03a80bf058e01cc7d8814507f50b1e05f807500f6166a05fc077158201d4568803d15ea01cc2fc8adf2a8e02fc6d88afc817f01dc2fc86e900ea01cc7a14077817e0b1c03b8b5d150901de0398b0b007a01d4568823309463ec46f280768947128c12d80731c96020a293c6111605128e54d8073058e01d40a242c780e601d403d8077007a2b441198de5161507b663e85d32dc101d60f685f500ea02fe03980be83db01d40f6420b9ace41e203ac07501931bc483e407580ea048c5428afd047e01cc585803d15ea2a6c702852f158101d63728a3f07662a6c190803d0bf60e140398bd1150a2bd4585807515d616340648afd135a2da2064ca3f076617ec0398b0b070a01fc5578a8515360c8403a8aeb02ee16347378b0323e23e2c615825280eb287c4fb8afd0a4e2c0a01ec03d00e627e403986eb007a551c5858adf158210e41058a9b01922a1483e961119e201d46778995097e2bf445293850db1082e039803d15be2b0458584ff2c22010c6778afc81930e3c12d86eb007a01cc5858a9b0642032457e88d11df215a411a859513ee282c57585d5177e17ec0bb8ba681932a6c190838f04b601cc5858439007a1af40648b030e661c44b108eec807b082c021803d14da2a6c37582c70b4201cc58584a315a10b1e039803d14da082c0218a9b00ee0b1c2e48da115a1172601e86eb0b4317d44f9403d8416010c54d85a1009e1bac0398b0b0bf22d5464383850ad20c8424a803d00ee0b1c8ad89f71be2265411a810311324fa429a876118d637941018ad1069623145d5403d917617e43758ce50086013c2c9886f0bd2362c01e897d27d9082e2d08a850dd601cc5858afd0b9217e49fb8b5515360e141908a1f16062bac388965100f605dc437820b0021172637585c88b431bac75085a10b9301cc4f985f500f6383a2d0c0730dd63a8402189f30bea0fec7d88e0e8b3701cc70744a39f6258ac04141ed80e627e20e9cd5718da361208ec2ff12c901ce08e8adf001200b42bf8bf50fe6074c0f68073263e2bd42518afd2cbe419434687ab122a378c1da88ab0e66387cb1744a38b3607b60e9811d15be0024016857f17ea0cc457e965f121a244468c8b7f1b8231e45f7811d15be1fcc3d48ac1150a4194004802d0afe2fd44ec8897153617ec568927703da319c4ba82b923960f0a198c7452b6a19e451741d39582047456f8009005a15fc5fa86f10dd61b945428af503a62bf208ed0cd06822bf43f98ac1173212d43f386c30cea0c44215808305f65cdc37886eb150a323457a838f115214bc3468c6f1536187470a84bf14da2eec08e8045026a0cc456885a11cf90d063f986e50e8a321c1438b99096a19d42f0890e850f1fcc61e42498b1652bcaf640dda1522382039c24900e6010c54d40738dde0a1c2518a6d04920e44004802d06822b442bc80dd0642253c902820307e201cc5578dd50eb909263778287094629b41a08ad1001200b457e8249153648e44848c110b62020c1f89116850f0024016834115a215e45fa859b2cbe24345f7931f0fe61de41434341801200b42e48adf0afe2fd4377907d0eda0d022e4c6ef19f90d0655783411605136600d84d929c5)) (q (ReplayFast.packedGroup 6 0x3cc62284ce873708641b1839a8b6300b41c98ae88b4f1a3427b88e88ad310dc33d41e5a7720cac1bd4181885a0fc40168ae9073e16844bd881508d60c8c4b88c790692060446c8d53115e0f1c0f2919683570fc419188c1117e22644578349078e465c17781ab015a05f42b445a1805a34b4574459d91160c4a2aac02d15d2348c0168ae90aaa370c5484555805a2ba41c9802d15d2312c552879b12e22fbc2aa83331ca515568fa85a28a8700b45748b1312e230d4966802d15d22c4c4b78b3712e230d42058393058a1a644e283cb108e150c3c685770afa1d8c0f1837b06fe4a9c215843715da044c10f8dcd0c8a399a2a1c02d15d22714162840b09a22c4c4b7897117de101c54883f7154a0ccc1f782030a86169cb598a908a87127c34e801d10c914c6571800915ed14be5688dc3159d132e4c38981114a2f8c3eb84ca899f03cc5074069818601a419b817107da499415380108947329c1a885b70d71031651487ed0dfe0f742c586ff0dfa44bc0ff8a45096203142f9449d9a422cfa1d0ca070741126e383871b1cca03ec921449989321a8222cc7891341112e6138c8e87f7350c167863916021cfca0e4359889e1134008874b0e262e342ad870107a61f22099cb6b157d004ea3780090026105c1998d8f182a1f140999619075e353a17cc6df18d61d1417c43418f6a1ee49c682c90a4624b219dc247086a0dea0d1c97b102a25bc59b8437034611aa198c96f17c610e46308cf112ee2dfc9ba83072c0a06942f3878b065a212c1ba85cf02250c1e1d4823f0f322ce49c343058ada1a04472846a86070e4c190897118f20d244bd881512de2cdc46c85391f6a13440558858858f1d5c18842c395de010c56591731a7a0ecc53f837115290ae61768b70853325e4494896f17c62872141d3551056427a13fc1d51c5509a60068407008609a413f91b31c8909a600682690c8a0e642f681031de109fe03d8a5f13064d62134ce450019095e1548f491d4a08f212ac43912e5090ea97866a84831bfc9e58782841b0c8421c906a839b095412b8305060e3fda05fc7111e0a0aa41bb86ff060e095a031c4f92651014e6258082808b1fcc24d859d0675010e0a287f300a6167c02280430bba1bac4904043808a010c1cc814500a64c7c004802d00c602fcaa0820d039a020a106c0790af22b6c1948dd30532219446684c9126623fc47d88fd157229d47488d9b229a46843fe41cd817e01140a287f300a600242cf8333092e3cd40e687e71e1a06fc9de8458839b01140a28053066600242cf93bd008a05143f984970fc637242aa8053066602fc1cc931f008600240e6806f041a033caf2957905b61e0a106c59f1632261c10f41cd808a05143f984970fc637242aa81c500a60ccc05f807907324c7c02187b3041a491412081cd0f2509061168053066601e41cc91d306d20fbc1d987bb0506262a0e6c0090b3e033c0608b1902ea261c734875a817f01141cc814500a61fcc02180090b3e340439f87e7038a0cec2ad80bf0e0e1c5c38a865d16be2db451540bf9a0215542ad87f30e7e1f9c98f870108960b2c1064063808605140228399001200b42bc8aef15762dac47f8af911921cfc30384f926fe2bbc55d8b2516d501160a28053263e1fcc0218009040a385404180451a021cfc84e8fc306221f9c215802105f60c0483a870700c6134c53340638652167c26980be808b05141028083008600240168579008a550403c933a808b051410280830fe6014c70a931f00863f0c0228b7914cd01163758053028a1fcc70a820501064c7c0218009005a15e402282030d6e12542d1940311fd01167e18063170201141218a5c80c7500c43a4045847e09a46748045000a5c42029c1450b3e014c03181cd0dd608141fd8a96839b018c02981450bba1bac2fc92db028a00240168eef113248e4050820319ae29a206ec8490c92193433d811323f9018e031805300860514004802d0af2073419080dc840b1fcc0fecf35096a0c4416141cd8fe6002401695411a021cfc32283110d860e0c3f383012aca1c1c38287bb09f2478206ec145001200b42bc91ae80c7014c0218145001200b42bc8a95152616c499b81cc80a7014c031812500860514004802d0af203740fe804307320514004802d0af233cc20382c7130a261c4c0898b1c563bbc67588c91252073c6d386070c124cc458e81430a8a128c2b7925f11ea217429340dd951e204460f406380a6010c0a28009005a15e434c806315b2270454787f30ef22ad41028a7880c7014c1cc824100c6010c19089cd024a0514004802d0fe61bac3bc8abb0f5629fc1c2827f130a101c666800501ae1304713892501b9018e1208053024a0e640a28009005a0c0c15c802300c50c0e34c8125028a0024016857913720c846798005130e24344928eef0a5d0906029812500860514004802d03fb2a544d88a8b00c7274c002890c80a70e640298063230e2a3a031c053028a0024298802c80a7010c0a28009005a15e45338a590642014c5a08a6480a7014c52c8321028a0024377959b19e6101c71383030481014e52c89a914c2010c533859f07320514004802d0af2295c30c805314ca17fc2ee405386420a6434692b7041e245c41d878f10ca477c2678877121a25045b78c1111fe129c73b849d2e5e200a021c6e50086) (q (ReplayFast.packedGroup 6 0x60454881e307de105c073846a83c72bb4335855d158e00b4574801314c636044bc8c6f03ae0eac0c08a9103c6080c1b580cf025e040c6a385750cde373432291928c3b1e2434e8d2683c71574563802d15d2004c5318d8112e231cc8808ab6802700b4574855d03022a44576861d03c628645758667154a1fc400946678c3a00b457481e30f2e25ec40a896f166e25c44578c7307260ca42168d8508d611a41e483c703ca075405982b7033d078e576818115220dfc0168ae90aba2b1c3cb897103c61e243c5929c86ff1c1c28b870915d648846c741e395da1574563861d005a2ba43cb8971186a25e4494897b102a16c433386750af615dc2be878d12de2cdc0928181152227140f1846b26aa073c87a84d083c725bc59b8125005a2ba44e281a3085a2a9433c84d110961a54089837f03c64d6c55b4675a71a07548708aeb08d6191498b46678b6215740168ae9158e1e5c4bd881512f224a44b8861d03022a4457689c5122e0ca4014832b154a19d421a86790cce07548708d050d16127c34d88008cf31c1c3858aeb082e363a33ac46b26aa0754333c8c31a0918760168ae907261574563802d15d21e6c4b88bef18e606041368aeb07de2bb4333861d20661e2455b8b450cd71c1c6c7466792e22fbc5638185218918762ae8ac7005a2ba43cd8971030204944e290970bff2fbc63985a30b561e242be80e11086140416282c90d4d09b6092802d15d22b1c4e285b10f361024205897117de30d43da870909a2210484b85a3200216aa024d10d02e60124232826c8b5f03e4ad0415da19205722aec55d15d600b4574879712e230d42d78c4b154916be01881811d562a42018c03101e51576576818129a22a422abc7cd07de53da24dcaed06b22b9a19ac92f0f7e0cd21cbc7cd066b1bfc1508d4283030cd45738aeb03022a9457683598e7e1fc41ac87e686870c9c34a4335805a370c574429da2a640e2126c6670a8e247a0ffc597055239d2018c03115cd052e31c829c806300b4574814b00621e6c69683431521052e00d8b1502962a92018c96f03fe00c41268ae50aea0cd45488181154a0aa4aba8c0110d62b8a19ac33529a207fa1a1c791005a2ba41d483ab14f609ac5314335805a2ba42d8879b15d600b4574824d15ca0d0c2ba833515c61a341cb929306522a9219acaeb03fe00c424d83351549126e1548c012ae90d0e24d8ae3066a39bc552433592de2cdc4b885b1005a2ba4018842b049a2b948a98329152258141be8335044229ec51492b10685126e4b78b3712e216c40168ae9006210ac1268ae50d1a0e5c552915315220cd45148ad50652155c1be8a7b06860864958439792e230d40ff8031055255d43aa945283ff2bb4018842b02ba25bc5f1945700362c5422980318062399c0168ae9072e2b8c1268ae503fe2bac2d8879912de2f8c4b88c35138a2bb4ae9934309362a447e385af2366327c86d887f1549126e0168ae90b621e644b78be3268625dc5bf8971186a271490991531efa2a94474865721b507fe24d85ff236640140ff8aed005a2ba4389843907461c0c37f87cd0aba4a541f785bb0bee4a2c53145ff82ba07fc24d8aed12de2f8c3898e030dfd07fe24d829303ee07fc1548aa5053e350c576802d15d2060454887130f9a0fbc2ff838507560da407c8a628bff10cc0168ae90f3225c4457946689371fc449788e30bfd0e5e1268ae5005a2ba41cb8aa503022a4419a8221054a2bac2d8849b0f3625bc6708b37181e29ea152c71905490e5e00d802d15d20aa47a48b8907de062c38d85e104ce12cc31f86b9126a2a42152c3a304425bc42598d58806300c40dccf49171206fc0c58016806300c4552873f0cee162c0a5cfc70cd500c600d80a503fe07dc7fb8aa50062156c37e814b0fce06e43c98b350f82518433541b98e0e2a940168ae915d616c41fb8e648063006c05281ff0062052e514867680633fdc552801b014a0a941268ae500620ca40df81b903ee1f9c0a586fd252a2fec552824d15ca00b45748aeb0b621e6c4b8915315223f1c35c8575205e2b8a0a5c02d15d21c1c0a58aeb0b6238ba0a5c1ff053e1e4c0a5871f166a1f0430e819a849b006c350874f049a3d4405281fb054a47b4b7f831109bd0936350874f003619e421586a10e9e3b4c35a858b049a0e5c5d094791f961b5a1cbc01b23ad0936350802d15d247b411a824d14f60e5c3cf896f166e400c33a8aa48d6b1d3c3c98cb503fe388c4ac46a18d4210ac0168ae915da006c2d8879b12de2f8c3618b15154a1ad435b46c3993e16ba350c02d15d20e4c576802d0d422a9457486b50f3625bc35bc02d15d22f8c59b8d0d010a2b542d78235146a25643c946b5805a2ba457687331a5d1a8639e8ff68d2f195c4b78be3166e1a067d288308cf302940e281fb2dfe51a233ac74f00363fdc5d082a92aea029437f8c970ede54ba26bc1bf09ad19ae0c08a90801f10b41f8832112e225bc63c88af166e42b46ba8b8f0692003c1e480d7034e056c48b88610af61a5231fd32509661ae411083631445187631f819501f628c42ff46198b1244f230bc2351c09184619483f7171e3fec1e382350ff117fe5488181154917a620389730642572a2f0d5eb1659175683c92c9020a0e521a2c3211f49026615382a10132004428193f30689173e38484668b93) (ReplayFast.packedGroup 6 0x455c19b41bd902605c41f6417b814a3fdc0bd81bd04cf204c05e83ec837b06f40bd80a51fee03cc19983370e0a12242dd85fb275213ec3c341bd814a463411e86ff166a19020bdc1bd02f608f629b85290e0105ee05281bd231a05ea0dec0a51fee03cc2e189a5279105ee22f8070814b05ec05283df18b102960bd83e11cde16341ef8813037a0c5429580a51a0254da0bdc465093605ec1548a3104ce08f40158ea484cf05ec5188b4d0e0e0fbc737858b0552006c232842b04ce55d43aa80a51a01099e01e83991ea60032131c2a900be099a0bdc46504c6204c1ee817b08aa0c54382848d0a1a51d4226867c82f700ac131881307ba1194001803d02f61c143818733062a1c1c2278bdd001905ee131881307ba03cc24d8465000610ac28384890a1a11347dd800d007a0efc2fd83992b361f5c26589990f6a24a438386ff0b9a1ccc7cf840d02f51136227844d017115566e28a588a871fbc49744af8bea364a24dc4650006035401e842b1d5615d4079858b14620fbc20a8b4b0e660c54227800d0faa264c61a891308ea4ca427c83990c0d11d6656803c862b0c5498444658b1a030c0049309162e1634a1a960d162910a60cc842884af231c12b417b8c9615fc954899911fa181c3048929132a21543bd88370d0a1a0c0bd90630a3221741e544118aca00421f9d325161d0e7e01e804315990e06337969a86ff16ec50a85c286af020c55640f1801a2c22039c79b12de2f8c01282110412083c31080730c4e308c078407392de2f8c03988650d1a2bfcb518c2280e725ec40a896f17c625c463c8579104616142c3888f0d361b2c421807315620fc4739834903ae075407140738c96308c3e996a30e6a01ca1a8c41905420b7a198c39f1f810b7e18d82de85cb170c1a884b30d625bc2160cff706663ce4388863f0dfa026462f421588ce4d120c0d34f09a1039e38880138dfe1bf49ea94f08007004c0c08a910b4225bc59b8e050026060454885a112de2f8c0018cf0805b148c44e4003805a2ba40738ae5042a004c0c08a910b4225bc5f18f7926ea4d0c33d8971073e19441608003000e484409688348583004c328802d15d2039c57282150d1a060454885a112de2f8c7bc9375268619ec2e9897b102a2cdc4bb8b7f12e231e4639839f138a092416089690faa0f2c362969f0642357c1ba80b7816e1b72160c43900250926346839f28760a0c10883270fa24d4c34d8475194908560098181152216844b78be31942004c1248651005a2ba40c08a910b4225bc5f18f7901ce2b949ba93430bce212c2e9888b10ce25ec40a8b3712e231e41cf87d1064238146af8b6911b20914189821508de0d2c0eb90b88493060454885a112de2f8c678801281cf004c21c80e683070e7c4b4812503ae361c7da846f0206100c17491930e8207842cb40e7805a2ba40098181152216844b78be318c225ec40a839f12d23de44bc8929166e25c463c89c506420d1446c85d30796039c53181d7226a2ada073c013005a2ba40c08a910b4225bc59b8e05046a25ec40a839f12e231e419088d917c60d1464f8ad50faa1ccc63089691ef2039c55289c5024a1b740018741158e17dc1244181805a2ba40c08a6307562f3c0098be30872004c7bc818114c6039c3eb87d518c20b040c18aea8583075c0168ae90756004c4e2879b187621ec4bc897b081224a440a846f05d221440d9d36b0f69060e0eb802d15d20eac19f87b30f3625e44bd8c6f12522054237846b05d223ac160888b116e23d42088059030a1a2c480856e8303039c5528333067e004c3e7802d15d2049421c8181082e060c01881270b5e513c6a78a7b1d5e06cc33f893d12de54dca848be3144e3de46788331200a2b942fb8fc7177217b20c1c02d15d20e4c0098ac7162625bc4bd8be3166e20547bc8cf90faa31840c18d4701c30b9441e82f301c20614afa42f3815e43a2172c8470ba642e4179838083071e340c142bf9a8e38e40c1c57d0db906060168ae90726004c21c833f138a2bac0c18ac7162638bc43d85552bae06043dc826d881224b20c1c0e703050606575826d0f71039e0168ae9072600b4574801308661e6c4b8896f12f225ec14c8be3166e24a440a8b311fa6327c073803682bb10cc410846510be119c15b918a81cf10cc4e281d71afe11bc34583f307ea23ac1e5856d156d00de6308329006e000c36e40138026039c0ae8aea802706045488013030700c47558aa48027039c57585b1005a2ba40c08a9100262b8c4e28ac70f3625c44b78bef186a2cdc664938d18961ee43da8aa507de102419982bf019e116c1b3836b044e0ef40928e530b46148c1e584d11082038405780a90156060c3fd915915a90afe0168ae90b62394c6a340e783022a440098ae309362a9407392210a2e0fbc0168ae9138a0e4c589824d865210b44b8896f12f622bc59b88151b0a0f1c1e4846b08d20adc05982be83c734841ab84ae81cf3a24576401381ce1574563802d15d2004c5318d8112f620544bc892912e230d45f78c7303ae0eac0c08a9115da2714575938d03121ee43da837f00ba23e40b985432219039e0168ae90026298c6c0897b102a25e4494896f166e075c1d581811522039c1998aa5085a2e3c6c28d7708de0b940838b650d16150412640e7805a2ba40098a631b0225ec40a81d70756)))) (q (q (ReplayFast.packedGroup 6 0x19bc001802b007a0e6401883ef0f722604464860709f2261c675841500d2010c1cc8f8b0b225a6a018c017005600f40218fb10cde0e645628dc514be0ecc32e833300d2000c1b380cf01d63aac247849100d6261c4c088c90c1205441f38dfb007200c458c406b80d200ac01e87b50e0e026a034c02b007a010c00b89bd1f62000c1df800d130632246788995132633ac61a89130f7233cc1f7840908162a3419980690cde197456286090c0e2ccc0a8851d14be0f9c6fd83cb0766115c42e8d3b06ce0674075815908e6043c27e85450bb501a6015803d0086005c7d8800d130633c44c98c3519e62a343dc83ef133224a401f806900d63a845fb406b802e3ec407f830880d30ccc08a80be80c72c5412994ae80bf11dc2cd40398eaa1132018d5990da9005e052809f0e66017c2ba858d006203cc7a48b890316054400b8543166a00348d99329194213e48cf8992802f029402f80f30b1a01a401c803d0732017c2c68031014a03cc5c48f4902a20fbc0dc8575013e1ccc00b87e9001a1f4c4c98c35122611d4031860e802f029402f80f31e9200e401e83990b1a00c45c4815107de15d400b87070f6e26044648608802f029402f80f31e92104c01c803d073216340188b890316005c048815104c6163c3c88575265218fc27c860f1236244c675892500d617ec2d687a50f42137c4298369147a1b645cb8f9e80d7029402f80f3171216349948f490316005c048929504c6027c2e2835f02f501a65c48f490316095a02fcb1500be029440983e300d21c0c244806b231a4662035c05f10260f8c03487030912141c27c8e6f03260ccc0a8837f000600e404f87330c82150c00690050c164c4c3e940699f16027c02f81611da1017e737809f014a2c54409833300d21bdc37a83e905ba017c03584ad096201c41188195173a1d0c3b087650ebe16fc12c87ab1d460aba035c5c30b76065450a4069814a2c544098e6f00d202e40c785c10b8601ac2fd817680d701ac497418f895a06bc0384177832600f401c839916ee204c04f8733014a16cc320850714961584272874f001a05dc0de417f8b7e17042568640817339bc052809f162a064c001806910260ccc18f84730072033c9d485fb017200f41cc818f032e0a8437d80710a2e12b45258b530e7e12fc399800d0afe00f43ca87d3132a264c7188cb919d6232c48982c92b02176c304869106de043c0bf8948832f0fa43818bad091216ea0c9c3151685063e01c881306662a3c05285fb01723f7c01e40b9925e2514035c7c31e96350a034c0a5013e39bc01c806b032e03dc0c7806916ee070a035c0a5013e2c5403584890df646342e1406b813e1cfc01c80a5013e2c5403585fb16ee39bc381831510260f5cb498733001a19dc80280b9033605de0e48c94817316cc0c98a4b038e158405c406b9cde029404f8b150e060c5403580390b7e350c0c9817703871cfc0dec677038e3b420bbc8130666000c01c809f0206047c39f873302ee1eb40bdc7670f5d05de00683b50ef60ac201cc09f0b1605ec01c8b150b1617d47dc806d09621224243843f2d2617bc2f5817705fa04642b1867c8073162c58a858b1cde05ec01c8071095e027c3998813095a141c1999307149611845a996932752350c25f84db002204645d58645058e00343e98ea1132a37a413d8ca504ed00e60bd858b1cde17d405282a1007216ec78c8267035f0cdc2449636807302942c585f502f600e420c82a100de06bc9128337168619020d7c0a50b1617d40bd803908320a840378e6f07b206f4320403985420f941f483372c6e2d0c246803882f7162c2fa809f014a1bdca4083e91f1601ac8c681ae813f02947fb80f302f60a8415383df06660cdc04f85f503b21c1c14380711f7212c424385ef0bd60bf421f81c3001a03dc50d8d43092a00f475087b5097209dc4c3827b0d1a48c2143c5370881076637e8b1f0a0e3ee4038409f82f60f7c1f18337014a3fdc18a82a7054203cc04f86fd163e141c286807101723ee42fd8b77099619dc0e38193031e170a04fc17b07be0f8c19b80a51fee0c5415380f3013e02e40ec8487050e31ec19a8b350cee170c24d818f16ee071a143c3df066e0764243817b054e027c05c83e3014a3fdc18a80f305a2170c2dd85fb09ca2ddc03b828685a30f7c19b81d9090e05ec153809f01720f8c0528ff7062a0a84079853707da01c42fd819309ca2ddc143c1c7050e19da0ecc17b054e027c05c86f90e0e0f7c1f183d7066e0ccc0528ff7062a0a840798493095a01c4015803d03b216cc0c9839905a22ddc96f81c70fe619da168c0c9009e2e6c0e187ed279a00320ecc55d03b20b422aecb770aba4b7c2df87f3031e19dc0e3455d8b6e0e640cd81c922a21ed224dc5fb1289027e04f870707be0cdc0bd82a1014a3fdc079849b090e157c2e187ed1a86003401e852b87324f3224dc17b0df202947fb831508ca126c265c7f30fcd126e00680030e0e19dc2b287b50ace236a232c02b0079027e015817b0df20f7c19b8333014a3fdc18a803d019e1c1c0018fe101ee126c232809e8937124c2db92df0fe61dcc33b856488cb12fc2af87ed001a4e447b944558afe4e445cb43ed8b763eec29b835287bf02947fb8c58862b0a9c15080c328fe50d4008855b24ca27bc1f1937882f702947fb817b037a) (ReplayFast.packedGroup 6 0x226409c80f10222005c041802b007a454c486807b008602442fc866f204e5a6a048c7f3005600f402180170106177493f934d159100fe00b8083007e0244015803d0136010c03d8acb1566312c001898719d6274c5628ea100a5026e04883b3029e28fc2fd80f91b06013c140885302ee03541b680f31a4235bc0bf40918122026c01f8017010600ac98f828d007a003403d80431306471a048c465007e026c02693470122005c0418043073201e405c8123158a01ac9e1800c8247005c041803f0172024404d804d268e01e451b83992a8213243d98329085a0fdc7478dd312ae15fc08dc009000502e65338e8f15b1026e01f8053017200240b0803f005600f40298017010602e4004809b073201ac4279061172d02e6015803d007e014c1cc8091002e0034a048fd68123024405c802b022300f408d80432695026e02180170106312c4c5892914be075c1cc8684812300ac0228111012224e404d4111812200fc61783b100a5024601e80b9007e1fcc091809108e2014a048c7f3001a00f405c8091002e020c01e87f3001a00fc1cc80b9009a026c9a38cf1133224a44c988af186a26544528433146e0ca476490a9237a0af44d48467119e33ac264833d0bb21cd439b81110cf5026e01e8399007e02e400680170c4e3f0c04d4123801a005c01f83850762014c313839901373b8404d40b9802e0ecc09180b9029e28fc2fd80f909fe45cc3f7804f0502214c1b680f3084e08ba05cc1230056005c0418009000600fc01e804315962acc625898719d6274c56293f70de202e2091c00d007e048c68580030c9633c44ca8ceb005605120bbc0f91a7a214c51280f32cc10516006803f1a16000c32583b3007a3b5402185f90bf60e02091c123002e020c006802b007a0e648e34123807e014a08dc03d0086005c041842d16b100fe015803e822b005c69540bbae4a07c2052c009000615fc00b808300561fcc01e834d22a63daa029c04f002e020c015803d008602943758053159629fc2fa8c310bba0e1400683291efe13c44fe8a9513c6299a029c02b007a014c05cc043002e020cb678a76814b00ac01e8043002e020c0528a772d9e2b2a052c02b007a013c00b8083014a278c0298a7f14ce0e9c5bc40538b8e01ac02940a58b8e005c0528a9500d64f3a052c017010602946b58c2e814b005c041802b007a454c4c988a30b8e1e541c283b7146603c403587f30585026e00b8083065248f483c90d52245014e00b808300a6026c7e1405380a6003204dc12300fd014e00b80830652162c2fa8443223e30d4015803d002e014a048ca610722005c04183f7073235fc8458fd280d701140358adb0bea263c3788a8080d701ac022c0171a021fcc39f8045213a039c3f3858b0bea0c4418082fb279241d47dc8f8a80d7119456d85f5002e020c60788a31c9a177403c406983ee276a00bc09100d202e400b809b0d3200ac01e8079014a01ac78a81150192046c26480bb0e8e003205dc0bb005600f41cc8009000615fc3da89810bae374a08dc115019202ec015803d0732005c04d869900f201ac3ca811b01e2002422a80028237032405d8388822b02ec015803d002e026c34c807900d63c54728896281ab09ac10040a580d6005c57c409b817601ac3ca80a501e2002404d80d515de2b642ee85fb13f503563ca80a501e2002400180bb002e00ac01e80d515ae01e455c8e4d121a274a06ac02b007a02ec3ca80a501e21fcc1a6809b0012000c03585dd0bf6013405c857f172e243461a80d5268e33cc2aa40d58bba17ec3f986eb0f56290405d8497002e28bc1db8f0d0fc60ccc08a84d71f1a319411084151fd502e605d80b8814b11940a28993186a035467980a481ab046c06a416193f62b6208dc0bb002e2b6c75d811a828b02ec1cc8cf082372bc427f8a68822b03ec15d40bb802e01ac57c811b002e08140068a81022a02ec015803d00f208fc21c8e4d071e228c4c98d4a8237046c08a80170bea2fb454b411b822a3b9401e85f500d603241028268822b005c0158205007a051456640bb805602ec00b839e81ab010c03440bb8236006c25880bb09fe4e5437590a4817717d408d858b096217047dc8eab2751029600b8a9680d7029405d806b0e0e035404d86e1126212c408a811b866e28a208aca471df2282c12940d5802e035403540ff809e493a06ac07908c901ae06a8003014a01ac006802b007a1b944538d030a5503f6407853c81ab01ac006802b007a1ed44c5892913022f8c35e864b17ba3de417a80c382aa186205fc32104bd02ee06a803f807e00f2052c0fd00560294035809b0dd217d42c580bb1ab6046c1288fba814b005c05f828b014902fe04d82eb005600f41cc959b00d6003405f85cd00d600341cc809b06425b744528ceb254e08d4a6a94b30a6a12fc0618f73000502fe547935d14c1029604d82eb0056029205cc01715b5029600b803d00f21ed44c58929130e0e640018f9f013f33ac7408a68813701a4048c04308c901ae37287452b6a1fcc5208dc906c20b5cae187850abe09d436d4069802e2b3201cc2a7185624ac942401780d2081400b4031a7fe044a00bc02b007a010c00b89bd1f62000c1df866f07322b140188a8d064233cc20383871fbe261c4c08e27114a232c46492fb03d2182430380ad1312149a018c0171f62)) (q (ReplayFast.packedGroup 6 0x332449488150d0e13140a1837305060f2a099c73f001227c409986d5097e048c383811100063a140a2cadf1c1a273a099c73f0dce1dbc3f28dc90fce07142ad8ba10971048e00683bf1f1605e43838111002e00240018b0715e61ed44c389811316263444c8ceb119224a440a813302461a3c0a28add13c2036c3048abf227242a44784145801a005c579873f02223e2c58380090e0e1ed44c38899131a205409981230d1a2bec5ba81fd0ede00e601c8ce5002104ce0bc8009000615d475580a1801a16142c385790f1a27549338a9905460dc4050825f041208440eb88231385048e0068111160e002400180170e0e1ed44c088c9130e3bbc57987150e7e4b9c18f832115324c9409182a9167e049e0998ace82470fac0a8860d09f21c1208ac3110fc23d82088c7131b1e1fc4812811106b21cfc0cc8421059e5072088c7130fe21cfc3e492f306a64882086c4f90c1503f601e94da81d31c240d040c595fa2e4c57a40c19226182461a84590f720f0448b40b98d1e1a440864099801a0e4c2b84021801a2b7455f8a9909de2bca00bc0c5018204941ac80b9054e1cfc3888e4f002e008437e84f90012000c04c844f072600442868b150aea03cc3cd897117de244c3038bf5204e2ef40024099801a031406080b90e7e1c4472786fd0132008407491a30d721bb4027827918be0d74992841506c614a492782c10bf903a639f87110dfa002494a855b292d0306006873f0e220314727845f00420304079860103b22c52060c73f0e221bf406283590172393c04c82a7001218ec07487ed089e0f4c1ee801103ba1e4c28685030182066c2f040e980121f3c0108a05002e1cfc38886fd09f2000c32280d58c0e032668d891a818b1cfc38886fd00424f5400b84f9017253c43f880c50012000c3cb8971186a244c303857f28850316004800317ea1e5c4b88c35006b312c8154021802e1cfc38886fd09f202e400483830fe2008406280c90126023c1809295065e1fb432280350bee0fb201ac00900061e5c4b88bef186a244c01a86070af2312c56840c98e7e1c4405c86fd018a002418887ed01924a54a5e40c98e7e1fb438880b90dfa558c062cb751c9e0a9c008859706220322010c7110e7e0e0c3f886fd0172002406a87ed004203142278e4f07c20f4c1ee801103ba165c514850d0ab2140c2f9863b0bc250440cd40c58e7e03543f680210e221bf405c8a390d72431c06295c081ab1c4439f83830fe2005c05c864506220a9c3cb8971186a373413e4017801a1cfc38886fd0172005c53580d50706075c07480fd0f021b7c3768a83022219141888685054e249c7c98aac8223003439f80d5002e29ac0eb871107061bf407480fd0f021b7c52287ed018a570430194bd0bd6113c0ff832e81fb0034388873f07061fc458380b905ee0b2c188831d0fda33642158a9924ce0e744eb40e9801214942a8877701d1035639f871101aa1bf2074c4bd0a25005e39f87110dfa005c06ac00d157e13e4004800315ba27842bf80d515f6352451d80db801a00240018add0afe278430340d589761b7c1214017801a1cfc38886fd27aa02e414983830fe22c1c00b8311054e06d417f8aad02621e049f4842d07ee0f1c37688b11f262a0a00bc73f0e221bf43f6801700420d5c2278e4f0022165c064c50d0ab24ad42f94017801a1cfc3f683bf2ac62e2c58383f7065210ac0048003157e04944ea87b9130e260477788ad078e0a4c6fb80b915e64f245b58acf0bee535c2f68a990546040c930801706e22bec52a8a8281731c44b1440a58012000c8f38ad0813f1bfc04c86fc813703a406640918e7616244ae4083ac1a2d8203dc7eb038a07043158e7f019901ae3f586430ffd014e0068b0715be551c70685d0808b168c2d280db118500fe0068b00807b535c29985af2562537c992942480572c2c53780f1072600ac57b803d153a0c84021897118f200fc06780f7052e0d2c1a48c71150e080c1f787cd1a860d44582403f961629bc50d83f9007d010e3cd80f0807f2c2c5378a1b1a8617dc477917b09aa2c1201ec02b01e20ccca6d94d7082e16bc07c862f0c6e350c31c89531a9e578c49e8175096d00ae09380f107262a74190879b12e231e401e80cf234e00aa01ec00d0bee162c50d917b0c6e18e4258833702964ad4066816b2ace05240a39533050a3b1a015c0cf01ee310c3e685b903f1005e34683f1085a357c0e988a303aa31e448b89750b0e097a006c045001a570c1c2802b007a010c01f80170106014c546915318b6228c45f8111171e3fec1da825d14ed014e015803d008a1b9400687f32042203c3a48009000600fc00b9565010603f451b827103a21eec4c3898d013e2822006c017010600fc03f800d005600f40218017010600fc0298a8d22a610cc45f899322ca1b4c7e980030732164c2fc820c80a70114175800d002e00ac01e844700d5011600b802b007a00fc03d8045001a014c06493372b3601ac2fa8f7f04d24802035c03f002e020c1cc829d0b99014e022803f0229011603d802b007a00fc00b80830012000c02285f50bf628dc05c806b0afe1324052872a808b00ac01e800900061fcc03d803f002e55942ee898f0f5a1bc41c28053008a01e43dd8987114a130c2bf912280f700ac01e8043007e005c0418795151a01ec6258003130e) (q (ReplayFast.packedGroup 6 0x15206ec4cf2be6170202ac00d02660efc093805504b6171c01c8111002e002400182a301ba301c00682a3186a05846798a9482c330d43da87b9186a31cc00480030f9e101cac0840b081226c4919870900a213444ad814f06560074450899f1515053e3cc896f166e25dc5bf89170676208c0a3c2451e9a2f7c2a6873a81bb003415189d915ea2bf454d868d06421e644b8896f12f631cc63c8913122e25d459b88152876161c19d814f080a051c44e969f0a3a148c352820910461a6c430888f01ba0c4c3058d5d02b1053e2c38579064249541048823111e39cc0ea81d704bd04ce00681270072044400b8009000604cc99b82a326ca27645578af515fa486454d83f10d1a1e6492a897112de08244578917166e208c1e3833b28310526b638c068267053c00b811100720154093800900065764589897118e630d47ea8cd10d1a25ec40a896f166e096c39f8aaf24320ca41c9837b122e0cec122857910462b44447814902662eec9aa823a829f005c0888039024e002400195d9162625c46398c3519a225e449487b50f721c2c3848c4b0816119c47b814f154215e4367800503ae05ca0a7c017022200e4093800900065764589897118e630d47ea8cd10f6a1c243dc840b0e161404421846711ee0e4c625868d12f224a4637897716fe0cfc2cf814914b637340eb80e519f619340b9868b09d619cc33d4149824e02ec00b94db29ae14cc3974127801a015412d80390222005c0048003160e2bcc09380a1a4ce30cc45f800d24ce1ee44c3889915322bec34689d505460c8451688cb04120844050882303aa270a093c00d00120444583801715e61cfc0018127155a312c1fb89871302263477788ad102a2afc5b58acf026210b44fe83c702c229aa093c00d157e003439f81270c8a00e405d8e4f0fda10ac2cb833f001204445838afb002e2bcc4ea805504b6000c0a4840b081205fc567857904c21c240a7417f8e7e02ec727817b86662cfa0a4c00d06661ee44c381491dde05fc04c4127801a1cfc05d8e4f0b2e0ccc0fe800902222c1c01c8afb002e2bcc02a825b000604543f68c21024e0e1404c8abf02f61ee44c38eef02ff2dac567803d29b105ee006833f07de102c2049247159e05ec3848260824f003439f8111002e02ec583800903fa0ccc08a80391c9e1fb4610842b067e2bec579805504b6000c09387b90f6a1c742058709167e05ee00689d509a214ec3468acf0af2053c10a868303e6249a0a7c68d2d72599c19588a0824f003419980090006261c4c58eef125205241f78127001a16bcb8a4149801a261c777833313ae075c53583af157e2dac56792b1007a4be42fb839a822b00240018311022a0a9c98283ef0e0205443dc84f90cc6182a02ac0bb0e7e015479b873f02921fb432280550072044400b814e82ef37347f78a6d1d6e296a0b5c00d160e2abc57a906f1509053e00682e12306053c75683930f3238bc4da8aa7155229cc4bc870b047e24a45ef893f0a9a20620a7c00d24122ab20a4c055017655ca02ac00d0072005c379873f00aa02ec004814927ea01bc2928f1e82931cfc05d86fc80ab1cfc18887ed00aa053c61080bb0e7e1bf422f8148829f015439f83110fda02ec2289563011a37dc2cb829f0dfa0c746bd41498aa2285a02ac00d0072005c379403981761cfc00480551c9e30ac0a78b752936052401c414f81761cfc02a8e4f1856164462a91d902931b9c12991ec80ab02ec2c8873f0dfe002402a8a4905fe07ec03793f5258638ea091cc792d8e1b42062c00d160e2ab406d86631895015600680bb0b22044400b8009000647b4795848d0ab2137c02a8b0715e62ab455f8a831896261c777889916d627b456780c51531015602a879712e230d4ace8d211452312cb038aa1153e394c36740558012000c5578af515822a143cb897117de31e402a89ed153603166908a288177002438b8123018a02ec3b7892b23e229245ce40c582461c1c08880170012000c0a4814f1d0a2abc56f857f0189053e0068b0715e62bec56e81310d1a15fc9734149801a048c7c581790e0e044400b873f0012000c0a4814f160e2bcc5568afb0f6a0fdc34689871302263444c88ad102a04c44f4842d0af202841e38acf02c3535c14993c8829f04940bc800900063a144ec8aaf15ea2bf40a780c50f2e27942cf85870b0a25c424a832918f2535c54d83f104bd053e5578ad10af203120a4c1230e0e044400b873f026700340048003026610ac3f686452b2248647268dcd117e27f45564133813204cc589897112de25e44bd8c35166e31bc40a87b5106e2abc57a8afd1776268c141868d048a0ca46ab8149213d04ce0068b07155a134c53541238e0e048c742813303fa1dbc39f8f8b16ea048c0bc87150e0e044400b800915ea053c01c8afc829f0e4c4ec85c7077e0024001868d0f3225c44b7897b18e62cdc40a86a323fe051c54d8333264a04543f6842b03ca20ac0a4832d118628a45684149922e25d45b485870d0e49aa0a3c3930f3225c463991ff0d1a1a8c4bd881512de2cdc48983211b2e0824108891712ea0cec2c388230d36218444784d106265a7c28d8d5d01ba0564305413382463e2c0bc87070222005c004800302663a144ec8af515be2fd457e89e50afe0e4c34687971376427c949896f12f225ec26681e7065a) (ReplayFast.packedGroup 6 0x1d62bc807483e30e3c50f41e9962601aa0f3c24f0139026e2cb809a83cb1bb476341dd83960b920e9c51f0955074604984d88393008c1e141c5804e230a0e1c025114106f603795e28373162c39241b78e8a4fa20a5c339029501060048040835f0e4c01f41a1ab5203c20cdccdb014906663118002832f18ac001409ba56a026a039c3f1108900360068072830700340c14193801a112a0c7c00d07f505fe006852e82f700341514179801a06da0bbc00d13c10586006891c82bf00344fa4159801a0eb2098c00d0261053e0069192828b00344b64041801a01020a1c00d0ed1048e0068c8e8223003479640e9801a109206dc00d24cd0356006964e819300348c140c5801a513a060c00d1a6902ee00683bc816b003454140a5801a2752050c00d0771027e00687f6813b00345834083801a2afa03dc00d0c0101b60068adc80d70034567405f801a2a6202ac00d14d501460068afa80730034579401b801a1bca00bc00d002e2c1c00480f10036191432580030b2600e43998ed112da30fc0b7842b0c5618949d385090df6481c9f29266807300340048b07159e005c00d80f10c96000c2c986570caa19144ea8039130e26044c68eef11322294456881500a22ab44b6843307ee015403581510c56189402f8509240e0784038817900da19ec1778131078d01b642f876b02b602b42d2406b801a2ab409883c880bf00340788aad0866164c5838c470c56166431285091a42481c03880ef013a4f7495a80110132114c3084055801a2c1c55683f7001203c4219864b15320a8c3a940518b26017c0358b7100aa014490384290b320cdc1f3406b9c9e3f8c154833908be05a468e83ea80a32dc402a92070852166419b805080bf164c19982b905da481c02a862b0a125ac4992805080ab05a4041817080a3311c6fd859900f6004201cc00d001203c432580030c8a005c58389d519e6312c3dc8a9906ae102419982b905da28349038af3259a2144170806b002230fc0b78bd300f5006e00480f119e20034567812713aa264c4cc8c35125233cc3da87b916ca1a0c2048521125a17fc34c8236802f00345838acf001203c44ea8add13c215dc09391c706ae005c0018d4d0812006c03685170a120f2c6068afb169e00d44ca8993104e3bbc61a83411b4d00d67bc82f50ba5006e00689d524ce1024b58842b0fae2e544ca89991dde24a46d381430d06139c29f8214802f002424080f08013005c088803900aa006c01a87cf140a0024001805f00a2051457e405f804e26f49c789c080a301448138ac512c20304564405180a240d432486cf0f2e3974682897112f2102c20484a7000a24a410a8e8680a3370c6e68005124a25c434286830f36118c3dc89871302057c77788c9107a53bc3038d3b028611dc6484035801a2bcc57d8add13c22b3c6d88abe803700e402a80bb0222005c39f803508e61bf427c801b0012000c0288adf17ea017a028c0090006027c0288ad90c8e017a04fc009000640d456b805f8afe0352028c00900061f3c34687971cba25c4205840918e630d466887b500a21c244ad84d1072600740a7401b801a1bf428684f9003600240018b0715e62bec56e80db018a1a342bf891b11fa027c61088cb13160c7c9594035801a015401c80bb0222005c39f80090006029401a80a12e360024001879712e225e46398913024624a466883bf1c9e02a405a8af515be2fd4af086850d1a15fc30386090d4a075402f40b592e230d43da87b919e65604547923301d10286006825b006a00240018017022200e405a8b0701422bca05ac79712de332401a80090006005c088803900aa02940a28dc3151e274c54540358012000c00b81110072015405280bb0e7e348401a80b5019216bc1f78e5d028b41940a240c98012000c39f8111002e02ec02a8039014a00d405a833f0b3e03245fa8c38819303244e08ad7102229843cb83ab03ae373472e897712f25a7c3268649081610245bf8c6f125213441e5868b1082174c10a80e5026713ac33940c98afe191c6e689a914ca1a34060c797022a25c40d08e4c816b00346908b0715ba02d42638a6a816b00342d78abf07de205c4e94035801a002400180a50b3e00d45838af315ba2784541800d0afe1a344ea80c9015202d4727890d01822ab2064c57f022a5c3c09383cb10ba032426689cf121a33ac61a8913124e312c304883302b1032626888d30afe202c34a8239188212a40648bd5267a1962093c40b04fd04563848e4d136e249486140c99016134410a88d30d0612a41398926816b40442bf80b52272233447e8608806b1e5c4b88c7319a225e4494896f199225dc5bf8c491226002400180a5006a2bd456f8bf5150a1a14346857f139e2f0c26288330d060ea40ea86070c1213340598519100500d60068d210012000c72e83ef019200d4727808913e900d63cb8971186a00d40bb40dd81e6022406e40c99a4238646a786fe814b003457d89cd15fa2bbc56c857f0c8e370c6e68a9514ce34840528a7f07523abc7178e5d12e225bc38587090816244c66483cb0342182489c8828814b003457d93af0b5d01560b080550e7e02ec0998e4f0b2e07f40938111014a05ec5c88460814b0ccc5ba8c2100221fb4982864502a2045406480a482f704cc39f80bb1c9e165c58a416182661cfc05d8e4f02f6))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc3cd897918de20dc4bd881512de2f8c4b888af0c4e037408cd28b14dd03766788657155611a423581d502b900660fe80190b7d013e7d78b04809b000c4e38260803307f4140827f0b750056a6881371a86085c15a81cb08f618dc31c823b021a086400a80f906a6013c00c804d29ae17dc25b835f023221a2026c6270f3e25c44b7897912262f8c59b8cc91252308c4ee8ac315ee2b8455882db0afe20cc19490a9234202e4957401986663e1c15081bd127a54dc0ba826706b1005609b8217002a006431c81cb1a8608ec086821904e60874313831f1a420d7c047819d009a1e6c4b7897912f62f8c59b8c6f125220546118837158629bc57f8ab11b9a3a1c19d8649060a19ea026cd210e7a136c09540199a861c841d181cb00f6006406e4015826e085c08f8d430e420e8c04484730b6a033c0e5823b021a086400a804d0c4e1e6c4b7897917c624a409a8c231c51047e6a187210746022400cc23b04c6350c31c835f03be072c00a811f08a600640e3435f9da23f84a0e850d0536004210bd4d1042d0b462278174843b0dac10e836084e7072c31b8d4302960d8a10bc219021a04dc11d82d106bd0136026827309b63484044821d018a1b9c10b42d185a204da09ac79b12f231bc41b89290c961934324894d15ee29bc57f81d71d0e04bc09a810509d60e545ef436186c20daa1b1c3332bca0d86111815e85b7191c3258ae085a30ccc23d879283eb0cccaf285af05b504de09b87130f9904dea68813683d73014b2b4137960a07ac1bc87cd0f9631c43b78707021a0b440799461040607d42a59541026d0b460f583790f9a31c4086821901aa3f4416842f785ee3f5a1afc79b12de2f8c58282af8c4e308a0f5c10d06f2162c10c87cb0f9a1c1c0f58c710e521dbc3b084951fa212dc3fa82af05a30b44313879b12de2f8c7eb8c2305ed0b4610582d0855f2bdc4f28afe8417192c6ec41eb8b16170c07d8c7083bb488420b8ca70e5a12cc0cfc6530b85043601f88e303ba0864a68871301e203a41af80f9033e08ec6a186390f8628948ad864b056a02d44ca89931332229467588af122624a4a24810d02620d5c091873d283a1bf414983cf1fa2535c157410d86660a840de867f02a20434a1b419f81f232ec3e68a1b02620d5c1f7806d02ee34341058995132626644cd810f114a33ac4578929102a0dec79083c708d611a40f581d5056e0abc0cf435fa9a203a4078803f0e26086402a81d706be324c11d40158e260e8c47187c31a860ccca1f80c5002a057a1afcebb00da162c65d96f10f9a04c41ab83ef1afe22fc45e88af17c60f248ad8151040a000a152c58b29b107760e5803f21fe1c640ee82a5082e48843ee84a30b910d7686c8a6e86b33b44a1b435187522a1a10cc38501320de407c827729be27fc1a883531a86170c7e8839300da0d5c1ac842d29a203c410c88052a0e000a1acc10304320e4ca6880f086a710745094219870a02641a8827713fe537c07c839302ee33c44c988af06ae08645098d430f9a1c4c01f421987de4884790863702a2170c2568d2106d208640664351882e4be21a6c64b18ed038e17980e28693193433d4345886a15a21a0c0711a8616fc0ca87cc867b08c40cc43398dda0f42197c0c10dfd0c76102870282e305a418a8fe302e10c5610686fc8617112439b824709e90c269668b231af90c0626e86d485ff511c00142fd9e9a0bf4349869485fb3d3436486c7048e237a17dca011ef90b5e3a882d685ef19140cc42eb85d61bf2176c6fd08be0bae102807085cb002401f416382c6098216ec20503310b5e11886fc85a305a400142cb82e20982163c64504c1026ea6b84b11a42162c2fb94d7265e14cc1359619031a088404d427d86ce0dac11380ba831f22340c78e8884a7142c36f8c6b036e1d14110825304fa39ac850878085871b7c2ca86b28487090c896817085831bb461482c102d205c425e86b303ca14cc0cc42c18dda09840cb8251047212f428a93fd00e2154418d830a857702d43e780e9047e0aea15ed4550f9208e4a2e42bb84ee16a215cc4b10d650ace3718f908563162c85542af810602940369121215220b2151c4b32bca1abc11488b2853b07fc3c9429797c6315c01a428d869e0222145cea71bf601a2143c1ff1d550a1611b822f002101ce221807319e10a060cc9655000509fe4e38f0b2da20982125c05f02f636ca000c64b014a017c0bd8b7d000225a441184d0839f07540e7894682a7244c45791a102a6092a13ec7590976154c28586df2362285a13dd3d1002109e60048a9684ef0e4c1c780b481731e2405c42738b1621b20c3c321030d0006192800084e31e2c2eb41ad899206b20eecca703b907463ac81d084d7181432042698c0a18f200cc605003105d6302817484cf181428942638c0a19da001c62900050986312800284bf5a0c001417182e2000a0b3c16700050976309800284b318b400142578c62000a128c6350005093e30d800282c7058c00142438c2a000a0b4c169000505be0b78002847718bc00142398c66000a11bc66d000508c62878002845f19a4001420d8a22000a102c509000508063f5800283ff164c00141fd8b1a000a05cc78b017107662c781d8800f001c159400180021c320fdcbb506e907e630f920483ef0e341a241f38d5211f2049c0930915) (ReplayFast.packedGroup 6 0xe847f58f8f0dda1f7a076c0bf0f3625bc6648be305b6177c57f89cd15762b647bc8dd10042436c2bf8c0b22420bd4a2e87c301e6179c25980b90aad02fe3cd896f19920b6c05f8af881bb2b0c4e98ae0817f2b6c7588abc81730c941a140ab81420004391801502f608ec0fe87cd28ba12cc1908556814300540bd8a9d01422a2485e80a100020054391806704761f341f781fd153a2a24219817b0f3e4a2c4b78a5917c60e2c3228fa304c206642fb8a1b2b1206ec52285f0814300540bd80a104162a72050c01503fa003454b4067802a05ec0008ddd0406019c03d804f1fd205ec1058ab080f7000436f8723057237746ad801528ba0cdc3e68d4302960acc16982cd1c6e1f7c49e8dab2a6e243a033c0010e4636546ad801502f62a740338a8908663ebc027c6df0e460ae46ee8d5b047607f43e68ba305b2013c0c58341120a1cf4130957f14921b6a033c001002a51743e68d430c7216cc2dc82b300ce028407f4001800201ec172408b8fe23b143a280a90dce326418883192e6d01ee03d8009000101ee00a808b00022bc413c811b0b3e05ec3cd933700f616142c3897118f22f344bd881515565b5c1f889691f6a02fa03dc79b12e231e45e6897b102a22bc48b868f15565b5c1f889691f6a01ea054c7f1187a0644762408ba89a0002043c1d51a2101ee8cb8157017d018e6028cc2806319147d196a704c210cc35640218fa61ccc1cb4019885e25ba006c23b0e261f340df945c8003005400081fd001a021c2c585750032020c0368357086601fc67780510dce06e200cc19503f90036000858b236603cc2ba8015001a2a740788ac315c234b44b78b0519920aa43898d4910f9003600a817b001a00042c5806d002a017c04180f303c246cc0fe80a501d2327c402808b0642043c4ca89991336130444c8929102a1a5446c90a912d21342006c001034607f2000c015003200040188a9d01e206843ed8ab115ee010c4b8897918f224a46a9800d047601ec0108f3b14dd00c60008019002a018c054817b0b3e00542e3864b06ae10cc02f83f119e2072c2f289951326266c6f888a502a6205405580e3086200c2054c1a300c501ee11d8a1b05623f441404063802a006411d80210c8a00040bd93370c4e01ec02f835707e23f4c5d4899500aa22647af8a1a8003006400a87b30172000454e81a100562c143898b0501e22b0c0eb8e7912f224a408c896f166e25c463c8af713ba0c84198806315fe1a3419d969f0d0a39e44b88c73024a193433d891908ce1c3c06c84990269018e39e80411856393c03140018032005405c80ed01ba00e407b85f7024a017c389817b01d2456c19089930002145ca2e834105420cbc74f8e13016a080c16f400182f6017c8ad899b102a25a4190899511322364052859f00020f2c060882908be393c0ec80a881ef34cc02a40ed807e03766ff864b0173006400a823b004208dc14280b9160a006400a823b004208dc14280b900f600fa05cc23b054e0d64389820528bd01ee00c8015047600843228dfe804302e413081990bee13ec7e8816080330054010801900f6021e54e80f103421f6c5588af71a5a0fc44b8800d010d01ee00c8021002a01ec38980dd00be01b401c835702ee0c8c1f884331fa641244c98e99065d037600c8021002a05ec3cd896f17c60aba03dc021002a00fc0bd81ea803301ec00c8b0480f708ec0108015204a1c4c3e683ef023e108478382cf05b203742e185bb019e01ec09f814116921d9c148807f257a0d5c544817b0211006601f80210476006403d801502f61e6c4b78be301da170c7e882f681db00540bd823b003216dc07b8c711fae08ec7d196a70646155a010c015004208ec6a180ed026e2a740788ac315c234b44b78cc913a635b457f41379a860a841fc823b002a04dc02f806d007205dc197893a826f08ec00a817b180a3744399833481db2c1401f8021034608ea010c015026e1c4c3e683ef28ba106c0df80ed01e205dc0ee80cf0b863f44606802100a1077600a81cb849610bc44a40ed837e098c0bd879b12de33240e58ac315c20b6c4e9857f15fe1cf46068e4f03ba3bcc7e880ed0b85072e0bd879b12de2f8c0df8c231ba210ac3998ff703ba0cdc0e585bf0b8601ec7e8852d2792303415383db09c603342b2827a83973fdc07681ca83bb141c37e41cb80f601dc27d93a923ca16ec0e38fd10a5a4f2460682a709c610420dfc205000605c60b8816f1da104de01f81371609068e00a819582f6082a09bc01502f61e6cab0896e825705a402685c30b7603dc03d411f832a062c086c5c31fa2000a06ecfd10e0502e60fe90cf0331013e0fe8195031601342e14015a9a20054910863701ba0434a6d81dd0a2e105c1f782190c4e013c08f879b12e225bc4bd88af17c62cdc6648815184611a44ee8af715622b8419481a3078e15fc16d815325260adc05c411f8e3e18dc0fe82050332000c0df8ed10df9013e00a84170c4e043410c804f002a488431b80dd021a03e40ee8517082e0fbc10c81fd0b863f440cc86450f3625bc5f18cf113ba093455841198ad6192434440dda9a2005420b862707de043406e81190c4e436206ec0dd002a488420b86270c6e0fbc08681fd040a06643228ec10231037600a84170c4e0fbc08680dd25160d7206ec219021a005420b92210a2e)) (q (ReplayFast.packedGroup 6 0x25e4494897118f22fbc639839313ba1ecc08c8a9d06420424a1d8029025a4a4c07f88790ed6227429083451bae1a0a07fc39306422c4c4b78b3706f609145b4837d0676061c4b88c7318f250ec5f781090d1a25e44948c6f12ee3464014929310f21dac023889d26d62124439896a81ef02ac0208015029656ba006c0010282053c006862701fe05ec99b879b12de2cdc5f1897101ee32847bc8c61026a04dc09f8917104a0dea0a9c6550cae151c040884d1126019c0eb90b91a8d0036055814102f61e6c4b78be308721c4c3ea87d70e66191418a8e4f001a0944176414f828205ec3cd896f166e2f8c35e814b0c4e4cdc0bd808c829702ac389873d0dfa081418a81711856393c176833728ba0f9c6318251001904be32a8657025d0506589897112de2f8c6788001002a02ac08c80ff0c4e04d409b8ca1027e1c4c3228329122e15d408796f104a201c415a8140800f001c103935a8283195c32a93750ba6222c3288393162658144b7897b06262cdc40a846f03ae00da09fc6c110e22f6209bcaa7136a0e4c589868d12e225bc1858ec117de2cdc32a86570bce00749498825254d00763c687bd003904d65548b1307260ca434b905281ff2b2c0f48439072625c44b7897b17c62cdc40a8aa11f023f4c6078d0d088a221c2a780370ba603fa08cc71302e2105c65d8ea704a208e4af5401581561c4c39e82d71e060c5437f82051a424884b78825104ba093c00a82ed053e0b3414d845306d60044075969500ee071a055c0ab007d040e2bc8bef020502ae0558b1312de2f8c8ad8b0481572c1421c81af162625c44b7897b17c62cdc40a8c9f01562aac6508c611ef20ca47bd80370ba61864b0280ff83ae222c03340ab960a10e4589896f17c6327c56d897118f203fc09a8af902322a5c19080ab2c0a2a0208cc00102322b3209ac723053a0a1c19b8a97058602ae05581ff0e460b043768c29048604d43e682510472079209ac3ef0f8628b402690a6823303fc39183331976094411c8071045243cc4d340ff807e03fc58241058afa15ec4bb8b7f12e231cc1e5880b11ae1d8c5d880068207244c2d2852723cd03fe6ff864b15e20004081811902f62b343cd897b102a25bc5f1897716fe25c407f89d1152e041457c40ff82f61e6c4bd881512e2274454b80ff15f104660818001159a1ecc08c8eca825f02040e7889300cd046619f8af10fa2195c32a8651035e2be43cd873712e225bc4bd8bef166e205408c8125023f038415f41198f3625ec40a82830caa195c2c488f9010225444498979125225dc5bf8a6925565a7c03381730e1e069444f41039d961af4a9d86570caa194432287d1020605ec3cd896f17c62cdc30c81f7152d040e0ff8001050e2aac0d78b1312e225bc5f18b3720f200dc0818125029d043e11c82dc82134574b9741058d1a371c63c8bef18e604b43ea93750f621dac124972f20661dd207fc7370e6a195c3e8812d12d20a0c3a040258e321bfc37e899d2b823562011c0270046009499689b081ef066c4d840ed989a270206ed2f304a208e49108f88817f105c3e440aba8aa0af41288c4281470c8c1f8913f1aa502865f18b3702da1a02046d2cf0d01022e3738240810f0004566406788de4524235404f8a7e150458d402b8666105c755802b0b2e0aa433f403198e62fbc48b83bb176100ae75580a30b2e54dc1548df6804315e48194015966a0baa006c201059500060108001031e0084078801500be00040158719100e00341ab832307e210cc0188d91132622bc1e382930e061bfc73a876705721acc259826680630054010805f001a0d5c1f88323000200ac38c80f1047607f402790ff1a82067c258803100ce02d4028843302460aec03dc8a30e6622bc8bf40678e321bb40f296c51852059cb75826127aa522c142403181e20d5c219805f07e201b464f8995113201fc37696c5040605ec77f400d800200ac38c802101e2005402f807b00a2003419081f1016a1bb4b6286b3044a12cc6a18354801b07f4006402b807e00860108067000200ac018858b0fe2223474484b51a8618dc16c82d50ae60d3c3c184e10e9a0c44008808d1ee900ae00a802104f205ec015879b12e231e45e68979125225bc6648b3700ce046c000859f111a3a2439183ef12161bb489891230c8e274c04390a9155210b4181406780020084018802b0fe2022c17c40318e460002015d44d004300840508001002a00ac0d18ab12b5e1bb43cb897118f200c46a9402b80420284000801502f61e6c4b8802b18f22ac4ad78d530dda00c6101911c8057005403380a1004208ec0fe80010e461f340158d410f8e05ec4b78be3166e00c40558645046e0a141178fd31fae3b442b981b50f021bb453993370c4e2da2055c1fd04c206640c58a4508fd00c64b78be312e222bc55496a3232e3f4c0a882c6805705ec3cd897112ee25bc63c88af16fe2f8c59b8cc9179a00c47e98aa9153e2a8c8e291210e6a226a010c0ab0142019c00a817b00021ecc010879b12ee25bc4bc8b7f166e31bc49480bf13ba2b0c57f802b03ae0464190833b01ba03b421b81071abd03b62f380811dea0bf206ec0d1020a04ba05fc01502f61e6c4b78be322b602aa010c72305b61e6c4b8896f18f22f8c66480bf01da037439187d71ba2008486d842b0e660fbc20c945d0836) (q (ReplayFast.packedGroup 6 0x2b041198109025a011c18b903300621e2c34783310391008e3cd897117de31e461a9213005631cc011808680571e2c01540bf800209e454d89b1153a2a2c3cd8e2f094a1b3c4b8896f12f20a64385870918761e345f78be3166e24a42d58155030a119c7d2867a80571e24348868f206600aa059c40f187502ae0048b02815305a47c5817081231a3427b88b511d1021e3ce8971025a1e5c4b88c35242631cc5ab8e9107961d8c9498327038a06c49a9407380e61e5a03ac00106e20272039c00512e101ae268899f0d2901a60008b02809f00343cb404b894216aa01dc1ff050a002a010c20d032d002e19e826102de0042000c00b05ca00040bd8c070076002c08d857900423a241f78723000209e463c8a2d0406012a01dc00b0012021a010c02105ca002a010c00b00120082015c1c90c3a0d2a010c00b0236021c000827902f60c84578879b12e215e448b8c7917de1a44347802106620724a4140258c920d22000c00b001200fc00580090f2e002c012811b010e15e4000897117de168c2d28495019e00ac2cb8e890e4648840f187928057116c7ab8f1c804b00ac012800b0236021c2bc80010d322c4c4b8896f12f22fbc59b8cc91252168c24a8723067209dc8918647139e4cc458e8bb3009e074a015c0010456002a012c00b0002021c054800b023600941c980cf2905009620b833313e21e4c40f845b051601a40658f4703a23082000c00b0012002c08d80010fe200940158aa7159215e41948b1312e225bc48b8b372a822f643a280a91d8a08d42de95fa8057002c08d8001159a15e43678abc804b51bc20b8333017e31c4b0c818d05150036325857912e225bc4bc829917de244c5f18549125200ec2d1860705ea197c23b88ec8017002c000802b0d3201d40bd800d014a03c4035805f0c96456c2bc83211a5237c45be8993074a27dc0f789130c0e479c24180b3034e1b2c4268112801b01d40bd80ab0056002c000807315a62a742bc879b12e22fbc63c85a3092a35648d182030dda28b401283ef001901d6055802b0016000419f8cd904ee0244078806b01d202d4325915b0af226544c98999114a244c494860716ca13e4781873d1da2048c0ce8074812302ac0158cd904ee002c389800101822b4c54385790f3625c44bb897917de31245bf89290b46207424a8d591b2a080c57f823f15862f1c13284e909da0c3c36680910d05030600580ab0056336413b820a8057002c055871300021ecc06b802b01be03c403580390c9636442bc8cab0182264a06fc42d21b22b4c57b85790d9e2b0a06bc0d701e201ac01c805f22b6192c2bc899316fa030648980c105cd035e0bd819513ba2b4c57b8a9d008615e4a41832112e2037c06b81f91a0a202420184a7113a0f2c4148d9881bb10e44b8896f122e1a34050402b8016000419f802b01e201ac07483570c9615e48ad8417066626544c989991dde244c494860916ca05446298dfb08ae06742d28075019e0e141b34075932a229477789930af201d42d2810305e611b2015c00b0056189c86c8ab08057002c05587130002105c65d8333005601cc56985791b9a0e4c6a38a6f019e207cad08d4f07d619fc0c6823d04d101ce761800a805702ac005802b05b500363b38bc4801702ac006800101ee002c039805f01e20d5c06e812880e70004055800d01ee002c039807f01bb1bb4aad407382f64cdc31380ab00022ac44da8aa1162625bc5f18b37254e0df464f8235001e2aa4b02833b19e20056589897b102a195432b882502a5003e39e93e880171c4c00583d51f960814ae096f105c6003a006c00d0072000403580f101561c4c074801500be05ec19080dd01ee0d5c1f887d700e626544c9899b052622644578815065e28b485688d91e4200a4b2640f781561c4c07f80ab0e2605c4a2e8a31040203dc087957318c5043ea2e83e90542003c3e640dd801a005402f832102f603a401c800100d603c405280ab0c8a05dc32a8657021e07fc06e80510d1a03dc1ab819307e204d445888c1132a0f1c2348b3105de0adc475859c81ef1c4c0b8945d01ee065c150820d11a9037605587130e7a052c37f86fd06ae4f5403f86e714aa3ae43c0831b0555005600680e9007203c40558713002a046402883570d1a04dc1c282770132037411c82050f9a0fbc08787d71956264c2ba82fe821f19140bb81ff021d037606e871324425bc4128807106360d4c111970505be03ac889820d1f960a2209bc00d01e202ac08c835700720054028868d026203a4000806b014a04dc3eb8cab132a264c4cc899b0af615f445288af125220545c7907906764384122869510c222140199163078a0a5209bc00d01e202ac08c835700720054028868d02620cfc074800100d60294389864502ee195432b81ff021e5bc41288071056a04d445888c1124e265409f84450d1a174c33d883d10be220c1e584a723be15f4412815b010a0f3c451914f18e62fbc353872714424daa09ac8a5119620945c740918a9e024207fc239040a06fc994820081ef043c130800f84a201c2006c0ab00021ecc00689dd15a62bdc1c98b1312e225bc4bd8bef166e205407b8aff0d1a03fc3138ab105062e3c6078245027e003c09a9033026d04fe0ea83f508d504de0e1889d213d04d6346876310b6252c84f9353094e1c3a07fc68d1626) (ReplayFast.packedGroup 6 0x22c54e80f70f2e25c461a808d0136468c54b408dab3a03da045c00b013e1bb46e180d101b21e5c4b8896f18f222bc5f1934326ea3de40408889011a022c034871101b5026e25984b10136162c06d8707196e322402640db896612c404d858b0dda241c18d80711d86013204dc3370b161bb4388888103ca30a476881651796279a045d1a300d101360b482570099008e12b825900e1002e00582e5004501d63838035007d008e005809d00be008c721806d01e203a464f4023813e002c078805f004601d44c9808a80eb00e404e915300e9022e005809f0046171c078805f007200ac03ac357007e027401a87071db202d437391f1046a095201ac73d18561bf444093d5011500ae7bc809d0646454c59884331fa6228c45f854f235655b417986dc8047002c07880390046167c028802b007e027406d805f014a167c01a89951326266c44c88a5186a205490992cd1efa140442180e904963ed407140358b1603c404e93431ef200d476c8b2f0b96261c4c682111bd220549da85d311160c4c07492fe806b03c404e80a50e161c2401a86450c9602cc0548261032e095c1068cf300e20cdc4c3898d244a37a440a842b276a01d409740358e121c2c3838f7926861f643e98035039e19ec39983cb01360bec4c68567102a0a3a04dd213259a3df423340018002026a09bc00104d5005e0008016826b00040bf412d80022eea094c00117a104660008144822700047d6411180020442087c0012a8d032600080c882130004b2341038002109a07fc00113b1027e000809e813b000404e40f780022a6a06fc00114d903760008ad081b3000457e40d180022c2a060c001158102de0008ade81630004398409180022bd202cc0011509015e0008aae80570004346805f013a02941ab832322a60ff44a0899309ee4ed444385e7010219ec42088890056015c3db81430b96261c4c0914f119622b4b3c817d0161015e1fe83230e1600b47be898125ba389c456817d27cd00ae000809d00be0d5c1fe80a5005600b43db81430b96261c0688211126e07ca016c70b0b9d00ae1fe832301b24b72005c0010056000400580090f3205344b8400b801600b454a8c0700024c3457e402d8002002c011879912e231cc61a8cd1005a2f84585402d80021e644b78be312ee2dfc4b88c3518e61a340168a9b0172014e7bc80c0805b00043cc896f17c625dc5bf93b50d1a13dc664897118f231cc0488f790cf6015c05b8adf00a616042c1802d0d35015e3cc896f17c625dc5bf93b50d1a13dc7bc85d3111619ec48c897b102a25c4639805700b210140ea8e730e1e33da05bc79912de2f8c4bb8b7f276a1a3427b8f790cf620fc4bd881512e231e4639859f016e100c108943b13be26fc19391b5273d02de3cc896f17c625dc5bf93b50d1a13dc7bc867b08ce5a7c2e3879912de2f8c4bb8b7f0d1a13dc59b897120a21e3421c87d5016e14e206bcf7b048e05e2065c7091c5d02ce12c8715037d02463cc897716fe25bc5f189710d1a31cc61a80b9166e02cc04840538d1a245c908832700022c2c4ec8adf00a619943d140ab800202aa017c79912de2f8c4bb8b7f276a25c4ae9868d18e630d405c897b102a0304017843d2bae0d9403340c18242169a05cc70b0f6e0b1435140a38f3225bc5f1897716fe25c405184011875028e61a91a90d1a13dc4748443136500b6000868d13b20c941048f0f06620d1c5d786a5030a00b2005c0a30016398c13c40a3800202ac005408d80022abcb2380a280632cdc5f1844311721f5a005c001001600c45858ac30f2e25c46398c3518f23df4046800116162bdc90989dd150e083c966899f09a202e4aa540318016398c0184097ad4e33c2018c0310dce002c3cb896f166e01a430b91f080b700044ec8aaf2c8e0c8c1f8809716623f4c63081ab090a198423582e911d6222c189805700b623648b7815c806300040188af52b02030473240c7887217a2060c00115ea027c05640318002002c04f80312ad602b638380790e7a1bfc37e93d51c120902018c001006201fc01181fd00162a14af08aaf0f3225c46398c79017e031c0f3901f0f162c0c24a834b015a0302063c00100fe2abc01187071606030639e8c2b05da095c01d40bf8002551c28240ad819e3e2c12b85c2806300c4105808d80822c12030c79b000225bc5f18bd1184500c6005803115ee01840008e2f15e901860008af500f21c1c39e86fd09f21e644b88c351efa25e4494896f17c6244c4e486bd0c960d342068c230c160bd449681a9018e1862018c00b006200044d54031806238bc000803103ce1e643c4878b01b900c60058e630002002c4ec95e10f3205ac4b8897912f60efc6398c79122624a440a808d015a00c40ea8060815b00045e89354811b0164291851d0d4a4cb43c486910d1e4b2c3068861015a1a52018c00113b22272005c00115261e644b78be312e230d454e89b1153600c4338871d19e21f5463095d70c8a38bc399802303fa2cdc5f186bd0e0e01e438483cb12aa1ce41708fa5266e0bb412b800a810f110c0464031953a1af401840478c963afa018c0010f3225bc5f18f7912f224a454d864b069a308c61d82f50c32117463f40238002008c00b803e80470004b43817b0002008c015ceb515e9008e05f802300021e6c4bb8d1912e231e45f78c7313b2)))) (q (q (ReplayFast.packedGroup 6 0x1e5c4b8896f12f62fbc5f18b37102a3de41c981291d82327c3ea8c61021e038401b82bf01b9010e64f87d518c2047a014c125016202fc1c9804312e22c1461d8041081600a205fc08b0173003c04380a3801602a4051408780161e5c4b78be3001e02a41998201275e3a9c6fd8c5f0856318c22b87d5032e070439980868163002c1d7800f066627fc92383ef264a02cc03c8a18814f1e5c4b88c7319a225bc5f1897716fe30d45648ab312c22b2c38e92cd101a3de49da88e910a2049a043c20d0df2021c17640a3855228c499287150639025e146800a80e7341401380728127002c50c8be91b310236004808b80f23a12008c00b0dce1fd475c8d2101d6004408195a080231b9c04587850efa0c6c00880b081170c042b940879206002a007c393001d015e1d48058809f1bf437f8205046215cca78403781fa002a014c05f18e6334461a8bef15fe2bdc35f8ad30d1a02e401485ab1d220602009c197033206347f0400f801e02ac00780d1009e015a007c013006e003c717808580161c1c129400f806e004c00796f7001600dc00986df00a61c1c285806281031404b504063813e347c459400f8dbe014c2118a49001d00de01b86aa809f1e644b78b3717c602140094037801200dc004804f01021e644b7862700261af45f18b370bc6018c5514081809e1e644b88c350102312c54f8aa11b7a2a9a040c79912e230d400980870e7a1ed43838080810f002c004873d0dce33948f88eb90fea027cb9b8d21011209d413783688023002c7c5873d0dce29546728eb90fea4b64008859701de029a042c6bd00c50206005858b1f8e1bfc24e811d295d013e009804f0f3225c461a811b00ef027c05687b4809f004c08d86e708a6013c00586e70e7a07fc36a87f514aa3ae4a4d8d21050a4f7412f85ed038e033409e807680c70ca40434053a362002a027c79b12e230d43da870712de2f8c027897b102a189c04f801319aa1cf43bf830d1ff1013e04b8ab08027004c004806900260024712402ba9d6002a009c00b002600ac0648cd900d1004e01b802b013e1e644b8896f186a2f8c3da8ca10e0e1ccc72e801318e9011e06e804f01a100ce07689bc805700cc015805701a21e644b78be3021e3f4a01bceb7156100ce2e380330057018c3cc897112ee25bc6348c7316fe2f8c668802b01162aa45588a73154e197c8c88f79008e23a2015c79912e231cc668896f166e25dc5bf8c35006e00ac57f8531150e391c3468329019646f48c88df516d2119c2a6882e80571e644b88c7319a225bc59b8be312ee2dfc0158aef03b629f2015cc35235200ac08080cb237a221c1948fa50caa251a015cc35005500de3cc897118e633444b78be312ee2dfc5548ab114e62a9c8c88052806703fc06c805701a20244084868d06520c2c3cc897112de22bc5f18b3718461f546308887010a41e40408547006e1754444886308f200cc8a7935280c7096c75b806281171e644b78be30116364457b408b8f3225c46398cd112de2cdc5f1897716fe30ec1ff840101162bfc34683290196035c48b84d109e6208c4ad81468117028c325810080fb21443424063955226d4558802f154d00ae8d4802a80bf0cfc005405b942201f2005c17b001500ae61a91bd110e169a005c02b05ca002a015c00b001201a40058dc304f1005657c89d115b62af400a8a808043148c1364015835a1e72005c02101e2017c04e80150d7a002c34c8cf3130e263444c8815018d0086071820b01c600543cd896f17c60084005802b017e027c36f8ce50252024c3ea8733022d013639e82f08057002c00a80210056589c3cd402181c6027c00a804d017e005404f8021009a03dc3cd896f17c63de406e80ff12f620544bc8c6f166e171c52a8285025231843ea83212036060c36e404d8f3625c4b638971186a1ed43838dc3006a2a5a010c00b002a356c0fe81e50042034454e8041080e39943cd870712e23a4c8a9804d1561008600580151ab6079412b81fd04b6008407b805b02d2018c1304021801600546ad81e504ae07f4045879b12de2f8c0468021025502363cd896f17c625c461a808d22a6025a045c00b1ab6079412b81fd0dbe339452a828502c6004203fc979125225bc5f1864b0fa60bd414c80c28057108c4ce90c6802b00ac07980e30056005403f808b0252044200ac02b002a03ce00b803e802b0054071c0d11b862a7200ac02b00fe022c06c879b12de2f8c06d825b0029036e67c80b6802b1e6c4b78be326ea03dc07f8b370b8e04a43eb832106f600546af408b8f3625e4494896f17c625c461a8bef00161a647178cc505321ee40aa82c926222a549c693750ba624b441e852326d6168c2d581d7200101fe09a8a8c8057002c03f809d00be03c4028802b0d7602d2015c0f10056022c1ab402b813a454c2198993193e00aa045c0db007d01fe03f80d11cc62a7203fc08b00fe002c071812f0f3625bc5f195610043027c01080f32366436a097c08b00fe038c005879b0b16027c4b78be30042589c034402181ce1ccc3e986450c9602a40108b1481c7052402b409b84ae01c2045c00b013e022c04d8a9d151e3e5439980e7152d026e3cd8971186a026c67980d08137022c05f808b0f3625bc5f18971013e002c8a9809b2ac2036e376821a813757e4555873301cd022e04f800b0dda) (q (ReplayFast.packedGroup 6 0x1c3b58d0f20660f2c9cf897e8047096c09480668037034400080df0756003c0318a29025202dca1380028033001403480050002037c1d5879912de2f8c004803500350016046808b003200143cb8971186a01da00cc001000a008c3cb897918de25bc4b88c3518e61af412d8041013220dc0148019159210e438e95d701421e2c195832d156635f4071806a8053001405c80408047003c002873d08be000401180bb0052000405d800f00c61bf472780ef045a022428380c08047006c00286bd008201fc589401b801e008c01240058036002403c80050002003caa0802a8037003c00d954100f20014000802b80c62bc405d8092804f06cc03e401b804e006c01580010f2e00644b78a5f15a62b146648770805700140008fef0f3225c46398cd112f224a44b78cc912ee2dfc6248c3517de009c00d80bf15a62a1c57b8aff14de2b8491a8db7271a1a3432788332d3e2c8424f80af1005006e013800500023fbc3cc897112ee25bc6398b7f17c633440158e2f18760b2400c8ad300362b22015c00500023fbc3cc897118e633444bc8929186a171c01380bf15a62a1c57b8aff14de5c3c3468dcb03ae5a7c9c681050d161b3c2a0821480531c54075402580c607f405980a9018e00940764027800a00047f7800f00c638bc61d870707de4c6c6b280259a9e031200ec58b00c602cc05480c71bf603b401d82a101350016000800500f200a200cc579001e0efc3cb8e5d1a0a25c42058409004e2fbc61a8913012a1ed4291805d0a0223cc43192cb08ee016a002c0090116006412d801d162625c46398bef186a334401285790f721ed41648005012a46549c680d30a4624b4022832b254100960008a5f15a62b240128aca803b003c00c825b0002018c05480a30f2e25c44b7897b18e62fbc61a8b37102a334404c808715a62bdc57f8a6f0e3a1a34748938d1cba075c26884f307de007444983e7067610ac033401980323a12014c0991c5d006603c8009003100961d5802e8033000404c879912e231cc668896f17c600a400c915b15fd00663cc8979125231bc4bb8b7f0b3e000400c8af714de1c2c384868d1876102c01684d1108223dc0eb8dcd00be05cc3458133004900a603c802383fa003c000806301aa02cc05480c700e20f9c05382572d690056070802303fa0432001c06303fa1e4a000c001001201a400080090726046c092802b0f3625c45f780030066001456640038056003c0318003005200040398015036e27c46ad8bbf01990056001800f000200240318029072600ac00a400b8516002a07ecce1001503ee13e800a81f30a94005403d807a002a07bccd9001503d620f800a81df057c00540e58426002a044c0890015017e02f80e481db3a9c00540eb87e6002a071c05f038503860de800a81af0ddc00540d5a87e002a066d5e500150316062800a819753e400540c9a9ae002a063d3250015030e97c800a81834c9c00540b198be002a053c0fb001501ce07c800a80cb0d9c00540638666002a030c4150015015e114800a809f08840054049844e002a01bc3af001500ae00580010236003c1998a290012049401b8acc800700040048069011a0006005802b001e0ccc001802900ae012400080d90dbe014c031871100d1000600580470002030405b879f1b76274a024c00b001e0ccc00180290056015c3cf896f17c6012404f80d1025201a43ea8733009d00ae005800f0666000c014802b06a21e644b88c3500c21b7c0298efd00c50186005802b1586003c199800300520d443cc8971150e27740928aff035a2b84030800500022b4a030c00b0056277457f8ac3001e0ccc001802906a21e6454381ad15c2012472e83ef160a012e00581ff013e0ccc054967b009e019414286fb032d00ae761800b001e0ccc001802900561b7c8d880630093002c3888cb7082a05a407a845b1f0500ae005800f0666000c014802b07260054021c00b01460804755402b8016017c0078333000600a41c9879912f620544b78b3717c625c461a8bef0b8e1a64092809f005610e463087d50e66010c5668a8113a22af49c68e2f1ef24d9c49680e10095010e388804e8057002c0078333005203e4a6b94db0546095c65b402980160ebc015400380be000c02480dd0052015c3cc897b102a25bc59b8be312e22fbc06881251ef204a402140498016000c07c802900ae1e644b78be301a2003c09490d9193e1f5405b873329ae536c7e8825704b201a45d082ed264a07d201ac0d10252308a00dcacb02da0182001c125001e027c001801b1d0a00dc3838079014e2b4a00dc09f001e1e5c4b88c3500361ed410f87070069006e005802900360e4c04f800f066630ec1f78e191a9e0f946b2867f2a6e290a001c02900061e5c4b8897712f231cc5f78c35189224a405f812515ee2a1c1a880488007002c00780f903fa1e5c4b8896f186a2f8c03982a501aa3f440cc80030c8a02a467f40738016095c12c821f00e202a40de40498196277456981130e3a30ec9c6802d0796206c47b80490d3e081c3b18d0480c3102c2d3402980e60344014839300c101ce0058029075e0494007833300e6397401b83ef248e2b4a039c02900e6027c092800f1d0a022c01b8707014f00d4053407380160ebc0078333275e491a01bc57900e500a6014800b00be0344092800f0666) (ReplayFast.packedGroup 5 0x14003806d0cb615fc08a8b4f024e004c21d87370fb24e9c6778999081208549784013800a15fc5a7865b022a004c726890d124a264c4e9883303da45e2009c005000e1c2c40c83cb052e248a005c001001603ca007c025007d002e00080f100160024036800f1d760152007c00100e60054054803e80130004004805501e234cc00740098002002c031800f0012005c03980f90192003429980c7026e259c066400f8002002c0798001003a00fa006c03d01f1002e000800900a2005c00080f100160004002805506ae026400f400b80020014003835701e204e421983f700721a340418309001601b40bb8c9f099233bc9e1812713260d6c3c6870b0102459a005c001000a07f41ab80f101923f4408c91c70e6619140094009800200fa003c0010149001604e8001800202ac0034001801e001c08d800b001200045898971186a1ee41f7800500c603ec0678bef1a61002e004800f000a00649d7800f000a001c00080bb004e046c03180fb018a029c027800d00160b4405e400d8236018c1f283e7055a02f4047817480130024003c007001a003c03480470085003600d8007800e000404c4007800e00ac01180010f3225e46378005106e25c461a8bef0d3204840068acc800f001401480068057008c58280230f3225bc5f1800f00c60a74aae40298002003c03186df0032356c02980bb018e01c405380648047001400380218dbe03dc388809f009900363dc87b500424652003c023001a2c140038af90f3225bc59b8be315b610e4764810b0faa2fe4138400d801a00043cc8971186a2fbc002800f00c600ac0214023801a1e64002802312e230d45f78001001e018c07b81cd01ae165c014802b8f720fbc5f380fa80531c44b3d80a9009600ec14281970a52031a006c00d0047008c582402780de015c060402395f200043cc897918de20dc4bd8815125225bc5f18971186a29a49ba81d70312009a00cc0490dda03f409d8cb7014e0332006c00501ee1e644bc8c6f12de2cdc5f1897716fe000441b800d15962b4c52f8a7726ea0f3421c944919e24a9c18381a50f160cb408381fb11be2aca006c0050e2203dc3cc896f17c6000400781cd01ae0064724800c8033027c77580e6801b0564101834f012e032a003c00114d10016002806900120014034800f000a006406e800101be36044bd881512de2f8c1d580d1025a00347bc80a9000e0364011842b0162031c03082051819008e3ea8d091061001e00280d10032037400080df1b0225e4494896f17c604b46408f7912f620544bb8b7f12e22fbc63983ab012203fc34693b501b6174c2c4867b0b8e222c46e802300b2))) (q (ReplayFast.packedGroup 3 0x192c03a93cc80170004006800b001d0036000800501e20d5c09c80050002002c13b80f106ae10cc1fb809f000e07f405693691ea626040bb85f70061002e0028001006e03c4003809f0016018c061800d01d20fbc0bb80751ea5002e000800506ae0fdc719800101e20d5c219809f000e327c0368eeb0021001e00082e5000d00268f48004800f00040798001007e00040288009000e006405a801301e2002c32581f10e661e2c4a14013800200fc02180088017027c0734009800200fc002800101e20d5c21983f7000e014438880f7016a09dc0988123047e01ec2d44007800200240058051000200e400080f10002) (q (ReplayFast.packedGroup 2 0x1b7c005811b0e8a021425d84bf001200142c580e50f250016000800500da05dc9c88f708013000400380030016021407a801900aa00241ab400b800200fc0038021000700041728001000a002c0788007013e01d46448002801700140008357001646fc02a400b80020b94002800101e2001c04f800d0016) (ReplayFast.packedGroup 0 0x407980070006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458208 : (runProg 6 (evenMask 217) (s2458208,get4 s2458208 0) p2458208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h32 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h112 h113 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z840 u113 113),Z3960,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1491,(R (R Z2274 u100 100) u112 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3517,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z993,(R Z4043 u53 53),Z993,Z993⟩,(R u1 Z1656 1),(R u48 Z2444 48)⟩,⟨⟨Z472,Z3708,Z472,Z472⟩,⟨(R u71 Z1150 71),(R Z4159 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3873,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u27 Z1347 27) u59 59),(R u57 Z2078 57),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3372,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3980,Z880,Z880⟩,(R Z1528 u96 96),Z2320⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3572,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,Z4079,Z1039,Z1039⟩,Z1704,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z525 u91 91),Z3756,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u57 (R u27 Z1220 27) 57),(R u6 Z1921 6),Z2788⟩,⟨⟨(R u7 Z691 7),Z3898,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,Z2126,Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3415,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z909 27),Z4002,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u27 Z1546 27),(R Z2379 u112 112)⟩,⟨⟨(R u65 Z403 65),Z3616,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1071 6),(R Z4111 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1748,Z2607⟩,⟨⟨Z569,Z3786,Z569,Z569⟩,Z1275,(R u7 Z1967 7),(R u120 Z2835 120)⟩,⟨⟨(R u71 Z729 71),Z3919,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1434,(R Z2167 u122 122),Z3199⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3445,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,Z4022,Z957,Z957⟩,(R u32 Z1595 32),Z2398⟩,⟨⟨Z442,Z3653,Z442,Z442⟩,⟨Z1110,Z4131,Z1110,Z1110⟩,(R Z1795 u100 100),Z2675⟩,⟨⟨Z609,Z3833,Z609,Z609⟩,Z1309,(R u71 Z2003 71),(R u120 Z2887 120)⟩,⟨⟨Z792,Z3940,Z792,Z792⟩,Z1468,Z2201,Z3247⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3327,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3966,Z854,Z854⟩,(R u32 Z1496 32),(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R u71 Z308 71),Z3524,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z4049,Z999,Z999⟩,(R u65 Z1673 65),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z481,Z3715,Z481,Z481⟩,⟨(R u71 Z1156 71),Z4166,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1886,Z2770⟩,⟨⟨(R u70 Z664 70),Z3877,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1377 27),Z2086,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3378,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3984,Z889,Z889⟩,(R Z1533 u96 96),(R Z2327 u125 125)⟩,⟨⟨Z368,Z3578,Z368,Z368⟩,⟨Z1048,Z4084,Z1048,Z1048⟩,Z1715,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z529,Z3762,Z529,Z529⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1940 70),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z700 7),Z3903,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1393 32),(R (R Z2142 u46 46) u58 58),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z163,Z3424,Z163,Z163⟩,⟨Z921,(R Z4006 u53 53),Z921,Z921⟩,(R u27 Z1552 27),(R u48 Z2384 48)⟩,⟨⟨(R u65 Z411 65),Z3620,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),Z4116,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1754,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z576,Z3792,Z576,Z576⟩,(R Z1292 u58 58),(R u7 Z1974 7),(R u120 Z2839 120)⟩,⟨⟨Z739,Z3925,Z739,Z739⟩,(R Z1451 u61 61),Z2181,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3489,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z975 u52 52),(R Z4027 u53 53),(R Z975 u52 52),(R Z975 u52 52)⟩,(R (R u32 Z1609 32) u64 64),Z2419⟩,⟨⟨Z448,Z3660,Z448,Z448⟩,⟨(R u7 Z1120 7),Z4137,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1803,Z2682⟩,⟨⟨Z616,Z3840,Z616,Z616⟩,(R Z1319 u122 122),(R u48 Z2013 48),(R u120 Z2891 120)⟩,⟨⟨(R u1 Z802 1),Z3944,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1478 u125 125),Z2214,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,(R Z3970 u53 53),Z863,Z863⟩,Z1506,Z2303⟩,⟨⟨(R u71 Z312 71),Z3548,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z4054,Z1003,Z1003⟩,(R u65 Z1684 65),(R u57 Z2497 57)⟩,⟨⟨(R u27 Z493 27),Z3721,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u32 Z1174 32),Z1895,(R u120 Z2780 120)⟩,⟨⟨(R u70 Z673 70),Z3881,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 (R u27 Z1381 27) 32),(R u121 Z2100 121),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z88,Z3385,Z88,Z88⟩,⟨Z896,(R Z3992 u100 100),Z896,Z896⟩,(R u32 Z1537 32),Z2362⟩,⟨⟨(R u1 Z377 1),Z3593,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1055 u69 69),Z4089,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1727,Z2586⟩,⟨⟨(R Z551 u44 44),Z3773,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1235 57),(R u70 Z1947 70),Z2804⟩,⟨⟨(R u7 Z706 7),Z3907,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1416,Z2150,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3432,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z4012,Z937,Z937⟩,(R (R Z1581 u91 91) u96 96),(R u48 Z2388 48)⟩,⟨⟨Z424,Z3633,Z424,Z424⟩,⟨(R u70 Z1093 70),Z4121,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1768,Z2630⟩,⟨⟨Z580,Z3816,Z580,Z580⟩,Z1296,(R u71 Z1988 71),Z2844⟩,⟨⟨(R u32 Z751 32),(R Z3929 u53 53),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1455,(R (R Z2191 u44 44) u59 59),Z3231⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3501,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z4032,Z979,Z979⟩,(R (R u32 Z1613 32) u64 64),Z2424⟩,⟨⟨Z454,Z3666,Z454,Z454⟩,⟨(R u7 Z1127 7),(R Z4148 u53 53),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1821 u44 44),(R u120 Z2691 120)⟩,⟨⟨Z625,Z3859,Z625,Z625⟩,(R u27 Z1330 27),(R u120 Z2040 120),(R u120 Z2897 120)⟩,⟨⟨(R u1 Z811 1),Z3948,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1482 32),(R Z2221 u123 123),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3976,Z873,Z873⟩,Z1516,Z2309⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3566,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,Z4060,Z1032,Z1032⟩,Z1696,Z2541⟩,⟨⟨Z507,Z3735,Z507,Z507⟩,(R u120 Z1196 120),(R u6 Z1909 6),Z2784⟩,⟨⟨(R u70 Z679 70),Z3885,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u27 Z1385 27),(R u121 Z2107 121),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3405,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z3996,Z902,Z902⟩,(R u32 (R u27 Z1541 27) 32),Z2374⟩,⟨⟨Z391,Z3602,Z391,Z391⟩,⟨(R u6 Z1063 6),(R Z4106 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1743 u100 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z562,Z3780,Z562,Z562⟩,(R u121 Z1260 121),Z1952,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u71 Z721 71),(R Z3915 u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1423 u91 91) u96 96),Z2161,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3437,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z950 u91 91),Z4016,(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1586 u91 91),Z2393⟩,⟨⟨Z433,Z3645,Z433,Z433⟩,⟨(R u70 Z1100 70),Z4126,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3823,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1301,(R u71 Z1997 71),Z2849⟩,⟨⟨Z766,Z3935,Z766,Z766⟩,Z1460,(R (R Z2195 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3510,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z987,Z4038,Z987,Z987⟩,(R u1 Z1649 1),(R Z2430 u112 112)⟩,⟨⟨Z463,Z3696,Z463,Z463⟩,⟨(R u71 Z1142 71),(R Z4153 u53 53),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,Z2736⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,(R u27 Z1343 27),(R u57 Z2070 57),(R u120 Z2903 120)⟩,⟨⟨(R u65 Z826 65),(R Z3956 u100 100),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1486,Z2259,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3961,Z845,Z845⟩,(R u32 Z1492 32),(R (R Z2275 u100 100) u112 112)⟩,⟨⟨(R u71 Z301 71),Z3519,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z995,Z4045,Z995,Z995⟩,(R u1 Z1659 1),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z474,Z3710,Z474,Z474⟩,⟨(R u71 Z1152 71),(R Z4160 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1881,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z647 6),Z3874,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2080 57),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3373,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3981,Z882,Z882⟩,(R Z1529 u96 96),(R Z2323 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3574,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,Z4080,Z1041,Z1041⟩,Z1705,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z526 u91 91),Z3758,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 Z1223 57),(R u6 Z1924 6),(R u120 Z2790 120)⟩,⟨⟨(R u7 Z694 7),Z3900,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1390,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3096⟩⟩,⟨⟨⟨Z141,Z3417,Z141,Z141⟩,⟨Z911,Z4003,Z911,Z911⟩,(R u27 Z1547 27),(R Z2381 u112 112)⟩,⟨⟨(R u65 Z405 65),Z3617,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),(R Z4112 u100 100),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1749,Z2610⟩,⟨⟨Z572,Z3787,Z572,Z572⟩,Z1277,(R u7 Z1968 7),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z730 71),Z3920,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1440,(R Z2168 u122 122),Z3200⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3446,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z4023,Z963,Z963⟩,(R u32 Z1599 32),Z2399⟩,⟨⟨Z443,Z3654,Z443,Z443⟩,⟨(R u7 Z1113 7),Z4133,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1796 u100 100),Z2677⟩,⟨⟨Z610,Z3835,Z610,Z610⟩,Z1312,(R u71 Z2004 71),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z795 1),Z3941,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1471,Z2203,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3967,Z856,Z856⟩,(R u32 Z1497 32),(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u71 Z309 71),Z3545,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,(R Z4051 u100 100),Z1000,Z1000⟩,(R u65 Z1675 65),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u27 Z484 27),Z3716,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1158,Z4167,Z1158,Z1158⟩,Z1889,Z2771⟩,⟨⟨(R u70 Z667 70),Z3878,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1378 27),(R u121 Z2093 121),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3380,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z3987,Z892,Z892⟩,Z1534,(R Z2328 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3579,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),(R Z4085 u53 53),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1716,Z2579⟩,⟨⟨Z532,Z3763,Z532,Z532⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1941 70),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z701 7),Z3904,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1394 32),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z164,Z3425,Z164,Z164⟩,⟨Z925,Z4009,Z925,Z925⟩,(R u27 Z1553 27),(R u48 Z2385 48)⟩,⟨⟨(R u65 Z412 65),Z3623,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1086 70),Z4117,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1757,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z577,Z3810,Z577,Z577⟩,(R Z1293 u58 58),(R u7 Z1976 7),(R u120 Z2840 120)⟩,⟨⟨(R u32 Z745 32),Z3926,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1452 u61 61),Z2183,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3491,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z976 u52 52),Z4029,(R Z976 u52 52),(R Z976 u52 52)⟩,(R (R u32 Z1610 32) u64 64),Z2420⟩,⟨⟨Z450,Z3661,Z450,Z450⟩,⟨(R u7 Z1122 7),Z4138,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1806,(R u120 Z2684 120)⟩,⟨⟨Z618,Z3841,Z618,Z618⟩,(R Z1320 u122 122),(R u48 Z2016 48),(R u120 Z2892 120)⟩,⟨⟨(R u1 Z804 1),Z3945,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1479 u125 125),(R Z2217 u123 123),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3973,Z866,Z866⟩,Z1512,Z2304⟩,⟨⟨(R u71 Z313 71),Z3550,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z4056,Z1004,Z1004⟩,(R Z1687 u113 113),(R u57 Z2502 57)⟩,⟨⟨Z496,Z3722,Z496,Z496⟩,(R Z1186 u56 56),(R Z1900 u69 69),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z674 70),Z3882,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 (R u27 Z1382 27) 32),(R u121 Z2102 121),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3386,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z3993,Z897,Z897⟩,(R u32 Z1538 32),Z2363⟩,⟨⟨(R u1 Z379 1),Z3595,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),(R Z4102 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1736,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z552 u44 44),Z3775,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1249 121),(R u70 Z1949 70),Z2806⟩,⟨⟨(R u71 Z714 71),Z3908,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,Z2154,Z3158⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3433,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z945 u91 91),Z4013,(R Z945 u91 91),(R Z945 u91 91)⟩,(R (R Z1582 u91 91) u96 96),(R u48 Z2389 48)⟩,⟨⟨Z425,Z3635,Z425,Z425⟩,⟨(R u70 Z1095 70),Z4122,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1769,Z2639⟩,⟨⟨Z590,Z3817,Z590,Z590⟩,Z1297,(R u71 Z1991 71),Z2845⟩,⟨⟨(R u48 Z752 48),(R Z3930 u53 53),(R u48 Z752 48),(R u48 Z752 48)⟩,Z1456,(R Z2192 u44 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3505,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z981,Z4034,Z981,Z981⟩,Z1640,Z2425⟩,⟨⟨Z457,Z3670,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4150,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1823 u44 44) u52 52),(R Z2697 u100 100)⟩,⟨⟨(R Z627 u69 69),Z3860,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1334 27),(R (R Z2059 u100 100) u112 112),(R u120 Z2899 120)⟩,⟨⟨Z814,Z3951,Z814,Z814⟩,(R u32 Z1483 32),(R Z2222 u123 123),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3352,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3977,Z875,Z875⟩,Z1517,Z2311⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3568,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z4061,Z1034,Z1034⟩,Z1698,Z2547⟩,⟨⟨Z513,Z3737,Z513,Z513⟩,(R u120 Z1202 120),(R u6 Z1912 6),Z2785⟩,⟨⟨Z682,Z3886,Z682,Z682⟩,(R u32 Z1386 32),(R u121 Z2109 121),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3410,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z903 27),Z3997,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u32 Z1543 32),(R Z2376 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3613,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),(R Z4107 u100 100),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1744,(R Z2593 u122 122)⟩,⟨⟨Z563,Z3782,Z563,Z563⟩,(R u121 Z1261 121),Z1958,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u71 Z723 71),(R Z3916 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1424 u91 91) u96 96),(R Z2164 u122 122),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3439,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z4018,Z951,Z951⟩,(R u32 Z1589 32),Z2394⟩,⟨⟨Z434,Z3647,Z434,Z434⟩,⟨(R u70 Z1102 70),(R Z4127 u53 53),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1786,(R Z2645 u123 123)⟩,⟨⟨(R Z602 u5 5),Z3824,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1303,(R u71 Z1999 71),Z2850⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3936,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1462,(R Z2196 u59 59),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3512,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z988,Z4039,Z988,Z988⟩,(R u1 Z1650 1),(R Z2431 u112 112)⟩,⟨⟨Z466,Z3699,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4155,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1857,Z2742⟩,⟨⟨(R u6 Z635 6),Z3864,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u27 Z1344 27) u59 59),(R u57 Z2072 57),(R u120 Z2904 120)⟩,⟨⟨(R u65 Z830 65),Z3957,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,Z2265,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3324,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3962,Z847,Z847⟩,(R u32 Z1493 32),Z2276⟩,⟨⟨(R u71 Z302 71),Z3521,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z997,Z4046,Z997,Z997⟩,Z1661,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u27 Z477 27),Z3712,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1153 71),(R Z4161 u53 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1883,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R u57 Z2081 57),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3375,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3982,Z884,Z884⟩,(R Z1530 u96 96),(R Z2325 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3575,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z4081,Z1043,Z1043⟩,Z1707,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z527,Z3759,Z527,Z527⟩,(R u57 Z1225 57),(R u70 Z1935 70),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z695 7),Z3901,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1391,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3097⟩⟩,⟨⟨⟨Z161,Z3418,Z161,Z161⟩,⟨(R u27 Z913 27),Z4004,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1549,Z2382⟩,⟨⟨(R u65 Z408 65),Z3618,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z4113,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1751,Z2613⟩,⟨⟨Z574,Z3789,Z574,Z574⟩,Z1286,(R u7 Z1971 7),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1449,(R Z2169 u122 122),Z3204⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3481,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z973 u52 52),Z4025,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u32 Z1601 32),Z2401⟩,⟨⟨Z446,Z3656,Z446,Z446⟩,⟨(R u7 Z1116 7),Z4134,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1797 u100 100),(R u120 Z2678 120)⟩,⟨⟨Z612,Z3837,Z612,Z612⟩,(R Z1317 u122 122),Z2005,(R u120 Z2889 120)⟩,⟨⟨(R u1 Z798 1),Z3942,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1476 u125 125),Z2207,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3331,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3968,Z858,Z858⟩,Z1499,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u71 Z310 71),Z3546,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z4052,Z1001,Z1001⟩,(R u65 Z1679 65),(R u57 Z2490 57)⟩,⟨⟨Z487,Z3718,Z487,Z487⟩,Z1163,Z1890,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u70 Z668 70),Z3879,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1379 27),(R u121 Z2096 121),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3382,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z3988,Z894,Z894⟩,(R u32 (R u27 Z1535 27) 32),Z2360⟩,⟨⟨(R u1 Z373 1),Z3589,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z4087,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,Z2580⟩,⟨⟨Z538,Z3764,Z538,Z538⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1944 70),Z2796⟩,⟨⟨(R u7 Z703 7),Z3905,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1395,Z2147,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3427,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z928,Z4010,Z928,Z928⟩,Z1575,(R u48 Z2386 48)⟩,⟨⟨Z417,Z3629,Z417,Z417⟩,⟨(R u70 Z1089 70),(R Z4118 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z578,Z3811,Z578,Z578⟩,(R Z1294 u58 58),(R u7 Z1977 7),(R u120 Z2841 120)⟩,⟨⟨(R u48 Z746 48),Z3927,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1453 u61 61),Z2185,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3498,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z977 u52 52),Z4030,(R Z977 u52 52),(R Z977 u52 52)⟩,(R (R u32 Z1611 32) u64 64),Z2421⟩,⟨⟨Z451,Z3663,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4139,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1812,(R u120 Z2686 120)⟩,⟨⟨Z619,Z3854,Z619,Z619⟩,(R Z1321 u122 122),(R u48 Z2022 48),(R u120 Z2894 120)⟩,⟨⟨(R u1 Z806 1),Z3946,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1480 u125 125),(R Z2219 u123 123),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3974,Z868,Z868⟩,Z1513,Z2306⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3563,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4057,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1693,(R u57 Z2503 57)⟩,⟨⟨Z501,Z3724,Z501,Z501⟩,Z1190,(R Z1901 u69 69),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z676 70),Z3883,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1383 27),(R u121 Z2104 121),Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3388,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3994,Z898,Z898⟩,(R u32 (R u27 Z1539 27) 32),Z2365⟩,⟨⟨(R u1 Z382 1),Z3596,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,(R Z4103 u100 100),Z1057,Z1057⟩,(R Z1741 u100 100),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z553 u44 44),Z3776,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1251 121),(R u70 Z1950 70),Z2823⟩,⟨⟨(R u71 Z717 71),Z3911,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,Z2156,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3434,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z948 u91 91),Z4014,(R Z948 u91 91),(R Z948 u91 91)⟩,(R (R Z1583 u91 91) u96 96),(R u48 Z2390 48)⟩,⟨⟨Z428,Z3641,Z428,Z428⟩,⟨(R u70 Z1097 70),Z4123,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1772,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z596,Z3818,Z596,Z596⟩,Z1298,(R u71 Z1993 71),Z2846⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3933,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1457,(R (R Z2193 u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3508,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z982,(R Z4036 u100 100),Z982,Z982⟩,(R u1 Z1644 1),Z2427⟩,⟨⟨Z459,Z3689,Z459,Z459⟩,⟨(R u7 Z1130 7),Z4151,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1824 u44 44) u52 52),Z2729⟩,⟨⟨(R Z628 u69 69),Z3861,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1336 27),Z2064,(R u120 Z2900 120)⟩,⟨⟨(R u65 Z821 65),Z3952,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1484 32),Z2252,(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3353,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3978,Z876,Z876⟩,Z1525,Z2313⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3569,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z4062,Z1035,Z1035⟩,Z1699,Z2551⟩,⟨⟨(R Z521 u91 91),Z3739,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1210 u96 96),(R u6 Z1915 6),Z2786⟩,⟨⟨Z686,Z3896,Z686,Z686⟩,(R u32 Z1387 32),Z2112,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3412,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3998,Z905,Z905⟩,(R u32 Z1544 32),(R Z2377 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3614,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),(R (R Z4108 u53 53) u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1745 u100 100),Z2594⟩,⟨⟨Z566,Z3783,Z566,Z566⟩,(R Z1263 u91 91),(R u7 Z1962 7),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z726 71),Z3917,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1426 u91 91) u96 96),Z2165,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3441,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,(R Z4020 u100 100),Z952,Z952⟩,(R u32 Z1590 32),Z2395⟩,⟨⟨Z437,Z3651,Z437,Z437⟩,⟨(R u70 Z1103 70),Z4129,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1789,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z604 u5 5),Z3825,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1306,(R u71 Z2000 71),Z2858⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3937,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1465,Z2197,Z3245⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3514,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z4041,Z990,Z990⟩,(R u1 Z1653 1),(R Z2432 u112 112)⟩,⟨⟨Z468,Z3703,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4156,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u27 Z1345 27) u59 59),(R u57 Z2074 57),(R u120 Z2906 120)⟩,⟨⟨(R u65 Z832 65),Z3958,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1488,(R (R Z2270 u100 100) u112 112),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3325,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3965,Z849,Z849⟩,(R u32 Z1494 32),(R (R Z2297 u46 46) u61 61)⟩,⟨⟨(R u71 Z303 71),Z3522,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z4047,Z998,Z998⟩,(R u65 Z1670 65),(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨(R u27 Z480 27),Z3713,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1155 71),Z4165,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1884,Z2753⟩,⟨⟨(R u70 Z661 70),Z3876,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 (R u27 Z1376 27) 32),(R u57 Z2083 57),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3376,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3983,Z886,Z886⟩,(R Z1531 u96 96),(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3577,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z4083,Z1045,Z1045⟩,Z1710,(R Z2566 u58 58)⟩,⟨⟨Z528,Z3760,Z528,Z528⟩,(R u57 Z1226 57),(R u70 Z1938 70),(R u120 Z2792 120)⟩,⟨⟨(R u7 Z697 7),Z3902,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1392 32),(R (R Z2141 u44 44) u58 58),Z3098⟩⟩,⟨⟨⟨Z162,Z3422,Z162,Z162⟩,⟨(R u27 Z916 27),(R Z4005 u53 53),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1550,(R u48 Z2383 48)⟩,⟨⟨(R u65 Z409 65),Z3619,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1076 6),Z4114,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1752,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z575,Z3791,Z575,Z575⟩,(R Z1291 u58 58),(R u7 Z1973 7),(R u120 Z2838 120)⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,(R Z1450 u61 61),Z2170,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3488,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z974 u52 52),Z4026,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u32 Z1608 32),Z2408⟩,⟨⟨Z447,Z3658,Z447,Z447⟩,⟨(R u7 Z1118 7),(R Z4135 u53 53),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1800,(R u120 Z2680 120)⟩,⟨⟨Z613,Z3839,Z613,Z613⟩,(R Z1318 u122 122),Z2011,(R u120 Z2890 120)⟩,⟨⟨(R u1 Z800 1),Z3943,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1477 u125 125),Z2209,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,(R Z3969 u53 53),Z860,Z860⟩,Z1500,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3547,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z4053,Z1002,Z1002⟩,(R u65 Z1681 65),(R u57 Z2496 57)⟩,⟨⟨(R u27 Z490 27),Z3719,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u32 Z1168 32),Z1892,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u70 Z670 70),Z3880,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 (R u27 Z1380 27) 32),(R u121 Z2098 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3384,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,(R Z3991 u100 100),Z895,Z895⟩,(R u32 Z1536 32),Z2361⟩,⟨⟨(R u1 Z376 1),Z3591,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1054 u69 69),Z4088,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1725,Z2583⟩,⟨⟨(R Z550 u44 44),Z3767,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1234 57),(R u70 Z1946 70),Z2797⟩,⟨⟨(R u7 Z704 7),Z3906,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1415,Z2148,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3428,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z931,Z4011,Z931,Z931⟩,Z1576,(R u48 Z2387 48)⟩,⟨⟨Z421,Z3632,Z421,Z421⟩,⟨(R u70 Z1091 70),Z4120,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,Z2626⟩,⟨⟨Z579,Z3813,Z579,Z579⟩,(R Z1295 u58 58),(R u7 Z1978 7),Z2843⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3928,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1454 u61 61),Z2188,Z3211⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3500,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z4031,Z978,Z978⟩,(R (R u32 Z1612 32) u64 64),Z2422⟩,⟨⟨Z453,Z3665,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4147,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1820 u44 44) u52 52),Z2688⟩,⟨⟨Z622,Z3858,Z622,Z622⟩,(R u27 Z1325 27),(R Z2034 u56 56),(R u120 Z2896 120)⟩,⟨⟨(R u1 Z808 1),Z3947,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1481,(R Z2220 u123 123),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z3975,Z872,Z872⟩,Z1514,Z2307⟩,⟨⟨Z315,Z3564,Z315,Z315⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4058 u53 53),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1695,(R Z2511 u53 53)⟩,⟨⟨Z504,Z3733,Z504,Z504⟩,(R u120 Z1193 120),Z1905,(R u120 Z2783 120)⟩,⟨⟨(R u70 Z677 70),Z3884,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u27 Z1384 27),(R u121 Z2106 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3390,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z900 27),Z3995,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u32 (R u27 Z1540 27) 32),Z2372⟩,⟨⟨(R u1 Z383 1),Z3598,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),(R Z4104 u100 100),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1742 u100 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z556,Z3778,Z556,Z556⟩,(R u121 Z1252 121),(R u70 Z1951 70),Z2824⟩,⟨⟨(R u71 Z720 71),Z3912,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1422 u91 91) u96 96),Z2158,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3436,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z949 u91 91),Z4015,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R Z1585 u91 91) u96 96),(R u48 Z2392 48)⟩,⟨⟨Z431,Z3642,Z431,Z431⟩,⟨(R u70 Z1099 70),Z4125,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1783,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z599,Z3821,Z599,Z599⟩,Z1300,(R u71 Z1994 71),Z2847⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3934,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1459,(R (R Z2194 u44 44) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3509,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z986,Z4037,Z986,Z986⟩,(R u1 Z1647 1),(R Z2429 u112 112)⟩,⟨⟨Z460,Z3690,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4152,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1825 u44 44) u52 52),Z2730⟩,⟨⟨(R Z631 u69 69),Z3862,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1339 27),(R u57 Z2067 57),(R u120 Z2902 120)⟩,⟨⟨(R u65 Z824 65),(R Z3955 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1485 32),Z2253,(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3355,Z35,Z35⟩,⟨Z878,Z3979,Z878,Z878⟩,Z1526,Z2317⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3570,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,(R Z4078 u100 100),Z1037,Z1037⟩,Z1701,Z2560⟩,⟨⟨(R Z524 u91 91),Z3754,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1216,(R u6 Z1918 6),Z2787⟩,⟨⟨(R u7 Z688 7),Z3897,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1388 32),Z2117,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3413,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z907 27),Z4001,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1545 27),(R Z2378 u112 112)⟩,⟨⟨(R u65 Z402 65),Z3615,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),(R Z4110 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,Z2606⟩,⟨⟨Z568,Z3784,Z568,Z568⟩,Z1269,(R u7 Z1965 7),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z727 71),Z3918,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,(R Z2166 u122 122),Z3198⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3443,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z954,Z4021,Z954,Z954⟩,(R u32 Z1593 32),Z2396⟩,⟨⟨Z440,Z3652,Z440,Z440⟩,⟨Z1105,Z4130,Z1105,Z1105⟩,(R Z1794 u100 100),(R u120 Z2674 120)⟩,⟨⟨Z607,Z3830,Z607,Z607⟩,Z1307,(R u71 Z2002 71),(R u120 Z2886 120)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3938,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1466,Z2198,Z3246⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3515,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z992,Z4042,Z992,Z992⟩,(R u1 Z1655 1),(R Z2433 u112 112)⟩,⟨⟨Z469,Z3707,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4157,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1876 u5 5) u53 53),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z641 6),Z3868,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u27 Z1346 27) u59 59),(R u57 Z2076 57),(R u120 Z2907 120)⟩,⟨⟨(R u65 Z835 65),Z3959,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1490,(R (R Z2271 u100 100) u112 112),Z3320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
