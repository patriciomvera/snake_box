import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (lf 286739) (lf 11879702699) (lf 50583239802900) (lf 17114718431)) (node (lf 117658348617879) (lf 66524279021593) (lf 6778806307) (lf 3277151)) (node (lf 12819095707) (lf 17114325151) (lf 68727060930667) (lf 139652204838996)) (node (lf 252227970163589156) (lf 13893214411) (lf 9372026984762097385646) (lf 252227970163589156))) (node (node (lf 385055) (lf 97318524526761) (lf 51682885550102) (lf 3227907)) (node (lf 7969822186296669536392) (lf 105016045559963) (lf 130307497435301) (lf 116558433779736)) (node (lf 3615787041520735256611) (lf 1153025970829459616) (lf 132507057873125) (lf 126459138850916)) (node (lf 8560118009301034107016) (lf 7315497029) (lf 9445818464107210014896) (lf 8560118009301034107016))) (node (node (lf 84672462880915) (lf 417827) (lf 14899970250) (lf 3326223)) (node (lf 1286173) (lf 11658617006051033448476) (lf 1071984270166769830) (lf 136350717116456)) (node (lf 99517145063587) (lf 6778691653) (lf 8855504637150434525356) (lf 138554572243056)) (node (lf 1053944579064430763) (lf 7449731147) (lf 2039929) (lf 1053944579064430763))) (node (node (lf 117108525703317) (lf 4228177943) (lf 139103053717661) (lf 3195179)) (node (lf 14832345237) (lf 139100905971885) (lf 61030211084331) (lf 1523770)) (node (lf 56627600613411) (lf 56630687883331) (lf 69826438291503) (lf 56627600613411)) (node (lf 11879686309) (lf 7583965263) (lf 141304224653533) (lf 11879686309)))) (node (node (node (lf 1597603) (lf 11745452199) (lf 119311307415701) (lf 141304359002353)) (node (lf 252215324504653832) (lf 101716973658265) (lf 7181459523) (lf 3244397)) (node (lf 14966841503) (lf 12819341497) (lf 59930565189709) (lf 128657222615126)) (node (lf 128104447402149) (lf 15772262603) (lf 62129789829168) (lf 128104447402149))) (node (node (lf 1695919) (lf 132503030849705) (lf 999917878962077846) (lf 3178761)) (node (lf 1270031589472165906) (lf 104466222637210) (lf 129757741613220) (lf 128653061865496)) (node (lf 93469629776035) (lf 5033730115) (lf 139104127639781) (lf 138553766936676)) (node (lf 10994736874783114616866) (lf 14832738507) (lf 9445818463007429755056) (lf 10994736874783114616866))) (node (node (lf 29139004497941) (lf 29140480991253) (lf 14899822746) (lf 3227927)) (node (lf 6241394717) (lf 12685107357) (lf 136905372803303) (lf 116560312827956)) (node (lf 125906229436579) (lf 125908377182403) (lf 62129856929895) (lf 139654889193596)) (node (lf 3020251173) (lf 14027448523) (lf 16712016089) (lf 3020251173))) (node (node (lf 954848893111279762) (lf 34088618868758) (lf 69825364418591) (lf 3211569)) (node (lf 6375612447) (lf 4228341807) (lf 486447590205374506) (lf 131953878499386)) (node (lf 6912598055) (lf 127008023044291) (lf 132507192090831) (lf 6912598055)) (node (lf 15906218149) (lf 16107839692) (lf 139104060407996) (lf 15906218149)))) (node (node (node (lf 145138219417609) (lf 16040452263) (lf 118761551593620) (lf 17249050873)) (node (lf 119309428007063) (lf 16711622809) (lf 55531981545509) (lf 3285391)) (node (lf 10805813401) (lf 12819243169) (lf 68727060930661) (lf 139652339056726)) (node (lf 128105521160357) (lf 15772246211) (lf 141303419363561) (lf 128105521160357))) (node (node (lf 1812111379) (lf 16174686381) (lf 136354006221012) (lf 3260685)) (node (lf 102814874558611) (lf 1548349) (lf 60480052543526) (lf 98967321215016)) (node (lf 55528894275619) (lf 13624713411) (lf 139104127639725) (lf 136354877866086)) (node (lf 129204227498147) (lf 15906513101) (lf 6577340466) (lf 129204227498147))) (node (node (lf 10182981046451145187346) (lf 270245118056103956) (lf 1567303803253391388) (lf 3277083)) (node (lf 10805813403) (lf 139100906021045) (lf 136904835899561) (lf 126455917625396)) (node (lf 125906229502117) (lf 125358554259650) (lf 62129856897071) (lf 125906229502117)) (node (lf 4094042157) (lf 13893198023) (lf 141303956185273) (lf 4094042157))) (node (node (lf 2080579607) (lf 3825639449) (lf 17114587351) (lf 3350935)) (node (lf 4228112407) (lf 69823216705567) (lf 131407411765419) (lf 117661971955796)) (node (lf 127005338427555) (lf 126458200178887) (lf 140203907735759) (lf 127005338427555)) (node (lf 4228259887) (lf 5839151171) (lf 8523726942) (lf 4228259887)))) (node (node (node (lf 1417373) (lf 62125695672361) (lf 47834326425623) (lf 3162371)) (node (lf 119309428007061) (lf 279256166205636634) (lf 59380406452260) (lf 3219847)) (node (lf 3422855203) (lf 17248526497) (lf 68726792429645) (lf 1966192)) (node (lf 6789194545579406164104) (lf 7315497035) (lf 141303419314385) (lf 6789194545579406164104))) (node (node (lf 5570256915) (lf 3959857203) (lf 14967087307) (lf 3211535)) (node (lf 10671579283) (lf 68723570860077) (lf 16040927463) (lf 1376296)) (node (lf 55528894341157) (lf 46734412128323) (lf 139104396091597) (lf 136355146301546)) (node (lf 129205167055019) (lf 8707854109071898132676) (lf 2089191) (lf 129205167055019))) (node (node (lf 99516339626131) (lf 101167217803412) (lf 14832803997) (lf 3227941)) (node (lf 10805813397) (lf 12685058205) (lf 1117020816129425576) (lf 138550545711156)) (node (lf 1026919682631049378) (lf 5839052867) (lf 61030076833871) (lf 1026919682631049378)) (node (lf 11879686315) (lf 16040714439) (lf 68726792364093) (lf 11879686315))) (node (node (lf 10256777031044749778962) (lf 8120639513) (lf 1144036915261587614) (lf 3277149)) (node (lf 10805829783) (lf 12819325103) (lf 129758144315562) (lf 128657088397396)) (node (lf 126455515504802) (lf 5369266184) (lf 140203773485263) (lf 126455515504802)) (node (lf 7449468971) (lf 51132995624981) (lf 17249067231) (lf 7449468971))))) (node (node (node (node (lf 141841429446674) (lf 11879702695) (lf 46734747664404) (lf 17114718399)) (node (lf 117658348609682) (lf 12416622761) (lf 7181492323) (lf 3318163)) (node (lf 14966579355) (lf 140200551866543) (lf 62129722712141) (lf 1753174)) (node (lf 252224121671548936) (lf 129206509478091) (lf 9372022478413690945710) (lf 252224121671548936))) (node (node (lf 148439304618014) (lf 11879702701) (lf 14967054551) (lf 3285391)) (node (lf 7969822190145161576584) (lf 103916399583387) (lf 129757943210180) (lf 1245208)) (node (lf 11208532131) (lf 1153025970829394080) (lf 139104396091627) (lf 128658162139236)) (node (lf 1400875) (lf 7315628109) (lf 8892402629997261095088) (lf 1400875))) (node (node (lf 1220629) (lf 417811) (lf 14899970202) (lf 3178773)) (node (lf 4093878299) (lf 11658900734477227884572) (lf 132506789404901) (lf 138549740404776)) (node (lf 125905424130211) (lf 55531042086981) (lf 9298240007368015970476) (lf 139654083887216)) (node (lf 1053944578930204834) (lf 6375989319) (lf 17249018089) (lf 1053944578930204834))) (node (node (lf 117110136316053) (lf 34088618967078) (lf 1135028616360984732) (lf 3244331)) (node (lf 14832607389) (lf 139100905971869) (lf 59930565173291) (lf 125356808634426)) (node (lf 56628003282983) (lf 56630687948871) (lf 110620845065368920025317422) (lf 56628003282983)) (node (lf 12685025453) (lf 7583965261) (lf 140754468831452) (lf 12685025453)))) (node (node (node (lf 13020446866) (lf 12819226795) (lf 121510330671253) (lf 17249067261)) (node (lf 252219172996694024) (lf 136901614280857) (lf 7181459491) (lf 3309933)) (node (lf 158331889238044) (lf 17248542909) (lf 59930565189677) (lf 131955757547606)) (node (lf 128104984289447) (lf 13893198019) (lf 62129789599792) (lf 128104984289447))) (node (node (lf 13825851550) (lf 16174686383) (lf 136903762043093) (lf 3178765)) (node (lf 87421711769747) (lf 855787295844155546) (lf 1892455) (lf 136349643374616)) (node (lf 1351717) (lf 5570601027) (lf 130307900350669) (lf 139653278580836)) (node (lf 102816082665643) (lf 15906480331) (lf 811091) (lf 102816082665643))) (node (node (lf 46732801155093) (lf 270246767524986916) (lf 1810525) (lf 3162395)) (node (lf 4093878293) (lf 16980091067) (lf 132506789404841) (lf 117659824472116)) (node (lf 99517413531813) (lf 125908377247941) (lf 69826572574827) (lf 99517413531813)) (node (lf 4094009387) (lf 14027448519) (lf 16712016057) (lf 4094009387))) (node (node (lf 954862087519248530) (lf 34088216215574) (lf 1576312102153994270) (lf 3309873)) (node (lf 2080595991) (lf 4228341791) (lf 495454789460115498) (lf 136351925076026)) (node (lf 10847144907794660253730) (lf 117661570228418) (lf 132507192090799) (lf 10847144907794660253730)) (node (lf 15906349229) (lf 5839167571) (lf 1153060608667254972) (lf 15906349229)))) (node (node (node (lf 1245321) (lf 16040583343) (lf 120960574849172) (lf 17249050865)) (node (lf 88520954912905) (lf 1116994424494424216) (lf 59380406698052) (lf 3309935)) (node (lf 88521290514584) (lf 17248542897) (lf 62129722662957) (lf 1867876)) (node (lf 128104447385737) (lf 1053955576194228418) (lf 132507192074417) (lf 128104447385737))) (node (node (lf 5570207763) (lf 16174686377) (lf 119311374647448) (lf 3293453)) (node (lf 10537361555) (lf 33539064504365) (lf 56631426072614) (lf 102265856147496)) (node (lf 29140078370853) (lf 13624729795) (lf 139104396091621) (lf 138553901154406)) (node (lf 129205167038635) (lf 14832738501) (lf 2089209) (lf 129205167038635))) (node (node (lf 86321931657363) (lf 103915996881045) (lf 1567320846287601692) (lf 3178785)) (node (lf 10537361557) (lf 139100906021037) (lf 136905372803241) (lf 128654940913716)) (node (lf 810742502202319010) (lf 1026937276964839618) (lf 69826572574799) (lf 810742502202319010)) (node (lf 4094009381) (lf 14966972619) (lf 136904835801273) (lf 4094009381))) (node (node (lf 5838675991) (lf 8120639541) (lf 14967038111) (lf 3162443)) (node (lf 6375596055) (lf 8523341871) (lf 130857723322570) (lf 1736788)) (node (lf 95668787273890) (lf 5436399685) (lf 140203907735727) (lf 95668787273890)) (node (lf 7449485359) (lf 5839151123) (lf 8523726910) (lf 7449485359)))) (node (node (node (lf 1679517) (lf 1369121227842879528) (lf 51682885648454) (lf 3187075)) (node (lf 6789122479188201341064) (lf 270248416591036442) (lf 130307766132933) (lf 92369177608216)) (node (lf 6644080675) (lf 17248493745) (lf 68726792429613) (lf 2031736)) (node (lf 8560118009301034123428) (lf 6241787981) (lf 141303419314353) (lf 8560118009301034123428))) (node (node (lf 10134659219) (lf 3557187619) (lf 14967087259) (lf 3244303)) (node (lf 12550660251) (lf 68723570860061) (lf 15638257863) (lf 125355600674856)) (node (lf 10773132750418941878306) (lf 55531042021443) (lf 139104396091565) (lf 138554169589866)) (node (lf 129205167022243) (lf 1695823) (lf 2089175) (lf 129205167022243))) (node (node (lf 117108525670547) (lf 103366241058964) (lf 16980353229) (lf 3309861)) (node (lf 12684894365) (lf 16980091061) (lf 1117024664621465768) (lf 139650057355316)) (node (lf 1026919682631073957) (lf 6912794691) (lf 69826438324303) (lf 1026919682631073957)) (node (lf 11611234469) (lf 16040845519) (lf 8389492828) (lf 11611234469))) (node (node (lf 87421443301523) (lf 31339638497305) (lf 6913040483) (lf 3342685)) (node (lf 12819112095) (lf 12819325087) (lf 130857655943338) (lf 131955623329876)) (node (lf 1384489) (lf 1663051) (lf 140203773485231) (lf 1384489)) (node (lf 4228243495) (lf 46734814781461) (lf 17249067199) (lf 4228243495))))) (node (node (node (node (lf 1335443) (lf 12819243183) (lf 50583239688212) (lf 17114587327)) (node (lf 1253401) (lf 12416622745) (lf 6913024067) (lf 3342687)) (node (lf 12819095703) (lf 140200551866527) (lf 62129722712109) (lf 125358687682646)) (node (lf 252227970163589128) (lf 13758980291) (lf 1974385) (lf 252227970163589128))) (node (node (lf 1433759) (lf 132503030849709) (lf 14564384967) (lf 3326211)) (node (lf 7969822190145161560200) (lf 105015911211163) (lf 129757943210148) (lf 125354526933016)) (node (lf 11476967587) (lf 1153025970560958624) (lf 132507057873101) (lf 131956697071716)) (node (lf 58827831861283) (lf 14027432139) (lf 9445818464107209818288) (lf 58827831861283))) (node (node (lf 29138736029715) (lf 1482805) (lf 122060556288154) (lf 3227925)) (node (lf 6241361947) (lf 12685107381) (lf 136904835916005) (lf 139649252048936)) (node (lf 99517413499043) (lf 117111747289283) (lf 9298240007367613317292) (lf 138555109113976)) (node (lf 1053944579064422562) (lf 7449731143) (lf 17249018073) (lf 1053944579064422562))) (node (node (lf 117110136348821) (lf 34088618967062) (lf 1826911) (lf 3309867)) (node (lf 1302559) (lf 9298010295745849426076) (lf 495455339820105802) (lf 126456320278586)) (node (lf 6912548903) (lf 118211393151171) (lf 132507192090855) (lf 6912548903)) (node (lf 15906250925) (lf 14027440332) (lf 140754468831420) (lf 15906250925)))) (node (node (node (lf 1122313) (lf 16040452267) (lf 120960776315076) (lf 17249067249)) (node (lf 252219172996677640) (lf 12416524441) (lf 1876069) (lf 3342701)) (node (lf 10805829789) (lf 12819308721) (lf 68726792478797) (lf 136353804124246)) (node (lf 128105521160359) (lf 129206509461699) (lf 62129655382064) (lf 128105521160359))) (node (node (lf 1204243) (lf 11879686313) (lf 119311441764505) (lf 3195149)) (node (lf 102815008792731) (lf 103366643761306) (lf 56631493189671) (lf 138548666662936)) (node (lf 24741763391523) (lf 6644342851) (lf 130307900350637) (lf 128658296356966)) (node (lf 129204361732267) (lf 14027432133) (lf 811059) (lf 129204361732267))) (node (node (lf 46732801187861) (lf 270246767524986900) (lf 68725718556749) (lf 3195163)) (node (lf 6241361941) (lf 103916399665325) (lf 136905372803301) (lf 1474612)) (node (lf 125905692598437) (lf 116561924366530) (lf 69826572574823) (lf 125905692598437)) (node (lf 7315234859) (lf 14966989007) (lf 16711884985) (lf 7315234859))) (node (node (lf 1237015) (lf 1515577) (lf 1576329145188204574) (lf 3277117)) (node (lf 4228112411) (lf 8523341883) (lf 131407546245323) (lf 138550948364346)) (node (lf 96218610196643) (lf 126457663250626) (lf 132507192058063) (lf 96218610196643)) (node (lf 8707709976289488486564) (lf 5704933443) (lf 2089087) (lf 8707709976289488486564)))) (node (node (node (lf 1376393) (lf 8781505959783715651750) (lf 1761367) (lf 17249018097)) (node (lf 101715631349909) (lf 1531963) (lf 59380406698020) (lf 3252619)) (node (lf 1335331) (lf 17248526521) (lf 68727060930637) (lf 1884262)) (node (lf 128105521225897) (lf 1679437) (lf 141303419347177) (lf 128105521225897))) (node (node (lf 1812127763) (lf 1080961229026328744) (lf 136354006220952) (lf 3326221)) (node (lf 12550643867) (lf 33539064504349) (lf 60480052314150) (lf 116559507521576)) (node (lf 55528357437477) (lf 111063963566275) (lf 132507057823949) (lf 139653412798566)) (node (lf 102816082649251) (lf 15906480325) (lf 2040039) (lf 102816082649251))) (node (node (lf 99516071190675) (lf 103366442524836) (lf 14832804045) (lf 3277089)) (node (lf 12684861595) (lf 139100906021021) (lf 1117024664621465828) (lf 131953475846196)) (node (lf 1026915284316102818) (lf 125358554316997) (lf 69826572574767) (lf 1026915284316102818)) (node (lf 7315234853) (lf 16040714443) (lf 1153058409375531192) (lf 7315234853))) (node (node (lf 5838659603) (lf 3825541145) (lf 17114587343) (lf 3195211)) (node (lf 6375858207) (lf 8523341855) (lf 130857723322538) (lf 125358553464916)) (node (lf 126455112851618) (lf 5369282628) (lf 131407411994831) (lf 126455112851618)) (node (lf 3154468903) (lf 12470386349580669698066) (lf 8523595838) (lf 3154468903)))) (node (node (node (lf 1679533) (lf 1369155862660497452) (lf 51682885648406) (lf 3195139)) (node (lf 7969714099905612644488) (lf 279255615845777434) (lf 130307766132901) (lf 98966247473176)) (node (lf 2886000675) (lf 855787295642878112) (lf 110016382146554406048989228) (lf 2064508)) (node (lf 8560118005452542083208) (lf 7315529805) (lf 132506789224625) (lf 8560118005452542083208))) (node (node (lf 10403094675) (lf 3557187603) (lf 14832722075) (lf 3260687)) (node (lf 12550627475) (lf 68723570810925) (lf 15638257831) (lf 128654135607336)) (node (lf 10773348923201055662114) (lf 5704884293) (lf 139104127590605) (lf 139653681234026)) (node (lf 837765199746654370) (lf 6376005711) (lf 1892567) (lf 837765199746654370))) (node (node (lf 117110136283283) (lf 846777897163456660) (lf 16980353181) (lf 3227943)) (node (lf 14832378013) (lf 16980091053) (lf 1117024664621449384) (lf 116560715481146)) (node (lf 1368103) (lf 6912860231) (lf 69826438324271) (lf 1368103)) (node (lf 12684992683) (lf 8781650092566125297862) (lf 8389492796) (lf 12684992683))) (node (node (lf 118207768879251) (lf 66524279119913) (lf 7181475939) (lf 3162463)) (node (lf 14966595743) (lf 17114325179) (lf 1941613) (lf 136353669906516)) (node (lf 26940786663433) (lf 1486230763086635074) (lf 9372026984762366017742) (lf 26940786663433)) (node (lf 7449468967) (lf 51132995510293) (lf 141304358887647) (lf 7449468967))))) (node (node (node (node (lf 1597587) (lf 16040468655) (lf 121510599237829) (lf 1153061708313116862)) (node (lf 252219172996694036) (lf 16711622837) (lf 6913024035) (lf 3178861)) (node (lf 14966579351) (lf 1144019321196232862) (lf 68726792478821) (lf 126458199326806)) (node (lf 252227970163572744) (lf 129206375243971) (lf 62129789829200) (lf 252227970163572744))) (node (node (lf 1695903) (lf 11879702697) (lf 14967038151) (lf 3350935)) (node (lf 1269787) (lf 104466222637226) (lf 127558718357668) (lf 126454038577176)) (node (lf 11476983971) (lf 1153024871049330848) (lf 132507057873069) (lf 136354743648356)) (node (lf 10994520702001000833058) (lf 13758980293) (lf 9445818464106941382832) (lf 10994520702001000833058))) (node (node (lf 46732801122323) (lf 33538661834773) (lf 14765605018) (lf 3277077)) (node (lf 4093911069) (lf 12685107373) (lf 128108608659625) (lf 102266661453876)) (node (lf 125905692565667) (lf 125907840311491) (lf 1957999) (lf 139654620758136)) (node (lf 1417261) (lf 7449862223) (lf 17249018041) (lf 1417261))) (node (node (lf 810733705035423890) (lf 30789681332246) (lf 69825364418639) (lf 3178801)) (node (lf 4228128799) (lf 1564735) (lf 495455339820105770) (lf 128655343566906)) (node (lf 6912532515) (lf 127007486173379) (lf 140203907735787) (lf 6912532515)) (node (lf 12684992677) (lf 16107839694) (lf 140754468700348) (lf 12684992677)))) (node (node (node (lf 2751668233) (lf 12819226791) (lf 120960776315028) (lf 141304224751857)) (node (lf 119307280507017) (lf 16711622825) (lf 59930162520101) (lf 3162479)) (node (lf 10805829785) (lf 17248542905) (lf 68726792478765) (lf 138552827412566)) (node (lf 128104984289445) (lf 15772278987) (lf 132507192107241) (lf 128104984289445))) (node (node (lf 1543675923) (lf 132503030833321) (lf 136903762026649) (lf 3244301)) (node (lf 10671595675) (lf 104466155389082) (lf 60480052543558) (lf 139648178307096)) (node (lf 29139809902627) (lf 13356277955) (lf 139104127639757) (lf 131956831289446)) (node (lf 102815948431523) (lf 14832771277) (lf 679987) (lf 102815948431523))) (node (node (lf 10182836931263069331474) (lf 252230719546621972) (lf 68725718556701) (lf 3244315)) (node (lf 6241624093) (lf 103916399665309) (lf 132506789388457) (lf 125356405981236)) (node (lf 125906229469349) (lf 125358017388738) (lf 62129856897103) (lf 125906229469349)) (node (lf 3288703013) (lf 16040730831) (lf 141303956185305) (lf 3288703013))) (node (node (lf 1677910035) (lf 3825639465) (lf 14967038159) (lf 3277119)) (node (lf 6375596059) (lf 69823216705583) (lf 130307900137643) (lf 139650460008506)) (node (lf 127004935774371) (lf 126458200121538) (lf 132507192058031) (lf 127004935774371)) (node (lf 1433647) (lf 5704933395) (lf 69826438225983) (lf 1433647)))) (node (node (node (lf 147339658756124) (lf 1450033) (lf 52232641470487) (lf 1157564759124410608)) (node (lf 119307817394325) (lf 279256166205636650) (lf 55531914428452) (lf 3187075)) (node (lf 2885984291) (lf 17248526513) (lf 68727060930605) (lf 1917034)) (node (lf 128104984289417) (lf 6241755211) (lf 132507057856689) (lf 128104984289417))) (node (node (lf 5570224147) (lf 434227) (lf 136354006204568) (lf 3162383)) (node (lf 102815008776339) (lf 68723570860085) (lf 495452590436827174) (lf 117659019165736)) (node (lf 55528894308389) (lf 1613893) (lf 132507057823917) (lf 131957099724906)) (node (lf 129204361715875) (lf 15906611405) (lf 2040023) (lf 129204361715875))) (node (node (lf 117108257235091) (lf 103366442524820) (lf 16980353237) (lf 3178789)) (node (lf 14832345243) (lf 12685058221) (lf 1080992019110461608) (lf 136351522422836)) (node (lf 1026919682362613922) (lf 1630279) (lf 69826438324327) (lf 1026919682362613922)) (node (lf 7315365933) (lf 14966972615) (lf 2072701) (lf 7315365933))) (node (node (lf 5838725143) (lf 8120639529) (lf 17114587295) (lf 3342675)) (node (lf 10805829787) (lf 11732696719070832476190) (lf 1071986469458493610) (lf 126458065109076)) (node (lf 126455515512999) (lf 4698177544) (lf 131407411994799) (lf 126455515512999)) (node (lf 4228243499) (lf 1744981) (lf 17249067247) (lf 4228243499)))) (node (node (node (lf 13691617436) (lf 1369155862660481064) (lf 47834259308566) (lf 3219847)) (node (lf 7969822190145161576596) (lf 105016045559979) (lf 128108474179749) (lf 102264782405656)) (node (lf 6644129827) (lf 1153025970829459632) (lf 110016824881924623630434348) (lf 2080894)) (node (lf 8560118009301034123400) (lf 6241755205) (lf 9445818464107210014928) (lf 8560118009301034123400))) (node (node (lf 10403111059) (lf 483379) (lf 14966939803) (lf 3293455)) (node (lf 837756402579759250) (lf 68723570810909) (lf 16040911047) (lf 131952670539816)) (node (lf 95119098552483) (lf 6778626117) (lf 139104127590573) (lf 136355548954736)) (node (lf 1053937981860438178) (lf 7449747535) (lf 139654621610198) (lf 1053937981860438178))) (node (node (lf 99516339658901) (lf 3422871575) (lf 139103053717709) (lf 3162411)) (node (lf 12684861589) (lf 16980091037) (lf 1925227) (lf 117660227125306)) (node (lf 2751782947) (lf 6912925767) (lf 69826438291535) (lf 2751782947)) (node (lf 15906218155) (lf 1712209) (lf 8389361724) (lf 15906218155))) (node (node (lf 86871620378770) (lf 66524279119897) (lf 6778806339) (lf 3211615)) (node (lf 10671579287) (lf 17114325167) (lf 62129722712165) (lf 138552693194836)) (node (lf 26940786647049) (lf 113813212455107) (lf 9372026984762366017710) (lf 26940786647049)) (node (lf 7449600047) (lf 50583239802948) (lf 141304358887615) (lf 7449600047))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23be39e85070e5523b639e87430e6a23ae2a484e491d3040c05f48e78e7a238439548e590de238e283849291c311f424948d791ae1cdc283872491bf0bb42fa48dd87b6160446dc02508f123662c8859509e51e2e3c5871691af1404288872291ab082401548d388220384206469188aa1a42468c23503ca076427a4683800a1a0a467c84f0bb614443674699803602fa20cc5b109661064133469789ea1a56254865f824a197a348c43908b2198400f468380ba19de12c825703ce055233ac3490ce30e4419a466189e6077c27d465f83b6054a00bc671002d000e338800280471a0c01146318d2218c2312c6910c49188634a86208cb31a5432c46498d2a1922322c6950c8918fe34c86748c7b1a6433046358d2e197a1fac67707e9008e31f80228c6318f401140178c6a005a317c62f002d189631880168007189400146218c42000a17bc54d05ed1fce30987f2919b15243ef44b7890612da465c6111131232614387d8911f0a0c4474869874e21a2463c38f09e523161ed83cd0b4d0f3e2d083cf0b51230e1c784408aeb0e3c2ba84f291830e3c1ee48bf84e21de245ec2f30be522ee0a681a09173053425248b781a20c8245ac52b09e60e9c25148b382060aa2458c5250a4e007a0e7c1d1039e092a457c75b0bc922b60d982a68c6f18dc01148ab86be221a454c1ff03fa098a024c049057e0932453c0cd0499188e3118022914b04941534633802e1a0c31948a38b56124a450c4fd0951227e28085dc913b03f4192489b846e01cc13882668c3b1874001462d8436005c316866891330b2c2f2406b807a034c0354897824e0a9a44ac1db054d19be0b3848709610bde2a78551004619bc17b48938aae17c2448c1bb054d223e0a787d8911b0b14190488b81ee03440894887910e12ba444c38d0669221e2d5841e8edb0abc15380d50ed91f3e29b87ce910b08fc17682989107006c00c85409103115c2f3887f888611040f580d50f0e007a210c35f084121f617a84690be921ee1b583cb07b2168a43cc20d037d21de230845f003d0ec61d883e490eb11ec3ff487382861292438c42b081d21be23d847d0e5921b606a844690d708e42d846378d2e18da434c33107251a3e34b868e90cf08e4125486586820dd2431c5070bb5218624185571039217e173832290bb151c27a485b85ce17ca42cc35f0f91215e26384a284c3098425a463b8c76008a42ac35f083d214e26184a2904b001c05e882490a3112c2ed484f856e177a426c4fd0bb5212e28885da9093160427948478a9a17c2422c237049520d61ab88349087017412d484189fa124a41fc04b049d024604c8091008120f61f5880490770ac42ef483987d6107241bc3eb07fd20d62a384ae9067152c2f8483188fa13fc24a482f80e61072416c2e70be920ae1f5840090530fac2d8482788fa1252412c3930891208e30485e4904318242f1481f8aae12ba40ec1650961206e1af84b29033155c2584817867e124a40ac3f10c31204e0b284b29023141c2ee480f8c1e178a406c23f0b61202e23e84ff0925187634c861c8ed31da4011480980e6099a275c23704c90e6627584e707320df23dac04b0f69201e23284428c5718ac00b461b85ce0a9a30cc61b0c3120161af841a9007012c12648018a02176a3ffc34109251a4e01185630c7e1a0c34946738d2e19ca3fec331074e0d4a3fdc6130f571fec3d185390f551fee2f385e508c21f0a3d1c2df0f451fe61d883ad09451fde1d9834c8feb0ecc1a947f18fda14f429f87f08fe71fb429d85390fe31dc400f87ef85be179a3f6c5e30bca0b743b847eb801e02323b8c45d0ee11fa61b283348fcf0f541e485a68fcb0b6c12b47e38a8e17c23f0c1e7003d19be31e86910cdd1f7e24187dd86be12ba3edc4570bd11e9e14187a68cfb1a5c33e47d9858a0952320c28304660c72313c0230c4e1902311c63d0c461a0423547d7856e0a623eac0bd08911f4e11b824e8fa30b442f447cf8a6a007a3e6c2db0bcd1f2e2af85f08f8714e43e147c988f612ba3e3c35f08f612ca3e2c20f00551f0e29d801e896f155c25b464b8d2e192a3e0c5f5078e17ca326c6990c991efe28887968f7b106c1e285f08f77154c2f847b984a612a23dbc34b003d1ed61f584028f6711bc3d8c38f08911ebe1a2840c8f5b14fc00f47ab88be178a3d4c4650be91e9e11983268f4b0e4422447a385ba007a3d0c54d0be519761ae84ae8c731a5432e461f8046187c31c479f8a52179230fc61f0c9a02a21bbc35f06ed1e7611c82b704951e6e11b826f049d1e661a084968f2f11ec24a478787521e1a3cac4a7094a0ed429b801e8f27129c25283b506991e4623e84ff09cd1e3e2b284fa8f1b11f428384e48f17152438a4789883a01cc35147878756178a3c2c07700ea1e023c1c6a300961b323c0c16702d21d3e3a780028eff04ac254477d85520424221477b817a110a3bcc07304c91dde0b282628eeb0edc27947738bee17923aec00302721d723b8c45b003d1dbe16a875a8edb13d427d81eb0ed70eac00f47698c721d9e00b862d8c3e18b23b2c5490961186630c80028ec70e4427c4761809a1d7e001875d802e186434b862a8eb714c4297801e8eb30e3c3abc47508811d5616282a88ea70bb42f9475187160cd23a7c0230c3a1a6431c474d8c72008a3a5c33109e5) (ReplayFast.packedGroup 6 0x27d61ed84f281cf039c07485f493e7090c1f785b093e30b4412d49ef86060a9a4f6c659027927ae0dc84fa8cf306e418182ae88a7189433c845281f303e404149d393a617d24e7c04b139d156e2ad863693d30bd413280f30be9242628c890913cf0e7c2ed4983857a260a4f2c2f500e20992450c33f07360dd2336c8a10bb50b0e16186250cd9278e176823f0ef10f0622685da86fb0964184825a86530f04194837c8583189433682c093c311dc22049df858a0a9a401c27f1005277606780cb1055276e14688fa93b30adc2ee49d785e622a42f949d5837213d24e9c7c10c45195e48e86570275274623f84810c31273e09b824e8ebf0d0c19d875e939b0f4c22349cb8272209a4e4c52d0a56007a4e3c165090a099c03a8620938b018c12b49c386c20d8c3a749c185c20b8c00f47e18bca178c25280e30fc126fe16982d510ee007c1da85e2937b02d422349bb8552077415741f583ea04740d349b9829e12924dbc39b08a126d62d6824a9367053c4d8c52d0a56095412c89af81be007a3aec1310eb926b615e851b0bb908ee240823b0b610dce23d854d06e612ba334c669043526ae3b389a686e7153423d85110b0e0dcc24949a9850a1f6203fc0ff00fd269e1e189a581ea1d324d1c26503f6099a3b2c4830ec926861a58852933f08c42d2499d822e07240d4411b823604f24cdc5110b0d2666197834e932f0ccc1e8836a932b0fac41749938be220cc2a6872c93230bbc4c7c5550be51eb629e87ac931b0d04405498b85620c824c4c35f083712bc2d5841a930f0aec2ef49858572260e28b85dc92bf257c366498183aa17724bfc2b90bb925f628785dc92f7247c3684161890e05842584979881a25de19883a7069d25d6221897387fa104a4b8c44b081d25be1af837492bf013438f4957891616c2244c4890b610d661ac8956928709340218412924710b420742b388ae103a026c943009a18544a1804d0c221c7438c82ed0be6152c38b8547056e177427e85110e2613d449182b2823f047c4af496d869a12a24abc3f10835254e10c85170b1125161f5841a922723a4223446b88d61102026c04d0e3519ee29084a2809b013435c867b0de6255c17882ef12a519ee1fb827d0cf51a0625482b58cbe13e2159c65f09490136026871d0d721c6c46f86810d46119435c827d0e3a08e414a82b3085a0ad2159c4650e3a115c22180a70d7209f411c870308d2119c15982ed0ea622a41328263053a1d3403a841702be18f430e89130b61140e1f185030b0d1a0623280850e3609f411c845708860ff4207843505da098c0b285bd0e2911ae081844687fb034c01e80668673059448042b588ae103420784430882010c069803d017e0cc41d3824d004e0ac41c981f98eb617a2077c2390569013638e871b11be250c35c827d0de608e402682b30672112c17685f30f8203bc15886130e32152c38b896b0e2604dc127804707f20ff42d88499090211fc1d1875e81df08e41268299052e011c07781f886731ae413e86f304720134159893b0c261c6417685f30f8215544a283390e9a18c43268681015211ac14e83eb023e16c24b5c5290bd10ad615a88a692d314a42544967852e068c27a404d84fa01324b2c2b90bba073414b496385e20bbc3a64917847e245a4a1c9430d9903ae1d283e4806b03ac01a80a892c303c4073808a88a3114431286788cf70adc11c884f0bba229c1d184510cf60acc00b490d921a01424afc4e3035125761c483e492b7194405449438e3e250c4acc2ed12af08e415b85dd052e17cc27e84e10346151c27a87168f7b119c3de4955878a106a4a9c27d04720adc42785dd0566219c026824d074604bc02383f90c5618bc31085b10c9618d424480a903520a6a19cc63706721d324a8c54b0be5253e36a854d0da125362f385e50a7e1dc24a5c1650da10ce631583390c392526240847f0c39250e38e89430e3d251e2ab871692870bb44a185f2928b03cc13249438fe622044a0c719127f152c38b493d824e06f20fec3eb0e2107ce0f981fd03010cb619685b092770fbc023840086730fb419c83fe9273029c22149378682126249ac7250a961c8a499c47d026e1252498c1b109e9013611c82b5009a09320c2c00f030924be01880a8925b1484493492b8a5a12a2494c00f06f1249e26184a4921704dc4184909826e126230fc7410a9a1cca0fcc1f90c3d21fe2f3887f0bc52206484845b08ba242a3c3c4570bce178c0f588810f0e14a429e801f01aa037c223841310db0f4c434478788ae179c2f181eb110221b406f801f0f0e111c01e88e890db07ac22b8413076a0d3c00f833110d924962a587529247131426689218e2a153438c42b384fa08e415943fb849e16ac1fd8496923f15343a9491d87da0fbc30c491b8aae1d4a3fcc7f907c90ace15981330495246614885d4922f0bb41324915890616c2489c489035124461a48334921f0bc41778768921b1914317445f9212118422f890b8eb61e8c2f249098bc6179c16f875a920f0d0c1ff490588f616c2481c27704e61ac2480c23f04c51db60dd876c91ff019416c825691fb09e413b869a830f0a04007818691f703f408948f98f9e007c1a584a891ef0834108812891eb22c427948f380520f4c27d866103790f5e1eb83d3066923c608380809033120c40c48e791ce)) (q (ReplayFast.packedGroup 6 0x1b4c09b86bc905b273415085e9163e0f4c51283371642239c232882c96870c3c18685a496831ce44fc873091cf239c3a44b3f90de17cc24b8b3d8e46155c3904b3b80522c72593c4970e5512660148499139a0a942da8b27093e2cd62688b1c964f12642da89cd054217a45938337163e119423783d3144a264e59287c91326239a3e4c7430e5e1cdc392870b166a1f2255ac7290e661b0c55a86d896731c541b98712966f1c0441e8734966b0d7c397486f90de1c8c2418720963b05dc09444998932127c58e89cd06960a9415080b50252007c25e81ed045a136a58ec499093e2c9c58e846f07a616fc22384bd054a04a258ec00908820e041a6449980122c7424c4b338e6e1afc39289330da912664e682a10bd20a9419b8a2509312cc625e81288933135426e816f025204ac5988b3311ae12643894b338e7620c43944b318e6e1c94597c47d092d2cb63a0873b10161ca2595c7050e16202c3844b278b662c9a594c7fd08812c9e590849f164e27341a582a5054202d42dc84db0252007c0c581ec964f11d4004834d074e1102592c7410e1e1ccc466873a964708dc3bb4b2188ea2c7e2208009163b0e041a74b1b83a2114258cc0b501be0ab258bc78104c52c56239802a962702ec0154aa5803e0e2447a40ff89ea149445882cf154900fe07f803f01052c4600d801d05c92c3e17482eb0e992c360a7828304b92c2e11984cb033d2c26170853b0bc92c1e4e68869088d2c1622b894d0bc614a43d680d501be2734223886908252bae00f8ae915d506760a0819c960710b45164b018296097257fc2b7113d104620888d300cd2bf61c884f286d30da40054afb840a169257cc6590c5d2bde1c88ab095eb03840344af38502003c0c14af183c208d2577c3cb06d52bb60a88a1f0951156e2ae855a95d7017c12b459b8b3616540f64ae985b20b5c00f4ae78886110405a8ae58712007a571c2d311592b8616d82550bca2b7e3e681e9076e150256ec61108bd2b6e0a082548a73179c2f1853913812b662b8802a836f06dc0154ad78f5a17a256ac2c9058e007a569c5e905ab0b54169801e95a3179c2f182d50f59284e3048a128d2717cc3e08692959f06bc1534acd8ad22b2e2b5802a9593075c1604ac787da0fbc3c04ac588b2115400f4a3588fa28d2561c47508ee00aa560c8770a852afe0a789b9094e0ed450f4abd902616b41334abb82ca1c5255cc05f050a095a55bc0d7149922ce08488b2956b11ec09b8496956711542234ab189f213cc10681bc955f180c27948af88b611744e088ae902f205c2f14aad8c2222024ffc28f0c2a27fa1c6c009071a06fa555c0af08852aa60a188f6949b03fc5264aa182122a82553c1d308a12a9605a82ac9547155c3694aa18202110a54fc16502ce04ea19fc3e3067e0dd254ec1f50c6a18aa52ac15d14a92a6e1808a9985fe00aa54bc3eb10192a56082804081d70f240754a9385da08fc1354a9192be1b1a0cec16f03392a3e0f382a68f93155c3e448e388fa238a546c23f0d8d0e4e1d4839295171b8c09b86b29513112422080d7017d2a1e00c8462949b00fc05f4a0f8daa283c3684a2b842200aa4e7c17b145509ee13d89ce809b091402648e589be23924e5c50b139515fe069801e8afb15f4014857e945717b44af404d8bda01321bfc37f1455268629a89a091e70f6c479481f8906207a08fc1cd023d24f6104893c87a30f445264a03824a280a03fc03f00fd2a1616585e69507119446f4a818906207253fc23f122929f6176890094f70594241881a94f321a42204a77897213d253ac04b04e20932539c271107d29c6144825894df018c21a4a6d829e29ae141825494d3074c0e8818082e7048c0b949198c2a2462533c12502a92996017805094c706ec27a4a61846e099a52fc2cb0bd129762b085f303f6295252dc2851389296623d8492917f08dc45f4a57800e019a451c8a307fd295623d84b094a7141c23e8811092a0ac4095825494a3048c0aa4a4f8b9210320acc1a1033e048c0ac4a4d86660db220ec5f501e21072525c44f0bbd2926226833d07fd291e3c084b2948b128c254819109b5290e2aa88bc9483189c342846c92ab145c2ee81d10b110f1e1e38954947f052412d4a3d80d2096a51dc3bd078e161a51cc391088128de05e82ac946b141c24a4a338a32176a518c40d0826015c21a4a2f817a111a044c281001e022201dc0a3014a00ec0414a2d80c6103a515c52b068e13cc1ec833494531bbc43086e6944f03843fb800700d128960dd84f8943f096412a80df143d288e12a82cf859a0b3c00f4a2184b2095425284a701be0ed450fc1eb003d28760dc857b09e9286e0dc82a7042613d24c7c1f1131d28662ed85df0a2a0aec3154a1785520abc07181dd003d28561db80e3003d284e2f385e305aa1f0a40bc75b05c6179a346c4130942096a28ec519102d005e00b868d0a3927364e68442920b08dc4824a1181be019a507c5490da5283638383390dbd282e07180d7055528261da834e940f035405f4a05838a07b2501c1db0379269606c8322908b09cc422475d877a269230dc0e104ad05ae30d85f2823b04740b5433b86860cec3ae4a018aca13020f9c41f078610720b1c16303e612c2043c073010d27fe26985d493fb15dc4ea49fb86420c742cd861693f3155c2f949f78882) (q (ReplayFast.packedGroup 6 0x213c36b4bf786da2abc1c78a9a97d709dc3bb4bc9800e0e445e44be38c221fc21b6cbe306da11941738b5e97c718141b64bb7964a2e965db8ba50bb50db61848be306d92ede42786d510021b4a5aec0e101c6096a1b6cb8f06122fcc5ae8bf7080e11641738bb7179a0db45f58bf8979b009c5e64bf996ee2ee25dbc4570816127c17384c706fa257c37386ed0dd22edc3774bf796ba0c245f9840b171e127c17384cf09860df44af86e70dca27e43774b5d97e62d742dd85b30b720c24562845708162e3c24f83b308960b9c19b84db05fe2f745fb800d164a2da45ad884f10021b9a5fbc22d164a177c15881ed038a049c0cc826d051a2da411b884f04ca1b7c039869e97bb2ba45864bdb8e721c3439888cd0e7d2d761848b8f17e62f6422b8ac50816116424f844b05ce133c26184cd0b762f6c5c5859d00520f2422480bf06fa00140e281ed05622d744818bdc92df25bc38a4bdd8bbe0ce25edcac505fe2f745ed4bf58b760dba5f9c7f706112fbe4af86dd169e0ffa5f2c12900152f0e30587f0971f0c245c78be5021210e45e18be117a21d2a19cc6ed0e660ce43614bcb87662f2a5f3cae904ad2e3e5f7846517ce0c245eb8457171d2fc65bc85db16592bee1098afa97df2f9c5f78bd9060d2f2e4bb8bcb069d2fbe184802910d22f2c5f04bed8c2a267a5f5cbe9085221a40828bcc97d310a4526844897cf18145f2c30917c22f8e003833117912f861848bdf87660d3a5eec60d0ae2267a5edc02b17b3009c080886908912f5e1848bd587660d525e6c029060d2f2e0038bc989321122550c6ff106e1c3a24cc0d7020202fa184c49906122f245e68b7517960d245508bd3105a002a5e9c77b00152f2e5d7810917920c245ba8bad17962f461ed802a979f0b3c12d4bcd97920c244bb8447054a13e25e5c4f7054a111a5e4caa106122dd41838aa1061218145ba8bc7918600aa5e2cbad069a00745584bc3842613ca5e0cb07177f02f4005430989320c2417382fd17662ef63bd8699088120b601583d3145d0c26416830897771bac39c87450e7e2bfc36b4bb98e7a1d0c39a88cd0e212ede2a5860297072ba442144e189c20a5a5b7cb6f17052ed639d873310c21b0a5c1c6ef0e7a1c0436d87350e2208e45bf4b6f97062dbc3654b83846e01343738b4f122a1b925b7c6c70da61b245c186d086130c245b78307005221a41738441176711945af4bb18bea0c2e377830b0e912d7e2fa871e96bb1ce439886c114f61c32047c08f033128a63728a290d65180e2f986ef06171cf43a18aff0db50c265b7830b093e1264173833705fe07145d8834b160e029c5c285b90c0616ec2d986050bf62eac0bc844110d20f2434c80b3003e267c26d822d03da0c240cc8b5f001a08dc5ae8b5a976318145d7c441175b0e9c198834c941b283435b4b538e321c5438b8b530d712eae574825a97531b7c02686ca974f01640204ba58dce14043744ba38e7a14043a14ba1969e1b7c417869e96df009c4348b6e973f2e6c5cec6cd009a1b825cdc95f0ddd0c2e24c82e706162c1c05e82a10bd21a6422082fd10e1264e232833708f2002c1ed83cd068a007c2da85c3133e264a438c46510e12e4e237802a971f0b9c438c33716911a66198800a861720b434c8aa1171e0c2c1838b9315420c1c014847910e22a84183802908f216f426a4a8b95161b1a5ccc6e70dc6202c3744aa395461b425cbc2730db50c2e5c7869915420c1c0148213041e08145cb840906152e5e5508b95081d21c64388b95970a2c1a5c9c02914f124ce141825706ef0ac446b436b865e0daa185c2e7066e2e2c2d28b430616095c49984cb11ce17cc59f812b03320034009842d0e2a155c1bb87089267257c37386e30dda1acc363850712652e4639d85570e652e3e3028b28971b0a2412b4b8b875a0f92594c97708811a6634c8a5f171e2e34173833717162ca25c6c7fd16de2e325c7c2f90d331a643fe8b6f060e1ff45c6c75700552e2e2328b489713281c2f44b8781aa293234cc0250ffa1a642234b85807a2d325c1c23f16ff0fac48a48d791ae1772477c72b0e021d2439a88ef10e91a661a88355000e1a620a2c14503d912665bf849915420be40154b7f89322a84015820b0f8a2dfc24f812896bf2c943ebcb5f0dd21f5c36a4b818e561cf4405874296f3235c5bc872896ff2dd40128009000a2c1c05f801b069d2df60da812896f70c0c182802a96f31cec27f874096ef24842f9469b8eee1a6a5bac213041613d25b9c6c50e8e1b6c13e86c50eee1cd25b8cb410e8d2dbe084810108892d3606980be8933009c24c8029169a0c1a5b6c4cd09a2257c5b5c6df0dca1b9c46686e896d32d7436a4b6792be1bb25b2c95f0dd52d8e388881b0e692d3624c8029004e001423a8759088227341c080bf0032035406881c116992d6611c87d6969b00241a7849f169a16e42d98b5909b52d86466870c96bf2d743eb86df0dca23343734b5d8da21b2c46686d296b71cbc1bb870a96b304a42fd818d03160c9a5abc48309612d5637c84830ded2d4e2a48a8095772aec35c4b37966e1c425a8c7a30bd12d3e36f83eb0db920b62f4830b0bc512660148499139a0a94416849f169b133c2618b1c96971cf43a488e50e552d262fa88e6968f21bc58f4b458e461c143908b2186be207a58fc49711ca) (ReplayFast.packedGroup 6 0x16e426d8759010602442218601182e002a048cb85017e103c06a80d1032e10d2047c4350122023c02048b7930a17742ef829b052e0e8c175862512b500b6588800d0eb22e2c052849f0ace305c27a802d088617e42d28231045606f2016c567182e30dc61c88f8801b0294588834b07ee127c0ab8b07170a103c5cc85b90b76136c21a808514e22a345dd8b69164a09cc146800d088217e40e0801f017e071c116802d063e0ac42ee85df049a0e8c48641c181aa22da006cb25066e136c24f815710d200a40e0801f017e071c1168005005a05e40e2819903da00341588b5b0bba177c1268515121b033448641c1893e035406881c103160c720cbc28d0136065c18e45fd8bfa0c8a5ccc157187a11d45c58b98987f08ac0154c3d888218346194c3b86be204a4d2c0df134930e65d8802a986f02cc0054c31975a30be106802a9623055c0528c310b72127c58841c190d200a400c80b3038204a434c4b11975a0d3426d8441088e303c23a85f9185e00ac5888227186b0c7c191828d111530ce4348b2308ea181a618cbad069a11041d68475173300ac2b985f911952e0657c813a927f100c06683fe86a701d44e143098e221c044ca86ae814b0c2426a835306121354052893f1652119418483370b722e0446f8b98985f0a0c12c4c2d817e06dc1ed8444982308341c48c1709ea06b4608420d89e6083427c4c2b9852153446f86e89853237c3724c13827e04a25fcc0250b02302a052c309014a0d4c26a4bdf8dd2213c36a4bb18af62cb60d684f48feb14444ec43538aea0d4c4bb834f15f613cc5598577020600aa1a9c5750fea0d4c3fe801d09f211ac0db8ab0814b0c246098bdf18460cdc1a88b2917f2119420480a511cd24ce0a58254814b2cb449980a51761309e4ec86cc984b095c0c8825a984716e426a4c13861213725fccb29160e2fe42074b2387aa21a2184cbdf06110516032805d15d2007c0a2800a86130c246098b23003600741d38afb088e23a40028ab098431bbc3a486db183f0adc14d4c1d881e303c1c78c171822306e0d6802a98330bb43bb4c17836e13d260ac1b109f1302e05780b91816007a609cc0d0611304600f805b80b6002a607c44117f2111a606c97709b215942794c0b9262002a604cb8504b5301e38788050e652a3611b8a8c97f3040c5c2430986122f863fd835086132bec1848b4188ca0cdc341c8e71692029407cc2ed0dd902961768b408143029434180f901412dc64738b7117af1bb43a2870f0d5a08fc17688fd0ef12dc65b88bb38e4e238c39c4b7191fa22145a0cb410dc5221611f82ed110a1d4c4f489650f820aec45487689683238c3734afb92ee0d3c1d9844093271bac1768b7092db04dc36c493f88ae1fd2465c22b0b4916765748a5b06db222c19143098b7225dc1a784d9075a0ecc3ab89e1088200ac2b98229054b17e42d242a18e521ccc3e3870e82af0c241d9836d054a16741988157069216cc15080191196118a2ffc5ff0a9a152c39645ff8e5e155c39b42a185ce007c05a8bb282af0db42ce8b3f054a0c242258bd708ae055c5bc85b50bb616dc592415786da0a942ce830917ae2b14205800909a60b1c1508157050e095a150c30917ae2b141b682a50b3a2cfc5a08331065e16cc2db845708b20024003899305411676152836d06120ecc1ef859d17c2127c262896d158a16cc34d459d86120ecc15283df17c216cc17384c50b6e2fe21efc4cd069d0a961b6830907660b9c49f8331065e2cfc5a083df093e16743b882d3129a2bec0158c0707d217fc18981ed054a2ece5d984488bff2c9c2ff83dc980f1fcc2cec93f07be0d241b68b3f16820cc418483b30b392bee105820503d916761738463016a11242328b2716bd0a8622482a5054207b42ce8afa97a3112406b846287bf0db449f8b3f0612112c19b83df17ae115c5f84b3f866213e45ba874b054a11240848bd090172cfc37a86fb10161be259fc83716552c9e181847500550f7e49f833106da0c245eb8ac5180624fc5eb8309158a0cc41b6833716820bf41ef84d9045e16fc56282c705f20b9c4378b9308920a940f6812b167e2c9a438c2730d9d0f7e1848bd708ae0cdc1b6893f06620cbc5628b4105fa002417384cb05f20b1c118802b0ada21c422483dd054a0f7c0f6812b02ae296c6038b2f0e25301e35e89290d51300e0d984f897e71c0441b871095f7166c0f68afb0b262f661ee802a927f0db418483b308960b9c5f98457158a300c49f8b2317c2131c34d8b7717b12c8e267834e927f0c245f9845718060db422582e716460be417d84db127e15d4015493f97b21c6449f85f297b31cf43a188010e9129de0d98a76968304245ec4b2386122fcc6018ac508160db41d982e717c2127c2618bcf058e08c40f681b316e62d0448185f315462c8c4fc871496471cb459186bc96e71b6c11b8b72980b01fc2144c0385fa0db2460c5b909b51a9e23a857911811a6e5ba81b309ea13e41c78580848f091c025869b0d4d3006082802a97ff1dc45c7c2d312990db6184836d16ea2ffc5c7489b92be1acc36386e50dbe1a7c0b2889a97ff00245e488f317fb04240154ba997521c425fbc43909e60f6c2c04b8f97ee2e3c24f830908960b9c3fb840b08ae0df45cf84c7099e2ff45ff8b770ddd2ffe427871c97fb2ddc36d4bfb8dd6)))) (q (q (ReplayFast.packedGroup 6 0x1fdc2078065145a055c00687d111f2167402e8afb11f625dc1a78ab3001613740a0816f0b7204a430b82a303291676032834b098616e4167801f0c2e0a9c15481d90b3923e600687f702ae28b4207806500ba23e461683a71566222c26c8c31058a190247ccc31093e0d2c47c82cf184130c626a834b185b0b3c00f8c21854e2ce60d7800a811301cc04447f78fee2ce2211c4230881307612d809904a92c863a487330e1e2c8439d4b3996720d4247bc02b16fa23dc10185a4983729743b44b7d96fa00aa59cc49f001a055c59c8a2f069a006c51ec2c5135228f25e2c56715492eee279820d0b012dbe512800a96730e9c3fe82cf093e0a9c1548bcf017a15fc0d7869891b700a446d400d801a2dbc0518977069e0ecc5dd47c991ce2c9459c87c8977717245d4cc0f081d10ae2e5842b03ce095a5b7c0a306a124362e185e2900717fc3a940a3801a134426284cd093e200c48680a3081610ac2db89e092f701344bd86d493c32e6c5d4895f0d661b94374835f02ca153425a442b8b960962051c90d0696003426884c5099a200c4f080a316de2ebc20740a3814610bc215889a8147103c2db80a294e3207435840a393ee29c4221801508f203f4083889b0522028a5d7cc0f170f2c1c434802717092dbe262842b16d92786486834b001a127c1438ae904a9212610689f71091243600684c5099a200c3fb89e10fee1344262890d175a127c1438c0f04b124362db8b6e900716cc00640a584b609541458068801b003405284570fed029648680a5100600343fb840b098e0ecc24f8b86921b16e4401c90d001a0ecc052849f1006133c3fb840b170f2eac5cf4b118e061c543ef8716921b055c00680a50fee16ec562840b0766112c24f8803099e0f342a38567121a20ec4c9c7330e1e1f7c39d490d84621834191831f175622140878292879b18344cf8607079a2e2a442c57315b1200e00680a50fee102c1d984db08962f7438e809f8bbe1b3415b86e0801b029400688850bd2243404f84c3098e2d4416d83a717362eec4c98b86813f003448680a5110a17a404f88030e8e1ce45d687f30e7e264e22084651065027e006890d014a22142f185e9013e200e1a587a2813f2eb41a6801b0fe60b6c18a8319013e17fc5e28440813f0ac437787010db62ee411c8803088e303c22086af149a108c04f490d921a22145a883a7097213ca486c0a5001a221448684cf13c20d2c5a8490d8fe6136a442c00d014a221448684c3099e1c7c48dc99314521c5448d86e716221af25b1c73d0e6a1b140b2848316c52c6e37e883d0e1927ee2f887170aae1c52486c90d110a0034052815716362ebc4fd8b9f098e0c2c60cc5ff17f317cc17686e093f7185c1a58ae917f206544fd8b0697f316f426d4baf975e1c7a5f2c5010b112c6e5fc8be516352e565748a6a9637127c1fb871f16360d2c5ca8baa96372d9c5c38b1b17752fe624f833717f22ebe5d78c1188ca22de46f88b70dcd2fe63a48701174607f418585dd08060ac4021825a97cb131c5658bb8978b11942f84bbb8dd2013436a4b1b8a02227c400854b0b12161c067839b16352e1e373804d0da52436442890c959717fc3a98b6a83fb07f43804989985617c2486c02710d211aa45bc8330dd1221600680a5093e221445b834b13ee262456584f5182e243422189f708f22b2c27a84231839262605288b70696003444284c3099e127c4c48c0b088629e623985be931300940bb846b0a8e13c453c844308ca11cc4c44a7981722f92486cc37183623e245bc885175a2f1427984f90ad211ac0db4885801a029424f8885121a15d445b834b14f216f425c8479182e110c61b801f170e00aa53cc0a5001a221448684c70aea055c45b834b0c2e12e40128c0b14f124360068885014a055c26d89e10696243430b81950b7e27ec2218423081e036400f88fb045a0a3418f49fb970a248c445419593f606541914b9980c2103a486c90d0b7d27de1c789f6970f06b45adc22303d92c4611f8277183129e6468832301fa110a4fac38f13e929c65fc8b84910b00340528885098e15d445b834b15d22e7a515c1e305c922de5d6846b1861221600680a5093e136c4f0834b110a119445b86eb11be1d1a45bc46515d20ac453c84f50346077400f80c1145630ac5cb8a8d0dde1d0c3a486db184222dc018824c945729c454685f114561bbc3a18749184200c445b4a7988ca151c53c4a718be22e5a515c5f1049a1b6a442cae905621104221838f014e2fe406a8b8500560b94207822703ba16fc27a842d1456004c0cc826d151a22145384a798be21c7a538c6ed0e9203e414c48858bba177c1d1871f110a1b824c4c5f10e6a262438849e1975a0d345e284f309f2083400d8005185a009c2c0495b88862e1c214490d804e2fe42398442801b02945e1800c91ab110c223847510d11ed614b85f781da02a20cbc6f30e061b343da86a283170a6c14c81f703510246057801e801b055c0068477014a02442dc8025093e278422183a701ee02e4605800b09e217dc0948b1d031a062c192409188ee009c53c408f88ee009c4f08443074e21a42b38c0a810700ac0598bb1003d00b62b38606801b0294588834b093e00343ac802d0b7216ec26d8083005615ec5d88c11044e13d400f840f11aa02cc047408382ae2c44006802d0b76) (q (ReplayFast.packedGroup 6 0xac3b18ac503b2077407e815711b20c8a047c08908760ecc0ab8a170019022604783310112110235dca970dfd0a962378b14811302242d9808f06620a940b8808908ca1b3a354c2c5050e1a861538201063d1a0e24f83470ba72b5435d801e854b023c19882a50112001c0ab84cd0c2a174c1aa801b122517f637388e50dc5174e5d485d3088e070447442a58112203c04484c9099a023c1988171054a16cc269800906aa00740aa8337119223bc2328ab510de17c458f8b3c854b023c1988447016a0d140448157003e185456a82310b960c7a044c08f06620224220422595d2089412d8255015e0a140344225940e30220e1c6bd15e61aa2044c08f0662001c04481c3088e11ac5c441c38112023c198815702e20894152833108d611d40158009000e111c47480190386034450388c10442089c2fe435190121a82152c22508ea2e2c047833108d6232c0154225866e023c044833102e208942328682844b001c198844708d6281c232849f06920d445e08c0f0b7a22dc38881fd06160974142882f0d5d0886113831d031a0852044c089059617a4044c08f066205c422380b508d6022423a847100562e2c1128c23011e0cc422380b502e20224238846b08ea00ac5c585b9044a119419b8221054a1c3c37f83eb180d0a9638988e5112108861128573068a136400f8221054908961a3801f044a16e444642258ae608941524089811e0cc40b880891459238630b8c3491ab11944b646bb83562d6a044c08f066205c423584471782022416282b10996130c35d40899782132c26180b50012001c0ab88d5054e022400e834502aa28f2044c337003e0d540ed81ab00562f3c237804300c6022246ac337112b1c4c470871691231be4396883d0e111e6e0d588f903d91aee19b88e311290d462618bc082e311ac4fb8c2e82b7089c0b6408f811e00340b8835102b611042218bbd181a21a415185b503ce00a459a8afa82b7023c486815a8d4b2d1439543ad8e5a1cf438485ff0fb9056e04785b302b505be40e86ba82b70034047835102e221b42238b490b6a0a8c2358465066e056c352849f098a134458e85b7005211e20adc171001a05bc0478351169221b422382a308d6133426984c907be00741d6815b1676185447b435182e2023c006816f02ae17a41a88bbd159e30321a8c5b308ca0d44367c5b50d97108c38f435190da11ac2328337099a134c2648351165e0a9c0da802b08de17242078043168e1e6c36786db0d962a8c42c479b91ce1e6c44986bc8f3717c459e81370f3505c60b8800d16960e9c56a4171801a055c0b888ad15cd05c604785b302ae0034448817111aa055c006808f098a2df442448d582ae0034448808f099a00340b8c977165d023e047800d02ae05c446a8157001a023c0b88bb3165e055c0068b7d02e12ece512843f0d5923565a583a7105b2d2c21f86ad055e06cc0dc801f01be002c46a882c97272eec5bec43f05512d2e22382a309f12356083804082e3023c0068ae70366055c15382c715cd023e5be808f17c205c20b6c16d04291f8e21083590f0905c60068c3110da11ac0b888d51766023c0ab83370fc60a9c0da802b08de239c5908b4511ca1c5a3f1cb7d1726023c46a800d186221b4223846b08ca05c45d98157066e0ac41518233169630f4237802b02da1f8c10a4c3d96962c842ee8c39968a141c38b4c31811e2bea5a3c733168e1c8246acbb3011e00340ab88d501762df45c989770eae00ac2b981b502da08a410a4b93811e05c426c48cb8ae618344654b7d811e05c426a408f82e2127c5d98b7d099e023c0068b93178311945dcc9fb0e3d023e006808f172611d42fc8b8b11ed2e4e2208c0d10d206bc59d4b7d801a2ecc0b881571782127c26d87d1181a1194436846b17262df423789fb17712e4e0b68b930b7d30362208443074e02d400f4bc1801a2ecc24f817102ae235405d8bc1088211d45be802b02da136a5e0c8d5016a0e9c3fb4bb3978200325a4c86d165d29de2658c0c82e305c4006815714ee12e43b64a77801a055c53b8b2f074e10fc598c2a9055e0774164801e965f28bc0054a7782e2003453b8ae682e300340b78bb31862132c4bb834f160e28bc00e815b001605c42f482a3166105c65d9800d18622bec4bb846b02de132c51785b900160d3c00e815b02e20eec2328395066e239c5a488e30da61cec44a82f505e60afc15e876891c71c4c470cb2f11c2141c47148958e721c8c36988950d7930c65d9800d066e16e457d846514be2de4473871710662384392417196fa05c40154bb3801a127c5d98b07069602f405a801f185b12f40058c21835e04a25d9c4c3175a11042dc8a2d88ca1c7c4b6c71710661c6247cc1890429238e4b686c2912b04dc422488d8e2e1c0c38c88cd0e291fde00f87d1858e2b3a356c1bb055d05be00681570fee05bc1d9840b158a06561678895179d05be0b785c902de00343fb8195145a055c2078afb00ca23ec2e185cb11191a9647384238bfe17c20cac49f0696172c511416f801a1fdc0b78409032a25dc21184350b3b0b1452d44dd8282002a0cac49f06962f3a0b7c00d0fa21fdc0ab8337081e28b402188f90b3a05bc2658c0d099616f4044c08917661d12044c1950d861c3c04486ac832b065447186a50d76022438241958e121aa404486bc82df) (ReplayFast.packedGroup 6 0x112c1bd8440901302f43bd89bb0552112456280e30752118a3f8c34d09b51fb600684a88ee70b1c44b8c20869b1dcc1a68a790d9e1a0c01547c9850a2baa3b9c34d0d9e1a0c267800d005602ec3e484a902a205242218449158a0e241c88a1708c6002c082c1050ee51f2634186cf005612a405d865f09f21f241c48ae70cbe1f2400f87d181c60ab23e4c1e705591dce07080408e970fac42a46cf8ad62752365c02b01760bec15446a5951e054a341c38f0ad213ca027c82b0bbe032c017804e8cef0af44be45d3881a29bc209459b82a212a21efc9bb15890f7631b866704390eb60e1871e869b1c7c26781c286630e2c00541c383861c52197c38b0055089600e8a8683871ae4430871682af0aa4156820b037d027635e81650385023e1438676801b028c2da80a30b720032044c02b01761122006c089013a115c1d983550112027422b80a302ae003404783310892001c2de83b308960cdc24f84c7044a2fba0abc089013a115c1d983550112027422b845d0146023c1d984c307d22eb41a68449065e1a0c05d802b09720f7204ec0a3011e02241d9815707be0eb400680070662112406b80bf003e03dc04e876314ee07740ec880e813b0ecc198844901ae293400380bf0b7a03dc053844b066e0d54203840b11ce2fc42658015013a1c4c5b88a3317ad0eb61ef8977075a02241ef8ac508960cdc2cd8c0317e1166e1d680a301120ecc1ef8157158a102c0ca833714ee132c44a43df8112055c1d68ac5069200343528089075a028c1a4800d158a127c0478449017a30b20d7c6f7106e1c1a051c1af01462f5404440a387be174405143cd81ae1122051c0a317860f7a051c0890766127c1e680a300120cc41ef8771000e11740478449017e009c01287f30f46136c5dd822d1409164e4e08c1c87bf0f340518331035e023c04483b317a10f361e680890ee2164c1ef81af011e0ecc0ab8bad069a0fa4197844901760b4c3b987f1054d164e1ef849f035e023c04483b30b261dc422e85d3175a0d341f48c03065e15f422483dd1625164e04483b302ae164c00f80b5142d164e0d7808907662a1a1efc49f035e023c04483b3175a0d34197844901ae02ec00f83cd05a625342cc85910fe2166a1e6c1af075b02241d98bad011e2f4218dc1650d690a861af84b4835f06bc2d981af011e022418d85b70542115c22c8337075a00340038331089202fc0138bbb0f910eb60d78089063616dc150845702ae0cdc36587c8863706bc04482a108ae2b1404783b30896055c1a483e9001a0c6c4dd843d017616dc59283ad03561b3a1d6c57d06de2f62150c1af011e02241d984cd07be001c4bb8ac508b2055c22482a1075a02fc01380251716160c5f643ad8c2a08c456a8323063e0a4444542a1835e13344bb808f089202241d983df158a055c3a58763041a15a42c981dd005603dc1d641af8fa213540d780890fa216ec22b8ac508b2023c22581570fda001c1988449054202fc07b879b09b208bc30683cd0646151c158886f0bbe1c3c3ee87328f37159c3a542a182ae023c0d7808907661f444cc87ed0662202456284d9045e16ec2248457089602ec015857303561e6c10a82b102ba0a82404c5710c0e16641ee41af835e13543e8c089158a055c1a4800d0fa22efc4dd431b8d4a300a0d7c089158a1164203808f0766055c18d81af13321fb4198844917d2136405d822f15aa30d415385990b221fc60d58bd8835f0224562808f0766055c24f8349001a1fc422480bd001606bc2fe47f1887a285a365cac503661b2a18dc08908ae0c6c562808f0896055c19b87ed0662112426c87f111ce2c8461c85da8fe308c43b188d903ba30d23f6c089158a0ecc0ab800d15aa0aa415380bd16710c6e04484570896055c1a4800d06361b2c59086cf90760a9a365cac509f21a9621e89ba8bfb08c456a81ec86370d2456283b3035e2efc50b408f811e16dc18d442b95aa0aaa18dc08f0b6602241d9831b08ae10ac1aa45d18c221fb218dc089076610ac1aa808f0b6a0c6a1d6c3230ba20c7218dc089158a10ac18d844b11ba17f44378b25075a218c35245fd811210e43a584f703660032215c31b011e022421c8465098a237427986ce8637023c2d985b70112023c26683b306aa115c562840b09a6132421d8157066e0c6c50b842b12be17f45b3431b8112023c26683b306aa2b141ef843902ae1d2c3b189f511b2164c0ee847901fa0c8a047c809011e11c446084650b7a1b2a0e2c32313b60c7a047c089105e2304404844b066e202c4608089105e20242258337011e16e40e288370e05071637d86f90de2233437b408f9012022447488db066e055c1d9808f001220bc47781c5093e1dc422587a30fe207b4116831b04aa2fba477c43b142d23a64178809011210ec23283b30896055c19b846301c6230447484710e3e0aa445b48e99542238e38c88010e2d230604483b3105e202423288e306aa130c5dc482f9012023c044844b066e0d2422b8bf11012022422b882f011e2304471c47515862e2c46548c186922d02417c08908760ecc0ab8a168543177c1504809811e022421c846508961d2c4fa820d0a8e0a94015847710120cdc2f88bf29013023c0448439041a27d4015847701fa1d8c0ab8ac508ae07740ec8809101f185c1914809811e022421c820d13ea))) (q (ReplayFast.packedGroup 6 0x1eb429e845d17ba034c608844285bf053c254410580ce01b4082419380ce01b40178897020a064c27e87ad0a7a14fc22e87a30bfe22dc3f4846505ce0b7c17a841301a620b217ac5ff1596110c22080d107a2162410b831d051a10dc60242df8ea61ba20c9c02f00ce01b4082889705ea178c2f4831905be0c5460885e90886225c5268193081a104c1fe842d1595064e44b806b159611041e8895b086e026c0c984a885eb203c3b841058bfe1d4c17a406d805e04143d6845d016a019c29488070845019e3f9802f805e01b43a480670dde225c34b830b0c3e1d1c36d8b9703050c2e3a487430e6a1cf45d1854909060c2c0a7828309ca0dec44f88010562112c607825c8f3b113c226862a8eff0e4442a8a390d57112406b89c880db01b4398802f0e7e153403387530dd5187e141861e8d2f00bc26d461f829e26cc254449d893a26c21f0c485095d0bd637286b315021b9a036c06d00ce00bc44b84db029e306425484fd05ea0f84399874101f21e821f0c14f125612a429584fd0bb6112c3a98c2b08ca23a45ee42f58dca1ba42a685870be617c452183e105ea0984311418393b21e7427e877e80db00bc036806703062a3417685f3129e187c0b0c2b713b213f40b0418380ce2a3401786e50dd215342f9818304c30d7c13088aa8c0715fc20941838dca00bc374854d0d8e09cc2f982e713d2290c2f8818309fa087651d8622830700bc26d8897148a12a4095818f108a0ac430b831e80db019c017806c824320b4562897280db200c2ff86ed0dca1ba437388cd0a02161c2f8860307c20bd41798622805f019c44b84cf0242148401786ef0d8a060c254815102922ac41c48391003e002c0598059008201b43a38735047e059413b826683071d2437784cf0a42225c36d8239056e12a43a386c50db609f4095824a805f048429084cf00ce225c01784a902a2052455883890722007c0c186c10dd6002c0598059008201b439885bf047e059403e86ab04ea099a0c1c897005e048429084a902a2019c0a484cf0b7e04ac55883910712007c0c1800b047e0bb40598059008201b403e88fd04c9069603287f083071b94359800b11c202cc02c8165008216fc03e8183001e1a7a017c0670242148401787450dae1bac11c82b705da058614b85f303462172017c067024214842678897005d022e079808a825b0adc11c829681d3121c4e3402f81d200bc37240e981d21d4a017ca8d12061acc36381650eee099c179802f01d3151c34b402f8be212c40b084b5134e121430e802f0efe093a045c0e90115048603384cf0b0a23b437787350e7a120c362874716c6105411f827702ca1ddc17582e9122a2d5c40982670ab20d6c01b8b0f004618ec30e866b0c920694090812d00f208740c248ed80ce133c48d48e98afe110a470c2770d65225e24d80a280cf041403389c90a5602d427e8ad511d2111c27782ac905f176c38e406780ce225c44784da8fd317fc2f94543858e077c1534067912e019c232854308461d222a1c2950fd220ba033c897020a019c2a183ab076e1102033c2c7020a077c51b81e50032225c26d849b09fa238403388e990a21c72033c413081a019c14680970c2e0c9a470c897020a13f437988e10e661d2439d86d90e8217fc11b85870be21e8448a83bd01ea2b1c3b248e1820a079444b84fd052a20bc26d82c710a217fc221885b11c120be41786da912f041424e84fd0a42133c29a87cf0b2a165c5e0889691cf2734015489795aa02d444b80b508862374173844b16e6176c5da48dd863e0c8c0888292912f2d74221482d958a110a1e5c35f100a12cc1f5831a866308dc5bf4123801a12a4091814902a20f2c08282c502ae02f405a8331003e002c1c283350b760dc2091c00d09520f2c2678105112e18340a9865f05fa048c15780bb118200ac23a882c918315cc1158214912f133c32f810503ce051c51b83310eaf2dec153433186621d5a1e5c1050c1a0f2a04ec09d0e5922562418812905b15c430343cb801a12a408283cb02a20524162815708760bf415386070ae606fa1e5c4cf020a197c1e5882d01c6007c17e83af055e232c21d80bb15b2181a416c2fd054d0f2e267865f020a07840f38147044a28dc4168303060a002c0158571071616941e58910905b197c153469b899e164432f84f4869b2ffc2f14105820a0034254834d029a1dc452f434d89b61fcc08241898e2a27e438b410583120d3408289f50d362dd45fe469b93ea2eec1c88439071220b45c94105801a0d340c484a910aa04145b7889507120e3c0dd814709ea2b9c00f858116ea282a082c0bd10121dec224869b16ea0e241c7801f020a00aa44ac00d001621561c8833509e60f645dd4189869a06243a48295105e1b6c00684a9029e1b1439e87350e8615242418ba31002227c47684e712a612c41cbc0cf072e2a72417c73d0e6a1d0c2a484831746200444f898311da139c06783970c6619940fa87648fe32b142094189869a17fc3f4885b03111fa623284228afb110c22080b5070a007a0c4c7f1069a15f4006882f0fda050c0c7818910aa0abc1538215017a02d405d82b1003e002c44a87e890ab215422184490752285a44ac3850882112c2ef4855837e0a8c10088e0905f1fc4006880f829a12a23f4c7330e761d04015800b119a0e2c3f4870e9017) (q (ReplayFast.packedGroup 6 0x82e10582a8854706ac15341ed87f616c20ccc28302960662008c7f30021045642c870281ef03dc01540a3946e002a008c011022a27ea036c51b092a074c2ee4011805e1c4c051801109be045403681ed0e2a17d423d87490ba60a8a036c0a3022a004448d81ed185217d417385f10a8e137c23d874900da0a8e07c87cb0dc20c64366406d9606104c0328c0f11620e240368ae911f619020f6c7150bea1f2c07c8ac5038e112c40588e90bbd028e00881151236028c399847b0e9207b42f885f50a8e0b9c3b6800b017a11cc4dd8ac5054507b61c881ed016a116422340a380220454017891b0be217d42a382e711ee028c1dc82a384660a8c2068435051a2b5418e809708250ee62f885470bea0b9c47b876d08e6002c1c88a3913d60a92151c52507122acc1dc84f70546166461a40a3814625dc4de88b083ff2b54407401189be0454017891b02f6161431f81ff0022244426f81ff08f60f1437f897d0dda1b643cc81d507dd0f1626f87cb078a1b74364831984720adc405884f063217d44b1890f0c7a033406282510262062a1e2c47b0f960d043cc880b0ffe17d428d865711561b1a0ffc7210dee1ccc36889ad0f1a17c42fa81ff0a3e18ac3478563078a0efc432451f8a3a16ac524401180221ca437a85f10bea151c173876d107a1c14239800b0722198427984fb03720a944c3401189be05ec2c2847b0d121bfc4be86d906821e6409c813100220e8c28f86870d16247431446898de6202c23d83410f321ffc0ea86cd0caf1e34098862b123a16c4124c249080518fe38e802f0e261c5431f81150f961bcc2fa880b08f61ffc28d88b68c7f246c0e481150be217d42a382e710aa006c552450b858a29aa1ccc465061507d61a088e48393149c4ad4145929a112208ac02f022a21bc0a28721167a1c8c3948819103e27e40fd83c3134e0d6c31e863f07320bb40fa850f039617720a2c115005e21bc0a287330e762e4440c881f13f207ec1e189a706b618f431f839905da07d428581c90929051608a81448c070b3449943198a3625fa0a2c71506321c5a08ac02f0e260454458852709fa11940178145158a20b422080d3084725dc209422f93b21b820a2c71510ea1bca08ac115005e1c4a08ac145001a119411781150e390fbe11c8131002216c448e83a30d0e147a117cac5105a11041c48602822b1f440a2851908ca246c0bd822f013e112c3708657022905864d6862a822b1c543798115047226b42118160845f05143e8846512360fbc1178657888611040598ae4845f091428c817b022904ee341822f0055045638a86f3001611ec4058341022a1ffc3cc851b0276195c32d8629927e18ca1f7c91b0fa2051428c846508960fbc2ef82b10c520e2400f819181c206445ae4629889200f461241918322095a28cc00915ed0fbe3e8844b0bbe09142ed83ef057614640eb86f300160d043158115123a0ffa1f7c5190dba0d0420280cb159108be2b58c16828b051438e41ed87220cd441a88f4828b11943e88629001a246c1f78443028a07b401e841283db110c51c822f0032007400680bf0016302c08080f703da1644192828d1422104a0a2c441147208bc00e806d09e2051420943ef88ca1f44314891b0896027c225814b1076210c225822f10760fbc1c88bc911b230d422446298fa211941128a390c52002c22180b9159a2cb45e346299262151c5fc43ef9076002c0f6c13f036207b2008c7330dfe1b6423d83410f320ffc09883ef07da188448e88a30d1218a4202851f009600423e8c465005e1f4427e85271226261c4be8728930f13f42ed844b15cd25f639988750dfd1f4601787d10e2525ce1c48a248fa311944d9891b0fa2244c0d989730e66261c2258443088202ec1c7897c930f00742ef82b10bfa28dc09f800a92e7119448981b3130e119448981b31366002c1638a368fa3246c232897315ce11944d987d1037606e44ea87d508c5275607080b508920e3c00589c790122a5401547d18fa2271c23147d1816a1f424e3c38909f126ce1c889b18d061b3c04447d587121f5400549998c36007a4b9c22f0e2a06cc00e847b12e5261e4988c130a8e29524bec6cf005525ce56a89730de50046008839d06f125ce0f6896d82561e624adc2cd045e06cc0a581ec92a700ac05d89bb105911ce05e88090f660abc23981b9005525365128bbe923700bc26c4913958a2b9a488c8df0dc524360d2801e91f3237c37048f788962b142ef81b305620a9a036c443147201b42098c0b169923be4af86e291db27042f448e98dc20aec48748e1807a096a45bc6e11157243c42ec44f130d2156167880f85520a9c05a880e90830e8c249480f8366007a405c51913ce2962211c47b068629742f780f5095e0f0c2118622900f1dc457348038ac222f2400c38907711fc61d085da8f1b0afc5254749866e2104051469783b6299a211c4690e9a1d9c1e8c44f13ba177a1a1c3430a32124a18cca3511ca218c408881f14ba27e40e9839f019e26aa185c86310161e3217ac9d916d1064e00e8aec805f00bc38f406d80ba104a033c19305e900be44b802f00ce14a4254806d0616050c0a68ab10ee20e245a8430b912e00bc0338529095201b45cf82db05eb054416fc77112d5064e0f3852902922704082c3891561019e033806d005e225c0c9810505be) (ReplayFast.packedGroup 6 0x28744d984f50d060b960dd802b05af0c14404800a85a718241a6404f812a0044027847508ee0b4c29986091042208c3b8845b03c60b92169c011009e0254238847708ea11942678897038a0b5c0c888910e060b4c38a41918ace14840c885eb09ea305c4cf88cb03790b5e238824709d211c423b847505ae174c0d28ac508aa1f3c11882e587ca22142d242d79532027c2258413081a10d404c809700c20c94190823105c9091e23885670a4213d4348824685a7120c1e542478ba61a52027c095112e004402785331042208c3b881e70951013e008804f038a181c2b385470b762c420e2c60d002102760a88ac50ba5013e04a84cf112e00442dd818d009e1ccc376873b0d861c3c24181c4809f0b4c00883390b760b9c04a84cf112e10c404e818d06020bfc027844308822e14197837d02a2052400580b300560e0400f404f848a112c11285df0562013c13688fd04ae2bac5c281af87521122027c5db0bbe075c12382d70dee06bc37289dd074208fc13287790c5e191402742d78bb6177c0eb82d70a1a120c18d89dd105208fc160431b8dba0c6c48042d785ae1af42d68776848f283413b86b6813b16ec267889705ce027454689030dc20ca4131894b0d6102760c682e7002a112c11285db0bbe13f418082ff151a240c506802b0ae212a40958153000a126422483c90b4a2d0c188803b013a0d44414882b0906091c36843518dee0c6c1a8418d8ace14840c642d3802216ec04a84cf112e0b4c22c8ac50f9e10ec26c84e98e661cec3618a7b0e1d136604a88970f9e166c225809e8877159c0c644199812110a194c93916b10b4e221841302022e120c6cb7501b313d450184a8812b004404a82d3002202540c680d915860c0c39887270e8a0fec39c847b06510fee36788b1016a19e20c6c0d9012a1c9c39880110c1a0bf42dd818d0e190f361c78323079a1d62185c38f136102563f980d90dd61cc4393847b002216ec3868095047e20a437e409581b2004439887270e8a18342dd870d0616063456183fb0e720364393850700222b0c398847b0e9220442ed82b1089602521fdc0110c1a15cc1158691102e22c45d88bc4831b11ec0c6430b81b21d14393801106020bfc015860d15861a2c191873906162f2c594432391621a0a12fc1010cad0636303814b8a8e1f7206cc01101b221bc2dd814b031a097a16bc6f90e122a5c373418d8fe600440c682fd01b221bc38b83290e3906363f9814b002216ec06c886f0e2e1c0c0c686bb0dd9063640886e1056e06320a5c14b0e25071613b8165047e10620a5c14b09b10256008860d05fe08ac40b831f064623ec04a841282970b5c008860d0f5616ec06c886f04661d240a581c505fa0fec399870f0fbe0d7c2a385590966181c23287e287f7218c408844b05620c7c206828d0869052e2e9814b08960574431873310361c3a0e2c0d9002218343d585bb05ae21bc0e287330dda1b6438787df06be08e42a38559096616c41f883df08ca1e1421043df8c0e0b9c1fd41c58022183406c886f0e9208cc16b88631022112c158830b08ea11dc01582ff102e0712185c86308960c2c2a3863f0cad0b5e06c8716829708cc14185d3158a0b5c0a581990f4e0974049801284870904121807713850b4e50987710a760b4c411432990c623944088507146a0e7c15880cf03a60a9c31581a30ce6139c19484e8867710ec1ef418d831a1c0c38e88e5102228d428e8341019e074c37b862f06be196454f84b284bf1c8437a870506be0fac3a584b304be16c20c6c8630dfe0d0455040d98022159c06c86890b2a165c29188b1002218fc06085bb09fa1dbc23284750fa200ac17f8817031a0ac42ee87330e521bfc36c870f107201d419d418d863e0c8c46e80d1031a111c2778214902f00442dd89a5081e10d426c8111051a0c923e8c0dd01c62a64191476f8c7e181c17f876f0eb200aa3b7c0d708920e3c015468b88b21a2a347c3030eda002a345c443015e2ca432b468980220644008860d0ace13642f582330b49195e32b84428d0f21143634657970a104a2f5c5eb08ea0f920c8c01b032117ae2b38607155e1a0c4ae4171872205c219cc5fb0021036600880d9067222c42dd845900ca0694207897709b2111c06a862908690ce600880d90ace003426c81a50c1a18fc5e28283034a052c16b87a704ba018c08941a5803206920c8c01d17890366008819109fa16542cb88b10a4e149416c833905061e9c06c82568673195c2b3863f0bd60ce43438a5114ce13ec1c7802b05fe2302343cbab01a62694302844286730b6422580dd064e0c8c13682e70bb60ce232bc2fd10a918a602f8b8c832300442b381910c1a136411985a50c52006c3ac83e48c7f0c0423b86068c532f142b3893102961a0c27a84f3176207741c8800b11c200ac23b8442832300440c885eb8c120dca0c8c01109b217ac071819080fb01f400545eb844a2f122cccc0f08250cee23d833a8ac71d6c22e876f0bcd0cee3cb833b0925146e1f5886a84131dc42f0822d063d049e104812702f113ae2d7840087f71e141fd447385060b6c499877086e722bc40b402f86e61c62008c011005e13521fdc27309d50fbe0dd812881b7036406d8256878b184c2f5832702221f0a1dcc2790d5d0c6629289728023004438f413b827600ac00581b9146d))))) (q (q (q (ReplayFast.packedGroup 6 0x2882035c03b00d6035414385b3017e03443e784630766128a06ac6e10e2a0354109c5b30e3e247c38c40d580d600ec1698715151a03545a789150dcd035601d806b0b66185406a8291042608cc4af4213811e11042218bad0fce128c3fc87cf0b4e0704109858281ab257c30a8233051e023c22084430fce222c4348327094603543e742d385a60ad629084a3094a2eb415a42d38a42128c2528bad029a050c55841f582921e4a0c8cbad0203083450184f880d716cc035402f8e3a1c4c38a802f0e3d01ae38a871d00d610c438f406b80d602fc2db87130de61b8438a86cd0e0611ec28d40d389fa167a05fc61500760a1c2db85d50886110421980a515d20e241d583a50702167c2d482070b0501a601e80d300d1029612b8097170a0404190406b8c2a112c0358287051e0a4413d406b807601ac119808f811e0b4c231408f876e0292035c5b700d6023c0fa8472811f00ec03580d108c60edc1d483af0892167c2d482070b06009c5c280bf000a023a035c03b00d608cc147819105a7038c06e8326832322c423180a5875e16a2035c5b7014a00ec00a806b0522226a035c2250baa10cc169846306462a941d4856b0892064407b806b01350b4e08880e301c20c84193809b179a08ac60040a580760a1c05285d481a30b6430d40a58b6e0a1c112844b08662bac00d852507522ac427c800514ce029415880d10bbe1cca068c3fb0e2500ee068803b05a61e1c22b85cf081e110c20680d3001a1d6c5d742d381a216cc169444588b61dc44e081e90bc90b4e01d80d117c603442db82d281f70c9c5e680fb0f890b4e169803b01a211142698715151a10ec26b871288771cbc37d872508f610ea26bc5850c222204059811488e7257c372443b90521c2a13dc8ef12be2a4436e86b30d3e0d0413d85af07fd0b4e01d80d105a6184423987cc85a7034401d82d309ad0f2e1698611050e2b82169c60f16121dc429c403b81a216cc01d86e50e6a0bb41e58b7680770b4c06885b701a210ec268803b0796278224ec61d0cd1064e107817881b30edc2a240b38bfe152439e403b81a216cc01d83cb18321c7a01dc0d10b6e10ec1e580d109a2005444b85cb0b921dfc0c9849d09520524558838f0712036400f80250016036c02c80b30076020402040d98b02036221dc71d0876034424cc5b30e3d11161e584d688770f2c218c02f0e250f2e1e587148143018c145842f01410f9e1438ae912da09521e5c0d107960f9c26983fb88f61ae461d870287cf16dc06843cb81a2133438941f587961c3c38486f103ea1c121e5c41510de2d8c3ee855706be204c35e43a18e22155c38442e5967a1caa169c5b301a1056e22b887e81a3013c068815b0e7e1ce41728b610e6106462208ab70891056e0c880111786013c26d8011079611041c484430eb228e40c8889702b615ec01580af05a6007a0adc3890742272427780af016600ac00582ff02b50f2e02784db01a2064444b844b0e8a187c5fd43a19816020a1c5c7b90bd10df622b8656869b1b745a784008653009c003838b017e1122180c96b0886079c06a801e81a303440088bc3032108863058880831f0e7c420410d8af2231a068c2210322034438e8897002215e42bd804f09b60b941b886710056063c2548143001602e4221844b0219063e27e89c909da176c057844b088904360088301112e013c26d82d30bbe176c15884fd148a12a40a1818f15620c741c4810d003d0c2e1c88a390d561462169c14d1255034638e80d10443013c172888c8307176c27e84a9029e2e92068c1910022013c1698a9b0322225c0c180d1004a036427e885115562722068c897009e136c00882d305ca0dc4338802b0616110422183890106272427780d101aa0882041cc170106002a185c4db044e225c091846301ba035c0718221063a11242778a4485cb16ec00842d380520e3c15084fb09e606f4295800907d22fd43534247890623aa0e2c459158a272449581db09e9060e00882470b760644027889709b60f9c1b881830896071456241838ba6110c32b8a8d014e03941698b690fae09cc0c186e50dd21b7c17b826085a702bc4e486751002302a123c191112e009c32b8ac50896013c12342a1871e1982123c4db038b05343364191809e13520c6c28317cd048e1c48774812b0c04015404f802202540278731024606342328471048e2c6a0c6c011012a048c1698191031a0d3416985670a4207120c6c095009e1cc400885bb0e1a0d7c26786c1079a06320c8c01105a616542c881910652071650e89b305ca13d20c8c59500220b4c18583288247025402787310022048c238870d06be11dc23a84cf0d8218340c8818d912a1ce2091c04f02461bf404a84cf0d821cc444b8011038a16ec38683eb031a059418d802b0c7e151c150418d8dd615c4303818d14fe1ce21a8c6090f550c6e2b982ff0c0d048e02787310022025444b81230e72120c26786c10b7630ec38641238ace14840c684a90c0e16ec04e869a809f0254008804f05a60c6c23a847706a2048c29a87cf016a00ac1818b3086a30fec0154247802211c416984cf112e091c09185370f9e2b1419cc8d30826018421a42d38a660b4a18dc095009e004418d833906520d36091858f16f6181a19cc011012a013c18d857106520bf430343298b2a048a18dc5670a42) (ReplayFast.packedGroup 6 0x16e402b8441088605b40ad81af00760dec2d985d30406195c057835484072dac5bc84e5141e276459241af85fa1dec05a80bb065e002c01583810fed060e3d6801f0bd2079c252416d8b76015c220802910d2009432b8057088200a443485b30ba60bfc18d84430b7206bc05a83fb0306104c206835507fa136c04c8097044e155c2be800b155205b20c1c0570636110401488690b66174c2dc815b164a110c0d782ff004a104c20683fd0132025c2ab857d00160ddc0c1415b8c16056a0dac04f005615cc306822b0761015e02b85b90b66013c23b84750bf2180461f83b0830700ac0da875680af16cc2dc82f500ae112c562845508ae080c38e818307962e9457482ce83070c140c184da840711d402b8477067600aa02bc2f50b6611c42dc80570672080c1e5834b160e103c05384350bf202941c6c38d16d5029657480a4871b1c6411f838d0f16158a2c1c289157d158e2b1871d113e0a6413087088ac71cb43688aff0e650e3638e82b716d10c9636882b70e65080e2d984710672015c2e98413081a10d404b809900c217e430281ab864228ac192405785ea11d423885b90b662f6c02b886d06920d2c5838a2f016a007c005814716f61dca02bc5b30b7211c430285f90826103421a8099012e11d41b88321064a0ac456185d300ae08041018129025621145b440578826103421a80570356002a19cc2f50bf22c1217ac563071a11c42dc82f5066e1604437833885eb0e342d985b908e2174c2c18b7916d60bd45924583871a16063058786871b158c2d985b9071a21bc23885f90b060cdc2c083388b07174c209840d086a025c04c8bdb16d208dc139898b128516064df85e686732de459584930e421c94466872283570cd421f8385085606ac19c801e817302e407f400d89360032272cb790e2e139423e87128ac7112c22b85628aef309c370456396f220ba283c50700550cee181833a8aaf0b1c111831c8a930afc228453b8aee13ea194c4490882035c19445398366149c27a4533926a1caa291c5b500d506be05e877b035e209226bc20b09ad144e07184428a0f0d9c3a844ed8c222a12273c9410e3d118e24184e68863285c22143fb8ef606d40d5857d00150f9e0d989c909f10e4e00981a086ab0c143b584a2866308dc53a4305894e07a42514089811202ec40486ad00150226012802701110b3e0a8825a856b233c5ef429f803600642a2420b84160ab2129c45d0f8505162ee813f8e2e141c389413b8e261c644c6871681ff11241c9844280d716dc035408f876a0d5203dc563113101ae38185b30e2a1bcc03d87130e3e11ec0a2807b0e261704035813f119204ec07f808f02aa00741f341458e2e155c42c413f8e2a1bcc03d83eb0d9a2414389408f8fe6185411984d3051e13b4047877b1472002c57381bb027e149c1fd413b827601ec38a87130e321e2c42c413b8b6601ec556802e80f717040358be3053e23241628287029205440a284cd0c2a10c403d8157041a02f429a84a3068e002a03dc15102920354182852104a6002c03d813a828b16cc2e0806b053e223c4648151050e0b1412b83ad058a0514407801f0afe0bec17c80e100560e3c223429f853e0ad437983eb0e2a1b341678716856b133406a8521056a1854266823306331fe42d4429f8e2a1bcc14f86cd06621c5a167c23712290a7e2d985c100d6051456a829f0e6a2ddc173880e853f17040358be3028a2b5440782fb05f20b3c59b802b08ca0a7a167cbe30b8201ac2898465028a2b5440782fb05f200ac14fc38f0882112405a846284a70d1c59f885481ff06ec29180ff0ad200ac05d82ad06320b3a03dc0bd004e01ec2998253146e22cc14f4533817a010447884d680f7015403d80408a4715ac0dc80fe853f02f4573880908920a7c1c4899887df05241f7451b803205443ca420d859e007c05a8156828b14ac1c4820d177621245fb837f028914661678a2304ae054402f801e87c312a400684a486c30d841f0450180ea298216bc4fd0a021c5c1d9810d05ae00aa182c4cd0cf50b5e18282d687670ecc05e867885af02ec356802508ee0b5c044c39101110ece2bd81b907660e4427d435380ee0d4a035c71b0dc216cc035846511be1c7a289c8470e3113b630a828f0466231423c810911390ec62d383b10b4104e628981390f2d13162628b6c89d3261450c44d985b22ae2059c58501650996132807700ea2c5a26bc0bd138d029614280a488cf119c3dd447385f21a8221dc165157910ce12289ce879b11d41e6443185f21aa21fdc01d0bf9065600e81948797102c5d743b38af61a3a0ccc22d033102ce25580b2875f08e460f438d82122c9a191c3b715810c6e306831a85a7115c206429180520e32145c40b144d09ee0f58a14841314a425240d58a421a0a018c031031501ae0358aad01a9064629484a303221292033c52900ce12920f2c3ab0a8103ee0a884a481ab01ac308806b10fe01ac01d845b08ba03543d687e081ab01ac22d80d50b6600ec07d81e5051611142c985d483cb16dc38f85ff0ea62a3421d86e509ae1b8a07dc06b0796112c2d9806b007609ec3b885d103ca07a422d87a3051e082407d819a81ab01ac307803b01aa116c22e87710f8617940f182138b520f3c1f240d58c1e21fa035c5b70dc21c54035821281a30fcc40a40bf8292)) (q (ReplayFast.packedGroup 6 0x15c03d88070bf62b8a02bc5b901fe00fc02b40ff83560bf401d813b0e321834303857101fe00aa0d5c2030b720bf42c281aa81ff02ec21880ff070a112210ac62f0c5618840d7807513450826054829a840700fc2dc820300af1c5c02b86f28407182c17e82cb0bca150c3b88a84837f076c0df41f3829e0a2412a40578e2a120c02b41ef8a0a08642c441af8c6e186403a81f280af015c38141ad8682100a0adc2371051013e37983410e2500ee2d9803b0b761c0a01dc71b02760c6c01f813b009e16e40d686f3035e00ec38a871d0e3207bc2f683eb0dc2261411f815b0b6212142438209040609dc13982790d721b342c186a28413153c1de836303e6162c25a807502ca1272101c23f04ca0bac52041af835e0fac2dc81ad0e2a1b84389847b101906be09d803f0dea0c6c01f85b90dee06b436e804f0dfe009409d86fb0a221efc42585dd13b204ac22582b108321b220d6c1ad02760c6a0d6c04f0b720ecc18181ab8e2a1c7438c82d70e2e1e2c0d584630562068c15341ab8e3a1c6416b85dc81ab1e540a6801e809f2f0c2dc80d5009e0884437805787d62034370404f82760b2c02780570ee104ee23b8475005611c438180d502760ecc2dc81ef08ca1c54370823f02b70fac2d88487128a0d4c41c414b8a521fb4104413b88e21c0c2dc803f03de1194379871707d620e44a287150486245206ac03f0de5029e38b87130d9a242c35c40a582761bca04fc6f310561c0a048c09110590266013838f1511020e13982790d39015e18182a2809f0fec4f7403f8b661c6c04c803f0b7216cc02b8567009e027c05280a70a42035433d851b116a1e6c041882c814b009c0ad8459158a1154458893107ca168c0ec81e303c21d8c421800a813f00fc02b85670b7216cc027809f02960264053802702b61164562845511620f9405284f482b728e42208443071202bc4588c0a8297148406a87f9094a13d42d18a030452197a053c03f00ae0f3402b809f0b7216cc027803f0132159c053845908aa22c41f2860d0b3d029e51c8afb0cad027e01f80990ace027629c891280cf054449540578b76027c2d9809902b616e401d814b035a019c01580e50bda029c0d58057066e027425340578e321b8411f89850e0625bc02b83bd07c611b433f86850cfa1d9c31384e905760314174829883571c641fb86e1130a1c0c389835f0a22212c19f85dd05761142033c5b3007e026404f815b0b7200ec38e845700ce28e457d85d282b7027c01f809912260b3400e82fd101d027e2dd815b0b0216e404c81af03561c742a3803b07ee1c0c2bb8719151a1b3404f885909fa176428a85170e2606d625284510256033412841ab8b7202640ad81aa835f056c0d685810132052c01f802b0e3a1b8436689d9109e13f422584f31472110c1c48c0a835b026401f85b90eb20e3c194845506de0fa4353415b813200fc489801d05fa0b1c407414b813200fc2dc83b30b76056c0a5844b158a2ec427e8025007606d4417414b813200fc2bd83b3004a00a451c84410886195c1c4814b0105056e04c815b035e1c7438c803f0af60bfc1d9820308962b141118bb1035a14b410a88cf02ba1b7c3e386e2840700fc2bd83b3004a00a404c8a390882110c1c48083038b13f42bb41b588ae0df451c8afb06960c0410441af8b72026401f83b3035700ec39786d10dca056c399832513b2211427e85110256129439040998b6616e423b8475036a02620b6c60b08bd026623b8475013200aa0a5c3b51412272425080f780ca2eaa04cc46508e216cc053803f0766160438e857b013203dc2e9844b158a10e42ed81ad09fa13da04cc47708ea026401540d38bee0a6a04cc46508e2029c01f80d30b021c742bd86e101ee026422581c5056903de19b80570e05026601f85b908e211d41b886710b66034c2c0871d0af611dc2bb84fd182e0262069c47708ea0ecc01540a78b721c52052c1d90b450266518800a80af0d7c2108359100a0dd420d803700ee16ac1df8a46807f16ec2d9803f0e7216e4398848300ae1c345ed804f0c1a03dc04c80a5158a1154118821303d22e5461d86c0814b110422185d307960e9c20780a50869026602b803f0b6616e40538bdb01ee1d1436b809908962fea04cc5b3007e015c2dc80a717b603dc375860d0636013c3a2844101322c8c43483c901a6276207bc60d06360bf4303857112a5029e02b815a807f16ec01f409b845a22ea01fc0a7007e115422b809b0b72015c01d8ac5089603dc3068231042613f40f48b830296151c2ed8992829718342d383b10c7e0f2454440f7964a176c27e80fb16f1029e01f8457013616e402b803b08aa2b1422580a70c1a08c454680f7109a084a07bc60d0e661c3c39d86d906be120c0a583b10b620eec1f883df0965029e01f84570b72026c2258bb6813716cc2dc8057007e2b1422a80a708ae112c04d40a785fa013c30682310c0e15c41f285430b51026e4718b24807f16ec2dc85b3014e013c0b68057088611040d7860d007e02641e5886918661f9c207830d04660c4421a80150135026602b84430b66174c12f860d06a2110c303857101ee195c209840d015e0ff404c81aa835f029c02b84430176183417e88850c0d029e2dd816d00ae110c05384410b7216cc0ad81af04060f2c1d3840f086a0e345748a5a8407) (q (ReplayFast.packedGroup 6 0xe8c27e852307ee08e438987191306013426881b484e309c4018405184e20142195c02101510a3e4ff84d3051e08cc2178392865309cc433411b891e046a192c32b065904ee19283e0818f11ac09d8440811b031c065808c864f079c4d743258286053400f8c37105900a6014836a862316d42ff8311000a02ce0598734862317fc188431d8e3e139c3a9430b8aca13d2180c3010416239a180c0bb0ef90b8e15e8981136900c6028800100610b86171887705c20c02171c30b0f5a0194171868c86170c74185838a863b104c185c34b11d90c0643b815104b621dc0a884610f5a102c25442418482255a085c4690839039e073810a8557131c008427b84e608dc4f442598abe1972111c23704e607d615f88a70bbd07b6265823301d6168a098c42f1231035e09880d70475071622b8b50825311343f888368227202c60d40d78b5616bc0f640bd939208b202ec0051091002e02e800a816302c400540b7816e002a029c0530015015602a800a807b00f400540ab829204a203dc9c9017a01ec055806b0602069403284a1081e173412c40ab8b6a01ee06b807b002202f40028521015614b44e484fd0bba176c158844b044607d40898465061630dc221411393121c7a03dc0d70e3601ec05586e1022609e413b80bd0a4213f42ee82b10d46023c35c411389fa14842ed844b0bba0ac405e89c9047e0bb43a989e90f8222a411187190de6038631b80fe817b14a438e81c50157001405e846516be272406b80b509fa0b9c05582b1055613bc4288446815702ac06bc5290e3902f64e480b5017a144c17e40bd939202d43d2852d0a52044c05e800b04f6038426b40bd82260e3c22480d7017a007c1bf800a86370fac3de420d846e1b5418d82db04aa04ac2d685e909fa07a424a8725029225ac29e820d047e1ba218dc4570df608dc36a87e50896010c27540e9888a1f3203bc277048610ec40980770b5616b407483c7115218ea18cc06108b2103a188c0050e850b9638a89470e3d02e613886a2804f0b342604007800e112434c8410800f001c01380b88567148c172878706220f2c2e282b286230b943c385c505a50b9622b84ec84a72b445c78876841f083c0bb41e38e261c5c27f871882df0b940b740e381c6132430787ab00d5038e07187c30c1e078c3f740418082002a01dc03b0db9078e12980e38c1e178c22d860f0bc61794071801f03c6183c10941f5801207d2186c1090275016602c800a860b01a412b423587b604ea102c321064e081411a430389ea0f5427c430188b201aa17fc23714e5044e51c8bd281b7036c08942fd83760ab217ac56105de17ca116c4a5094605443db40d983d20552055c4fd0bb9023e141822d00aa0bd417e822d05d6022405589c9011e0ccc53581e901b212fc27d846b181e06e428342fd845a0154175808901562724047828304aa07a40a0854500160eac19a42f589ba0952174c2fb054d08b6141825681bb0bec01540ab8036006416c805f161a1512044c0ab01ba0224174875a81bb0b6c14182330c261f0c3d380dd0789022614182db04ae08b42f0828301560b6c02f87ad04aa07a40f28089088108b611684c705060b6c56f8254845b02ac11681e9029e0bd42a0422d85b60a0c12e805f0f9a0edc00f822d0342024c19340ab85b60a0c05582fd05b60a0c12b80ab05d62bd43e642fd8fca095402c81e9003e0bd61db87cc815716f4055419985ea17d2055c60b05fa004c26385e10c260b6c1758283097a095c25d8255033201a40a0844708860eac3fe81e511b60f4c478801f0ce202aa17ec5e10c26182c16d82eb050616f412b822704aa01a40f48141088e110c1d581e511b60f4c478801f072202ae01580ab00150bd61768ba085d70bd416281fd076e0eac60782ea85eb0a0c12b825500ba050400581fd076a0a0c4e283ab076e103412b805d04aa050419a83690b6a10d20fec28311fe2ba40fe42eb8506095c0c6827b076a104a174c01b138218a2118c15d04610b5e119856509960b562d180eb09e50b3e2b285250b460e94279422b826e09bc11542cd8ade15b401542c383b208d215acac50b310a8e206840f076a15fa150c2d10bca179c3cf87ad0a7e035c5ae814902ad0a26002873484cb113428685da84c7093c12580cb03ae0b0a130c6230f96157c1e184b484bf14a4340424382ca09dc25885ad04c2098a118c4cb140108ae11b883e84530fc4244422785062afa111c0650d1908861418602840f1c0c1f586f2815702ac5d3420385aa0aa20fec933003d06f639a816514c106be1ad835d0e9d041e083813a83571c040fe84028277001423c4011800a0042091c029004a089c0cf87c5063904365748b01003d03964e5847d10c620440c7854881a3026401482070ff2167a04cc3cf063102564bb8ba88113235403dc0050e3d015e38083410e5500fe26389b880771a7c19886c6805b14541e040058b7600b402b813b007601ec2bc838f054213ec04c8005037900b6381803b012a00fc02b807b01121c7409d803b0b721bcc38a802d07d61b840158719047e03942d88485090e03fc0688551035d03fe4c2879d09d1034611f866f06c203440d7861902d20ba403a826a805b183401640898442015a03dc2fd00ae01ec2bc810d0eb209ec091880e80f701ec09d8057011200ec015407b8276) (ReplayFast.packedGroup 6 0x103a050c5e117321d6a04ec0650b36007a04cc133057a2112048c1410a150206067845080f705bc390406b8a12098a02ec50f0a1a18aa02dc149135101460d8801e809b0d043cc849303aa2e0201ec21715aa0c7a00ac07304ea09a2003c5b70b6a005402882b300ba001c27e853703d6077c0f48b25007a0a1c12a403d8b6e16d45b4822f0b660c440b5871e800f017402880150b6e16d42d9871f07c205440ed81e7000e128c26282a7001b0b9c0c44007807a017400a83e1029a079c0a381db02a201442db85b500d616cc38f800d0692101c205805b055a0104370804d026223c40038080809b01345b4405b8b6a01ac00a834900ba0f840a6814702a216cc5df8b9e807b017400a83e1028e07840a8814d00a216d403585b30e3e016c0068b07069200f45df840f0dc2171404c897a80bb014400a85b500d616cc38f8ac500ba01ec1f0805b001a2c1c1a58349003e15fc61b80b5015e103c0a186e10b8a17344bd80d1060e070203dc01500a216dc2da806b158a01ec583834b0546007c2e285cd016a024443480c6812316cc5e681c080f70054028805d0b6e16d40358ac50b66104c20685c50b92173421784a712ea0ff446d8447139a00ac1d5810901fa0c9c190405d8b6a01ac562805d00f6111c58383ab121901ee2db85b500d62b1415185c90b9a02fc03d81a508260d5401e80c707ae110203dc34b0942287a02ec5b500d60f840a4805b001a2c1c1a48c370459016e52784a280a300542db85b500d601ec1f0805d158a05c44fb80c70712007c02d80650292014461b81071059016e2db85b500d6005403d805d158a27dc063838902e20f8402d801f0b66054c5cf8913016a0c34356405d802a01ec1f085b3029a05440ed814703ce1d8c0518b9e802b16dc2da806b0b66034c02e809d0ad20dc4048801d0a4e0f9406280c7180613e460a86e10202049c0ee81d901be00544af80a104b60a2c338800a81bf134c2d485c703350316069805d013a2b342a385b30e3e13c406280bb10b60aba062c09d0a8e16cc5fc871e8123034c02e809d159a16d403585b30e3e2b14235838909e2108c00f80911632119447c409d80ba034c2db85b500d6027406f8ac501c6031c22084f3056a031447940e380ba034c06f8aa50b6a01ac56285b30e3e027437082ed12ee108c0d280610f52048206fc5270cc213d407581d90b4a170c2d1409d8b6a01ac04e85390d222a9405a84470602037c211405d8b6a16cc02e87150e260b9442c405d80ba16dc2da85b30e0e1c24382870f07420e642da85b70e0e16cc38488930e3d034e02e85b30b6a00ba02ec5b500d6038c159845708be1714169897700ba111c29882a2818b0024504405b827605340a18107087e007c02d804081870b1417440b9827e176a056c201058500d614b829d018600d2054c9dd1591024e0a782830466133c05f81a1033602a458681930026024c32040a9899e053c16c879480a330dc0204045837606cc05b80ad070e007a01cc5110e2500ce2268906806302c400f40218a420c2a00bc98f04350006122800512be00cc0bd8017056e08e44ec85df03aa0e8c312811b0ca216c401880210002045c0694033800a256405c8747056e09142ef8b9701dd00c600b812d022e008600b89d903aa0adc2ef83a30c66199431786590c4a194411c813d1022062c01c80a9004203b4196401784720adc12880c513b2177c1d180cd0062123401980450c4a005c32885b109c606d2022c239000a02e44b28045056e0ca2022c2ed0e8d00ce11c82b704a2177c06689d910ce0fe40198045039a259414d80ed0152193c3228050808b00cc1fc80cd074618943238050806308e415b82510bbe0334433803107f200cc02882b70bbe27641d180050472190c323864b0c4a26b40e689650e560a6c17880a8806308e415b82510bbe03344ec83a310ce02e42d8803104fe011439389d102c100c611c89d9027e137c15b825110ce02e4122803110e21c9a018c2b70bbe03344ec83a3047226b411d86250c661944323866500620bbc0c540c5800a0914062817b12bd031607f820913b2144415b85df1306227c06240ff852a091405c800513b213f428882b70bbe03fc1fb83a31306227c11c872716ca0aac252812b10ce094406686250c66191c332827081ff02e412680050dfa03fc31a864b0f1a1d1c15b85df13b208e4219827d04a20fe402382ef0b62047c14c424d800a27642888983056e227c2ef8209049a1c0421980c584fa03141d7828f022e27b4331427d93b2144415b85df0746260c44f82390c4a18cc08d86510cb619942d8813d051e00e4195424d8412276428882b70bbe0e8c4c1889f04721e3407f86330c9618d432d828f05de093413e813d00020cae08b87b485df1e3415b85df13b208e41fc80470b6202a4076832a84130adc00285df13b20e8c4c1889f04720914433825104fe033431286330ca2191c332803107f2011c2d8832b172e047e17782f1023e0822195c12d16b20cac08f432d933a04b2147c2b704720a641d781f71339046e0ea8af90235025604a840c84df0d2c10941b5852e0a6c076892e8173126429182b7036a0cb4389828f10ce09bc35c84d3026202e2147c12b026e0a3c35c432d836a148c26681310b6e1a8c38182ed117d06d60da87f50e3106d615b85df13b2)))) (q (q (ReplayFast.packedGroup 6 0x3640c841078a5206c400440a789fa1eb42c480c103e2073c31640a585960764221407980f2105438b84e7014a1c542f884830f4203d41798106814b1b3411b86a300f21c5c0bb8047098e02943798783107e0794419812b08ca12942538337080a112c0b540a5808e01e427385f103ca119412981b100ff17840b54079808e16f403c807f025605340524079929e1d4c03c40a582ee029406c8a8c814b011c12582b105bd01fe02380090a5225a40968bad177613cc1ed83d900fe10a203cc0d90d8d011e023871880d708fc23d82f50b6227cc1f68078808f01ac02381e480d701ac02386e100ea09dc35c80d3014a1d4a03ac6e1047e01d2035c19b008f1c6438980d900d6011c0538285135216743f2812b008620c408a86f8808f01ac1468047135216743f2812b0de6010c08ac7990b5606b2023c0d9052a1c5c27381e30d9a272c3c88827022e011a068c30301b90226152809480d71c6404488fd00d61a8c37080d313c616f4381406b8e321c4c03580d10e2e25442a582e702a61e42035c0d1052a022447e85d70272045439287370d7e1b54599820d026e01aa08ac089014e0346068811505960dcc050845d08b6007c0d98ae3055a0c3c18241158112034438986f30d461b3411586b881d3247c53e8917047e0bb408e40d38dc2247c38a40a58a8e034a04ac8c31626110a044c095014a06bc04487190dc21d4c2a3854d0e2a034e14182db01a611744998182811306bc141809500261f6408a87e500d203a43aa8313032602240d241938242064c0cf413d8ea604f42f78b768037006c3d141af81b2066e546817700eb1c4c38c80750dc102be1c880af066901fe03f844881b3028422e845b0eb6007c0d9819a81430b2c050409581b200242de80948283252424940958262050422b8094828304c41658457035e06fa06cc1bb0282115c098840f036e297c20680d9081d06ee0a0871908ae1c5c41984650375050638c814103cb0c743704141844221dc52f81410e2d076e16d8a6c81db07ec0764075932227a417688df0ea6245c4e980c500ea105c0ed41419066254423282e70882150c0f2411585a20bf40a0811483d314a427a84f30cbe2eb44b441e797fe2b420f0c9d70d25077e1cf845283bb0f8c1d1858c83071d6c0c141db929216c20ecc0b515ad05ae0b587ac808f20cc4a8854b147603d402341bb837e110c220842d037507361c48031088d071609883fd160e10320e0c0b5160e104c2068061026106fe4bc844081ef103407b834b09362b4a06cc88301b106ee1fe8422808f011c3c8411982322e020dbcc0f170e10320dac131081d06c642b80db069621dc5a8401b803a006c0fc875b0596040a0d7c4570bd207e429780b5137a0f4c06e8202834f2b6c00541a5858a15d44fe86ca834707b427940798f0218ec549864900f106861c48bba83370c0c0c641038aea0e2455884470882040c0ba418d8366300c06e843d0855062e1c780dc82d319bc25884af02d206ba0c4ca430be21d742f9418593fa298c279838f07220e2406e802b15aa02da062c5550189060e57284f2817713cc29c8ae4806302ec566803082ef04ec13986cc82eb00ac0db853a82e70f8c2c6417188d203820b7c0010dc105b64cb844082d702d4221416187121102059c0b30e85056606e82a8804f130c0134155899e08cc13784a2817f2684261814f15aa249c05f82fb05f20b340b9802715de21ec189859e817f130c49388a5029e02fc15480b10459054e0d189de808f07dc023414f8692128a06dc4c71171009601280db05d1051e2c4839d0b15014e2d58052802f005c10f407786be01da018ca630061050e00c83e680a716b4029404584e6011209ec2951311035626780d4821b0a043f540fb8506043203ec52d01f5010603e804080b3007c02c8bab031a0552003c0070ba504ee003871a8273001c1494133800e185a098c007086904b60038436824f001c2df4125800e136a090c00709a9014e23f8481042900c627a803109e50106029804081b704940df4097812e036a023c047034d04264e1823d0211047e2d584910805000e00183f4823b047401a411b858a096c12b828302a9045603489f082130fcc2d8410784b2188a022c23713ad00c60dc81b3008a00ac1c182910061037617c80dc820308cc141831e81471ebc05140e193220382065c0cb058103fe3de81290ed103f62b285a281ef103c20680610696060a077c27b0c6d03b6140818481d716ac5aa83ff08020c9419e80110916121c39640df82ea05dc10782110ed9036652b8a08816f02dc15440478c7a1d32008c0470ec1002622f801101be1784294875b0a5e019407b8413069e00240fe80d881bf004416d87da80230044068c2cb08ae02860fc80b50601004606f80a100261fec22b801112d607e42f480c109fa1b843668719132210cc49087130e2a161c2c4813907c618b2008c45f056205b456e801101a203ac4af8b6515161a1a075c2dd062e0c540ac40df82da1c7a050c16d0ff61c6438f80a101be2b74389801101a1037e38a854d02290286216845708be028452f80de815f16f405740e386ca222206fc45706322ea40fc83890f45034e16d80890bd1034629484a306960712063c179024e15ac27a40c58aa61d32057c333015d02fe32f86a4815f0d945dd40a38016) (q (ReplayFast.packedGroup 6 0x25842fa4001806600140bb86cd0002000c38f80170e321a8c3818983046e290c13d8467009218c43a68655007a1d9c07386f30a2a021c2ed8043026225c200bc00100061c7c04280170e321ae43818983046e290c13d822308ce18c43a68647007a1d9c28a85db073e0e6c0ee837902fe05f41278a6514c1005e00080030e3e05ec38c8703130608dc521827b08ce07d4011874d0cd61d9c00b851502e500062de8000807b260c016878d0ecd0006019803d0006020c02086cd0e2a1c6435c8abb0d4608dc000809917d607d4133807100de0bdc40e866f090a188431785150bb60e6c2c34041800a1b34001871f007a020c02089210e2a1c6435187030cde08dc0398a4313ca099c44384ad02110106001871f02f600f4041841512421c5438c85f10f4208dc07a82f303ea260c0308515043900f601e800500061c7c49087150e321ae455d85f10f42090c07a82f304c100f600280330d9a010400180db0e3e05dc146817b12421c5438c87a1046e0bcc17381f5130601841ca803d028d01863b3862d0312162a020c0030e3e01040b780e501ae1e8406c404180061b4436a891f0d8d000e0bb800500050046261816d0981000e09d871f00661b34008800300821bcc000878d0dc2029c2de87170e06081c33b80788083000c008804112be018404d86e0808300444d080330d9a08cc06a804108b2000437085bd0381029e2b285210309026e2de80bf0f9e11640e040618042197c496404189861594030400382761c7c00186f300821c5436680330e06081c085878d1006056c17180fe80ef119402240418082000c37980770e2e0b9401986cd0e2a27ec2f9878d04ca19dc3158237100624544d5891d02ce12da03bc6cd0e2a0044290880304f6105401889d305ce026c2b582a5011201dc022409b80621ab427a84f301762bf40dc838f0592029a03bc44907522b52022c03108920e3c0ac40418d9a05bc01940038276010400187150e0601dc35c403788b2007a001c04112be000c36d86d10d8e034c3698aa3090629c2001c41500820fdc2c2809b0e6a1b145cd80d30e7a120c0de8045046e204c097891506b600dc001409b8082257c37080d30385010636680410065018629082d48083049c008816f0466133c02080b10696018400980c70f9e21cc109834906962b540638bbf0552007c187809a818f02d422c8b0680c303540308459124502c600884cf0022128c25384fd0256176c225841300861f4a020c233099e148433d80f110e6053c1a580c715aa035405880410552004c187819e81e314840aa40ef8ab622f431b4011802204ea004c009053d00be004802e81d7002411240e5801203e206dc00902650366004874081af002439940d381a600c43d980dc814b062c22340118e26001401980110d9a029438f40d380622cc405bc4550a4a0732052c47b00da08dc0fa80a4810300c4154820b01ba0a943d8401180221c52022c73502c606f411b81650eee2074078824b030229a42ac83dc8023001438f871300221b34022803301020fdc288884b0bba0afc4c1851102f626dc4cd858d0aaa154c00b80ef0ccd020638986cd008a00cc4c1801107ee1444069884a808b1c7c38980b70d9a00cc38c85bd01b217742ed89ad00220fdc3818081008a0e7c072809f11421c5c2d583570462035a06cc233099613f409f82cf0aea0f9407e40d782161ef43a68501028102de389871912be1b3400883f7006626b405b85db01a7177404089090d7102de27e813f0aca061437040a7816e00aa050c2ed13d2078204fc0cf092a063c55340118de605dc38986cd006626b404f80110141027e2d685af013d00ce004871c802316ac240847f0066004408f824e813f035c2d889ad0f1a027a018c0b5116200c2052c47b04b209ec08940a181ae26b43c683430c5624742d8809f847a1d7c124849680ff125c52c81d5023101ee08580fe80f304a418d810b0ece01143a6404b90de01ea023cb3d0ea500263f9813b000a0022003c5bd000d0026004871e803716f40984009808e002400d804b0e320a1438b81e500fe116c28c404b8012006c14282db008e25ac3b8803b82a2095200dc719009600ec38b84e716a6011c5ce807914be112c35c81ef0d9a08dc00d86f30a0616f41038703013e0904114801080ff297c03cc1e71066119403f404b8d9a08dc00d86f30076139c38b817b02ee011c28181e512a227a40538a5f08961dc449d81c701b61c54075816880771c64023801b009600ec0f481910972049201dc52901421dc422d803a809703640c884c701a5006e023801b0012079422b8a5f01ee1eb421681c08037115c083896b0f460d2c1c4825e80131c6402380090036012c16d871703ca20cc4a882a108ca0b9c154807f00d2297c0ca87708097006c16d804712d61dc40a8814a8037006c00480790bae2d4c2de804a8037002403c895f008e14a400d877108b61b8401dc18d071e050a00dc96b01420ac401d4009808e0b8400d80090262115c0e2840e8037002403c80470b7a115c38b883308ca02944928a28801300240238457003625aa03cc04703b6175c03c811500971a8c3668703032e1bcc025833105fe20ac4ee81d303bd045608a807903ca04742ff8b10823b011c0d8853f0f5a0c8c0e04115808e045406c8117827a1b8208ac107098e) (ReplayFast.packedGroup 6 0x4c012c00700422144044402185f206e402b4013800e004401c400b80d2002c01b8061001a001c015802100b200a4029805b00ce176c225838500c6009400981210882019409182a48017001c03085db08960164014805b0016018c2048387084a0cd201bc0070056008402c805b00ce0104003804d00520164015800d08aa0e140ab888b088200dc23780dc808300a4292804080c30014035405b809a016a020c00700820034015802104660164014805b00ce1b3c1a2838702f2038c06e801300c223640cf406b827e13f4003806b0056008402c8029009a016c22a80670342286c04a834507ad01ae00380b7005101a60028126800306940004067834e0002032c0970001018e051800080c30404000405b8236000202cc0910001015e4ef800080ab28fc00040538a160002028c0c30001002e0058000809f0bac000404d84420002023c3ef0001008e01182c080830724000403f80462b2201dc88f000100de3208000806b1d54000402b858a0002010c28300010076011847d0bb6033c0038295031e01ea006c005006a00041428007058a008412b805b00aa14641c281f3003a09541a383350e3e036c1028473021e2bc4015831f06ce0dfc00640358002008400382c503e60a1428c825700b601541a3853510a616741c2833506ae049c213844108960004003812700220b1412b8043006a10042d581c30512204c3624035800e1ad438086f710c21be40088126804300140198001006a00dc003859d052a008437987130002008c00382950a3e00bc0d284fd0bba176c49b80cf058204d435c40378066001401a8007052a008401b8035005d00de00082c5011e069201ac033000a006600382950032008601180b9028a1c4c067871708fa01b428e82c08033000400382c500621d5438f82e700ee17d2008c001058a0202003c005000e00840088037006a0062008c01100661c7c37082ed11be1f0438c870302e21bca01bc01103c900d600082eb00a500862de80198022045c38f40118022001e01080068023001c0088018805307f40004011802200a402c80010066001c136871714a61c4a014c0010466132c16b82cf11622ba431440118066049c0038011004309dc35c4011800e004400cc2790d45004600080230022024c0bd86e1082a021438a86f30e26013c38f88f908f60964405885d00d601fc02682ed01e6059c13540118002024c370800704da01841dc8041000207f422a8a8302c1001e0038032801f00042638226800f001400880070e3e003c27e85dd0dc21c6415c89910032237c3a98a7d122e0bb411f8a3b01e618ec06286390c9a18f407480570069006641989510de628ec17880e0801f004438f800f00de1b8438c89250e2e006401086a280330004142803f01b61c7c01482b1006e00640888204806f00042ba8285007e00ec00e807107120814087817480531b843a982ed047e151c4b3402193c6011a003c0010022003c03780050052176c2258021000e126c209806513920792003c00100420044007806f0052176c2ee82b1089600140038a3f00ca02f40f240078002001c1da83490942018a003c00700010086008800f00de00140104029800a13f4010c1e5000202345748021005201e451f84bd00ca014405540298002019c04e80370825008600084a5029e08b403e8149001611642de87c90369004603785b9004200442ed4021805201bc00785b9004216f438b871f0a1e143403485df01160bb448b875311be0aec3e0855d01e61da2045c0230dba02a436f40698b72008403486e080eb0b9c2fa83088023112c007806f0e3e1b8453e875311be05742a384650b7a0042034c71f0e2e17641768753047e138202fc0230bbe032c20240598002130c113402980de003c00dc00113422ba42618083003e019422c8257081e0a1400d40218986020c2b28021125a19ec49e8a030b7a00a4260400f801e02e409f85dd0e261c5c23e87ff013d015e0af81a8801f001400780750e3d014e04681fc801f001426f806f0142029c02c805709fa22c404d80c10bba017c377872b0e021b1435787110572147c3ff800f132a022c029405f8b0a01bc25580990dc1015e00080a100de029c02c85650b0a001426f84f309ea2bf41c4869715d2017c12d804300d2015c03784ab03321194221844b01320d3202bc05703550166000806f0506132c11982cf15d20b5c45885270162004c585819d127a1e3c1c88058816318a400040a78002159405380b11162019422c84d9036902c6000808d09ea2bf434b8bab00ca014400540a78002159417581a2814316f4037409b89b2000204cc23f0141017e0008ae9050a097402a805f00a1023600e84550205020e28d800080df0014037403980721c6203dc06d058101be037871e80f300041a58349093e018a037c06f024d01c600e89c9020900ee0008ae90076007a037c6e1082a011a031c00b175500f638186f3040e00f2023c2ed047e237c4eb87c113d2188a020c041008e1caa030c00100c62c0c22c845501f5012622a82a502c101060008a530e2d008e1228000802f0b1c4564001800204ea001c023001e000c04685df01920334086400388ce003c00b80030ece03143a685f3131e03b2001c469000500f61e8807a8047145c10c85dd03a6061a00bc51507c6176c1cf89288007))) (q (ReplayFast.packedGroup 4 0x2c0038009000213f429589c90bb607fc05a844b0149002e00980110016001c14a873517461cf43a180b30bb617743b28463048e25541cb40138022002c00487e905ce001c006802b0076015c01a80ad01b60db2008c127001600441fb8009000e0a5401d802101be02241528047089603ac2ed85df09fa075c38c802d007e017c0608337015e1f5400f4011800e00843798015000d002e0098009000e00ec1d640098066001400880190016002400382950de6005c09f88d70172033c226802303a2074c49b87230a662f943924017800e0034010800109fa176c2258095040e11943c487028013002400c88d7027e1c4c00e87168013001c00585bd0032005c01285db0896177415880db0e3e001c0068021000202540048465116608d447d85f511a2217a012c00b000e013c000401789fa0002008c5bd00170014008800b009621bc09f8007052a176c2ee806d031e033c0114011802200ba00ac0250092022427e8459003e005c0d980d08023001c018800d0022002c0158045006a119417385f50d8a1cd4357871102ca0052009c12700230044003400b800a002c37980290016004c0178007001a00ac0188045006a119403a401380161bcc009802990de04fc00382950bb6113c22685dd004601b40e587210e561c8c59e84628027) (q (ReplayFast.packedGroup 2 0x1c7c00585bd0006003c00087191486139c4aa803c801f002c00484c30106000c00385bd001e00ac000800d0e061c5c35186b90de6081c43e8073063604a41e8841f01de017431583570ca617740738a69010e057402184c1004e015443c80508007002c00485bd001e006c00687190e061a8c00186b88003) (ReplayFast.packedGroup 0 0x13b000a00cc0008009000e003401d88fc8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h45 h48 h52 h58 h59 h61 h64 h91 h100 h105 h112 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u96 := (R (R (R Z4094 u32 32) u48 48) u112 112)
  have u36 := (R (R (R Z4105 u48 48) u100 100) u112 112)
  have u109 := (R (R (R Z4132 u45 45) u48 48) u112 112)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1139 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u123 Z3254 123)⟩,⟨(R (R Z525 u67 67) u91 91),Z1395,(R u57 Z2497 57),Z3754⟩,⟨(R u71 Z726 71),(R u96 Z1570 96),Z2755,Z4122⟩,⟨(R (R Z973 u52 52) u148 148),(R u109 Z1880 109),Z2857,(R (R Z973 u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z295 7),Z1190,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321⟩,⟨Z577,Z1457,Z2586,Z4021⟩,⟨(R Z814 u145 145),(R u96 Z1636 96),Z2780,Z4147⟩,⟨Z1003,(R u6 Z1924 6),Z2907,Z1003⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u57 (R u27 Z1231 27) 57),(R (R u109 (R Z2323 u105 105) 109) u125 125),Z3390⟩,⟨Z633,(R Z1502 u32 32),(R Z2643 u113 113),Z4045⟩,⟨Z873,(R u36 Z1707 36),Z2802,Z4163⟩,⟨(R Z1054 u69 69),(R u7 Z1974 7),Z3052,(R Z1054 u69 69)⟩⟩,⟨⟨Z460,(R u27 Z1339 27),Z2374,Z3519⟩,⟨(R u70 Z677 70),Z1525,Z2704,(R (R Z4082 u48 48) u112 112)⟩,⟨Z902,Z1760,Z2824,Z902⟩,⟨(R u70 Z1095 70),(R u36 Z2017 36),Z3198,(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1148 71),Z2158,Z3292⟩,⟨(R (R Z551 u44 44) u140 140),Z1415,(R u57 Z2505 57),Z3813⟩,⟨(R u71 Z732 71),(R u96 Z1614 96),Z2759,Z4127⟩,⟨Z981,(R u109 Z1886 109),(R (R (R Z2881 u52 52) u64 64) u184 184),Z981⟩⟩,⟨⟨(R u71 Z313 71),Z1196,(R Z2218 u105 105),Z3351⟩,⟨(R (R Z602 u5 5) u45 45),(R (R Z1477 u89 89) u125 125),(R (R Z2592 u113 113) u122 122),Z4027⟩,⟨(R (R Z840 u89 89) u113 113),(R u1 Z1647 1),Z2784,Z4151⟩,⟨(R Z1027 u5 5),(R u70 Z1940 70),Z2911,(R Z1027 u5 5)⟩⟩,⟨⟨Z433,Z1277,(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3425⟩,⟨(R u6 Z648 6),(R u96 Z1510 96),Z2678,Z4052⟩,⟨Z880,Z1727,Z2807,Z4167⟩,⟨(R u6 Z1063 6),(R u71 Z1988 71),(R u123 Z3086 123),(R u6 Z1063 6)⟩⟩,⟨⟨(R Z469 u66 66),(R (R (R u27 Z1347 27) u59 59) u155 155),Z2401,Z3546⟩,⟨(R u7 Z695 7),(R u27 Z1545 27),(R (R Z2725 u61 61) u181 181),Z4086⟩,⟨(R u27 Z916 27),Z1786,Z2835,(R u27 Z916 27)⟩,⟨(R u70 Z1102 70),(R (R (R Z2063 u72 72) u100 100) u112 112),(R (R Z3209 u122 122) u125 125),(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u71 Z1155 71),(R (R Z2167 u105 105) u122 122),(R u96 Z3303 96)⟩,⟨Z563,(R u96 Z1420 96),Z2551,Z3823⟩,⟨(R u96 Z777 96),(R u96 Z1621 96),Z2764,Z4131⟩,⟨Z992,(R u109 Z1895 109),Z2890,Z992⟩⟩,⟨⟨(R u1 Z373 1),(R u96 Z1204 96),(R (R Z2270 u100 100) u112 112),Z3376⟩,⟨Z612,Z1481,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4032⟩,⟨Z854,(R u65 Z1673 65),Z2788,Z4155⟩,⟨Z1037,(R u70 Z1947 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z1037⟩⟩,⟨⟨(R Z443 u2 2),(R (R Z1294 u58 58) u154 154),(R (R Z2351 u45 45) u48 48),Z3446⟩,⟨(R u70 Z661 70),Z1514,Z2688,Z4057⟩,⟨Z889,(R (R Z1743 u66 66) u100 100),Z2813,Z889⟩,⟨(R u6 Z1071 6),(R u71 Z1997 71),Z3096,(R u6 Z1071 6)⟩⟩,⟨⟨(R u27 Z480 27),(R u27 Z1378 27),(R u109 Z2420 109),Z3613⟩,⟨(R u7 Z703 7),Z1550,Z2742,Z4113⟩,⟨Z937,(R (R Z1797 u67 67) u100 100),Z2840,Z937⟩,⟨(R u7 Z1118 7),(R u57 Z2078 57),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 Z1118 7)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1176,Z2185,Z3317⟩,⟨Z569,(R (R Z1451 u61 61) u157 157),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3868⟩,⟨(R u1 Z800 1),(R u96 Z1629 96),Z2770,(R (R Z4143 u48 48) u112 112)⟩,⟨Z998,(R u6 Z1915 6),Z2902,Z998⟩⟩,⟨⟨(R u1 Z386 1),(R u57 Z1223 57),(R u109 Z2304 109),Z3384⟩,⟨(R u109 Z619 109),Z1490,(R u123 Z2625 123),(R (R Z4040 u48 48) u112 112)⟩,⟨Z863,Z1698,Z2793,Z4159⟩,⟨Z1045,Z1952,(R u123 (R u121 Z3036 121) 123),Z1045⟩⟩,⟨⟨Z453,(R (R Z1319 u89 89) u122 122),(R u109 Z2362 109),Z3491⟩,⟨(R u70 Z670 70),(R u96 Z1519 96),(R Z2697 u100 100),Z4061⟩,⟨(R Z896 u66 66),(R u36 Z1748 36),Z2818,(R Z896 u66 66)⟩,⟨(R u70 Z1086 70),(R u71 Z2003 71),Z3178,(R u70 Z1086 70)⟩⟩,⟨⟨(R Z496 u3 3),(R u27 Z1385 27),(R Z2433 u112 112),Z3746⟩,⟨(R u71 Z717 71),(R u96 Z1562 96),(R (R Z2751 u113 113) u125 125),Z4118⟩,⟨(R (R Z950 u67 67) u91 91),(R (R (R (R u36 Z1825 36) u44 44) u52 52) u164 164),Z2846,(R (R Z950 u67 67) u91 91)⟩,⟨(R u7 Z1126 7),Z2124,(R u123 Z3243 123),(R u7 Z1126 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u71 Z1142 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u123 Z3255 123)⟩,⟨(R (R Z526 u67 67) u91 91),(R u96 Z1412 96),(R u57 Z2499 57),Z3756⟩,⟨(R u71 Z727 71),Z1575,Z2756,(R (R Z4124 u48 48) u112 112)⟩,⟨(R (R Z975 u52 52) u148 148),Z1881,Z2858,(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u96 Z1191 96),(R u123 Z2202 123),Z3324⟩,⟨Z578,Z1462,(R (R Z2588 u113 113) u122 122),(R (R Z4024 u48 48) u112 112)⟩,⟨(R u65 Z821 65),(R u96 Z1637 96),Z2781,Z4148⟩,⟨Z1004,(R u6 Z1925 6),Z2908,Z1004⟩⟩,⟨⟨Z421,(R u57 (R u27 Z1232 27) 57),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3412⟩,⟨(R u6 Z641 6),(R Z1505 u32 32),Z2674,Z4046⟩,⟨Z875,Z1710,Z2803,Z4164⟩,⟨(R Z1055 u69 69),(R u7 Z1976 7),(R u123 Z3083 123),(R Z1055 u69 69)⟩⟩,⟨⟨Z463,(R (R (R u27 Z1344 27) u59 59) u155 155),(R Z2381 u112 112),Z3521⟩,⟨(R u70 Z679 70),Z1526,Z2707,Z4083⟩,⟨Z905,Z1763,Z2829,Z905⟩,⟨(R u70 Z1097 70),(R u36 Z2023 36),(R (R Z3205 u122 122) u125 125),(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u71 Z1150 71),Z2161,(R u96 Z3294 96)⟩,⟨(R (R Z552 u44 44) u140 140),Z1417,(R u57 Z2506 57),Z3816⟩,⟨(R (R (R Z763 u8 8) u32 32) u48 48),(R u96 Z1617 96),Z2760,Z4128⟩,⟨Z984,(R u109 Z1889 109),(R (R (R Z2884 u52 52) u64 64) u184 184),Z984⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u96 Z1198 96),Z2252,Z3372⟩,⟨Z607,(R Z1478 u125 125),Z2594,Z4029⟩,⟨Z845,(R u1 Z1649 1),Z2785,Z4152⟩,⟨Z1032,(R u70 Z1941 70),(R u57 Z2926 57),Z1032⟩⟩,⟨⟨Z437,(R (R Z1291 u58 58) u154 154),Z2329,Z3441⟩,⟨(R u6 Z650 6),(R u96 Z1511 96),Z2680,Z4053⟩,⟨Z882,Z1736,Z2808,Z882⟩,⟨(R u6 Z1065 6),(R u71 Z1991 71),(R u123 Z3087 123),(R u6 Z1065 6)⟩⟩,⟨⟨(R Z472 u66 66),(R (R (R u27 Z1348 27) u59 59) u155 155),(R (R Z2404 u45 45) u48 48),Z3550⟩,⟨(R u7 Z697 7),(R u27 Z1546 27),(R (R Z2726 u61 61) u181 181),Z4087⟩,⟨(R Z921 u3 3),(R (R Z1794 u67 67) u100 100),Z2836,(R Z921 u3 3)⟩,⟨(R u70 Z1103 70),(R u57 Z2067 57),(R Z3210 u122 122),(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u71 Z1156 71),(R (R Z2168 u105 105) u122 122),(R u96 Z3305 96)⟩,⟨Z564,(R Z1425 u91 91),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3824⟩,⟨(R (R Z787 u72 72) u112 112),(R u96 Z1622 96),Z2766,(R (R Z4140 u48 48) u112 112)⟩,⟨Z993,(R Z1901 u69 69),Z2892,Z993⟩⟩,⟨⟨(R u1 Z377 1),(R u96 Z1207 96),(R (R Z2271 u100 100) u112 112),Z3378⟩,⟨(R u109 Z613 109),Z1486,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4034⟩,⟨Z856,(R u65 Z1679 65),Z2790,Z4156⟩,⟨Z1039,(R u70 Z1949 70),(R u123 (R u121 Z3026 121) 123),Z1039⟩⟩,⟨⟨Z448,Z1312,(R (R Z2353 u45 45) u48 48),Z3469⟩,⟨(R u70 Z664 70),Z1516,Z2691,Z4058⟩,⟨(R Z892 u66 66),(R Z1744 u66 66),Z2814,(R Z892 u66 66)⟩,⟨(R u6 Z1074 6),(R u71 Z1999 71),Z3098,(R u6 Z1074 6)⟩⟩,⟨⟨(R u27 Z484 27),(R u27 Z1379 27),(R u109 Z2421 109),Z3661⟩,⟨(R u7 Z704 7),(R u27 Z1552 27),(R (R Z2747 u113 113) u125 125),(R (R Z4115 u48 48) u112 112)⟩,⟨(R (R Z945 u67 67) u91 91),(R u36 Z1800 36),Z2841,(R (R Z945 u67 67) u91 91)⟩,⟨(R u7 Z1120 7),(R u57 Z2080 57),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z1184 u8 8) u32 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3318⟩,⟨Z574,(R (R Z1453 u61 61) u157 157),Z2579,Z4015⟩,⟨(R u1 Z802 1),(R u96 Z1631 96),Z2771,(R (R Z4144 u48 48) u112 112)⟩,⟨Z999,(R u6 Z1920 6),Z2903,Z999⟩⟩,⟨⟨(R u65 Z396 65),(R u57 Z1225 57),(R u109 Z2306 109),Z3385⟩,⟨(R u109 Z622 109),Z1491,(R u123 Z2628 123),Z4041⟩,⟨(R Z866 u2 2),Z1701,Z2794,Z4160⟩,⟨Z1048,Z1958,(R u123 (R u121 Z3037 121) 123),Z1048⟩⟩,⟨⟨Z454,(R (R Z1320 u89 89) u122 122),(R u109 Z2363 109),Z3495⟩,⟨(R u70 Z673 70),(R u96 Z1520 96),(R Z2698 u100 100),Z4062⟩,⟨(R Z897 u66 66),(R u36 Z1749 36),Z2820,(R Z897 u66 66)⟩,⟨(R u70 Z1089 70),(R u71 Z2004 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z1089 70)⟩⟩,⟨⟨Z501,Z1389,(R u57 Z2490 57),Z3749⟩,⟨(R u71 Z720 71),(R u96 Z1563 96),(R (R Z2752 u113 113) u125 125),Z4119⟩,⟨Z951,Z1852,Z2847,Z951⟩,⟨(R u7 Z1127 7),Z2126,(R u123 Z3244 123),(R u7 Z1127 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1144 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u123 Z3256 123)⟩,⟨Z527,(R u96 Z1413 96),(R u57 Z2502 57),Z3757⟩,⟨(R u71 Z729 71),Z1576,Z2757,Z4125⟩,⟨(R (R Z976 u52 52) u148 148),(R u109 Z1883 109),Z2859,(R (R Z976 u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z311 71),Z1193,(R u123 Z2204 123),Z3327⟩,⟨Z579,Z1468,(R (R Z2589 u113 113) u122 122),Z4025⟩,⟨(R u65 Z824 65),(R u96 Z1638 96),Z2782,Z4149⟩,⟨Z1022,(R u70 Z1935 70),Z2909,Z1022⟩⟩,⟨⟨Z424,Z1269,(R (R u109 Z2326 109) u125 125),Z3415⟩,⟨(R u6 Z642 6),(R u96 Z1508 96),Z2675,Z4047⟩,⟨Z876,Z1724,Z2805,Z4165⟩,⟨(R Z1056 u69 69),(R u7 Z1977 7),(R u123 Z3084 123),(R Z1056 u69 69)⟩⟩,⟨⟨Z466,(R (R (R u27 Z1345 27) u59 59) u155 155),Z2382,Z3524⟩,⟨Z686,Z1532,(R (R Z2721 u61 61) u181 181),Z4084⟩,⟨(R u27 Z907 27),Z1783,Z2833,(R u27 Z907 27)⟩,⟨(R u70 Z1099 70),(R (R (R Z2059 u72 72) u100 100) u112 112),(R (R Z3206 u122 122) u125 125),(R u70 Z1099 70)⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1152 71),(R (R Z2164 u105 105) u122 122),(R u96 Z3299 96)⟩,⟨(R (R Z553 u44 44) u140 140),(R u96 Z1418 96),Z2541,Z3817⟩,⟨(R u96 Z768 96),(R u96 Z1618 96),Z2761,Z4129⟩,⟨Z986,Z1890,(R (R (R Z2885 u52 52) u64 64) u184 184),Z986⟩⟩,⟨⟨Z368,(R u96 Z1200 96),Z2253,Z3373⟩,⟨Z609,(R (R Z1479 u89 89) u125 125),Z2610,Z4030⟩,⟨Z846,(R u1 Z1650 1),Z2786,Z4153⟩,⟨Z1034,(R u70 Z1944 70),(R u57 Z2927 57),Z1034⟩⟩,⟨⟨Z440,(R (R Z1292 u58 58) u154 154),Z2346,Z3443⟩,⟨(R u6 Z651 6),Z1512,Z2684,(R (R Z4055 u48 48) u112 112)⟩,⟨Z884,(R (R Z1741 u66 66) u100 100),Z2811,Z884⟩,⟨(R u6 Z1067 6),(R u71 Z1993 71),(R u123 Z3088 123),(R u6 Z1067 6)⟩⟩,⟨⟨Z474,Z1375,(R (R Z2406 u45 45) u48 48),Z3602⟩,⟨(R u7 Z700 7),(R u27 Z1547 27),Z2729,Z4088⟩,⟨Z925,(R (R Z1795 u67 67) u100 100),Z2838,Z925⟩,⟨Z1105,(R u57 Z2072 57),Z3211,Z1105⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z1158,Z2170,(R u96 Z3308 96)⟩,⟨Z565,Z1428,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3854⟩,⟨Z792,(R u96 Z1626 96),Z2767,(R (R Z4141 u48 48) u112 112)⟩,⟨Z995,Z1905,Z2896,Z995⟩⟩,⟨⟨(R u1 Z379 1),(R Z1212 u72 72),(R (R Z2274 u100 100) u112 112),Z3380⟩,⟨(R u109 Z616 109),Z1487,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4037⟩,⟨Z858,(R (R Z1687 u105 105) u113 113),Z2791,Z4157⟩,⟨Z1041,(R u70 Z1950 70),(R u123 (R u121 Z3027 121) 123),Z1041⟩⟩,⟨⟨Z450,(R (R Z1317 u89 89) u122 122),(R u109 Z2360 109),Z3472⟩,⟨(R u70 Z667 70),Z1517,(R Z2694 u100 100),Z4059⟩,⟨(R Z894 u66 66),(R (R Z1745 u66 66) u100 100),Z2815,(R Z894 u66 66)⟩,⟨(R u6 Z1076 6),(R u71 Z2000 71),(R Z3104 u122 122),(R u6 Z1076 6)⟩⟩,⟨⟨(R u27 Z490 27),(R u27 Z1383 27),(R u109 Z2422 109),Z3663⟩,⟨(R u7 Z706 7),(R u27 Z1553 27),(R (R Z2748 u113 113) u125 125),Z4116⟩,⟨(R (R Z948 u67 67) u91 91),(R (R (R (R u36 Z1820 36) u44 44) u52 52) u164 164),Z2844,(R (R Z948 u67 67) u91 91)⟩,⟨(R u7 Z1122 7),(R Z2086 u45 45),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z1122 7)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z1187 u8 8) u32 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3319⟩,⟨Z575,(R (R Z1454 u61 61) u157 157),Z2580,Z4016⟩,⟨(R u1 Z804 1),(R u96 Z1634 96),Z2776,(R (R Z4145 u48 48) u112 112)⟩,⟨Z1001,(R u6 Z1921 6),Z2904,Z1001⟩⟩,⟨⟨(R u65 Z399 65),(R u57 Z1226 57),(R u109 Z2311 109),Z3386⟩,⟨(R u109 Z625 109),Z1499,(R u123 Z2629 123),Z4043⟩,⟨(R Z868 u2 2),(R u36 Z1704 36),Z2796,Z4161⟩,⟨(R Z1051 u69 69),(R u7 Z1967 7),(R u123 (R u121 Z3039 121) 123),(R Z1051 u69 69)⟩⟩,⟨⟨Z457,(R Z1321 u122 122),(R u109 Z2365 109),Z3501⟩,⟨(R u70 Z674 70),(R u96 Z1522 96),(R Z2699 u100 100),Z4079⟩,⟨Z898,(R u36 Z1752 36),Z2821,Z898⟩,⟨(R u70 Z1091 70),Z2005,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z1091 70)⟩⟩,⟨⟨Z504,Z1390,(R u57 Z2493 57),Z3750⟩,⟨(R u71 Z721 71),(R u96 Z1564 96),Z2753,Z4120⟩,⟨Z957,(R (R Z1874 u5 5) u45 45),Z2853,Z957⟩,⟨(R u7 Z1129 7),Z2135,Z3245,(R u7 Z1129 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u71 Z1146 71),Z2154,(R Z3261 u125 125)⟩,⟨(R (R Z550 u44 44) u140 140),(R u96 Z1414 96),(R u57 Z2503 57),Z3810⟩,⟨(R u71 Z730 71),(R Z1586 u91 91),Z2758,Z4126⟩,⟨(R (R Z977 u52 52) u148 148),Z1884,(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z312 71),(R u96 Z1194 96),(R u123 Z2213 123),Z3328⟩,⟨Z580,(R (R Z1476 u89 89) u125 125),(R (R Z2591 u113 113) u122 122),Z4026⟩,⟨(R u65 Z830 65),(R u96 Z1639 96),Z2783,Z4150⟩,⟨(R Z1025 u5 5),(R u70 Z1938 70),Z2910,(R Z1025 u5 5)⟩⟩,⟨⟨Z431,Z1275,(R (R u109 (R Z2327 u105 105) 109) u125 125),Z3417⟩,⟨(R u6 Z647 6),(R u96 Z1509 96),Z2677,Z4049⟩,⟨Z878,Z1725,Z2806,Z4166⟩,⟨Z1057,(R u7 Z1978 7),(R u123 Z3085 123),Z1057⟩⟩,⟨⟨(R Z468 u66 66),(R (R (R u27 Z1346 27) u59 59) u155 155),Z2399,Z3545⟩,⟨(R u7 Z694 7),Z1534,(R (R Z2722 u61 61) u181 181),Z4085⟩,⟨(R u27 Z913 27),Z1784,Z2834,(R u27 Z913 27)⟩,⟨(R u70 Z1100 70),(R (R (R Z2062 u72 72) u100 100) u112 112),(R (R Z3207 u122 122) u125 125),(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u71 Z1153 71),(R (R Z2166 u105 105) u122 122),Z3301⟩,⟨Z562,(R u96 Z1419 96),Z2548,Z3818⟩,⟨(R u96 Z771 96),(R u96 Z1620 96),Z2762,Z4130⟩,⟨Z990,(R u109 Z1892 109),Z2886,Z990⟩⟩,⟨⟨(R u1 Z370 1),Z1202,Z2265,Z3375⟩,⟨(R u109 Z610 109),(R (R Z1480 u89 89) u125 125),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4031⟩,⟨Z847,(R u65 Z1670 65),Z2787,Z4154⟩,⟨Z1035,(R u70 Z1946 70),(R u57 Z2928 57),Z1035⟩⟩,⟨⟨(R Z442 u2 2),(R (R Z1293 u58 58) u154 154),Z2348,Z3445⟩,⟨(R u6 Z653 6),Z1513,Z2686,Z4056⟩,⟨Z886,(R (R Z1742 u66 66) u100 100),Z2812,Z886⟩,⟨(R u6 Z1069 6),(R u71 Z1994 71),Z3095,(R u6 Z1069 6)⟩⟩,⟨⟨(R u27 Z477 27),(R u27 Z1377 27),(R u109 Z2419 109),Z3610⟩,⟨(R u7 Z701 7),Z1549,Z2736,Z4089⟩,⟨Z928,(R (R Z1796 u67 67) u100 100),Z2839,Z928⟩,⟨Z1110,(R u57 Z2074 57),Z3231,Z1110⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1163,Z2183,(R Z3311 u112 112)⟩,⟨Z566,(R (R Z1450 u61 61) u157 157),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3866⟩,⟨(R u1 Z798 1),(R u96 Z1628 96),Z2768,(R (R Z4142 u48 48) u112 112)⟩,⟨Z996,(R u6 Z1914 6),Z2898,Z996⟩⟩,⟨⟨(R u1 Z383 1),(R u57 (R u27 Z1220 27) 57),(R (R Z2275 u100 100) u112 112),Z3382⟩,⟨Z618,Z1488,(R (R Z2620 u59 59) u179 179),Z4038⟩,⟨Z860,Z1693,Z2792,Z4158⟩,⟨Z1043,(R u70 Z1951 70),(R u123 (R u121 Z3028 121) 123),Z1043⟩⟩,⟨⟨Z451,(R (R Z1318 u89 89) u122 122),(R u109 Z2361 109),Z3488⟩,⟨(R u70 Z668 70),(R u96 Z1518 96),(R Z2696 u100 100),Z4060⟩,⟨(R Z895 u66 66),Z1746,Z2817,(R Z895 u66 66)⟩,⟨(R u6 Z1077 6),(R u71 Z2002 71),Z3158,(R u6 Z1077 6)⟩⟩,⟨⟨(R u27 Z493 27),(R u27 Z1384 27),(R u109 Z2424 109),Z3706⟩,⟨(R u71 Z714 71),(R Z1558 u32 32),(R Z2750 u125 125),Z4117⟩,⟨(R (R Z949 u67 67) u91 91),(R (R (R (R u36 Z1823 36) u44 44) u52 52) u164 164),Z2845,(R (R Z949 u67 67) u91 91)⟩,⟨(R u7 Z1124 7),Z2117,(R u123 Z3242 123),(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1189 u8 8) u32 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3320⟩,⟨Z576,Z1456,Z2583,Z4018⟩,⟨(R u1 Z811 1),(R u96 Z1635 96),Z2777,(R (R Z4146 u48 48) u112 112)⟩,⟨Z1002,(R u6 Z1923 6),Z2906,Z1002⟩⟩,⟨⟨(R u65 Z405 65),(R u57 (R u27 Z1229 27) 57),(R u109 Z2317 109),Z3388⟩,⟨(R Z627 u69 69),Z1500,(R u123 Z2637 123),Z4044⟩,⟨Z872,(R u36 Z1705 36),Z2797,Z4162⟩,⟨(R Z1053 u69 69),(R u7 Z1968 7),(R u123 (R Z3050 u91 91) 123),(R Z1053 u69 69)⟩⟩,⟨⟨Z459,(R u27 Z1336 27),Z2372,Z3517⟩,⟨(R u70 Z676 70),(R u96 Z1523 96),Z2700,Z4080⟩,⟨(R u27 Z900 27),(R u36 Z1754 36),Z2823,(R u27 Z900 27)⟩,⟨(R u70 Z1093 70),Z2011,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z1093 70)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z1391,(R u57 Z2496 57),Z3752⟩,⟨(R u71 Z723 71),(R u96 Z1569 96),Z2754,Z4121⟩,⟨Z963,Z1879,Z2854,Z963⟩,⟨(R u7 Z1130 7),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3246,(R u7 Z1130 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
