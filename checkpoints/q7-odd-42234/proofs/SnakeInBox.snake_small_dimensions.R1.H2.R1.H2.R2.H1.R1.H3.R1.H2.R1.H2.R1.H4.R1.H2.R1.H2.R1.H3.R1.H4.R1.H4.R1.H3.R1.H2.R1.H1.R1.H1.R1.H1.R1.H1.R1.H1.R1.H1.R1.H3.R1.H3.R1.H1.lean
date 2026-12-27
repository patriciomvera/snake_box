import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 132507057823917) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 3391851) (lf 1351717) (lf 1351717)) (lf 105016045559963) (lf 6107586579)) (node (node (lf 1187977) (lf 208915598639164) (lf 1187977) (lf 1187977)) (node (lf 97318121808009) (lf 11275395112) (lf 97318121808009) (lf 97318121808009)) (lf 1564861) (lf 122060489179290)) (node (node (lf 118209782161559) (lf 3424537) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819243183) (lf 116560312827956) (lf 12819243183) (lf 12819243183)) (lf 56630687899719) (lf 6913024067)) (node (node (lf 4093878293) (lf 3391811) (lf 4093878293) (lf 4093878293)) (node (lf 828761849185206420) (lf 139652607492186) (lf 828761849185206420) (lf 828761849185206420)) (lf 981897982156300482) (lf 132506789404841))) (node (node (node (lf 873787397950718084) (lf 69826438291535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 3539315) (lf 99517413531813) (lf 99517413531813)) (lf 33539064504349) (lf 118761551593620)) (node (node (lf 10403094675) (lf 140203706269886) (lf 10403094675) (lf 10403094675)) (node (lf 10994736874783114616866) (lf 1966215) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644342851) (lf 121510733455565)) (node (node (lf 10330428896601853558792) (lf 3424547) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11879686313) (lf 126456051843126) (lf 11879686313) (lf 11879686313)) (lf 7896134315035445444742) (lf 59930162520133)) (node (node (lf 2214846491) (lf 3260747) (lf 2214846491) (lf 2214846491)) (node (lf 105015642841255) (lf 2031856) (lf 105015642841255) (lf 105015642841255)) (lf 14027432133) (lf 8855486620552901755048))) (node (node (node (lf 1630343) (lf 140203773485231) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 3473791) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021021) (lf 122060287959190)) (node (node (lf 83417800140907063963435012) (lf 3350935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1417261) (lf 1966225) (lf 1417261) (lf 1417261)) (lf 46734143692867) (lf 6376054815)) (node (node (lf 7969714099905612644488) (lf 3309867) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550840499) (lf 139650460008506) (lf 12550840499) (lf 12550840499)) (lf 119311039013063) (lf 130307497435301)) (node (node (lf 14966579355) (lf 3490133) (lf 14966579355) (lf 14966579355)) (lf 12416639157) (lf 7449862223) (lf 131407546245323))) (node (node (node (lf 253959) (lf 16175145169) (lf 253959) (lf 253959)) (node (lf 8486322024707362447494) (lf 14362386518) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 11732412989545260630046) (lf 1117012018828214424)) (node (node (lf 7822230220957885309060) (lf 3211535) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12684992677) (lf 138548666662936) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 1144036915530088606)) (node (node (lf 120407060603027) (lf 3178809) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286629) (lf 16644735060) (lf 33538930286629) (lf 33538930286629)) (lf 58829040083011) (lf 131407277777095)) (node (node (lf 2885984291) (lf 3490145) (lf 2885984291) (lf 2885984291)) (lf 12416524441) (lf 114912858317001) (lf 59930565189677)))) (node (node (node (node (lf 548883) (lf 139104127590573) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 3342701) (lf 29140078370853) (lf 29140078370853)) (lf 105015911276715) (lf 46734814781461)) (node (node (lf 1204243) (lf 139104060407996) (lf 1204243) (lf 1204243)) (node (lf 6789194545579406164104) (lf 12483354682) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1564849) (lf 8389369947)) (node (node (lf 118209782210711) (lf 3195163) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452267) (lf 126455917625396) (lf 16040452267) (lf 16040452267)) (lf 98530627489893313900199942) (lf 106993846205060452603936802)) (node (node (lf 10805813403) (lf 3342661) (lf 10805813403) (lf 10805813403)) (node (lf 34638441930791) (lf 16644866148) (lf 34638441930791) (lf 34638441930791)) (lf 5436448843) (lf 136905372803301))) (node (node (node (lf 565253) (lf 140203907735787) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 3219847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570810925) (lf 52232641470535)) (node (node (lf 12013756563) (lf 2089209) (lf 12013756563) (lf 12013756563)) (node (lf 102815948431523) (lf 16912539772) (lf 102815948431523) (lf 102815948431523)) (lf 5570650179) (lf 139103053766813)) (node (node (lf 84122774184073) (lf 3162407) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855234388183685070992) (lf 138550679928886) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8486466157489704943750) (lf 1603340847750594596)) (node (node (lf 2080595991) (lf 3211601) (lf 2080595991) (lf 2080595991)) (node (lf 855785096552530086) (lf 17047683198) (lf 855785096552530086) (lf 855785096552530086)) (lf 15906480325) (lf 61030211084387))) (node (node (node (lf 79791760605864921497911300) (lf 9372026984762365821102) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 10200743941) (lf 100616656707747) (lf 100616656707747)) (lf 16980091053) (lf 136903762043093)) (node (node (lf 117108257235091) (lf 3514795) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703013) (lf 92369177608216) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 69825364451407)) (node (node (lf 7969822190145161560200) (lf 3375413) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12282388643) (lf 126457259802696) (lf 12282388643) (lf 12282388643)) (lf 128106595147913) (lf 1062975421309026468)) (node (node (lf 8191210140627843104918) (lf 3424599) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416639145) (lf 16040730831) (lf 130307900137643))) (node (node (node (lf 1302673) (lf 811059) (lf 1302673) (lf 1302673)) (node (lf 31338833158153) (lf 15436128358) (lf 31338833158153) (lf 31338833158153)) (lf 17114325179) (lf 12765570287955625000986)) (node (node (lf 30238650343447) (lf 3326223) (lf 30238650343447) (lf 30238650343447)) (node (lf 1433647) (lf 116559507521576) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 6241787937)) (node (node (lf 120409073901723) (lf 3391803) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782356) (lf 125358687682646) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12175328513094859710530) (lf 131407143297191)) (node (node (lf 6644129827) (lf 3391845) (lf 6644129827) (lf 6644129827)) (lf 9150418326558640242840) (lf 941365585509941392) (lf 68726792429613)))) (node (node (node (node (lf 1335429) (lf 9298240007368015970476) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 3309935) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7010609527555859234970) (lf 12544200348022960848916)) (node (node (lf 5570207763) (lf 210015244632126) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034123400) (lf 14362001415) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1548465) (lf 68725718605853)) (node (node (lf 7896026205551489900678) (lf 3522845) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8781505959783715651750) (lf 138550545711156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007083520195) (lf 15369789603)) (node (node (lf 10805813397) (lf 3342663) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666835947542) (lf 16108011622) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315529805) (lf 136904835899561))) (node (node (node (lf 1613957) (lf 132507192058063) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 3441021) (lf 1368103) (lf 1368103)) (lf 12685107381) (lf 1540278906820018198)) (node (node (lf 29138736029715) (lf 2040049) (lf 29138736029715) (lf 29138736029715)) (node (lf 129204361715875) (lf 12214255633) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 1135028616763703452)) (node (node (lf 119307280507017) (lf 3375401) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557187619) (lf 117660227125306) (lf 3557187619) (lf 3557187619)) (lf 1477224663142154308) (lf 130307766132963)) (node (node (lf 6375596055) (lf 3195219) (lf 6375596055) (lf 6375596055)) (lf 855784546461073558) (lf 5436465223) (lf 59930565173291))) (node (node (node (lf 7379454313395251101828) (lf 16175194349) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875314855) (lf 12214255621) (lf 127005875314855) (lf 127005875314855)) (lf 1564735) (lf 136903762043033)) (node (node (lf 99516339658901) (lf 3227913) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234853) (lf 109961363914776) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 122610245099727)) (node (node (lf 50031738724379) (lf 3506485) (lf 50031738724379) (lf 50031738724379)) (node (lf 6863008549520194945170) (lf 138551887888456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 128106595131529) (lf 61029808365607)) (node (node (lf 2214830105) (lf 3359067) (lf 2214830105) (lf 2214830105)) (lf 136901614297257) (lf 14966972615) (lf 129207851638955))) (node (node (node (lf 1433759) (lf 1851570) (lf 1433759) (lf 1433759)) (node (lf 10920724719606218129416) (lf 1966213) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 17114325167) (lf 122610379350219)) (node (node (lf 47832447049751) (lf 3227925) (lf 47832447049751) (lf 47832447049751)) (node (lf 3154468903) (lf 126455112319016) (lf 3154468903) (lf 3154468903)) (lf 8412670172895966150788) (lf 193520355377184)) (node (node (lf 981886983952629915) (lf 3277117) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716973740181) (lf 16644751446) (lf 101716973740181) (lf 101716973740181)) (lf 129206509478091) (lf 1071984270166769830)) (node (node (lf 12013838499) (lf 3539301) (lf 12013838499) (lf 12013838499)) (lf 34638576115755) (lf 5839167571) (lf 132507057873069)))) (node (node (node (node (lf 1597575) (lf 69826438324327) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 3391859) (lf 125905424130211) (lf 125905424130211)) (lf 846779546229620890) (lf 119311307415701)) (node (node (lf 3422773267) (lf 17114718431) (lf 3422773267) (lf 3422773267)) (node (lf 58827026554915) (lf 15436144742) (lf 58827026554915) (lf 58827026554915)) (lf 1597507) (lf 8389369933)) (node (node (lf 13745439023113) (lf 3277089) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849709) (lf 116560447045686) (lf 132503030849709) (lf 132503030849709)) (lf 118211393151171) (lf 15772442819)) (node (node (lf 14832345237) (lf 3490121) (lf 14832345237) (lf 14832345237)) (node (lf 101717107957927) (lf 16108044394) (lf 101717107957927) (lf 101717107957927)) (lf 14027432139) (lf 132506789159081))) (node (node (node (lf 581639) (lf 140203773485287) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 3359103) (lf 56628540153895) (lf 56628540153895)) (lf 103916399665325) (lf 119311441649815)) (node (node (lf 29139004497941) (lf 3195139) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053937981860438178) (lf 15301640209) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235375299) (lf 6376087639)) (node (node (lf 119307280490633) (lf 3522857) (lf 119307280490633) (lf 119307280490633)) (node (lf 3691405331) (lf 128655343566906) (lf 3691405331) (lf 3691405331)) (lf 1477224663142137864) (lf 125909316706469)) (node (node (lf 12819112095) (lf 3375445) (lf 12819112095) (lf 12819112095)) (lf 31339772715033) (lf 6375989323) (lf 13355938164705535475754))) (node (node (node (lf 1417373) (lf 16175194321) (lf 1417373) (lf 1417373)) (node (lf 127005875364007) (lf 13422862408) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705583) (lf 136903761928345)) (node (node (lf 6641530511650192507012) (lf 3260685) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992683) (lf 125354526933016) (lf 12684992683) (lf 12684992683)) (lf 117111478853827) (lf 140202699612319)) (node (node (lf 87421711769747) (lf 3424567) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339638579221) (lf 125358553464916) (lf 31339638579221) (lf 31339638579221)) (lf 8560262138234951729288) (lf 1612349146650951718)) (node (node (lf 10805813401) (lf 3318163) (lf 10805813401) (lf 10805813401)) (lf 16711622837) (lf 1712209) (lf 1062978719843958954))) (node (node (node (lf 139273) (lf 136904768684216) (lf 139273) (lf 139273)) (node (lf 128104447402149) (lf 17046741118) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866543) (lf 122060556427466)) (node (node (lf 100615582834835) (lf 3227927) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449468967) (lf 138549740404776) (lf 7449468967) (lf 7449468967)) (lf 47833655337027) (lf 7181475939)) (node (node (lf 4093878299) (lf 3309887) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447573) (lf 126458467762266) (lf 103916265447573) (lf 103916265447573)) (lf 120410416439491) (lf 128108608659657)) (node (node (lf 15235080355) (lf 3457383) (lf 15235080355) (lf 15235080355)) (lf 11584834534455803985946) (lf 6107619411) (lf 139104127639757))))) (node (node (node (node (node (lf 286727) (lf 139104396091597) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 3441003) (lf 29139809902627) (lf 29139809902627)) (lf 103916399648939) (lf 102157552558725185994768402)) (node (node (lf 1319057) (lf 1711436585126035516) (lf 1319057) (lf 1319057)) (node (lf 128104984289445) (lf 12080701492) (lf 128104984289445) (lf 128104984289445)) (lf 12819308721) (lf 1810525)) (node (node (lf 100615985488019) (lf 3490073) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040468655) (lf 117659824472116) (lf 16040468655) (lf 16040468655)) (lf 56630151012419) (lf 6913024035)) (node (node (lf 6241361941) (lf 3178821) (lf 6241361941) (lf 6241361941)) (node (lf 846776247694688404) (lf 126459138850916) (lf 846776247694688404) (lf 846776247694688404)) (lf 1053955576194228418) (lf 136904835915977))) (node (node (node (lf 73733) (lf 69826438291503) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 3252619) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860085) (lf 120960574849172)) (node (node (lf 12013707411) (lf 17114833145) (lf 12013707411) (lf 12013707411)) (node (lf 10994736881380318609451) (lf 2031623) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5033746499) (lf 139103053766869)) (node (node (lf 10330428900450345598984) (lf 3457315) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132503030833321) (lf 128655075131446) (lf 132503030833321) (lf 132503030833321)) (lf 8486430125394151096454) (lf 59930162520101)) (node (node (lf 2214846487) (lf 3293515) (lf 2214846487) (lf 2214846487)) (node (lf 105015642841239) (lf 16913399932) (lf 105015642841239) (lf 105015642841239)) (lf 14832771277) (lf 9150634525732254580904))) (node (node (node (lf 1122313) (lf 140203773452463) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 3506559) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12685058221) (lf 118761685827734)) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3020251173) (lf 2031633) (lf 3020251173) (lf 3020251173)) (lf 55530236715075) (lf 8523604047)) (node (node (lf 7969822190145161576596) (lf 3178801) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12148170915) (lf 116561655005256) (lf 12148170915) (lf 12148170915)) (lf 114912455614601) (lf 1062977070778040516)) (node (node (lf 12819095703) (lf 3539285) (lf 12819095703) (lf 12819095703)) (lf 101717107974313) (lf 14027448523) (lf 131407546245291))) (node (node (node (lf 385055) (lf 16175145137) (lf 385055) (lf 385055)) (node (lf 8486322024707295297670) (lf 15301640197) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819325111) (lf 1794139)) (node (node (lf 1237015) (lf 3244303) (lf 1237015) (lf 1237015)) (node (lf 15906218149) (lf 139648178307096) (lf 15906218149) (lf 15906218149)) (lf 117111747322053) (lf 1144036915530023070)) (node (node (lf 120409073885339) (lf 3211577) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286613) (lf 138552693194836) (lf 33538930286613) (lf 33538930286613)) (lf 58829979623499) (lf 131407277777063)) (node (node (lf 3422855203) (lf 3514795) (lf 3422855203) (lf 3422855203)) (lf 16711622825) (lf 132505178595533) (lf 68726792478797)))) (node (node (node (node (lf 548899) (lf 9298240007368016167116) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 3162479) (lf 55528357437477) (lf 55528357437477)) (lf 105015911276699) (lf 1531274456545771588)) (node (node (lf 1543675923) (lf 2089087) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123428) (lf 13422878792) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1564833) (lf 6241869853)) (node (node (lf 6715326495144419672198) (lf 3244315) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226791) (lf 128654940913716) (lf 12819226791) (lf 12819226791)) (lf 98531217785703672605851654) (lf 15504023779)) (node (node (lf 10537361557) (lf 3162439) (lf 10537361557) (lf 10537361557)) (node (lf 34638441930775) (lf 138553766936676) (lf 34638441930775) (lf 34638441930775)) (lf 5167996997) (lf 132506789388489))) (node (node (node (lf 1122437) (lf 132507192090831) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 3375485) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570810909) (lf 47834326425623)) (node (node (lf 801725406134829203) (lf 2089201) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 129204227498147) (lf 17046757502) (lf 129204227498147) (lf 129204227498147)) (lf 6644392003) (lf 139103053717709)) (node (node (lf 101715094462613) (lf 3211559) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466419) (lf 139650191573046) (lf 1466419) (lf 1466419)) (lf 1646665) (lf 1603336999258325028)) (node (node (lf 4228112411) (lf 3244369) (lf 4228112411) (lf 4228112411)) (node (lf 855785096552530070) (lf 139654889193596) (lf 855785096552530070) (lf 855785096552530070)) (lf 15906611405) (lf 61030211084363))) (node (node (node (lf 110512261243017) (lf 9372026984762097385646) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 10201636888) (lf 127004935774371) (lf 127004935774371)) (lf 16980091037) (lf 119311441764505)) (node (node (lf 99516339626131) (lf 3547567) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094042157) (lf 98966247473176) (lf 4094042157) (lf 4094042157)) (lf 46734412161093) (lf 69825364451359)) (node (node (lf 1269787) (lf 3391797) (lf 1269787) (lf 1269787)) (node (lf 12282388627) (lf 128656283091016) (lf 12282388627) (lf 12282388627)) (lf 119311039013061) (lf 1062977070777794724)) (node (node (lf 1318945) (lf 3473751) (lf 1318945) (lf 1318945)) (lf 12416639129) (lf 13893198023) (lf 131407411962059))) (node (node (node (lf 1302663) (lf 679987) (lf 1302663) (lf 1302663)) (node (lf 10920724719606218145828) (lf 15704342533) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12819292335) (lf 12765570287955624935450)) (node (node (lf 47830836387863) (lf 3424531) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719399) (lf 117659019165736) (lf 3288719399) (lf 3288719399)) (lf 7822338331541218279556) (lf 193520355475536)) (node (node (lf 120409073868947) (lf 3440955) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363446580124630417428) (lf 126458199326806) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12175328519692063703115) (lf 1071984270166999238)) (node (node (lf 87650737709102135901454371) (lf 3424613) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1531963) (lf 1080978823360118928) (lf 13429720636300764741676)))) (node (node (node (node (lf 1597573) (lf 9298226494919463764140) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 3342703) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 855787295844221098) (lf 1531274456545656852)) (node (node (lf 1812127763) (lf 210015244501054) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034107016) (lf 14362402902) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1548449) (lf 6241820749)) (node (node (lf 7896026205551422750854) (lf 3178785) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1369121227842879504) (lf 139650057355316) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 118211393167559) (lf 15772475619)) (node (node (lf 12684894365) (lf 3375433) (lf 12684894365) (lf 12684894365)) (node (lf 11437233557518980268054) (lf 16644882534) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6241755205) (lf 128108474212521))) (node (node (node (lf 73735) (lf 132507192058031) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 3473789) (lf 30239321546787) (lf 30239321546787)) (lf 12685107373) (lf 1540282755446259734)) (node (node (lf 46730922074131) (lf 139654890193136) (lf 46730922074131) (lf 46730922074131)) (node (lf 129205167055019) (lf 13422362641) (lf 129205167055019) (lf 129205167055019)) (lf 15235326147) (lf 1135028616763637916)) (node (node (lf 119309428007063) (lf 3408169) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557187603) (lf 119859250413626) (lf 3557187603) (lf 3557187603)) (lf 12101424440460528091144) (lf 128108474425541)) (node (node (lf 6375858207) (lf 3227987) (lf 6375858207) (lf 6375858207)) (lf 1515577) (lf 6376005711) (lf 61030076801099))) (node (node (node (lf 368669) (lf 132507192107217) (lf 368669) (lf 368669)) (node (lf 100617059360931) (lf 12214902838) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148527) (lf 136903762026697)) (node (node (lf 117108525703317) (lf 3178765) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315365933) (lf 116558433779736) (lf 7315365933) (lf 7315365933)) (lf 97926090784102505085681668) (lf 140202699612375)) (node (node (lf 50031738707987) (lf 3522869) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 139651399532616) (lf 1482805) (lf 1482805)) (lf 8560262142083443769540) (lf 1612349146651181126)) (node (node (lf 10625473221738958618640) (lf 3391835) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 136901614297241) (lf 16040714439) (lf 1071986469458690250))) (node (node (node (lf 1695903) (lf 16712016089) (lf 1695903) (lf 1695903)) (node (lf 97318121824421) (lf 2031621) (lf 97318121824421) (lf 97318121824421)) (lf 17114325151) (lf 122610379350171)) (node (node (lf 84022336846697872777953286) (lf 3277077) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243499) (lf 128654135607336) (lf 4228243499) (lf 4228243499)) (lf 8412670172896167501956) (lf 193520221159456)) (node (node (lf 1286173) (lf 3309885) (lf 1286173) (lf 1286173)) (node (lf 103915996995749) (lf 138552827412566) (lf 103915996995749) (lf 103915996995749)) (lf 120410282221763) (lf 1071983720075411622)) (node (node (lf 15235063971) (lf 3359079) (lf 15235063971) (lf 15235063971)) (lf 34638576115739) (lf 6107603027) (lf 139104127639781)))) (node (node (node (node (lf 1335443) (lf 61030076833839) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 3424627) (lf 99517413499043) (lf 99517413499043)) (lf 855786745484361882) (lf 121510330671253)) (node (node (lf 5570256915) (lf 17114718399) (lf 5570256915) (lf 5570256915)) (node (lf 58827831894059) (lf 15704342535) (lf 58827831894059) (lf 58827831894059)) (lf 4765294659) (lf 8389369885)) (node (node (lf 31338296188951) (lf 3293473) (lf 31338296188951) (lf 31338296188951)) (node (lf 11879702697) (lf 117659958689846) (lf 11879702697) (lf 11879702697)) (lf 127007486173379) (lf 15772442787)) (node (node (lf 14832607389) (lf 3162443) (lf 14832607389) (lf 14832607389)) (node (lf 101717107957911) (lf 16644915306) (lf 101717107957911) (lf 101717107957911)) (lf 13758980293) (lf 136904835670185))) (node (node (node (lf 1122439) (lf 131407411994831) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 3383707) (lf 30239724199971) (lf 30239724199971)) (lf 103916399665309) (lf 122609976533143)) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944579064430763) (lf 15435874321) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1017924579749298371) (lf 8523604059)) (node (node (lf 119309428007061) (lf 3162411) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840803) (lf 16107651130) (lf 3959840803) (lf 3959840803)) (lf 114912455614661) (lf 130307766132933)) (node (node (lf 14966595743) (lf 3391829) (lf 14966595743) (lf 14966595743)) (lf 31339638497305) (lf 7449731147) (lf 13355929156955920744490))) (node (node (node (lf 1679517) (lf 16175177961) (lf 1679517) (lf 1679517)) (node (lf 6715398561535624495238) (lf 14227767301) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705567) (lf 977398781112287384)) (node (node (lf 7822122132367603810436) (lf 3293453) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906218155) (lf 126454038577176) (lf 15906218155) (lf 15906218155)) (lf 125907571876035) (lf 140202699579599)) (node (node (lf 102815008792731) (lf 3473719) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834789) (lf 126458065109076) (lf 33538661834789) (lf 33538661834789)) (lf 8560262142083443769480) (lf 13208364209366475784230)) (node (node (lf 725166411895472272) (lf 3375457) (lf 725166411895472272) (lf 725166411895472272)) (lf 101716973658265) (lf 5436465225) (lf 1071985919098699946))) (node (node (node (lf 270353) (lf 2072701) (lf 270353) (lf 270353)) (node (lf 97318121824393) (lf 1187975) (lf 97318121824393) (lf 97318121824393)) (lf 140200551866527) (lf 122060556427418)) (node (node (lf 118207768879251) (lf 3277079) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449600047) (lf 139649252048936) (lf 7449600047) (lf 7449600047)) (lf 56629748359235) (lf 6778806339)) (node (node (lf 6241361947) (lf 3350935) (lf 6241361947) (lf 6241361947)) (node (lf 103915996881045) (lf 16107913306) (lf 103915996881045) (lf 103915996881045)) (lf 129206509461699) (lf 128108608659625)) (node (node (lf 12013887651) (lf 3506535) (lf 12013887651) (lf 12013887651)) (lf 11584825526706189451290) (lf 5839151171) (lf 139104127639725))))) (node (node (node (node (node (lf 548871) (lf 139104396091565) (lf 548871) (lf 548871)) (node (lf 55528088969251) (lf 3457387) (lf 55528088969251) (lf 55528088969251)) (lf 103916399648923) (lf 1744981)) (node (node (lf 1450129) (lf 1711436585126035516) (lf 1450129) (lf 1450129)) (node (lf 128104447385737) (lf 12214255623) (lf 128104447385737) (lf 128104447385737)) (lf 1564857) (lf 6241869909)) (node (node (lf 118208171532435) (lf 3522841) (lf 118208171532435) (lf 118208171532435)) (node (lf 11745452199) (lf 119858847760436) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 7181459523)) (node (node (lf 6241624093) (lf 3195205) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163456660) (lf 128658162139236) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053962173398221003) (lf 136904835915945))) (node (node (node (lf 172037) (lf 13503516619794991923246) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 3449251) (lf 125906229469349) (lf 125906229469349)) (lf 68723570860077) (lf 990910679573102740)) (node (node (lf 10403111059) (lf 2089213) (lf 10403111059) (lf 10403111059)) (node (lf 102816082665643) (lf 2031751) (lf 102816082665643) (lf 102816082665643)) (lf 5570617411) (lf 121510733455517)) (node (node (lf 10330428900450345582600) (lf 3178789) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16174686381) (lf 16107618358) (lf 16174686381) (lf 16174686381)) (lf 8486466154191170060422) (lf 59930162274341)) (node (node (lf 4228128799) (lf 3342667) (lf 4228128799) (lf 4228128799)) (node (lf 100617327796375) (lf 17047617662) (lf 100617327796375) (lf 100617327796375)) (lf 15906513101) (lf 9150666052579047833768))) (node (node (node (lf 40134926082057) (lf 9372026984762366017742) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 3539327) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12685058205) (lf 122060220711062)) (node (node (lf 86321931657363) (lf 3449251) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009387) (lf 2031761) (lf 4094009387) (lf 4094009387)) (lf 46734412128323) (lf 8523603999)) (node (node (lf 7969822186296669536392) (lf 3211569) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170899) (lf 117661166649416) (lf 12148170899) (lf 12148170899)) (lf 128107668906183) (lf 1062977070778040484)) (node (node (lf 14966579351) (lf 3359063) (lf 14966579351) (lf 14966579351)) (lf 101717107974297) (lf 14027448519) (lf 130307900334283))) (node (node (node (lf 647199) (lf 8892402629997261095088) (lf 647199) (lf 647199)) (node (lf 1384489) (lf 15301910628) (lf 1384489) (lf 1384489)) (lf 12819325103) (lf 51133398278171)) (node (node (lf 30238247673875) (lf 3260687) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906349229) (lf 100066832859176) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 1144036915261587614)) (node (node (lf 102815008776339) (lf 3309881) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638464533) (lf 139652204838996) (lf 31339638464533) (lf 31339638464533)) (lf 58829979607107) (lf 128108608413863)) (node (node (lf 6644080675) (lf 3195235) (lf 6644080675) (lf 6644080675)) (lf 16711622809) (lf 132505178595529) (lf 68726792478765)))) (node (node (node (node (lf 9518817198302440767492) (lf 9298240007368016167084) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 3211631) (lf 55528894308389) (lf 55528894308389)) (lf 105015911211163) (lf 1531274456545771540)) (node (node (lf 1812111379) (lf 69826438225983) (lf 1812111379) (lf 1812111379)) (node (lf 8560081976655523119240) (lf 14227767303) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1548473) (lf 68725718605909)) (node (node (lf 7895918115861830975622) (lf 3277083) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452263) (lf 16107601972) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 15772459235)) (node (node (lf 12684861595) (lf 3211591) (lf 12684861595) (lf 12684861595)) (node (lf 31339772698647) (lf 139653278580836) (lf 31339772698647) (lf 31339772698647)) (lf 7315497035) (lf 132506789388457))) (node (node (node (lf 1220741) (lf 132507192090799) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 3391869) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11658617006051033448476) (lf 1540282755446358086)) (node (node (lf 1220629) (lf 2072825) (lf 1220629) (lf 1220629)) (node (lf 129205167038635) (lf 10200743953) (lf 129205167038635) (lf 129205167038635)) (lf 97322144410151951708749891) (lf 139103053717661)) (node (node (lf 119307280507029) (lf 3227943) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691421747) (lf 109963645616186) (lf 3691421747) (lf 3691421747)) (lf 44535120453701) (lf 13134568224772871192612)) (node (node (lf 6375596059) (lf 3342673) (lf 6375596059) (lf 6375596059)) (lf 828762948696850582) (lf 8707854109071898132676) (lf 61030211084331))) (node (node (node (lf 6198790635083801870468) (lf 9372022478413690945710) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 11275378728) (lf 100617059377319) (lf 100617059377319)) (lf 139100905971885) (lf 136903762043081)) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315267629) (lf 100065759117336) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 69825364418639)) (node (node (lf 50029859676187) (lf 3424565) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550824099) (lf 16107765832) (lf 12550824099) (lf 12550824099)) (lf 128107132035269) (lf 1892455)) (node (node (lf 2214846493) (lf 3490135) (lf 2214846493) (lf 2214846493)) (lf 16711622839) (lf 14966972619) (lf 131407411962027))) (node (node (node (lf 1433735) (lf 203416228479026) (lf 1433735) (lf 1433735)) (node (lf 10920724715757726105608) (lf 15704563818) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12819292319) (lf 12765561280206010400794)) (node (node (lf 47832447000599) (lf 3178773) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228259887) (lf 119858042454056) (lf 4228259887) (lf 4228259887)) (lf 8412634141899923931268) (lf 193520355475488)) (node (node (lf 837756402579759250) (lf 3522875) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464594523139899412) (lf 128657222615126) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 113813212455107) (lf 1071984270166999206)) (node (node (lf 11208532131) (lf 3457381) (lf 11208532131) (lf 11208532131)) (lf 34638710399027) (lf 1080978823360086160) (lf 132507057873125)))) (node (node (node (node (lf 1204359) (lf 9298240007367613317292) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 3482023) (lf 95119098552483) (lf 95119098552483)) (lf 855787295844221082) (lf 121510599237829)) (node (node (lf 3422740499) (lf 1720444884026638398) (lf 3422740499) (lf 3422740499)) (node (lf 1400875) (lf 15301927012) (lf 1400875) (lf 1400875)) (lf 1450145) (lf 8389369941)) (node (node (lf 1253401) (lf 3211553) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 102266795671606) (lf 97318524526761) (lf 97318524526761)) (lf 127007486189767) (lf 15504007363)) (node (node (lf 14832378013) (lf 3424585) (lf 14832378013) (lf 14832378013)) (node (lf 11437260579666835849238) (lf 138553901154406) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315497029) (lf 136905372803273))) (node (node (node (lf 188423) (lf 140203907735759) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 3506557) (lf 56627600613411) (lf 56627600613411)) (lf 12685107357) (lf 122610110881991)) (node (node (lf 29139004465171) (lf 3162371) (lf 29139004465171) (lf 29139004465171)) (node (lf 129205167022243) (lf 14227767313) (lf 129205167022243) (lf 129205167022243)) (lf 13624729795) (lf 1135028616360984732)) (node (node (lf 88520954912905) (lf 3424553) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959873587) (lf 125356808634426) (lf 3959873587) (lf 3959873587)) (lf 1477220814650114056) (lf 128108474425509)) (node (node (lf 10805829787) (lf 3277139) (lf 10805829787) (lf 10805829787)) (lf 31339772813353) (lf 7449747535) (lf 61030076801067))) (node (node (node (lf 630813) (lf 16175194345) (lf 630813) (lf 630813)) (node (lf 127005338427555) (lf 12483338298) (lf 127005338427555) (lf 127005338427555)) (lf 34638576148511) (lf 119311307448473)) (node (node (lf 117110136316053) (lf 3195149) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686315) (lf 117657945423896) (lf 11879686315) (lf 11879686315)) (lf 97926681079912863791333380) (lf 122610245099679)) (node (node (lf 10404224882845128286226) (lf 3359031) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538930286643) (lf 117661971955796) (lf 33538930286643) (lf 33538930286643)) (lf 7969930299079227113608) (lf 1612349146651181094)) (node (node (lf 10805829789) (lf 3440987) (lf 10805829789) (lf 10805829789)) (lf 12416622761) (lf 16040845519) (lf 1071986469458690218))) (node (node (node (lf 1695919) (lf 16712016057) (lf 1695919) (lf 1695919)) (node (lf 101716168335525) (lf 2031749) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309487) (lf 121510733373595)) (node (node (lf 84023517438318590189256710) (lf 3162391) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468971) (lf 16107503656) (lf 7449468971) (lf 7449468971)) (lf 1630279) (lf 1859683)) (node (node (lf 2214830107) (lf 3162431) (lf 2214830107) (lf 2214830107)) (node (lf 103915996995733) (lf 139652339056726) (lf 103915996995733) (lf 103915996995733)) (lf 129206375243971) (lf 132506789404901)) (node (node (lf 11476983971) (lf 3408231) (lf 11476983971) (lf 11476983971)) (lf 11584834534455804051498) (lf 5704933443) (lf 130307900350669)))) (node (node (node (node (lf 1597587) (lf 69826438324303) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 3473779) (lf 125905692565667) (lf 125905692565667)) (lf 1548349) (lf 120960776315076)) (node (node (lf 82814444134824463330082835) (lf 17114587327) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 58827831861283) (lf 15704580202) (lf 58827831861283) (lf 58827831861283)) (lf 5033730115) (lf 68725718556749)) (node (node (lf 18143619751945) (lf 3359011) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849705) (lf 119858981978166) (lf 132503030849705) (lf 132503030849705)) (lf 127008023044291) (lf 8634112179769926238370)) (node (node (lf 8117414157133615939732) (lf 3195211) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015777091735) (lf 138554169589866) (lf 105015777091735) (lf 105015777091735)) (lf 14832738507) (lf 9150666052579048063176))) (node (node (node (lf 1237127) (lf 131407411994799) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 3408255) (lf 56628003266595) (lf 56628003266595)) (lf 139100906021045) (lf 122060287959238)) (node (node (lf 46732801155093) (lf 3227907) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053944578930204834) (lf 15704342545) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1613893) (lf 6376054863)) (node (node (lf 119307817394313) (lf 3195179) (lf 119307817394313) (lf 119307817394313)) (node (lf 3959840787) (lf 16644522042) (lf 3959840787) (lf 3959840787)) (lf 119310502125765) (lf 130307766132901)) (node (node (lf 10671579287) (lf 3424597) (lf 10671579287) (lf 10671579287)) (lf 1405154423445192728) (lf 6375989319) (lf 13355938164155175485482))) (node (node (node (lf 1679533) (lf 16175177937) (lf 1679533) (lf 1679533)) (node (lf 8486285992611741450374) (lf 14228168788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216672815) (lf 1117012018962530456)) (node (node (lf 7822230218758660702340) (lf 3326221) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686309) (lf 16107372568) (lf 11879686309) (lf 11879686309)) (lf 117111747289283) (lf 140202699579551)) (node (node (lf 120407194837147) (lf 3506487) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834773) (lf 128657088397396) (lf 33538661834773) (lf 33538661834773)) (lf 8560262142083443753096) (lf 128108608643271)) (node (node (lf 1335331) (lf 3408225) (lf 1335331) (lf 1335331)) (lf 136901614280873) (lf 5436448841) (lf 1941613))) (node (node (node (lf 401425) (lf 208915598770268) (lf 401425) (lf 401425)) (node (lf 128104984289447) (lf 10200743943) (lf 128104984289447) (lf 128104984289447)) (lf 9371806279240076607646) (lf 999920078253801626)) (node (node (lf 100615985504407) (lf 3293463) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702699) (lf 100067638165556) (lf 11879702699) (lf 11879702699)) (lf 47834058006599) (lf 6778806307)) (node (node (lf 2214830101) (lf 3547567) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163571364) (lf 16644784218) (lf 846777897163571364) (lf 846777897163571364)) (lf 129207314800843) (lf 136905372803303)) (node (node (lf 15235113123) (lf 3539303) (lf 15235113123) (lf 15235113123)) (lf 11584834533905444192282) (lf 5839151123) (lf 139104396091621))))) (node (node (node (node (node (lf 286739) (lf 139104127590605) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 3309933) (lf 55528894275619) (lf 55528894275619)) (lf 103916399583387) (lf 51132995624981)) (node (node (lf 1712273) (lf 16980353213) (lf 1712273) (lf 1712273)) (node (lf 128104984289417) (lf 12214919222) (lf 128104984289417) (lf 128104984289417)) (lf 12819243169) (lf 6241869901)) (node (node (lf 118209782145171) (lf 3162395) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226795) (lf 125356405981236) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 7181459491)) (node (node (lf 85837127663781805736280084) (lf 3227973) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1499191) (lf 16107995236) (lf 1499191) (lf 1499191)) (lf 1679437) (lf 128108608430249))) (node (node (node (lf 303109) (lf 132507192090855) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 3187075) (lf 125906229502117) (lf 125906229502117)) (lf 68723570860061) (lf 1761367)) (node (node (lf 12013723795) (lf 17114800369) (lf 12013723795) (lf 12013723795)) (node (lf 129204361732267) (lf 16912449543) (lf 129204361732267) (lf 129204361732267)) (lf 6644359235) (lf 139103053766861)) (node (node (lf 88520954929301) (lf 3227941) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174686377) (lf 16644489270) (lf 16174686377) (lf 16174686377)) (lf 8486466157489772093574) (lf 1603340847750594628)) (node (node (lf 6375612447) (lf 3178833) (lf 6375612447) (lf 6375612447)) (node (lf 105015642742935) (lf 16913465468) (lf 105015642742935) (lf 105015642742935)) (lf 14832738501) (lf 1925227))) (node (node (node (lf 79791760533807327459983364) (lf 9372026984762366017710) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 1187973) (lf 96218610196643) (lf 96218610196643)) (lf 16980091061) (lf 119311441764553)) (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234859) (lf 16912449553) (lf 7315234859) (lf 7315234859)) (lf 55530505150531) (lf 69825364451415)) (node (node (lf 7969822190145161576584) (lf 3309873) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550856883) (lf 125357748158536) (lf 12550856883) (lf 12550856883)) (lf 119310502125705) (lf 1044961022799544484)) (node (node (lf 14966841503) (lf 3408215) (lf 14966841503) (lf 14966841503)) (lf 136901614297269) (lf 14966989007) (lf 130307900334251))) (node (node (node (lf 9961593105864873607174) (lf 811091) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 31338833174565) (lf 15435874309) (lf 31338833174565) (lf 31338833174565)) (lf 12819325087) (lf 12765570287955625001034)) (node (node (lf 47830433718291) (lf 3293455) (lf 47830433718291) (lf 47830433718291)) (node (lf 8707709976289488486564) (lf 102265856147496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377215173) (lf 6376103969)) (node (node (lf 120407194820755) (lf 3359035) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782372) (lf 119861129461846) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12175256455500821782594) (lf 131407143526567)) (node (node (lf 2886000675) (lf 3375461) (lf 2886000675) (lf 2886000675)) (lf 136901614182553) (lf 132505178579145) (lf 68726792429645)))) (node (node (node (node (lf 1204357) (lf 8855504637150434525356) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 3285391) (lf 55528894341157) (lf 55528894341157)) (lf 102816351084699) (lf 1531270608053633044)) (node (node (lf 3422724115) (lf 210015244632158) (lf 3422724115) (lf 3422724115)) (node (lf 8560118005452542083208) (lf 14228185172) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12685025441) (lf 51133398294557)) (node (node (lf 7896026202252887867526) (lf 3490077) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040583343) (lf 16644472884) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 15369789635)) (node (node (lf 14832345243) (lf 3227975) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579666835947558) (lf 128658296356966) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436448837) (lf 136904835899593))) (node (node (node (lf 1351813) (lf 140203907735783) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 3416479) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11658900734477227884572) (lf 1540282755446358038)) (node (node (lf 15944596496403) (lf 2072817) (lf 15944596496403) (lf 15944596496403)) (node (lf 102816082649251) (lf 12080783412) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 1135028616763703500)) (node (node (lf 119307817394327) (lf 3309863) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959857203) (lf 116560715481146) (lf 3959857203) (lf 3959857203)) (lf 44535120437257) (lf 1603340847750348836)) (node (node (lf 4228112407) (lf 3162451) (lf 4228112407) (lf 4228112407)) (lf 855785096552431766) (lf 1695823) (lf 59930565173323))) (node (node (node (lf 7379382255801213173892) (lf 132507192107241) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 12080685108) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971869) (lf 119311441666201)) (node (node (lf 117110136283283) (lf 3178761) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009381) (lf 102264782405656) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 69825364418591)) (node (node (lf 32437539397651) (lf 3473717) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550824083) (lf 16644636744) (lf 12550824083) (lf 12550824083)) (lf 128107668906181) (lf 61029808365639)) (node (node (lf 2214846489) (lf 3539287) (lf 2214846489) (lf 2214846489)) (lf 101717107875993) (lf 16040714443) (lf 131407411765419))) (node (node (node (lf 1695879) (lf 1859763) (lf 1695879) (lf 1695879)) (node (lf 10920724719606218145800) (lf 1966085) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 17114325175) (lf 12765570287405265141786)) (node (node (lf 47832446984211) (lf 3195157) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449485359) (lf 125355600674856) (lf 7449485359) (lf 7449485359)) (lf 8412670170696942895236) (lf 1585318752055590944)) (node (node (lf 981871590655615122) (lf 3178813) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608667668) (lf 16107880534) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416455883) (lf 1044962122311188646)) (node (node (lf 11476967587) (lf 3506533) (lf 11476967587) (lf 11476967587)) (lf 33539064487963) (lf 1080978823225868432) (lf 132507057873101)))) (node (node (node (node (lf 1335431) (lf 1957999) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 3359091) (lf 99517145063587) (lf 99517145063587)) (lf 855787295844155546) (lf 121510599237781)) (node (node (lf 5570224147) (lf 1720444884026638398) (lf 5570224147) (lf 5570224147)) (node (lf 58827831877675) (lf 15435874311) (lf 58827831877675) (lf 58827831877675)) (lf 855787295642878112) (lf 6241820701)) (node (node (lf 18143619768341) (lf 3244321) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702701) (lf 109963377180726) (lf 11879702701) (lf 11879702701)) (lf 127008023060679) (lf 15504007331)) (node (node (lf 12684861589) (lf 3457353) (lf 12684861589) (lf 12684861589)) (node (lf 11437260579116744491030) (lf 139653412798566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315628109) (lf 136905372803241))) (node (node (node (lf 319495) (lf 140203907735727) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 3539325) (lf 56628003282983) (lf 56628003282983)) (lf 16980091067) (lf 122610110881943)) (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (node (lf 837765199746654370) (lf 14362001425) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235342531) (lf 1826911)) (node (node (lf 119307817394325) (lf 3457321) (lf 119307817394325) (lf 119307817394325)) (node (lf 3691405347) (lf 126456320278586) (lf 3691405347) (lf 3691405347)) (lf 1477224663142154248) (lf 130307497681093)) (node (node (lf 10805829783) (lf 3342675) (lf 10805829783) (lf 10805829783)) (lf 31339772813337) (lf 5302214727) (lf 13355938164705535475786))) (node (node (node (lf 9887797121271134814212) (lf 132507192074417) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875298467) (lf 13422362629) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705591) (lf 136903762026649)) (node (node (lf 117110136348821) (lf 3244301) (lf 117110136348821) (lf 117110136348821)) (node (lf 11611234469) (lf 119856968712216) (lf 11611234469) (lf 11611234469)) (lf 112713432342723) (lf 140202699612367)) (node (node (lf 10404368998033204142098) (lf 3408183) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339638579237) (lf 119860995244116) (lf 31339638579237) (lf 31339638579237)) (lf 8560226109437932765320) (lf 1612345298024710182)) (node (node (lf 10805829785) (lf 3490139) (lf 10805829785) (lf 10805829785)) (lf 12416622745) (lf 8781650092566125297862) (lf 1071986469458493610))) (node (node (node (lf 927837191354318982) (lf 16711884985) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 92919941079177) (lf 16912523388) (lf 92919941079177) (lf 92919941079177)) (lf 105015911309471) (lf 122610245001371)) (node (node (lf 87421443301523) (lf 3211543) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243495) (lf 16644374568) (lf 4228243495) (lf 4228243495)) (lf 43435608825923) (lf 6913040483)) (node (node (lf 1946378261) (lf 3277119) (lf 1946378261) (lf 1946378261)) (node (lf 99517816152213) (lf 125358956118106) (lf 99517816152213) (lf 99517816152213)) (lf 129207314784459) (lf 136904835916005)) (node (node (lf 12013854883) (lf 3424615) (lf 12013854883) (lf 12013854883)) (lf 11584834534455804051482) (lf 5704933395) (lf 130307900350637)))) (node (node (node (node (lf 1597603) (lf 69826438324271) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 3506547) (lf 125906229436579) (lf 125906229436579)) (lf 33539064504365) (lf 120960776315028)) (node (node (lf 10134659219) (lf 140203773386943) (lf 10134659219) (lf 10134659219)) (node (lf 10994520702001000833058) (lf 1966087) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570601027) (lf 68725718556701)) (node (node (lf 31338296188949) (lf 3391779) (lf 31338296188949) (lf 31338296188949)) (node (lf 16174686383) (lf 125356540198966) (lf 16174686383) (lf 16174686383)) (lf 127008023109831) (lf 1876069)) (node (node (lf 1302559) (lf 3244363) (lf 1302559) (lf 1302559)) (node (lf 101717107859607) (lf 139653681234026) (lf 101717107859607) (lf 101717107859607)) (lf 15906480331) (lf 9150666052579048063144))) (node (node (node (lf 1368199) (lf 140203773485263) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 3441023) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021037) (lf 999917878962077846)) (node (node (lf 46732801187861) (lf 3326211) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944579064422562) (lf 1966097) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 42336097181763) (lf 8523604055)) (node (node (lf 6789122479188201341064) (lf 3260715) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12282405043) (lf 138550948364346) (lf 12282405043) (lf 12282405043)) (lf 128106595147973) (lf 128108474179749)) (node (node (lf 12819095707) (lf 3473749) (lf 12819095707) (lf 12819095707)) (lf 1405154423310975000) (lf 7449731143) (lf 131407546245347))) (node (node (node (lf 918828892453732484) (lf 16175177905) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486322021408760414342) (lf 14362001413) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216672799) (lf 1117012018962432152)) (node (node (lf 7822230220957683957892) (lf 3162383) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906250925) (lf 16644243480) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 1144036915530088654)) (node (node (lf 102814874558611) (lf 3522871) (lf 102814874558611) (lf 102814874558611)) (node (lf 29140480991253) (lf 16107864148) (lf 29140480991253) (lf 29140480991253)) (lf 1663051) (lf 128108608643239)) (node (node (lf 2617548835) (lf 3440993) (lf 2617548835) (lf 2617548835)) (lf 136901614280857) (lf 12396576851988690042896) (lf 68726792478821))) (node (node (node (lf 663569) (lf 208915598770236) (lf 663569) (lf 663569)) (node (lf 128105521160359) (lf 10201653272) (lf 128105521160359) (lf 128105521160359)) (lf 12819341497) (lf 120960977551514)) (node (node (lf 118208171548823) (lf 3408153) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702695) (lf 102266661453876) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 7181492323)) (node (node (lf 4093911069) (lf 3359043) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163571348) (lf 138553095848026) (lf 846777897163571348) (lf 846777897163571348)) (lf 129207314768067) (lf 132506789404873)) (node (node (lf 8338730055520019054755) (lf 3359083) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105016045559987) (lf 6107586627) (lf 132507057823949))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21b43aa88c31431364e51f8959944a25626c8ca3f1b1f28944fb4d8d841a0d9c6218c1e9b1704041e58146939b1c4c3e9495d939a278c4ae4d898036007438e4d87938e28bc50c4d8593ba1bb26c1c5f10a02133c3168be90c153606385887099b333646b54d7f841a30ea6bec0ed0c5d35ee4dc80ed119a27143174d719ae20da26bcc81710c935de2f8860a9aeb07cc4384d73902e1d4a6b8ccd7129135be22888929adb0f441d64d6b8be218326b4c1cf0de1359e12b87729acb095c3b74d638df21ca26b0c5830d0122de45b84cf1899357e38e88709abb20643a94d5b946223144f587289ab31afc4474d578be21a543068d55994622126a9cac511622b026a8c33507212eee5dd89ea9a9f0f1c19f837c9a9b20643aa4d4b899a1c9a6a4c5fb1169351e35b86789a8b1f7c6a1c69510f935063ef887e9a7f08e43ab4d3d8bea17dc5e94d3b866a21b245cca2911712f665ec80669a731ef43dc858d0acd34de05c836898eb02f463a4d3591a6015a699c5f11a6302f430648b7899e1c9a45ac8b7116934be280862c9a5b02f41b44a1180ce209447389d91421266e513899a9a5712c42cd84f09a5307b41cf83809a4f1bdc37c8b93104e2e6a51cc8811456233451c8bc89a4b029c0854d238792348612882908893112c2244d1f8b4a16843a14d1d906609543b64d1b87920ea2678c51f19e134662d384ea9a2f147468a876b0c8a20cc418810900ed345600f851d0ed61dbc419825a9a27169c2784d118e161d1a687c3bb008a0492686cb750c922d92685c6bb16f9342632085410c892f7e3548bde9a0f111c1bf4d058a2a1daa681c64b0c8534063bf876c99ff136c3a34cfd844233ee190829299f3085c67bc247051d33d612483ac99e721443b54997942a265a678c8310ed533be3ee874299db115c64e4ceb919a28e444b4ce984620eb2673c87d19cb31045154ce38ca221e2670c5010d7e337e64e8cdd985a18b266dca25139133665f4862c99af28ec4e24cd593e6279a4bbc06708c22394507897699a708943c6874499a3114464e4ccf8dfe3336280875299971c344384cc98e1a1fb43a248f591ea289c4894c8d8b663232663c34117c9331618d8496998700a40128c6a99830d04218837c91d30f5419384969183019c46088e8997f108c1fb4cbd90de1f5265dc16b0d0126ee4dd8a2f13b932e62578522996f20844474cb5878e21e2659c16b083524e63ff805e9197232c49c4935944a24d2658c893195f31044f34cad994a2202655cc4d183d32a6118826c900b139c3a1480390062012653c46f18ad32965dd894c99472eec4de4ca18dee1d5a63dc46318f5327e128876c993b1afc4494c9b8a2e1daa64cc6ed111e325e62089da992b009c0128023024a0dbc649c94b11fd3246185807697c72f8c51c4c8f8d121bb2646c5b5111d25be4b7842e929728bc4a549e9945e27a2402c80500bd322e1f188789207278c4814c8990321d6a483ca27120d321e3cd8c44990b224c2e088909907019c0ab88e1121328a44844c81868e10dc20a4c7f8c5a16fc4474c7d919a28e44494c7b868e0eaa63cc029004a31d263bc4e900bd31d62f8860e926f0cfc1e383aa918f231c49b4c738da231c62be868098df137430e4c6d9012017a635c6950c2531a65178a2c98cf192443c4c6583da318e240837c985300a40128c2898c3192462fc77710f131761c789551291316e2348bcc9187230c4fa4c598d6e190262bc33f07820eaa62ac93104d9314e36a86449383205c3b649539196254a224c44900bd232646489c098a3230c4f4872a989f1cac626c60f13db27b450a89be98970dac624c9c113c62542623ca2f137531161ee887898872fc44a74c41947628e261fc689110130f627f875298771bdc3954c3986960d24010492d944624b261bc3f512cf23344b34c35804e00941b54c338a2e309a618c4f5184d30be53988b114dd26664648998985b27245128a3e9857145c3b7498f9446263a614c5f30c1d309e3238642984b0cfc1e383ac927f283c49f4c23865e108c1b34c21865a0ed411c836b0eae25244f9ca3b13e5307e267872a983b1bdc3944c1b83361acc2ce85ab0fb1306627486190706111460bc44300bd305632486409827266c513898298231d1c3a285a91002017a607c7470e8a16a42754c038ba6300a606c2b50fb5302e12587850edd302641387da980f1be43ef87b6980b28ac4ffca3b13fd300e18780769803167c33f4bff880a19ea5fec2a5082d2fee388887097f30e3c3aa895b13f328544fc4bf7815a18325fac415038e19ea5f9c16b0cf52fc646389ec97df03b41c84bed899e182a5f5c239071d2fa65f189c497cf230c4a5836897cb1c4c4384be3919a26e25f0c7490e861e441144bd1801a083c5e84bdf8d4e017a5eec4410ff52f6e3ea87db05ca167c02f4bd991c222ee02b88bb11a922d645a800c97af1c642bf87d897ab02fc5e9c00d17a3015c45a8a2711a5255651d89548ff71fec3fc805e979f1b5c33c4bcd868210c420a4bcb90de2eca5e4c45711212f1e28b863c978b15e425d4bc3847e09045e0c00d00ce22e451488e0977f23840334bbd90fa2eee4628a30977312cc25887d2976f0f3c0a34bb58202190a5d9c2510edd2ec60678620975f085c1c04bad81aa1882034c02d0142062c0b6806900bd) (q (ReplayFast.packedGroup 6 0x243e4bf84ac83d7248c0f548eb923e07aa473c92103d5239648e81ea830f24440c348dd921e061a04ec8eb0139019e473806691b32394033405791ba015a46bc8d700ad22fe46c8056801b22fc00648bd917a0032606c71b181900c60188c1899ab1bdc66a4d178032345a68ac0191a292f0e01b8bc29c7f010471f4d89815236226fbc0191bed39e63868eae9a530d246944c898dfe322271ec0411c7939161a48e449cbb0f9c73c4e33879638ca68ec7171a3903d601a80f4862701f41894c098e2630220e9c07b03a5030e01280c28423009c1084213804e084a079c03501e5090e01b8242848b00dc122450980721422285c0390a15135601484d489a700a42694c0b8e2e302a023c023008d177e03f85de8093008c02440c1804a0302692c78f1b31346616b8e7e9a270f646604cb987aa39722f7c041197117b60188d188bd700c468945e9807a3492043c0870bd914a602085288a430104290452580821492293c0410a4d148e020852289df00c4277405180760142194c0870bdd076e04385e881b3021c2f5402d805a036206ec02d01b9036e01680da81bf00b406f4085810a0ca2026c03b0099013e01d804e8107020c0ed4c038082300a085c03d0215043601e810c822300f4088410f807a043a130c03f04c1096e01f825a822700f408944eb806213aa070c02d01c1097e01f825e84c700fc131425d807e0972278c03109e113b601884ec89e700c4279422f805e08ba115c02f045508b6017822c845300bc1144e578106395a740c02d1d0138862cd8e209a5700c46954ec9868e3922763c04b028d3b162be87d89d87147c3b94ec1871e364c4484ebf8afa19e275ec57d0e2620ec3e94ebb8afa175a502ca1514093ae613b85569d6f11744484eb580960522759c22305253a7e4cd8566929b28944a64a01945e2802470c2730ed92356751881d00ce238451488d51d3e1f943f180569d63136c25d4eaf8fea1f4c2cd87429d5b070420a4eab8fde1fc402f4ea9855a104a46fc8df00cd3a9e2b887d29d4b0b6c15c4ea38d363a8621588809d3f21fc43e842b08521a6402b4e9d85f60be41c74e9b88be3a6636288929d2f02e421583689d2b11745ec4e9383de104a46dc05713b2236a748c6c71d1f17e43164e8d90ce1c9a745c68916ad3a2619680ed076e0e4c4ae86329d0f31a44e34e85868221c2741c79110f122e645c800c997b32f420949879446261a4c2ca2913093a06050818b01bd39fe0f7822e9cfb012c09f4e7b83ee07d42094e79809619640a34e778d1221f273acc2d1af939ce672887e945b10745178a2d10fd39c616b84129cdf0c1420d4e6d847e1c0c3aa4e6b8b3e2042734c6bb1ccf20644474e65855a105a731c2b50825398628786429cbf1e6c43c4e5d844a330272dc50f0c79396636988a09caf06d40c481da9cab392c5b04e538f363662728c57b0975393e2fc8b569c9b13943a149398836104c0c68bda901b200449c480b90160174406498b944e262a725c8b116bd392612883a89c8f0cd422b83f69c8b095c1d84e4380b601644074e418386071c60a4e059462277c34d8e051101359622f86cf112530e638b8d6493ef30e44fb4e3f8a4217142e988649c7b11dc6014e3b8d5a1aac02f4e398d7a1bc42d8862c9c6f123424083a88a9315243214e3587020df40cb80da9c6711b407e83aa981f303c0188746943328644364bf984721bfc5fc4e3184321d12648c03f192138be2f98bec9c5b1e243a54c9399260da2715c32f065a2c52714c6490c3d389e1068e231b45389655280769b0f070c3224b8f8dee1be45c74d3b9a76361c6be48df944e237a711cc4306cd3886258858299ab1d4c66a87269c3f21b46c3862c9c3b00b4018862291a7015c41288d31417289c5054e1b80ce03cc4728a0f11f5386619783669c2f182c70ac9ed0e55384e6f4862c9c230cb45f74e0f99ce3562706c7df10f92ef639389eb977a27aa705c33f06fd26f651289bc9c1328944f54901944a240253dca7b1481265651289949c0f191c5e34e0582fe1bb2701c6ff10323652700c0cf06fd257e4be895e9873289451f889094f727e43a94a47948e29ec0108c3917f537fe00e80a51ac137f63e8841a9bf702a40b64c39948e29ec61c4df98e1637926fbc01d0a3a042c3224df5868e21c26f9c4cf0c2537c61f084969bdf11444484ded8a0237ae31687531bd327e44e549c990fa27245184de784961db26f2c33f10e1378e22883a89bc31ddc3b649c9944a27243164ddf868a21c26eec70b044a1dec3a348e391c6019a6edc7750e85376603388e5141e24640e94dd7992e1bb26eac8931b260e424f0c9e313c1374e00e816b1ac1301660287b8995b15fc5eb840f0d0127166568366919b27144668a2b110137466e186ec9b9f22643e94dcd884622026e5c0e30c5d372607180aa9b8f1f4c43784149b8b10744404dc399ae276a6e0c9f3145536fe42587d29b7b0d0420a4dbb81aa05226dccce5110136de672888e9b6b232c1384db38dda22046d8cc6913b936be1e981469b5b052c3344dab868e104a6b9c4f51ae536960568da49b53033c1c14da78202340a6d2c4bd0c4136266c488709b47083460e4da18f9a106a462c9f7118a367e51f888e9b3b1ddc4254d9b8fba1c9a6ccc64d10f1365e05e836a9b2b08e43aa48c38472) (ReplayFast.packedGroup 6 0xd2c4f24fa182023e727cfcf9b04ae19143688f809f3b193c28b86429f37095c28f8f809f33052c33d4f97899e182c4338c1e85df0bbc17c826a898b17d4262860a9e3b0e4474e8f1d01e93e5664686ea9f2702dc3074f91899e1cba7c7c3e5079a2b327c6cf211e2a1bb27c5c5f50e0a26027c4c71b05561f527c3c5f10c5d3e162f889809f070cbc21080bf06d13e0600c8015007d3dfe1b4817707ed3df6484893d05420fec04681569eeb1c2c3f68f749ef71c343fb87489ef320347bbc70b1eeb1dd43a24f73841a1cba641c2f519053dc62e68e209edf209c3b54a4592da29127b6c6970d2622ea7a3c32f1e8d3dae1b588670c121caa250c4a109a93da6621836a9ecf190c320851d0a321b8c038825c989702f46258d309ecb17d42fb88b49ec71a4c7a84f618c0222f26d2c20d1b493d7e29686ea9b4b27a44a5872b1b4a0daa7aec64b1eb704043204f598bfe26d27abc237046a2f027aac64b0c393d4e3438f518bba1baa7a7ce071866326c2ea81c50dc53d3625e8f4b8e8e1d0c17182289a3f347c0ed4f4982020eaa7a3c41f1e8b08241b34f43933634d27a0c789172116c62f88a3f148626f466d85b113013cfe616888e9bdb1bfc6f64f3d88ae0e4279dc6ff103226d479cca3d111d3cde2e985209e6b35f45924f338e161ddc3b54f3189c212ea797c70b0e853cb62e281da9e57116c22c8bd89e5321bc1d54f2782a62f4a792c8b911ee03ca791c8f111ad3c8603f807b0de116c64f0862d094e1baa285c4d5001a2622253c4a70b62183430580b70a5a163c2854f1f865e26d2786cf0d02a9142e26a8983131622d4381850a9e3b23e44714f1b8692097278cceaf1e2f26d451e48f5834605440a981d311ea03ca78ac1d3117e2462789c6931e2313443054f0b8df63c2a787c91303a53c364848bbe9e171bf45e04f098bf218ba783cf070d761afc5b34f0796ea1ae45c04f05866a0e3a781c2a70fad3c063448b7c9dff1b6c36e80189dfb171c2e8855a9df73b7425b864292730ad449c454b8a96153c4324ef981ae11141bf4ef79d5e2dd277ac0ed0c653bce59187df163d3bc60dd80829ddf203402f84e90e913bb6184830d03fd3bae12a87729dd30ad475587d49dcf3aac3e94ee580ea1734771c7db144e0ada770c77f0ed53b7e2e885cd09753b76020803d0c853b6e5678eaf1599353637f8d4c9da73b4c76ccb9f0fbe2e3276bceaf16493b560e0816c9da72e7c7668b8c9da32e3c767c7df0e4d3b3637c87269d972e643ef8b869d5f115c4494e7f8dbe17543718071038a212c3b086429c3b17544258d1980e21b9268bc71b0dc30d0c43846df8dc201cc36f4d1580de01ac3724c8190aa216c3e94c198e3221c2555c1c502192aa62718554954b13642aa4aa1838a044a54ec7150ed52a661a1887103e60df2040c37f070a0d0c11540518102014254ac16d0cfd291e438861d1c3a0d2c2708a4700bd01a638684e10afe188c3e98a270cfe1fd40344a938d122d9a543c7190e360082511ca23150e21f2547ca8b0d661872545c6210332187252ecd530d422972544c10707552a1e43f84230d122c12541c08505be0b543ea4a81896213745324a5580360d1452a4a7f994a21fa53cc351007a00fc1d74a7780b605b2536c041007e1dca534c62b072529963e98a27102928960f78a2494c308346114a5d8ce21a94513805e94b3363c66d85010c5a18cc43380e30eae08c411c83af164929560678a5387020dfc170822a949f15fc2bb867109da1872511ca2310f929363298a4b8f0621e251dc57f097528be3298a298f1e21e2513c7d305b61f6a512c2d70451288e3448b329443082c60e4a1f8e2a345a50ec7151a29008653880209437298450e4a1994ba286a50bca531431285653b8a16941f29d450a49e594f2283a4f1ca6d13c9276652c89e293af293c4ec49d39496275a4e8ca6913a526de53289d092f729344db407794aa25ea01dc463190100ae015803a805f00bc68c405180560142026c02b0099013e015804e808f01e4023404980f20122023c033008d012601980488033006403b4017802e01da00ac01500ed00865508020943b2a4c0104a1b951e008250cca870041285e5548020942b2a940104a0f955600824f2ca9d0041278e545802093b32a0c01049d794fe00824e9ca990041274654a8020936f2a04010497b95120082036c06d004101ae035802080830104010403f807e008201dc03b004101be0378020807b00f4010405792f6015a006c97b0019019e4ec8066934727644d1491b93b2246a47ec9d911f9236650788d8917f283c45f49a1941e2682488ca23122122f651188bc924f288c49348f9944623e2478ca2311e1234651188d08e1328a43844921945224824ceca29133924f6514893c91df28a4477491f944e247a4baca2712e924ee513893a9253289c4944981944a2602473ca2511cd0276512809c936b28bc50c44ad945e12b2475ca2f11d526ce51789d292d328bc4b4497f947625fa487ca3b121d239651d88e492fb28ec4e8418792fa061a4b6c97d12d924164be890491bb278c46e49b193c6275a0f5ca1503d521b6510886c935f287c4364981943621b24bfca1710d9248e50e886c8e1327943844603936a180a490c9b10c05247e4d78602923b26dc30149119366180a256c9810959))) (q (q (ReplayFast.packedGroup 6 0x310461a8e191e8e0da41fb83f5193a22444498203011a0bd4362815712162434478893f01860a843da8981122200145618c829feb198c19784231b9a21fc34c8c3715863fd47fb41a19fa226a447881a09feb29cc7fa4ff7912628fc51e8a43120225344b489e1186a0da41fb88bb117e02347e889a911e6068603281a90342030c3788123008a177a64acc9514be3d745244ff595463fb27f9cfd50186055c1b681a9040618cc31784a511793dfe7518a31145625344b38f7e9fe32ad452d8663065e108c7f88893147e28f44a6895918d225a41c88dcd07ee06a434c8fd09fe32a3455a8a5b0cc60cbc35f8fed19062d546348ad30ca23e9a7f7cea3194a3a5a641c6c30d8a0cbc2118fed146228ac4a6896718820da41fb83f5112202c46414fed8d861b1419784231b9a21fc34c8c371176236c5df8a071fda224451f8a3d129a25a47e883f69fdb0cbc211881f05ea0fd43f5896b129a298261bc32f186d3c8e79180c29fd728d44f086ec9ea31a647a8408b8c96022a7e4c8f71f922efc66d85bf1fd318cc316809701e53f9e5dd887e9fcb22ec4958bbe9c7320645c94d0396c2340c106836d015a187a034c3b307762d847e58cdb132a253422b8b2715be3df422c845b08a20cbc2118dcd1d4621fc34186991c7227744ed8969188201a44474e3987762b7c5618aa314e62d8471c8655169e3f8447788bb1f323f8e104836c9fc324545df81d31fbf176c3784e3996c20eec56f8ac3154629d453983b301162dc4681820d0fd20db445d88bf122a2efc47981d3018617f471c4d0396c22b0c5518a7317123f7c7ed80ad0c3a2d3c1b684bd041209a445d85390bb62efa045c1010756340c1d7834906961874257803e80d30fac211887f0fba373434c86831d462d847e58cdb129a115c5938adf1efa2b0c5518ac514ea29cc22c845b08a20cbc40b88d517363f845b8808b171201a438686550faa1f4c0288295144a15f41fd87490296186433d86e5038a075c09f408b841a1fa41b688bb117e2efc47985bf0186022c319406996c22b1453a8b891fbe1c3403480d3019218743ea8a0f09d20aac02f4fe19eba040436a86d107560ebc43783490faa0c147c04fcb88ae2c9c56f8f7d15862a8c5628a7308b2116c2288663065e108c1f5896b146228fc7028fc91b9a21fc4478fcb0d061a643ee881711aa22ec5cd82c70fd20fec5c4814b02ae1c34034867b0cfe02243ea85cd141e07d415883af01fa005a7bec6b70d7e3d745b8456188b2116c19784230d8622344718bbf117a22ec7be85610fc61c143db492f8c92195c56a492b8d863e5464686991e2a1bc23a8c7b105411c2622c845b11b22efc4868dcd0d32108c43f8ea308b2116c19788bb11aa082416387e9059a0fec0ab809b000e00244bf87090ea209aa27bcb1915a63f045aa411d958624ac518894d146a27845158c4112ce28cc5028d8f19b6265449a811c848b139c3a5411d88460cbc1b4845707d62c9c08e869b1d2e05f456f86ed07963eca08ecb6108463864101832f06d23d1c61a8663023a1a0c34c84f6823b115c5938aa308b2116c19784231f2a236403388e3177e2464497894711763df43f18fe10dda223c0e9811d10320c4c122826e9fc32a8c35b86bf111a2dc47ae8adf016222f438285610f6d24ae6e68ea30d061a64561892b129a265466d84f69fbf187c5b044f795860cbc61a8f47117e23cc2118369015a22ec530845908b62d845518b89177e1b0c30f8623097a139c5a785db1f3202c40228fd909ee14ca7cccb6101862b7c048808b0c9618bc5b8492b985e2a8c3318fdd129e231c51f896b084621fc3ee8dcd0d321a0c751845908ae116c1f58b6114ea2c9c7cc888f102e23545cd892b05821fa45c4870d00d221c43ea8349069601b415b492b947e223c40b896b0fba116422b845b0cc60cbc45d8bbf196e2e4c38987d5052a24ac1fd4f9988b2116c19784230d6e1b0c5df88bb058e3e641fd4fdd947e25ac6e686991d46116422d832f084638647a38fd1040622ec46d83fb177e250436182a111aa223a7edc4e70c393f6670c8f471faf080c5e94fd58bfa024c3174fd389c21872495c8bb11b622fc4958945177e281c4868cb702ae0c4c3f58007041a09141354fd1865e3d1c1b488bf011a3f3e48681569f9b001c00586029f9328fc4ef89151f922efa7e5ca3f13be243448388d912261b0c7e4cc8d03a61bc27e3c1a50dd93f161978a31145625344c0896707ee0fd40f487b50542014c1048157016e0db261bcf47058e30dc4a44fc3817e0db27e0c6511eb53efe36186c515ee3ef633186951b9a28c44a689bd065e108c6618aa315862efc4848fb902ae02fc1b6860d1f77080c4a84fb98bee02dc3064c7f8d9a31fa7dbc5bf0c593ed63668cdd196d3ece53a84510d6e1afc4468b7102020eac1d7864506920d2c53c823109ea14743ac8b929f071a546e68a3513c228ac6208a31129a26f422c845b065e108c70c8f831e8e30d41b48203016e2a8c56184c51f2b1b0c7ca44c591be13145df4fb18efe326a262cd35098a22e27d7c5170c893eb637e86fb1171343e35f8f8692a317d42fb88b88dd3254448188c9129e265c5f880bd008a133c7cb8d0f0dd214e27d5c4bd0e8d3ea60fa82b69f4f255c51e8391112631660718c589f4b17c45ba4fa38692) (ReplayFast.packedGroup 6 0x2dec32b83e50d123e0c6e6845108b6115c22c8a3114562c946208e8b111e21e45b785f9097e054c5a68b8714b21c22133c8b104cd281e6e685399b621baa133c32f07763fbc2118a9f14de2afc5bd86891f06373422d8459146228ac51a894d12fa31044f0836918463d1c05882031fd900ce00288b1186e108c0198539147e28f44a68d8f18d23734751887f0d061a641978a6f157e2b7432b83e50c3e02b420f836906da236c133820d140e2e1c3f58d4d10f21c263bb8b908a7322c454f8eaf1f1e22c444788171126114475783eb158229c45928add0a722dbc7ae808b02023e7c1d58b9110de206452e8b988a733abc5928add0cae21e4449845908b61144211832f097e01445a685391c12253466d8a5917221ddc5c3820d06da02b40a2862101c612f431788670e5514e656e8abf14de108c4ef8a311c0a3f847a88dcd10fe22ec34182c10fd2187c30e8b8701a613a43998a46897f195c55f8a6f1126116422d8605065e14ac5258a2917222e1c65b820d0dee3fe446f8985097e28c470489811b461cac2fd87e709a512fe2118dcd1d4621fc34c87e91a6900ce33180051162181461b8423065e0eec7f784bf147e28f4521894d18d225a44f08c23186a0da47a38dcd006621fc10180ad01621a0c34c845b08b238a47908fd11a6a0fec49d8751136a2a7c5b785fb1fb112fe00288b1153e001461b88b10cc6223c7578893065e0eec7f7842314de2afc59283cd1f662d340228709129a265461183691fee080c0588ff9117234dc25f85dd0a711c264b58a311fba253c4a488c7132e3fdc3844fb38ca629345148a9f08460cbc5378abf17222e1c65b8e271ff21f9c3f488ba9f330f945254f7d8be218b2525c659149536be08086511b5d2f1e3268bc69ef325f44ed4d37877634dc7a388ba9a17171406c4d039daa19fa20fc32f083e3f8a61bc4ab00092f9e3298fda958b38a4805867a94eb22c45d144ab916205d64568ba280d3404433c4005a0022bdc00283b307760ed4593806916c205d45be84ab1f0505d634a8dcd146a27845158c4112ce28c46c7894d137a108c1978175112622441fb83f5190a1b1417a8fbc82eb2b7c5618aa314e60cbc1f5845b08b23ecc0be8f9506da18347dd8ff880d32bdc800887b000a0ed41dd88b3084606840348f011b9a28c45158a35129a259c6208174823b1fb43a1406995ee400400283b50776068430283b308460cbc08e8a3f147a253466d8c6912d2373475186830d3201a47fe8c3707ed01a68008af7000a047451e8c690c0a01a208ecaf7200221ec00283b5077606844598423023a37345188a2b146a25344b3817593c2224c22c845b111e2b0c5518ac514ea0cbc0be8f950dda0db47fc88df0402080c104820d127a244c5c481d302e605d41fd82a110323de45c9411da0022bdc00283b5164e0eec56f83b30d062f9c5b8869b0d320684449845908b6223c3028ac3154629cc211832f1f963f244a6899519b623bc45d820906da3e64681400595ee108c19780051efa2d8468586951b9a28ac4b38c4107ee0fd4448811d112500165618aa314e62bdc211832f000a2df478086bb1f06373422d8459146228ac51a894d12fa31044f08c2306d23d1c1018ff302f9047617a8fbe800b181408e893f0c0a04740025021869621c280ac68b2029407e5cd86f9171130c66188752a03b1744371501b8692406638d8870a02f0d245fd501582a219a2809c0450a6940460e0867ea01f09643b9500d84a60ea2805c18b014200b2804c18b0c45401e5928f5d16dd40163bc8c9aa0071fcc4444d37865e108469b407980fe01ec03c86f3024a24044ef4f9f82020eac1d78e450696096453c8f9f0a3a314a800cba71fff22bc5d04ffd884a21fc16383f49ff720847364ff988b611645df4ff7991a16fc29b4ff58fd2288279ec3351e793c2e449845908b6220443e86eb1f2a10942c88bd882a728c4515897d0cd2199c0a983f30b763c2c4c04aaf8b32076a4ebcaaf002a006400b89d69ecf045c3764e8b82020ebc1d5834906963d9c53c49198d2a3a2a255c45908b60cbc5b08b7d1e022a8c56185f30d7637345188a2b146a26044be8c4113c2199c334888f0b761ecc2558151118223644d289190ad2074c2c486ee9e1f1c2c402417d9e423e5437688df02fa3c3a7f9cfef01623fb635d8f950dd62efc45d88b90b1217fc3334f838d121aec6e68f7f99ca224a685c6951b9a28ac6208d0b11253df67c18b60812706a40498156992b176c27e85368a67176c27e85329927005c4bd4c378cc62c9c5398aa315862b7c46b88bf11e224345f38ff316e12f9e5628a751eba022c36a86d108d63892373c017141d06865938f7d15bd00ce49f832f0846373443f8699186e00cc4498a3f147a290c480894d12d2278461a836907ee023479088bb0342235a019cdcd0d060cbc21186bf006630bc0918ab1156e19247148fa7015a2f9a091c6c5084621fc61b8dcd0d3224fc1978fed117e000401a8a85121a0e440ab895712d20fda019cdcd0dce1afc35b8683065e108c64a803300f22adc7ae8e29182a2ab405680e31926048a019cdcd0dce1afc36286b7084621fc61b8699127e0cbc7f688bf000200d40198a91121a3d740ab8a7d07ee048c480896a927f0cbc2118f7e800b198c19784231fea28c4515894d12ce)) (q (ReplayFast.packedGroup 6 0xf2c0808c7aa1430c2c12e4a2d8dea1d542098a2d13e9427e186825ca13b06cc4bb509b867217dc4da45b38de616cc2ef509981da3e1a84bc68d110142562f9868d0c19424e159841aa12316f43a9508f860a1f527ebc2b308f2106a104c2091fad423636684fd0c59422e0a28149211306dc08950878f0a21e2842c4c91179420e35c8d7c9af717cc69986c71af51ba605e86e8a10308e4744c5011d1131261068c48a0ff096c3b9507d903a237a1c8c45f072206c4449507b8fce3dcc2c9887c81d3117c0748390a0f31aec449866908a225c60a58414885f10bc45f8970a0ef22bc01050758dee387a23fc38108fe0e0a839c49d0acd3f1e3608fc6a0e303c4317506f917e25c4216506d82d219ea835c437082541a62188412a0930c0c0424e9988b63a6281fc24f06360c42009d03f0cf50046126846b075d003e0098011001e4124507506785661f52390cc690e4221f2832c8271f611c8662389b50e42182a831c1c70382105a830c3270525417e7b28925042141763b5876f1066096a82dc6fb0dfa22d2374c20d0dd20daa624c4cf183e0dac4338c48a0b31e540104e239c463dca82bc6951b994156328905387ca21e253fca7f06d14146518887e9ae317c405e8d711af9342e2ac8d0b0ab9413e4dd86eca09b1e0c29040eb8eae03ac7ab504b89a213245e95049801e0044009904791620082822c97f1455410e2f88d7d17d234c26f5c6ff1bd5410641d8ee2a07f173433f4d63841e358a81ec7f70fea017a81dc2390e020e4c07788bca0730f7c81bc0d506fd204e02d8059102537a66f48756a06b14142838bc0a0671134227805ea063058c33f502f895e14a2816c18f083140ae20a82d9083540a617881e7053d409e6de8419060e3a92812c2250e893ece37a8fb30e4d408e704894d0e5240464348366a01b162c2695007844a1fdc3fa837d0702065c02f50058dfa0cc44c04bd1840e2f426f1c2311bc53dbe3898f6e9fef10a47f9c7e910fd3fc637e833113693fbe1e383a89fdb192431e4fe387ae33027f0c1bd02153f761c882f707253f6612883d1051d3f46058833306d131de30f8621033631da60bcef9182d3f2e02585589f931cf439f85ac9dc721bc7714fc589c60bd27e1c017003200f27dfc8270ed93ef632185d10bdd3eee2e985ee9f6712f430e4ddb89d2376a7cfc5f30cd13e3e0f082c305413d9e0f282128f5b25ac51f83f50f5a22427a3ca2b12fa199a4b6c96d146d3c3e46489ae9d1714fc25784ec9b63363c66d8c36989331243074d3797e2248a636c20d04d9201e4038c6c9a5b00e401a8630919f237c467804685d709c413682eb0625329637f89b49907015c4d64421865e10847e14a8d8e16401249fca8d116224fa61bc501186b1d4c433862c927f24fc5864ac58d362b062138880956f0d248064ab593be38147a88d349563336c4de8f87022e35aa556c88f152328fc52189bd19b627846b58f671f0d2a3649f8b0e859309bc13682c906252a163f2887e94fb1c0c11a875494f712c4538c59b09d9296e33d8a59a016188a523c7791e1d24fe0028750925f3fac6e6475197521c264588ba48a63278437744f991a2235a27bc5f30c15128627c8122883f139c17ac6470c3907a6176826e80ff07a43a840338cb228a2002c005006601e64588af4806730dc002803300fe22c47c18423065e01e420f86b70d8a1b0c35f84f70d2a37345188a2b18d2256462088910a620bd45568ab7094219441da8fa68a6300d401b8a7d15220e5c7e08a8485eb0cbc515896707ea0bd41fb8a31129a14c403388d9177e25044868fc50bee25440ab82031f8513de03c841f0d7e1adc7c18b5709ee0ed449f8ff0883f224c51e8c690e1105f63a287490f1e13aa03cc423065e107c44980790d2a05f4495cca51b9901e61dd8079065e3fbc7c18a5b151a320a20fc32f084628fc4a68b5f02fb0eec696407f916201fc0be841e89432ab45588fc1156d107e22b86b70d7e09a65928add1f822dba0bec423065e0eec03c817d151a1a5405e8dcd04cf32941b44079956a1a5405e807882fb0cbc1dd8fef0d76108c2b08dcd146228cc515894d140a259c2988c2306d23d1c133407f925e291c54f8709146a27845158c411462253422c845b00fe05f420f407f8e1228d44f0807f14563104447832f084628c44a68531132a26f42b08b5f1256015405f836d04d2080c1068a5909423e547fc44a1937a26144a889810942184252ccff70c1a25447fc492b865e108c4a6853108b2116c4958dd90dd9291e3848a3513c228ac6208a31153e291a03fcab50d2a01fa523c423065e25341b4845908b605f62b0817c925f108c19783bb0e1228c44a68369017a2d7a384cdcd0ac31a545af44bf904213fc53d8cb682a7139c31041238bf618b2019c005186e22c401986bb16f622c40a985610d7e24bc35d86b7065e29bc55f8add16de12fc7ae83b5024631a47d345618d7e1adc22b84be8a630094013836c897f401c56e41539162054a133c0b1040615820a9c32f07763fbc08a86bf0d861aec35b8a9f14de2afc5608a7116de320c324863d182a115c7fc84f5164a0f340838879158a1a0c35086a51b9a00b402f8a310c420b044ca84bd0a7e22ec5a685dd0a6101fe03f807b0ddd00ce0028c370066099c45883eb153e29bc55f8a7115ba) (ReplayFast.packedGroup 6 0x1644580049bb300dc7ab456d8ada448a6b8c3b71ae101ee03d8dd8950312cc5404ddb8ffe376a772c5d51dc9357637f8d5ca1ff20cc87f4eeb8e2e3baa88bc71b222d00461e48010a01b1274806407f858e01fa798c70f1e613ea61828fa8a30b172c8c2513d8e6e44f286cc1ef21b13f860528fe0a3ff15642e2855ca3fb354c00b801500322742682cd0523f5431605290c4a3f7354c00a8019002e29b28fccaf704a22e4a8fbc0c9015532466a98c909f03005c7c051f587a600ca35ec6bd0c5947ce2738622a3e30cfc1e0846f075147be22b8f04a3db1074056837ea3d7006c10f8e34a3d302b430951e7869a21c28f2cac51e55478e35d86890dd547866238d76a3bf388433c51dd86ee21c28edc3411995476635f91d78c6647566168c9ca3a70cfc08083c50759474608083cb1e35473e00d802ca39b0cfc71a9163003644728e5c42314fd0da605e83b706d147262708622a38f0f8c14851bb8f2246ea8e2c6c3196d470e06a91c187b60e028dfc42310fd46f61ea837ca377195c8dcc3e710f146de1a78870a36b0d1c66551b383ee096a534ca691af9450637b9140a36307bc115443d887a2222281c8bd0a061d4a8d7c0ad070946b615a87d4a35709241d451a98036037a8d3c3db0caa035475a51a5803607b471a51a3867e2f928d0c32d0725340637e81df0e5120be4178d00a33f10dc444519d9046466e44882f723293fce2128ff29ed30ed47b45199803a00b2746ce8d0c15465e6dc889093931afc2f8869513913f7e3618fdea32b1bdc3aa51938d76223a8c8c33f1fdd463e3ef86f91a821ca48c6c41d04020df28c5c1ed045546262078870a30f0a4c14881ed045d461625a852297df1afc5f7895d1de9460e2fc86c71a5d2a062708a80a303212c3ea517f912645f60d7862ea2f71a7c44044cb8d3a132c3054f1b87563c6c1d751798cce21f42af87dd0fa545de0718936a2eb0f247244fb78b823eda63fccd7188231fa8b9c21f070545c64118890a2df28fc51e89bd18d233bc305516d994642528b5c68d09ed45a6100826ca2cf15fc33c5165856e1f6a5d9c77b1765458e1c0809f1c6945860e786eca2bf12dc291515d896e14a28adc481111145661d8827f0755455e0b58418a2ab1f7c39451538fce21f28a8c1070c89453e43783c90755320e64185dea29b26a42ef514b8d1a21f28a4c6bf1189451e43e88171b6d451625984f0a28705ac33f51418d2a2ef62678bbca27f12cc276513d8966439289dc9b512ae2fba89cca3d226f31a473b51358bf23c5c85751339cf6096a898c0a710e144be449845118ad44b6118876ea25705240a3809f022533be25e8cef10f944a640b8770a24f035430f51258e5621a41b5502f8ab640bc2ae51238fea137c3e985d309754486231911f03162f3288fc3c106fd43ce3bd90f28897112c3fd4a6990d629a2538cbb914e144761d690a10755446e0cc85ed2233007406d5117856a1f62887c38106fa065c887511586820df4889c4390876017a888c3430e220e041be87450e8e065c2d4910f85ca017a886c34d069e285a61ac785188903ae4f98cd7186a18b4319882110ce17ec2fe80ea986b27cc66b8c34a21726c452151098e221d22883c6d502ce19ea882c6490c39440e2d5819b00bd3d862ff8f60a20306240b74f0d9366199c7cf88930b7606ac046817705f623644718bbf121a22f47d68155067626d20bdc66f0cce06ac0bd8f0ca1ff1e0487ec24f0ed9352e3f38d4aa1f7108c214846112ea34d287ccf510dd61bb42ed817f17b143de1a1834521bd43d61a28713068629b419f83411dc6167c25884b50ed61dcc12d8ddd21e71e0440a50f18052009c39750ef80ae28243f55075865a41d2876c1970059305e2a785ec8247126c091400f801e305a819c00f20653f0e0078fc2900f003c403503d801e40f2803c00f200d31de0078c768117003c0454f9b801e3e6a7c0c00f1f013bbe0078eee9dd3003c7744939801e24e2036c00f00d934560078d149dcf003c7734a5d801e2972035c00f00d500f6007803c94f3003c53c406f801e01ba01fc00f007d3b760078edc8083003c0204a6d801e29b277dc00f1df538ee0078e3a901b003c4064eab801e3aaa71ac00f1c69200e00788028893003c2244bdf801e2f7a608c00f18212f860078be080bf003c02f4bdb801e2f6a3fdc00f0ff52f760078bdca1d70cb44bf50e98276125a873c19b031e105a872c5a909d9438e45286e2a1c31b1c44750df801e192476e50dd831a05b286dc2bf05cd436616b82b6a1af0dfc1c183dd0455435635f86ea97a313442648bd0a1a318c42de862e9443307451090d085df08dc1778754a1a7082c868c20517a53b261e484631d91433e103833106d543361e483aea19702f462450c982120eaa495c92b1845431e389883d20cd43160de810c989b1e0464f4c49899e313462450c38a0243062fc86b90c5942fe36a8640a17b148c32242cd808a0b3285dc88b127d1b363668cb6a11f0974186908ea173125c43188b2a16717e48594c49841a31244348c1ea16f206444850b589861bec3954ce981c633a2859c6c70c5d0b3627d853484e30b3413850b181c611441d550af8d8e224a856c5f90d7218ba855c6951aed3f663c28fd8a15319e4853c5d50fa5069e0d281a71125429642a88a0a147)))) (q (q (ReplayFast.packedGroup 6 0x4d06185825aa67f34ac2ab533b8dba4cea99ec0fb01554cee36d8f80a56f1c2c95b533983820d1c20d8ead05b20ae299bc03f07614cd621191bf12da0fda999c34900d54cc63428d30a65f04041e583aea4a7191c929532d849a0ec2995c621151600b2994c623025a1872993c6830c394c963c3851117954c8e18d8288a64303f41d7531f8afe1f4a984c51d00814bb69729315007938f628f8e3d08ea11dc9765305a60a4c2298ed1230edd2ece3858bb2a63721543b953198e2e1dcc4188833002d4c5e084846d07614c0628f846d08d64c0298ac51d0ee54c4e1e492d0a623118c20a530f84a20f243c0930aa61b041c972530ba40a45d2984c1c70baa0c3c983c01500322792982c5d5038e0c3c00b530388da324419f83c108d63f0c1d65301802e4bca97fc83d10763f0a97ec83110663f0a97dc92711ad4be62bf9272a5ef48ec20952f5867e0f0c72452f38a3a147c00a8040a5e3006400a801714354bbe19f83c325a14bb695291fb0eba1912975c2591f361912974c19901b54b9e19f83c3241d4b9638b8715007938d671a80db00b208aa971c76d04b23412970c2dd01094b7e2e28520a5bb087c1c04fc987020dfc5298fc925954b6e113910f0e914b66289863e9ae30d141a189e4885f410c6cb8d710d2a1a5c349820f085d4b5e3eb87d303fa0ada83ec81f20f94b561e58c7a9bdb20646f652d381a20dfa968c25107594b3e346866ca59b218c42d82e6a5971114221805ea59338a488281970b52017a963c67b0cf2058c2bb805e9d5310fc7544c438f36194c1e8887894c3310c53052c587fa0fe419d833d084e10945e952c384321d1a960c819118a353295fc21706f93cde3b68f370edd4af61588016a5771dcc3b687790a414ae621a843300bd4ade3bc8d048883110495ac43f00bd301637c8d410fbe3012959c46307514ac61548412a55f103493652ad905620b400a4c9399261c6438d897a99271f4c3ec83091056324a6a9c68516f9112e6a9844aa207354c881510f9aa6443a88acd53222944466a99110801f354c00750339aa640ca403cd53100d40f66a9903ca00f354c8034c779aa631da7cdcd531f353bbe6a98eee9dd3354c77449399aa624e2773cd531dcd005e6a98016802b354c00a40199aa6006277fcd531dfd38ee6a98e3a901b354c4064e3d9aa638f2755cd531d55287e6a98a1e9007354c40144499aa611225efcd5317bd00c66a980309823354c608404d9aa60132027cd53009d300e6a98c0280bf354c02f4bdb9aa62f6a3fdcd530ff52f766a98bdca5570b4c83752a98bea17dc5e152a78efe20c428a8770a54b354c7c080150032005c0208770a547354c35286a100bd4a863258620a53f03540ca861ea51f0f1494751558df2455294ec2e1045d4a6e1e78f48a5331c3c3888a0e8dcf354c00c86e69c4b354c36b86d91c494a5e3ef8bbca52b354c71d8810a52716a42d58622a523354c11290250e8e16a488751139aa6444a947cd53001e40da946c2e505c60e12945c0d107ae0202944cd530f06155c2a9865900994a1e6a987fb0fa94a1631e86450c9e042a941cd5300be2f7c2b986789927354c00c8c92a40b354c1d6876f240a1db2940c18f243549fe04f810a9d5b071c756453789fe176c29b496f876a08e437b820d0e56279c4f889f312aa232c4a991950eae0e3c1c982ef04d60d9c1b585bf035e0b2c0c088df12dd49f6437876f153a49ee186825aa4f3007400d84f100ba08ba93bcd91232949d6350867ea4e71f643e98309056d49c66a98017002a006403b526f8fa61f5c38d926d860e0ada935c19906fd49a66a984e71fb61d0c3a38a8b0b560b8c02f526791622c32932c5cb096a1602931c01f0af60ae2930c7850ed930ae3c38c2aa4bf041c1d84eed84323bb292ec01d0219486e0de921aa4b7071c92a52598eea1db292bc6f91a821f7c706881f0e52352c0c282cf11761b145df5255837e19ea929c5130c7949461f78668a4031e649004cdf8be2337a927c23123294936082806aa497070c0554c838d2a1afc6c185f1147e28f452189bd19b631a44f08d771ad618b443e888121aa13440c085070fd2320a924c3e71d692abe2e18aaea48f28f45e4524588ae0cd41cb52439b6e21f2920c1c7075548fe1268d1a813302640aa523d95621bb291dc2950f7148e63269184a46f092c1475235820a059c055523384b21db2918cdb71c1948be1708412a45b140466ac81919a92846620897d1126223c33382fb0b762842915c259079a0ea2767c6f91d9d48a657f833515f9489e2ce8582a44b17c4911d04510f9488659a820d15cd487e3408679031e05b290ec0590d69486e052816c9f87354c00a8fc297ab17d41038bd4a43348543408679031e485e2d186b4a42b170c2cc80d8a42734ac3408679031e48462d386b4a41f09341d4520d9aa6005c00c80151429482e29492098ab2156c2d084f0a40f1f743e98ecaa40b070c601520380960a4a900c04b0521448e1868f819aa63e02253c867094d434e1a990d29da3099485d46e987761ba2002c353000915b638c856c9ae30cb46b84e118f4e3b426b1c3b71c212a263f08d62908f0d2c54448459aa6062c02f46b1908a01d442346af8d5e016c35850fb885643ea869c265127d2ef637b8bbca06b009c8694bd1804e2f427abc0392069) (q (ReplayFast.packedGroup 6 0x4fdc9f8540d8f0a41fa9fcc6b7097a4fe4277540b802a0082a04c2bb1f924fd4a028d2b0f2a13bc259867f280f102c4385405979e11449ff9376979f34ac54a8bcf003200542779403a0b21b9a9facfc91a560aec33f816b081601b49e9c4b310e14e8e9e993a29f930aec9fa8fc927df22bc4568ba0a73f0cfc6834fc99a562a549f68451280611f49cf93ef278a19e49ff83cd0f2a1e6c9e5833f1f91500e6958bcf14ef19fc00c801514ee13c2a00c93f165d4ffe35b8ba911264ff651e8c6916c22e245cd8d45174d4fee86e8888a7eb34ac33f93f50cf14fe63c193f78f364f6a9e2c0a127894fd603893ef0aa2153c03a8483113a11ac242848b0dca190c0528fe1278a05229f8cb8f27e2224c51f8a3d1c1231a45d18ecb27554fce765887ea7e32e345b28b5317562e5c76c91409da73b4c5d553ef89de13cc00e8a76a7db15342d084f2890714fc25784ee8577120c15d925b27b94fa610d82e6a7bf2e245d48b9b112632bc8aa44838576120c92d8017060e0c3c9ef87110e7e1f549f48e210cf221cc9f6508197222bd45a68b2515ba42045b753ed9922005c183871103fe0d0c44e93eba78e1e345d053e78c6a14829efd3df27cd4fa600d93e8a7cf01c4241801b27ce153c9f4c61f278a4d7a9f3c071003e006c276805b02da4d7a9f2ccb127c31cbc5c353df8e364f5a241c2bb003e120c9ef87110e7e4f849f2801702d2071c33e8e210aee0ad427587d50ef21e2c42553e5869a0c2c9f1c2af03fd4f8623c847b002d4f7e24182bb1a5619e40e393dd88ca005a9edcb8f174a2bbc4498a3f1c121c9c9eacecb17452e1644484010cfd2bbe5778b83170a2c7c9d3d0b71a0736447014483803e006c241873309e234ac02d8d030cf1120e15d93a709061cfc3c9878f27aa38849eb8017038e4f5c92a8016a7b3121c44953d7861e0c1c3ea53d58cf2071c00b8c91060e07fc1a18471278d32fe4b48cbe8907007c2788d2b00b6120a9e9c9e71882224c5d453a7803e13ac02d859b0907120c54ac1c7037e19f2241c01b15290aee24182bb274e153c039801b00264f1430f53cd86924edc06b821b00bd4f160c5816ca74f120c9d393cd27894f463c493cf8f224f2a9e6c07300ea405c23e53cb927e2cea9e4c93f167d4f1e49f8b3ca78b01cc241801f003613b402d816d00254e9e15d848300e6006c009816d03164e9a9e1c54f0c3d4f061978cbea74f187c455887317410aee00f93a70e221cfc15d856f02fa13ac9dfc78b17414ef60a281470322037a9ddc6ff0ea94ebe5af93ad8be22dba15dd3a70e7e1c44241807500e6007c00d8bcf08fa0d249d793ad02fa016c02e816d0cfa1adc2ea87d3057607fc118878927214eb69d68ba0a773112444453b7a5964ed61e0837ca7672cc42f88b2ea763153c29f863ca75f0d2439f871100ea007c75e877904ae13ac0ff805d05754eb60398483274e007c00d878b274a13aa9d5c72710fa4ea634a8b58a74f120c0398d2b0036007c27893a580b62a529cfcd2b0cfd35d69cf8ba889070d345fd84831162004c2008d750b9a11a45d486b708a2224c51f8e09111212f488b93a397362e247678ba6a7430f5c81b4d758906004c2008163081a19e42b7805f069a0c946ba82e6a73f2e6c5c48b93174e42dc6578e10a7074de44484e399c722e6a9bccb8510322e0a553c3831fc6036a241c34d17f60d349c1937926ea004c200888902c61034234801b097a2a9c36885cd222e4e6c2a7855109c6187c241805ea73b08e4960539b958e2e8a9ccc3dd257d33561ee837c958f3b2c5d28b9117322e1c5b7938b19a92a9e1a6938326f2004c2008163081a007c00d86790ade172c276805f1fda153c2a8861f090735d4241496f97162a9c5638b9515f22ca4588832d12dd4e5e5d586bf16e54e5635f8b6a890f2e9435f8b6e890701cc1738483090e118c689912b00594de69c49378a7272dbc6f5cba517222e649c588191bd54e465d28b9125822e629c5cb910a022d32130c26103fd4de69c18469003e12f42788d2b09de168429f87830f364de49c54b8f971e2e1437f8b82a6f31b4488b867f08021adc8f386f511122e8c765845126f2118c9c68893147e38246c78727170a2e0c5778e03163d4e3e5d58b9d25822e529c6d38d16e94e0e9c49382a71b42ac5b2538ba22e1ac42eb53898e22479a9c1c013081a10049c1856f02c6017c1a693750f3e08549c253878d7e2dc29c2c32105cd4e0e0098401111211a425e91170cf22e8c22886b71d962e945cc8b870df24e064498caf0e4d4dfe8558b6ea6fb0df41c183db01b54dee38b91e6a6f326e44df8c4117e2224c76953779a5619e29bac71710e14dce2d084eaa6e30d04805536f838606f420d536d837a0294089536b8d4a38a29b4c1491d06014222ac78b1009114e2298455177d4d9e112936587aa0e129b1c70b0c8619042e8915e903708dc40d8754a60f005c9835361864e1e041484bd5983e3ee43098bd50c1529a64e3895714d14d7e0098e210cfd4d7626b85570b3212ea969c05f25964b4a91bc217246d4d6e2d392caa6b30cf44bf535790e20d0c1a28040a6ab21bc1c05353817a2bf29a8c1050c894d3e385877b0432303a9a6c34506864c229a5c64b224d4d261108384a68f0354950534581f619129a1c70b0ef61db2793c1511e4d) (ReplayFast.packedGroup 6 0xe1410d8020a83324fc59c8b35167e1f7c6ce5403a8a20aec2d38a95288e1a8c30d8451097a5154a018d7516761e1c49f92cb28ae50647055403952a515426c94470576514430d8799278e500ca2bd38308f9500e2d392cb2806511488f5455857647f62d38a7b23fa13b2a28c2bb00ea38848fe9450a8a736745d1545185762a542d3944725461a8c25e84ed28a21e543cd8301060e120424282e72796086c52a806ca8a311445d0877f1ae9513e03a847ca89b18fc90d8680a897007425890dea88f22a4a21544586920d2c037544391562e82538d3d514e1500e9c18e21002a437a9c1c073037e38843404a95a7de2a52982c9ef11922d846bb8b70952b0aec2d384f30bd634ac3418451097a2a5498293ff0f2a1e0c5d193d51b394c1615d92f19a5617ac8fec01d21bf26dc3404d9d971e21f45188a2b1c123104769872727052a5600e89b7113a1a02538cc69142b21f45d149b7831e06fc0b642bb857626dc50a8a710e664f5c54a84e124b647f46ce941300de49543c487771096437a8fecd9d113e437e3ea840910e1367633d840b19952a564db8a710e664f5c50a82bb21be071ca098a950f1e136c5074a95a1be071c50a89b714e21ccc9eb8a95057650ac53b85d50032367492a50df936e29c450a82bb22ce2fcc33c942b0f16008282cd113070529c6a228a7124b62854a019443282626dc15d90df09b2416403786e6a1bf496ca0986b708a229ec53b867f102e1754982840d00321f644ec92550dea1c4c8fe8897147e363c66690df25e1511644e9402a887119450a5403a4b628544db82bb22ce2fcc33c806d00de500c53d4a9588d22852538ca15136e0aec6958a95228619e45388a77113e175400c84ef00de283c75fc7950f06212a53bc7d7081a19fa538c30f177201b250aca7114ee138415d925b136e1ccc9eb873f09d22854772801524e23afc23e89e5001e275c92a93c38f22001292ac015141d3afe53b925b136e29c439982bb0e7e1384274889d142b4f5c228867b0cf23afc0a5816d0afa01dc02c818d24da22243ea8a15102e226c23e89e5001e275c9e08969147a22426cec7891b3929de4db8a710e664f5c15d9255038e3b9400c8a770f1e071c00a8019141d49564db8a710e664f5c15d916714ee1e3c92a8a0f1d7f3afc00a4a77a856510c2754a71a88e0aec4db8a7724b65124a22801d002a004c2ea93c5278629c2a22d447057626dc53b925b288a512c2a784d9281e3452a25ca7b0cfe05b402d8059227e49caa22c2bb136e29dc92d889d289129c6538944509d9512633c867b14f64f149e15447857626dc53b925b00ea0c3c5c28bb914e201b42a7853f0c3e4f1404f867b184e22743724a779a562a545c28a770cf23b942ea9145288b01749374a779a5629daa21c05d24e52e161878f0324dd26de4db8b850e66501c9af54399b2242daa09c0150b9a450a8adcbf3179e19e25c2d15b17094fe69658da9868a36a2007c33f0782003c1be4b85970a26dc39f93f928721e243c893cb282611f403a8e2107b21204a1b5441973a2ca45ca8e0315f115862b08880a87f0cbc99a543d8c8a18f43288fe0a8732e144db943927d550ee3c693c6a8732e14a0993f908fa01d471089b70e7e120424294369bdb17c46f65437870a4f1433f53f9970a26dc39f93f927a2318e1e6833f18c550d698193caa7f34fe45d054338ef64f1aa18c84923f54fe64db8b8527f2504ca16878b0eea50be2289420a85b11ac3689410a857166c25884eaa853486c33e5427a76e0f042cd941b278a19f25c2c9b705762e14274935f28264f1423789b70e7e1ccc15d887101520d449659425890a0e125c2c4710e662e12a11d2cb07052e16a0984bd170a21c436b889f0da60cac00c8015241a47ec97889e313a2286434a85f10dfe3c3c6bb542197522e6c5a78b71172642dc280941f9b223572a0bd3b3166235f4567541380e6388454a5409961a001459d5405927e2d029fcc9b70e660aec5c2c8710cf619e40548bce936f0aec22884bd24b62e149af816b0802102c4448bcf0cf2119423489b727034f4c68a4fc98d6e3f224dbc6b70da24c1c00c920d13c64e044db51df88a23f2625e93a2979f3884258806e970b456c5c2925b05763f245e793f908fa477c92d93f908fa01d437288b3280a38a29fcd3f90d6e496c22884bd282650242a7861927460f34a0b941d8f0a4e6aa0bd3d5174a224c51f8e0927c20804a0b941b867e0e02a0bc93f2443488457f541388d6504ca0753f988d6496c22884bd28364fe46ba83cd282e153c9cd5417a82e187c71084b114f601bc3cd834b013e44729fcd3f90a9e19243ce541b967619e471084b114f601bc3c3941914aa24faa0cc3c12795505ea0b867ca45b2e245cd8ba7169e2dc45c987df2459505e9e2861ea7031be43ef9380a82b0f045295409a4b6501430f4bcf9f922e1422884bd28122f3aa09c46b0da21924a08c0150dcd5026a0488b11ae9503e3688019002a3b72a04c6b70efa4e8aa02d3c526bd4fe6320863d1f86041c28c8040a7eb14fc9fa53f79676472c58651df80ea477a9fac4af0a413f2644e8b85179f4d7c0df93c50cf2166c25893c309d92e167e48d2b170a2f3a9bbc22d05cd2f3e9fa8fc91a562a5424182bb08a212f45e7940528124ddc35b846327f2006425985d5281a))) (q (q (ReplayFast.packedGroup 6 0x1e343cc84eca84b1afc5b64ec59d8a2e829c1c6d11f854dde0e39382a4e321c41a7834d1db9416639988709d8b0aec1ff83a3254605042288ec50e7e1dd42318433064a0b9c1568ba917362bdc5c993a7164d3b1615d83ff0d460e8c951861b0282169c22884bd09da1dfc232846708660c947628341113e0b5c10d84191f4705ac5074ec59aea0ab476293769d130d341164e4188ee18f43688b2d802e503a573cb7316222ca46b18ae093af1b4c31e489f868241621ffc2bb028217ac2f687330e7e1e2c1d183fe88df4f5c15687d50fb215f442543ff91662f7c244839d10e10e8e2348140873b10241ff82e682830aec2d3839d0e661cfc1d193d708de49c460b889f0eee1e443c7817d00a2186c95189d708fa070c0dc8e412832050449f8b1515ce2d0457f8b2d166e2cc456782390d7e3a224ebc79127ae516c6f288711d8a3e8ca22834b00ee00144eb5271803e11c477281c70031437e33887d30baa212a60bc615182d227e23783a3073a1ccc9eb873f0576227c30d86a32546437c23e9419278e1e3445950dfa7ae37949e3945b1d8a0f24190887106960e84015828898e324fc938489f8e7e1ccc2d385ed0f262274a30847c913b4edc9e3446f87460e7439982bb113a22a4237489d8ce2227c3e94829967a3734587446f85760e8c1ce873327ae227435292a3105211bc2398ec510e20d446fd8c71002920a615d83a308e22274951861b073a139c39993d70b4e437c41494550f4920a61ce873307461cfc41487d505b2509286fcde50ef620e468b935720fd22761d1839d0e660aec9eb85a708e6229435a818f0d0215f4a08447f868a283a238c01d0afe437a1d1c39d0e7e1ccc15d85a708e20e8c270889d08fe50b40e386e5289e37949e8542d838e1b4400c942d17be11aca35542d8f221e2435a819903364f2c9f5c3d9070911fe44e839d0746136c23f942f073a0e8c23881c705761cfc3688019060e0c049f58bdf110e0b9a9f5c89d073a4fac15d839d074613842d386b50336066439f942488ff22741ce83a3095e11c4399877b08fe4f1c0e38df9289e1b9223fc1c70da2324400c830f0ee50e8e23881c705760e7439f873328d2139c30d8615113a11fc3bb83a30dca4f44a2783c728350e8e0e386d110e2148c32183a30bd20f94245936888ff2274a34839d09ce1144a199421113a0aeca34861b073a11c439f85a71742071c3c693c7285a4fe423f834300da11f2a19c89d073a11c40e387750ef650cc37293cb1bf2513aa19c39d0eea227423881c70e661b446489431061e1dcc9ab9432913b2274238546988e20aec1ce873f0e66169c2f6817d0f261e2c44e9468a8d711f42248489060e0b9aa34d3c710e20d0c1a28020a8cf2d8c2f88b72a8970d0c1a28edc88e30aeca258470a8cb3734586546387060df41e280daa86b2d8459e8b9b16e22e4c58785f11aee1bfc1978f0e952b28ac6208891175126de0cc819b070511c61ce873f057650d430d8471136e2e8454a93d0a89f01cca274b858786506a4dbc471057650d430d839d0e7e169c3c68789278e4fe423f89b706862e12238c4712869517e59880ed159d5156965936688e30aec951839d0e7e1ccc43884710912120417381fb057d50d61ce873f0e660aec2d385ed02fa4efa54ac47f152a0d0c01053b7867e4edaa01c1ff00d94bc658691fd9b9a2cea705c3c528352e165e78680952b0d1423f439d85762a5470581c70ce22e141ce8bb923bf175400c439d952a0aec7058671170a071c8fe92a31d8a186c33991df0b4e13b42a892f128061b9423e8d150baa51143eb80ab21b20b541ce83a727f20a249e55403838e1b5ca0552f1838e3b143ca8799113a1b9423e9445282a4f1a8fec5a70bd6451400f8ee50031382e8ef8a950576169c74591fd0a9e15442a692f10d4a186c35192a309b2500c705943517421e6ca2a807300e2070c0df8ebf1f1201ac055834527955156951847d061e3e24a2a83e5091644aaa1ad45b11661e6c3c19435061e3afc762857d288a0f34850868124360eb2a1acebb2869516e80d945a9d8b0aac00b871b1d89382e95187950f32382ca2f882d08fa06fc34087cb28c350649e3545fa5463e24242848b029251540358a55278d5156a2a847c9c17382c416882b08da49c400b893f28bb0cfca0a4e0b9d763e24a2d846b090a49c42408e0b127d516e0e181bf00d60d2c055540385762a548fe92f109b24a8c2a685a71d1622ac2398471280620fca2bc017281551569eb8b8500da04444378675015550666ef8d1700d5500e75d8f892815477e54a82bb0b4e3a2c8ef81c70ce21b445c280191f8613c461384eca3bf0aec2d38e8b23be153c31e51df8b4e13cc53d86a50c2a513254ac2bb0b4e3a2c3418451097a2a5430d86a3288e500c0e391df28aa1b9403a85d508fa22c41e6848128ae13643cd8783288a0dfca0c5457897a44fc43883a10ee64e6aa2ad1df2806071c15d9447152a4a8c35186150c36169c745868308a212f43688c910c863f0c187945508d6515c26c879b0f06506487b83d928b34b2c1bf54579d1644fc276877310e2007400f87a106a20f8c11092cb0709515645891dfa8061adca2382bb152a1a8c8ef5403a88e0aec54a92a30d46186c2d3868308a212f4a01945509b21e543cd878328320f649658a5528a3) (ReplayFast.packedGroup 6 0x1f548919403109551ee0c6947aa90b06ac0ab548387f60fdc17982a0a9030cd470f4b4396b62d546978b42a8fb51f4597547f8d2a2d52a3ec423160151ee6fd887084234bec1085479866a2c9a8fdc33513693bae8fd8eeb14d94ee62bb93b8a82f505c58a5477813e00f2a3ac3d5070151ce3e983090fb151c65928eaf167551b659b8eaf164151a62f584f11a56016c02e867f00d2486c76a801b0c86387437294618fae01d415b5415802e00829d8c21503fd4cb633c857d0c3e5124996933380e2212a956c16700d548a61a593329e072eec8df42a791420a9c33c4caf84420df242bccaf164520de1a19374860320dc9af8d750c3d0a9e2e78e20820b2e844578301097a22ac42b85a70bd6186c951942d278e0a9c42a93c728c23e24035834501564fe4a0a810504020b5c3ea86f528da29169c38ba8854f169ca16830110aa169c96584ed0bd64a8c30d8f89148a15f43388675054e1f5443793b1282a4e8408880ab141d291678187d71dc64364a11485791560c0452280690aee34ac53d942d0a9e48a442b87cf278e187c06b80cf2596017c9f4806aa4530c04522806914f6153c2bb942d1a5622ac30f93c701ae033c9144a4591560c040a084bd28d250b43cc832700b601742cd84ef23be19fca2986b71daa029430f801b255a49cc3eb86f5229e0a547d482b700ea1b94325804f28da080414483d51c562cf45d38b2717522c3c22b8eaf084629141fa546f88460feaa36cba9167a2e24593872b195e3abaa34c30128d220b4956882b002e283aa34c301280e14fc2a788ab28d2512430f94530afa51ac37292558c86027c76e42a7854e4952a35c71b257a1f52a34c4f11a56016c02e86790cfe1f4c3eb8ed5014a1c6c15b864300ea1b92a30c15d02ce48a6914805ea8b7190c43881070e3600f2a29c6791aea19faa03ca7b0f46209c4e6532d8cf6512442280a124533e240354e2b9c5648a2129c3ab075200f41298fc29de7115c58c4d7583824f12180c8af06011d7e59e8b8917362e9c59387df1d5e32bc76643019de622ac0a084bd0ebe153c29f877f0f324e8c99684e31aea501c180928f278d501ea038301278e295468a8aab075e07b41c0861b01ae3b549af54078da21b5432188471f862adc76e532d8bd613c4695867f00b63b5490d81c10036190c372807504ba0ebc6bac3c1278d1d7e35b84bd14f613b42778ba900b649d476a921b038202a43af8781245a1b446af932d1ae91d7e9c087a307621d7c6ef93c6a74735d45d4538197522cf4593845727452cd659f845716512c8e591845716693bce45591df0efe1e6425e92131de620dc3418d751da542260a48a5521120512769cb8d173e2eac7698bbb1c193bce8ef921309c60c049e392cb078220dc30d837e9d9f2cfc5ca8b9d165220645e44b359d9e2cd2591cb23163d3b3e7678b3896472c8c7798ecca6ff4f34067803ca4432cd459c92210df21caa8efca7b09da39062d386789aeb2cf459384571ae936761068b109abf00540b648378cf251240398e2088df38241ffce1117350e8e38e81fd002e07e441b886306210c061a4834b141d0aee3af8870828312f415d85a702820e8c23784b10966477c9bb830109c21e243bb87911bea357c1ff8059115a1ad2453cb9110322e621ffc45117be017c0b18681174a1adc4498a3f137a363ca20846500321b449bf8b5e8603050423791df26ee12cc25784b1003e0e8c15d868308a212f46ce86a306024f546af84650032514c6fa940d10e21754720430182820e8c23782bb1b3a4a8c30d801f0f2e10cc180847b045a0e761ec837e86030aec6ce92a302820e8c23784b323be4ddc25884af114e0c0419286152706007c00e839d27020ffa180c797060221c47e4c47b073936760a0846f23be4ddc25984b107460aec2d384bd09e61e543cd87831abe1a0c2288df5115a2e949ea8d9d14e227d4a204d5f9f92501a237c3a302820aec2d384791abe516c399873f0eee05f4951846908dd516e6af82bb0b4e0e8c23c814107d61a0c22884bd1d1613c427686a325461e6c3c182ad08d211bc437871b28b615f433886751fda106420e911328c211dc23a940aa8c325bc5d28db927b1516e3eb830f1d7e175465d806e9abf0aec2d383a308f205046af873310e251161a79421869a00829c1cfed2706190a720c40b0d01357e15d85a7074611e460b81410d0612f474584f109da186c35192a30f361e0c6af84691c813a265c78a311c121c9c5c34d5f8682227c10d8d5e9c834f541f5845114e228f474484751c824f646ce8baa9d1336744b7447b86823a2223cc7890f2a13b21d1cba1115e0e8c5d043ff8d02103420092cc874711ec3ba82bb0b4e05041d184b1095e477c9bb84e107fe136c22886b502c61a0423280190da250821ffc47907fe00642e394338d0250be0c786b4a3bf12cc25887d927ae2ee42068681038e477a23dc47b17414ffe3938bf114662e8c7068b989f9311e436b801888f70e8c25984b102820aec23d92a31d8a0e8c23d82bb0d4612cc25784b1028211449ff8fc9280f501c34053ff90c20ffa762c2ad0fb111ee457847b242520d62eb801888f705041d184b1095e4fb41ff84b3038e11ec9eb8bb91056006223dc45127fd0ffe23c847b00321b5c41a85d687470aec2d383ff0d460e8c76288b3285b)) (q (ReplayFast.packedGroup 6 0x272aa72c5f11e75538e453888ea9c32e6c5d394c91711272e4e594da9d133a249f954df820a1ccc8f394d6a9bb1adc36894a7a94e2ea2a6dc6790cf6166c0b1805ea9af04148ad8f7129a7450c50754c39ee24fd68a18020a7c305ac01042a7820a05041538ebd218e4f84a0393f5069a0ad400b947582d2106aa03c77f0f02501a9fac2a7020a1c4c8db8020a7c30a9c08293e1069a332a9f0c2a7020a1dd46658843869e0082153d3e1020a0a9c3bf8a7b22864dec50742a7820a05049af816902d60a9c8cf88b28daf17442ea8772854f0a9c36986d727ea008438b801710863baaa10c71727c6095400b53e1820a1ccc3ba935f02d650844384e7190e239661a68a1a9b3b229c6db4c9384f20c4257ccd9d15f1286e036806f00d650c24ecd4b316bd274e50087b8939710cc958479d8552017a241c2b508350e8e08281410682120c1d185a70c364a8c8898e71113d0e8e3ce8873020a120c3ce83410c3e033c1d1877d26ea00821d1c4830c3e033c89381050f3a4f841a0814128ea29ec27691df24ea0e8c4e989cb1a29274e368852329863f8432149cb8f3a041474281f31a250e8e35b80690c3e033c89383411cb21b5c43894c30dea0e8c4ec89d113a6286c38e8a170a023bd44e589f91a7e00843cb8c92874710f41a0911703fa0e8c2098ba327aa10745c38fb317e228cc9f9547581ae4f841a084e32226017c209887105520ab438e479d820a120c1a081410f3a153c30c94d714f613b48a1805d28ea2f94a69806d057241a2a6cc34108624e82a3ac3410f4651d410b8a0ea8eb51d43d154d78e7e5356274889e920b2bdc5d38b4f17122dc45cd8b2715be011437c87df01da1c9c090890513e11e76241861f020a1e740678a0f29a70d049ba54d19dba34523cec10509060504893861f01ae033ca6994d10b3649d472b84e30f461e7421888e8a9a30d0488994d100bd534e3ce83410e661cfc2748eef2226534655384128f3b0d04a69879d09c65342a69c34109d25346889805f08260aa401054518682085c00b82af048e0c7420983790511120e08283410282120c2d385eb0bda444c39f878f082636f41c1816b108a2a9e1548a0e890704140a084832286514427884ef00b62a9c3ca802108620d0420981ef277d533e34a8b5c954f51442778aa729971dfc5d04aa7a8a2041427781410906532c3cc8aa6a99338445dd8d40954f450c278805d00b6532455354cd97121cac9828b610d2a2e9aa65d45109e2016c08281410906450c3cf8021042e450c55354c9868208ac0f79068a98724dc1e3949304a54f8e9f18016a8a304149f0c34120b12a9e1a08431154d463688b806f14ab1f4ca39884a89070d042cd8d2b22261cfc2098dbd113e05ac42282ad05522f3a082c077020a120c52a878328a13626a388a3f147a382463493f3231a4f8252ac1051162295268cc0751a312fbe19a8bee94ab041424180772986295453d84ed00b601742d3932d0c923622a60c127092d362633c867f00d2387476a86e5003651846c45499856e1f5aa28ca7b298213b2996d4530c3d2956a6181050f364f2c24184e3020a1e6c03b83d925962954996861b28a24a8a996c4830a9e187c87b848309c6153c30f80d700be033c29f807729864cb4a4c8d1724a9526668a8e1d1f114886a389499147e38249108ecd000a2c1aa34c2590751509ea3b911c8907041403b84ef0f061e542a784f100b6120c69585eb298619e433f94691b123b52577cb1f08ae2bba6a3c3d91a5624dc19f8fef292608c48c594271a8e1adc70e87d32721531e6c78b991aba4e2c5b74077820a530c03b93d0a9770f940a350f7a8a64d7c7108073278901dea5d84e9020a1e3c3c887770e7e530c1ec93f9276e4b2c1c2837d01aa0cac6b890f7068601dc4ec89d112f6286c50b89d30a02115c5f7c3b917dd36fea3990a91b7d531622b8b24a983169ca6054c391520412a60d45310e6187aa5fcbbb0e4d52f619f83c7283621c40f98a52a103420458654bb820a1e3c39985ed28561cfc0be805b2973227443854b7a95e2d6aa5ad47f16e552ce34a8ba2a95f1a545ca53bf87060df41ef80da913b19fc0348dfa820b041444e94af0d464efc2f654b18eea2e82a57d443113a169c082873f290e1e2c3c685ed0c362cf449f93f928460d0c5074e5993ae39642e98522a8f703f47e1489d820a2274444947b09d21122a3dd4af0e6650ac33f806928f552be27284489d9f51046c88ecea91f03b479e489d913a0414a43878d0eea523ca218ba9295b2cf45cd8af717262c9c40c94ab9c0636445e4489da8860414a43878d278e510c082889d02821cfca4387750f1a52ac27493b6a9574f1c1e08d47867e3d248e6489da8860414a43878d0e7e351c274889ca9530ea409583b09a8f510c08294870eea1e2ca47942b1752351ca53cb9317362d3c5b08ded16e152965ce8b6d21562d72a51cf811f860ebaa50c5d10a45527e96591bca93b10740568382a93700145865499967200145855497814a00f2a4acb3f0d2a2cbaa49c1c5037a19f27d2cfa516c9523ea2181050e7e521c3c6949309d24f1c9fc948ea9270414a43878b0e6650ac6405491831237eaa47cd17141d42a62be90a8a91b0c5c1735403a57a500aa45c03d007e4332853c57d214d522619f83c306f9521ea2188b2a807) (ReplayFast.packedGroup 6 0x14443988750c863f840a48d85839627645388d84a5631adc25e80190baa1b44958879b0f225072958c4b3231337d48a1c4b3095e007ca068ba5097a538c51f8a3d1c12363c634944122864f545c793aaa287136ca638b909faf07fc258867f02c601a474486b709660a9c1cc84af003e050425e84e109b23f5c6fa80190baa1b44876d40d27352bce5798ecd16153f5e25984af097a138426c84dd00be3f5c3c283150d621b6420e897a9faf0a943d08871080a11ec173830305fe1dca579cecd1ee62bca76ac73f09be3a7e95c886300bd3a26458839983fe12c41cc867888df0c9c1e48496873307fc258801d08de0e6433f806927f52ffe25e94e687332e8445588b3097a05040ff846f096201a425982a70cfe007486e8ed503120e64530c6b721721d7c3bf8799278e0f049d1475fa1720ecc5ff878117522cf45d38b9b17122bdc3af87df07823b345308b0e97ff1e8c193849707924e021ccc8b309c2136c00f801d096219fc76a8059057a062403490dd0eea537400c825f8f1a1dd418f849710aa0c4412f839920b111be0ff84b10cfe11bc2598bff11113636580820d15d1324e44484dd256911be5d088ab08dd27464e892cc97ff1014438446f88de22ca50bd1130825274623d8412920b10cc431c2a5291911be0ff84b109660a9c034867f08de12c433f840527a511be23787810efe1dd4431885502c612cc257801f028227441a08413120a017415c89e5860a1dca482c341096612f402f84f305ae0a941be80191bea227c1d986d1015a035448249d18d6e12cc23c858709ba2ea46fa8a7315462b0c5878ba717362e245a78b6115ee2c9c106832d0df20ed48aa93df1b1a279c22f84290856310469a907d111d11e600f822d0d6e126425e866300be0b041738295054a00642d78a7315862c3c5d38b9b17122d3c57b87df0df23dcc4f389ef1c1227fc4f08ab50f763d4474f446f82c611bc23c92b909ae274223cc4df257111be0a0846f17520d04209829508f22e3c25e8ba717362e4c5c48e110fbe20644f389ff0f7111be23c886310aa050423787990b36006436c805f13a313744e849e38be234ba4e8ce55174e2e6c5a78b9317121f2e3ef91408f2b1a5492146d9854a324c173459b897a53a2237c479171e007c25e87a3045a135c26c805f259a0a9400c86d108dd11e639f84db09c2137ca6e805f00320a94966440784b61b5a1d1ca3f0dfe363c66642a780d242a4a39801884c32c345b78b5f13b22c948218adc83ff07fc08283eb0746050425e86d90f9610741538bf30cf219ec8ad94db17fe166c710840726ea10fc170847900ea1e548ef8d2b27aa153c3cd861f04c243b40fc94a91d1225ba3cac7330f220982153c1ff115a07fc454810503fe1f2c36c8f710cfe101420e879526ea1adc25e82a720b225ee9fe88a71087223c51e8c6927e62e8a130cdf504c11e564548f710d6e1e54a6147cb8db207fc08281410f96456ca6d834d25611f2e45488430f96530a421cf710d6e1e543e5c34d082607f60fe88708f2b1df43cb878922861c744f189e513a225ec6fa939d142d1b660ff81050282210c36c8bf30cf219ec9638bff02d20b843ca88a10f9621c23cac59b08f215f408287950e365084a0147958b3611e401046d982820414a69879510861b640a0810529a64fd47eb8141020a534c0ff85cd1bfa29ec3c194ed10e13f5e0a0810529a607fc3998777215253b46654795908607fc08287890f2a29eca16484383fe04140a08e63054e210c5f98679258e01b403782ad197a22a44258ebf0eee29ea6e7c40f0fb1210e1538141020a398c42193f4939746243ec42a7916207fe4e582a7020a0504a6694d303fe373c7eb8dfd228619fc036806f080e1f5c44c884a9b9f07fc0a0810513965334a698dcf1bfa4fd26e7c2a703fe272ca6690a929be373c52a54df939607fc0a08105299a534c421542d8cfe101c42a87d683ff07fc0a0810513965334a1694d3a22e19dc241542da85a534c6fec86f0cee37f2a16d4df0b36537c33b94eb08360ab421a805e83ff272c08281411cc607fca16859b29a5398e1a68e6283ff0a9c0ff87a30a7e153ca668105028222aca6986771a56105430f834f24aa34527ebd4df0b36537c33b84830db2537c33b8483215253b420d82ad0566017c0cb80211fae504aa76c34f080601b48c046d98db20082421c677108610520ffc73f0e6653344e58105028253b4a77834d056a39ec0ff54efa9a619dca758414a9db1ccca6689cb020a0504a6f86770906332ca75c34f141d537e33f84070fb1120e1a684829faf071405546d98db20d3c0b58fd72825533608289cb258e0ab45f98141299a104ca6bc34d141d53364e5810508664b1a4e5cba1115e272a57cc2470621272e08289cb1ee201a45d082a72886535c1a694df028212f457c8799299a104c157801729d31b44a73d22d17515336a6f82a7097a1074a7053fd971a2e7ca648baa95f3510ca6f83a3020a272c7b8867f02c601a45d082a729ae0d345c78141097a1e8c9fe84131cf6289415481fd27c6017c36884e308df53345c48af908de28c45cd8d4516c14ff67b8867f080e2ea40b18069069a12f4219805f09c6107435b887103f2539c3688017063e0c4440b93fd111d539e5c794cd17122be4a648b9a93970414a6b834d0282))))) (q (q (q (ReplayFast.packedGroup 6 0x29c4082801d096212cc26c868102da01cc52a939a94e30c0412f81ff0b4e36147458fed1a8e1a8c3418141097a2a9c7698a71147a121ca714aa7a5462a9c1568bd69b0b0c040ff8d4725461a9430a825f0b4e0504399873f0f1e1384194810510ae210c0b5867502d23a2474f8d849d1326ec1a690589b0b1ac429285d72829351e4588300942f227c1a082d7142d2ffe37b8ccc97fb21842eb430197420504180825f21490c061808ba0954f4a8c42b886f0e364f8481548579d8a0ab433a857d158e40aca768416860307fc30a825f0b4e0c0442b8e8b0c7920d6152883490af0c040ff92a30c2a097c2d3873f09ce138408288570d0205ac4dd82a9074926ee020803d0c7d215e8c2863c90871a04563902b069e2f3a180c1ff0d460c0434184bd108612c425984d9190248b4769484383fe4a8c2d38141020a4ae44218415082605ac5534843869a53aa369d2b9055a398c11683a486031384180810488f34a8c3ec8675158e53ac81543a5864a4ae4173430186020d3c82c439b8eee1e0c27942bd85b21f6212fc25f03fe19cc33886b70b4e050425e839b074a1b4c36886d508f226ec2a7853f0f1e1e6c3c18643228a3f0c52a82bd115a1ad45d280590332066c42b93cb078e020215ec843057a2f7a421c8430d6926ee23c83a50daa1b44369825f073607fc2d3814109e613ac39f8019115a26ea4ebcaf517222c9411c939093771ad40cc819b10864fac9e748438336065487382fd14c111e61d286d303fe19cc0a08615254611e426c810520562b1c1a794d088f307fc35192a30d4a185412f83a50da60e6c33986710b4e1a0c0a084bd13763a2c276913f2562190c00e801f10e251cc23c839910ea166c18b83990d6e3b4c4eb841d25960d44807881710852c8e57a8ba3170e2cec5868add041a0eec49549d7a7aa1adc24b82e71de2080408093e5166a21f45dd8b2288f32e9435b8478937707fc95186d104be19cc0a0877720b213842f7810525622b1c1a7806c87ff26ec6bb43a5874a22a412f43a5874a22b412f43a58736097c0ff86b70b4e05041ff8d19074a13c48a284f30d6a007c3cd878300b2387486f82b921ce450a1d2cd1903fe169c1ff8e8b0736097c30d92a3074a007c25989d70f0a2ff4876940d1b0a52f49e54bfd83fe4a8c1d2825f096605045eb90a705b20b5437281bb14c321d424b49d783fe4a8c1ff839b0d6e1a0c70e89d717462e944f2cb99114e48c45c343a583fe19cc0a083a493af07fc3388bb90fae0ab40824479a9c629c451e43ff8736097c0ff86710d6e169c0a087330eee1e443c78e1d1a321f4c1ff84eb1daa450a1ffc1ff0ce6050427092a3074b0414563902b069e34521cdc8b104bd0e6618489e4863304d424b425f84be2e8215ec43f17f9097e4578ba103fe169c18c86b5033606546a386730d6e1a0c0a084bd07361b4c12f84f31da61dfc3cc8a610d060fac6de8415068e25bc5cd8b9317122064918425f8736351c1cc93a303fe169c18c86b50336065402c84b3003e05043c68775074a0af412f43a58da61adc6fa8b9b17522c9c5c9939d15ed0e6e0ff85a70632351c1cc86b70d0622ac25e8ba7073613cc5c493050efe0ffa1cdc4db0eea529a18ccba108f207fc35192a30d4a18541cc84d909c2351c25984af0d6e050425e8bff13ae4e8c18c839b1bca4e021cdc6b7097a4e04321810110e20e6c1d2804f1de24f1c14482e108dd2ffe6a381ff0d4611e41cc86a50b4e05044558bfe9c4b2eec8aa4d89961e2e9c59e842329c12ffe26c84e1096612bc00f86b7097a2ffc3c093c725961d7c0dd8ef10dca4e8403a85d5067e41fa23ccba1028207fc33992a30b4e0e6423c93a3054a166e95c841688f322ac1cc814103fe19cc951902b068e1a8c26c84e11a8e12cc257801f097a11e403894e70f021e8c12d931a88f307fc2d386e5257207fc35181410ce64a8c81583410d4a0e6426c84e11a8e169c20b82d50b361e0423c4d47873212cc0ff867119022e8260bc88f17510e660ff8141020a169c1cc84f109d641643c59444873319cc60b92a3158e40ac1a78398958f0d34154841a873301b471294d08603535c82c41ff83fe007425884b307320c0433c497b8f424f2c49b940c8733222433f806910e2101486e4301873222a44bd8e890d6e07fc25884b3054e0e64257801f003a050425e8ac700ea01c418086e5270636242a7879b0f06190c5d2885702024f2c19f83cd1a8e016406d8a5290af4f6c42b8ece9b1312f4279805b113a36243c28fd7174a2e8c9f8885790ae538a6c4c7a1174a2e8c9ea922b24420f646c4538389621cfc26f93cf07b24b2ca1b5221a7aa48845d24ac78d6e12f4876830127464e0c5d191430f361e145635143a706007c00e914327561e0c12e919127954eae25e8ba327aa13cc9e5805b00ba0cfc1159463083a21fc5188e09137a52947668b86a7471b4436a8018a707007c3c8877704ba450c8c893d08603138418052b58442527a958c6d5231319249c150ed8baa2122180c87306013f5e1e8920e9dab12cc3c891889b0b12cc257801f097a138426c8df521d925ee1cc88a903fe12c433f816300d23a2435b84b3054e0e640a084bd1fae4ac403a8ed50dca4ad43c283e3063625ec20e8d85092d4ad676a84b3095e00746fa8871068211ec06f8e9f09ae) (q (ReplayFast.packedGroup 6 0xb34a1d4af195e22c248698b36a01f108c51c4fd7a5723b52166c8b310b60b3276ac34726213b4e951867a9d9f504c5f94e9f881615e434042cd974222bc1664c7d988231f49ca90b728493a561a6841b062205a400b4e89869e455a6f6c57f09761f4c6e0c5d314a9361667388909aff4a8c3114d478a1e12ea695c67b0cf2058c2b9805e9977091c7c042cd859a22ca629c6830abe19e25fec16b17e640ac20a86812546066c2ce86b4958f0a5420942cd859a1c344fd88610f1a0414563941102d2071c2418e85038e1d2416cca2505b208a2579c3d725a52b1e166878d020a476c386886113f650443a481690e1a28945eb87d9158e15dc9638a25158e08a402f834d03361062563c2e1043a53ac20c4a85a1ce1ad250bc347221927ee4169066933348bc11448c580323f0c85e48618afa20ac3e942cd9752218416686b70f162e4c5a78b9b16e220644628cce92f710a454248618f1a0b3435b86d10daa2e4c57b8b9b258208c411c8b27068e37d494c925f08ea00523bec42911010b365d4878b059a1df23d2c61d0c46035432f477d97262d3c5cd8b7110320e8e1d18d5888f3208c46f42cd8f4a0414166877d08f219ec33c88610c451df61a0801b02d62fcc067877d0d42089c44f447986821a849519113044e0e0c3a4861712f50b363c587a508f2189c302878d0cc62a8c5618b9315ee2d3c5cd8b0f164e1bfc1da832d0472380c96089f513f627f436186c5136a26644af91a1071e025c22e88e311f2244407a849f059925ee12f864088f337d4387871108f21e7e8a8879e928740ac951431391be250c1894861a5321d24113821f108a15cc50747a58f1621845d487a5172521863c6886112f62ea4218834106a60fac3318a7315462b0c5c98b6115ee2e9c5cd8b270d2a1bfc40c82391c064b044fa89f90d861b146238c69140229046a18881216e1f8c228845d2556104c5df8181052a267430990730f7925ee1e08de50e6a3302430c8611751218e1018331046a2392430c78b0f1a198c5398aa315862e4c5b08af7169e2e9c5cd8b0f0dfe206434a8861164e118c43189f513f627e46348a01133227845208ea31a86220485b888f1f2a1f8c3f281b321f6015c17482f3134a47443de907315be0b342b3486397362e4c0ff8d4d09ea08c431e932f0cc121861da832d0472380c96089f513fa1b0c3628c6912be3a8c6a1838f0fc61f9474a48438af2006241ac05d24391e965b08b4f17362dc45228dec8f3f097c322477d8d021674889875f9b7a106418382b88dcf097c43846d99bea042a2a7c16b179911e68c28cbb00810b66170841684bf1c3c388803c83ff2e4c6ae8b9a82830f645294105820a22a403b81050f0607fc2d3839b0d4a1ddc53d825f0d0211e490d84ed003a05b40da807100e644fc00f8e8b254605042a78bd705b20b54530454f8efa1e143c18777109225ea23cc077020a07fc2d3839b0eee1e0c89f8a7b04be1a0435192a30c361e143be8683028212f44e58a1727aa0c5443e8b9d17161be49ff4315946238245798b86820b050412f8105214a2e82180c01902d21a02082c1ff020a1a8c03b85a708f252c403b410580ee097c0ff814106020c54082854f280e22ca2a7c5a71d1612c4340818f243600740b68c53036a12f423c84d917421e049e392cb148a1d7a23cd4cb09e50c560ff825f02820c54951854f096219d4815884310de11e22a7cba1062a097c340816900ee07fc2d383011d160504951861b142e1dfc3c091df003e08b495c8863003220c45fe43158f4a0c0612f81ff02821ccc18092a309c2041418a8675108611e61568478862b07fc180807709c2041439992a30eea097c3408ec502d6396482c430180ee1de4373407790c222b443088a517420c0403b8d2b03fe169c278825f10c21a0400e86a9062a05b40388e8b09e6153ca268bdf228a1a0c64084f1003e12f45c782bf260a50d481992cd04021cac5c44315860201dc69581ff0b4e13c412f88610d022f7c9f691451d16050421f8ec502d220d43cf86b10bae006418a86d8906b0c0403b8d2b03fe169c278825f10c21a040b48bdf087e13cc9f68e8b02821e6441a49d197262bdc5c48d7f161d20d642a883513a1218618080770f4b097c909407790c222b403b453f9b824eea03bc077114a218203bc53f00ee00740ff88610d5212c412f868102da01c40398bdf09b6007c39f87330b4e1e92538d03328c51e9645784490f4a295419090da90c314fc03b84b10602097c0ff85a72865215e5758b6b16da2c6c11c93ba8a7f0c0412f81ff0b4e14fc42b878f2856228ca19485790c22e82373c25f03fe169ca1594328a7f0c0412f81ff0b4e14fc3c7942b0d0222b4a17454d890e420229fc8610e7e1ccc180825f03fe169c0a086e717be1aa474f8a710a7e153426d88570d62351c26d8dd3158d29c6a1584eb06523b1425786b10d02175c0b480188dcf097c0ff85a7028229c402f81630336439c20a834d069e1a045e7857f0afa0acc03586e69a8f175c33a8842958f1b9c0b48ac700d529c618081ff0b4e4872430c73f0602097c0ff85a70f1650ac27584af0d02063c0b4805f14e210fc4308855106a4b32538c30103fe169c3c5942b04be50ca180c301115229c2553c221070129c6180825f03fe169c6c28e8b1fda351c35186a5097a) (ReplayFast.packedGroup 6 0x15fc5134de3818e4702640c7190afe32026d1c02b007e0f541444bfd869e2ff4925801494ef1c642bf886113f60c02510cf892762205c92749ad88720c8c15687a384420b9a17ac85b05e90c960d286ee85eb22bc08282cd17122e4c3d18663174e0c944e889ad1736291417a86831c1a31a498249d197262e6c40c8ac314e63d0c4478d9103fd26b65b082cd17122e9c5cd87df15ee2e4c4d68b3d13a22c3c7818da293a31adc5398aa315862e4c5cd86d3164e20641e0833f18a627d451e8d4d1bc642da4d6c6b714e62a8c5618b9315ee2e6c5b086d310321bdc1f58c5317362e4c5618aa313ea28f40ff881b216e16f484e46d38fbe1bdc70189f513d231a484d8e1127063834264869f14410c9619293c7059a1e8c1928af717122c3c4d68a7727d618145d3810517261bdc5618a730a564ae43698a3f147a382463489d11fea3a8c83d80571312134c24f898106560cb49cd8463164d3aee49c8a0f0e324c7a53bd3eb020a1adc49f8a45167a3aec95c93fb1cc64f924d6c325161e2e9c166810517122e4c37b8af715862a8c53987a30a562d8453b893f0d2a4fd49ca8b3d255e26b44de8cdb1b1e4eac28193e516e217c46418d0f0c5a3ee48028893035e3d5a9f2cd47141e445e0b5834f17fa31cc20d86d50566005249cc71b069a24e24d6c9df146228fc7518cb7111e015c45d8823135a2efc2ef90b9834e1bba53bc1050d6e24fc5228b3d1a8e3aec9fd83f9141e140e88b8e630aee4ae21fcc34f17f90c965d382cd020a2e245c986f715ee2b0c5518a730f4614ac1fc93eb23a22b7c2818b3d14ee0c945b890b9147e28f45218e091b1e31a44f08ff527562b149e691531ad3015c45d89ad1ad14f3641085070ea535a65df85df1ad142e696588931d5e1144593833f07823be485c837f010606dc9e6807104ba0eba192d3eb2596191c6a382f50c424a8c067832527d2283a53bc6b7148a191c6a38621019e345c4dd4503a7d60d0488993d327f615f441593e514ed0fe65d382cd020a2e245c986f715ee2b0c5518a730f4614ac5b0869527ea4ff459e939507f2500c2818b711906327465b888f05f6501a281d3950dee4fd434a8ac3154629cc2958d470daa1b44a08882d28d6283c044940d147e28f45218d8f18d22784562805711ae26b49ff882114fa140aa06c8931d5e114459383c1108d500e9ca8ac314e614aca018b71190632dca065403a72a1bdc9fa852b1d76500ca098821196e28fc6c78d95232a2c9c118941d867e0f041d45413a72a1bdc9fa8695158629cca068a3d148631a44f08ac500ae26b49ff540d8dee4fd434a8ac3154629cc44788931046501e8f28a31146a38244f093e0a8071a545618a7308a2224c51f8a3d1486363c63489e1158a015c4d693ff104236549818b26a7ff177c37543f997260b345c48af7174e2d843d186f7272a04149fe8b3d27ea2b0c5518a730a561adc52286bf0d861b144fb83f900b615dc340921b20b127de3618ac3154629cc228888d23ca115c5188b271b1e0cfc1e0919504620ea21fcc6f707f2208c4fb93aa87f32efc471898f07f14e567fa87e927e10fe649e87a7117605cc56284270d6a28c4515867b1b1e259c0a5939505420fe29fec34108624ff495793d3179a104c2bb8fa302d20acc38c886100314abe5b08ba7158629cc22893fb112615f44158c83222e29dc3eb8b71106a4abc63953fd8d6e29146a38ebb27f64f4c5e685771f454fee232846728213aee41585e50a263aea7d1d1171f4537be9e98def15862a8c539881710462efc45d817300be1ad47c48bf3141d4fd63f3938327e32eec6a153eda5464b1a9f4c2ab27d1351e38c857f1a8d1b4e4478893102e11443694fc99afe017a369d3eb25724e6c7e486d31cc621bc1a782f5258e1f4c2bf8d14a7d71fbc2bb85e709c61a842d64fc9a5724a8c9f286d3064a3f229f2d2a3055a1f5c33a8418a7c31bb437581a711be269c2ef84d10b221c9a9efc74f0c594f6e4d385de95831a7c56053d3a2260d049cdc4150826058c9cd53cf87820cfc289850f2606211c1294a3b8e3228ea9d5c237104646529cec5970e4d4e6e156805e806f00e401b8756a2f710ac8bd51538d32454a6cdc4bd1b3601da8d8c2d723614e5600582350a121d5a9c1c4d10fce1c9a9c0c5b920e53d0e4478a3d140231a451f8e09246245547088d41180e164c16781850b6e3d0c839532f93d231a48c746298b7a18a42528508a63740a43de5305903227d451e8d5d111e13d435b9304958f0d1c2318ac6a62308348aa53058c8e18f2629ca0118d238346298c06a5b7041c969c50f00814ac698183aaa533017496d522f819e188a801d22f044e2f7c801522f85c21fcc386821f206615dc939522d96762f2459242cd859a2e82915ca0514810b3645782cca4431c342bf8ded22ce4876340818f2079474632a8baca2af089438690070e91451607c803ca2870cfc3a483810e1e1c44a13510d8e7a1fd481e92cb21a703441c250598c8a151432042cd859a22ca52cced325462962166d0d30fda1c34166906720b21d24113821f24e615fc6ef8a0ea1bb1c346f24d7f81ae35fa86dc423065e0fd281dc703207507a611b81e8a1a72ea482c82cd0f1a52b41e090a5867e379438787110e6a509c9aa5081933a3fe283fc79f1bc9419e39d8076a0b3))) (q (q (ReplayFast.packedGroup 6 0x1bdc25f8ac3154629cc2568077147e28f47048cdb1b1e31a46cd8d4b0f9608544278b710f4a30dc69784a1161e208c2fe8ea31fee235c69a88bd11be07740cf8a0f1d9e34645f9484f895a2e4c1668b890dee01dc51f8d8f1c12366c3e5890f222e283c4278a76921f0bd416684ad174e01dc51e8c6917262e2437b8a3f1b1e38246cd87cb042a243c415882d2822071c836490f859a12b403b8b9317121bdc51f8d8f1c12366c3e5890f141e05ac63993fa842b1a0c95188810fe20c8c20e821480ef12b40ff82f50f320b344478893102e114453b816b069e0fe488b902b1a324a8c7678077038a47dc32f861c94ef24e475d8a0f0fe23aac2bf92a3206125ae65080e304624332427c483109e05a484d490f8e360ad4606834d1dd21f542be80590fba4fb460e86d5040232449f147cb8afe40140b186a50cfd17062808ef480ef01dc53d90311d5515ae1a384630a9f4ae49cd44ad8f4e07fc16682f50f32198c5398aa315862e4c5c48b4f174e2d8437b84cf097e153c58784ad138e28f44478893102e15ac59e845b27ea1a548a08dcd0fd228c45ea89bd017e184a2b5c45116c22d3c4f18b71222e216c75d44ad899e1bdc4f48c69183e4e0c7fb917b040e34d446b899b1eca15ac4da8333117a13ec256454f974e2d843cc8b4f0a9e2cf42e089c7147a278c4498eaf16e21144593940d067e456468d92e70212092401f91411f021c643ee88608b832d8437b8799169e133c4f48c4718d2307c10086951102184c20e80ad26c9153e5d38799169e153c4e38a3d111e224c40b845127a61fbc75d89e3222e2dc22a7c3eb06a61e645a786f7099e2b0c53989e918d24e0c39387dd0a9e290c4f0869511021bb40bf92aa8a9f223c449881708a2153c75d4479840e520a158cff323c907fe16682f50f32198c5518ac317262e245a78ba70dee0ac45cd87df103211e45b085c1161e1f2c59e8d89237e13342618a31146628ac6c78a05188207fc3db88910b7a42042b347cb973623745c988190dee2d3c5618aa314e60fac55d89f5147a07fc6a688910b7a0bdc0d9806711be25043e548dd95122eec7fb47cb8fbe40a460287b90856280c69a8e091a9517065c98819174e1adc2e08b3d07aa314c4fa8a3d1a9a22445e4823108a22c9c19f83a88b832e4c40c8ba7169e1adc55d89f5147a333c4488b7108a20fe47e792a31da634aca6d86790c4605a45079347108a013c2b7945088f32e4c5cd8b890f962e9a158cba70d6e0bd42e0890f161e25ac59e832f08f24a8c76991670cf2052c2bb857d00be05740b09411141e20b418e82b115f2426c22887dd266911e659e8b0f059a2e245c986f705ea1e645a78ac3154629cc16080590fe20c8c08286c30d8a11e45188e091b1e352c80288dd0d362f5246eca2b12ce28c44a68a350d8a1b0c52282c1065e108c3d38b9315862a8c53986b717aa29dc59381a11eba3a5c05c81d1009e0ecc1b688dd0402052c144868118e609341248f81230a4d445074a77865e108c22b8a391c8e436c411817700ce0db44a08f8e93ef032499e44798d862c3c59e832f15862a8c53986b710521a0c34c867b23ca11e40a58cbf147925ae35b93ed0fe20c8c53b8fa2921f170435b82f50f320b3448792a322ce19e48ef85771f91243e17a86b70b82243c59e8ba7059a2e245c986f70f322d3c16080590fe20c8c1108105148a4d1c027896b146238246c78d4b200a27dc40b8dee93ef27dc54a4def80ba3e249fc8a0e97ab34d479588df10462a524b5d153158a1b143618ac3154629cc23c8d35147e237c6c78823232a08c4120828907862c9a487c9ad27d917065d382cd17122e4c37b82f50f322d3c5b084cf17aa1704587890f1fee1fa4a5f490f94e62a8c5618b3d065e1bdc4878a311c1226f44c08d4b183e17dc2fa8207117a235c34f80bf1be5243e59e832f0846133c37b88810d3a243c39589e713e225fc4a9860706d9243e561917b14e634d449d8907065e108c26787a70dee2a8c331890f040e26e47b2898112d6520c0d68f9302ad170633182f504ca0b345398aa315862e4c5c48799169e2e9c5b08bd5167a0d4c1fec4cf0dee4fd434a91410fd2170423c8a31145638244de8d8f12ce0ff22e0c4cf0dee28fc51e8e09137a363c4b483fd983e182c82f85f503be07848ca888d0b824b140d683fc97ab2d845d382f50f322d3c1668b8917262b0c5518a731bde2c3c26786f70d861b149fa86952282466c3f48a311c1226f45ea519b8dee3fdc8bd8d3511be208c92589f5147a466a925c4cf13d2311c5ea4fa38866085269ec6130c1602fc69e4def90b60d0417a8799169e0b345c48b61099e2e9c5c986f727ea1a548a087e91bde28fc51e8e09137a31a460f861311020804a4e49ad8fe226b223cc6c30d8a2b148f28d3508f2224210ac2ad1d120854507490f899e1bdc8bd82071a6a3d944cd897f066622d427d890f0b7215aa6f7c6b714ee1b0c3628def0aee3e8c3404b0b9616108c59c4abb98d227a435b87df18a643c440c881d15762a5c92b8b489f9f01741108341293d0ff643585f720be077c0f09195111a208c1fe83f511b205e47e751c19fee34d284dc71b10c2426c00b51af840246ba84ec01f0e324be284dc82d28d5401638c857f097635cc7734da3844237146d18215842a0aac1734f038e32) (ReplayFast.packedGroup 6 0x1e8432991d10c42033c30e92a31a2e008438c8c1908e215fc6f6837106ea1a0416f8e57092d416608b8f39078e0cfc82c90670f221cc494c92a3214b21cc30e47318e6a1cc48a150599e72045c9ac8cab20b13fbe19f807108da09747f75059a0b242945d1400f8d424a8c110800ea14b2e1c9a88ba4a0b30cfc1e38d1726ca30643cd91df004248bc06792a30442506a08bccab20b23ce408b879126b242949e9cba51a07229c5cc8af5164a340c91650a59e72045c3c883c721494c8e6728d429bd72dbc9d784871bd5416679c81170f1e419c9ac90dd20b24886386932324425064438865126ae17a432251eb868647aa82cc11726b22e9479c878f21ba2bba7a1c70d0e9237b4113821f24e615f47a18ddf00d93d0e4258f4295df2cec5b793af169a2c9422b8ce0822f045c9ac8ba2822f4f4c65593591676045c79c93f926b232ac5c68f390f424fa4326905915de4fac31e53f98f364f164399322995722a479c46d3a8ee294a08bd3591e721b4c3cd811727aa2e165af91411699045e79c86d307ba1e6c132935916764f4c33193230ca22e1408b43fd899e2d4a08bc6f706a62e945378a9f157e2d7c5a689d9164a2b742678bbd08ae0cd49fa83fd152a1fa4449841d084e28fc5218cab1a6a26f44ac89e11eca184c376823f022e0e5a5c2cf391a2e1e6c9ac833f10e21c640109151020e46142918c250d0201cc13c93c517091b4e9ac93d327d24fe45cc8ba514de2a7c55f8b5f15ea1b4c59253f9a6b23ce43d0864d0c7a41649f5c109279d4fa63d08f390c9a18f42878af920b2345ca3b8140a7a74d649e98ba29aaf2dbc6ab8b5ea7a74d649e98f3927cb22a45d253d3a6b23ce49f1879b16764ec49e953e3970e222c5b78b5f29662d342438d82a7a72e1c9bc9351a6a22e629d8d365170e4de64458b6f16be29bc55f848726f22c92844c0d507be195c84451af8c924c8a655c4cf19560cac4bf89e71372307c8d7860e9957133c1bf837d015a0804655539d83da00fa9bccc831d5d094e19f930304a54c8e9918640a6cb0f1c68b833f297a21c488e871928ed4d664588f38842b333462989f483ff07fc10a5149a29233329a8c819067e314c4fa8a3d1a9a42dc11884511fdd4cf66a28bbb1d994cd600e810a9de73bcc59753238c7a4614940531f96ea20645b65305a6f22e3297cc3b5161d4a0633c92810d014b9e07683b907254b3611182e6a58b4ab433d4f399e722e82912c69524493e167c28b709013202410e8748a55f173c2c1528f844a2e1292bc073003a15e40b68680831b063402f524f8b264e72925c5d30b9e12ec0374dff814a37fc340859d0cf5487641a867aa3f7459c41a91aaa3cb0b5c5eb51ab8afe459c90e909c9e871c347a1515787aa455a8cdc57d144d45662be8a64837306e40e181469f4728c47d1508187aa085c1c2506d87aa516282fd3af23f62c92818c3c924520ea2802c321092d3c7ea248f1e9f930064a2b4fa393b221f27c9cb6316e634cc5884f898b3a1a027b5c33f251d3c7e78f867a9e871f5486c8748843710e410d4f39915601da430ceab10c12a5637b8695110228c470493831456259c4de84cf183e450430586130fd221ac2fa83f707ea05dc0f08a9496b32d645a349438ce6250a6b0d4cf17392d665c18b5913c62da26afcd5f0032358278fd3c50c450a9e38c857f054d35fe02c8d7e9d7703ec01e4e5ba8a6188a03bc0771741368e2f88da29bdf0c140fa82629b473c7c79c4d9b9b1e35326c4c33f1eb6474c7a486d10daa32424fbc16b069e27da667d28d254532fe6be8b2a99030d7c3954ab38c9e4d1c55984d928953016951861c95674d1c559935b27412f5631e850f0792211c42780209697091c9914b45805e0a220c9c19103260dfa57cce5b28952aee04880c280ef01dc5d44ab38caa449a54acd3514ef3d949ac88b484370aa410d92cc94430d3420c4a0f860e10524e8c5f1163125ae4f4894b1ed626d2487c3d504420a2247dc93b20511f2e9c38d8316e101de4578076895b0f2417ac84f059b211ca4541ff8d7e2d1203bc2cd0cc607fc03b8b8913a22e9a10aca5715662d2c40c888f1e86507a03bc1ff059a0bd43cc84ad14e62a8c5618b9317122d3c5d386f7097e01dc59e821516e2140415088fb147e28f47048cdb1b1e31a44b487cb1b36352c61b86331fe62b143d2882311762c3c5df81a9278123ee28086f7097e2b0c5518a7311263abc22887cb164e271c4fa896b0c650a86280868325460b041508a3f147a290c66d8d8f18d2278461b863311021bb441181a321f10a8628086f7097e223c4498eaf1d32208c3e588d9138e277447d8f510dda3fa40e88f2a842b01dc59e82f50f322d3c0ff8ba717260b345c486f7097e2b0c5518a73095a18143d386630c4e08544878a3f147a38246c78c6912d21f2c6cd8d4b1fe62b1446d88bf12820a845878623245e035ca2990050aee017c7558a0f05561c6c1a18a208543243419793c121b6260404d81570c06018c00582a0921f224c7578451164e0f24423884f1902283a427c34923551f2e4f48c691a960ac210acb3d0d064a8c35086a50fe20c8c0828215147e28f46c78c69200a20a411093f91b4508563f8888f11263abc40b8451164e3e241e48847141e1c642bf8ee680ef0bd43cc8b4f03fe2e9c5c982cd1712)) (q (ReplayFast.packedGroup 6 0x4f12655c5071f691cc61a58caa86271c2c39842538782094a03ec07d062539664378e588ebf0d043af533980e24ce29b4c03326d14a2e02c928aa04f0d048134ed186a63b42818c46d20610e9602e83a4a1ef186c87b534f803e4d3a40dc6ff103549f600f927ca3970cbc8e54d89878a3622487c321121d218e3818862a7d70cbca37539986864e62964c2e525914cc62f993309acf1c5c6b352958b564a52776c7111dd9448619f91209f3709647cd4ee98e363ba2404c71110114e062c59380a73f0f049cf53e78ba24f9a96ec34325b9498e03a9262a0e7162c839511b8c36446a6edc70b1bb54fa60da9490a20306d4880510385ca440a822c32f0d2a41146e6520387c2480a9e9c5f11a621bac37986c103a54d4635f8e66a5b70234a41402b915a00aa91cc70d0fe6400c3a252218c8248e43224f35a75e2dbc56e84871e6947ee326864125b618f2681cba51a062e4283fc1070dcd00ae01583d907c639ae45480a991624f2a052c7431cd612ea015c8b1172241fc01580a5116222a40548d2521ba47ec8a185ed244141fe454802b014a045c054911110f21944692804f26a20cfc9e2911d0c7241fa9e2c22529124d662488292a6a322c443c86511a4a013c9e990bda222089451cc293051e0c6c13140a991622e8c01580a5022e22c44548d25015221e43288e4b059b0b3459d40a98056029408b88b1115221e43288d25009e1c348fd8871181e07c4054939d14f2122414893ca815302a40538c7321790b3634a804f174a2c3445392f108460cbc5188a2b147226f44a68c41164a2b7405e836d0c26080425e800511220a3c3a3845104921c3c166531f853a34e2015c8b1174622c45b78117014a00ac458900f263e4cce1ec8b5f21ba229c2f886951ab245bc51f8a3d0dea26f44c08c691b8b37145fb4aad93b2121c5568adca63f403c08b80a511622d7c45492579676495c5c84d498bfa3522888c21f2221495e2f88b25090e2ce419a8f3b0e1a2e62807c8a90e1135c611292910e8e136c6b84a678b4e1d0a015c8b100562dba1d0c423065e29bc54f89d9169a373492b8a30805722c458688b11676045c0528a6711520f34458871f127e2d7c5d2900f0e1a47ec4389021069229e41d0802b25331224148500f865e229c807526ba96e2b6c924cdcd194634ca807ca6f153e276424385b11ab1299e53a88b116de029438f88b11152299c3868117174a2d7c59cc5f10d2a1afc584d16f28e12a5e32c924894cf38ac5338b39166d299e533900f16d5299e9358a67152e2d6ca5b8b08a4d72d7c2f88ba5114e356451e8c69194a3584a324b0996122e5c59086bf0b6233b259ccb3127662d0459c86bf1e75403ea5a8b1b16062dd498f900ea4af26f40d88fab1aed3c96063837e836314042f8894d19b626041b689e30c621c0438180b703623c9290cc21f181d46bea3990d90fb13eae1008faaa19706540e4505987ce00ca6d1c3bb2195029645480a4929325246cb40a5916202945eac3d907c64f2a052c0a5153322c45c840a5916202945d1426997562dcc9cb8da2814b22c405293cb022e2a645ea88b116762d7c34a82691c562c345928add25e2108c1db80bd04cd2f5608b8ce284d322c431393cb070e09a432686410c7a2f5408485130a1e11aca2b4a99974a4f8c82c865900962a6282ccb5f0d2a2cec5b786bf161a2b74978892f156228c254cd21324321572052c8b1153202945d14a999162045c43c864d042a2a648a1833f20b12a6668b811710f21934458883508e24274010834510e22a642ce86b5259649aa052c8b116762e945af8b8716de4de48d786bf14de2afc19f8c8327b2538c22891671a2e0eac33d80a5004146be19f88b1106a11c459d8ba516be2dbc35f8a6f157e320c9ec94e308a24ec468b909d075651dc940859d20d945de170805ea14b02840c580da8bbb17745ec4bf7865621ac5fb837e9e3f1bdc2678b849957041c88e4b859e1e182a08bcf39115a045c9ac8b90854311448bb41ff876a0eec56641179e7222a479c81ff022e4f420ffcf3911523ce408b9359170a3ce40ff91af1e724d6408b82a10f3622a49e542a199564d645d19359170e3ce40ff935916763c7c5b78ba514de2a7c55f8b4d090e0a8278fcf1f00d229ec85241ff995607fa8e8c4cf169909a65af8b87169a27641348b0d25e2133c05e8a31137a184a8a1c67b0cf24614a1e5059a2ce19e443891850e3619148a8803c970b1e6c9e54215a7aa2e8c5c28b8683ff08540ff4f938616098a553c0732665085679c879b26b24f1410a4a998e364a04322915f0ba65182370cf9315c111c62d58814842b4f8c5d241ff822e4d649e541179e7222a479c811703fe4d648338d7f0f1e46bc10a90590f2211c21bac7110dc10dc61139355251a1d2210ad067207a3d0a0ffccab1e720dc43cd811726b20dd48d78b8f0cc62e1c5cc8ba3174a229c0ff821516dd0dd679c83dd0f364d641ba8a7b23be041433c84dd102a186c94643759e721e6c8d783dd26b235fc54c8375245e0d140678aa725452a6651d92570a4d0dc679c88a91e720f6408b8f3926b21e8432983711016041431080cf0c3a1a848e8804d1afe41649658a990042495c06c85550a1e11c624389d686e34d643d08371020a138c26c881505ca0b8c6d483759a2e00821b8d3591e72) (ReplayFast.packedGroup 6 0x2c4c5c6835f0e5111fe45480e7115a2d7c5d180930e9e2e945c88695164a2e1c5868abf153e29bc641847e8e9f0fac1c38463068e0f3463d854f01c6161c5d286950d7e343c4e38cdb188e31a44ef8a3f1c0a31e46a188811e421bb46ac8c9d2556069c17d90fa885f0cb42f88d7d138e252c21740e7916222a45af88ad0126039c689822707b20d04218837f0e9e2e8c0568b958d2a35ac4dc8c41174a286635f94e28e9f02b421883411cf24e6c02f884508a2119c232819902fa48349838a190a071a5435f889317c635aa0bec57d0cfd039e45888a917223954456817d174a17c438f88a70d7e223c51f8a3d137a336c6348c791a5a343c697862d0a0a039c34a8561161a35ac1ae85b081cf31e435f85f10e3e2c445ce8f3b06620cb40738b9515c105f64548b5f17222e940ba870d0126429c228817d0a06423c241417d8e1a05d485384511cba024c73c92b927360cac1a7874f0fba32b40be806f00da28948c0474f8d7e1a5491289c90e9e490a0bec70d012632b40be50a78d2a17c499c8ce122de1e3c5a6508f82c640f272ecba5012605d4847870d115a1e442f8869515061afc4e389dd0c5e18b437680e32716072c72e826080670f940194cad8afe32b470e87d2a11f1c342318347079a30648108c7b075200f473d8503086a40f2842c9bd1302182c19c83372109355e6ab8ba299b317c466c505fa36208ac1708e88980320542388c00a00715fc6df8ded28e6437c9094e4d8ffe3932800c05b00b2204278cc059044e304276cc1b1147939e638687f50aee51cc52a8dbf21be15b4340816b231937ae3c883dd252137161a09113222a0dfc11380d100bd35c63a481050e8935b633a84169a7f40ac15c4cef868e0ea25cacb2923ea2d42073cd3318ea039c5ca4b978f1204725cac6930a152d6e34b8b5983a21bb259cc3471ad92cde32c879b23712bc62bf8300955b15fc3ed4913906a11c23e5c893111e114440b893888ff327435f8d830be232ac37b832d130225fc22e89df13ce4f82150cb651f4a2eac5958ed90d2a0cb4911409381260a845b08b7117262c3c2f88aad175201dc522847f0dea1bdc37f8b891736244c5d38695150645bc4e393df111d11fe1508aad17522dc459e8093161e291403b87cb1ffe2d842f88b93174e2bbc34a8b27078244440d889c7147a343c4f1889326a2038c5a7845117360ebc5d0870d0fda11fc84747cb96c22e4c5c4900116e217c46558aa3158629cc34a87cb1906223c74c88931046237c4d38af113ba43549fa85de95e3311c6348f1305612bbe19a8f18955b0a84a214a838d2a311c6348cef215511fe11287930e8e444494884db08fd244e3f990032472419c3a4411d8e1a0472150c09300561adc57886f510ce21a4456926712262d6c5b594af172a22a45cb82a1188e31a439090ab1a862e0c25e87dd1e821d0a150c9c7147a343ca3682a11125244e4568a7501262bc493388a91162244c5568b3a922722a437f86f512262dbc5af802b15062bbc5d24a839c3a34641ec878f22222ce45cf8d7115063b9473c86e52596071c0dd849695e32a6493388b1167622b445488b1166e2e8c556cb6f155a2e94578878f26652ab65af88ad00561adc5d293e3155a4f4c9d894e327aa4c8a556cb5f115a2e9419f802b1c3a34641ec8b8714de2afc5568c83114e4ce49d88d1708a221c449b8719038a3f0ca3b90c522c61734836867f21b216ac3eb4b37915a22c45d188b116de22a44588b5916be34fc3c78791166d34fe92b8ba496b32e949bc8b5f163e17c419a8f1719d92cde82f8b2515ea4e2c4fa8d3e95e343746f543a1a1ba4d920d8cc4718d237144da409387422cf45c98b7116c206c43318af10dea1bdc37f8b8917362cdc68c807701261fcc45790a714aa437c9dc40938dfe2e6c37b8b8915462b0c5398ba717421fb40494b378be22cf453986b706a622945d386951052281c9fd8a3095e30e849e249138dee2e1a1d0c1b1122622b41d08b6b16b62cdc43386b706a652bc5ca88a915e249ac5038dcd27a628c45a489bd19b642ac296862c874322b41d088cd91622cea1d0c8b116de22a437b88b106a624fc5af86f50d6e2d6408a93d3119a1e445d18ba516720e1c1d04b5997461a549248adc919b2e2c9d48b59084623329fed0d90fa94fee4de8cdb007218b2489c8b116de22c459d8e4b116222b44898ba2a7f334cc5714cbf997e2b8a50cc015003228629e9c65900961e6c77e86e5038a06ec72e4a19802e28624c1c5a501b1244e2f890448bb717ec2828e1e88a70c841119202836300ac5b08b3d17262dc408b93f9174222bc37b8b890dfe2e6c3f68aa3158629cc3318ba701271a5421187030e021bdc19785f1110249245188a2b146a26f466d896713c242ac9ec8fb9097a22d445e88b90e96244c4c1890b04024f4c2c7803909aa18c40d885db0126114c9e053f980564f165b093c516794f6605f86970c194f165b885f1208a4002786c5f31e19235640f88d4a673222c9ec4a71867e29c2398c01b0e610c4e39983129cb30d3c72c52cf8daa503a964c1c726714a2e222928aa4bf17cc9675121a2064b2287cc34b24bd10ee21d91209e173c847854f0d804a3c326b4cf211ad110be1db842e97fb3c8487c4a2d90de28b2052c70f0149129e0b58bfc807300e42534fb58782)))) (q (q (ReplayFast.packedGroup 6 0x3674440887d083a1f741bf837d01960884778805f092e15dc187926e94f3398429c88ad0126029401586d10ca229e44378a9b2895398645684b3014a00ac35b8b0d16be2e8c34a91fd1b3b28ac6209471174929e660c88710a461c6c9cd45399162024c38688710966029401586d50da229e49e583d91a2e0d1429c90671e8640f439e8445070a0664a29857f00da4f8229cc093014a00ac259870d10e229e49e58d9d068a345c1ec86d110f218d429c806d0afe28ec52a84df0e824b2c1c2911b28a536761ec8ce320ce44347a14a79915a0cac38680a500561adc04983e31d061e44328804f1b1229e418d829105260c1418682010faa1f745d18d9d1bff2cec2118b0c9b3b21fc5188a2b129a3104a388b6515c62c4c6a3c0bd06d929e636a86d108fa4e8c00b801514f112ce4568093014a00ac36a86d1079a12cc4588c719f9211ac4238ab70042306438c8a9b8afe400c489889d0d63016c02c881489670f3404980a500561b5436890dd0e1a21c4810834909662a6c8338c7100da11ac2bf8a3b0c761ac254dc4b301261c3443883492042437445883cd014a00ac43c8f4b0c6e50ac29c846b0d630ebc18284b9861a1f6a259c0930e1a21c41a4902111620f34052802b1d0618dc0088538814b1ac435b84b9014a12cc54d4abd9b3a21f24b7c48d141d1ac6049896f0c9a12e42598b970c7a190445880ff0a26143c6ff8fc30d62008423282af069a104c438849103f23a524b7c4b9014a12cc4b786b7153722c44eb4a6b8ca218f24e5ca6b15362af45ec496f916222b404984b3228620d425c80a5042a4e24462896f0e1e1d3c0b583f90d0211942ce82b925723a224b7d38910e20d04114874520ce2f82462c5ab10211d3e020803d0c8912e64588093115a029425c88c50e9e1b5435b864d09660fac72e94d11cc24e8c60c87190afe351c01982b328e60d043ed84bd16be1f7440b938f12dd2316326863d0c82144c2878e5d137651dc88b8465094d12e645884b88e9f1b54368911708ca005225cc8ad01262d7c25c86b70da21b549d444b9897222b472e88c48973024c25988ad2712272c73c8ccb069e12e436a86d10e9e119400c80208e9f024c25988ad2712272c73c8ccb069e12e436a86d1257202948fd93e1056601b420b857f0ce61d3a9f0c01910e653428fdc6d119960d041a7870d27123d2c29c942b056629543a790e7207912e604991fb2285029604983e3115a02942188cb92732394c458821527c22312052c093115a0f8c2598e5309721b4436a88b127c2085474187912712194431b8635009e28e411180a500420d3c0b58015141e02ac21a80e0a7c72c44594832d27c502969d184652746029418d84df05224ae402f830502c6105a9f1cb1116522b846cbc3b71b2d4f8604988b10daa1b4435b88ad1caa4ea672e8fc908ca0acc88b80210e3215fc5eb87db0fba205c5d1938f8d2a490c5d24b2d88ca0acc20b4539a746008225cc09307c6394c45684b3165a14e404983e31ca6450c4568e830f224e24328804f097211942448b3984c60a4225cc093271220d41fc83010216488432286810082058c25c84af0d6a16ac3a1430180e601c40b4806b06020ae42ce859a965b024c45684b307c6394c8a188351cba2cb49c7804f118a1e5c59c48c58126484c259914312264ea4010911702d6119c2328c7311894ea625c8deca71f024c72e88ad07c612cc6658d2511620d3c8a18e7923f71ad40b18681244215fc01e4b2d8126397445683e3096619449dc8e830c824ea490980fb007a450c25c89131bd914e645882148967118c59688ad068e0f340498f49009a33bc118884718f637d412f81f9172a097460c84b3096e0c14209841d116208545af864d23f6155435b85d9271e158434a8538965b024c1e68c7b0212118c4238cef165a437c4278f81291615e428c86810cf2058c45686b50b46169c2eb8a3b11621ac25f1c10107a62f8c7a453df863a4f161268290a7731e5c91353b189b63d2a507ca0f08314ea690986411a8e3aea25cc4b9096e46e26d1c86b1b454e6e76e937981f6190a999c1091f85398676e810b1cc14c8e440887f1ac21f7c9d451b9a87a1a02658c6b71961406618e82909cbb0d3480c4b39845e28e2596c3d121be2ce45964dbf97761cb259cc3d121be2ce25cbc63d0c82397428991b893f718f432091851b7d272e3868b970fda50ac4fd89cb0d0219fc9d185eca60f20343a1526b8ab615642d080d8a4af0f7c67152398f36489e1f38ce29b131e441ee90bc8a93193408083d319c615246c4520fa41e30926c4cd8902020f4c39893bca41f324449b520d87a2397a8dccfe1231b1a04913867a842b08545c84b398da21b5431b8f81167146062ac84b324112cb636886d51659437e1a38475241d429ea1c8d5ca11f1bc464b8e669cbb18f432084b51b7f3f843404d6d8c7a461433c4d2d85ca300267ac10119e932b62d484f297c732441d64b95807a00fc1d6474f8e1a36fc847867e88ff35b4762409381260d7e4588b6e84cf099c44040e79e1e34c2049c8b11152039c1af8b5f07b2024c1a0843106fe02b41a983eb02ea1a546b58c47137a27745188b8710fa1f9c2438a310d2a220443e8f21185e3814955435f9152039c23f8b8f115a4f545af8ba3244a2e5434a887d146228ac7048c411432) (q (ReplayFast.packedGroup 6 0x169c7eb8f9904c109561578677038e1b5401b86d700e201cc424801f069a2f7c82682548daf00dc1578677038e22b40dd80710dae1e143bb87832266418c53082d505711b5e15786770daa00dc03881c702d234fc72c834f115a01cc86e8511096a01a472a8683106a231477593d517462e1c9d78bc48cef19dc45682af006e39c43bb8a9b0dae29b400b46d7806e0abc33b88ad1ce21ddc54d86d70032502a36bc8ad0eee2a6c3c286d71bea096a738cebf1ce61b9428e863524e119de45691e7006e3a147a18777101604149ea87830f0a0abc5d186771cb2286c0b58f890da250c4507841d062b4c8c18a8e71170d3e263728d1922661b5c76a825a8cef007454280190cee4c24372467788ca0e6425d86770ae6166a7a1c03726f600dc1578ebf108650c474489d11d3d0da658d83690c593afe2e885d50ed534b65b793af0c590e6e2d4839a9537431c41e82b30fb619dc2bf8d2d15353a7e37293091ce534fe69f841a85ff0c0c17f876c9d130c14184876c9ac70ae47444b07960e2da458f8d6315b1374e5ba8b131656358c5714d2b96ca4fe45ba4c0d855a1fc43ea4bdf869a007c00d807108ce21245ef42af91620aba253c76910c90a865898b9f171a1be415042af806e129c03a82af0e2a1c5c389806f02d62fcc340859d115a20d435a82b903363a22536c57d14d92f1643e8a31137a47443054a6d90763032157d1e7055d244e2e785cb1acd0abe15784a7236e21c474f806e894f00dc25387131a563d0c0b58f891ba5129e15784a708ce4f72253c2af006e119c2328843286200dc3c18777115a0abc253816902d61034536916712262f5a253c0370f061ddc45682af0d0219ec2ce857f12261ad49eb8199094e01ac536c74f2005210e7398c9118061db236cc30f109111fe3db922b11210abe45882ae860300fc020876e855f00dc45683f91a560abc18080730a3e18f432286510db10c0601b937b006e22b415783f91a560c0423f921324de450c33d447f87f200dc8fe89130cf2459c3e089390e9d0c0645683f90eee4e248a193090cf6210c86e42af806e22b41fc8d2b055e0c04536847f23ce2f126c6c51525112f1669580371436484c542c51b178929b603a88350eee32ec53688c50e8a1d0c0f685a705722a12536c83b12723ccc28d8a6c9a5739e401b430186020d349ba8036860334ac01b88ad07f20abc41a88c51dd64f543418a1b060200647428d8d0f0a1e0c5d18b871d7e21f26c6d3d521ba13d42888ba508f62e8c5c38e0d169a28c4704822f221a0c548aa84cf1b1944361f1824f06360a2a775c7770e8a1d0c86e84af0b4e396402092b91d2534ae1578037115a0fe4052884312263bac86387832219210e45687771dd640f40b190e70f921a02157c03717e63d0c15791171086286c69586789c1f2db45ce8d611c1d44ce5d18b8727aa107421893231d7f0c54738cb4d099e2d7a695c0750b9e36742b785cb1ace1e1495c91330ee52d766988b0288f711ec5ae42af97e600dc33c867b02d23afca1882af1ce111ee5b689c917390abe15788ad1a5612d421990dd20ea104c3bb847b1016241275fc67b02d22fcc01b9167258e10cc731803f008229b4036876f1d7e400a937c83514364c2425d859d0d6a439c1cc82b8a3fb0fe405290c70032005c3a751fb8e2a1c5c3a7514390e237d41a69309287911fe75e847f1225210e03a8073108619e288bcbf31076459c49c806e9dd70fe405290c70032005c0208eeaa21b006480150dd8ede1dac1868848a0eb1e14127876e9dd74c7477550038a423bac41e94149e8700dc5f98e789de3144493e42558eda09540fa947525492f7e3b98eeb03ea51d223fc6a708822f7c35487fb055a11fa74ac8790a8e0a4273cc7170e2a0082739c76f22461daa730c51109b628ea6cec5cf0b961daa65dc76d0ba61dba659c50120e931c61e890de97ab1bfc3dc4af18ae616b254dca0f1d120d3403649d1869e32ca398ce7311251526171822e855f2fcc15782a51a5601b229cc04f052512ce10a87430b3e017a1b4c9d116350b36196836884a74e241a38df50e1e097c99b42158e8e0b8c3a140a5814a05a41fc848300d50296038807315e1024e1f38e82806f22a4015c093014a00ac36a86d10d6e00dc10a864d1162094c4568fc910162f547298879020a275c2a4873108d6013455b80210a1e155490a80d90b464e92129c093042a22c40528538842b22c401b8253115a0852129c0a5006e024c01586d50da21adc4568ba504a6275ca3883e31d061e4451f8651129a013c6c48b5f059a08041478cbb14710b3616693e284a7024c052802b0daa1b441e684b30e624f2c1298a798e1e3792259c3cd1d061e443288637009e0044a518f81253100de04980a500561b5436886b70c4e22b425988b10a722f547298c7127962e8c68b8a9b10e2294c37a80ad174a2d7c34a9471147a31a45c8888110fa2cec2138425006d14e65ea8d24896722c445685390966024c052802b0daa1b4435b862716be3f245ea8e611a2e29e454d88711cf21bd452980ad17461a546ce8b91110221f459d8427084a2e9401bc69528e22c945778a3f148617d44de8d8f13c2330c30980371e42165445d8d35131a3d9411f8e6d0eae20847af8508953721bc1a28a9b004139e618d8d170d6e30640108ba30d2a) (ReplayFast.packedGroup 6 0x3dc03592e50a224d72a45c12d152e1e1c1f0804b246e04bc1c294511f8603dc0e1806b25ca125c28882730edd521628a94758bc2155aa37c12d152e511c3c383e1009648dc32c84d70b5200f41a294411a0e513445992fd0a9551b6a2a84e51bb9518e5bd90ad16dd5186947879321792a5e32c8ba1025e0f8402583270f32480490181ed28ae4b2c10b812d0cb2518401e84d71742012c3cc85e7152e155aa30c12d0cb20f8402580f917421e642f38a97042e155c2d48ba1064e2194148830d04c5516648c868516fd515ea288291092e0e9c131545180ea01c418d82911922125a9a4c3e100963ad42ad855903b2168467cd2cb2692017a54bc3e100962a5c07d85130a1e03fc01e8cf91f852a5e1f0804b152e0a4490181ed28a2511471980f9049a3f0c2869448a88b098c03a8071288951461a2833f04c601c40894a97892a2a5ca26c3271741512601e8113042e092414754458a52510e00e81128d7b2d845938b930d7a2dc2a20c0f703ae39f2a1dce4904a24812a1cc70b0ef21d0aa1bc201235e1bd43954bd3811e06045e9543587b23be294fc0d707be195c94f8148a86719e40348e9e970317cc5c052ed81f64bb288ac34106fe445406b82e300bd386e38587771976386aa18c649220a29ec996542f83ee21bc65d876d107a1f040348016a10717e4841542d967a472c587489b9132226c0e454278e1a40f43a48227043e49cc2ce805e96671aec59951e5a3ca4272a12d44700ee3ecc8828036a84308c43b8541fa88e1b4431a90dca82b1c144da54138e161dec73943fd96ca0ff45c65285a50a2d82a07c157290550363bd9024a8170a545ea54078fc61f9446b53578e164d5aa01c231072d4ffe19a86f924454fee1db8266a31b05a48c653f9900221929f0c70b0eea1daa9eec34106fd4f5e41a93d388e242729d4c1f504b54e9690181ed04c54e6e38b8a52a71f0b5c15c533f844a0f6c1be533784a24d0a868c8df116a03bc86853238e2e092c65d5285969e133c5c45085803a421292cc70b24b1421628792848d7b2e9c5cd86ff0be21a545618aa314e62e247a18d45244a28c419c833719b6421436088e31eae1af2838cc110446017a360c6c120e14aee0f9822ea42b485499f521f896a487a70dc70b257500d601a8e1aa63b1c4c3c28b6c9317262c2844d2d969a3d7c6964d5fa1fa357a839d0730d013f2e32a8fcaa6170c1420952c7879e012c9ef52c38f264b0a94cc34506fd44263bc870b042941ce2e584b523193b1e1f08ec69bff087c8844c139bfe2e8a5ced00d182641ca2c9cb9d0df22e2a2c7c5930b1e1baa937c511097548ae38a871700d944ae2468493225547f63c3828a9ef7089c7bd51e7a2be17bc3a145db8e02176a8acd48507f53ace1908eb2a2870c8c11082929af317646bc513d8e2208743a2513381aa0e1288bc32305260b8c43250fd82ce463282fc70b1b3a38843a1900109654136190849704ea0b9a801c7150e2e01aa7d9c73b02090c5e2198317092d3e2638584e127123e244384ecf97362e245d38af71e861be47068ecf14613e261a783009be3075c6f84f4397362e243ef8ba69dd7093c9a14ecf9c121ca41068b0e9d5b028c1a844398682227c21c82d7083139e625a8a9c9ce31c544384e5986924dd271ac347128536e64f48c691f661a0c7064d638e1a49a268ec0c90c41333e32b912701aa0f7c667865707be2eb4082887894d328c46348cdb14d23bd268aca7b0fae300653d913d0fb52f7e89e8104978b202c0824b6d907a43f2536c83b22b114862908e7294d7303c7a5822900ba13aa525c25107a24c2a4e8cd9d096a39ca1cdc037073604124b7c51d14d637da470ce3514a51b663ee874327a91b5e41e87da8cef2cec7828b248a9f22a412a431587be292a157cb6d1ac2336212ac037055e095438a87170e260c540b481c709e50c56458803704aa1c2c389871710de0abc2a787850f0619dc3688e7902d6005482f8a0f1a2622b420e93d5062a2e8a2a7c03704aa1c4c38b871510de0abc33b86d10a9e010431a92f302d625bc43c4677806e095438987170e2a21bc1578d191a2a05ac7678d3f115a120441a8d628bd748ac3de454f8a9e324436c87708a9f153c952877100da0c144e8454fa1da0c244e8806c84ab22c412a44f380e201ac1a78d3e84f7347400b4255855e19dc0e3816904aa120c01b88ad0daa09ec3bb878310e20d3c68a857f09e601a43b0883508e21f4a13dc2af0cee37d40e3816904aa120c5e681bb038a1b5401b854f19960d3c68a857f00d2398413d84af0e8e1d0c7a5903d22060f8c87384970f86238213dc8ad0ede49f425d83e309be3a0c95c86b50cb6125c0cc827b027d153e15786770daa095445680730d6e153c2f584f50a4212d4034883508e21f4c40b8a6c8bd70abc33b854f038e05a412a8483006e22b435b876b102e13cc035834f13a23ab43e7841d00d21a0c5d18a9b174913ce2bf84bb09e601a22a7c2af0cee1b540e3816904aa120c01b88ad179a071435b86d700d60d3c0558ead0a9e40ac0568197083a15dc60080e100d21f4c9e986830bd6168c40b928909ea2f1454d8b6519b22dd25e2cb6319b22dca54dcdb9111d29b65d2888f147e336c69644f38b4e13ca36bc2550afe0abc33b8037038e22b40348169179a1b5435b85110976))) (q (q (ReplayFast.packedGroup 6 0x482c02f84d7064e4d84901850d1f02075c09f80c700ee14449ce450d8bce521441885a910c9135e07b83e109ae031c73e849307c2135c063929889af243c905805f055e0f840258787246e135c28685110041135e26b80208a1b0abc1f0804b0f0e48dc010804100960abc3c386551bba4854278c71524dd0abe02086591ffe0aba247c86f09750abe1f082af015a123c1a284f106fd123e020865919ee03dc1f082af015a39f40eb890f19f2012c24782170aaa0a44193831b0a1a01bc7e4450d89ae143400c455581ee0f8415780ad1cfa075c4878cf9009600fc26b85551922143628694748aab010432c80f707c20abc0568e7d03ae123c1398555121e33e402594610caa193c62b841111660ba418685e710ca1fbc35e45558082193c07b8ca7082201d4186830b25062282278c2af015a03dc1f084931cf9123e07b83e11cfa0e142479202855f03dc02583e1055e072c09f80c70082196427884f51742243c1f083270f32480403b9203003e4e72278c041288e193c32a865909e10abe020864f0caa196415784f5174222ac278cb7116c22e9c522869519b10abe02089bb018e243c2aa82af00ea193c32a865901ee0f8402584f1289a0a44208920303da329c03b88b29377243c2aa82af00ea010432786550cb203dc1f08e7d09e25134208848b18ad243e07b83e101a2076473e455581ee012c1f081d7027e01c4020864f0caa1964278944d240610441bd846d1be110461f0804b274a0a42157c0410c9e195432c83e100960abc063801519f20c6c20884f19e72243a208c29122462e842f388650b52155a157c04b07c215540208659055e104479c80771f9203dc02583e1027e0c6ca28837b24051046020864f0caa1964487407787c2012c8a1807700bd0abe02583e10aaa010432786550cb204dca308cf9121e193c94186550cb2012c79c8077242a008426b86790b46155a03bc3e100960c9c2f392010aae135c01f404181ee0f840258145234e3b1c05680d5018e072c0eb807709e229c42aa89bb008228e4208944700563ce41574a39808229c407b8ec703ae012c1f0814501aa1e1ca09949100324822208c411055f40bc2ac926b0b42450c02f404181ee012c1f08145018e13c476381d714e215544dd80770396035405691a70082144425a8b39055e10463cd890e855f03dc763804b07c2051406391a701aa01dc2788a7103ae15544dd80410a2212d459c91010032004418d84f5039602b48178a39052242f42ec822106f60ddc6489123060a017c20885a50bce1f5c4878b8f11523c1c5b78b2516be17c45c882af211e52045a04b39a88e00ac79c8679242e40ba4ddc63f0a1e26ea538c4f101ee4b6459c84f100960f8407b814501aa469c538944700563ce45a5832100be17842b78e410ab92d2e59c80f700960f840a280d5288e00ac79c80c7234e0a4490181ed007e0894110850d23024d7402f4b39a34e012c3c385150ab6178402f82210642480a538c07501ee3b1c0eb83e1009629c43cd920d225612549cc8b3894e301dc07b8ec70396012c1f0814501aa02b4487cb6116fa2dc46a9874f0d72413a278c04b09e23f0c77e44f181ee3b1c0eb804b07c2051406392830aaa4b4c07b8ec703ae13c22aac2171696005a278c643250501de07b8ec703ae012c1f08145018e03548d3844709e241dc03b93490aaa017c1108321240629c43c3879b121e3ce487153498a1e1434941d4470dc901de02583e101ee051406380d5234e13c483b8ec703ae4d24288850d0032004403b88af26f901dea23802b250601dc1108a38a6fb03dc02583e1028a031c06a91a709e241dc25b91dd00960f8407b8145018e03548d384f120ee143c76381d70a1a006418d88a51e0e144425b84b5051208c418683050fb64e429a4c04b07c203dc0a280c701aa469c2789077088e155402f920b84420c84901879924061e6c5d0455589ae15642aa87990bc2260c2d18888921f01d42e382630aaa243c26b805ea34f0f840688eb583b23ad207bc0f71f871e6c67bc79917411d3e2e494590c1917262f985f116cd13c610b8343088e4df207bc0f709e20f84025874f00e603fc07e81d7217a469c2e4801f2415172627883e10e9e075c75a80d1015a469c07f80f701fa012c85e8073205e06f40e194770b9228e42ac837704420dec27a915d096a017c47485a30b4a524c20a91af11122e3c5d088a91e0e2c945af8b6f0be23364a4094948e9f03dc27883e1009633dc75a93490e9e3f0c289850d2892006c07c8263092a0a423a7c4f1269203dc1f0804b0636480c1488217049a511407d850f0c761d3a67bc0f709e20f8402580d5018e03440938cf728ee17242ac850d0a1e3f0c089831b278933de00f8217222233dc00b94490a2648222e4d47709ae4b2c02f832128ad03de27883e100961e1c91b949101ee3f0c28a93490ab6156406a80c728ee172426d9181193e326c08940f78f0e0f84025923709e203dc0e181d700d63ad428880d10ab615642d092cb152f401402f44f187c2012c54b8787246e13c4039948b291a4b2a278c04b07c22a5c3c39491288e04b432786550cb23f0c28a946f259613c41c282730ede21bc83644f18f0e52447e1851528da348c089801d068a341c27885570bca22caa37ca970f0e012ca379484a923093c18d8290a91b) (ReplayFast.packedGroup 6 0x390c4078cf905c603545b6406d80de01b49a2506d8ef61e0440583d50eca1d84144831b21e939d61a2834310de41dc25d93090f49341e3c28781174111f65d48adf16fa2c9c59e8b710d8e17e473a8eae8897112c1bb834301ae1fec06a80cf0e260f541808b6d08fa017c1908293009e14449378cfb8f821daa5b6c5a909b2017c0278cfa88fb1c4c5b6805d0b3e43d425d926f0ed2013c147444b8e2611f45b6844b25261fe2600c3d506fe41b4881938c8ff30f54946945520da205441390f4889711f41ea928d0e261fcc3fd844b0ff238ec6838385210244541a2907721b2188c26c84af18021dbc41d8273224607540ce81bf092d11f61ea928d29165214a4688a50ff6112c3fc8e3b273e0e140ce91150506125c0df847ca9171dec3c083d5251a20f4127948b251a1c4c3fc8e3b0ee63a2c31154858f021deca4283d5268a20eca4687fb0896122c6838189210236f41a290770af63b8aa46c77b0f020f54946948b88e24e3440a548587aa4a340ea87fb19f211c49c6c5a90c450ff61fe938c8b33209c38987ef10ca16643e9548182ba19fa695c2510f023efa5f4cb5516ea34ac5f48cbea8eb2d843468b7c9df720cc418934498e71c4412f8efa90c331cc2be86d10cf2063c41d87131d7a289c43087fb08e151be28a8ee09f7f1c4c7df546d8e263b9aa30cba715362ea2854c2d5010929b653d867900d24a0c85485a914d94dc6a2993710cfd517e1e28f48a8b3035c02f54578d763a6ca26c2fb17f905ee19b8339117a15940bd4c5998b23cf2a24c1ed04b551162f99222a88342bc61690b299bb1b1c66e90ae9e47081c00390cf06ce0604791543b9f521f6aa13d337167209445d98c0303860eb428e9228a82b1a244338c69136621f43d786669cb74a8c72d42fb911e0bec44954138f0a0012a08c79310094f162d4861ca74b0f1c1bf539d8c3a187c2d48844a6fb1c3c438526b9dfa49aa83ccc4112fa41e281dc7e310f91d662c7860a8b7b32dc41085bd0eb11b361c8903b0d9a238a50bc463142e0ec29aecc57127d4d263bd870b0edd4d1600a9410a08f3e5479fc07b0dd9312e34285f31895384e7098758803342cc3638f3e802f1adc7574015802e006400a9046a61b26f499852ff8bf6505296cc61d0ce212ea969d2ff155932564ca8cdb192a12845e052a58c42169c714527b89ea3bd293ccb650d2a2eaa5bfc33f25212d465a884f716fd497e07f80fb04f600f28fdc76b268a47ea90bc63b038a39ca906cebf1ce60714321520b81761832904c33f07b2464462b825711c13c36786888ea11f22b484751e18f0a0cfc977930d1495469e4588b7aa3031c2c79990f9a4f61dba776cf9d1f6203fc97e4b3997661474128877b0e1632ec99b90f906020d247228eed266529c63068b6494130f4474142bda206066c38c85a709620af402f47eb89c2188c8818748801331a462385f3212e21f430582d30302165469a88bf00ae23cc4c48a090fd60024060835d14e22ce44da40098012023c39084d48fd7311c2f9860b0b2a26cc26784c10fd629c4060808f011a26d43d7925e94e3311c30585951f7229c445a512b8d7e511c59551019c52188427486b2a1c7377c1ba8e851dba1384a138fd2a11f195c94f8ccf268e449c2d386b2a0bb13b42d3861ea0a3408c828504f80b21aca826c41d153540be8f089c6a0071c5c801922b00de4a92549ca9316e52386529809f11c118de968867b0cfe18dc2e6850c9f4b1c54257905c99bf1afc66f4e4f8d8e3df25aad4471f49172672785c916a90e56782945f07292e2e84a860f16a32d442678b8a9c9f17247274883912628fc51e8cdb18d218b44418b729fff21f4440858d1f9305e49554fc38d762c727decdcb24fd3e0634191049cfb1aec5bc4caf995e017a720c6491f7a30526e5c073038a17be2f78fec9b5f1884995809f003a3054a5086429ae728ec6afcd731e05347632b8d1c9aa736bc2458f4899ef089c02f4b9583da3cda5acc251185513fe27d84ff17812d2e3458b58923324645bf868516c52ce682d87050fd529c67f883310fd61c1c4da4a398d0a1ae45c88d83166e2d32487c3d30d720cfc4878b99115a2e8c3448a39166e2d345388b5f1b062e443898785287529c619f83d32072195c8e1887904f238da51cc90f173228e438d8de494731c7c4568ba30d12243c19f83d3070e04542fc86b914de2a7c52980ad01aa031c5af8b951ad612644dc897d0cce19a46b589bf17e226e466b8cd91f0e3f542db81a901e623dc4ce8fad270615a24ddc7130f0a292a487c90f18d20cfc1e989e9231e05d2487c9c7121e2e9485680e3194d243e51e89c70bf21ae444984511b9624da35ec4b50aab36742c144b99f5212e2286c1c52505135e148828f064208ba253c70b193e2ecc2368c02855f144426d855681ef012c1f0949100ee0c9c9b08d232406092c7c081d701ee0abc02c82e305ae0b84111904d0372070c2338473115e1954327813f01be49e425387690a82445a253c01d1c56071c22885570bb221647708f6f0dea0a846af8f07112628fc521898113c217245b189190dd50abe0258077064e0f849b09203049603dc02f822f055e4e7428884db0aae2174a1c42af87c20314a2040f780b601742f3822f09ca2034253855680ef0f8402580f7121e0abc3c39491246e)) (q (ReplayFast.packedGroup 6 0xd041a29273096201aa8b2c785244d15261a7806a8a8709443c08e4925a2070c90292fd25ca1c5c3b8810701f2150c96f804f222e08bc147454384a21e043b892a7268a0c749ef91fd0a8615244325115879e4c82889c01f0e2e3cda887c7ed174943d63298d62a1271c3472e8ccb1e960d3c270806aa1033e247a55077905620b49a24be997d22c4a836c8b9098e22ea830c34108313b0e3ea85cf0fb1167e41d8ec28b031f543ed859f0b01401e1e48c7a86f3444c1bc861f1f93169c3104f9188ea424a7acc0d30336187a790c65707be03540a24c298cae414a5e5ca811e064a8c8824b8b97964b425a8c9df13ba26f46348b8b23da425a55cc3e31ca62ae465c8b0c957322b42a783eb169a132e77b8b7b09963d8c7908a6f1746390c4de8a311c0a21f49559096899717cc4ef89dd137a31a44d98b511c5e30a4265887d212e19a455c8fc89def1aec5bd4e759ca6013a721cb4d1c5e2e1a36ec6dd2689365e35d92429aab063c02f4d0d819a01aa67dc32d1b2d2fce8b38bf300d52d0e66d89bd0b921d3c5a1425fa2da452a096d111067e506c65f911d025a027ca3b916304be13843a34cbf8e1634443a285a9221d064e0c9808294430ad45104bed8d122ec67a38e7696a71c047ac4b1d89ce4b0a2a9c4d90aa5220e2768bb100d51fe632192170c791da63a28743044e13a402f4407880e4d12239c70b0ef20c621b4c2e304550c6675f8e7285071c4c03a883b22c900fe01f87130f0a0a0c9cc831907fa3a141b443fd8e26167c9328cfa86d300fc141939907aa1e1443c871300da0da42d483fd068a01ac25d926f0a3a196a1fec7f500ba016c9cc871321ae377c06d4369807e0a0c9cc831911524c749f7806d07aa1fe41b4837d200e0b8c40a4369815a246498e87dd067e0d1477180db102e016440a8ddd097a2d7c30989b9137a3104518922d10fa2eaa18cc78511524c7438993ef00da09546ef887100d630042bf80690b564ba43fc4283807e1c4c9f7806d0fba11149659103086240f42cf94b90f0a120497a8431083a0f5443c88a912320a0c313864d009e14e4100831907fa469c23983690d763432239c6bb16a50ff65c686bb16ed0da68d384cf0be6182c4df8bf11f210c665d2891906322e8c43f8a31137a2cec7578b1d163e2c5c1b485f316310da65f68b5e863328fc51e89bd18d221fc5a88b62850724642e48f0705062b845d58b7316522cd48ea8d7c8507172443f8a311456336c6209417050613d43b5881706322a6c65f42838c5a3bdc1b4403f8e264fbc03687dd00ee390c81e803f083a4b2c88184310b3e2e843c292271152120497a82830b923c1c48c83fd102e1dac27a8ba511062cd443f8a311456336c6208b3b1d5e0da21fec91917463c1c43f8a9b146226f41fe431996ea2a6c5b942838e2652e213ecba316f62d7c09cd0950d1a355201fc3d50506031c01f806b06864afa01fc2831cea00fc28d84b50a3a0a0c9f78e43207a01b41ea87dd04fa205c41c883d0ec21da49a2828f051604e41908c4508e201a47838ba71752223c51e8c6928ea21f213ec3d5007e0a0c389827d0eda0df425a851b003e1c4c9f783d506821f6c5138ee320c241b418d831884fb00fc25a801f049e46f41a08ee2807f0a0c063806d00ee4fbc721903d195a1c4c1ea827d107642043b9824b007e15ec247837c84fb4fbc38990770ed61dcc3c2824f04fa4d1423988b2a1030b8c10b881500d6167c25d5077850601b403b93ef1c8640f465687c1107a4d1438983d51cea0df424794189ceb1c4c8ee4e7188ce104a141c28303ae0f549f78e43207a4a348408e7100ea20ec87a90d7174139c69a2931d290d0a0e1ea93ef1c8633e42cf8385207a4a34238806d00ee32b438987dd1cea0c6c141827305021db43b78cbb027e052440b88390f86112c9a294930c72070c0de8417174a24647838e71111e339c59a4e7587aa4a6473a42798ed609e43b94e7587aa125c84080771cea0dfa830d26d060e410623393449ceb01ac228871306822274247926d26121f6c40b88391ce32e9448c8f07111e36145af8a3f137a2d42721c05b00b2111406893671029361e984876b2496437213ec24f04fa37c49a24c91a6121dcc6578c909a0f1db465d884899e7191432085170cc133769168ba4995f071c6c34c018e264d144e8904096db28fc50dccdb1e6901be4378343068a286a036c3d500de0c042d4859f0b5648bc036844706fa085c035871524de12ec98488ad0f49204e2fc8cdc80db01bc18085a90b5648bc9ba806c901f1e04193828a80db01b403783010b5237742cf83d500d61c549378c0101aa0dec027880f0f024182407cbe5101514e61ea878526b1112e98192f480db01bc1ea837f06fa033c10b844b00d701ac036444b80de39c2180c3d51df24b2c657406f87aa21bc1a183451a0e0c04225806f0a7213842d4881319f203541bb8b6c8a7301bc683844b068a0d0c437830107aa37744058327101e167c2d5926f0c4603541bb8538901f01bc683844b1bba202c4098345068621bc18083d519f2017c06a9143009e1444679406f9a0e112c1a2834310de0c041ea88af115a01bc6ee8e431cea203c67c82e301aa41da73ac86f0b3e16ac9378e74a0ef203c19082930516013c127851124de1dac6ce9447109101be1ea84e10b52) (ReplayFast.packedGroup 6 0x8849518087083a0dec31184bd17462e1c7f3872e810f021c1a28e00810f160c11092a3288e01ac5aa80870c4612bc33c90ed04f1021e95180d70c32017c542808715e101bea23832109224a8c2c18d0704e60df46d4838500de2d549b8458390de380473c45479a42122497a44d781b60a8418d8653009e19243c283e309ae094406d831b0c921e1432982a1009e0f8c26b8231115a22c45d19447174a2c342a38b25076e2b722a3c649164a2b74a238c2f0a8e46840768b6e8a8f255c4ac8c69147e3a6c29cca9f157e2e6424388d5111d135e88984d688f73bec3b840e18f0a0f4407043e7a2562c6a18dc3e3210d0c0e1818681179e4caa150c65707ce421a117c65101fe42fa06dc0db006e459411742698d96326a117c03701b63e6445680db116200dca23825504d208bc4378e7901f24c4a117c0370f0a511c456825504d20944889822f0a7232ec74f82a084d32e8c5c393d504d21be45cc42a18f0a094429c876f243e3cda134d48d16be48945b7422f80e201cc4248ba517462e1c9ea8c9f21ba523427a847b0df227649d7922281b722c406d41678f0a0f447298e59009e03867ec8d2105ba08ba06dc269006e1e141f1816705420c6c06d8293221a013c9a286d5178d036e1f1801d0036036c01b8785288e0954456822f00ba016441a858301c22274729804f292248d49a242a182ce0f8c134801b01b600dc3c2944704aa22b4150825106964c4c1459087218a08bc41a86368637059c1f182690036036c01b8785115a1b4428f8bc722a250f40278293243a08ba0b3c3e304d2006c06d80370f0a511c12a88ad06361254244816710de39241508e530a8e2e940278ba3164a4d1497984d70da21914a1e823101c619ec34192f1146225649228b3a82cf09a406d80370f0a511c12a88ad0a720a84843941f0b2643749a2863902ce07222c9d447115a2e945928ba327aa00dc12a851f1b3a1daca1e88170cfa1a0c6c284571675151e36a83028a731e141a58a4a85432cac1508593167e2b8466a8b2885430a845854303803a01cc87e4269a88e00dc1818269003e39e43c29309245641d43b782511bed09a64569447060600dc73c93d501b61e1412a826909ea14445d2865b174611ec95782a19c5614e45954269a7aa1dbc54e8251102e38ac1508b2b1c1e14e42c98b63167e09a45884539a7aa2e1c37c947d0a72108c9128b028a732b3c57f94952766039a181c0371cf21e14a23806b2646092c605876d10920c0c29c83e31d2914e6a2380370f0a4c8c125876d10920c0c02791c681b700dc3c29447116230d41ee85391cf2036c75f941f21ba196c2a38511246e01aa06dc53901b634ec34040db806e22c43c2944713a22d5402d80db173d34ee29c803711621e14a2390a5173e2d54a2380370a7242945cf801f1cf230d44588785115a484c9378d870cb52e7e458806f175e01aa5aad4470ae6274229cc8b1288e14e45d24a1b91622c9229cc037293a006c1a2853921ae027c97780ad115a22c49ea83dd288e09545aa8e5314362e7a66ad39719a92e7e5188a3f28e24e5c6a18b5e96ab22b49ea8ba31f4622b45d189bd170e2d7c34a91d10c2514e64569447006e22c43c283450a724f541ee8255083a0dec248848125ea2cac7298ba5009e2e8c148887f046228c4515895912ce2c9459d8e47248a052c6e44b2ba7aa34ec5cf8b41171a2d545958bab24f24ffa69dc48728e228fc51e8cdb18d2505c9f9859315c22ca466ad4671a762dca29cc037115a22c41ee8cd5070210740568539009e394c9ea8d56a93b0f7402e8221293a0d149658cd4a93b016402e80db19f1524e437937586864dd2a46cb25066a2ceaa45cb99164a121c9d786f915dd4abe1e89086a00701a49414e798e2a1c5c0354baf87ba2eba4e8c9d11cf2400c2aa522b8a3a2a724e8c5cf10924abc038922b13a1521e20c8a0f0571521648c84cb174629bc54f8b2515ea390c5c3832d076a26e44e18c47137a0834620895313ba28c41b38ff728ad51d648c8b4d1e3e2e1aa10c4571f0550660028acea73320fc4209344a71b2dec35d89d6a67718f432181c51cfe1b8c2e687d29ceb1e449138d8907ba39d26fbd33b109201cc6fb533ba67643b29bac33f068a4c2487c5373865e26ba6f4c5011bd234ba555c3ab07522aac00d825c96af1aec5ab4fe99de62d92726cf6111ad2136039807110992e0638a89d0815702ac03541fb89ea5082081c18f21ce10540fd82b8807b040c01e49a397022d92365c64d0f06145c5e385d50ff116e62dc829f1282268c03386cb270125e63c58e4c91eb17e435c8689125e37345188a2b19b625f485688f50cd1246e63489b3110219a420e814b082d23f624888648b7f1afc6ac8c9d05f6069c230897911fa246c03381d30b7e381466d8fe8a6b313843a453218c9e2ed297ec347092e4ba416a8412a5d30d1c04282fd082545b64bf89e71372307c1b2860ea1f343e43b550d3868645b21edc3db21a54b7e58186bf288e2c4a4aec0ed077235f44ae8f3ca53336446ca528d81da00626a9c33f1aa549ae935863ca4db14749ab5265a21619a290cc01f0e224862373c0f90dcd492e3888228a45f0d0c8fec34500d547b606883c506fd032e065806a8a7714ec9b951dd81c600628ebc5d52505475667b837ca37b1afc07191d6a2db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f8c1c08b3b01aa2bbc2f98b5e813f0f9404091f5170e22a404f8b0d166e0cfc4878b6f0202474c7a48c652239027e040809f06a60f944568ba3174a16fc5b785f90d8e4f2c3448463068e0ea429c82312722306403581f50f96246c51e45bf87ca040463d93ca813f47d45c38081188622a45af8093013d14e600d80f9223911861a380a5950e21c2040c461137e2fc40408657054214e457a88ad17460f940528c5f0e262e1c9888b9881030204454848708c2311c4ee89b9137a2e945b78115153e2d7c9d7817519ae343c6208e050d2a327417d8c7f0dda06bc03d446188c202045b7853916be16fc5c388ad1746210c85545bf8102118429c8b5f161a0c545a68b6f099e35dc45689d88a732c341ef831501022dbc32b82a1199e317c0288b7b170e243c844446187ca22b44238657149a317c05287151cf23474064905c814b195c62f8b87054229345a6805111522e945d1835328122bd443c8081090e2dbc3a68abf153e29bc052853908c2277c4ee89db0b7e38246348c4100c60194988907b1fee3a8c4698d5888c3317c5c380811152121c5d28b6f0e9a04547a886ed10ae072c23045bf841a277c4ee89db1c12336c6348c41216a1cac83d8ff71d46220464e82fb10ce1bf469a90d121f514e65d186830d122dec30e8a6d1789118662f8b87041a0204454848716de05240a380ad01c618bc433886b1bea1cac7b48b24814b195c62f8b8705422bd41068a4d169a01445d188a9174a00141a994090102121c5b7874d022a2afc54f8a6f097a133468e885708c2277451e8861193a072c0d385bf08a205240a38387065a0ed405680e3022607141b59463014a2534518853888c304543a6808116de22a45d282a115ea195c62f8a4d170e2d342668857097a3474028800506a650243028abf153e29bc4f48c6912964c447fb8ea31a6a22ec4ba8a0b122a25bc43089db1882356464e82fb10921184412832d076a42347918d4892df04540e581d3028e067c6fa811290c312f499386ec9093018c4244857957e2a7c53789c719b627a463489df147e38149888ff71ab20bec69a8fe5141621260328824908f22b45d1808116de2d7c8558843170e133c7cc8b4c908722b44ec8b5f010222a42438ba316de00cc3bb870b1506271c4ee8d2c8ecb1afc34a90ab1372311c4de8c4113ba28c444982fb1ea222047e390fa8e5f1afc4dc8c47137a310463f89dd1c0a359417d8f3e892b27b47b9425596be2dec5d18689157e2a7c5378c4700121d3a040c2551152020212ac7831f3a09a40b6c0fb25c90206328872f186a014484788ad16be19443978c3500a2495c3bb8353169a2e941298b25296605b404084570996095459d416d8ca230d492b877725160f7c3218145028e147c3b2851d0ec2031ca25849481032d345af872f2966194461a92570eee4a2c5c384cf174601441ef8ba501f603fc4218e430c16184c5bd8867015a09540a4816d092602041c28835040219ec6588c1e908703fc4dc89bd188228c4449889110fa1adc77b88170fba3b2c31e8ebd28d61d94976472f84a62c348b28af50ca20f9462f8051115a2e8c5d29409108608bc5bd8689108d08be32883e510f21cbc62f88ad04a608bc4fb937b24e24c244b7864323124b641cc810525a6202a423c65110f21cbc62f8b87041a094c59283b517460cb4423836b015a38a495081490b4e06543594847929e25345f88a31262221f45cc87dd24e2147499d4843974a00145a68b5f04aa52145bd472f9cf21d749bc4675803e14748c044958926122c0eb8495277e4d148d8831084a70f4c3288f5b176a147c12981c70cea21bc5f14253908e094a33ac651176a147c7ad81c717c6300c1a4834b192118ee980846d0ede0c641d392ea87f3111424b4253a61218ec722421d838e210a049c21d24722d7c1298b7b0be61a143288093170e390c4dc88c922ca2e4437b897f26e60cac1968b3b164a4a6c5da8f5b08ee4072129c651012600dc11784d710c24c749a2421d86a62d7c5d28add017a22b45d189d9043a2d34027825316f600dc12a8b3b18264bc41978a3104ce25341db8d47164a08047ec4253953e29bc35d93311372311c4de8c4113ba28c43769097039e10a4a26421d87c6394a04fca3916dd00b643c94470f122e9401b88791f661884a238e830e5e00b49e8846318f6027c129402d8f1200dc7d9861d0c422a2c5cc8789114e02b401b92a31f6622b47a086ff1092215c4fc8201144a0b8416e821d14822864a7188910d6e114408b83f9082e2984016806b0cea049c209848f182a13d458183e718422baa42bd4470f12229c7d98037115a21244fc8a4129c6224435b8451022e0fe42199389005a01ac387874905be29840938c15090d2126a2388a7006e357427a89d70d6e1afc7f688568e5f00dc43c8fb30c3a4a8ca2387891d06110c1138d4f1982340a365c4d70f4118de951861d0c3e4d7c27188448b2722c426bc06f01b622b440584d70f360414a2388ad27aa05d42488b6f220a1a0c43e8a311456363c6208ba5010f2e645c88e67010e357226bc3e301b601bca23827916de21e43298491974a28645a68a3f1b1e2e1c4538bff172109e63248c8a84e7511c5d240878d6e13d47f6406f81b622b43c282a10636194c02784d711620f7491b93d51016524403782930402) (q (ReplayFast.packedGroup 6 0x121ca3890172042008229cc16100d5132ea0c8aca88c315fc2708e5a868b2e9c5878ba9167a0d145934317965e2c045b28fe9062d0d3e5818b7516362cc41a2c457062f108c3984285857a0a142a742bda88e1fcc3f688b2850b40f40b187f7254619fc2bf8255999605c61a68548824f4d1441d8d0481f7511c243409390de0eb40fc911c810f31ec8979408810301b4a064041822a02045c88041169a021c01b8b7b012619445b785012182271c4568254812722b40408087006e2dec0208b4d172203ec4e3809321862dba049c09320a903ee6238081010e00dc5bd8b5f17461a342f98115157e2a7c5378126812722a45d18081010e00dc5bd8b5f00822d345c8811507ca03ec1428b6f020231ec59d80930f2201446a9893e81272e9401b8b7b0d762d7c5a68ba30d1a17cc5c88abf14de2e1c3d08e4328ea1bdc9fa84cf2282099404989bd0676385c3f48e05042103ee5928ba50102021c01b8b7b16be2e8c34685f300822d345c88115157e2a7c537828516de03ec59d84570d76224c51f8a3d137a049a07dc0fb02e10a165d2868d157e2a7c53785010d8e393c66c8009138d05c65928b0d065a0f945d28081010e00dc5bd8b5f17461a342f980411722045455f8a9f14de024ca3a8af500a24e343868239076a46dc9de80e32342255c62381278012183207dc3eb07ca2e940408087006e2dec5af8ba30d1a01045a68353068210c41bf84cb018e31cc742409f97222d344ac8cdb2342430c0718e4116dd021e0938087164a05c4586832d01022e4432b8041169a2afc54f8a6f07ca22a45d28879013e1e44270906715ea50249c68b7b076a0a145b780fb1cba3b72142c6bb047214042fc90c31c2637a44e78cdb1046257c51f86cc8443034c352861e824f05d4110809f02e221ec0208051010234740438657169a30a443a88a9050a02b40698ba528120af48828127005a4e32093cc73207a39740938ded00d50af65c88b2515ea08e45868b6f090e14044eb8a87207a1d241008a2518421f5443388171c250a16950908a844346ec04f41718cae03543108041010e044c0b880d507be195c04084bd062e0d0c8938c4500d6169c1108385083a221c15e8ba3173253247418b8684430884142929f00bd0c5e06a83df0cae470c81b8baf044201ac26e8f5900bd05c632b801b003a0d1468e8de3224e08942d38882822703541ef865700a24a7c6dd8f21036e05c4847811321120d14274903722ee0e020b8cf2107be195c6dd81b71a3a4d1c08940878cae05c40438bad1619021e4548ba502e2195c18b8b6f151604041e98879070e22b463d808727862cea18bc35302e2347432b83d310f2020431388a9174a121c04f879128120d1c23183a9046211849c841719152195c1e98879013e1cfc1438b0d010201040b88b6f20ce2dec2fc8791174a1b1c0028b3b068e14e42309392850f035470541718202390204fcb870cae01045a6808117220f944548ba5115a2e8c61487a1013e034c0ec861f02921a0c352819b050e2dec53086bb08a2224c51f8a3d19b631a48618e0d16de2e6407d92a1150e05c2052c65710f1027e02080810f420f9432b809f01aa33e47e49126813f2c3404388a9174a01040408317013e02945bd8871150e2f7c68e40a5961a22a45d28b8700822d340408b910d7602945b785f9196502960208081014a03ee07d8e411a390c5e5d186cb27aa229c5bd80f98d12365a04fc0810082195c4548b0d010e03e4437809f024e18740b8ca7b02e22a0487287d282e339fc7dd863c824f1acc2ce85ab0fa6370499d409f8102010432b88a9161a021c07c838717462e945c88b870dee049c59d8c13013e50c422b88170d06465a093c86f07ca195c72e834f1dba15fc0b88d6d0c3e187433f93a31c821374422840b024e0c5a0b8cbcb102e15fc34192a31d8a1f74921887d0d6e28c48dc8d8f1abd03e65d28b91170e1bdc5a68b6f090e12448a48cb3102e17e45bd809f1cba0d3c07c806a813f21bc08b8a4f14ba2272043cba3008202044548ba517222e1c37b8b4d0cae0454592808706920d1c1a580211676027c5b78491229223d440b8b7b01f32a047818c04813f0d1c1a4886f0f4222a432b81011eb62ed472080110d6e4b3c73f84b5220a481c77186831579021e5928871174622a45d2808100822e1c32b809f150e2e649ea84911b722dbc4fa8a3d010d027e71983e51a3a03e48fb8bdf18f605c2020c08107ca01045bd9447006e333c04f8b2518864f2c2df8463068e121c1d48df50a7208c45439390813f01045bd8081006e0f945178b87199e2c345c88659013e16f4421c32d0dee0ed46d2409f80822dec0408037199e2c3419683e5010201045bd8037145e2e1ca238ba50a562e4408a8abf153e027c2decb3715e9027e51e89f512ae24cc11c83b510864eac2de8391119d01060208033170d01064568ba30d12010408a80811722027c59288a9174a0cb455f8a9f14de1bdc59b8af5076a08344e284290856211c4f48c69129626d44b5907b1e463932423c2391266255c4fa8a3d04d60e449d585bd00f9210e11c83b518d901061f2865911522e945868041013e2c940408b9114522e1c37b86bb10ae2cec1a084312516198c42191b11e4a211a42bc33508ae2bbc89a85f316de2acc5af484788624184738816e9087) (ReplayFast.packedGroup 6 0x7600e80de82df00740b7410f803a043a00dc01b02dd042e00d810a821b006c086435184a6059e8f083cd284e059a194c21905120a2c3c9804e862f0f541fc418980962eda06ecb0316ce037456a40a78fba1fb43f98021014e02140c488a9013e24642e48ba310fa2d7c7838a311fd626f45588b5c83131fcc3f68ba300561f743f687f30042029c04289190f22489c43e8a31137a2d7c56e8b7b212a02f4586408580561e4413c802b010a00843f987ed0fba22a45d18ba517222dec5a68b6f23063a1c73b40858f2243d2015c7ed0fea40f40158085014e1fdca0483cd08c63f5c95c818925d2125a136cc412325037605e825e813f010456e40859152443a015c7f30fda2e8c45487f30fda00ac01080a70fba24fc5d28085013e224c51e8c691cee2dea04fc021207a3c1c3248a8b0e76424c599408592322bd443e8b0d146228ac4ac8c4111263f0c19683b517d639f2015c8a90fe6008405387f7207a1fd43f687dd0e1a114404f802b04da0c5c357891927964ae473180851e9629aca15801d095e03745d28329092e067443b8fe10c86332c7838ba3081e451c3ed4329865224643ee81cb031207542cd82b30f8600542eb86b71fd6285218bc26d0056114445480a700421fdc81e87f50fda1c3439d93cb25720214530818903aa10542cd817105661f2400a848f0a321532042c08520920bf403a807108261f6c37185e924421532136c7ed08a222a405387f7207a1fd40ec826d27960f9495c8497010a0bf44398417108a4da2136c3e5207a07640158051013e11443f980211152029c3fb87f50fda1c3467186af12323c1c2e48317257209b424b8e81010a0bf42cd43179fd2501458493c8805700cc05384510f1e0d4404f88a900421fcc3f687dd0e1a0c5c326802a86a31fd438692b906a10c5e04f84511152029c18b43758d1a35ea015c02b28090c5e3c787f30fba1c34514848d062e0d4673182bd99964ec40b8402b80562e8a04fc2bd11521fcc01080a70fda1f7404f94051746288c5158c4128e2223466e409f8fda22a405380210fe61f743868ba3161a2bd45c88041164a2dec11c81ff0a9a39dc8db86491462027c99543459dfe18f2188c2b306210af63c790f4850744c4087426d833a4db409f40a79152029a066cddf183201aa053c70d1d0a1fcc010903d0fea1fb43ee80a701ae1c24a1a83d925960cfc1c287410c462a2c34186491e0e2e8c6739470814f1fcc3f68ba30fea4b2c1ec8283067e0cac3f980210fda1f7438680a70e7a0e1405689190199029e96583d910f2246443e8a31145631045d2802b28e239d43288fc3014e02b41c2820104da0af408c8e7c857b1aec576411984720462136c6bb15ad04664ac8935077209b408c839285071fcc01087f50fda1f7438683d925960dfc48c80ad1bca2e8c066c87d146226f405389a314e1029e48c887d1456310451889bd28e22d5c84a8b7a8057246478385c9005651c48b78fe880574ce448c8ce680431fdca23828500420af406680a70055033615e8021050a511c3fb903d0fda1c340668777014e377c2df803f07b2317c888806b1bf215fc73091ab2866196c0288aa10dca06ec0cc813e814f1c3423080a6819b1c34066857f235614749d1816187321b5a066c70d014f21c41ba91fc80430a0c3868021014e1fdc1428461072a4a8ca23903d0eee2f9c43885bf285e0d440b080cd1da6187c9b585bd0dc90a0e3f9870d014e1fdc1428461072a511c81e87dd050608843258ba9270e0d12141d447050a1fb49e587f7014e4a8c01087f50fe643cc141942f1b010a0e3fb8285014e11849518021207a1c34141806b02c2033476986230c3e139c32f93e7220e39ca1cad021203601aa053c0210fe60a143fb87f50fba15240538ba7167a2c3c5b08adf08460cbc34a80bd249229fc5b883bb076e2bdc59390f3094e2ce2053d4470fe60a1405393c90e1a1f743f99447050a15240108777014e0c5c2659495165e2bfc567887d017a28c44de83950c25132ea2380a7127d0e5672c8f4c869f1a546984317a7920d3c18b893f16290d3e5a08b6515c62bec58983bb017a472a18bc93f2802132ca4a8aff1a8602f451889bd129a184c7d58cfa814f1f743f982850fda00842a4870d0fee1ddc2df903d263a00540ae831b062e196c9a788710daa0cac8d586810cf6303c03592290f821a0c0ca8201014e49840e4823108a20d3c5b18b1116522b849f183b718b90d3e43e8a31129a0d3c43e8a3112b20e3c56e83b716190d3e58a8afd159a2c642118d46862f1fcca23802106361c343fb82850eee16fc3ee8549263a005473086cd0c9a1b841a78231062d0d3e5d59397166a224c6c98ae6862f0c5c5a0927916ca2b8c589924916e90c5e1a78695296a1afc18b434f90fa28c44ac834f25be1afc1f38b3115aa115c1db8394869f21f451a89e1145631045188317069e48f476d46e1a88e1fcc010870d0fee0a143bb85bf0fba152498e80151cc21b3481e815d1c36205c3e080690d021a0c35b8be9111e28fc51e89bd18d221f437046cd84a240c22dfc57d107650ec65d45bda07a0574a40867b0f824f9c79942838afa0a0a2a4c7ed17421fb402040399392435401c92248043511c3f987ed050a1fdc3ee870d17462e945d08b3b161a00ac8df800508c228ac3c882791882))) (q (q (ReplayFast.packedGroup 6 0x2cec5d2809f00822afc5378a9f161a2c8c6098a07125e310c54d85b5039e07445a688230bb91b363e286830d464a8c56a83152036010432481070d9a30542e886d5241e148c6218b2295ab2e8ca238ba5183215fc781833f102e304c54d86b7090e4a0460a47c5a03601043e28c190e32459c2bf889d1dca01a49b8936b25051f16067887115aa1f1499694530ca6188c94984ec95ab0c54a238ba518ee2b546219365281131de067901b288e2e9402091050c46514c03594770afa502452d928307a2490256ac3152036511c53d84ed23be286402e8e1d1a3252621dac347183237d480d8bf302d60ed433f8013268a496c6fe46758eee19d241ec817114e147479942cd88460b32328c8cd110210741ce94648737511c63b8651006e2b541d3839b146226f441e43a798ee18d4324839b14623824328864d0a9e00dc43d8ba516be2d34a048b99074e20d44628a3b16222e1c639c4cf1d9928ee3bb8f2e907b153c43d84bd174a2d7ca048613015a0e9c9ad8808873719242a788cd006e21ec328864d110221f420e87dd073651949ea83a7101221cc385911b0e850e6e324854f006e1c4c1cd463596f6194456e86490c9a31dc5a68ba515ea2d7c35d804507f226f449a9095184202b41e38809283610741009097145628d462089e111261bb4228811f195246421fcc9df146228fc440887d05a60fe22e7c0ad18e50fe646986bb153e29bca26439b8c9200dc31a839b062a20d456793d2874f0f341d3807302122caa1d3c33f079a00dc0c983a7165e51a49a243a7867e0f342a780750da2147c322916325c20fe41d385cf0cfa429490d844510110fe61e6854f24120fe43bb905f285118d63248037073618d441e8b6322ce0c521cdc649006e0e6c18a851d147518d6389876d24561dac12b8635258a3e6a643c71310e248bc9ba857f0a3a0e6c2474c778d2a19247254c73883a2022636c8270fa9292e1e88e5904a252442a380e10e16292c6834bf597ea283c33d867f0b9a4d125fac16917e931963f5822718ee18841bf84e1245d1fae1c087eb07093176061800725b50366273878f0ca615742ac85c501b1313607684f5225a4912622c1711b01202619f93a48fd721bc3f5922e889b38ec226880893ef1c444fb48098d5a38ec403822710120e0c4379359245d202671d82270d5a201c30d8749101227da3bec6890ef911ce7ce864f01fe11cc31e4c3d927e153c46648018e8e1d2c388870f101a200421a815f290d30865bd809f26622c32607d199239e4952605d27f266a13b43104c058e2649c2601c1f110e130060cb841697d30b6c20b4be78d22235a0ffc1ff15960ee457e4be3a17623325e9c785193d21164228dcc979f1c4c6fa4b8f8e2a041a5c1ca31147e3a6c46a4b478d1217e45f687b324452c565c78b83260a2d1c58a8b8c979727a4634872710fa12f47c04bc7947a4d425e2d31b1911154e287855285f31d5c17c8752976f0f1481b48478c920f4c1e38dae90870cb41068843108d2ed60648144975f143c26c8fca8dbb193c02592c71b16075c7ad8efd26891b6e36d86dc975b1a447504b1190f62c447654971883a25c25d5c16917992e7e3c08c4d064e2d9c38a8e3e874f359c08383a70e2a1dca5b3c78104a21dc25b2c04f26c12d8e36a86d126892d76a478b579b2633b2004c68d00112d563d586669683085c407416d8c8618f407f816d06312cfe28e851f24bd2cd677d886496670a6469c4b3189c61882367c6cf22fd2cbe235846d26892cae19f92b096534c0c1cc4b15a2922da2589d3d5162322c47a14b0b88620d0421d83c108c631ec1d48b09082e0c140fa938f19812c2658481bd00352c26a4b81bd02dd2c062d384ec95ff32dc410909095f748141d44af18ef63ce2576cc6922f52bae103872a95cf208461e4ae38f020c9c570caaf10c907ae15181ea95af06bc4494ad587a2509a567c021062a47943a2431b8c9a145c935831b00992a863ee80f8872b1c2c8b743158e260e52089c2a1062a044a543c4e9259529fe1e38a4d067e0a8432b903900a2124c6dd4a6d878e0cfc12b8a6c94e30cfc72c88710e2a01aa536c3a9184a29ae0e1810c94bb345c0354a4f8cae4662525c39522ce15fc75f9002947336d44f842698f0609a2511d22f10e128660838e4081b3139c4c180d9100a1d2c02e924a942f399c51f8cdb1b1e18cc6748c88942b2dfc947911113ef1c3c03549d18d12268a4e7ce410c41268e35c8dd1218525d68d78d709107081c4418ff092df31046b2496d8c9a321c02687830a2e49aa48dc2570079243e0d381d291eb069c37648d38d8a4582467c77b094e45d2004cc4700124252441c86710d625aa43acfad0e521c9c103906c90c31c5438b947690af46fc422c96d21b51fde32392688e9f16a44084159807a0564055473d8a5a182a39dc6f71bd11b96302874e8dc3007c60046d3804a2f4a366c0cf28b51b2e00f8fa48b7f48bc36945bd8d963ce201fc8b1007d15361c38a168a930d2467a44f382ca13ca265c33f23d91236413946c876b0d1c7c84399867e517a1a5c8391399037e99280cf8692037a035c0cf00d5057e0af806a82b30564035416582ca01aa083c10700d50316062806a8193032403540c7818e01aa0b5c16b00d5028e051806a8143028403540df869601aa044c08900d5) (ReplayFast.packedGroup 6 0x246c1ec8cbf044e27aca1c84cf0b4a20423e2cc3d00561c245af812d0f5a3bdc44747ad947e0dd64de8c20857b027c5af8b7b164a0dd45b7402b857a1c343c783d922221f1401587450e86089c27284db21a64b2c3d6805e8f8b1e3c1ec91111236317c50391810a2214f43e29438940f1e3c48d83d9197e089c62f89eb2872133c2a0898310763cca4f5c78f07b2444427284db2596017c0658808857b1c343c7893f119a4e2415e49d999ca452a4b6c4e50ab9246e19f8ef1245d23fe8d288e0916f0f6423688ff24ba22da47fc33f07b20eb488e88c583da318a45bc10d0b7d229e2708254911b187c30e80d30ff6324a41ec54f159d1fd606a8c648f8b1fd481e92cb0f5b032c1ce46e99b461ba23a0c6491fda190c0e28c0a8d9b032430f463b836227d21bcc3410e360de4035838281b300cc51783d907c6013406c45618c3a041482944ef8c1612f451d44cf879a4a246c68511165e033ca3483a90756246c9a243d3a05e3df217fc3d3014909f6385902484e701ac1bf41fb90de1c5c38a806b273505d60b88870829f4f94096c175010f04b45af809f029e2c3405e8b99010e2c9419681fb0a9e2dec2f9825f212a1ea478741fb813e0edc19680bd10f6233460993f7059a115c4a687ac810f04b45af809f029e2c3405e887b114e205c043940918264cdc9ea859304f9021e1e6812d16be027c445814f161a02f4453854f1d9231ec5bd80e3010e18d484a8b6f1372335c8594087810e21e20a7c817114e021c139870b1bc208c40fd8b25025a027c02083d910f244440a7922f25222bd412d83b900e20bfc1858193092e10742188561119a0e9e518833508ae25641c74273813e07ec592827316de03b40968b5f170e21ec9ea83a70a9e2dec8598e8722950e9e445948b119909ce5c3812d16be0104453896d169a133c5cc86f910f64f549f8872683f704b443d88a71116021c65a81fb27aa09cc31d864d23c213bc1d3463b825a07ec04383c7067e2d7c02088a7102e2dbc536863b0ee20944a5e88e1015a24dc22885028c7704b45b781fb10f64f545af84f5139109ce5cc8b870df2021c1e3833f16be229c40b801f0e2a2a74915851117a64ebc5a68a53015a22da0fdc8a7102e021c3859233078e444465a833f025a2d7c020814f03f60e742408c57020e00f4682865a83f702b4a3b8c5708a218ec2818b6e829f229c40b8f33008220f4288865a825b21ec4458041114e021c40b814f16de121c0fd83d9149a21e4027827319b61b34592833f0a8e29b4a1a87c51e661c2c0968769044e13d43a088c50c66188c071806b0a362caa3e2c04103f6229c0a7808707b209cc66d86cd164a293402785470bb91b3604f888b16de121c4538087102e03b477a946309ea1dac54e8f3310de1c5c26b806b14a509ce45381fb07b2222c0a78487147e09cca3885b588620d041fcc58310e109ce4458087114e053c2438a3f112611440fd83d9149a2d344ef8f51146201040278b99103a207c55f8a6f153e0e1c62b854714da09cc5c385bf056249740cf897684e737e445341fb813e222c04388a7029e2dbc2438b99157e29bc54f8b0d03f62c9413989df146228fc46a88d31d321a2459d8b7b068e36042da4273810e229c54f8a6f157e027c5cc888b029e2dbc2438b0d03f62c9413988171c12336c1fc84f50c663a440718b7b18f6502499b859287f32e644538087102e1dc47998251170e4c4457a41fb902e2e0c1db81fa84e7027c55f8a6f153e205c1d983cd164a2e0c0fdc0ed12b2336c8d081fb0c65053e04388a71732207440f809f00822afc5378a9f18ce192413c83b3079a0f6457a8b2506362c345c1832d169a25344ac8e9701d2235446f8a3518d227847d3888d1ea234d42148f4482831c5438b806a824b1a14721409d8bf20edc196913a810f22b413989eb0eee0fe45c38b9917461be4405810527aa1e14503881f103a2a7c5378abf013e2d3457a8045010e2dbc04e931122aa3b346a58b0d0416133c5af86490c421f145e580ad164a23fc51e83b91d36049446f81d11a6902760438b6f13d61ddc1fc8ba3101604149ea8bf1146621f4341910513b1021e5cc809f140e2d344f5878515ea011455f8a6f153e0fe45d18777170e021c59d854f0b6a4dec59283b901da02744f78e0912062e0c0908b0d015f02b41a08140813b4c448aa8b0d0402344a043cb99013e281c5a6862713d61e1457a8045288e2afc5378a9f103a207c3bb8b8717461be41f59409090e0f6436691551a9608141058a2d146228ac6208c9d1d3251c40438f2b192a038c2fe80af067a053c04e4a2d8df22b14158918f1a6a224c1958d491e2d1b364f389ef17e231044f08a33193a3d4415843f997322e8c45489eb0eee1e145038b870df22e9440f881d013e2d3457a8b7b157e29bc54f8b8727aa1a2473b86bb07f21b3451a8e09041627846a588d316962f62399c9f70e661882503c78313d7229c9f247c5970e22b41e3880b10f2041430e86830d424edc10086cda7aa2e645d189eb22a9177653894bc8b6b15ac26b88ad27aa37d41a388ad1746511c5d28463079a33bc0fc85b50e2a51a40b58d3e8b6b07e41188b91114e09741828a2c8ad716d41dac3b50d4215aa2dad4470f8a1a0c35192a30d420b0456a8315019e2e4436684870b6a4ad49b245b59746)) (q (ReplayFast.packedGroup 6 0x1840018213187e3504a0743f7879219621f3c07f18d246fc16884231102165c0138abf0d222f9a163d4970c8901fe55f8c69084622048df859712960cbc1b6802500fe1c7c0c182c721de0f9ca23812d12d22ea42308b27136a115c1fb4461865e04b41f38abf18d2108c44091bf0b2e252c1b6802500fe1c7c0c182c721de2b943a687dd15a638641d9846115be02f41dd8b6115ee47e45238b6488c304541c39447025a2ea46348423110246fc2cb894b065e0db40128183157e0b1c45d896308c238621fbc7b121b50b1e2118c6911021a544a5832f08460db44b48c69237e0b1c1fd808d1ffa22040c18e19288e04b45d48b6108ae0fdc06188ef12c6118676883bc87ef2b4c63491bf0fba01fc09687e517361c3422a832f12d23ff4a238ba908ae2c9c22c894b08460db416383fb011a052c0d583e7015a38641d98abf022a0eec0278af715aa1e3469582190e864f7c5c984e1136a1c0c38080cf14e602ac2d7803d26890f9e03f894b065e108c1b68c691102060c8df8ad31c3204b455f896907d6181c04883f705821f941638ffd07f606ac3328157121623c406183b717362d845be8b270e1a11841f343f78122181c0c186830b2e02b401283b3117e23cc0618115076e0eec5b08b2715ee0c9c3c686230c3e138427484e7019e013c14982230432017c780865f0a72041c055407f92960cbc211836d18d222040c191bf0b2e1f7456980251c32511c0968abf12d22c443d3807f0c0e024457480c3076e0eec5518ba917122c9c57b8ff71a56236c5c9894116320fdc9f594831e56002c0f38b1b0cc63c0258dc8211a6a219c48f91c50a0e28fc6c7875a963322fc4868683029619940ab8b7d033e0a9c33d801321364a0c9a2810700212ba66348423110246fc2cb9447157e25a419788ed11e6241c45f8ff7058e3ff45c683fb08b619940ab407f92960cbc211836d18d222040c191bf0b2e00940968abf136a01fc0588aa31712416c8e0407f865e31a48df8b110f4e252c211836d025a2e2463484231102060c8df8597004a2afc4b4832f1fee3fc445f88db121a23cc4a08c5d29061a3403f4ad3825a2e8250bc70d1ae101fe634917b084622048df8969065e181c05b89b502ae06ac86d93c1142e01fa348cc690846220434891bf0b2e2afc4b4832f15a62ba2585cf8f21b52ba656789b494e72a8c5398bc095cb32945c94ad58f1a0c9c1e4829295a719947b081e127d52b3e16892fb159d087675f821c825b04b48074ac987c63a0a0ffc35303fe2b941db8ac8825b22c456a8abf12d2252c6348423237e22042cb812d0e3e3fdc6a093f3013e29bc61f869b16f6236c45f856b128224345928e4708ae0edc86d8c231fa23e3c50bc06302ad04b65748c690846222c4408683237e1f7456a894b065e0fac61f8b87000a1e4413c8b7b15a6188c27484e1142e1c3409687451c3a34649fe4a1795aa31a421188810d060fac61f8a17000a1e445bd832f129646fc3ee8ad30c4625a45928e4702964d7a50bcad51116036421183eb18d230fc4408683237e1f744a5832f06a60f345bd8b9128121e4413c8ad3090e2dbc311938b09c2033c5838a1717312c1e38683e695d331a421188810d0646fc3ee8ad506a630fc5748b7727e60a9c18a8b1f08ae504c0028c2904f22c1c5ab8b6895d3108c44583eb18d230fc4408683237e1f7456a894b06a61ddc38580d90e8a30a4100804f1c320ecc6308b7b013e502452583b716492b5663490571c952b0e3898c6c957f2b0c4588abe95a702b41b682011ae21d2c38690f6959f1c8c7b34abd867e474c8508f4894e3194c72f4a6d9b1e35ca516d2a3128640ac7f08c14940f13648cc862093d730640354919897a47a230dc61b0c2a319247fd15b1ee219fa45bc7811e7120467038c33038a042a3e2c33f276904b6386812d1ae11e3e03492830cf11b963bc8f388cb3094414546518336065ca40857f01551696a34947b0755133e064862085c30b840cb805e87cf033c438412d8432088c02f85391da502be09693d5170e48c4707403387b200ac38480330f0600dc4568b5f12323bdc5d18a9f14de2afc57a8b87013e2dec5c893950be61bdc9fa81b113ba27d451e88d316964eac8e28bd8806700ac45683d91b3200cc43c865907ce00dc5af8add0b9202bc19f88b7232223fc49b40af9e0e2dbc3848b251afa271c66d8c47147e1b94a3887cb015d0f9e1ec8d990066246c5f240338e1204b401588ad07b200cc7cc891b009a133c2a788cd0b4a1adc9cb8651147a2f241f38a6d241251744708b2f09024294612851506fa462c90a88350cf91696384812d0b4a28f45d1865198d24f541ec8b8710fa4cbc6b045a5911e1c2229ec4512411133e384802b27aa04b4783891924862e8a019c0371e0e4f5448c8abd174500ae384878f115a00ac01987c507b2349488885a50b92133c48c8f0729c628fc51e8cdb18d214f419f8fef1616447492e80e328ee18bc3288b728a7b3c1c5b694e2899f1f141ec8d250b4a17243c79111115a00ac384812d0e16317c26789191e0e460444784f50a7a28fc51e86d919b631a4316887d16e516963c787c507b2444469288ad005600cc384812d006e153c3858c5f119a133c8c084f50a7a1b645d185a513922ba45698ef317de2c622d2cb1b28fe115c6c244cf8f1e) (ReplayFast.packedGroup 6 0x2134432494395e2197a421c1bb092e511c0e286d500e2210c4a188b3175222dc7674ba98ede12bc310919915e30f84767494394c222c46834843876601cca23884d10860f944588a070921210ea2388b31e7221940ed8a071d8e2ea45938b8917262c3c4218af68ca3119c0fe81690afe01a493a92a3055a166a142cb1110f907f60b481fd1da605c4233902a83fb07f40b881c7038a250c1428068892312445b741fd82e201cc8c681c702d2106c0fe84f285b32e9c6a08b88842b119c10a8d46850b05a420a902b0aee120c328805e842b08541428bd7054e0ab4951421589c21c3c00f8be908ce05a40388d3f0682085469e8ed2842b085457882d89a7b007c03892a3057201a4831857325712fa60b4807127122fa49518ed300d2071c69e86231a8e15cc2bf805f0572065c8314d47a71209542794d3d89c209549af4be982d22fa4270817104aa4ddc8154be9a71205a4233902b10de0d0410a879105b30b643a482e517d134ee0b5867e9a6b16c44494d2d90fa2b14522c7e50fc6302a345d447148919be337866b19161a2c46b4ce995ee4be45934ad19d761902524c21f1fc503a61db832d147e28f4521895918d22784074877d11022ff422e8e9d04823b020f2c6050ca6195c5688a4903c90aae155805e83cb1a240f289c719b631a44ef8a3f11021df467441e5865a1a2468c85f90942423485686c103ca28f45218c6913c23a8c3be8f531f190796077832d193a0bec59d838b11c6253447888bd03ca40441b5842b01852cee4ef8b3a9a3b0bec4714d198bf244d44da898108be271c4ee8a3d21062cea681c0d9005533fe8d887d4960b2c0c2fc8b0499c7526c4664b7993aa28c451f86690cce3abc6714b6b916a302a56dc8df18152afe5b58b79251a2b6a539cabf14e533d655f90ee953f2afc78a4009953e2afc0044843953e210a5c1ca9f157e2e0a43acabf153e21d24bbca9f157e25da397ca9f0e5d1d9655f87648b732a7c55f85b882f72afc54f817a99d32a7ca2b4209957e2a7c10444ff953e2afc27f46d3953e2afc3694ce7953e2afc7864ce5953e2afc8254ce3957e3ffa108cabf0421336655f9406885f2afc2174035957e00d266aca9f1a91142e54f850a94ef2a7c53b42b1957e2a7c1584cbf957e41ba54acabf153e2a5203eca9f00f932ce54f8d6899632afc54f8d3c99532a7c55f8f2699372a7c82d4c95953e2afc83e4c83957e320a649cabf2555324655f92a894232a7c55f8a1099172a7c7b040eb957e2a7c0754bfd953e2ff263bca9f157e40d25e8ca9f157e2f4255acabf156931b655f8f5692a32a7c4a84c63953e3d9262ecabf1ed9315e54f8abf1ff130e655f8a9f1e55309654f8abf1fc901ee54f807a898b2a7c55f84c498472a7c7854c13953e2afc78e400d953e003245cca9f117122f654f88bc916b2a7c45a4bbf953e2afc5df48e3953e2afc47148df957e2a7c46f48c1953e2afc46048d9953e2afc46c4067953e2afc03348bf957e22fa46dcabf11b5015e55f805691af2afc46b48bb957e22ea605cabf1a6916c654f85b097ff2afc6ec48d5957e2a7c46a4bc3957e2f0a5fac3b915e92fbe6c88bfe97cf28fc5eccd8f19b617045ff8ad897a7402c5fa4bcb947e336c5c885c1013d2f0640b904c974b1b3c6e18fc69747140466c4b8f886239c2535c3ad14d60ea25c6c5f90d8e25725c5d47916792dee5d48b3d17262e245938b778dee2bba5b9c7150e2e49325acd22f16b12da60eb80ff02852c265848642943b193c7768517143a190c38b8eba96cb07cc063870f04552d66063837e85fb0bf48544b5188624f7259dca9f05f638148234b238caa2c6e58d93a08b6748bc32a85b2963748bc2d9c0d50b652a8e859838b215d2a7e54f8aa29633145c3c383c916b22e2c61c8b8e961738cc77d92e295d31e1c28b864f02d90c6e3c18f99063515261e78548826b08941ea83270f1a4444149828b15ca4d9ca4488f31f26013c09a88e895cb0f543c68225064e0a4c88892cb088a1ffc608874b0e1e4d5427280c7009d2b4e12282231c752b3e55f86891cee2204333866905a616340bc90ee953f22c454f44cf8e221c3c2674ac3867e094497a83c325de4814430837e8d3b0ad4156816502b615d402f44f99b9a108c518894d1a8d012634e8f1080472afc01184f9009111ce28b8472948f191c2738a8a92171c5c26748ef864e23ba479c793044a0df44378cff245d23be1f09200919f057c02f47b19062112a381c0df119d1c0632c80ce8dcb0d1c9594691867e111c9da46658be62d4232cc4d90c39181e3f68ac28b671364310446196f63a445b743fb8c4612f4a1b41d583aa06721fac33f223d0f9e917830085a31c4c83241578b661bb203fc3d51981018e38680210dca2012030d2a30f1d000e1a99447127e018c132807f004e2afc4b48c6908460cbc61f91bf11020b442cb88bf159e24344da80610006001c0f0915880c731a4562406198d2108c440807f12d2436c9e081e10cca000a000cc690846220434d8c69237e108c440859700fe0b440138abf12d20cbc45f88d711b624344938941000a099456789b500020f9c001800703c20fd41fd845b02ad000e03f8c69237e0b4421188810b2e2afc01388db1282235c49388bf121a25a419782131a82520c04d815700c606ac58540018002)))) (q (q (ReplayFast.packedGroup 6 0x415c518894d059a027a12dc6050a9e02bc43d8695147e28f466d8c69050a096c45892f084b722c4020804f107a3cd20ffca6319e902be13080af1162181401b91a7005600cc5868041164a0cb42f9869515ba07fc05e80e71896097c3918b86815f0af4479878304c21c24302869501f622c405780330e262f8c2a7834d0a2a1444326888f0f96205c3b685810566096a326c8b1008219321a6c71321f21dac3b7834d03ea205c41d9123209a39c2479c2610c0a22c401540af8d2a181443d80ae857b22c418d4269a8e21c22130c2bd0c0a1c2459b8261006e153c0378713119a09a407d88b10d2a2dbc2f888f3159a3b6c56c833515fb1c8451e48f3964a3abc616909884c32cdc3cd870910f618148d386bb11620f8c6cc864d1126114457e88f304c12bf638486bb1dae2332479cbcd08620d04852839c8c9b18145b642bd916241643cd87090c0a1a5468183e30c9a03ec47980370b920af462f916f15fa32e4a384c5f8d2a1bd438694e31db22c3215ec605006e0af438448f38c0a21ec13088f31bba13949654afd95962c0c57e8a83138e42624bac54f004225d4a158a3a907b153c01b83d90e26321c438874f0f0a52449178b631b710d461a8865b255d0e6e3bb870b079a22a462f8635107a0e6a646c4271871257635d8dd71d5d10be4ae842e81b7153c06d8d8a96af271c66d8c47147e35dc30684c919cd26ee0b284148dc328f44d98a3f137a1a3c30681770cd1036e2a7803701b60c5412887851a5626ec389931d1b721b840e2821d2199286622891bc8d63323446f93da8a8f1e1413c410b982218f432181c5021503861f187850a8e038216dcb571e79020e3728463086607e4985825c801f135c13c901b001e28640828d4109ba3a2c89086b101060b6c8c4400f8c9244140078dae85770d1c15d86e49b93205c8ee83ae94970f3475992a31495340e4588ac91a05370e947911c860b0c149d445bf83da0972085c10b266a16fa6e0c70f09621d0a533c34322e522763ff8a6684fb00dc3bb905f0e16153c13e8deb1bba400491784df0d6a227239ac777022e344c39a8e849b774dec3858777210103ee45880fa9b734f5c8b34db5906a42726d4c93d177d369605b80bf16d5368e55787d69b3b1afc8074d97871a32825dac3d72265200e28c8e508bc3034c2f043199c0e145c36a83188d5b1ab4401498f89ce133c22a455d8f32179c2ae45e187c23ad2131c2631bde20b43ea455b8a2a17942ad41bd836a06f40a342dd931e1422147c04b079e0b749a2824d051e017c271855d0b4618720c4c0fd03110b7602583cf0bc2017c8ff84d9051e09248a28bb4851f0a3c16e82908bc3138c2f0855c9b27004c9414d91a34e2df22e7c5cf1101363638488b118f6362e0198be29abf44146af8e2895e339645784d25a4ee22423a7c3d91a4a22c44568791044a489c0278fb5052642f41908ddd04fa00fc3a74d8989c205d24ccca2513311cde3878711101a1cdc686815f0c46440c20a4d87916a29126bec48f02e135ee1a090689ae701d40389282889f0664227837e925b238c4968242972b1c2c5ca87449ae3455c27483009adb0ee45f547639f521f5c3b1909e9ad326cc4e34d67a02a3de45a5444988924e126b0cfb11c0e30cc3bf8831242d31861ec8c609abf3ef4720498f931e238a6abcd1713d529ae1a48a6a9413106c1828d3e908f19244238a091aa61c3c2708de51b5d354e0678107223935260358fef24b9156627385590aba17148ae92689a83372c7204d3d8b4e3a2c3a04d078d361bb267bc3df01921c3c5f043df8cae0f7c3fa44878d6e3fb424345ef8dc617ba423ccf709c2211a67bc847202e2862569c1ab0cd1107e3c9841f148e201c5694cc58e1e45140494c4380ba413a50bc021142d30d63868975804225d25dbc33f176d30463ae8c10982f01ac30f4be98e262fa2608d34d10e12fa641d87da975701d40388520975301d443891b319752bc60708c43009d2a1e5438622945f147479842d589d20b5245bd1bb07c628bc02788b71f6a362250ac70d0fa5250e1259112873f033c1cf80aa91ff01649fc82dd182122de1128c3507ba377430c87ea90e703541e2864b18c90f0e3c683c31429213667b93b6908733c477d923326891a8e069819c8ca307142f44545a45e00c22a0c16b11fd0fa60a78ba086071c3c38880c685b701d41e48b2f19890b563ff874a842f085c03f427f96c641cc7f6421590de144477041fd83fa007c10a816900e2119c5d586511a7e21bc13f83470cf641cc34186a305aa072c0eb81b70606191416d94471162194c43984d721f2124216dcba7050a28d44f0868b0dd90b562338bab042a05a413f867b0d42166c0178ed305aa1944a2386a300e61a0471084330d0607f400f80711a7e0d1c195886f0392125c07183b302660c0c141864710ee013c45983e9116e0a341188ba7050a28c44ac8393164d04ce099812b0c4109fe3288467175607f400f8169037609fc03488ff0ae6188c30e8d3d2572166c02c82d521d2466213fd4470daa07f400f8651259206ec35b846702d201c469f886f1756085403986830d464a8c35286a10ce20b04219859b05b60b5424b8541108646cc13f83e31be222cc50381db10ca205c5d382851456310460b45418d06185443b84bb1166250c93785450a82) (q (ReplayFast.packedGroup 6 0x83467d40af92fa3e7a015c8a9116200aa043cc4112fa224c043888e811b1aec620897d11260bec8e28669035625da043c2fb0cce19a40d585bb12ed00ce03d8db2805702343028695024a03ec0158037234e172406d8033147a021c63489b3068e22044b886688067023409280fb006600ac06d80dd0e12538c58680af20ae46d446640dd8c0a00dc3848695161a2dbc0aa826101ba223c07e8375146103f640b869510fa220482b87dd083a233465e83471cc60f3463d86e50566105412e8b372189037630280370f59036e38481250056181401b803308a21eb499c4087947a31a4019869525e100ae01586050d2a1c24046812501f600cc043846317c500ae015808d024a181434a870901f600cc0438be3079a0aea015c6950e12049407d802b0e261c2c130402b811a21ec3028709024a00cc34a80fb010e0f3407e825704b204bc0158f9901b636348d380e301ba00f4288876b102e00645b740dd9a0a049c40b8b1100320372097c08d0c0a1c2409280330d2a03ec04383cd01fa095c43c865b127e23341a392d50b4a4514097851b25fa2f043b540fd8e1233bc5f140878e120f4484382510f0a021c68d83af10de037c65d835101fa04c4a489344810f3b243c2825108a22cbc65d92f10e2628ac0a78cea806704940468695006628fc51e89bd18d2220420e8809015a4eb43064033824a00cc046833f01f61c244478be5010d00ce04683c7024a03ec38486050d2a00dc8d38167006607cc99c8451169a29bc5c88041013e2bd45b7938b2322268c5d191cd008a03ac118811f040231520f9c605006e03ec046887b0d2a28fc51e8b4318d2173a0b3c605024a00dc2e48709011a0f1c1a980fb02ce1e4462f8b7e82cf049407d869516de055459b8add15222dbc30280370b92469c07d808d0e121a5499c8451126e038c6878b57170d055634a8b4d1722360c5c34125811a1c2443d86050d2a04941a9833f078e055401b91a70d76059c55c8e53119a1d3c5a682bd17224714449866508b2116c3768f6311be29bc04f8b8703a2302c3f48bbc82cf00dc1e3833f006618d465a87a1062621c20aac08d024a1c2430291e104a60c6c0aa8167234e0e6c15e8d6f2411059e046860523c21c2434a8c87073609820aac08d04a6181409291e10e121aec8d38c8707362c440a7808d0e121a54302853d1b090496302812502aa28c44de8c3d184102be51889bd0c0a02ba0aac125011a059c0aa90a30151059e092808d0c0a1a541cd82850e2637d497841558e121a543028881083a023401b91a70be61aec5868add28124cc44dc8ed512fa36b2092c08d0d2a0f44729812510fa2204169804102ce2d343848605006e469c35d869514de2e4404f8c211372311c4de8c4113ba2ad48e282fb11a6237a092c041146226f43028167015f00dc610408d916218140578125011a469c0f9854f119a00dc38587770e121a5443d814f02aa1b64a628d8482ab055407d8605015e049404691a703e6053c01b87770a9e23343848695097a07fc49f9465244e28c451589bd1882184c5e49353159907fe384815501f61adc30280af024a02348d381f3029e00dc3bb887b20be153c466827d243219d48c084eb0bda147c2c3867d255a4d141748cdd0d8a1b0c46f8695147e28f44de8c69198621f44408ac51a5a0b4c4e541558c0a02bc092808d234e07cc0a780370eee153c466870b0e1221ec34a815528e22a6c51f8a3d083a108c4de8c69161a21f413e93750db20f6448c837e83e700dc385897482ab1a5476b93ad22dd023609286950be602340aa87770729055634a8709011a28f4634887d0d7617cc4d986670b1a2204169866902f2290c4f08a3f1b1e049438f815503e600a424e8057131213547af8b911aba2b3a0f9c08d147e26f48b54155811a290c4f08a3f137a28f42f981250d2a182c3c486950e1231a443e86bb0be626cc333858d11020b4c33481790fba1c7c01484bd18162b3c7168743120e50540f9870f130202241f7815522c20022046c7090d7617cc092869503fe023484a860b015a12f44588709111e205ca7194710e1a029c3a187490faa1e4451283d916a1023609281ff0be61a5404687dd09dd023638486bb05f6223c44985f30d2a39dc5f68a2b0b7625f433481ab177e242450d8eaf0c1a02340bb815483ff1c2435d85f30d2a26e44de897d146221f444082d30cd205e43ee86670b1a157c449888f05f606ac40b87ab0b7628544e54125815e1c2434a825b234e17cc35d82cd024a294458b8b1f16420d3437b8bbd137226f470284bf0fce1fa4620897d1176224c17d866903562efa092c7090d7617cc34a8125147e28f44de8c69136621f414288810cce19a42c687a702f20b4c0ff8e2f14ae2d2446d86f712e62604577832d0859049638486bb0be61a54449888f1d5e114440b88cd024a26e44de897d1462199c334887d050a22042af814b0fba1932092c8b10249193620e8dc6859b096c8d380af11620b321a6cb171c5e2c7a166c74d0e121aec2f98695057a09843d38125164a26e474d8a10857b28fc4de812484c3053c6db828484b71c2443d86050a9e096c13088b1059a0af40a7922c857b00dc15e8c86859b1814458825b0a9e233438480fb1dad0af601b87130a9e00fc438922f1b6a0a9a130c6050a9e233493388b1164a) (ReplayFast.packedGroup 6 0x188c32988a71a29027602f809d02ea4a1c6068a810d66188a04ec08300be21bc3868ea90d66187c31186531a29020e041840b1cba21c437a8c1902d636440af80a10802114400d8a1b115a11a41ce80a511621c24586809d16dd0296714821b0d65027619691348107397404184810139020e2348709115a29d41fe80831b22306438c857b08121f6c3ec88171541027600d8a1b08d21c2404188ad08ce0ff40be845102e209540ba84190dea0ab43e387d1013a02ac071811100be02944588b0d15ba3bdc19683b71ba902961f28657014a076454781490aa213b2088c21b0222195c7e4858c84371924952409d9b22114468694770192017c04e85c70ba20bfc30b821a85ff16b430c821ba4aa1b7a04ecc1511622c3456e809d16dd05f61a08c19086229741ce408387fa05f42be86a125461a0495c82ad061e1064437919a8037196400d83b5079a0f4400d83470cb221c410d8653149a020c31b421b87a20d1c00d865910e20bfc3248c6717be44143108a8b25461a7435e84b70eba457c2e88d530b7a3f0410d91ce8d7b196400d81fd23123fb423a8e348d3b1c443858cc5108d0bfe32c801b068e21c41e882ff0e221c2c3878093005a51dc34e86150a811a7600d83470cb221c4388870f02d6188c3508fd685ff006c4568a7501f60d1c32c8871288e1c240fe82ff0e2e1c540b5869d08a211d400a80130d063dfc142469d868e51a469f42ff87a2006c1a3865910e207f4049869d08a233bc0fc871d24ba0bfc45885bc8d3b006c4568a75288e2c5407d8b11068e196443886f50e1231f439889e7145610743948727050a080425e86831a9e188c9948bd287a3118c1e84675973a1cb22c9c7910f2e1e142de43d198e20f4400d834710e2213c69f816b0e1e164a00dc8a9003612aa2c6c6570d99021e1508af08037021c8da83cd18f61b942318347003621c438794971411006e0fa8e7b08364dbc21a801a810f22c41e68c7b0b1a36443848ef70d12021c4f28347183239740834087879a31ec2318709068e0e1c1f58b6f04c217e460c80871456220420e8e63292e3b522c6c58d1b2222c45e786658e121a2435d82608cb73a9c02f4659915a29d4326c02b1ca918d630e8a4f0c45030e061836c8ac7233459e43238aca158c5b542e786460b9a1cfc8bb2299090e38d91ac83cf090c0f3800b1a7104ee08083471eb6191428e8e3d1e920ec4722813b073e05947cd44cb878a0cfc81984cb23a917b64fb873929a9054e323815286071c443858303228a0f146e145e18a264d122e7c00d1239163e2c784d28b971c3c9ac45c9840e22f22e1c333117916ee54f86f08b53125c45782fc8b1b0d1c6c0454f95c21f4a0efc1df042514f622e91708a2b10c41a0838306fe0f5411542c78e361c643e885cd0b960b1c83044ef8baa2a9c37144d5821219121a6c659069904be3c9812e8967196460b449d94021ef223ec3cb068e1692187c30f038e17549a2442d85660ab434e93450ae2498c46743fd88ca41021e3c15f08290e6e3f388ba872b31bc60b4375957a0404594839926023b7c322428f9cae11ba0c4c6550bc20a3c0eb818885c31ca41b0887e855f340419b838e8303060465f41f18f26358a031c7790e16201427387dd0fee49a4329865503e237741ba82af0fe640f4170839b1a1a47cc0318451288e0e52031c7790e16201415787ed0fe649a4329806311650e6e3bc870b100a0abc3f684e724de1f041e340638ef21c2c40282af0fda49a4329806303e20dd45f2883907fa3bac95b83c71a8e3b8a170c70303e1037e06f8870855f0e6c622877909ce07c41708d110a220abc13b9348878f07c43bc84e71a22144415782770ee10e6e0f884e71bba0dd43bc870b100a4424170929523e6360406f8eac872b1a0c3528f07174e21f41a4ca311456256462088931ba50b863bc870b03e249a432984e71bb619543fb910910e20b8406f85150a221af40b88061115611f2170c1f10ef2139c688870b100a4f849a488531d7107c63bc870b24d2195432984e71a2220141ca8ddb101a0d2410f81ef03da07c441793c705c2188c881902c85c3402c170841886930d243bc870b100a0e543f6880d24d2195432987f709ce3d2c06b8d7f0c46440c0c788ab204e11f21a4c7790e16139c6c0833f06923d2a1cac7790e1649a432a804d09ce44246888805055e0e544038e3b0c46300c68643958ef20e5448d8be507350abe27387790e162014157926f0b86260a1cdc77909ce344410f91090e16201494a90010c4612cc937806a872b1de438584e71a223d2c0f88d80807f0f5401f43758e222c721a8c82710c90d3630e861f09c6343402f42a783fa0a9c0b8816b0836004c159934485f30c9c4138599060208541f340cda45e0332166c6f719420be449642bd8ca6340a0b0d37102c10aee1f18a7084fb3e24542817084b713842a0425393be28c451f8e050dd621f44408c230b22324a0b0c57f0e26459c3118ee5095e05849a241ff98d226cc8bc41f38caa263a01fc225204a2dfc94887470fba16a4917945509b6138488c84b1015a4294027911b217a0a4c33f93ef064e400401f8ba716c2097c5be416790821b6a0aac32d1fb904c642f8496825f088c12241278d3240ea092c2fb12ed031e38b8715018e4e6a07ec9d9215d037600e8eba81b7))) (q (q (ReplayFast.packedGroup 6 0x286c03782851b2204cc549409d8c92086c31084ed095e1d02041c02b0955004e4568a750056004c72a4015860a4d0420b4013814a027440b80831cba0054009817102ea057c0b581650f9a4e6420980a70d0610743848f07021e1aac54d8a74821f110435940a79cba005400980a104aa188c30f865309da017428a8e5d0026163400a80a10c3e02940b5809d02ca4e647838d91003641dc40b8a1b115a1c240ca8a74802700540418c190e32103c05387d90962004c87390088027005460c840f0e32029c3ec84b10aea157c72e80130682052c31a8d91014a027440b86830d66228c3848f070cd6442c44740a78106005460c840f014e439c3fd87dd014a027440b8a750d0603ec921900e814f30641a08015014e188c30e818b149d029e00a8c19080a0d0472e80a5013a020c26e84e1014e017c16f810f0c3e46646148a61036a04440b7410f9832005420280830cae395c0874111a3ae2fca087c877092d029e04e801500b2056c83b88ad1029005604e808302ce30641a080150f86105c172910317ba029c26e84e110a22052053c6230c3a065c5274015810602740b38c191cba029c09581110c42188c08786570029044626e811100bd00563298013014a03ec00d8719050630641a0809d102e020c34186150d66310c5f0857528e635f42e9852710721c2400a81cb193104ae72e8083013a059c00980a718320d048cc86570256064415682b30f9e017c26e8d7d1152174c61488550ec2212a0c8c719082e1f6460d84b10c39004e0098bd682572234087c8871cca38ea053c083013a059c38c8e5d014a006c05381970332034c0c88417054e0a0c15987cf02561364270810f002b03ec40b8a1b0e121b7c0e49077002a20ec4478abf16de2f9c5a6412b810602740b38c19014a35f454585d30ca6149c9a2883907a1029e041809d02ce029c25887cf21ce188a053c083013a059c60c8719014a1f6420180a70ca604ac1a59399107e149c247861503a904ae052801b010602740b38719014e195c1418e5d0fb2004c6c88c19080651cc40b87090dbe3c1c0958889033a29d40e5888f076a290a0cacb6f0267079400c412b8c2a06546be81c90ba60052053ce5d010602740b387190fb2004ca3980a5102e006c50d8a8b0c3e13640ca80fb014e043c38486df039241dc00a883b111e2dbc5e58b4c821f226c9cc40a78e32029404e801b2886043c03988a907ca21e40a4885500a21e1452a40a5813a020c00d8e5d014e0294095815f02cd04ae3248a8b00b61c6426c84e1096212bc3a094730c8618f4110834501fe175437140a5814e397404e8083014a017c10d812b0266059e0b88da102e904ce72e80a7014a017c10d812b0c92027460c871909ba15d41a08d7d100651cc93a91990a1e14749a280ff182a059c0dd84ef27720144a5d412b8142306438c85751b9d02960538e5d0c92020c15680a50c3a38a417f811190de05c42588ec4814b020c32480a7022210fc156805d014a40ac0b88bd70d6502960418649014e044421f82ad00ba397420280a50d6504461568413082e21bc0b88ec517ae12d458440a78c92027404187bf08021f0c8908e8502ea105c053805f0ff60b7c088812b0c42402c6218673182a04cca60412b8c9212bc31e867318850446324861d1c5212bc805864302565302053c05921ce4e7204ec08312720274009811110de05c40538649069910062d593c487a31b7c0e443b593c2323a053c09d0222103c0b8834110de020c49c80130566006c45688a90dbe0d3432b8283076a18648cc805b032207249a2857b0fa635f428d80a7116229921dac01b022221bc0418939013a0ab40098171069a195c14188a90dbe103c15983b50c460f443e985750af6017c865801487a3020c49c83b50c46006c088886f013a0ab40098171069a195c14188a90dbe22b420782b30f9216ac6be805f032a07249a2851b014e22c423843b582220ed40b8434d915a0d3430e8a8f0b5616743e943b5915a0d364588a808223020c49c809d00260acc156801b183221c466587130fa20ed420a81110b1a0f4430e861f069a44fc2d094771abe149445484930dbe175c0e4801487a322b40418939013a004c43883b50dea22a41e841e581da079456543d18c9229d46c886890801044604183b5082a24e443886f51832027400982ad0d06066c71d805f02220f44055821b0a1a2284200c70914ea03ec00d8d910106286c5e688b116de2c341968d1887a302740418939055a38ec53a83b5082a1a0c20e8c1900360f4450d4111810624e404e82ad1c7629d41da84150336017c341841d1832006c50d807302220f460568a5d019222c45868add065a4fea088c11101550ed604e8083127221c438987d11832004c15982ad02be02840b2805f268a086c1e885a70b46188432983b487a3020c49c88710e263064050809d055a057c02f821b056605949a287d10026187c31186530b420ed629285d711521b7a009c2b3055a07f49f692a3268a17340098d3b081e306204ec08312720274052886f155a05c2052cc1902d6106a04ec0831272027405282ff9832028420d40a5814a0274041886f068205c43ed84b10c3a195c8cc900b1801029604190e702fa02943fd86b2814b4ae465e409d814a02740bec5ab0b3a1f5a04ec083014a439c04e40a58c3e) (ReplayFast.packedGroup 6 0x22b41af88b114ea01041a980190a56004c466874f01060e1c0078d910d1229bc5c386f704a612fc4c08d8f06760cf404389dd147a234c17d84ff0599021e00988cd18d226cc9288880810722c400988cd14362ddc5c3406f8f2222da020c6b70e1222c4010865907b2004c07d8c67022e3bda01bc02107b2006400988cd0c4e14044548709006e114422b8a1b067e46441d5823101c618c466d8a3f01f6006439d87090e9a22c40108659170e538c6b88af4806f338400c402b81da4762010c8ad116200ac04180410042004c46680a705421e144548087116222b43848a1b1c5629d422b803701f60d2444986f50e264fcc51e89b500de108c58240839152008400988cd0a8e24fa020c021002623343bb88a9008209e449f404191622dbc01087770e1600642958c29115a29d44548709006e286c458801301c2502201bc0fb0042004c4668eaf147e28f44ac8cdb00062c0c5658c4d1de900864588041002604140108083022e00dc61a8671284900de01080410026511c38480370106045c5b180d9115a29d400c852b119a2c34054812d147a51c4007810100210086020810501f62c34a2388ad14ea1c2401b8013119a04b451e94710ad6004c50b802123ca2c1a082c8ad14ea511c3848013119a0364a718b0d025a28f2041c041288e1c2401b80130105036602094470e1200dc00986b701f6045c041c27919c501060418e4b115a010453a88b11b222e4400c8013119a2c345b78003020901064588b910c9222b445888a9003214ac00988cd008236bc25e8d410bde16bc06c87091b2229d434486bb0032004c4668b0d15ba4bc47c18003146227745378b871c122d2c7a886f70e56083c61c40419162010206ccac9127d00664568a750c9a00640ca88b10ca622a41af831b0576066455980d9009a06d40f29191126e08c408493cf1fda121c9c8856b03a9079619f82bb156601343298b2f0902494c28985c7073a309c5548aa526fd075637180750b8e16fc55493b6836b22c418d8b910e12004c4668a1b08ae0cd4458819901b22acc56e82bb15ea2e1c11c8d6d12b625644fc8a3f194209a427a848683330aec054c013015100b632483d918ca035c633873321c600b20c9c6b70d761cd46c8410b87b2319c3248c610f0a06642ee810a814f004c73540198326065445880410c4e06d46c88653079a28a400988cd14e22934454893f067e1c2445880a7003e29ac0f681f903ea353c24083ab01c6043400c8073154e16040a741b58ca60f345148013119a29c452688a9127e0cfc43c8ccf022e029c6b98aab118a29aa070c709079a22c431382a10f0a09444a1804f1a4603845258489266e37246c84199802623344548113127d06564588b4c8327367400988cd1436064c45487091162115c4498a3d18d22d344588c29115a29d432b88a900261e6c9e58b1b199e107461f8d908327064c4588a1b1152004c466870915ba03b45fa82da832722c41f18a71169906469178af90a1e1944613418b99b6094a0b3c37713d5058633786870cd5031e43780c6826715fc0348160822729fc08940a7867e294c6a4911c814b1b0c25f40a191a62ff2030c0450591004e4588012803728fc5c18d588027004c0508061115203ec052801b13ad029632c80a506a6028400981670cae194c02788ad07c622c44548709014e07f426b85931d664e24951825b2546188c0998a5882cf0284030801307c62b2445888a914e21242052c8b1115a22a40098b0d1a26059c11280a509ae36420b3c01b00c2028407d80131152275a09bc1ef271d044609b8192821f36a414f4105938e430a050c8b101421924456802b94ea00ac5af40a1915a29d40158b5f014222a40528d91008207f4009801b020a043c5cb86370da22d8c21982a507fa104a087c1fd020a018400d8d5f13f628b436883fc820b018400d834102e217a4321850f095e36ba052c013021d0286458808316be1924050801f09c23f4c54580a5022222b408241118c4201742008cf6820b018400986b307ca00b2052c649014213843108a8b0e1e3a148cc40a1a71202840b8864900260294a3b861f020a01640cd9486820b0294a3b81050c9222b48804105814a3aeca3b86490c3e05c40308013003600b42428a2c814b19240308c150c861744291944705790286324806127120284a4b8153139d018603087dd014a1c2c32c8d89147502960308013162212aa030c1050cb202940308dba820b22c44568111014a018432c801314ea03ec08286530f06059ca2386370e123e649bd805d00b209840268d0b140e1a0c2a0416794ea004c0a78d91115204ae07c8708820b511c0888a7501f6004c405870904c21a0c08286651b21041605280610cb2004c00d81fd26f604ac082862314b604ce8058d92820b150453d81050e2a2ea43c7412b8cae1582088c1111b220c6c05280610cb24dec1168013115a202c0fe8649003608bc04e900b24fe09fc32189050a3a4a8c2a0861c822322a400988ad021f199453a40a58cb20d0421883d907f1018632c806107ba16d2030c7850cb20a8400988ad07c622c44548c67149a421c384804f014a1c2c82f8eb3014e21c413e8060814f004c53a80fb029e36445b7801b0266286a052c6590f0a0f8c633801b11521c2400988ad14ea03ec458814f111e28f463490870542)) (q (ReplayFast.packedGroup 6 0x3642220c5771b2110fe38a801f0a3a43e20bdc86b02f5028e34c80a2887317e45ab442f8d7e10ba1bac3c506e910b600f8b94884b0474400440ba1e221d2158d153056106462d98190881317cc37042f98f320be2203c42519190c6618c8f4e880b21bc39b4403865e13e21fccae91439066e3bf8b0a8207066c08143e5819e150a1f1c7df26790f7e3c6907087bb01742244025804a36920acc0cf02b10f661e28abc87a31e6436e42098d765052013c027041103de3c380f6805300a467243cf8e164e6a108c02704210f3602e8438876b00a428543a188d648fa181d22f06050e76597847c86e31c64401435f8efe156a040c70b01010d3638a931486970d045c743498c8e154a1a2c3c1165507ee38581fa868720c4a37431b8e26167a187c79308a50c1e1ea8cf885ff1a1471742fd8ef6129a16fc71125850b6e38986d6854b0f3c15242d98e165032164c4af0a750a3677d828c854b040415242bd834a25da15dc6791b210a9e33e8d908347068c03d42a584a24b441d7886f019e147498a830f0c890a863408d90851b1e041288b672686327c25b886f0a850a0e0f984e70caa2a2c40642798c8a1714684852284b321bc38b82590e2a09e213fc70f0e22041a13ec31f10c909e608383b0810f021c05540219d760082134c3a907820f2449f40019d5e000451e400f801e38e2130c00f19d1096e007868a84ab003c16c4237801e2e2a117c00f19e508b60078a728443003c5bd421b801e407a0fec00f28c107e6007942c83cb003c94241d5801e3e120dac00f0f49068600788288333003c8fc4195801e06820c9c00f1a4d062e0078af682fb003c32e414f801e2e6a099c00f164d04b600788b28257003c5d34117801e2d3a089c00f0cbd04360078b708217003c3304105801e2c3a07dc00f15bd03ae0078b9281c3003c5c440d9851a0f8402740a9802211ac9ae40a785f600d204cc6670cda06b404c40a38fce44dc5f689dd0b121baa04acf090bf202547ea89af136219a204fc06b182e2c04310409d8bf2488a043c0a310e1021602282ea810731a41424079801e2e82037c5a10a96076a034c3cb021901061a38bfa806f0ccc191402d82e226ea015c7d5085a1f4a010c0c5015500664608a12802719542ac400fa01e00840078a1b116200ac00988cd08ae224c51f8cdb00323644841809e804322c40168b6e801f00dc00788b1029e00646c888ad115229d49ea812a801f22c40a780191b22008432c800f07b201bc45687770e1637e453a88a9222243e4384935700f203e200cc8b100421964a2380190a561c24009800f0226013c01683d9119a027c5b78069006e010450d92a301da0b6c1dc8af50f0a33f2034c8b1005a2dbca23809f00421964007870900560f640a78083111e28fc66d806900de1ddc6fc911121f249ec50d40698056511c38488b1115a00840a7888f147a28046348b99010629d4007802d07b2135c5c38285265e314c6038683067e0d0c6b9855f00d2101a041c00f1162196401083d90e16135c0fd4079801e19643ee8b1109c228ea020c6590042004c00781130e2621c441b8133245d00de01091a3001f003c54c402d801e22c45c8802102161962015c65900420f6400986b701f6319c7f688a90e121aec6c88c11022d003e4588021003214ac3a6800f04ca01043d0900f0326008432c88b1003214ac00782650e9a01043d08013201e0f6401b864918ca035c03c8817029e00ac4ed8c41112651c4228884d232201742748fa902fa4412015c8b1003214ac00782650e9a01043d0865900f2053c042900f1042208c40b88ad14ea008401b802d1b221a24537801307b2192463280d70e6600ac7a88b4b0dda234c0e588df18160b0402f84e9220a1d240be837b05fa43641838a6080f322c400c852b001e09943a680410f4222b453a8659004200dc0168d910d1229bc807871f0056011400988cd111e03e451f8a3d148626546c78c6912d226cc4f0853714fa3d445a588d300f208dc22c881b0eaa33d44348ffc80f3238c46f8c8b148a2b3a01bc8b116de403c01086590c4e22c400c852b001e09943a680410f4203ec280802b008a00dc1ec801314de03ac4c98535097a020c4fb8079147e4ce4a71947108a2021419f83ab0e92087c6a44079803222c400782650e9a008431380fb00f200aa041c0190056003c02285010042196431388b10a5609943a680410f4222b453a80fb14de03ac4c98535097a0f641a983710c461a0c951818b08c10106010865907b2319c07d88a90e9a1c2400782651162004c0208a3f29c60e84a38404180320104010865907b2319c07d802b001e09943a688b100f3336c6d885c1029e0e8450d4041804219641ec8c6706bd00de00782650e9a22c432c8021003214ac61483df0f41003e007802b9162027a007c079006e21ac43381150e9a22a43848041005622b41af8a75001e364430085ff1162008432c806f1b221a241308019097e0d4c537825312b2020c19f83011aae086a041c8b114de004c4668a1b08ae25740e78bc30cee046c1cb400f80420f6432c8c6711621c24037874d003214ac00984d7001e02746af947114ba34f49518a6d147d00ae010865900de22a438488b10032004c46685f90a02364426b856b1436115c0154037915222c457a80210cb21d3401b81150e12) (ReplayFast.packedGroup 6 0x23e195854301c21f740478133046e0cb40828431024a05e4341807905da14a43ee854301c2023c11b8133065a04140928179089a01e4176832b136e13b43ee854301c2023c11b8133065a0414092817900f20bb4341843100ba169c6ff84b70ebd0bb6247848700be089c1d282a9113e172c0354179824a150c070808f046e04cc19681051972062c2188339066e03ec195814f185e1f7421e812b00f21f940bc94470ea20bb4189869b148a22d424c849b082a12c425785cd07f9126e0b1816b0e22087c77782a907490bb6a23875107721adc36286c3095e0aec6c080eb0472126c3c583d3022e27f44fc80451196290413790b705da01f224dc1631b821da4388816a8627053c3f18543065a0cd419580e1185e3604075800f1cce2a6c5218c9313c20744683417980f222ac0a7854301c2023c0998237065a04143ee843d025601e434487e3066a0cac61787510d763604189800f153605e464943d38eea156a092ce55011e04cc1968105046e1f741e9843d02561a5403c854301c232e40c584310656049424d83830a53158425bc14b06270cac4558d810ea209b60078576824b395419681050fba10f40958695029e1f8c3f2854306720cdc19a80fb0656038461794470ea23604075800f0472049413686b70d8a1b0c85b84af08ba0c4a24dce5502561a54082886b185e02b4852860d18b626f43a8844f8d76094a1e9c08f0266150c0708237065a041465c818b08620f4c21dd3ef02550f4e3418e550a860cb40828339066e0cd407d832b01c2053c617887b0fca1f8c25b94470ea23604075800f0472049436286c304da42dc228845d1b7a0c4e11690a50932299c0b5426d90d628fc51e89bd1b1e31a4306860b1912220424d86d2824b1f8c7338a9b1486324c4f08b5a811f21ac434832b0a8603840a787dd04da04ac03c81250782023c34180cb1caa47aca238df90ea203ac09a81b1017628f412d8e6681970f041e18ef90c3621342d18ddb1bfe02ec6f283c3009a0f0438789f706260fd463288fd0226155c2e98528811f04ac195856f078221a46178df901d604d40c5804d04d639548f580bb011e2134965817308760fd45fb8a450ac6032c4dc833b093229da05dcdf914f2354a047ce5501f630bc086825b02fa023c08b878b0bce25b2047c86b10d237a45d18501046a02ec047844f07a509ae1e0826a8adf0f0434a8e5504d73be442684e90c4627dc6f2412584da04ac03c88690656150c070814f020a0cbc2b1944708c61d4413581250d121a5472a80411fae12c420d84af1bb6157c14a86b701d6003c2f58e66824b09ac1368105065e158ca23875108c604ac03c838701f621ac2a180e1029e04942b78d311caa010476a8fd7095e10746ed86b7001e2a6a020d00b0c461384020816a8adf0cbc2b18869065630bc4dc8c47137a31044ff89dd1462234c44088d5083a223c20986b7052a1ef4260c55f057509ae1368105065e158ca23875108c604ac03c80fb10d6150c070814f185e1a0c2608e55069e26e44df8c47137a310446389dd14623e54469888122f6235420e835506b629144488ed511be395c17b82ed08de09ac0c544c18d0604141978563070e03ec19587dd024a0b5e231848f090e4ae47eb805f08260b5c15485cb02d504963a8833306620cbc09587e510d630bc35d83e90646199c4d989dd147a234c7ca81251125113e2608d8687d304ac4358bad085628ac0fe897d16a909b62a180e10fba15bc2b1832f020a22943a883c1088e0cac457888907d21a0c226844f1caa21345fb847104da26e22b7c0fb065610dc231803b1112104c0a5818f1cae1a0c45288af0ea20fa42bb856f08e22a5c2d4456f886e22943a888890076063c0a5832b08c6104c1e081050ade0aa42b9457790d61aec932888e8ae74df40b5456f8d0621ac71d805f1caa11c469886bb015f02bc4dc456b8d6e08ba2b0d061141e04da2adce0301d5154603881371ce105be0b7847088eb1aec2f98f3a84b33254448413b8276156423a883304b248ca11dc6f90532081c11d88e68843253462e88bb0aa2108410389508ab311ac23093448aa70ecc1dd8f4901f5154605f89bd129a184439284208a971a5c905454781c60404687810c8a871c7c2a0c079115e2c4a29dc2bb1aea12c229cc14f01d6003c5f793508a6f0d1c0a7810d26a203ac6fa87170e2a05ac69f8d73095d14d664588d68a4f26cc29385650ccd149e4d989b51f3e0cec65440b3816600a2291c8a50a450f1638b8715067e0f148a292d1018d148e29385230e1622ac9ea45239bca148a293d1a30a450c2618482be8a4b2ee41b841ff8d1a17cc0ff452391562c32286c1c12689031e38580c68a171c5c12b8afa89f3093c23d430ba3a60c2c1cc417b866a05ea21cc6c7087110be2f8842e86eb007c1ba409990d602621bcc71906f10646323819087f33e841fc410380b2040a015c243005513be38a890a879f21bc1e743038e1e0c0a276c6630d65135e33186e282df198c0b744b78cc61aba25ac6630b0912c633f8d90895f19ec6c844aba55a36420b5c16b1b21129e29c8d90892315e46c8448f8d423642243c6a51b2112063548d9082bb05746c8416382c636420b4c1691b2111f62b98d9088e31a9c6c8446b8daa3642234c57d1b2111863688d9088a715bc6c844498afe))))) (q (q (q (ReplayFast.packedGroup 6 0x222c0c5893f0196087ea558132819721bc18180cb04d507be191888b01d604ac3a184e903de062c49f922f0ed23be41d9821f078204ca10fc45717f107be0758c2f026a0f7c0828173000622ec51e90b7238a315a0b2c3a301d504de2b1812b0e16018c6ed8775064604dc1f3832707be002c0828d0d000628f40b2810d1c7e33b45d9813282cb1dd4005870b19e243fc68f934510ca056440b8bc9026504de7bb8563111604dc10f893e826f158c4458775064604dc3ba870b064643e49ab893e826f033c6c04007a7de04ac03c854301c200ec3ee80070e16018c6ed87751eee4ae4191817919e20ff468f81e703de059409b884283df3ddc3ba913d03de09ec02f815b082d059687c8235026f01c40b28137082d08d677d827d25e5079e0b887750e160f7c00583c682f31dd419181711bb64ae4031870b029e30bc0868179026606c465c832707be002c0828e3f02be343400d841501562564228846701c6500c23d41b180c6376c3ba832302f24ae47bb81b108ce1194a24847b091238fa0d8c775064605c47bb8e93064605c43858999082a057c3b44179a5723ddc3ba870b08c62eac2168137082e05940af8efb0a42017c9f085c511fd001e9f7812b00f2150c070803b029e1f74075800f0362001c086825b26a228fc4ac817929b232e417680fb0316079c1a0826b0265079e11c92e682f34d4451e8a0118d228fc6c787e30fca038461787dd020a3a8c97f8f3b148a24a44cd8cd502f21bfc6a68e6d279a08f40f341798bfa4d4452189e1147e363c51e86ff185e33340138235022e23ac64481f30532141c65980fa800f03ac09587e30fca1f74313800702f2062a136c3fd1331001e07586ff07d6181461787dd026a1e34082832302e2001c005808902d60c4c51f8a3d04da2602189c88f216e1adc22884af082a123c95c426d8dfe1f8c3f28c6914023a8c52288bf1276180c25484a51789002e3888e30800f04143f187e50c0a30bc3ee89f518d232947518313148a001c005891e82f3189c37f812b02f227e44918605185e0c4c003800b04d90c4e4fc8a41111e1b148e290b713ea280437f83eb0626043c25487bc82f31bfc6a68d9502f10c4e37f83eb185e27d44fc8c691402290444790b7238a1adc362810f0f7a34e42af89a50576015c1768ea30209043e179810e84db1bfc30185cf1242268411a8a7d258227d436286c314022ccc5df41b181d61bfc0958c2f0d7639a451f8a3d1486363c4f08ca516a617e4300810d0362062c6ca8a7d026622d48518a45169603ea0d8c68901d639a451e8c691102107451f8d8f0dfe038461787dd026a1e340828ea3148a22d40ee81b1064605c419583350a560c4c13680fb0e86192c06484e90c3e355405543359862045a195c6890d7603ac617810728ee3aec099815301f603a408b43238e1e13843a143139486278434486bb01d630bc07486ed0266072c231846e836304d408286890d7603ac617805d00b204bc11183df022e172c13681071d7606c2136c1170d121aec0758c2f26c6401c32581b1826603a407d4179846204cc2318df5068e09fc1d8416f844a334c2f6874a824b158c11b832f07860412079c16b0835023e2c885970b2a0ffc86a403b90d621a42a180e1029e30bc0478115007639540b78563046e0cf419a832f020a03cc09580790fca1f8c34a81b102f2043412d8527138e277451e90ad01c6329c092875082f304ac34a832f020a0f2c45583990ea2114435d8179112506c60958e55288e1d4434a832f020a0f2c19a833d022a21ac434832b036205e44e389dd1d32151c7ca81a907320c2c2ac91d31c66114497590b701d506a6435810d04b6029c31740f3846e158c197810506060f2c19d8335067a395408a832b185e111c9cf869109964cfc056821f16b2126426f88b906ea23dc086825b01e611f4238853a81e721ac3428d6b1372335c4be8f870cd206a4079416f811e0cac2a180e10fba09b4099832d020a3f8c21883d7149237145ac805b062622242a8816f0ac10c4e1368133065a04142a180e1011e3f8c11383d708620cac1bf8cb916ca1f745248b591b8a137c3a1818b007639544358869029e04ac03c869511561d4431d83d284db023c2a180e108c60f2c19586e7075505e64358869147e28f44de8c6903621834440835d0209049617d8f950d9e00d201dc08f10d6150c070814f185e1f7401d812504da5364082832d06620ccc09990a3021a096c18988890256511c03c87e50d1205e2189c54301c2023c01d826d29b2041419681332146096c092841d086e4ae4095944700f21a243a88ddb001e07f2136c32b04d9049601d854301c2023c195812504db158c11b832f0796041481b80d5150d0496a2387510076023c08a87dd29b204141968331066604cc0ca90a308c614dc51f8a3d19b631a4092919f02550496086854301c2053c61787dd00f23a8c0f98a45022e128445a403b811e0cac2a180e10fba00ec247812529b2041416b832d026504962b182371ed60cbc082403b811e150c070803b0ac608dc19781050606379201dc683011e21ac2a180e1029e30bc3ee94d9020a0cb419883330266428c086825b024a00ec095944700f21f940bcc1f307d2045c5228323116a199c6b484a0824b4fbc0c7814b0d06150c070944709da01e43a88ddb04d9) (q (ReplayFast.packedGroup 6 0xcb41db80fb288e1d4403c83270ffa20343ff87ed0256076417e814f02e603ec61787dd04ca0c741fe85630006108c8df943f10ae28f43988a31035a0a5c14e829b112232144a688df177e1ed447689251302084c4a8809b01850c760ec83270fba125c20e843510a221fc398856314561adc12d88571882063414a8891268a40fc007415d82ba12ba189c0ff05cb193c763418d83ae37c407f82e5031a0722164c2c900f10c3603d86ee860711a415d42c98fba1ff440687ff0fda22ac3a8814f04c21e34193813307660414095832d076e03ec0ec82c905fa0bb423082a901d6003c85b86ff1b0a28f423f86830006157c15381630ac50bf62288457092e4ae42b142ed84b604344498731147a10741b1842318d2140c2b1887d1caa058c34186a285931aec07c800f168e0aa4086427da68a1e3477d81e104fa376c0ed42a98e1633c20dec55908820aea0dcc0ff03ae06e40de846b039103768d480dc853f11a43e9429991de1e64193830d082220c407b42758f320c9c03a85e5166a1042009c79300c6012c009415187fa1052057c68f02a202bc3054271a8d24ccc1d5426f999a045a11ec16b095d08d638a851d0975086638587751085077e02283b904dd0696174829e82df117446f40cb876e03ea047c78d02dd001e03c8007004f22ac3a8401d8cce3de43764007804e150c0658007020a038400e87dd067e48bc03c870b0eea1b2c3a1403ba1f239cc0848344804f150c0708d810195001e03c80cb0a8603843ba870b029e00ec003801d0432158c0478cf11caa009c2f9813b07fa03cc0b4846b054212bc2ce855481e705c49a2827b1d1203ca09dc43f143e11ac421402781c21dd4385808f004e1adc50f8174804f023c72a82351372276c49881a5147e28f47c5898113661c1c3d7823d01c21dd41a9818b0e163954698866701f604ec2398261087e045c0ef93d90c163ee430686eb0a5e009c1388024834b08d44ed89b91caa223c44982fb103a4f6411e8d310dda069403d408f9caa30bc086825b0be2023c11a89b913b608f46bb81e90b621bac7e3888f05f61ac429687a91c3d08f634a8202846b31044bf87a9111d086600e800483bf03843ee858709d61d0a00ec01d00f104fe0b883c6803b150c07080cb0fba001c72a803b029e077c00e810d04b617c407087dd05b204143bd870b185e1d0c25e88af02561a542d88b850f52356200ec45103c21dec3858cf116724d1409984570ac608643a18745003a25e426d92b903cd00763bd824b03c21c2c6789345064e0b6413a827709e614743fc810b1be2075c07f8435003a04fa10cc77b0e1630ac3b7851d01b2086427940d9864e036440741df8fba03840f082d9020a1dec3858e5504061a540f48cf103be4d1409982fd04a2042486641e9985e043412d8d3483bf1a5419380e10fba0b64082877b0e1633c49a281df102e21945468d1e83bf1f941328c2f1122465c51f841d084610ac4a6856319b2119c4938df101f60edc67d81df1d8107863bd870b1066093c18e877110ca0b243a140cb8fba150c070803b000e032c0f48235029e03ac37f800f1caa087c0f0843711121204238805f044624141ee8559052a0aa411e8451081a42dc1508a3d0abe127211ec23d10de15cc20a423d90e21d143a4840f0f2650ac15041e18a86038401d8007019607a40a78e5501d6087c11a8cb9020a003c09581e102660d1c23183c90756437c427827f0212041c2ac8d3f268a12440b185190576484425d41e18dfe30bc11e8a3d216e471474d845d1182237c5df89a5148a45ec21580bf146228cc4a68f8b130228141b6895103c234e211ec7e30fca30bc6348ca522f6291445d8c63047a42dc8e28e9b08ba2efa11eca3f1b1e39b211ac5630a86038401d8007019607a40a780eb0dfe003c72a93ef025601e434a8135020a06848228423146617dc2fa8a9b232e281436286c303df1164460822d134a4c7a0f4c14f01d611d472a40cb8196158c0c5814f01d6003c0038e550076150c07081ef070e118c1a3821f046a07a496080e1046241fc1d84203915e04aa0f4ce550bea17dc1c38563185e1b143618bff03d225dc85b8d9b147d07a672a85f7185e1b0c2fa86c517fe1adc10f90a301f60d1c23182e9047a080c295804502163534320863d13fa09fc27a88cb1d0a429c082855303d108f614a82f320d6104c095841d0d2a465a101c1170d6e17cc2fa85f70dfe30bc1018c8913ea28043de8d390abe2694150800d02d207749a2816b0a261c3c75842038d6e17d42fb8347185e13d4314879f131a3a1445c810510c6154c1018948846b1bfc79d8981136a1b143618a3f13ea42dc40d8976843f043412d94e483df032c2b1818b029e03ac37f800f000e395401d8133047207bc228845f08ba230c9608d4d0be617dc2fa85f10d8627d44fe8bbf11c608b44a58a0112be267447c8d39052a07846bd810504c2468467d80f483df062c0758133274e053a065c18b029e03ac007821f029e00ec0038e550a860384445893f078203ac19f86ff03de28fc73380cb04b507be19f81d501972fec05d4007911600ec2a180e1029e1f749f7812b00f21f943f180070ac604dc075800f019607bc3c6818b127e52ac6f28132819703ac09580cb026a04140018a3d1cce42dc5e4825b08a204cc13f914e8197) (ReplayFast.packedGroup 6 0x1aeca1081a500a610ac5d681fd146228ac4118981188218042ff8e9b045a2efc5e1820711ca24f415141a58d761bdc0eb80a5034a28c451f877d1d360bec56d41a58dee075c70481a50fd2083c39441a5865a1bdc4c0942111b6235c0d289411916208c1518207047e239a0ebd1531776352a0e4c23f11d5069635d80f9111e069451f402f864e00bc43241a59b1e1bdc3f389811cda14d20b6c4671be103fe457812b102e41dc415827903ae03fc2b183fd092e10740b681c902d21a2435d81fc82db04ac35b846b0d1207f2017c327155e21643eb8def05162854017413d864e1e0406ecf6f0b323cb41a840c58ea2005c03c805b019609841d98007018a0374457812b027a05b440b8efb106603e407f84670ab20b6a0b6c3b304c2032c02d8079002e031406e813d0f020c9c432922b034a0ff40b684f304eb1c5c6f341a58a3e0a7a0b6c781064e09f41fe827b268a125c94e824f101d04f63c0832703ae3bec432922b0926122c0b8813d0b8e09ec26b816b082904f63c08efb10ca47ec0b6851f1e5a04f413e805d230d037613080cb00b601e406280070ea2005c099856308ae1e041938105115e04ac13c8423287e5084398881702961adc4328ae323f60a9c2d18f2c818b1d440998105001e03142b182790875031603c82030ea2003c0758079000e053c082805b0266098406e80e10f1a037407083eb0dfe189c1968c2f01f209d451f8a3d130231a4500897b1d46049c43e8d430f7222fc46d80c51f9a25040d2855884eb03e44488e6707121adc062853f10f903163418695018a395206ec6ff032e27d451e8296802f098403c8327020a016c0658133076601cc3cc829911de0bf4208920310ca37bc1238f93115622bc13a85e70ea204ac06e929d002e001c00780f904f2158c20b816b175e421472a86b70f2909e60019246802f1f5c65e8563284211240018ebb147a005c13c40dd8f320c3c141805f03b2037217ec1d706250bb6437871902d61062172cdef1689084e07b844124e612c415d81c104250b8e23483fc85c30c8421982ad25990b6e0b481c88593431c38982430fa611a4224844107fa4d1495c802c853f171c8fd40f78e2620ec14f407381ee01cc13a4297a7760e2444841319dd204a438c8ad082531f4c606844100bd0316191800b0479030e4478d790dd5016e03c88ab00b601e4457812b0186041407087dd018a04a472a40c584c2032c03c88af0ea204c409581050766030c193829b0fba04cc14b87ef1d56076406982fd05921cc4449841d084628f42b19137090e0312164c6b70d76121c15d8a7b0c490a5e0658079115e1d4402d812b0186041461780e10fba0454099814f1d9a279c4f78bf11c1231044f08a3317063fdc8a98ea3112208ee22e845f1849010e08b832d185e0ecc086825b0a72006c3c080428263016c13080cb00f222bc09583b301860c9c14d8117026604141968c2f01c21f74455885b0ea204a472a864b021a096c098814f0436006c021c9811c1226542fd85fd0e5a08041b0820705261cc445c804308ba117c2998bbe826304343ee83b30fde3aac0ec82fd05da44e464e41298d2a350c5188e09137a182c309886706ca1cb202dc0791156016a04ec09d0219016e1d982610196030c03c8133020a0c9c14d81e5022e038426684bd115e04ac61787dd022a1d44098864b047604a402d8eab029e086c46e8197052e28f42968f5f1d361bc434d8a9e80b7016c0ec80d305fa18944499139090d04a606183b304c2032c03c832705360794098864b10b621744288751097a1adc35d816d025213d48c282971d56121c15d41298c9618fc54584012542017c094911682db05b459f86408477030c1d98261019601e4193829b03ca04c432587510266041408b80e1099a12f4457812b185e1f744ee89db18d228046208ff710fa3a8c73b8e9b00ae1a0c4d2862501a63aac0a7821b11aa223c9c087b682631d441d982610196030c03c8133020a0c9c14d811701c21334457812b185e043412d813113be27744ed8cdb18d231044b78ff71d46327417d88bb07162efc27e86328263096c08687510766098406580c300f204cc082832d064e0a6c08b80e109861334457812b185e1f7409881cb03b2341c755814f0436006c46e89811c12235c2fe85c90e5104c606580c301c201e413088af020a0ecc193829b022e04ac099832d0ea2096c16482db021a130c2668c2f0fba045409884510e62327440991d9085210ac51f82ed01e203bc46b8c0b1d562a7c45e814f1fbe08ec46f42db821a1f741d9852d23c61bc40e5813108a232741768a3d1d56086c0cb42c984b604343a883b304c2032c061807902660414193829b022e038426688af025630bc3ee8115083a124c43f873105fa28c45158a350716117422f87ef1c12336c62089e10c66053c7af8a890d36309214dc04b0f32461c1718292852f032c03c82970256030c10d814f020a03843ee826107661d440cb89f5147a3574075878109de05b467890ff0a3a2cfc9a2864116d21adc064888f0496270214bc6ad1ea9032e09980cb0209084e9a292bd05b506b607880ef0459067610385b8832f27a463482e0818b058c510819d018a11242584149901a076421a813081bb193c02582e5062605249a280dd032e5142061c2c90e3e04cc13083b3020a))) (q (q (ReplayFast.packedGroup 6 0x99a0eac42b0d3e0754306436f994632c20eac9c3137a254c518836f0e4a221201ad3ef021a17c43a880eb0dee04ac6178cab0756271c4fa8a3d0d9e467446f803503aa25fc51889e71fee45ec9c18c0a806b17c437b8c2f065a0cc41998c6d045a18c416684c9006a083470a8c74875727a46238c69110626d47fb917b066600a4640860e80371f7420e801b1da90ea60b18eab003501261d2820d18920ea437e86fb00910ea669b8c1e809300943f3849500910e9610687e90852388a18ac8270e263b842888314846b0b240ba8cad089208d21ccc3270f02348a1c6c0e518ed0e2e98689d4804702f419689af10da039c464890312a61a4c34b860f19f6083c5e8802301ca04821c1c7811372270c4aa895323de33ec118838287130f24152804f1a410e0e10080d886eb3e5437586ed0d62015403d4369965e09c21b2c4f522510c2e18585bf23a50a061408361965e1692140c71323623b0c140836885fb040499082fd002217821a8c19f12ed0cd62f9868520f10cae22482a0864317f445c431d8c3e29ec29d43138d8e42cc8588896861f218430f42f1893208b20aac8b911ee2efc07a815485d33f84a3b83cd0ebd0b7e51c87288247278c09183b483c3181c0f090d885bb1a4c3ac420b8df21f84105872885b731e452f42b98d9216dc33342b5894e12ba153c2b50059006600c8824853f0cc42e14297904e48ac602428b888212c400dc01b02d241da13ec16304fa188c30e80d302250a263118a7b09610a064898be884fb12c47b884ae84e71bac35c86bb16e909860a08870848b306452e838283e311f4035419984624b040cc41b3836645f2097c6471fb6139c0a98793083e01e40f88a4705be1a0c00387f7025620343878245025e51dc02f86410bce157435b828110ca205c44c92430ea1090653e822c840721ac1f9866880d31364278401f803e05c42318257075201a41d841c1803e01d42b682b8835b483431e41a5800e053c3a880eb001e399c37f93bb1aba2bfc3db8bd50d8a0bc425182dc82f32c44070814f1c4a350a0b6c7bb0f7220742b3413785120a2c3cc804e81e348bc95f806a81df21bc38d871904e5032e1bf91c9245d03161be886f245e1d2429d84db2855022625882bb038237ea02dc68d2889010e0158bcc805f1374193878110ca48ac2f385a30369006e0b181311dd205aa00bc01704b6511c3a8826100f20c9c082805b019604cc1d9801b009601cc3cc829911de104490188651bde091c7c988af0bb2179c095802f001e098c38692bb253a401465e81cb0ac61bc400189dc805f223c13c8a430ac6278495c86f10396514200dc089002e096ca238751021a01e409981170036205c0178827008603aa017c01b102e005c12d94470ea2098403c8327020a032c0998007005e03ac77d888f147a31a4457812b04f221fc2b1841d02d900bea2387510036205c08b8089002e096c08680430265006e08b8089002e096ca238751021a01e402d80cb022a04cc130802f029e006c075800f008714046cf8cdb1b1e0314319401b800e04341938105065a1e044578865025617649128e55003603840bc8136803704341968c2f003626042fe825b022e336c2508e0900861334077863309fa1ca40cb8207147a22f474d8d1c81df0e2c0788c9d0e62290c214842b13c216ea017c07900b6098401780eb15c62732017d44700f222bc09581170112005c12d8751021a0414617805b01960454099826107661d34280802f0f1a03840eb80ef13be28c451f8e051fee08ec64e40ef99b6363c6cb86328113005c12d94470ea201e40998105065a016c06582610112219c37a8073053223bc0758def1e761f540a7408980f2098412080ef0f1a0222077d447022e219c00b825b0ea2043403c8105185e04cc40b888f147e28f466d8c691a5e18bc25080eb01de209c0a782030e0e25ec0938ea316d5022603c805b04c222bc095832710ca2abc12081a5022e219c37a801704b60224a238751021a041461781330fa6053c38387050036336c317908d035a0aec25882e90b8e1432120c6f500f2016c13080e104361bdc0c980eb04132b8c3e941a58d06219c37a8089288e1d4400b810d04c201e402d80cb022a04cc3a18745113a12f4111805f115e121c0958e5501ff1cbc85540c5871a1d6a044c0790406005c03c8133020a032c08a88ab0ea20314344810d0d8e17e4617808919b61b045518a3d148631a44d98209226e2784751877d159e1f9c7c640c5819604cc082832d00f2005c4558751021a17e408a8981011328fc08686c70d123a6c59d401780f222ac1d982610196016c03c8017018a04f407588af02561e9c3a88117064e0414617813301fe00bc3c680e10dee02940eb8053011202d40d28e9b177e22ec7fb87e9041e356a0d2c05b026201e4457812b002e04140658a3f147a26f40018563048605c475d816b015602b40648e5503ca31aa098c4490e321f4a05ac45d1046090469240899d4628ac620853d1d4628ac6208e9b146a278419686f7146226046c7894d1c121a6c2158173014a189c5df88e311b2022435b8131216a0db460f80b50c0504c649e87a7185e081c7c789511caa192c098856308ae2112044c6f7185e3abc44985630712090c0948ca10e3213ec7af808915d622f2029c6f7014a04ac1968c2f0d12) (ReplayFast.packedGroup 6 0x220414b841d0132014c0998463068e428c76a8e630826395c159846f04ba0ec498b810720ee14949a24099917e243446b86bb0dee02644ee89f5147a2bfc8ce828f91260e7c1928bbe8133261c37b89e901322d4c4da84d315d6322a04cc9b3129627a404c835d06b640348924175848e0ea41fe846102e905de9f786f7020a04ac6178563065e000c21189f5147a2bfc8ce8e9911c6019c5df88f112820a3c14c887f03f241445188a2b1f1e26044b393eb02ee2aea14cc423065e1fa414b8ea30d3628ac13389c512ce05dc23c428fa7de04ac0828563084630bc147829710fe07e48288a310162083c704840a852f1fa41cd428f88460cbc34d80b904cd0a361d4824705c612c2123c1eb07524ae42cd8415055a05c402f8449090e12c211dc1eb07523f5a06fc20701bd08d62ff86890ad219aa0f5c48f0fde0a2a0eac689011906be35b82a083270ea420a8a0f07fa15640bac4690541055e2ac82a082ab1fa443f82cf0e5104f64aa8c4108ae3164449412d8462025c8d040f58f023584703851718662dcc27c855881cf1f740d78b1081bf0d6c66a89b481bb1f7406e8b108033335c62085f90d8e438463f86cf05f6006206dc02d268901266b08c330c8e0c3a023cbc90f720b1465f403581be072a00dc01b00f10096214820f2045008e9f7812c803722ac9f78023002e0e1c0958e550d2a04140708c2f0ea2009407586f70036045c0f2914106ae45b401a87e90fce17dc2fa815704ca011c07d83bd2146258c2b181a1084228c2023d3ef0dee02940958695017a37cc4dc89bf188e31044f98bf113ba467460f88d3040e08b200dc02501d61d440118017070e395408280e1006a006c17e804680374fbc313852b01c203ac37b8751002e0ecc0958695020a03ec1dd818b064e006c073804901b64fbc2fa85f701f61bdc0958695185e000c20189dd13ea28f4100820711a63e5409b8951045a08c44c6882300ab14243ad4049a7de04ac34a8285146228cc5158d8f140a31040d24035a7de1bdc0958695185e096c08685f1190632ac822889305f62e944bb40258046005c72a80e1004a07940ea4025a7de008c00b8751076604ac72a8695020a037c0c583bb01f60c5400282850ac628c463d8cdb0a8d008e45593ef1caa008c08b812b0d2a04140708c2f009203ac8a080350c4e0154099832d1e3e17dc2fa802503d501569f7812b22821fa437b875127ea1a54617815700aa0ed478f828f181603ec63190a3040e24ac2b1405581ea015407d4049a7de1d4472a802303ca04ac34a810501c20754099832d00921e0411a86270326219c2fb85f5047604540aa8713104e3efc09e922b04621f740ba887d074e158a0aad3ef01c204ac6178007050a28c45158a351c12256462089e10e5a3a6c7ca820702a908ee9f787810ea2045c0958e550d2a038407d810b017a37cc4de83831462158c14b828483274fbc3c080e10256182c5c289bd0dea064c518922b02ea068211ad3ef02561a54086836b01ff17c407f4049a7de3954095832d076a1d4408b81e501c2062c00283a50092158c1ac823b0be61c4c413823483ab4fbc3a881170256041461783870eca04340ab81cb87920a320abc75103160014374856300e7428c07d402380463952023d0a3000a158a011c8ab27de01cc075852b02561a5408280e1185e1d44023818b0f320c9c0ab8133004603ec14c81d5009623bc1f08411240621948c382e5048e3e4c100929d0bb2401449581cb0ac61bcc65e808313b9008e07086f7017a008c0f5d3ef02561a5419682670852108c1da875101c21bdc61793f5016a0d641db8c0b0f4e081c867823f127607ac4a74157820a01cc0ab428fa7de04ac34a8115017a099c20e84230ac6118c014c28f1da9006e9f783c9064e1e640958695020a0384435832f06620ccc2b1801b069e182c9ec80fb0052012c160918680370e1c4dc89bd011a28c41428881003621f20abd3ef185e04ac070852b01d61d44023818b07921a5401a83d101f602f402a83b504ce0d6421180db8ac637d4231871905e901569f783c90dee04ac34a886b065e0cc419983ab0ac627744fa8a3d08c63e54469919d05e20bd2023c6f70d2a4e5410693f500aa0ed44b588d7117624cc4ee89f5147a23444a289a905de3e541758157177e073c023405590d60cc419980550052385a039c8ab27de04ac08280db0316037c099832d076a01cc07d836b05a20d621b5d3ef02561a5412d9043021901ce06f81d500e50d669f7812b0d2a0384003814f043605e41f192230bee2f4206fc3c901bd036e9f7877f02561a54070820d06b204cc19683b5138a10a411d82d1050a28c44a683f901b603ea11dd3ef065a1d440958695185e096c08685f1085e1cbc3908f1313ba28f411d889286b34fbc3a8852b02561a540708c2f062a001c10d8285146228ac51a8e09137a253462089e10e5a1324268869506b20dac304922286b321ac14f8d3127b2245c4d5890f02ad0a361cc804f04a20a34236911481bf037c38a83e4835f209c16440f5865e0cb42b190a30265009605e80bf0fd21f9c45d802511ee220c11f895723420e3c0d780f486af21ac1ab8359189d0a6e231856283ab0c9c1f0829a80ab0cc4435805522f61a7c05f81d506dd0ede2fb8c630052302c30989ed27050ed6215869f017e)) (q (ReplayFast.packedGroup 6 0x3d607c86ff065a471474d90b701ea117446c816f146228cc4a68981140a3f343dc810f058610a41b3416f9d46049c0b74125864e1e34075843b0ac6000c51e8125021a4d446ac814f102e1c343f6886528222abc3e941258ac610ec0018a3d1d3203ac8e28423024a18143138255029e001c00786ff1cce39a485b91bf04f2114422c8a3102660654460894d130212b47e88499123909563c6870d0fda0474005832309d202141ef86b70d76121c15a42298f16139c9c48f4b10de1c3c212816b144a08a42198418808301042028df48083428c23183471bea405c16b870f04fe08f4020854d1cde15620bbc7cb08a2205c606802b0452172c7778171086a10520a9c4e70f16191c0a981770fee2a2c9c48c0f10de144c1368424848f1e343f68ccb064605c211ac70d0fda11542a741c98fda153a0cfc487091e017a0bbc64b099e2a2c9834173864e1e3438687ed023a002c19184e904c605c495c83df02be008420a804f090a0a420b7c97b181505b61a3846307921e340a4800b06464514064914f01561d0c0af84e907bd037e1a3846307921e3485182f521be213c66583231d4a203421a846f1cae105a06ccc0d0cb502462318daa8093095406c400d80f222ac00640239fee454c75188ba801b008c006810d04b61d4408280e1087630bc00d80490e9a01cc2b181610132053c10d801f146228ac7048c4122aa4c4417d888f040e062c40e803502660cb46b2897f177e17ec190401f81c2041421d801b021a1d340b08099029e237410d8c2f039a454c7518c0b003e28fc51e8e0901be455200fc43b01c2454c082801b021a1d340b08099029e23746178ea31816266c73b81cd083a086c449888f0122114446a8133033e00d41a38ed5003e062c209816b26220a5424c89e713fe05b204cc7a7013228ac620889308a2091c34485f9055905863a680e1087630bc3ee80070fbe039c38988270d1217e43e9855f0cce27544d989b119b628f451a82fb111e3a8c14b8a0d1f6e2092039c751020a10ec000893f006a04ca024c105087630bc30280eb0dee01cc1f58049025a053c0079351147a31a40b0412d87d602645158c411126114412386890bf2488c196808c813321f473b8683051901261f586f7087630bc00380991456310444984510092091c34d85f921d6023204cc43b0fce1fa43ef800707d61bdc6178ea3181624ec04c8133065a02d4151812d147e28f44c08cd5040e0722096d1c51aca237a04ccea3052e1f9c3f483eb0c0a118c0248a3f19b608ec34490c301322202024c7e70fd2302c3ef83eb238a0bec46f81a7048e27440244073820a10ec2b181770fbe2064039400d801a008a07acc951d6e237a048ce9b11aa223c44886c302dd021621d8003147a224c0008451095a04ca032c347200e0e84999405380ca073c1cf86ee80930a5c35d86890fce1fa48e282fb073e08d45df89db217100964ef8a3f238a0bec147400d8c4e1d44070801b00a603ac0128007029e086c006810501c210ec617801b009228c45158e0912b2310498891551d9a062c1008207006a04cc196839112fe127c04286bb01f2180417d881d045902163c086270c0a03d42e7812d01b10126070810508762374617801b22a638347518e7711b6015c3418947134a02448aa89e713e2382462089ff1196012408b808502660cb45c1897f111e301c36184a90acd021601a90a30316021407d4091840208340c5878101ea0364127824b0ab212bc15d823d02d22e02006c751020a038421d8c2f003618142b181f9065e108c8df90511462081c7048981127e3b34048849f006a003448e94210265009600d80e100a603ac3a8810508760b4412e81750d121aec14c8e77226e28c45158a3d004a382408b80eb104e1e9c21d8c2f11260ab44338729053e08340b9818b091a3aac57142ad92fa2b4c508429f9c12352c394872711ae081c2618c8b053e260214cc43b0d12209c168871301c21f7406e8243218e00ac3e9818b0abe0834016841d138a22044358f46805b1c4c76a80150ee60c6c1a692f307fa00b212ec01b01c2014c0758751020a10ec2b1800312ae24fc3c080351f7e0956099823123dd0376193878101b907f69f784ec839b4fbc12a419da7de07f20c3d3ef106904ae9f786b480a74fbc3a88105025630bc3a686f700a6001c0a7800f11ba01cc0b08a31146628ac7048d8f140a31047088729180e2f548ce819d111d058607c88dd0dee454c7068ea30d06236c45d8941029a1adc36186c505762efc2af847f180e0bdc6cd8a02829b399c9608a3d2052274a039c6f7065e000c21182791c4e27d451e905115fe35348ce8e99040e24b2029d3ef0ea21bdc082812b0c0a1e9c0bb83eb02ea1aec03991371cee03e44ee8a3d146228ac51b88211046224c70480250e521c9c103816100a605320b0d3ef025639dc515897d185e162c2638bed02c218040d5822c829b4fbc0958c2f11ae22ec6458bbf1d360752039d3ef0ea21aec1f587a70dee04ac61787e704ba28c45158a35146e363c62089e115fe4674449823500a701cc4bb805327de04ac35891e280e74fbc095842b0d1207340a68e9b030e04cc05c8072846b1aec620889312fa1f9c3f4868900ae0a5c4d28bbf1d3606ac11a808c84bb4fbc09587e70fd21f7434483eb0f4e1d443a68c2f1d46) (ReplayFast.packedGroup 6 0xecc08a81011eba192c6d381950ba2049426b80710376071c0a3814301163d241d78f291e36012c069834703ee09948c281fd033201742009273029d04967ae85590153040485180a90ac5048e124832881d3118c07441038fda41dc43240db8a1e144c59784ac8187000c51e89dd125e069c1ba40218a920c9c3c681010ab219140618b2f0ba614642e280cf10ca2034253802081870f4408085590c8a4614193878d095a3ca428c82bb268a479c44e818c816f1c6483b857b1dce10d401440578212135a000c8ab000101262878eb0808311dc8644037887642544dc89ff0be603ac617814f000e003c37f813912fe1edc214842b066200da004cc47001100e61279018803b139426d92b91fae02440b1879d02d500366348a0110fa1edc34184c080171e340054001800200e472a85f30ea21aec21d8689020a00740068041016e053c00380491a8603e489b8bed06620ccc515881d103e28f42b2822d12fa224c0d58f9e808300e472a80010ea20414617843b001a00743ba870b064e01047648133065a01243f680c2809317cc35d843b029e001c07c805b0f662fb2020c5f30ea21aec21d8689020a1d342b181a10006108c7c190451456255c0ce82ad0f52012201cc001001a00746ed87510d7610ec3448105007224fc05b8563029e001c95c80f9226e205c40e881f13ba28f44498041021a2d1c7e3832d12ed010622880631bb61dd43858cf1245649640ed88ff00be0104182841702be056c13d4041870e0d4410c403980c61aec082843b064e072c0999421065a158c091810d0082053c0038b4701f1000621d80011caa1a543a88105001a00743ba870b007224fc2b180b701e6001c086825b1a8617c44e48a31145628d44de8cdb188227848558d330d9e0bec7af8374807310ec72a8695020a30bc00687750e161c7c02b80071a8628c451a89bd12b227840248ec900f604cc086832d007101261938105087600343ba856303f224ac05e820101f6480c1fb8048800300343a8801d000224fc05b80db0ac5000600680631bb6041421d870b064e0f7c0e58041090e04cc081825b000209f42b14103801a376c38583df090e1dd408141239bb64ae4385877519e2091c25a83fd145e048c42881e68247376c38583df0eea48ac13a813e80f743fc2ac807a820733c487f855902ba4d12079ccf102760ff4079807108d601ea06dc06301b606c4406848704f9036e3ba870b0276311205bc607144a3dd203dccf107fa4d140b482a1095e040c2ce812a80af209c3f682c903c23dd2020c7750e16209c0e4401d801a010405b893f020a1d4472a843b0d2a062c075801d029e001c0078d431b0a28c45198a2b137a363c5028c411f722f548e28e6705e61b144bb8241065a3e2a00ec43b0d2a158c617871f003a28fc51e8a43137a31a457689e11a86220420e8429024d00762b187ed0e1a10ec34a80eb0e3e47140468133065a3a6c1da801d00ae04340f480db1ab100762f986bb111e0bec40b87d30abe0074333838b00f5015e1d48057086a4ae40948441105a055a02bc057024502368e28387024a17cc35d808d11260bec4ed88f512ed015e02b831f0ab102de02087511caa10ec34a80eb020a003405b83eb029a053c003800f0dfe350c6c280f9146228cc5158a0518821ee43db91c51cce0bcc2af86b70d8a25dc5df82a105760cb44ce8163030e3e2c02f85870acd0536193843b0d2a03ac617878d0e3e1c343f6810f02660cb4061814d021a096c0f485b1111e036e228881701b5030e0618a3f147a26f4004d3310011030e35d8695111e030c40b81ff13b905363f6870d0246107495c89c5051608042d3874a82470ea402b8a2108c2156413183fd105a0c42087c7ed0e1a0c9c21d8695185e1e3438f80f5021a096c2f8810f147e290c2d889bd19b62784198833321560b74091410f870e0fac08780c303aa276a05bc43b0d2a03ac082800d0f1a158c0d0832f0846000c4958a311466099c51e8201140a02dc74c91c51992053c00786ff1cd242dc7c581ee824f1e9c67a85910b2a1bac30586b70be6015a092c70d0fda043e23180db0752205c7eb888f088206ba06dc3a909061f543e9812902620acc234843501b503d63f682e10e1a118c0328029095a3b0c0e092b881d3401c0328029095a09fc95c84910a32137c25d402988c6428c014405787520a84224846902e20542020c00d020a015c49f856301d61d4421d8041021a096c04b814f000e003c9a886ff01f228fc1148d8f04dd025e38687ed012e115451f811719b6363c8618c37051a205c24381288083158c0758105185e10ec074814f000e003c37f8041147e28f46c78c6914024eec4bd816f11f61ee2020c563087603e43138105185e003430290b701ea1144020813281d3062c0068153022e0414617843b0e3e1e9c38681751bea1aec3448133065a025c51f8a3d148603a44ac8d8f18d226cc89b89e117d63a8c3be8acf08be117467a88670b222b9c18640978fda1c3444781771125015e0758751185e10ec09283eb00ae043412d8247029e001c00793510dfe28f4634897b02de24ec0a64057824a0fac0758c2f08761814313812f01be04cc0b9832d029e001c00786ff01f203d451f8a3d12b226046348a011d46049c4bd816f0f721edc02b893b095240a448e80970725)))) (q (q (ReplayFast.packedGroup 6 0x7ec01b40ab8002188c30f873f09c2151201dc001007e1dd4385926d007500fe00087750e160b6401f822515ca0f6c40640818002376c9658775011a017c06b8a6701021c2c24386230196187c27083d7245e129c08980ab19e218e401d40898002035494593a10c4629ec04440bb80021ec45cf409b80021c4c04d87d5026246c4917942301ae0aac03540b98002209c389806d041102de9458000816300041e0833f007a03dc1b040878002209c389878121fe09d47b7922b25e648bc92684ab010d02a600088270e2602a468b80cd069a48ac2248781060a3022054d1a30001026e389805d091e084a01ec00107820cfc07b8b2f068a5074a348271218a095c9a2803d038a0caa046c0010e163c62026c001062a022c046817d0efe0cfc1e0850b162221fc20e8097009a0d7c4708344812f2b0c000408d80021dfc19f83c10a16022c28b82d1163202345888e7711c23ebc2308344811b000438582a90075022e000833f078a066a042d1f1194e000406a8d2928b901de03b800080e301c400040738e1a00da018c001101a1da4191886f0e2227dc60b86230e7200c2038c70d0fda04c451140658b5a07c43114057889249ca025c0012596017c0958227000203141c240178012005a024c001026a0cfc1e08ef9109a20342748dff01750106000833f07823be4426848f04d500de6f28000806b00041eb864b0fe900ce000848f088214ec1fd8380805b002484b8181212900a65978268804b11a42eb4023891e3f12010c00101aa4d2c243848f060d007e00083d501de0c9c4388d17245e098c22491af176a04da00ec23108a209a200dc48f0379005e344844e8027000418582868017000419f901b183201aca2e400986a600060008078800b2cb4016400381c615aa000c8ab0002000c00b8005031604141dd80fb076600243ba800b0ac60d1c1ce92d50a1620c48a2851b27c1002e0008003002e001449f40098ea200040018017000a062c08283bb01f610ec3a68387003603840ca820d00e6158c851810d02c202640a791551776007a002c1cb0e0600d2001c8ab000a000400b843b020a1d44075810d04b6002407d83bb0316002c0018e55017a1a546b592491372158c620810f26a2053a001c78d064e03ac3a8843b002631a450080030ac6091c0a78007001e21fc5ea841d158d004e0868751147a4d446ac814f102e08d2005c10500020eec0c580eb185e10ec00b801b01c21bdc00585010a72452425f8823002231a400180230ac62efc11d81cf13a100464e389f5147a18cc650889301c608c422890cc8017038437b8605185e10ec00e86f7065e000c21185db13ba28f44498cb718ae0ac44c28a310b1e38244a689810bfa22e4103872d06da02e414b40098042001412d810d01d61d440828001002e002408b800b127e00440a7800f074500462b1843b0002005c04b8e550d2a278c616808c801703ac005814f001e0592005c501022a10ec0058e550be21a545d1810f19be32ac1b180bf0ac6116c22c803280130084002825b01d61d44082843b0002005c1d98013127e158c231814903e6395434a8009029e003c10f83551535002634a878b00120042009c52b022a096c3a8843b002623bc72a82310d2a4b040a7810f0ac6108c06188230339008608a800504b604340758751020a30bc21d801b01c21bdc01081170a0214e405291491046009428087510876000400b8387077a099449f85630476274415e8812804b25844b188df004628c45158cdb18822b5c319402184b6043429580e10dee006c3a88105185e10ec0008017004224fc00ec563003a15040a78197178d007637b8387047604b434485f903aa1f9c3f48a2b1d46008c440802506aa2602004c009147a0232004cc4705b60022008c01d0239002e141816d0f1a0c9c38687ed023a0c8c3a2800b09d24514064822307be004415b815920ee368c08140218f320622002c001002e04143a880eb0052001407d83bb0316008402080df1caa03d405e803680831d440758029000a008435d843b0d12041400080fb0776062c2b181a1084628c40ce89bd001e4cc412a8e54804300041d98017020a03ec1dd818b064e048c3c6843b01d2158c0108e550d2a100c100813705260934027855901b619143cf8109020e4d142488048804310ec0018a3d1d324714211832f01f6189c3028255025e053c003804f0dfe42dc43f8ad508a211645188201095a238c4a6898106da12640588910800b00a40758751020a000400b8021022a10ec1c390a30ac600147c1800304ca116422d8a3d077a471446f896080430ecc3a890a30152158c0108004805303ac3a881050876000400b83b30036038437b804b01f60eec0c580290d7601c402b8117014a075c042834700ca1b940208199016e053a042c6bb08761a2407d8105185e158c0d08f83065e108c4978a3108b2116c0e8811f129a237c605820f06d9015e3cc80db0c8e0d24613863d0bca015a038c4ad010a0a6a014c105000203ec1dd818b0c0a30bc21d8627002e0e1c03881170116158c2318065005212b423084912572123c15d408b8dee02941978003084627d451e919d1d322efc46c893d004628c4515894d1302259c7e682cd125a13fc6a680b101360db4107948280e3036c323863d0ab20e840678701090e281a025c751070e) (q (ReplayFast.packedGroup 6 0x30bc13286050ea2158c099845701d6038437b86270022053c003800f216e36140aa8a3c80230044010804f024a00740d581570892033c83b882d08d6006c150816327d206fc0a6401d824a04cc2b180e10336123c22087ef0962007c019814b083a279c4b38e468023030c011819a801710ec617856301d6038437b8751070e002c72a86950022062c9ca801d021a096c2f88c8303e626046558e9905f626f466d833d067613142a581a8803b10ec07580e10022002c72a86950c4e00740a78285146228cc5158d8f140a310494b81a4803b052409f801d0372031459781b5156e065a008c43b0016395434a856301c203ac008811722821504012810d04b6360a012c13f0742031400ec82b01a50046617843b1caa1a5407580e10dee1d4403b80fb0022043412d85f1190607cc4c0889315620fb46d94011887614ac0a4813f01d6038437b87510c4e036c1d08559018a16bc2f28025029e001c00782852462361451886c508a211646c782f51a36230424c823113220152005c5630ea203ac008843b01d603840a4813f0ea2002c0a7800f02ee27d451e9195003a42da008c149027e066c24780f5002203dc1d08559018a114c15d401181c2045c09f83870dee045406481af032a04340b982010a0212f4628801081eb052403b80f482a3035c0de880d034104a6247847d0575049e0c693890e1e08f2047c1270f1a023c16a880d01ae05b2083c18d041a06f4094862280f704b40978781024a01ec082871502a205ac10c4069840a322c4bf402b825e04b409281e9033605d4247820701e2186423e85ad00d2041a002c713025a00ac1218004831304bc0c6821f03c21c540b5818883c73034021824307fa07e406b80d8817307fc05c41c1825e04b40c682152362088a0ccc297177d064609681c108ce0a9a048c12d012246c40e1418588ca0acc0ed415598d221fc0c289e90e5205549278191117e3f340f189b482eb06640fc416782ea07a403f816703f1067e72b814c8253123c243816d0252017a0c4c189033e0a220e4c1af0392057415282570455088e38d82ec80030c2c000404785d20002004c009008d087e13080008433158400042179bfe0002047c08f0001085612280008087010c00040ef81de0002078c0f10001084e9a5800084230f1400040c7818e0002107c0090a450336066800082cf059c000411182220002106c5ed000108261638000840f0e5400041ff85f200020fdc4b3000107e628a800083ef507400041f38012094a0f8ccc7000107be0048b7883d3085c00041e79ef600020a0c1410001078641b800083b735ec00041d9982200020eac3f50001073e533800083972ed400041c990e6000209ac1350001071e5918000838b0f64000407f80fe00020e1c7c5000107061a58000837b27dc00041bb86f200020dccb29000106de5db8000836b0d1400041b1a92600020d7c287000106ae9178000834f160c00041a18ed20002036c06d0001066e180800083333f3c000419791c200020c9c3cf000106460048210831b3a140004189879a00020c3d14300010606559800082fb002465f4177a65e00020bac9ad000105ce0da800082e35364000416fa8ba00020b6c89f000105a696e800082cb4d540004163a59600020b0d3470001057e579800082bb474c000415b8012324a0accef90001055e68b800082a736f40004151998200020a6c8e9000105261e08000828f111400040d781ae000206ac0d500010346068800082872f34000413f867e000209dc37d000104e600483be826f0e14000413186fe0002097c3410001030600480c0825b10c4000412b88860002094c2270001049e1128000824b0f54000412387ae000208fd1db0001043e00084310682064a042c0850001027e00087870c8e030c18c814116620c02017c001007e02e404f8b11005e205c07c810f091e0e52087c0010602017c1bb84870c3d00be000878100da0c9c432802f1e5a2a7203ac00125960c9c43281db00ea513c15f88e903b21e8c02f410980020354083830703b60764a278316820f00042d185a1036901960008105064e00fc3c0806d05f22c4403292cb06020f9c2c18511042a136442c876f0aae0c2413b82e728b20e12032c0010bce138c432881701f2123c032406f8002041c03783730bd2070c0db88e8820f00043c0806f10de48bc1b98cf10a3a4d143228caf037623a2037c00100da0c9c01f8781060201ac3b3887080d70004083922b10ca01ac04f85a300de188a083c8310bc62192082c00104962d0204bc001067e1e041288e37012d02ae000825108964a9c05540cb80020cfc1b440bb8f022c6419383888157000403680ba8063000406a87eb044e067c00080ab0196111401841039f5204da07bc001067e0c0424780f502260c740da40f580020cfc180848f064e138c31180f706f604dc12480f500d503de000833f0602123c271862301e203d623e853a81d3000457980590095037e0008051006a192c8939347251606e4341848f14f644fc02f828520ee289a069c07508c211a41508303030e063c75592d6819f0004917844910de0c9c77187d3144e12e442d8290819300043258301224e169c9a340c580024ccc1a2402590560092061c191000102fe28b846b09a902f66058c3904b102ee3c08327071202ea01bc0010782) (ReplayFast.packedGroup 6 0x8dc22b82391d820ecc1dc803101f5002602a8817004a000438680090ea203ac617843b021a39542f8825b0d2a35640f9916f19b61e2c4f1811680ab01c4000402580021fb43868157019a138422481e724e50026004875101d60094096810f029e001c00786ff009710ec0978e550d2a350c6c28a3308a2281497b402580121d440758563004a053c003800f006730bc21d86ff1caa1a546a18d85146628ac5028c410f72471414e83f118ae25449114025887630bc2b180091caa000409a818b0e3e1d4407587a70e1a1fb40398133046e08e422b803317923b0451e83b3077231a44b480fb15823ff46a18cf50b0e012c012805901a206ac0b480568067000440b8070804b048c0744009800200d400480fa8017000409a818b077203ac11c875108ae3c14760895b12b2003c4108823118e28fc38687ed1d3211540338117128e0182004c43b000201043a880eb0012047c0a78007001e1bfc0058d8510fa114451981db140a48ea005c43b185e1bfc1f586830d361a640058a3d18d2280443f87b9058a05f2005ce670d6e049a004c43b000204d40c58133077203ac11c87510ac608dc22b8f051d82255c4ad8959001e20844118c6912d2231c51f870d0fda3ff474c845500fa077c08b4001887630bc00480e10ea203ac34486bb004a00041f5812f025a002c72a8335137228ac6a191530fd200b2005c43b185e1aec07086f702e2004407d813302ce062c1dc82390066205c005810d00a7420c011ccdb002d002e21d8c2f0046059c0c5817101f604b4097800b0c8e005c08b8215126a01148b44033a532223a011c43b0d761f7475587f1226e035c51e87cb03f1002e0b3812d030a078c38c80ef037606448d8934504121f5a000c43b185e038400486890ea21aec01287a701d61bdc2b1800b1caa17cc1108aef0046062c01981150002043464184391956343c04a8e99014d00ce617843b1caa17cc2b186bb0d12038437b80fb00a6005c54d898107de15da000c149027e057408081b900020714049882b027607d405b8bda804730bc21d87511caa006c08b813f0be61aec34480e10dee01dc00b80a301f626f44c080231ace425427b833d0676132405988bd07421fa44cf80c517da16bc2b4401b887630bc07082ff002726f400b400b8ac61d4400486bb01d6002c0c58013026608dc110801b0bf203ec0868161042602dc2d381fc802710ec0c585630ea21aec34480eb01c21bdc01980fb002606dc086841d0bf230fc5188a2b130231044be8203193900ce21d8c2f01c2158c35d86890dee014c07c888f15361fa43f38a3f147a290c20e84271c12363c4d989e10386235c9d58a7d0ea6080464582b918763d7c0194053985e10ec2b186bb0d120384410882300a61fa43f3803300aa224c51e8a4318d227840508c3e80ab30bc21d8c39080e07446d94053887630bc411882101c21aec34486f71cee44dc5188a2b147a38244be8e9911263074101806911c500ce21d8c2f01c21fa43f38033147a290c63489e1158a014c0cc4033887630bc3f387e91d32224c35882b1187228d40e88530801710ec617856301c2002434487510d7600940758265001604cc11b822108ae3abc30085ff147e28f44ac8c69226e454c5628ff3052e302c4b188b5047e3c141cb813902362572005c563027e002c0cd85870045009621d8751029e003c9184023887630bc3a886bb0d12038437b810d0bf2005c6558cdb13023a3c04a8d2f0676141445a88b9134e315c2ef8c9d192e09ca005c13f03361fbc02e8125064e03241d080c5105615c43eb90d902050026617843b01c21d44075800b0012395434a8023147a320c634810d021e0a12011c12d00460ea4087814319a20432011c43b025e03ac0a78007001e0a1485b8a3308a22814a0584128013002c3a880eb002204cc011818b0382053c7018d8f147e30bc21d80e11462454c50180eb0dee053c003800f050a073434d80088047002c008813302e21814096812f01d6038437b8751024a07a403f819b0262080424781eb040e03c40a78007001e15440888129029a1adc22883fd112611fc2d78461147e04347048bd90ce900460b8812d08c63b540cf8090801710ec61780eb01c21bdc3a88563001604cc11b80111caa00cc2958025031608e40118a3f147a320c6c7898118d236543ab85f5003e20844c54033887630bc72a869508ae038437b811703ca450405281d71e3e2a5405a87e90bee109c45d88d7177e23c474d8a3f148626f44f0861311a60302012ce550a5601dc01280fa803f10ec0709153003d009621d8c2f0d2a038437b80b527ea008c51f8a3d1486363c4c08c6913c2007c4698c631ff6237a011c43b185e038437b93f5016a115c74c91c51126237c4608991003e28c46c78981192218a4650401f887630bc0708ac11fe6302a008c00b046e04cc2b180e10ea203ac008818b0472006c07d801d021a096c6768221147e25646c792450c56328200ec43b01aa048c2b181810c96037c02881451462038c4ac9244803710ec61780e1016a08e422b83b91ada3b044ab8959104227a46348a3f1fea454c5628e9915b5004621d8c2f001608dc099856301c21d4407582650022043412d8ced0bb6088451f8a3d0bfa256463491531fe62b1460588db116a259411f91ef248a03b409c40118876))) (q (q (ReplayFast.packedGroup 6 0x21c6a1814f043601ec5188a2b146a158c11b89591882278422b8bc924463a6c7ca8c950bee258409c8c12800710ec61780091caa1a54a23800b02661d44070800d01f6000c086825b2132336c0f9400388760384005800d01f600043bf80091caa1a54a2381330ea2145c168814f000e086c1428a31145625646208011031610fc1dc80030ac604b4079804b0e2e205c0b580150ee1000e00480011d5e000c79e40118876511c00587510012395434a800105a20a145158c410266038400685170efe049403d856302f23abc5e482010d6e205c117876b10c20592006cc2f087600043bf80091caa1a54a2381330ea204540918077018e0034086825b0be207cc3978cdb1ad618b405684f5001e04b409b876f03da43e2007c43b0be21a540998563046e2bf4676400d8c9e145c0d6400b887603840048e5500021a5400581e5001a0f8c0a7803d0fba350c5188e09137a3a32006c43b0012002c0f28149027e038472a800104224c3c1f1814f01623aac14080d1028e04da005c43b0012395434a8001009a022c5188a3501f62784005810d04b648f2005c149027e00043bf850b0116002405d80cb017e4a9c230819725d50026000800900c61dd40a88ddb02c622ac3a881d50266023402f803f0316020400580fb001a043408980ed171a187ca208563031e11440a9400d800200243ba81511bb6058c0e782a90075002e099815f02e200d40d5927d0ac6043427a845710250026455843b185e00340998751001203ec007810d00a610ec617800d0266002407d800f021a03b412d800b07d61d4407080010e9a039c04c814f043600440c583b90026045c02281d7002e28c45158a351c12240466d8c4112de2784766820b024218cc6ac8c951ebe060c6054017887630bc070887d039a1a6c0be82cf05960b7a009c00901f6003409980010016003c008818b07720434076825b0ea21dfc0098a31145629a466d8c41046218cc1b28d58802710ec61780010016003c3a6810d04b61d440738099029e0fac070915310fa073434d817d058206340f0814103f10046036802a801f30bc21d800b025a003409987510012038400081f1029e001c10d800f0d7639dc07c9137146228ac40e881f147a38244be8e9b1126238c0bd8981191600440c5820522a9004621d8c2f00020024005800d025a003c0f8814f0ea2001c09980f9103a207c35d9137147a3a6c471821b1cee28c44498a2b12fa05ec4c08c8b03ba205c097878103360c9c036809f00d5003e0f88189031a07846198715008d0036008800b8016062c2b18751001203ec070800f026608dc1dc8013001a2d740864013887630bc1dc84570d763abc51f8a3d12b231a41c78d5122a63fcc562823301ca302c46b8c8b19362bba006c43b185e189c00480fb031604cc1dc856308ae08dc070860500020034054814f0436004c08b81d7002e28c4704895913023b346a882af093e03942e7401788760ee422b8ff3158a005c51f8e0912b226048aa8ecd1aa2127c1c64017985e115c6428e9b0179004e21d81330c8e20440fd8fa70d06020a007c00b006e0002005c009087600043c08751024a0c9c055810500ca013c01c9361030e0a4c0378113005d0026455843b001204cc0b885630246035400087510016064c00786890d763abc51e8c69226e220414287dd083a209c67f81ca801f10ec0058009026605c42b1875108ae0034007810d04b633b43988a3d083a31a40e3887d0d060222007c0d50002048c0c981711ac2192c5b4801d00a205140f08efb04624bb2006c0010fba1504413809a801710ec000875102e2002411b81230f020c9c0828065017201b4003821b00161a2407c809d102e01ac03a400b8876000405c8007029e01b43a8812302e2019419387810266158c22b8021021a096c0848ced0e62219451e841d102e3bec0d38df1043a0032004c12301aa000409f81b7035e02ac0b78e330256462c04281c9263207dc1d68751021a13d450c40019156002c0008009087630bc0968e550d1a17cc09783eb0ea21aec19a89b91456276c16e8d43212e1bb40bf815a800310ec0048751001e002c000808f031605c407d870d0fda115408b804501d600243a891b502661aec11c83b90026205c83b888f032228fc2e5893522d1004e097804307fa12140ac80d8801710ec0048751001e002400b8001001603ac3a880130045005e21d80090ea2005c007c007001e03e200bc0010012002c2b18017087630bc3d38e550d1a1c7c3a886bb01f2004c447819d05a6045c521842719ea27847a94017985e10ec07587511046208400087ed0e1a04d40c580090016395434685f30ac61aec00b89bd12b2425430580ad097a079c08e8749042e08040128133046e08e4757924512ba046420481a2804b158c09f814903aa354c0b1857506e21d8c0144013887630bc72a868d0f16047425e801309ed002e21d802500121d44005800701f100963a8800f0017000438687ed08aa00243a880eb0016008e21d8c2f021a1b1c2fc8117004634ba005c5630002012401a8133046e002c07d4009804a00243a880eb006200cc0a780070dfe04b402540338012047c0004031801200043a8811f001d00960008107001300940758009029e1d4400780070066158a012c7510012003c00081350316158c07580410266) (ReplayFast.packedGroup 4 0x246398e54801710ec0048e550d1a21f45158c411462336c0a48001027e097c056800b021a025c7488313032613d440b8ee08017052400080bb0196064c1a140078876002472a80030d1a000418a81e509ed001621d80090002150418a81e5041e1d4407087df1caa000c346874d000a04346bb80191371001621d8c2f001200042a0831503ca045c695818b041e1d4441380e10fce1fa43ef87dd02923954001868d0be61d3406580050b5e158c17f86bb137226fc62389bd015e2ad4620897d132e277414b8c391336282c44a86670dda2454424856903a6128c8094003887630bca2387510012395434a800303ca001c086825b1aee26f40f94007887630bc0018009000e042c07d8e55022e079434a9447001604cc3a880e1001a062c1dc83e3029e043c2b1823708ae04f47d389e7137228ac3908f97003e17d42fb82051169003621d8003000e013c00481e501c239540008781024a0c9c06e80870526350c10d82011b7d001e21d80091caa000c0f28695288e002c0998751022a001c07f810c800f10ec09181150012000c0f280e11caa000400380c707c6053c413800d0ee607643b6400d8002209c09180c700160c143ed87d508823aac3f8816301a2462c09b40078876189c0048e5500061a54a23800b02661d44000826501ba)) (q (ReplayFast.packedGroup 3 0x4001803f0eea06c46c04003915610ec003800904b60014086800b02663954001868d0be603843a880fd003610e489b81b308ba42644ee8a3d06e9001e21d800b000603840048e55001a001c08b400d8876002c002813300123954001868d0be6038400082d11156053c10d87511a8a016c35d80f914560ce419b8bb1103e207462085651d3608b2005c43b185e00142a088ab0ea203843f387e90fbe04cc0048e5500061a342f980010e9a1aec00d81ef022e26f4168810d001e00641f58a2b0059001e73b8ca305fd001621d800500123954001868d10fa28c400381170016009a003c9bd000e053c704800501c2) (ReplayFast.packedGroup 1 0x79115630bc21d80091caa1a5400080030eea1c2c3a88005021a096c2f88a8303e645bc4e389dd137a0bec3678f7d21aa0b7439e86b0800b)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h96 h105 h112 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2792,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z3803,Z845,Z845⟩,Z1457,(R u57 Z2083 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z989,Z3946,Z989,Z989⟩,(R u128 (R u96 Z1617 96) 128),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z510,Z3434,Z510,Z510⟩,⟨(R u71 Z1144 71),Z4052,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1754,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z650 6),Z3623,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1319 u122 122),Z4139,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1900 u69 69),Z2680⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z3841,Z882,Z882⟩,Z1487,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u65 Z399 65),(R (R Z3263 u123 123) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1027 u5 5),(R Z3972 u56 56),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1650 1),Z2360⟩,⟨⟨(R Z551 u44 44),Z3481,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u96 Z1200 96),Z4071,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1794,Z2547⟩,⟨⟨(R u7 Z688 7),Z3666,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1359,(R (R Z4162 u56 56) u60 60),Z1359,Z1359⟩,(R u70 Z1944 70),Z2696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2847,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z3884,Z916,Z916⟩,Z1517,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z442,Z3328,Z442,Z442⟩,⟨Z1057,(R Z4008 u56 56),Z1057,Z1057⟩,Z1695,(R u48 Z2389 48)⟩,⟨⟨Z575,Z3524,Z575,Z575⟩,⟨(R u121 Z1249 121),Z4089,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1830,Z2586⟩,⟨⟨(R u71 Z727 71),Z3713,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1402 96),(R u7 Z1978 7),Z2729⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u128 Z2902 128),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z949,Z3920,Z949,Z949⟩,(R Z1555 u32 32),(R Z2275 u112 112)⟩,⟨⟨Z473,Z3384,Z473,Z473⟩,⟨(R u70 Z1100 70),Z4030,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,(R Z2431 u112 112)⟩,⟨⟨Z613,Z3581,Z613,Z613⟩,⟨Z1280,(R Z4120 u60 60),Z1280,Z1280⟩,Z1858,Z2626⟩,⟨⟨(R u1 Z798 1),Z3762,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1418 96),Z2038,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2797,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z3817,Z856,Z856⟩,Z1465,Z2126⟩,⟨⟨Z368,(R (R Z3209 u122 122) u125 125),Z368,Z368⟩,⟨Z998,Z3952,Z998,Z998⟩,(R u128 (R u96 Z1622 96) 128),(R u48 Z2332 48)⟩,⟨⟨Z519,Z3443,Z519,Z519⟩,⟨(R u71 Z1152 71),Z4057,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1768,Z2511⟩,⟨⟨(R u70 Z661 70),Z3641,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1327,(R Z4150 u60 60),Z1327,Z1327⟩,(R u6 Z1909 6),Z2684⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2834,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3868,Z892,Z892⟩,Z1499,Z2181⟩,⟨⟨(R u65 Z411 65),(R u128 (R u96 Z3297 96) 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1035,Z3976,Z1035,Z1035⟩,(R u1 Z1658 1),Z2365⟩,⟨⟨Z555,Z3498,Z555,Z555⟩,⟨Z1212,Z4075,Z1212,Z1212⟩,Z1798,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 Z697 7),Z3690,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1370 u123 123),(R Z4166 u60 60),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1950 70),Z2701⟩⟩,⟨⟨⟨Z164,Z2856,Z164,Z164⟩,⟨Z926,Z3903,Z926,Z926⟩,(R u96 Z1522 96),Z2252⟩,⟨⟨Z451,Z3337,Z451,Z451⟩,⟨(R u6 Z1069 6),Z4015,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,Z2396⟩,⟨⟨Z579,Z3563,Z579,Z579⟩,⟨(R u121 Z1257 121),Z4107,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1835,(R Z2592 u122 122)⟩,⟨⟨Z735,Z3719,Z735,Z735⟩,(R u96 Z1406 96),(R u71 Z1994 71),Z2736⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u57 Z2927 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z965,Z3928,Z965,Z965⟩,(R u96 Z1564 96),(R Z2299 u61 61)⟩,⟨⟨Z480,Z3390,Z480,Z480⟩,⟨Z1110,Z4037,Z1110,Z1110⟩,Z1736,(R u48 Z2450 48)⟩,⟨⟨Z622,Z3591,Z622,Z622⟩,⟨(R Z1292 u58 58),Z4125,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1875 u5 5),Z2639⟩,⟨⟨(R u1 Z811 1),Z3776,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1425,(R Z2059 u112 112),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2803,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z3824,Z866,Z866⟩,Z1475,(R Z2142 u58 58)⟩,⟨⟨(R u1 Z377 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1002,Z3959,Z1002,Z1002⟩,(R u128 (R u96 Z1628 96) 128),Z2339⟩,⟨⟨Z525,Z3458,Z525,Z525⟩,⟨Z1158,Z4061,Z1158,Z1158⟩,Z1775,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z670 70),Z3651,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1345 u59 59),(R Z4154 u56 56),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1921 6),Z2688⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2838,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3876,Z898,Z898⟩,(R u96 Z1508 96),(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z424,(R u128 (R u96 Z3308 96) 128),Z424,Z424⟩,⟨Z1043,Z3985,Z1043,Z1043⟩,(R u65 Z1673 65),(R Z2378 u112 112)⟩,⟨⟨Z562,Z3508,Z562,Z562⟩,⟨(R u57 Z1225 57),Z4080,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1820 u44 44) u52 52),Z2568⟩,⟨⟨(R u7 Z704 7),Z3699,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1374 u123 123),(R u7 Z1965 7),Z2707⟩⟩,⟨⟨⟨Z190,(R u128 Z2887 128),Z190,Z190⟩,⟨Z933,Z3909,Z933,Z933⟩,Z1534,Z2259⟩,⟨⟨Z459,Z3353,Z459,Z459⟩,⟨(R u6 Z1076 6),Z4020,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,Z2419⟩,⟨⟨Z590,Z3569,Z590,Z590⟩,⟨Z1263,Z4111,Z1263,Z1263⟩,Z1841,Z2607⟩,⟨⟨(R u48 Z752 48),Z3733,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1410,(R u71 Z2002 71),Z2745⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z977 u52 52),(R Z3932 u56 56),(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1569 96),Z2304⟩,⟨⟨Z493,Z3415,Z493,Z493⟩,⟨(R u7 Z1122 7),Z4042,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1744,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R Z630 u69 69),Z3602,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1298,(R Z4129 u60 60),Z1298,Z1298⟩,Z1881,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z826 65),Z3783,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1439,(R u57 Z2067 57),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z3835,Z875,Z875⟩,(R Z1479 u125 125),Z2158⟩,⟨⟨(R u1 Z385 1),(R u128 Z3245 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1017,Z3968,Z1017,Z1017⟩,Z1640,(R u48 Z2343 48)⟩,⟨⟨Z529,Z3472,Z529,Z529⟩,⟨Z1193,Z4066,Z1193,Z1193⟩,Z1783,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z677 70),Z3658,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1350,(R Z4158 u56 56),Z1350,Z1350⟩,(R u70 Z1935 70),Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2843,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z3880,Z907,Z907⟩,Z1512,Z2205⟩,⟨⟨Z433,Z3319,Z433,Z433⟩,⟨(R Z1053 u69 69),Z4001,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1685 65),(R u48 Z2383 48)⟩,⟨⟨Z568,Z3515,Z568,Z568⟩,⟨(R u57 Z1232 57),Z4085,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R Z1825 u44 44) u52 52),Z2577⟩,⟨⟨(R u71 Z720 71),Z3707,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1383,(R u7 Z1973 7),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z2893 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z942,Z3916,Z942,Z942⟩,Z1549,Z2269⟩,⟨⟨Z468,Z3376,Z468,Z468⟩,⟨(R u70 Z1091 70),Z4025,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1721,Z2424⟩,⟨⟨Z607,Z3575,Z607,Z607⟩,⟨Z1272,Z4116,Z1272,Z1272⟩,Z1849,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u96 Z777 96),Z3756,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1414 96),Z2011,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z981,Z3938,Z981,Z981⟩,Z1575,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z503,Z3425,Z503,Z503⟩,⟨(R u7 Z1129 7),Z4046,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1748,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z641 6),Z3611,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1307,Z4134,Z1307,Z1307⟩,Z1889,Z2676⟩,⟨⟨(R u65 Z834 65),Z3789,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1452 u61 61),(R u57 Z2076 57),Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2793,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z3805,Z847,Z847⟩,Z1459,Z2086⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3182 u61 61) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z990,Z3948,Z990,Z990⟩,(R u96 Z1618 96),Z2329⟩,⟨⟨Z512,Z3437,Z512,Z512⟩,⟨(R u71 Z1146 71),Z4053,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1758,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z651 6),Z3632,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1320 u122 122),Z4147,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1901 u69 69),Z2681⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2824,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3854,Z884,Z884⟩,Z1488,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u65 Z402 65),(R u128 Z3291 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1028 u5 5),(R Z3973 u60 60),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1653 1),Z2361⟩,⟨⟨(R Z552 u44 44),Z3483,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1202,Z4072,Z1202,Z1202⟩,Z1795,Z2548⟩,⟨⟨(R u7 Z691 7),Z3668,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1360,(R Z4163 u56 56),Z1360,Z1360⟩,(R u70 Z1946 70),Z2697⟩⟩,⟨⟨⟨Z141,Z2850,Z141,Z141⟩,⟨Z919,Z3885,Z919,Z919⟩,(R u96 Z1518 96),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z443,Z3331,Z443,Z443⟩,⟨(R u6 Z1063 6),(R Z4009 u60 60),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1696,(R u48 Z2390 48)⟩,⟨⟨Z576,Z3545,Z576,Z576⟩,⟨(R u121 Z1251 121),Z4102,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1832,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3715,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1403,(R u71 Z1988 71),Z2730⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 Z2903 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z950,Z3925,Z950,Z950⟩,(R u96 Z1561 96),Z2276⟩,⟨⟨Z474,Z3385,Z474,Z474⟩,⟨(R u70 Z1102 70),Z4031,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1730,(R Z2432 u112 112)⟩,⟨⟨Z616,Z3582,Z616,Z616⟩,⟨Z1281,Z4121,Z1281,Z1281⟩,Z1860,Z2627⟩,⟨⟨(R u1 Z800 1),Z3763,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1419 96),Z2040,Z2761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2800,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z3818,Z858,Z858⟩,Z1466,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u1 Z370 1),Z3211,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z999,Z3956,Z999,Z999⟩,(R u128 (R u96 Z1623 96) 128),(R u48 Z2333 48)⟩,⟨⟨Z521,Z3445,Z521,Z521⟩,⟨(R u71 Z1153 71),Z4058,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1769,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z664 70),Z3642,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1328,Z4151,Z1328,Z1328⟩,(R u6 Z1912 6),Z2685⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2835,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z3873,Z894,Z894⟩,Z1500,Z2185⟩,⟨⟨(R Z417 u105 105),(R u128 (R u96 Z3299 96) 128),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1037,Z3978,Z1037,Z1037⟩,(R u1 Z1659 1),Z2372⟩,⟨⟨Z556,Z3500,Z556,Z556⟩,⟨Z1216,Z4076,Z1216,Z1216⟩,Z1799,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z700 7),Z3691,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1371 u123 123),Z4167,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1951 70),Z2703⟩⟩,⟨⟨⟨Z187,Z2857,Z187,Z187⟩,⟨Z928,Z3904,Z928,Z928⟩,(R u96 Z1523 96),Z2253⟩,⟨⟨Z453,Z3339,Z453,Z453⟩,⟨(R u6 Z1071 6),Z4016,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1704,Z2398⟩,⟨⟨Z580,Z3564,Z580,Z580⟩,⟨(R u121 Z1258 121),Z4108,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1836,(R Z2593 u122 122)⟩,⟨⟨Z739,Z3721,Z739,Z739⟩,(R u96 Z1407 96),(R u71 Z1997 71),Z2738⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z2928 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z973 u52 52),Z3929,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1565 96),(R Z2300 u61 61)⟩,⟨⟨Z481,Z3405,Z481,Z481⟩,⟨(R u7 Z1116 7),Z4038,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1741,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z625,Z3593,Z625,Z625⟩,⟨(R Z1293 u58 58),Z4126,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1876 u5 5),(R Z2641 u123 123)⟩,⟨⟨Z814,Z3778,Z814,Z814⟩,Z1428,(R Z2061 u112 112),(R Z2776 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2804,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z3825,Z868,Z868⟩,(R Z1476 u125 125),(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1003,Z3960,Z1003,Z1003⟩,(R u128 (R u96 Z1629 96) 128),(R u48 Z2340 48)⟩,⟨⟨Z526,Z3469,Z526,Z526⟩,⟨(R (R Z1187 u32 32) u56 56),Z4062,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1777,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z673 70),Z3652,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1346 u59 59),(R Z4155 u60 60),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1923 6),Z2689⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2839,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3877,Z900,Z900⟩,(R u96 Z1509 96),(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z425,(R u128 (R Z3311 u112 112) 128),Z425,Z425⟩,⟨Z1045,Z3991,Z1045,Z1045⟩,(R u65 Z1676 65),(R Z2379 u112 112)⟩,⟨⟨Z563,Z3509,Z563,Z563⟩,⟨(R u57 Z1226 57),Z4081,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1821 u44 44),Z2570⟩,⟨⟨(R u7 Z706 7),Z3701,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1375,(R u7 Z1967 7),Z2712⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2888,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z935,Z3910,Z935,Z935⟩,Z1545,Z2263⟩,⟨⟨Z460,Z3372,Z460,Z460⟩,⟨(R u6 Z1077 6),Z4021,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1715,Z2420⟩,⟨⟨Z599,Z3570,Z599,Z599⟩,⟨Z1269,Z4112,Z1269,Z1269⟩,Z1846,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z760 u32 32),Z3735,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1411,(R u71 Z2003 71),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u128 Z3095 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z978,(R Z3933 u60 60),Z978,Z978⟩,(R u96 Z1570 96),Z2306⟩,⟨⟨Z495,Z3417,Z495,Z495⟩,⟨(R u7 Z1124 7),Z4043,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1745,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z633,Z3603,Z633,Z633⟩,⟨Z1300,Z4130,Z1300,Z1300⟩,Z1883,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z828 65),Z3784,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1440,(R u57 Z2070 57),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2819,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3837,Z876,Z876⟩,(R Z1480 u125 125),Z2161⟩,⟨⟨(R u1 Z386 1),(R u128 Z3246 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1019,Z3969,Z1019,Z1019⟩,(R u1 Z1644 1),(R u48 Z2345 48)⟩,⟨⟨Z533,Z3473,Z533,Z533⟩,⟨(R u96 Z1194 96),Z4067,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1784,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z679 70),Z3661,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1351,(R Z4159 u60 60),Z1351,Z1351⟩,(R u70 Z1938 70),Z2693⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2844,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z3881,Z909,Z909⟩,Z1513,Z2214⟩,⟨⟨Z434,Z3320,Z434,Z434⟩,⟨(R Z1054 u69 69),Z4003,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1687 u105 105),(R u48 Z2385 48)⟩,⟨⟨Z569,Z3517,Z569,Z569⟩,⟨(R u57 Z1234 57),(R Z4086 u56 56),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1826,Z2579⟩,⟨⟨(R u71 Z721 71),Z3708,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1389,(R u7 Z1974 7),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z2896 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z945,Z3917,Z945,Z945⟩,Z1550,(R Z2271 u112 112)⟩,⟨⟨Z469,Z3378,Z469,Z469⟩,⟨(R u70 Z1093 70),Z4026,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1722,Z2425⟩,⟨⟨Z609,Z3577,Z609,Z609⟩,⟨Z1274,Z4117,Z1274,Z1274⟩,Z1850,(R Z2620 u59 59)⟩,⟨⟨(R Z787 u112 112),Z3758,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1415,(R u48 Z2016 48),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3158,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z983,Z3942,Z983,Z983⟩,Z1576,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z504,Z3427,Z504,Z504⟩,⟨(R u7 Z1130 7),Z4047,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1749,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z642 6),Z3613,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1312,(R Z4136 u56 56),Z1312,Z1312⟩,Z1890,Z2677⟩,⟨⟨(R u65 Z835 65),Z3791,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1453 u61 61),(R u57 Z2078 57),Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2794,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z849,Z3806,Z849,Z849⟩,Z1460,Z2117⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z993,Z3949,Z993,Z993⟩,(R u128 (R u96 Z1620 96) 128),(R u48 Z2330 48)⟩,⟨⟨Z513,Z3439,Z513,Z513⟩,⟨(R u71 Z1148 71),Z4054,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z653 6),Z3633,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1321 u122 122),Z4148,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1902 u69 69),Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2829 u56 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z3861,Z886,Z886⟩,Z1490,(R Z2169 u122 122)⟩,⟨⟨(R u65 Z405 65),(R u128 (R u96 Z3294 96) 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1032,(R Z3974 u60 60),Z1032,Z1032⟩,(R u1 Z1655 1),Z2362⟩,⟨⟨(R Z553 u44 44),Z3488,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u96 Z1204 96),(R Z4073 u56 56),(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1796,Z2560⟩,⟨⟨(R u7 Z694 7),Z3670,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1362,(R Z4164 u56 56),Z1362,Z1362⟩,(R u70 Z1947 70),Z2698⟩⟩,⟨⟨⟨Z161,Z2853,Z161,Z161⟩,⟨Z924,Z3886,Z924,Z924⟩,(R u96 Z1519 96),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z448,Z3333,Z448,Z448⟩,⟨(R u6 Z1065 6),(R Z4010 u60 60),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1698,(R u48 Z2392 48)⟩,⟨⟨Z577,Z3546,Z577,Z577⟩,⟨(R u121 Z1252 121),Z4103,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1833,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3716,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1404,(R u71 Z1991 71),Z2732⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2908,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z951,Z3926,Z951,Z951⟩,(R u96 Z1562 96),Z2283⟩,⟨⟨Z477,Z3386,Z477,Z477⟩,⟨(R u70 Z1103 70),Z4033,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,(R Z2433 u112 112)⟩,⟨⟨Z618,Z3586,Z618,Z618⟩,⟨Z1283,Z4122,Z1283,Z1283⟩,Z1869,Z2630⟩,⟨⟨(R u1 Z802 1),Z3767,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1420 96),Z2043,Z2762⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2801,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z3820,Z860,Z860⟩,Z1468,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u1 Z373 1),Z3231,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1000,Z3957,Z1000,Z1000⟩,(R u128 (R u96 Z1626 96) 128),Z2335⟩,⟨⟨Z522,Z3446,Z522,Z522⟩,⟨(R u71 Z1155 71),(R Z4059 u56 56),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z667 70),Z3644,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1330,Z4152,Z1330,Z1330⟩,(R u6 Z1915 6),Z2686⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2836,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z3874,Z895,Z895⟩,(R Z1502 u32 32),(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z421,(R u128 (R u96 Z3303 96) 128),Z421,Z421⟩,⟨Z1039,Z3979,Z1039,Z1039⟩,Z1661,Z2374⟩,⟨⟨Z557,Z3501,Z557,Z557⟩,⟨(R u57 Z1220 57),Z4078,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1800,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3696,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1372 u123 123),Z1952,Z2704⟩⟩,⟨⟨⟨Z188,Z2858,Z188,Z188⟩,⟨Z929,Z3906,Z929,Z929⟩,Z1525,Z2257⟩,⟨⟨Z454,Z3341,Z454,Z454⟩,⟨(R u6 Z1073 6),Z4017,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,Z2399⟩,⟨⟨Z584,Z3566,Z584,Z584⟩,⟨(R u121 Z1260 121),(R Z4109 u56 56),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1837,Z2594⟩,⟨⟨(R u48 Z743 48),Z3722,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u96 Z1408 96),(R u71 Z1999 71),Z2739⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z975 u52 52),Z3930,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1566 96),(R Z2301 u61 61)⟩,⟨⟨Z484,Z3412,Z484,Z484⟩,⟨(R u7 Z1118 7),Z4039,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1742,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R Z627 u69 69),Z3596,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1294 u58 58),Z4127,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1879,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3780,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1429,(R Z2062 u112 112),Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2805,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3830,Z872,Z872⟩,(R Z1477 u125 125),Z2154⟩,⟨⟨(R u1 Z382 1),(R (R Z3236 u59 59) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1004,Z3966,Z1004,Z1004⟩,(R u128 (R u96 Z1633 96) 128),(R u48 Z2341 48)⟩,⟨⟨Z527,Z3470,Z527,Z527⟩,⟨Z1190,Z4063,Z1190,Z1190⟩,Z1778,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z674 70),Z3654,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1347 u59 59),Z4156,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1924 6),Z2690⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3878,Z902,Z902⟩,(R u96 Z1510 96),Z2201⟩,⟨⟨Z427,Z3317,Z427,Z427⟩,⟨Z1048,Z3993,Z1048,Z1048⟩,(R u65 Z1679 65),(R Z2381 u112 112)⟩,⟨⟨Z564,Z3510,Z564,Z564⟩,⟨(R u57 Z1229 57),Z4083,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R Z1823 u44 44) u52 52),Z2571⟩,⟨⟨(R u71 Z714 71),Z3703,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1377,(R u7 Z1968 7),Z2713⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z2890 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z937,Z3912,Z937,Z937⟩,Z1546,Z2264⟩,⟨⟨Z463,Z3373,Z463,Z463⟩,⟨(R u70 Z1086 70),Z4022,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1716,Z2421⟩,⟨⟨(R Z601 u5 5),Z3572,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1270,Z4113,Z1270,Z1270⟩,Z1847,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u96 Z768 96),Z3737,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1412 96),(R u71 Z2004 71),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u128 Z3096 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z979,(R Z3934 u60 60),Z979,Z979⟩,Z1571,Z2311⟩,⟨⟨Z496,Z3422,Z496,Z496⟩,⟨(R u7 Z1126 7),(R Z4044 u56 56),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1746,Z2488⟩,⟨⟨(R u6 Z635 6),Z3606,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1301,Z4131,Z1301,Z1301⟩,Z1884,Z2674⟩,⟨⟨(R u65 Z830 65),Z3786,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1450 u61 61),(R u57 Z2072 57),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2820,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z3839,Z878,Z878⟩,Z1481,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z391,(R u128 Z3247 128),Z391,Z391⟩,⟨Z1022,Z3970,Z1022,Z1022⟩,(R u1 Z1647 1),Z2346⟩,⟨⟨Z538,Z3477,Z538,Z538⟩,⟨Z1196,Z4068,Z1196,Z1196⟩,Z1786,Z2537⟩,⟨⟨Z682,Z3663,Z682,Z682⟩,⟨Z1354,Z4160,Z1354,Z1354⟩,(R u70 Z1940 70),Z2694⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2845,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z3882,Z911,Z911⟩,Z1514,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z437,Z3321,Z437,Z437⟩,⟨(R Z1055 u69 69),Z4005,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1693,(R u48 Z2387 48)⟩,⟨⟨Z571,Z3519,Z571,Z571⟩,⟨(R u57 Z1235 57),(R Z4087 u60 60),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1827,Z2580⟩,⟨⟨(R u71 Z723 71),Z3710,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1400 u32 32) u60 60),(R u7 Z1976 7),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z2899 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z947,Z3918,Z947,Z947⟩,Z1552,(R Z2272 u112 112)⟩,⟨⟨Z471,Z3380,Z471,Z471⟩,⟨(R u70 Z1095 70),(R Z4028 u56 56),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1724,Z2427⟩,⟨⟨Z610,Z3578,Z610,Z610⟩,⟨Z1275,Z4118,Z1275,Z1275⟩,Z1851,Z2623⟩,⟨⟨Z792,Z3759,Z792,Z792⟩,Z1416,(R u48 Z2022 48),Z2753⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z984,Z3943,Z984,Z984⟩,Z1586,(R Z2326 u125 125)⟩,⟨⟨Z506,Z3428,Z506,Z506⟩,⟨(R u71 Z1139 71),Z4048,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1751,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z644 6),Z3620,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1317 u122 122),(R Z4137 u60 60),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1892,Z2678⟩,⟨⟨(R u65 Z837 65),Z3792,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1454 u61 61),(R u57 Z2080 57),Z2790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2796,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z3816,Z854,Z854⟩,Z1462,Z2124⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 Z3200 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z996,Z3950,Z996,Z996⟩,(R u96 Z1621 96),(R u48 Z2331 48)⟩,⟨⟨Z516,Z3441,Z516,Z516⟩,⟨(R u71 Z1150 71),Z4056,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,(R u57 Z2506 57)⟩,⟨⟨Z656,Z3635,Z656,Z656⟩,⟨Z1322,(R Z4149 u56 56),Z1322,Z1322⟩,Z1905,Z2683⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2833,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z3866,Z889,Z889⟩,Z1491,Z2170⟩,⟨⟨(R u65 Z408 65),(R u128 Z3295 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1034,Z3975,Z1034,Z1034⟩,(R u1 Z1656 1),Z2363⟩,⟨⟨Z554,Z3491,Z554,Z554⟩,⟨(R u96 Z1207 96),(R Z4074 u60 60),(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1797,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u7 Z695 7),Z3689,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1365,(R Z4165 u60 60),Z1365,Z1365⟩,(R u70 Z1949 70),Z2700⟩⟩,⟨⟨⟨Z163,Z2854,Z163,Z163⟩,⟨Z925,Z3902,Z925,Z925⟩,(R u96 Z1520 96),Z2251⟩,⟨⟨Z450,Z3335,Z450,Z450⟩,⟨(R u6 Z1067 6),Z4011,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1699,Z2394⟩,⟨⟨Z578,Z3550,Z578,Z578⟩,⟨(R u121 Z1255 121),Z4106,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1834,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3718,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1405,(R u71 Z1993 71),Z2733⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z2926 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z953,Z3927,Z953,Z953⟩,(R u96 Z1563 96),(R Z2297 u61 61)⟩,⟨⟨Z478,Z3388,Z478,Z478⟩,⟨Z1105,Z4034,Z1105,Z1105⟩,Z1733,(R u48 Z2439 48)⟩,⟨⟨Z619,Z3589,Z619,Z619⟩,⟨(R Z1291 u58 58),Z4123,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1874 u5 5),Z2633⟩,⟨⟨(R u1 Z804 1),Z3775,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1421,Z2049,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2802,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z3823,Z863,Z863⟩,Z1471,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1001,Z3958,Z1001,Z1001⟩,(R u96 Z1627 96),Z2336⟩,⟨⟨Z524,Z3456,Z524,Z524⟩,⟨(R u71 Z1156 71),(R Z4060 u60 60),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z668 70),Z3645,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1344 u59 59),Z4153,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1918 6),Z2687⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2837,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3875,Z896,Z896⟩,(R Z1505 u32 32),(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z422,(R u128 (R u96 Z3305 96) 128),Z422,Z422⟩,⟨Z1041,Z3984,Z1041,Z1041⟩,(R u65 Z1670 65),(R Z2376 u112 112)⟩,⟨⟨Z560,Z3505,Z560,Z560⟩,⟨(R u57 Z1223 57),Z4079,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1812,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z703 7),Z3697,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1373 u123 123),Z1958,Z2706⟩⟩,⟨⟨⟨Z189,Z2886,Z189,Z189⟩,⟨Z931,Z3908,Z931,Z931⟩,Z1526,Z2258⟩,⟨⟨Z457,Z3351,Z457,Z457⟩,⟨(R u6 Z1074 6),Z4018,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,Z2401⟩,⟨⟨Z586,Z3568,Z586,Z586⟩,⟨(R u121 Z1261 121),(R Z4110 u60 60),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1839,Z2606⟩,⟨⟨(R u48 Z746 48),Z3724,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1409,(R u71 Z2000 71),Z2742⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u121 Z2943 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z976 u52 52),(R Z3931 u56 56),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1567 96),(R Z2302 u61 61)⟩,⟨⟨Z490,Z3413,Z490,Z490⟩,⟨(R u7 Z1120 7),Z4041,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1743,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R Z628 u69 69),Z3598,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1295 u58 58),(R Z4128 u56 56),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1880,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z824 65),Z3782,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1434,(R Z2063 u112 112),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2806,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3833,Z873,Z873⟩,(R Z1478 u125 125),Z2156⟩,⟨⟨(R u1 Z383 1),(R (R Z3237 u59 59) u61 61),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1013,Z3967,Z1013,Z1013⟩,(R u96 Z1634 96),(R u48 Z2342 48)⟩,⟨⟨Z528,Z3471,Z528,Z528⟩,⟨(R u96 Z1191 96),Z4065,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1780,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z676 70),Z3656,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1348 u59 59),Z4157,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1925 6),Z2691⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2841,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3879,Z905,Z905⟩,(R u96 Z1511 96),Z2203⟩,⟨⟨Z431,Z3318,Z431,Z431⟩,⟨(R Z1051 u69 69),Z3995,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1682 65),Z2382⟩,⟨⟨Z566,Z3512,Z566,Z566⟩,⟨(R u57 Z1231 57),Z4084,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R Z1824 u44 44) u52 52),Z2573⟩,⟨⟨(R u71 Z717 71),Z3706,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1378,(R u7 Z1971 7),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2892,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z939,Z3915,Z939,Z939⟩,Z1547,Z2265⟩,⟨⟨Z466,Z3375,Z466,Z466⟩,⟨(R u70 Z1089 70),Z4023,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1720,Z2422⟩,⟨⟨(R Z602 u5 5),Z3574,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1271,Z4114,Z1271,Z1271⟩,Z1848,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u96 Z771 96),Z3739,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1413 96),Z2005,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z3097 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z980,Z3936,Z980,Z980⟩,Z1572,Z2317⟩,⟨⟨Z501,Z3424,Z501,Z501⟩,⟨(R u7 Z1127 7),(R Z4045 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1747,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z638 6),Z3610,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1303,Z4133,Z1303,Z1303⟩,Z1886,Z2675⟩,⟨⟨(R u65 Z832 65),Z3787,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1451 u61 61),(R u57 Z2074 57),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2821,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z3840,Z880,Z880⟩,Z1486,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u65 Z396 65),Z3257,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1025 u5 5),(R Z3971 u56 56),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1649 1),Z2348⟩,⟨⟨Z539,Z3479,Z539,Z539⟩,⟨(R u96 Z1198 96),Z4070,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1789,Z2541⟩,⟨⟨Z686,Z3665,Z686,Z686⟩,⟨Z1356,Z4161,Z1356,Z1356⟩,(R u70 Z1941 70),Z2695⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2846,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z3883,Z913,Z913⟩,Z1516,(R Z2218 u105 105)⟩,⟨⟨Z440,Z3327,Z440,Z440⟩,⟨(R Z1056 u69 69),(R Z4007 u56 56),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1694,(R u48 Z2388 48)⟩,⟨⟨Z574,Z3522,Z574,Z574⟩,⟨(R u121 Z1246 121),Z4088,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1828,Z2583⟩,⟨⟨(R u71 Z726 71),Z3712,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1401 u32 32) u60 60),(R u7 Z1977 7),Z2727⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 Z2900 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z948,Z3919,Z948,Z948⟩,Z1553,(R Z2274 u112 112)⟩,⟨⟨Z472,Z3382,Z472,Z472⟩,⟨(R u70 Z1099 70),(R Z4029 u60 60),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,(R Z2429 u112 112)⟩,⟨⟨Z612,Z3579,Z612,Z612⟩,⟨Z1277,(R Z4119 u56 56),Z1277,Z1277⟩,Z1852,Z2624⟩,⟨⟨(R u1 Z795 1),Z3760,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1417,(R Z2034 u56 56),Z2758⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z986,Z3944,Z986,Z986⟩,(R u96 Z1614 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z507,Z3433,Z507,Z507⟩,⟨(R u71 Z1142 71),Z4049,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z647 6),Z3621,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1318 u122 122),Z4138,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1895,Z2679⟩,⟨⟨Z840,Z3801,Z840,Z840⟩,Z1455,(R u57 Z2081 57),Z2791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
