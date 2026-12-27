import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3227913) (lf 155655) (lf 155655)) (node (lf 128104984289445) (lf 139652339056726) (lf 128104984289445) (lf 128104984289445)) (lf 5570601027) (lf 52232909938767)) (node (node (lf 1812127763) (lf 3162439) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 114912455614601) (lf 1062977070777794724)) (node (node (lf 119309428007061) (lf 15704342535) (lf 119309428007061) (lf 119309428007061)) (lf 855784546461073558) (lf 16040714443) (lf 1062978719843958954)) (node (node (lf 2214846489) (lf 138549740404776) (lf 2214846489) (lf 2214846489)) (lf 68723570860061) (lf 119311441764505) (lf 9372022478413690945710))) (node (node (node (lf 110512261243017) (lf 3277077) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550774955) (lf 136354877866086) (lf 12550774955) (lf 12550774955)) (lf 97926090784102505085681668) (lf 1144036915530023070)) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959873587) (lf 58829979607107) (lf 8781695141208057757862)) (node (node (lf 120409073885339) (lf 13422960712) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 1080978823225868432) (lf 139104127639781)) (node (node (lf 1017911383730471076) (lf 109963377180726) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 16980091061) (lf 423388948615217178) (lf 1851570))) (node (node (node (lf 1679533) (lf 3195173) (lf 1679533) (lf 1679533)) (lf 7315234853) (lf 56630151028807) (lf 6913024067)) (node (node (lf 30238650327059) (lf 57349) (lf 30238650327059) (lf 30238650327059)) (lf 33538930286629) (lf 6241787981) (lf 132506789388457)) (node (node (lf 12684861595) (lf 16644186232) (lf 12684861595) (lf 12684861595)) (lf 16711622809) (lf 46734747664404) (lf 9298226494919463764140)) (node (node (lf 125905692598437) (lf 126456320278586) (lf 125905692598437) (lf 125905692598437)) (lf 12819325103) (lf 8389369947) (lf 2089087))) (node (node (node (lf 1695903) (lf 3211577) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 126458200178887) (lf 55531914428452)) (node (node (lf 13745439023113) (lf 16643981317) (lf 13745439023113) (lf 13745439023113)) (lf 34638441930791) (lf 1695823) (lf 59930565173323)) (node (node (lf 6375596059) (lf 16107372568) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 52232641372183) (lf 140203907735783)) (node (node (lf 127005338443943) (lf 117661971955796) (lf 127005338443943) (lf 127005338443943)) (lf 12819341497) (lf 139103053766861) (lf 2072817)))) (node (node (node (node (lf 172037) (lf 3260685) (lf 172037) (lf 172037)) (node (lf 8560118009301034123428) (lf 16107913306) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 69825364418639)) (node (node (lf 5570256915) (lf 3342663) (lf 5570256915) (lf 5570256915)) (lf 11879702697) (lf 119310502109321) (lf 60480052543558)) (node (node (lf 7969822190145161576596) (lf 17046683655) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279136309) (lf 8781650092566125297862) (lf 59930565189709)) (node (node (lf 10805829785) (lf 109963242962996) (lf 10805829785) (lf 10805829785)) (lf 11658900734477227884572) (lf 136903762026697) (lf 16175194321))) (node (node (node (lf 237585) (lf 3277079) (lf 237585) (lf 237585)) (node (lf 15772016811) (lf 136355146301546) (lf 15772016811) (lf 15772016811)) (lf 125907840344261) (lf 6376005665)) (node (node (lf 117110136316053) (lf 3195245) (lf 117110136316053) (lf 117110136316053)) (lf 12282405043) (lf 120410416455883) (lf 132506789404901)) (node (node (lf 1286173) (lf 14362484822) (lf 1286173) (lf 1286173)) (lf 16711622839) (lf 5704933395) (lf 139104127639725)) (node (node (lf 55528894308389) (lf 125356540198966) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 122610379350171) (lf 16711884985))) (node (node (node (lf 647185) (lf 3227943) (lf 647185) (lf 647185)) (lf 12684992683) (lf 56630687883331) (lf 15772459235)) (node (node (lf 84022336846697872777953286) (lf 11274616837) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 270246767524986900) (lf 7315628109) (lf 136905372803273)) (node (node (lf 14832378013) (lf 17046839422) (lf 14832378013) (lf 14832378013)) (lf 34638710399027) (lf 119311307415701) (lf 61030076833871)) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (lf 12819292319) (lf 68725718605853) (lf 8523595838))) (node (node (node (lf 139273) (lf 3277117) (lf 139273) (lf 139273)) (lf 4228243495) (lf 44535120437257) (lf 128108474425541)) (node (node (lf 252219172996694036) (lf 1187847) (lf 252219172996694036) (lf 252219172996694036)) (lf 34638307581975) (lf 5302214727) (lf 61030076801067)) (node (node (lf 10805829787) (lf 98967321215016) (lf 10805829787) (lf 10805829787)) (lf 105015911276699) (lf 51682885550102) (lf 140203907735727)) (node (node (lf 15503646887) (lf 128657088397396) (lf 15503646887) (lf 15503646887)) (lf 12819243169) (lf 1135028616763637916) (lf 3187075)))) (node (node (node (node (lf 188423) (lf 3211535) (lf 188423) (lf 188423)) (node (lf 8560118009301034107016) (lf 126459138850916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734143692867) (lf 122610245099679)) (node (node (lf 46730922074131) (lf 3178833) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 8560262142083443769540) (lf 495452590436827174)) (node (node (lf 1269787) (lf 11275477032) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 5436448841) (lf 68726792429645)) (node (node (lf 1400997) (lf 125356405981236) (lf 1400997) (lf 1400997)) (lf 16980091067) (lf 1117012018962530504) (lf 16175145169))) (node (node (node (lf 630813) (lf 3277083) (lf 630813) (lf 630813)) (node (lf 1417261) (lf 16913399932) (lf 1417261) (lf 1417261)) (lf 125358017413317) (lf 51683221176352)) (node (node (lf 116560313385109) (lf 3162479) (lf 116560313385109) (lf 116560313385109)) (lf 1499315) (lf 119860593524939) (lf 136905372803303)) (node (node (lf 6241361947) (lf 15302008932) (lf 6241361947) (lf 6241361947)) (lf 12416622761) (lf 6107586627) (lf 139104396091597)) (node (node (lf 10773348927599370608644) (lf 136351656640566) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 69823216705591) (lf 999920078253801626) (lf 8389492828))) (node (node (node (lf 385055) (lf 3244331) (lf 385055) (lf 385055)) (lf 12684992677) (lf 98531217821735768159698950) (lf 1925347)) (node (node (lf 118208171548823) (lf 13422362629) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447573) (lf 15906480331) (lf 9150666052579048063144)) (node (node (lf 8117414157133615939732) (lf 102264782405656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064487963) (lf 120960776315028) (lf 69826438291535)) (node (node (lf 56628540203047) (lf 119860189937736) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309487) (lf 8389369933) (lf 17114587327))) (node (node (node (lf 1187977) (lf 3277119) (lf 1187977) (lf 1187977)) (lf 12819243183) (lf 40136872591368) (lf 130307766132901)) (node (node (lf 88520954929301) (lf 12214255623) (lf 88520954929301) (lf 88520954929301)) (lf 279253966913847318) (lf 7449731143) (lf 486447590205374506)) (node (node (lf 10671579287) (lf 116559507521576) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 122060287959238) (lf 140203773485263)) (node (node (lf 22542605918217) (lf 139652204838996) (lf 22542605918217) (lf 22542605918217)) (lf 12685025441) (lf 6376087631) (lf 3252619)))) (node (node (node (node (lf 40134926082057) (lf 3326223) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342104577880981547) (lf 138553766936676) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 46734412161093) (lf 140202699579551)) (node (node (lf 46731190542357) (lf 3277139) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 8560262142083443769480) (lf 128108608413863)) (node (node (lf 10404224882845128286226) (lf 12215001142) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11511025036863824265240) (lf 132505178595529) (lf 132507057873125)) (node (node (lf 1466535) (lf 136351522422836) (lf 1466535) (lf 1466535)) (lf 139100906021037) (lf 1794139) (lf 811059))) (node (node (node (lf 1417361) (lf 3277089) (lf 1417361) (lf 1417361)) (node (lf 3288703013) (lf 139654889193596) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 6913040483)) (node (node (lf 47830433718291) (lf 3342703) (lf 47830433718291) (lf 47830433718291)) (lf 31339638579221) (lf 5167996997) (lf 136904835915945)) (node (node (lf 6241361941) (lf 15704662122) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 51132995624981) (lf 9298240007368016167116)) (node (node (lf 12148121765) (lf 116560715481146) (lf 12148121765) (lf 12148121765)) (lf 69823216672799) (lf 122060489179290) (lf 68726725247036))) (node (node (node (lf 1302673) (lf 3244337) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 127008023109831) (lf 55531981545509)) (node (node (lf 117658348617879) (lf 15301640197) (lf 117658348617879) (lf 117658348617879)) (lf 828761849185206420) (lf 14832738501) (lf 9150666052578913616040)) (node (node (lf 4228128799) (lf 119856968712216) (lf 4228128799) (lf 4228128799)) (lf 270248416591036442) (lf 1761367) (lf 132507192090855)) (node (node (lf 11745435815) (lf 16107765832) (lf 11745435815) (lf 11745435815)) (lf 140200551866527) (lf 105181121517887267174711324) (lf 2089209))) (node (node (node (lf 1543675923) (lf 3195205) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 119310502125765) (lf 1062977070778040484)) (node (node (lf 119307817394327) (lf 14362001415) (lf 119307817394327) (lf 119307817394327)) (lf 855785096552530086) (lf 14966989007) (lf 131407411765419)) (node (node (lf 14966579351) (lf 126455112319016) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 999917878962077846) (lf 9372026984762366017742)) (node (node (lf 252227970163589128) (lf 128657222615126) (lf 252227970163589128) (lf 252227970163589128)) (lf 1450145) (lf 8523604055) (lf 3326211))))) (node (node (node (node (node (lf 548883) (lf 3178765) (lf 548883) (lf 548883)) (node (lf 128105521160357) (lf 125358956118106) (lf 128105521160357) (lf 128105521160357)) (lf 6644342851) (lf 69825364451415)) (node (node (lf 3422740499) (lf 3211591) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 128107668906183) (lf 1892455)) (node (node (lf 119307817394313) (lf 1966087) (lf 119307817394313) (lf 119307817394313)) (lf 1515577) (lf 14966972615) (lf 1071985919098699946)) (node (node (lf 2214830105) (lf 139649252048936) (lf 2214830105) (lf 2214830105)) (lf 68723570810925) (lf 136903762043081) (lf 16175194349))) (node (node (node (lf 92369178460297) (lf 3162391) (lf 92369178460297) (lf 92369178460297)) (node (lf 15772000427) (lf 138553901154406) (lf 15772000427) (lf 15772000427)) (lf 97926681079912863791333380) (lf 1144036915261587614)) (node (node (lf 83418980840616371454885892) (lf 3228003) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3691405331) (lf 12175256455500821782594) (lf 1044962122311188646)) (node (node (lf 120409073901723) (lf 14227767313) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297269) (lf 5839167571) (lf 130307900350669)) (node (node (lf 1351717) (lf 116560447045686) (lf 1351717) (lf 1351717)) (lf 16980091053) (lf 414381199000682522) (lf 2039929))) (node (node (node (lf 112161730035856) (lf 3227941) (lf 112161730035856) (lf 112161730035856)) (lf 7315365933) (lf 56630687899719) (lf 7181459523)) (node (node (lf 47830836371475) (lf 139269) (lf 47830836371475) (lf 47830836371475)) (lf 33538930286613) (lf 7315529805) (lf 136904835899593)) (node (node (lf 14832345243) (lf 16912449553) (lf 14832345243) (lf 14832345243)) (lf 136901614182553) (lf 50583239688212) (lf 9298240007367613317292)) (node (node (lf 125906229469349) (lf 128655343566906) (lf 125906229469349) (lf 125906229469349)) (lf 12819325087) (lf 6241869853) (lf 69826438225983))) (node (node (node (lf 1695919) (lf 3277113) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 1646665) (lf 486444291670442020)) (node (node (lf 18143619768329) (lf 16912449541) (lf 18143619768329) (lf 18143619768329)) (lf 34638441930775) (lf 5436465223) (lf 59930565173291)) (node (node (lf 4228112407) (lf 136349643374616) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 51682885648454) (lf 132507192058063)) (node (node (lf 127005875314855) (lf 119860995244116) (lf 127005875314855) (lf 127005875314855)) (lf 1564861) (lf 139103053766813) (lf 2040049)))) (node (node (node (node (lf 303109) (lf 3293453) (lf 303109) (lf 303109)) (node (lf 8560081976655523119240) (lf 136354072559706) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570650179) (lf 69825364418591)) (node (node (lf 3025491222364862709779) (lf 3162443) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030849705) (lf 128106595131529) (lf 60480052543526)) (node (node (lf 7969822186296669536392) (lf 10200743953) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772715033) (lf 1712209) (lf 59930565189677)) (node (node (lf 10805813401) (lf 116560312827956) (lf 10805813401) (lf 10805813401)) (lf 12685107381) (lf 119311307448473) (lf 16175177961))) (node (node (node (lf 368657) (lf 3162395) (lf 368657) (lf 368657)) (node (lf 129205167055019) (lf 138554169589866) (lf 129205167055019) (lf 129205167055019)) (lf 125908377215173) (lf 6241787937)) (node (node (lf 117110136348821) (lf 3244397) (lf 117110136348821) (lf 117110136348821)) (lf 12550840499) (lf 129206509478091) (lf 136904835916005)) (node (node (lf 2214830107) (lf 14630469649) (lf 2214830107) (lf 2214830107)) (lf 101717107875993) (lf 6107619411) (lf 139104396091621)) (node (node (lf 55528894341157) (lf 126456051843126) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 121510733373595) (lf 136904768684216))) (node (node (node (lf 253959) (lf 3309863) (lf 253959) (lf 253959)) (lf 15906218155) (lf 56630687948871) (lf 1876195)) (node (node (lf 84023517438318590189256710) (lf 12080021509) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 252230719546621972) (lf 14027432139) (lf 132506789159081)) (node (node (lf 12684861589) (lf 92369177608216) (lf 12684861589) (lf 12684861589)) (lf 34638710399019) (lf 121510330671253) (lf 61030076833839)) (node (node (lf 30239724216359) (lf 139650460008506) (lf 30239724216359) (lf 30239724216359)) (lf 17114325175) (lf 6241820749) (lf 69826371108926))) (node (node (node (lf 270353) (lf 3309885) (lf 270353) (lf 270353)) (lf 7449468967) (lf 43985364631620) (lf 128108474425509)) (node (node (lf 252215324504653832) (lf 10200743943) (lf 252215324504653832) (lf 252215324504653832)) (lf 279253966913945638) (lf 6375989323) (lf 495455339820105802)) (node (node (lf 10805829783) (lf 100066832859176) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 122610110881991) (lf 140203773485287)) (node (node (lf 127005875364007) (lf 16107864148) (lf 127005875364007) (lf 127005875364007)) (lf 1564849) (lf 1135028616360984732) (lf 3195139)))) (node (node (node (node (lf 319495) (lf 3244303) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 128658162139236) (lf 1400875) (lf 1400875)) (lf 55530236715075) (lf 140202699612367)) (node (node (lf 46731190509587) (lf 3211601) (lf 46731190509587) (lf 46731190509587)) (lf 16174686381) (lf 7969930299079227113608) (lf 128108608643271)) (node (node (lf 50031738724379) (lf 12080021521) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119913) (lf 12396576851988690042896) (lf 68726792429613)) (node (node (lf 1466533) (lf 126455917625396) (lf 1466533) (lf 1466533)) (lf 103916399665325) (lf 1117012018962530456) (lf 16175145137))) (node (node (node (lf 630829) (lf 3178785) (lf 630829) (lf 630829)) (node (lf 3020251173) (lf 17047617662) (lf 3020251173) (lf 3020251173)) (lf 125358554284229) (lf 6308888608)) (node (node (lf 116560313417877) (lf 3211631) (lf 116560313417877) (lf 116560313417877)) (lf 1532083) (lf 128656686547147) (lf 132506789404873)) (node (node (lf 2214830101) (lf 15435874321) (lf 2214830101) (lf 2214830101)) (lf 12416622745) (lf 6107586579) (lf 139104396091565)) (node (node (lf 11611218085) (lf 138550679928886) (lf 11611218085) (lf 11611218085)) (lf 69823216705583) (lf 122060556427418) (lf 8389492796))) (node (node (node (lf 647199) (lf 3309867) (lf 647199) (lf 647199)) (lf 15906218149) (lf 118211393167559) (lf 1876069)) (node (node (lf 118209782161559) (lf 14227767301) (lf 118209782161559) (lf 118209782161559)) (lf 103915996881045) (lf 14027432133) (lf 8855486620552901755048)) (node (node (lf 1302559) (lf 109961363914776) (lf 1302559) (lf 1302559)) (lf 34638576115755) (lf 118761551593620) (lf 69826438291503)) (node (node (lf 10846928735012546469894) (lf 125357748158536) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 105015911309471) (lf 8389369885) (lf 140203706269886))) (node (node (node (lf 1319057) (lf 3309887) (lf 1319057) (lf 1319057)) (lf 16040468655) (lf 43985364631560) (lf 128108474179749)) (node (node (lf 84122774184073) (lf 12482723847) (lf 84122774184073) (lf 84122774184073)) (lf 279253416822489110) (lf 7449862223) (lf 495454789460115498)) (node (node (lf 12819095707) (lf 117659019165736) (lf 12819095707) (lf 12819095707)) (lf 846779546229620890) (lf 999917878962077846) (lf 140203773485231)) (node (node (lf 2066251531580122365960) (lf 119861129461846) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1548465) (lf 8523604059) (lf 3260675)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3178773) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1342130966160048171) (lf 139653278580836) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 55530505183301) (lf 1144036915530088654)) (node (node (lf 46732801155093) (lf 3342675) (lf 46732801155093) (lf 46732801155093)) (lf 3691421747) (lf 8560262142083443753096) (lf 131407143297191)) (node (node (lf 10404368998033204142098) (lf 12482723857) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11511308765289750265880) (lf 132505178579145) (lf 139104396091627)) (node (node (lf 1859751) (lf 138550545711156) (lf 1859751) (lf 1859751)) (lf 139100906021021) (lf 51133398278171) (lf 679987))) (node (node (node (lf 1679505) (lf 3293473) (lf 1679505) (lf 1679505)) (lf 4094042157) (lf 47833655337027) (lf 7181475939)) (node (node (lf 30238650343447) (lf 3252619) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834789) (lf 6241755211) (lf 128108608430249)) (node (node (lf 6241624093) (lf 1966097) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 46734814781461) (lf 9298240007368016167084)) (node (node (lf 15369347237) (lf 117660227125306) (lf 15369347237) (lf 15369347237)) (lf 11732412989545260630046) (lf 1810525) (lf 16980484317))) (node (node (node (lf 1433745) (lf 3309873) (lf 1433745) (lf 1433745)) (lf 3288719403) (lf 117661570236615) (lf 59930162274341)) (node (node (lf 117659959279767) (lf 15435874309) (lf 117659959279767) (lf 117659959279767)) (lf 846776247694688404) (lf 15906480325) (lf 1925227)) (node (node (lf 6375612447) (lf 125354526933016) (lf 6375612447) (lf 6375612447)) (lf 279255615845777434) (lf 52232641470535) (lf 140203907735787)) (node (node (lf 12282306727) (lf 136352864600136) (lf 12282306727) (lf 12282306727)) (lf 140200551833775) (lf 121510733455565) (lf 2089201))) (node (node (node (lf 1812111379) (lf 3227973) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 128106595147973) (lf 8707908163813707907236)) (node (node (lf 119309428007063) (lf 14630469639) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552530070) (lf 16040730831) (lf 1071986469458690250)) (node (node (lf 14966841503) (lf 128654135607336) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 122060220711062) (lf 9372026984762366017710)) (node (node (lf 252227970163572744) (lf 16107880534) (lf 252227970163572744) (lf 252227970163572744)) (lf 855787295642878112) (lf 6376054815) (lf 3350935))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3195149) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 128104984289417) (lf 126458467762266) (lf 128104984289417) (lf 128104984289417)) (lf 5033746499) (lf 69825364451407)) (node (node (lf 5570224147) (lf 3227975) (lf 5570224147) (lf 5570224147)) (lf 1369121227842879504) (lf 128107132035269) (lf 61029808365639)) (node (node (lf 6789122479188201341064) (lf 16643981319) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813353) (lf 16040714439) (lf 1941613)) (node (node (lf 10625473221738958618640) (lf 100067638165556) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570810909) (lf 119311441666201) (lf 16175194345))) (node (node (node (lf 109961364504713) (lf 3211543) (lf 109961364504713) (lf 109961364504713)) (node (lf 129205167038635) (lf 139653412798566) (lf 129205167038635) (lf 129205167038635)) (lf 97926681115943859833552900) (lf 6376104017)) (node (node (lf 99516339658901) (lf 3309923) (lf 99516339658901) (lf 99516339658901)) (lf 3959840787) (lf 12175328513094859710530) (lf 1071984270166769830)) (node (node (lf 102265185861787) (lf 14228267092) (lf 102265185861787) (lf 102265185861787)) (lf 12416639145) (lf 6107603027) (lf 130307900350637)) (node (node (lf 29140078370853) (lf 117659958689846) (lf 29140078370853) (lf 29140078370853)) (lf 16980091037) (lf 423388398255423514) (lf 16712016089))) (node (node (node (lf 253969) (lf 3162407) (lf 253969) (lf 253969)) (lf 11879686315) (lf 47834057990211) (lf 13060772241828668530754)) (node (node (lf 47832446984211) (lf 1187845) (lf 47832446984211) (lf 47832446984211)) (lf 33538661720085) (lf 6241755205) (lf 136904835899561)) (node (node (lf 10805813397) (lf 16912621692) (lf 10805813397) (lf 10805813397)) (lf 9150418326558640242840) (lf 121510599237829) (lf 1957999)) (node (node (lf 125906229502117) (lf 16107651130) (lf 125906229502117) (lf 125906229502117)) (lf 17114325179) (lf 68725718605909) (lf 8523726942))) (node (node (node (lf 113261375897744) (lf 3309881) (lf 113261375897744) (lf 113261375897744)) (lf 4228243499) (lf 44535120453701) (lf 59380406452260)) (node (node (lf 18143619751945) (lf 17046683653) (lf 18143619751945) (lf 18143619751945)) (lf 34638307680295) (lf 6376005711) (lf 59930564976683)) (node (node (lf 6375596055) (lf 138548666662936) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 51682885648406) (lf 132507192058031)) (node (node (lf 12282355879) (lf 125358553464916) (lf 12282355879) (lf 12282355879)) (lf 12819308721) (lf 139103053717709) (lf 139654890193136)))) (node (node (node (node (lf 565253) (lf 3326221) (lf 565253) (lf 565253)) (node (lf 8560118005452542083208) (lf 138553095848026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 3615931174303144902723) (lf 122610245099727)) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (lf 16174686383) (lf 128107668971721) (lf 56631426072614)) (node (node (lf 7969822190145161576584) (lf 10201735192) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136297) (lf 5436465229) (lf 68726792478797)) (node (node (lf 725166411895472272) (lf 117659824472116) (lf 725166411895472272) (lf 725166411895472272)) (lf 12685107373) (lf 136903762026649) (lf 16175177937))) (node (node (node (lf 630801) (lf 3195163) (lf 630801) (lf 630801)) (node (lf 15772115115) (lf 139653681234026) (lf 15772115115) (lf 15772115115)) (lf 125908377247941) (lf 6308986960)) (node (node (lf 98966516727957) (lf 3309933) (lf 98966516727957) (lf 98966516727957)) (lf 1482931) (lf 129207314784459) (lf 128108608659657)) (node (node (lf 1946378261) (lf 14630920282) (lf 1946378261) (lf 1946378261)) (lf 136901614297257) (lf 5839151171) (lf 132507057823949)) (node (node (lf 10773132750418941878276) (lf 128655075131446) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 34638576148527) (lf 122610245001371) (lf 2072701))) (node (node (node (lf 385031) (lf 3162411) (lf 385031) (lf 385031)) (lf 11879686309) (lf 98530627489893313900199942) (lf 15772475619)) (node (node (lf 84023517546408279781031942) (lf 12214255621) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 270245118056103956) (lf 13758980293) (lf 136904835670185)) (node (node (lf 14832345237) (lf 98966247473176) (lf 14832345237) (lf 14832345237)) (lf 34638710399003) (lf 120960776315076) (lf 69826438324303)) (node (node (lf 56628003282983) (lf 116561655005256) (lf 56628003282983) (lf 56628003282983)) (lf 17114325167) (lf 8389369941) (lf 17114718431))) (node (node (node (lf 401425) (lf 3162431) (lf 401425) (lf 401425)) (lf 7449600047) (lf 360328107062231048) (lf 130307497681093)) (node (node (lf 252219172996694024) (lf 11274616839) (lf 252219172996694024) (lf 252219172996694024)) (lf 279253966913945622) (lf 7449731147) (lf 495455339820105770)) (node (node (lf 12819112095) (lf 102265856147496) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 122610110881943) (lf 131407411994831)) (node (node (lf 1035927981531660455) (lf 136353669906516) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1564833) (lf 1826911) (lf 3219847)))) (node (node (node (node (lf 581639) (lf 3260687) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 16107995236) (lf 58827831877675) (lf 58827831877675)) (lf 46734412128323) (lf 140202699612319)) (node (node (lf 46732801122323) (lf 3342673) (lf 46732801122323) (lf 46732801122323)) (lf 16174686377) (lf 8560226109437932765320) (lf 131407277777095)) (node (node (lf 50031738740763) (lf 12080783412) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119897) (lf 114912858317001) (lf 13429720636300764741676)) (node (node (lf 1859749) (lf 128654940913716) (lf 1859749) (lf 1859749)) (lf 103916399665309) (lf 1117012018962432152) (lf 8892402629997261095088))) (node (node (node (lf 9887797121271134814212) (lf 3211553) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009387) (lf 138555109113976) (lf 4094009387) (lf 4094009387)) (lf 125358554316997) (lf 6174670880)) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 1679437) (lf 132506789404841)) (node (node (lf 4093911069) (lf 15436226662) (lf 4093911069) (lf 4093911069)) (lf 16711622837) (lf 102157552558725185994768402) (lf 139104127590605)) (node (node (lf 12148088997) (lf 139650191573046) (lf 12148088997) (lf 12148088997)) (lf 69823216705567) (lf 999920078253801626) (lf 8389361724))) (node (node (node (lf 647215) (lf 3178801) (lf 647215) (lf 647215)) (lf 15906349229) (lf 127007486189767) (lf 59930162520133)) (node (node (lf 118209782210711) (lf 14362001413) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571364) (lf 14832771277) (lf 9150634525732254580904)) (node (node (lf 2214846491) (lf 116558433779736) (lf 2214846491) (lf 2214846491)) (lf 279256166205636650) (lf 120960574849172) (lf 13503516619794991923246)) (node (node (lf 10847144907794660253702) (lf 126457259802696) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 140200551866551) (lf 68725718556749) (lf 17114833137))) (node (node (node (lf 1450129) (lf 3350935) (lf 1450129) (lf 1450129)) (lf 11745452199) (lf 43985364615176) (lf 130307497435301)) (node (node (lf 119307280507029) (lf 13422362631) (lf 119307280507029) (lf 119307280507029)) (lf 101717107859607) (lf 14027448523) (lf 131407546245323)) (node (node (lf 14966579355) (lf 119858042454056) (lf 14966579355) (lf 14966579355)) (lf 855786745484361882) (lf 122060287959190) (lf 140203773452495)) (node (node (lf 252227970163589156) (lf 125358687682646) (lf 252227970163589156) (lf 252227970163589156)) (lf 1548449) (lf 6376087583) (lf 3293443)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3195157) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 128658296356966) (lf 102816082665643) (lf 102816082665643)) (lf 55531042054213) (lf 1004422578034032798)) (node (node (lf 46732801187861) (lf 3178845) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 1663051) (lf 1071984270166999238)) (node (node (lf 102815008792731) (lf 12483436602) (lf 102815008792731) (lf 102815008792731)) (lf 12416639157) (lf 941365585509941392) (lf 132507057873101)) (node (node (lf 1466539) (lf 139650057355316) (lf 1466539) (lf 1466539)) (lf 12685058221) (lf 423388948615282762) (lf 6577340466))) (node (node (node (lf 1417373) (lf 3326241) (lf 1417373) (lf 1417373)) (lf 7315267629) (lf 56629748359235) (lf 6778806339)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (lf 33538661834773) (lf 7315497035) (lf 136905372803301)) (node (node (lf 10805813403) (lf 1966225) (lf 10805813403) (lf 10805813403)) (lf 12416524441) (lf 50583239802948) (lf 8855504637150434525356)) (node (node (lf 15369412773) (lf 119859250413626) (lf 15369412773) (lf 15369412773)) (lf 11732696719070832476190) (lf 6241869909) (lf 16980353213))) (node (node (node (lf 1695889) (lf 3195187) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 126457663258823) (lf 59380406698052)) (node (node (lf 1253401) (lf 15704342533) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 15906611405) (lf 61030211084363)) (node (node (lf 2080595991) (lf 126454038577176) (lf 2080595991) (lf 2080595991)) (lf 105016045559987) (lf 52232641470487) (lf 132507192090831)) (node (node (lf 15503532199) (lf 138551887888456) (lf 15503532199) (lf 15503532199)) (lf 140200551833759) (lf 139103053766869) (lf 16980582641))) (node (node (node (lf 3422724115) (lf 3260741) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 110514274869385) (lf 1044961022799544484)) (node (node (lf 88520954912905) (lf 15301640199) (lf 88520954912905) (lf 88520954912905)) (lf 828762948696850582) (lf 13893198023) (lf 1071986469458690218)) (node (node (lf 8191210140627843104918) (lf 16107503656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 119311441764553) (lf 8855513644349823500462)) (node (node (lf 97318121824421) (lf 136353804124246) (lf 97318121824421) (lf 97318121824421)) (lf 4765294659) (lf 8523604047) (lf 3178761))))) (node (node (node (node (node (lf 73733) (lf 3244301) (lf 73733) (lf 73733)) (node (lf 6789194545579406164104) (lf 128657491050586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 69825364451359)) (node (node (lf 3422773267) (lf 3260743) (lf 3422773267) (lf 3422773267)) (lf 11879702701) (lf 128107668906181) (lf 61029808136231)) (node (node (lf 7969714099905612644488) (lf 16912449543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813337) (lf 16040845519) (lf 68726792478821)) (node (node (lf 10805829789) (lf 102266661453876) (lf 10805829789) (lf 10805829789)) (lf 11658617006051033448476) (lf 136903762043033) (lf 132507192074417))) (node (node (node (lf 109962438246537) (lf 3227927) (lf 109962438246537) (lf 109962438246537)) (node (lf 12550791339) (lf 16108044394) (lf 12550791339) (lf 12550791339)) (lf 117111747322053) (lf 6376103969)) (node (node (lf 117108525703317) (lf 3178861) (lf 117108525703317) (lf 117108525703317)) (lf 11289668611578937106450) (lf 12175328519692063703115) (lf 1071983720075411622)) (node (node (lf 119857371906203) (lf 14362001425) (lf 119857371906203) (lf 119857371906203)) (lf 12416639129) (lf 5704933443) (lf 139104127639757)) (node (node (lf 55528357437477) (lf 119858981978166) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 122610379350219) (lf 16712016057))) (node (node (node (lf 385041) (lf 3211559) (lf 385041) (lf 385041)) (lf 11611234469) (lf 56630151012419) (lf 15504023779)) (node (node (lf 47832447049751) (lf 10200743941) (lf 47832447049751) (lf 47832447049751)) (lf 270246767524986916) (lf 7315497029) (lf 128108474212521)) (node (node (lf 12684894365) (lf 17046683665) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 121510599237781) (lf 69826438324327)) (node (node (lf 1026919682631073957) (lf 136351925076026) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 12819292335) (lf 68725718605901) (lf 8523726910))) (node (node (node (lf 1187857) (lf 3178813) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 44535120453641) (lf 130307766132963)) (node (node (lf 31338296188937) (lf 139271) (lf 31338296188937) (lf 31338296188937)) (lf 34638307680279) (lf 7449747535) (lf 61030076801099)) (node (node (lf 6375858207) (lf 139648178307096) (lf 6375858207) (lf 6375858207)) (lf 105015911276715) (lf 47834259308566) (lf 140203907735759)) (node (node (lf 15503581351) (lf 126458065109076) (lf 15503581351) (lf 15503581351)) (lf 1564857) (lf 139103053717661) (lf 3162371)))) (node (node (node (node (lf 73735) (lf 3162383) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 139652607492186) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 140202699612375)) (node (node (lf 29138736029715) (lf 3342667) (lf 29138736029715) (lf 29138736029715)) (lf 11879686313) (lf 128107668906121) (lf 60480052314150)) (node (node (lf 7969822190145161560200) (lf 11274616849) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136281) (lf 5436465225) (lf 68726792478765)) (node (node (lf 1368229) (lf 119858847760436) (lf 1368229) (lf 1368229)) (lf 12685107357) (lf 136903761928345) (lf 16175177905))) (node (node (node (lf 368669) (lf 3244315) (lf 368669) (lf 368669)) (node (lf 1053944579064430763) (lf 16644964472) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 116561924391109) (lf 6308986912)) (node (node (lf 116558702772373) (lf 3342701) (lf 116558702772373) (lf 116558702772373)) (lf 12550856883) (lf 129207314800843) (lf 128108608659625)) (node (node (lf 4093878299) (lf 15301640209) (lf 4093878299) (lf 4093878299)) (lf 136901614297241) (lf 5839151123) (lf 132507057823917)) (node (node (lf 10773348923201055662084) (lf 16107618358) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 34638576148511) (lf 122060556427466) (lf 68726792364093))) (node (node (node (lf 647175) (lf 3195179) (lf 647175) (lf 647175)) (lf 12685025453) (lf 98531217785703672605851654) (lf 1892579)) (node (node (lf 100615985504407) (lf 12482723845) (lf 100615985504407) (lf 100615985504407)) (lf 270246767524872212) (lf 14832738507) (lf 9150666052579048063176)) (node (node (lf 14832607389) (lf 100065759117336) (lf 14832607389) (lf 14832607389)) (lf 33539064487979) (lf 990910679573102740) (lf 69826438324271)) (node (node (lf 56628540153895) (lf 117661166649416) (lf 56628540153895) (lf 56628540153895)) (lf 17114325151) (lf 6241820701) (lf 17114718399))) (node (node (node (lf 663569) (lf 3211583) (lf 663569) (lf 663569)) (lf 11879702699) (lf 360328107062231048) (lf 130307766132933)) (node (node (lf 252219172996677640) (lf 12080021511) (lf 252219172996677640) (lf 252219172996677640)) (lf 252231819058266134) (lf 6375989319) (lf 495455339819909162)) (node (node (lf 14966595743) (lf 109962437656616) (lf 14966595743) (lf 14966595743)) (lf 855787295844221082) (lf 122609976533143) (lf 131407411994799)) (node (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (lf 1548473) (lf 6376087639) (lf 3227907)))) (node (node (node (node (lf 1122313) (lf 3293455) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 136354743648356) (lf 58827831894059) (lf 58827831894059)) (lf 55531042021443) (lf 140202699579599)) (node (node (lf 29139004497941) (lf 3227987) (lf 29139004497941) (lf 29139004497941)) (lf 8855234388183685070992) (lf 8560262138234951729288) (lf 131407277777063)) (node (node (lf 50031738707987) (lf 12214255633) (lf 50031738707987) (lf 50031738707987)) (lf 66524279021593) (lf 132505178595533) (lf 13429788191944845393964)) (node (node (lf 1400999) (lf 16107601972) (lf 1400999) (lf 1400999)) (lf 139100906021045) (lf 1117012018828214424) (lf 811091))) (node (node (node (lf 1286289) (lf 3244321) (lf 1286289) (lf 1286289)) (node (lf 7315234859) (lf 139654620758136) (lf 7315234859) (lf 7315234859)) (lf 1026937276964864197) (lf 1859683)) (node (node (lf 30238247673875) (lf 3309935) (lf 30238247673875) (lf 30238247673875)) (lf 31339638579237) (lf 5436448843) (lf 136904835915977)) (node (node (lf 4093878293) (lf 15704342545) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 1744981) (lf 139104127590573)) (node (node (lf 15369314469) (lf 109963645616186) (lf 15369314469) (lf 15369314469)) (lf 69823216672815) (lf 120960977551514) (lf 68726725247036))) (node (node (node (lf 9961593105864873607174) (lf 3211569) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486564) (lf 127008023060679) (lf 59930162520101)) (node (node (lf 100066162573463) (lf 14630469637) (lf 100066162573463) (lf 100066162573463)) (lf 846777897163571348) (lf 15906513101) (lf 9150666052579047833768)) (node (node (lf 2214846487) (lf 117657945423896) (lf 2214846487) (lf 2214846487)) (lf 279256166205636634) (lf 990910679573102740) (lf 13503584176538449985582)) (node (node (lf 10847144912193109417990) (lf 128656283091016) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 140200551866543) (lf 68725718556701) (lf 2089213))) (node (node (node (lf 1712273) (lf 3178821) (lf 1712273) (lf 1712273)) (lf 12819226795) (lf 114912455614661) (lf 1062977070778040516)) (node (node (lf 88520954929289) (lf 14227767303) (lf 88520954929289) (lf 88520954929289)) (lf 105015642742935) (lf 14027448519) (lf 130307900137643)) (node (node (lf 12819095703) (lf 125355600674856) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 118761685827734) (lf 140203773452463)) (node (node (lf 252224121671548936) (lf 126458199326806) (lf 252224121671548936) (lf 252224121671548936)) (lf 1515697) (lf 6376054863) (lf 3318163)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3227925) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 16108011622) (lf 129204361732267) (lf 129204361732267)) (lf 55531042086981) (lf 1144036915530088606)) (node (node (lf 83417800140907063963435012) (lf 3342685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 58829040083011) (lf 1071984270166999206)) (node (node (lf 120407194837147) (lf 13422362641) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974313) (lf 1080978823360118928) (lf 132507057873069)) (node (node (lf 1859755) (lf 102266795671606) (lf 1859755) (lf 1859755)) (lf 12685058205) (lf 423388948615282714) (lf 1859763))) (node (node (node (lf 1679517) (lf 3178789) (lf 1679517) (lf 1679517)) (lf 4094009381) (lf 47834058006599) (lf 7181492323)) (node (node (lf 47832447000599) (lf 3219847) (lf 47832447000599) (lf 47832447000599)) (lf 29140480991253) (lf 5436448837) (lf 132506789388489)) (node (node (lf 10537361557) (lf 16643981329) (lf 10537361557) (lf 10537361557)) (lf 16711622825) (lf 50583239802900) (lf 9298240007368015970476)) (node (node (lf 99517413531813) (lf 125356808634426) (lf 99517413531813) (lf 99517413531813)) (lf 12819325111) (lf 6241869901) (lf 139104060407996))) (node (node (node (lf 1433759) (lf 3178809) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 126458200129735) (lf 59380406698020)) (node (node (lf 18143619768341) (lf 1966085) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 8707854109071898132676) (lf 61030211084331)) (node (node (lf 4228112411) (lf 128653061865496) (lf 4228112411) (lf 4228112411)) (lf 105016045559979) (lf 47834326425623) (lf 132507192090799)) (node (node (lf 100617059377319) (lf 139651399532616) (lf 100617059377319) (lf 100617059377319)) (lf 9371806279240076607646) (lf 121510733455517) (lf 2072825))) (node (node (node (lf 5570207763) (lf 3342661) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 119311039013063) (lf 1062975421309026468)) (node (node (lf 119307817394325) (lf 15435874311) (lf 119307817394325) (lf 119307817394325)) (lf 855785096552431766) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 1318945) (lf 136350717116456) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 136903762043093) (lf 9372026984762097385646)) (node (node (lf 92919941079177) (lf 138552827412566) (lf 92919941079177) (lf 92919941079177)) (lf 5033730115) (lf 8523603999) (lf 3211529))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf223ecb5915ca0c0c561846d118e02d45b28ae506062b0c23688c7016a11f446a8b670b16234458088cb06122d7446688db03c60bfc1d583cb16552c0623688c716ce162c468847d11aa02d45b488cd15ba2d745804b6995ca0b8c23e88d511be1f6c5954b67958611f446a8ae5060602d45b488cb061223345b388d116ba236c5b8c1e316df0ac417e4b6d8e8a1f1a5b3cae515862da45b388ca96d70ac417d4b69860611b446380b5118a02a408485530aa2052426c8043037e0fd416e447d96d211f44654b69816a11b446385810aee10e4006800716d211c44684b6995ca2b0c5b3c309119a0c0c23688c7016a008408682b107da0bea23ec0b508da231c2c085770aea140c5728303118a02a423e810b0212154c2a8802102de1364032845d08620fe40f08ad896cb23241868313119a232c1548ae701520f8c16b4b5f8ec61a72572cb5f15ca232c55888cd016a2b2458488ce96bf2b944658ab1119a11b419388c696b71c1433b4b558d6a1e525a9c5ef0c5d11f623688c7015202d42bb85750aa6154423d850309b2117421886af066611f2572cb5516a611b44638b5b1606234c054858b11a2237c5ae88db15ca2d7c4664ae5816a0aa417e81c903c62b925afcb5f0556233c5b187db11c92d8e1d88b1096bf0b5c1bb8b5f11ca1f5447187b30f4229d43238b6191ba1c1c46c4b5f96220ec41c588ce96bb00340038ab696b711b446388d50b022d664698af516192d565a9846d118e02d45aa8b0311a602a408483f516af0ab416b4b55801a002446a8b5511a6150c2e68b0c96ab11b446380b5015204242a8857502fe16ec2f6862e88fb11b446380b5118a02a408585530aee11f40134b5388da0ccc4634b3583920bf2571c5870f552b065a988da88db02d456088e108da02fc4668ae3062a2cd44654b5395ae236259acae707562cd25a8c0570776205445a8870969f07243474b0583861b0433c4ae388da02fc46680b515c623941e58ae71196002c004800705960a6417d8301064a07245824ae3801600245a78ae311952d3e5738b4d87562c425a5c63f168f110c3444adf8c921e82236c0b5158223842368adf119a0c54005800915c72b2416588cf05322c241df8325060223240e48ae295bf2b0447083151563002c0048b3c88db2b044708ab1119a02d44658ae705520c7417e846d062e23240f188db07c62b5c56f446d9562233405a88cb11aa2b9c1e588e50756002400387c908da03ba58fc4e5163d2ac646a8ab1161b2c344714ab1968e2ac257ac00d00122bd25a4c2ab07160b525a3c8cb0f82001c0048ac111c20c3c077817f0f5a02d400587e508da1f241d582e90762233c1c58b050c530cc414a83fa88db003400480070bda18a4313854311a615d42bd857d087211b23fdc0570ff620625a2c37d06ad2d0e3cf86fc96831d443e24b3f8bda15ea59ec29b05952cee19187aa96731cb40214b3787420b5258ec42b0ced1cc63988b1c966b2c444728b3387962b9a598c6390d112cbe31c868c96130efc5844b2d83c61a7a595cb1111c911b623688d09653191c593c4570d392c96004800701dd2c8e13d8064964317f43198b1f89ce1f1258ec73300852c6e19f87aa8d231d1c348482b917a20aa58cc6cd15b52c5e3e484f30f8d2c5630b8064905b22fc4164b13855e0e441b74b118bf21f22587c7c504da0eea586c7e111bd2c2e2b184f10f892c2615782fa960f0b4c33f4b0583ee2322581c00d00122bf2580c1e311b52bfe216804295fb148c2a04afb85520c8c17d4af98c1a12bc2dc4af78e6e010a57ac5cd0a852bce2f687c495e315fc3d54aef831e2bb61f182d495d71aac3d54ae98be61f22573c2a9063a0bea572c8c915c7002c00381f695c318442bd4adf91b2070c16a43a38746010a56ec2a9063e0bf256dc3390f552b6619881c304112b5e31c800d0016198256ac60f0af52b4e2e087b495a311043444acf8c721982566c8bb10912b2e14c879c95930a74563c00b00120b2a559c45715652b16215849a95872384560c7e311bd2afe225856309e61a2255ec4570d452aee4098ab99176221255bc44308e1180629586010896158a55ac4390d112ace2be8576956323943ed88de955b00340038aac955f0aa419182fc955b11c4271847495570a741be82c6955310743304aa78c72197a552c42d0a920b6c1cf8aa3873a010a550c57f0ae92a7e33e867909b61cbc0214a9d8cfa19e426d842e952b141454a4a9b8eee14140324a99845a1c0a54bc63b0e0e1baa54ac27f00c92a4e09081230442089c02184a900c92a4631d86f2951f13442db4a8d86c616ca545c64b0f412a2606380c514992a1e046853e950b068c33f4a8387b218643e94a81811a0b2a53fc36f02f616ca53ec3c306dd29ee05f82ec94f3107429e4a77839e0baa53ac64d0f41298600281ab14c129ce2f0804294e31bf4381825509a2010a537c81114db00d4535c7ed100929a63f3800494cf19443814a65813a298e0028a61806a1f9c45e880294bf203c45e889094bb1fec44a4a5b8e521c9c0214a59895e295e30985ae94ab0aac1c5836e94a71e7c5204a5187621f1a527c4570ae129360e88a4b800a292602b87eb117e2042523c81100ad2916195810c9487034c2bb4a4183c61a8a51fc1b505b128f60548552947704fc09280590085) (q (ReplayFast.packedGroup 6 0x43a601cc0b17e225144a485ed0b7601d4039805d00b21f243da83ab06ee18841fd85a9063a24541be8c03123930361df891c97e32fc402e80590bba1882605c0370076183c3eb85e8980f02346034c0981a62d62603c40f0aa530160d48aa697e32f2c5f84c03855e0dba600c7450f892ffe382865c95772aec02b4bfd8b061eaa5fdc09b05952fe60e7868a97ef034c193810c97e701cc0388303062a2fca5fac64d0df52fce48680d302192fc601d80370bd52fbe099862e97db148c5c64beb8c8e1e825f4c1a9059d2f9e0d48ace97cb02fc2b24be38e8a1e525f0c5230a792f7e0ca87a097bb0eac3e44bdb8a4614fa5ecc1810c652f5e0f486a697ab07a43514bd38c76197a5e8c4b30b712f1e3a38688976b17e43e24baf8a46173429f4bab92822e9e3f1893c95970a8417647e786460aa416a47b988861a323dbc07500e2078c10347a9872224723a0c7470d150b4649c863b0e8224440d489150f6e1ea43f3837705a20e844a287070cba2f1c3dc47e98b7615523f3c74112221ea40d489150fce0ccc48647e797561d0448887a906061edc29b81a9122a068c49c863b11d223145da82db05320aa456589190a5a14bc05f82ef000a2ebc0f887e701da1fa40998ba6976b2eac3a089110f5206a448a808d175e02fc5da4bcf883619725e0c52d14d12ede2f685ae975f0c0c07581f1063a2464177879b0aca17e43eacb9712911ea63db87a912822eac2ac8741122206a448a81a3175e243418b87d505aa0b7414c82a9011a246405f82ef03e203aa3eac3770e8224440d4891507421f525d7c07300e2016405482d9020a0aa406d47d5978224e23dbc9390e8224440d381a9122a1ea45d58925176618ec4928523159615640d185930faa14f429f865b011a0b6416d8baf06ee1edc4a247d58c76148c56588e9118a019c2e685cf128a00d440187e90fce2ebc3ea82d5082e0e5c002891d17630a943ce4baf82020c8416d8baf12312eae3a08911035224544948bab066624a45d587411222069c0d481a312722ec44928bb7128a2f0e3838bbd8b9a1ec25dbc1a30e8224440d481a712522eac5d88037015e1d0448881a9122a194c5de83a1007600e45db4bbd8e8224440d4891503462ef25d8c90d1252244448a857d1242006449c8bc3179215245d88bcd928a2f2e3f0893c976318ec38387b10cba13142098bb097930ab416d4bc78b76103c2aa4bc58e0a1efa5e1c37707422f064a28bbf8e0e1eca5dec2ad0f7a0b6a5dcc1cf0d192ed618e891897630c0c47488c500ce1ec42dd85d30aaa00d4046880301d61fa43f38005063a02dc48c4bab8e8224443d48941035224540d381a3127218ec47488c500ce2ed44a287070cba103c5dc890d062e2eac2be89210032106c2098bb10f621ecc01a85bb06ee200c2aa82d50fd2023415487e701d6246405b800497572ee44928bab06ee17343dc4bb98b0a16044908b9112492ed63a08911035224540d381a3127223a44628067176a24342c285811242249420e8bb3177202342a185410b9e2eee293852914c52ee61d082dc976b1d0448881a9122a068c3298bb5074200ec01c82dd0a8e2ede3df87e10e792ed606e81a9122a068c1d08baa976718ec384841f0cb92eae01b87dd815e0b723d4c9390c761ea432e8707128a1f7449e47d58c76148c5658541011a0b623d4c741122206a448a81a7034624e431d88e9118a019c01b8bab12521ea449085890b1e2494486841f082e148c3ea853f0b9e00d440187e90fce00140578acb05b20c8c48c82a30f391f5647488c500ce024404c8a628f532eac32d8741122206a448a81a70346106c209893d0f5224a45d989390c761f525d9c8e9118a019c29780050fce1fa4401803517621f744a24bb18ba61ec23eacacb05aa0ddc3ee87d4975f0e5c48e8bad85421e725d5c5830afe248420e89248e831d0449c893d0c7619743838ba18fc225123a0c74112791fae45f87ea94df0c0c5d047f794de015a3f6c37707f51f563d989448e83068c3f6893500ea01c435a820b03c6246432987d512921f8449c865b0c76194c462807700ea019c01d8039128a1d043d887b30ba61e54262823f0e8a00d437687c714a2202c13282190fee214a3eac07700ea00ec01c87610faa1d043ca4ba185de0a6c5d04ba79036028a424c0bf05dd1fb63f6893c8fe30a6c17647ed834624e431d8ba7122a06ac3ed89490e8e07bc47488c500ea01c4033868b0d12072410586cb124210f422087c50f8e09a40b380571022204c3f687f10fd6213c4468849000a074c14f83b10f3a08642998ba98de61bb425e84a2974f24e4198863b00ea01c410381c90d161d1c5d2c7db12912e8e04b82c895fb026c57e4ba1866224525cfc5ed0b652e76401803497371f5c4a44b998f2a24f25cbc7db12792e5604d853e97270c5c4884b91883a19725c7c40f092929a63f48a68971b110c2b14b8b81360b225c4c7c70f9213cc2ff8b8780ae1d5440b88a1116d222e45e888a970b133421a42f5831e0bd416c4b83864a2e060f1820e87470e941d14b7f89ae134c33b4b7d8eca2dee0f3869e96f30c9417c4b5f88b22d7a5bbc4d9085d2dd626c843496e7191c33e4b6986222d9e00c80ee88ff15d423f857a94e7178c5394b6587420b5a5acc5810aed2cae0ec820c9603063c16a4ae583b6) (ReplayFast.packedGroup 6 0x144c52f8056962b2a0c58a87d299df1b2c4f54ced8be61f12675c22d06d933a61b78cd307f5336e4f28cd513c21614010810d07f227ac365820f042207240d18cda99cf0aac1b64cdb8c721a3421c8cda99cb1b343d54cd593c233543638cc11346337c4c5829b016a33944aa830705de072467189eb052a083c1fd801702fe03b2672ccdf13161b1c2c280210f5627b4184829b05de0724107820d07f2068c540810e99c70ddc1f98ce299bf070c5a44cd59982268c4f28cd513da331c4f8863919be255418789eb19c21b2c14a8cc1134632f41fd874506ee0e2c34587c7131607241728ce3858e068c1044ce182d6035a66fc02113d60a543658cdd8422063c1074cdb892e3366207866099af183c3e94cd599922782669c169027a0632668c5f90ac5333e0bf86329987330c3444ccd9692262a665ccb113d933263668bfc998f1f6c4f54cc58a56278a661c7970acd33061578325197f076c17c4cbd924a0fec3f08377071e0e344f787b300861c1428d8794997718dc3d04cb9885219da65bc37506da05045384cb586060c244c5838b07f52ce638286fc8e771cbc59c47398e72010439d4881917a2202659c65f0cca18f42104cb18fc627aa657c1e305f132b615083b106ad32ae0f48300995300fc01e873c994f05dc0bd8aa0994b110c2b44ca3901222d441c8803117a203c3e487c504da0ee402b8b2109e20614650c0bf0ad131ce2e98c730f69327e1dc860b0f9132763278bd49937116c27b8c998a0a1e5264bc5e70bca010a64ac5f70c66138c2b14c9387de0f8c17c4c9185b20b540a580ae991f0f2406782fa991b06dc33c4c8b8a4a29e2644c29d0536267a643c57f0aa1321631c863b1439320645e880e97372e6c49e4c7d878a1f4a5cdcb9b174930ce3598c489737164c4a289310a8e019c46285bb0bf21ed43d8862d0c5e2ed4588813504861c1c3888b1f04da00d43aa8803116322f44584593926231f45d38c330a8e177449285230ab201dc03885bb0a7a3204207841d0b26248424984391736158a640c5471866177449285230b7614f420e84170a7e32045cdc5f91735320606e88e900ce158c2b2862d0c5e138c0ab8133089e221445d8837030931f62a38c330bba24942918559174e24c44748067118a16ec31c8c7d0b260374640853d082e14fc3448abf0d1a159c2b1826b151201e42fd8c8380ae032440a88b51051320621c8c330bba2e9c2a385590b7631f42c885930d062494291807700e601c43eb89490bf214f42b2840f016a125429f808d020a0cf43f086d098ff0a741634c7d9262249434185230ab201dc038805d0a7a103c20e892108c2124a63dc29b14f531de49c8c2d8e0e1ec2608c1c90d192eae03b80710872110c6164b938f3614fa2a3cbab12522f2c2a34b898afa293a2a3c54717122e5c4a48945127a00dc01d85bb0bd61ed41bb87b10e0a0c0c03b807500e60fec1d583bf0f8e24743a28c1f0f2a24541548c1105ae24d405486b5172624322a3c9450b762e5c4a487b506ee1ec43828b89006e00ec2f58547126a304448a8c1f123a31d615783bf18db0db462ac19f0f41304603a8073063a0fec1d58c6d0f8d151e2dd8b9712921ed41bb87b10e0a24f45f8807700ea01cc608891d183e2454154831d07f60b5c1d5808d0a8e02a43e38575149e24343a280b5124203ac3ca80190d6a2442608c70518660abc1df8c6f06de24c42d587071892193c49c87850df52e2648c8945182231545cb8949127a16ec3d88b8918ea24725c4c7050d0624f4474807700ea019c1d882a114a20bac3a2826b0f2a2e243548707126131d63828c6f12621c1c62489390f0a19346354c29875630a2637c64718f1315648c8b97129225145f885bb126a31bc1d583b1123a1ec43da870506ee31d44988c7718aa18dc63cc2b30f4131de3a28747127219246354c7584860ddc48c83b707720eac4748067118a18e43888c550ea21f0c02b8811117e201401a8c73826a18ba62ac07500e60fec48c868b0d12073c21c89110af60cf462a4c718c7e1d1c5fc4c6f926a2e5c4a489450b761ec43e3870518db1d143a389390ca231ae3d0819d0df931a61588a8a98cf1e8c3f24c6580b200dc0924c638c8e3112630c2af0f41317e0e48b7898bb10742a14c5b855a1e82608c037007630442f54c59867a0fea62bc3ab0f8d315602c80d6984b30941654c538ca21e82628c1a90595313e03b807100ba118424c4c4d926a1d1c49c4c4b820e2432624c07700ea1c1438387950eb224e2623c1dd0d3d311615487a097e730445f989189887064c33f4ac580ee01c45624c418c8e070c357867c987f1abc33b4c3d85d21a3a61dc81300ad30e62218566986f1aa433b4c35816a0412524c00503962922619c03700762f2c2f44c318d822442617c057102a22d441c8184985b124c4904c2b8b761ec2614c0b505d9309e38287b0984b06a44884c23816a15a2610c52b17c92fc65f8893c983f0df43da4c1d98320fea5f8c7db17e1306e3cf836e98330ddc3da4bf197e2017402c8622982f18e45dc4c0b8efe1bea601c2ab06dd2fc6605805d00b218842d48c03123225242f68bf107ce0fbc3e483b1123a3056159836e97e3302c5f88945129217b42dd807500e61f243da8c1387561fb2608c07300e20c0c184830f122a24342c08c0f8152))) (q (ReplayFast.packedGroup 6 0x268c65889ed05d227344f582950fb61f844f889ef15260c0c19e833112aa262c4018d170536343c0f7892311a623dc40787c70f8a0edc2fe8057102222fc40288411a32347c3da8383006a130c263863508ea03940d782ca901f0a6c68789eb10f2203c2fe84e709e218b423987af01ca0b22407c29b1a221d143828d1713d6248c46988f700ae204440b88bf1142201445b8d191a3e27943da86c107061e5401a850b098e1c34316846b0eaa1f0c34382ea9007343c49188d311ee344c40188bd101e30743e387c5076e17f402b4c1d91a6248c6898803117a203c3d8829b1a1e23dc3a288791a2218ac02b875109e21d344f3847313d21ad432680e319aa1a7a549ccc1134632c44f689eb0fc227bc17489cd0fb627c414a892311a623dc54989e1176a17e46398ca31a3a262c14d830910f2344c0bf8d1f183934764f587db13e233044d187e113de0ba44e68a9313c22c441db892311ee17e46398ca3176a343c469838b0c52337c0bf89e5164218cc68c80570a221ecc40b8035114208fc45b8aa70cbe18ec3aa4a939982268c65889ed13d61f6c4f887e113de343c14a892311a623dc68e87c70f8a0edc2fe8057102222fc4028a9313160a6c1848d171a26347c3da8383006a0ddc26183fb1a4305fc31a4d1f8ba21ebc01a8ce984820b1a549c295124a0e2c155862919be33a452a836d13ca09e40b48a930e0e01943ae89e89a3b33044d18cb113da27ac3ed89f10fc227bc17489cd1a1e0a5449188d311ee1d14674898b05360c246888d1710f205fc1fd83770f661ed416482c70ba218ac12080351006202445e88b5101e20e402b818509e2039423948799a2e0a6c1848d110e8a343c0f7892311a623dc59080571022203c45f88bd100a21e43fe8d130e0a34644f286c10f2a142c31986350f8617443d78d1b05da0b24070801a9a3711cc23a83fd0849346638887130069345e2e98d15870a1ed2689c7b30f620e141c185d100693446136826b05d5343e1dc8d0d8bfe1f22674c295071618a466f89e515261c1438389e9045a2d0a549c2ab071624943d885bb0b82278c6748a5506da062454985af0c1a089c0324d0b8c9a1a9a684c097070a0b22683c139059134160c8836c901700d4450880a9a03180c295856299df1e5c32e4c1b8b82278a594c29b017e0c1c1774af385561e82535c5d10f61206636287aa9027101c34447eb8c7227921fcc7eb00090ba666089a307f20cc44c5829b067a2554181881313ca1b1c40c83f9067a255466089a30662262c1fb83ef0606204c4f286c713c229ac14d846303de248c46988f715e6279c66389f10f8a1f1c2ff85fd076e015c594880f05d222f43fe801f01d6023c52686410d122cfe203879c96530bbc34780b508722cfc3e24579816a10e42bc4af38d8e115c32386a3039207845794a6b8e8a331c4f889eb14d62ca44f34a6b8e8a24943a389e90c921c6437e82250f2a08ac28d85190086019408e8c1490270fe41818cc113460cc44c5829b067a25546778813103302fc17782ed1032331c5da89f0910b00d453588569033072405f8745198e27c43e1856908721a1c40c481399de0fe41818cc113460cc44c583ef07ee0a6c19e8463124623dc4f089eb0fb61f844f889ef1a021f1c3e28ced076e0ee42f685fd13c6015c40988bb110a340c4f384570af602d417780d70392048c60d86a29a0718e4344879d080e1132680c4631246234c3a28d0313ce115c34e86370c9a1e744f487071a01340e3a284631246234c47b89250c721d443a987470f3a27a468087050e221c4c3ca851b0a322d0c115822500ca010c0a981290fed2d0e5a1836c9a031ecc3d8865d070a0e0c2e8840119ff00d4210880710f722ec43d4cfd84be09741754cfb86ee33e604682c899e722fc43c46a18e8a1f0c3504cf1887215a2671c13f01651a862b484390d4119ee010810487f319ec1fc4cdb8332065c1b64cb588721a7252ec5c10f61206635289e687f333044d183f919de20641bb838b07ea262c14d8cb113da32d41638ce30346072410882ef004202fc4aa48199982268c1fc8463124623dc1fd817f198e27c44f587e113de2ed42fc8b21193e2c4413686330c5e015c2e8881914ba144a65ec24706d92c563b587d287f333044d189e107f2279c22b86bb197a191c66f8bfd0d461a744c589ed039207843a2829b06122bce49282ef016a15ec58a8af313e132f633d8cbc962b1f3458a4cd583920bba65ec9e513c20fe44f386bb08ae249466389f119aa336c67889ef13d633cc1bb83f5177e32f43ac89e899e71aec22b83fb19d21e7c3518b5f0af607840b7806499e324941c88ce90f3e1a742bd8ce18e8a2bca66dc92513c20fe44f38cd519821aec66d89ef13d6338465e83fb0eb20ddc5df89e899b70e4467083fa99ab1aec22b85850042083c24c81e10aee15c406884f900c90fe64f08cd519b60fe433dc29513d50fe63638cdf131633044d1829b17fa27b418483f9124a27ac6788377071e0fd41c68ce3058e1cec65e80430392068c3a284290d1618dc33d43f98b0a0084085810d011a0fe416581a30421336e66d89e519de331c4f889eb052a33ca67bc5f319eb1d1c3e24cf393d61f844f7892519e20ddc1c783f5071a1ed45df8043197a16ec2e089e90e8a278c57984ad0b5d33c61598ce894bf) (q (ReplayFast.packedGroup 6 0x6423a4dfd928a1d1c5188a230e7637ee3238df98d5219e26ebc1a90c7230143a98dd69b4f18ec3a78da69bef06a463f4df58e0a103c3324df38352199244fc8e3128618bc31984c1006a227c2ec4df189fe34a26f7c641149537b61fc8a4707661d3c3e34deb8eb21a726f4c5cf0b9629b26f3c3131b6f0a746db4de5859614ee3cb853b0cc1378e0d28bba9bc316f42928b949bbf149c2948a689bbb172c6de4ddb8a661fba6ecc1a90c7230145a08dd78cc2291c2638a6c980f0b2c0468551180e16ec3cb859e9bab1c5c01a88ae9ba724cc47f87f69ba306a4603c661180e0b2a6e7c5811b9b034c2ba4dcb8c863726298879c9b8f061431a4dc5839a292a6e1c181101e21da6e0c5810a9936fe2df8dbd8a2218b26ddcb8915662c9c28381790c412dfe5bf851c9b73034c17d4db786f206941634db583ae07e26d9c5330a6204545254db18b7a14fa6d7c3b105d936b631f879c9b57141422d46e797ca26ba322c31315921f241d983b50f8a1e5c2b185651b360054204868509e230ec37386449b53191c33b4d9d89ee1472373c7ef0dce36726d3c65f148e1c245364da5876a0ecc3fb4da38f3e0bea6d0c0a10fe62082442c8850509045e08b8a629b3f058c6cd801507661f142788809101e208441c8da10b3e18bc0898d9e9b430a742e185bf173a0de41668c7f00f20c440504d9f869a06141888c7e9b3b02042d24abb802a0ecc3e284f11576113a6cdc06f00d618ca496c92d00c93666211800510fd365e14e879c9b0f361c08c412b82ae020409581189b2b209c61d4d93830a1fe441c44e9802a13a42278005111136462e58d8f883e14f26c6c6390f39362e4c785ef1319362641981849b0f20b45234d858c5e2c842e587f69b07360c18683131309360e4b4830912d535fe6bf8d818be617e44f94d7f940217bc5074d7d85420baa6bdc5c1141535e627c8503093132de1168cb69aef02ac1cf82d69aeb35d44b58317129d35d6187830d129535ce4d68707135135c618b801903f505be0b7818c9adf1cec021842d0cfd35b613c827d034135ae0f386a69ad326c44e38d4f146d359e1168c1d0df9359660e86fa9ac7140c23047418c7e1d026b0c5c1140d35666ac8d5f945a1c1c50d4d5d9a9e26ba6adc175024935665168d531435355e6428d558e0e19726a9c63b0cb9354651387071429353e1d887c89a9b286c4c18a25182e26d26a5c61b0a0e188402f81790efe1a542bb461f8ca2316a30dc61f00c2186a6a4c7850f161bea6a3c17901b1351621384929a870ab43d0819505a9009e03880269a8304942db4d3f935222ec4c24d3d92b202fc4d34d3b833a12c43814d3997e217a42a64bf18aa605342a648b597e2176c45a4d378d3e1a9c24186d89a6b00fc0924d338f3a1a34698c55f05dd34be37d88990e8534b60cb82f896271e842a88299011a0b241588984917f1bf445ec1910cfd22ee0d48aaa916b169c2ef8899008522a625685a708621532452c58911471adc3d548a18b12226e36187aa91331bec1258702912f069c5534875877e2c4a00ec0690039006e034801a803f01a400f401d801e007200dc00f0035007e007801e806b21d401a400590ea001241ec8751079015e45080568feb22843fa483b914220ea404c8b510111fe645a87f88fe722d43f94887916a221a43ec8b510f9191645d8644901b22ec40647ef91761fba421c8bb1085209e45d8826903f22ec40f480191762002153c8bf054d223645f88a890db22fc446484f917e213a420c8bf1081207645f881c90bb22f4436484d917a2132422c8bd1089208e45e88228c8b228c3224817914a191229ac8990a69205644d8534901b225c29a42a790ba0a9a02bc81700ad202640a8056806b203401a4807900e00d23fcc809006900163fc80048feb1fd400247f38fe600123f7c7ef00092a663288a98951300445444a4d8026293217ac2b105e91a4631f869099570ac46554c8f864e323a5bec64f16f92ac61848ab081970044065428580da0a120c2c06b0309028600480a08147002405141b1801606c20d6c00b035906be00581ae819b004406640c9802203220eac01303a9074e00981d283af004c0eb444d802a1132228c01508a1113e00a844e884700342114421801a1082212c00d08490076003801c8037001c00d451380de144a00fc007003d027e004809e9a570cd45a44cdf8662337a290c0770a41147603b851c8a3f01dc28f429780ea0a5a0c6c0730319334e0398cd29a5313342594d27855e32ba692c02102193336257870094cf116435342e985d20f144f883ab14ce279466687c694cf0ba41e289f113d6299c35a892507820f0c03283ab0c8e3492666c2e9078a27c44f587e113de299c35a892507860f9c1e0806507563334692cb5f16222782666c2e9078a27c41df89a31246234c47b86370c9a27a43a787070cbe343c0d188051999348e257864d0eda1bea533c2e913ce0f144f8892507820f0c03283ab0f8e2c443e487450e8e27842f989e913c612bc57c836b14cd347e25785089a3b0edc3e34d198042043a689c88b0945335637b85b69023070433c48059a2e1d3402b8811117e2014689870f0e1a00d2660c4290d01328e0ba836e9903023c0744c1d8e3a1c7c0214a93844a0db243cc1390f69203e64080569007119c2b442e99982) (ReplayFast.packedGroup 6 0x99c1aa4e939246234c2cc89ed06263a4614e837d183e345c1ab87c90ba217fc7304dbd8ba236f2747c96b12963a241be8c1f0f6617443e287051a2e25ac4a58e8911da2324488890f0e8a20144bd8e6512e6396c53682310e2625f44bb86490df61bf42568191008619e40c580a70d521afc4bc802712de30d661a8ca49d1b13c4745c5690ac602140644e898bda17e46e78972990323b4464890f07660ed414e837d1d12307c68b87b318fe0b242e88241011e32043fc8b9d0f8a20c442688050236086c1ac4e8991da2324487837d183e345c3d98c7f0ba2090473c4e8780f214bc2b24e7994da39e45234e858e8e2882741c08d0aa13a0641a8a47030a39fe28786329cfb0ec44d889631cf624fc482894111c20ecc1da83ab053a0df46398e5b183e1ecc3e285bb0ba21c143a2880514da28a411b871306b2285c08886490b6616dc37e84ff032e08a417f80cf00c939ee2f685f91b9e27f273cc5fd1c362c7c2e88d930c6539de371821a9c7f0024003846d01d532061d983b1076a0a742fe85f90c4e20245238b25106220a4536823706b2046c71f8c809cbf307c2dd8e5f1ceb0a741be89231bee24bc034806f059202342aa840f085639ce23a891e9cbf0a745638e5f183e17441be87b31a2e0ecc1da8599053a39cc008800f1b6e3984076880b06b2189c42987c50dbe086a739c5991cc7307c2e88d1707660ed414e837d1b6e3984536880b06b2291c42985fd043620143e24e5f983e174468b8e631cbe23ac4638e6987660ed47344e63853a17e47388ac71cc539c600a80110ad1398e60f85d11a2e398a737c42b0a9939b66db8a629cc717e41d983b51cc539ae29780810ac9397e60f85d11a2e0ecc1da8e5f11aa23e4734cdb714da291c2fe8e5a9cbf0ec41d58e691cbe399c4784e69919a399e1938e6581a62daa730c29d1b6e0b243fc807b1062046a72fcc1f0b760ec414e837d1cc20ed41d98d17183e174472f8e639cb636dc5364e619346160467c85509cb720d472d8a469cbf0ecc1da85ed0bfa373c52389ed1bce29b272ec5fd1cb72c7c0c286329cb305643174e578dd2086a585c6091615395627885629ca718245a04e518b9a307a70dc5fd1c3510564078415148d024e4078a471bd2390429f853d083e105c5ce809307f1393e20e84709c9b1acc5934e4b9c8214f2565c5850aea02d40698acb130939264078a471bd23924720853e9c9302640488415973a10541fc4e4790da291a722c63d07f1390e2fc849e9c83149c29483f89c7f02040664e3d8c9219e2712cdb708de38a471283b507661f0c6c24e3b8a46280271cc0d31c3b161422b85769b0b38740c28d849c6f0a746db846f158e1f1c3e485ff0bfa38bc7114e3580d201b40fd4e33822216ca718c41d0a7a1e5c5544e2f84c209ac0fa4e2d84ce1fda40bc79d0a82100c40b4e298f9217f42ff87c708de002c14e8e29034a06a4005829d0b9637a46f1880b148e1e743a7875304ce205c2018355058a1502714ce211c52149c29e8e2b88061e72714c7f30fde20c461d811b04ce0d6a713c80f148e2e746f4841f0a85389623787c50f8e17fc2fe83b31c47203c61d8a47173a37a420a87ef1c4314a404a853e882b149c20a853c9b2b0bb46888d950195387e29e8637081e19fa70ec833106a203c6f48e1b963e18b270cc4650c65385e1a08329129d340e32882230df9127e291856488df0a741bd809d059107c63a28d71003209840fb8a47039229b4353841b0a2210e423740e193de260451a8d030bf217f42ff85ed0626379c14e849f0f8603841bd82c9025a0d5a070c74513fe260451a831311c6250c48389ef03e20b2c70689b305da0bac68880790392073c5238a23103a29b43238b890d4e02844ee843901c23862706ce0d1c2d384638c8a309c1b27fc70689ee83e31d144c08a350626238c4a189071c2226cc1758d110392073c0f88a47144629b43238b890d4e277421c8e198a2211ca708c9811c2e38366e7896505be250c48387470e9e288c40780571712215442589dd050a075c6f6c01903f1127e4ff8981146a27bc1898de70b32238c4a18907053a1f1c52883b31366291c40780571b9e215442589651bda0b2404780971c1a0fe4536849f0c861e7437584070992130c34482850c6a075c07281f89bdb27fc52889b313de373c4b28943120e1f1c1d98a470756260451a8de70626238c14e837b069a0d2c5368e110596023c70b8e0f0c8637b2708ca5113660a741628e111c2f28ac70ac6491c270ac43d04e1194a226cc4718943120e383c3cb86430c7e37b4511808b016a32aa707c6ed097a1bca681c5f90bfa17fc2f68981146a0c4c6f388e31286241c14e8a19035237dc1bd8d031b4e375c5158a230c9a1e8415889b31a222e1a681c9ff1286241c3e38a51076626cc40787fb10aa22246e7828512ca35c44ee8d031712288a706c82d109e086c1ac807b023537f64f788e31286241c2cc874d1bfa291c40785df14da20cc70485549c171d144c0894503460b2c0468e0b145619240c887030dfa12b439286750086177c2aa4e0b8e8a250c48387470e9a28c4511880f0d52191c42a869f050a07240fa4df98c8e1c646fc4e0993de103c21589dd0a22227c23a80190309381e3a287471462288c702c6470d52380e0f4869e9c031924392867e9bff)))) (q (q (ReplayFast.packedGroup 6 0x3bc07685d9011e227441180cc9dbf17e4762857d0bda17742d983b30bfa3af400c8ed71db329b442b8eb9050a004c0fc4ed781ba00642888475081e3b362aa8ead827e02b2399c1cf1af91ba62ee854d0aa216cc2d7808d027e049426682c900c201641bb84b314b61efa228c5f90bfa17fc2f6804d053a11444838943130225944ff83131b9e26cc1d88a511a22365417682eb00ae021404081cf116e1e741ad86e90ea9114639985f307da16ec2fc85ed053a0d1c2d985af02223ab418984511216249c6e78581122e15342a88cad099a023451d837705961efc0d48737125d3ab62f685b3022216bc2fc8347122225cc4a58dcf0b0225ac2a68551195a13340538377024a1efc0308a5b096511462fc85ed053a0c4c77383131b0a2b246f385ed0b7616cc08886250bf217f42ff829d1dae1f1c1ad8267148e30ec5368ab9098a1f847668edf1afa365423581cf000611426c2c29d1b091cce2f98d690bf217b414e8733130225944ff83131b9e16044d983b11d591cce76985ed0bba16cc2d781110bf217b476c891112e6252c6e7858112d615442a68cad014e13341bb80430f7e1ccc4be4ed98bf217b414e83131db23b9e008801311d623e41778dcf11e13b661898ac91bce17e42fe85ff0bda0a7476c87c706ae0d6c1bd8267148e20245368839030a18d428887e11dbd3b960d48da69dbf3b344fd89d91afa2e240e78a1e9db317e476bc5ed1d9f0ec43f08ecd9d86378e4d78dcf13f5205e3568b26809b01346f18edd1dae3b446f08ee51416173c2e588169bc717cc6b4ca0d07db1f84504404d9ad2013476e83ed1bc63b426f4c7210f7d378e2e785cb1d96205e04d83110f920ecc1da87c5053a379c56482cb1b3606a476f880b009e2d043a68de3102d0fb61f68ed09b0b0dec68343ed8b9e3b2c3e483b3076a0c4c6f38ac91b363612026c5bb053a17b42ff85fd009a243c46488ed12fe25c42d9811107da252c18a809b05920de46f48eb91d990fb647688c9121e17f42ff83ed1d9b1f1c6dbc35b06ae08d41338de9148d0fb61d88ed912d501361f68ed10622189c04d804d00d203ba026c59900990fb676886250bf217b42cc829d07da36dc034893f122e242c493831307620bb46be80b5039e24cc70e8e290af5389621c84729b6f3b2c2fe829d0626379c5648de91c4a0ec44788eb887db18942fc85ed0b760fb46db80691216249c06985750af61614714c43908e6247a1f6c96313fa034c2d785b30aea15ec671858509fa009c22e80d3064e04141f68ed49b6f17e42fe85990626379c5648de91d9e0eac75c88eb1cce23e26b4c3471b6e38a46a78d6912d6268c48b8ee71d9938a614e85ff0bfa17e4714890f119223b44bf897112d6360c1d88a511c4236546888b951c82291a714ce291da23b4c2cc8ecb053a3bac712ce250022004c17988f09c4b0c4c5648e249dd70ec4774c9b31dc71f844d74db79b6e3b8c76e8ee79da23b963e483b3076a3b2c7698e1b1dbd3b8e7148edc9dc31c8433f4e299c523b425d1c29d06f62e8a714c5991da601367708ecb01360c442fe85ff053a3b7c0268e2905953b861d985fd0bfe3b2c76fc09b0622379c5648e490022003c0754db79b6e3b764c08edb8fc225f276cc5f912e617b4069857b08720eac3e183271daa0bfc5a789789b6f36dc76bced11b363b347654ed581a632aa766c7c907660ed41898de71d9a2b246c2cec11b0936de6db8ed193de1f844f54db79b6e3b4c7684db79b6e3b4e037806b0c693b462cc8ecb1d9f0c4c5648e251d83241c71bc7e1120538961898e251c6d36de6db85f91d9a258c76089fc9d9b0c4c2374ec18756399a6dbcec11b6e0c4c765ca351d931f845174ec18bf23b04763c9ff1d8b1f844fd4ec19d82003400485429d833b041938ec29d830eac7608e6511d53b061d985fd0bfe17b475c880f14da20cc0c286350a223b04761c9650fc22582760c0d30aea161475fc9dd1d7b1f844ec4ebb86fe1ecc11b83549d730ed41d98a469d6f2c7c27884729d6b1c4c44b4daf854236ba759c3c71d493ac63e483b3076a1ed43d8862d1c360dfc26187f696270c5c48988ef11960ec41d98a4714da0dfc3d987130e1e08f41208991132a35c432489890afa2c4a757c58b1cdd30d661a89929d5b0bb4755c0b50ae93aa61bf87b49d4f132c28e4ea5922a01926e3ce1b101e39e441984c31b8d306e2e68c1a9af735ec60f4ea38c8e2c726c4cd9b1c3618bc40781331b113a861938db89d3f24ac47d88d71cc53a76252888f006a239c0024e9b9ca2278c730c5c1183d05760ae80810235055660f837d053a0b240468db713e237dc50d8d17128e23942dd85d10aaa201c215881f06ae277c730807b02ba0554050801901d93a66287843f08e53a560b1815901d939b60b385f7148d2cfe1be8c1f1a2e1ecc2dd85d106fa27c46fb8a1b053a251c48488e51b6e0b24403880b011a207c4298555081e10ac4ef8e95014239b400c847108122cfa74ac07b00fe0d643ce82651ced3a266c183151d12252a716c29d18fe0d543e382411c5939ee4d88e7b12c539d668b829d1d2a004417688f0964b2c942cc8c1f0b7639d474888e11d2f2ac44664b258b32307c2dd8e750f92307c2f685f90c4e3a4459288d51b9e231a74ac5fd0bfe307c2e88db714da291c3e3829d06fa) (q (ReplayFast.packedGroup 6 0x3742fc85ed13f6301c2dd8c1e9b4f01344118da70fc6379e7308a089b4f01344118da70fc6240c6a78e170fc6353c4d789610f920ecc1da8de71bee27626fec7970cc137de49d88df06fa31cc7408dbd0f6629b43898c691429379e2c6893b11be1f241d983b51146226c50f8a151682203c6ecc37d183e345c3d985d10e262e726d3c04d0fc6240c02688230fc616643e4831111be24ec7314d7b8682228a69cc5230ac5228e2c788a2949f160c5274ab5885619dc24b86371569321e6ad85b699032b3c50c482390460132603cc871d5a16ca592c4fd0965227e3f18a3090471f8c374c7df146112de25b85ae809b0134374889f0dd201344118d7a95771c6433b48238dd201344bf8823060a0c441818e7b1cfa1f22411c823113f39444f6482392fe208c6bd489d87f23ae2374c04d0dd20c4c44e8e5112e122763748313009a227c1898e89062a0c2418187c907660ed41d58e8e8dd30134374889d113f39844ba489d91da2324487859919021f2458b85ff1a2e0df460f87b30ba238b2374c04d1ca21ba444e8e611d26278a44ece9b1ca2397a374c04d0dd217cc4118e9f11ae24ac74848238a6e397c59246e98a6e1f2472f8e611d3d191633f861b83221c022ecc6a90c8e1cac33c41f18b8607c2228ca290c76285a1a6c2b118a507c6089859e81c3167c25d85a4809b3b2c0708d4f009a14dc22889071286238c4c089b303e2259419385d91b9e27fc72d834c8bb325946a789b313021f241d58abb12ca353c4d987c9075614dc2cc834d1cca27fa1a6c3131286241c3e483b3076a1f146a78de70bb2227c0c2883310463a3440741f188a2260418987e511c6250c48380e1009a379c5d1834d0c36283432286e903e227fa322c7c50f9200646df889c8c3726041898ba31bce353c4d987c907660ed414e861b13020c4c4718943120e1f1429b864514462d046ec8e0d143119164c0831311c6250c48385371b4e28ac7038e691432382c6fe461b93020c4c5d185371bce16646a789b311c6250c48387c907660ed43e2829d1c120c4c5d188e31286241c3a283b5053a369c515874d1cd23ae450c86a90c8e1a7421c86450ad10d36228898101c21f940268e050c3607c650683131746379c4718943120e1f241d983b503e2288c5a08dd91d72286453684b51b7e27742be842b1a7107c61898ba31bce238c4a189070f8a1d143e483b503e228ac3a68e691d7228645368647102e36fc4ee41f186262e8c6f388e31286241c3e287450f920ed414e864d1d7a28640d48df7069a301c2be89dd00323adc0f84ebd8c9a1c6435488170cee1a744ee840f087239c600c84709c0b1664228898106262e8c6f380e11a9e26cc3f288e31286241c3e483b3076a1f140268537053a3814704ca2316821d1c6ec8eb9101228ac50c8a6d10721c643248e091c1619fa702c8e31286241c3a28da7145639a47028a189cd31d347724e07811a0b2c0d48e07143111462288eda9577399430d44b782ea16da228c04d01c2114425b8aba9cb70c4c3e483b3076a176473485bf0c5e386c6174abb8f9238dc18983b3076a353c56485d91b3639a455d8809107206146d9c633098218ba55dcee31cb61f1225bc3130f920ecc6f38ac91746366c71b8abb07da39c475c8a6d0b7e18b425b859d1b661682738c61b0f8a13845a0862102f2362475e8ab30fc2287a6c4c0191d6d2aee6a787c91dc6366c1898ba31592379c1d983b50f8a2aec72d8eb914da362475e85111bfe13143164d898bba15f47378d889cb72d043a687e1144e287c6d3c64d1c25367e0f586a69577177418987c90f8a0a747628abb09e21d34590856901be0b24165837703521f845138de914292aee76285dd1b360c4c5d18ac91bce037475c8a6d15763af42ca85110a9a103c6ff4abb9d7217741898ba31592379c06e83b3076a0a746c4842b0aaa023475682c90b6e0ddc1a5849d0f7e37a432287050fc2159451387970de1191605c83f90a5a1e74204856288a30c4c07087c9009a14dc14e845115763b3c1f6852b0f3a191456485630aca06a46cf4abb86261f241d987c51bce2b245d18d9b07da2aec75e80191d6e36fc76c4abb9a9e3b8c6cd83131746379c23186e91d8a2e2415887e1157536160f282f895770c4c56487c907660ed44818a1f1bb22a2c50a46e99b361f241da87c5053a14ac3ce85630c8a18f43428aba88a30c4c14e83470bba16bc2d984510dd238dc3e480dd1d5a15542668d9b06262e8c5648de707660ed43e2829d1b0a1654762842b1b1213842788b21096615a406f82c905960ddc0d487bf0e3628526c4c057116e1f8450a81a91bae369c3aa4d858afa3af400c8ed7113b3adc6d244519b360c4c3e483b3076a1f1414e83471d9e3b0c7388de715921ba42c58ebd0bb239a472d84510a2220cc316880f098a13c423545d98f920ecc1da829d06f636146c482c888a329b40c285110c6503860708eca84cf15f42ba40e18be6013429b826701c22832133cedb08a217cc0268de70bb21f1c1f6831517462b242f6829d068e177437485b302220d6c1ab826700d601a407782c51c69099e2f685dd0b6617e476282670afa3af471b85fd0bfe291c76b8a6c8bb3379c18a8ba30bf217fc2f98537076217641f6831517462b242f6829d068e3b7c37445d9862a01ac01680691da6) (ReplayFast.packedGroup 6 0x15927b6c7f910d20e1a7b5c6150b5d3da61e28f6787220db27b2c3a105b53d8e1c5836c9a1b0ed468644c1897e13045f04f61827604dc5ed4f5f8b0a15d27aec1e105120a027adc37d0f653cc679885b29eb3077c1e382fe9eaf1bdc1b84f55948e3d4e1db8d110f8d3d4611586fc9e9f3d2c3d84f4d8eb239327a5c79d0caa14f27a4c2cb0cb6150a7a3c513030618d27a2c5eb0b5d3d0e0d4865e9e8305ec0ba83709e7f377c41f81ac9e7b18f45344f3b8f2e150279cc3410f553cde20f841714c53cd62918be49e6705fc3174f3189fe16da392c1ab17a51c8e392872300853cbe0e7864105de03143f74f2d81520b5a795c4490896292a794c3a70752010a793c5f719413c9612583729e470dbc124837484c7098c10c4f21838619e278fc6371de2197278ec65f1e371e641634f1987aa0db278bc4b908413c560e187250e460b5416c814b008537ae3268dea9e270e0c788c7130f653c3e19182f89e1700547854f0d8afe15c2785ca6d1e013c263ce82ed05d6190405b80bb14993c1e1998b489e0b185c3ba87d29e0705c406b4f0189de059c5234eff85da09a41774efd811e0a7c1644aff8aa2154c0a78afe954735dc5514efb8c0a2d0277cc7590d3d3bde2bb8ef58a061172779c50508b93bc6207854c9ddf10b461b4e7380de01a47394eed850a36d2775c5250b3d3b9e119821a9dcb113c2b34edf813603aa76dc3550dbe1f1a76cc52312e13b5e23d84309dab291c767ce450f393b1604685409d67003c00988fd035207da57bc73515ed3aa671a81a9125d3a8e00a80110acd3a6e4078e918ffa0072746c1fb1c0707dc12e82849b0b00d444a48178c8e205a0d8c1b10fc636126e3c4431b6f1a243cb85629b0b05544cb4b4f8ba62b2e1c087b4956b0ac46c2442598e636f45ce41b19d1a1eb40aa899d122623bc465896913321f942128ab50bda17fc2fe85f9131a2b2c4c487c7169e26146c182a105da344475d80b5148e203c42a8e030aea15ec21c81b1129a36dc2c0898a8363210400c8d71016e11c40d8841307f12d3e2fc898d0bfa17fc2f6891311de232c5a787470ea6291c407888d10aa380c748894d1b9e262c2e687b50f620dfc1c08dc69d230c5c00c8d7103f21a1c2388473097e18943da87b106fe196c38a4b4f85be244c4778993169e3a444a64b4f862e00645a7826104d607e25a7c80f187621545668e031b692b2e4cc891311de232c4b487c7169e26146c182a11afa34445658ebb039e25344c98e491712262a5a7c745122623bc4658b1313261d1c3a98995169e262c2e687b50f620dfc1c08e491b8d2d3e2be85710aea114c06a8ea503ca0a341e3822905012ad63e484259332244c4778915119625a41da83b10766261421285ed0bfa17e43e18eb9101e30ec4c6884110aa2b345a7894d00460c5c55a89890032380c6b88db503f23a6c31c81b106fe09043d94e9b80321a2421c843d0af6371405a82a501d601fc3ce4e03850a08f461ac37f0f652ad648988ef11962c4c4c98ab5131617347548e48956b15f42b884390d1218e431f8991132a1afc38c8ab496271acc22b8c9c884b0ec44c283b3076a0eac4cc891311de245446589691c06118c0138c731d621f146de85cd0e8a262c212894d1cf20c9c118837f1cca1ecc4c687050e1e1c4c4ca89910c921bf40c886791ade1aa4053818b18691096465891311de31cc75885cd131616ec6de87c5076a00646c48b131d723a6c6d2898d19e60dfc22187b30ac611c4389852d0849380e4b487c513120ecc1da8999122623bc4658e03062e25346398eb10b7617442e68e7913160dfc2c587b31cde1c4c4c84e9b98e63ac42e88ea29c0726241d8898507660ed41d5891311de3a6c4a683271c061d444078c3b0ffa2154413801d1d663af60fc81f704720a12759c94d130a072434382ff01a63a2c4c64e0393120ec44c283b3076a244c47788cb1326380c4078c3b0ffa2154566801d1b6a0a1401780331d45380e35987450e9a26543268e029d37244c47788cb18e63ac42e885cd13163a6c3a38751132a36941bf87b30e0a1c4c4c886bf0c922c7274dc8cb122623bc6398eb10ba21d141d989930d663a8c590874d09e23a6c4ca864d164e1a7c4c681c90ad2038c0fb888584722212751c3b3076a1fec6d288b906fe1d5474fc70f0f653a6e3a28b210e9a13c44ca864d164e1a7c4c681c90ad23a4e07181f89b6f0a841768d950a5201e40408db70a7d3a460698e9108b215ea748ced507923aca5a7c5ed07560ec43e18985064e034c76a857b05fe264c21c8b4e9d1f16146e64acb8f922c442f68acb13193a360aa8e7d9cfa266a744c4cd08613a0676685b29cfb1f844cb4e5b8d5a3a8a0aac04d1cb6260c0aa8e75946e2cfe3f18a3282ab307c1898e510b822cfc0aa4e699002201a731c7e11465396e0268a390fc2396a72fc43b1b4d396e0268a329b433a1c6d04e2d811a155270bc57d0a99383612f81f8980f058c045489b824a16ca411c58f1135013602688230fc625f2411c823009a301c7024e0b8cf219fc361842e9c0b1f8c7024e099246381e2e68ed29c0b307c6f1c5cd13d5369e2968562980f013441187e31b4e17cc50487e3180e38142fc85ed11be24ec4b089fb1bc6373c1828e749c0b17e42f683b11bc537de6e789269bc7378c4b04c078fc6))) (q (q (ReplayFast.packedGroup 6 0x197a625cb97129217b449a87c50e8e312a612c9490bda30943e2455f927a157c4908b97129217b431b87c50e8a30342a68925184a24c45c88c4d8e0e312e3288938984b191c3248c4c981b01dc03a803b086219a433687948abf24f43288b9700ee01d402d805d184a24c432386bf181a157a612c65112721c1c78f8bbd1249303603b80710d7e19b424a849b0ad6358a5ccc133158b361428947819126144a2afc7810f29153e04680ee88770a6c14e8c0d123100e601c893520863bc45cc80b500e601c402d805900ba24c42fc87c908761e6c2a782e3017e2434086810706660cf40468c251d49153e5cc843b0abe14b4297879b007224d48218931173617e45628921189624943e487c504da058c02d805900ba24648258ea51d9e139c235893d081e1ad42a78911011a313a767c8e900ce2314525443b807224d449885f9158a411c4908b990f921f14136874502c623a4033805b00b2231402e86090ac6291c61d843908763b3c48c904b0d4e3a940f189110fde0c4c0d48079053e0b2a767c8e9118a03141738ecea09717e45cc87c9075602d45734c4b816a01cc0388523083a1504625808d122a041c48680bf123241263e483ab15cd411e01c864f1269410e5628921007224d403b80750076410c31b864712622e6c21885f90a9a1f144928745127a33445c85045867a0432821cac5007224d42fc87c50e8a156402e845b0d39312e03980710a461504046809b18952e665cc8e431249410606d810ca077103c5ad87b099a31c143ca4b9999a22b1401c89350bf215a421c87c50e8a1a743238b98a0671d143524cd1807224d46688ef18d5224f2668cac50bf2127c5cc892498a31ad449e4b9980722e6c5cc854c989f0c4c6284b99807610c2562c039126a2b14359893c958b2b142fc893100ee01d40388499093610e420785630f2e1f143a2865d0e0a2e62562c039126a01dc03886ad158a126449284390a46334201cc5f9007230c46278920986323a403b807500ce23142218b8d0ad236dc3cb852f0a5a1d143a387510f921a3449e893902c61c646e28c310f2900e649880390b76164c81e8944989f1a0c2ac8c4f17571afc49e40398bf224c42ac87c100ba01643118039121a2eac31c8ef10cc240ec31c86830ab206a44889041088624848198c4ea08323a403388c50ac615a43468db70a5e14b4135875116221fbc81fc163187500e649887c10ab2016402e86231756154477880dd0c7223a4033805b00b2231402e865d0cc21c14120903f125a00e44a28bb518e61c447298b110ea600d45368895148e058c7d48ca51477144c3194039807200ec3df85b314760e5c756503f91d2019c462852b1f723eec676856304da02f405c8f2a9757016c02c805d124a148c2b18bab081e2e1429e85bd0b5e24b281ec5f911d2019c4628c730f622ed47298b110e261c443a98f710fed40ee48a90398152154281bc6610f320b2a81acb2f08862484819c6cb127940c61df902f027e2952817c31d05ad40b61d28a5aa0570e5c6734d318f3634c2814c99f139631c44e15027845a1c02810c2d905aa052c810502587260e540215023855a192c16c82d50cf219f40a584db20430954021501f84da17e4721852302c6158c2788b86a03b17e43e2856309e2113a56dc6b915b5406e1c7812102a14066325867ea02f15fc2a6501589ba053c0214ddb8a62376a809c5f319da14f420f841d1dd61f2470d862d02be09b452f4d878b4a16740af81311b0d404635a900f83c21a7a5e7c711179d40361be8383077621745ce500b9b7a18b4317850f026a1fda804c00d00161992803c035115e1c52802c6571e35400e14d8d8ca003052c056473393ee1ccc4dd4fff890e2dda6d3c3fd1b4d3ff614d879c9ff7053c0a183709ff31e743d88d17080217442e68cfe9fef136c2184ff58c061f127f9c63b0f393fc62c580ac9fdf13342584fed828204927f5c14903193fa6184829b058d3f962fc862c94c3107c20b8a609fc718e47ef8fe51fc23f8a7f3c56709de15927f2c89714c53f8e6e28a4703ea08f45364fe1839a38bc3454fdf834e298a693c325077e349a7eec3cb1fb70c9417f4fd98c9a1dbc7a84e0394da201c42b887b084200647018d709faf110c7eac52b0bde158a7e9c6110ae93f462e487b48c0f181c3e44fcf81aa0c027e6c1cd16a13f2e3e081b09f930fec3c987e49f8f1fa43da4fbb8a563eea7e2c1a918a21e645544fc38e8e1f1a7e0c50b05061e527dfc4130c7a19827dec50b09292cd605a8b349f77180c2b24fb98c061f227dbc52b0bde15927dac5cd17c13ece291879c9f630ddc7cc4faf8a46159a7d6c5af0a0e1bea7d5c7710c261f4a7d4c15902b61f227d3c3271f4b034c5844fa386020c9c06c4fa1853e1e72770c6491dc13e7e3548b729f3b13243164f9b854614a43ce44e58c6a13942894f998b9a1ed27cbc39705b53e562e287b49f2714942e2853e9f2308ac1ba4f8f89de1a227c6cacd03a91826304843f0ac53e2e31e87ee9f13042c087816b01b53e1e35c87aa9653073c5944f858e9a203a7c1c3b905da05943e44f818e2237cc7bfc4c50f613df603d81189ef70ee405d82ec8d430bbc0e486a09ef317cc3e4859f075604441b74f7787121fe443443e185b20f8416d4f7589da3dce1ff84a29ee317ec72c4f6f818e) (ReplayFast.packedGroup 6 0x19e1548a7480ab0a6c1774037806e2e9201cc3cb16f100de02e805b00b2418c7528ba71282019c4628037121a0c5401c8911035201543cb879b1e86198416382cb17f6090c2638401012e380a02ac055126a017402d805920c63a9401c8911035223a403388c500e6251468b8f131f02201c0458799053e3d0c3f78fbf127a30cc490408b918a019c5d3894100ba016c02c90631d4a00dc486831500e625147898d17007224447c08807035223a4165879d011e3e2a039c65300aa2e6c5d3894100ba016c02c90631d4a1f0401c8155123a24440d48037121a0c541c8807305962fec04689250f7e37d42aa407380ba016c02c90631d4a1f0401c8155123a0e444888799178a3d0a02ac05d00b601648318ea50f8200e40aa891d1222194c602870500aa25142c9807187221efa02ac05500ba016c02c90631d4a00e44888c0503522b3c2638639006e24344748067118a345c789879d173a00d414f8a69112a0ff47df86890ea2375c28981810bfe18ca02ac05d00b601648318ea50072244460281a9174e250456784c7006e243418a879b08020b1c1658243012e023c612403980ba016c02c90631d4a23a403388c5007234340398055179625146ec87a9101d01565d38941007201cc01b890d00ba016c02c90631d4a0c54686829d03de23a4033893500aa24641d88a511afa34447c68c3a80ab01d4038805480e701d403885fd1682353c49a891900ab31445c1403980ba016c02c90631d4a00dc486803b00ea01cc03388c5123a2f2c4a28d171e2600e402980550bfa2c5c5908e1b16821f141d585d1126a1d14278880b127a21cc35a83bb189232843d9892906ee2c9c1fd869f1242072475b80e314dd00e65d3894100ba016c02c90631d4a00dc4868315179625147898d1703de23a403388c508761c4401a880b14da2254425808b12320c941df82af007232bc1bb8935200a1ea452381810bfe18cc3e485130f6f3a5423381d30d191ea63a987c704d24162045c31511d2019c045443b9a2e0c544748067118a1ecc3d883770ba200e4536891901170a6c7bd8f54807301d40398325077e0fea01bc05d00b601648318ea50072022c494843b124a03745d3894111d2019c462803712320c2468787a9067a24440d482cb013a025429d879d1c8a209441a80cb030a3bfc5908a468f532e9c4a0805d00b601648318ea5061200e40458929087601d403980711852068c0d48911040e072417582ef075602d41fd8cfb020900de045892920c601cc0388037064e034c059810488770a6421d829b1d422462045c92500ba016c02c90631d4a17e4291849f16221f14585808b05ce058c136829d209d022e29185f911d2019c58887c50f3a18e431d901e8073017402d805920c63a945d38941007216042c58929124217e472f8bf30fda0c0c1848313123224443d4852f1d0e39ac5c6808b126a02d40f187b703260bf23d4cba71282017402d805920c63a943f68313060600e42c089290bf2162c4908e5f01ba23a44628a6907f21ff400d8e991826251458888e900ea01cc03383ab1d721ea41fd4c1380ba016c02c90631d4a019c4628f1308491fb602e805b00b2418c75280390b0224a42fc858b1242397c5f9853701ba304c6d087ed12312fce2fc88e900ce23143cd829f16221f1458585650fde09b481f47ed8bf2017402d805920c63a943e0807500e62fcc741891102aa06a448e82c7077e1fb25f9c05d00b6016475288e9118a068c5f982c69d0701d403887b70422081c49a81c920693686609805d00b601648318ea5174e250403a807300e20a6c61481a30352244410381c905d60bbc1d580b507f604141bb905098530a6c03a807300e23fa41658377011a0fec6148104982700e42c089290bf22e9c4a0858b1242397c29b80dd00ba016c02c90631d4a23a4462833d064e244448c81a905363fa45f9c2cb026e368201cc05d00b601648318ea5174e25040398071007224a42a38bf717e6246414d8c13067a24440d48e830595304e03a807300e2043408780b520a2304c1764f1186fe3c42831c03b18b5418682986fca0bf068c32f505d8c7219725e2c6530b262f12677ccef0a79414e02d805900ba17b42f9892d20a616ca82dc4c9098618d273fc5fd1cfd416631c868a9e1f0aa478750578e0e18ec5df865f06ee068c16a50558b8230b2829c059006e08b40925051811a0b2405489149987110c661504f91d2019c5a8503d8f9239560b1856498ef175c3da4c658baa106429e4c4d864a32ba625c4f31ca930363a987c696b7103c5ad4ba185663192520c6af14811f563d0803b927a00ec5d0455f830218ba168c3ef040d00ee01d82d10d06191c5cd42d1926a0b44325893085a300ec2a385bb207a1f5201dc2d1007624942a6855f181a24c42078637189a1972606c54d00ba191c737845d0ae23034494403ba09e02342af805b00b2017401d8c770c9212cc2d78c4a98ef173463b504f85a2154449285cd0c9631de3288c7712610b4632582d0a09b207c04f4c0d8c8e24d431b842b1242110c344893d0e8a3032168c65105a1412e14e904786fa0b22821c7110f613bc638885c70f613b3e68b8b9c98973e4c4964879870a21e41674c2591d2019c4628a6285a324c431b82d08abf18dc5cb855f184a24c4625864d05a324e41688d858e0e)) (q (ReplayFast.packedGroup 6 0x418e2be9062a1f7077c17f50f98b76153287bc289040d43d606782fea1a303548684fcf87ba3f3a520c647148143ce32790e30d4d43c606a83c9060143be22c90e8a1db193c3d050eb877e0dba874c3c9078e24f2873c0911a1543963b7876d1279438e3b18765127943864218806a1bf0aa418f8caea1bb07a4327893d0eea299a86dc2a9063e431a719c5bb1c6543663b887d29d070aa418f8e82a1af0c5c00c80eaa1ab0c5c00c81f6a1a706f416c50d18eea1ddc49e50cf88a615ca866c3d50fa53e163a78f84a1970c9c58450c9814a0b5a863c1e305f943162e285a28f271e4c3c58256a1870e7c1ce80429b6314946d850c18392073c5e289a89fbb16cc2d78121095a010a549c39915250cb63668589065a1eaa529c1e307963f745bc80cf0f3e294c54d8b2c8493092411750bf836e19f285ec1b505a936ae34f8dab0d4542ee3ed89fa845308a449e50b983d2076c36b50b786e605cc09350b5871e42ce1c68042a1631efc1cdc39b0732010a857c3bf05f142b63e38b17170d40b6110836c806f00dc8165015806e4052810c0372041408e01b9022954700dc5514f29806e3ca257bc03715ed1c8e01b87229e2b00dc78a4aff806e2bfa6b7c0371add359e01b8d66996f00dc65b4d65806e359264bc037192d1cee01b873a983b00dc60e4731806e1cc21d1c037074529ce01b8a72954b00dc5524a9b806e2a6a54fc037153d008e01b8022804b00dc0124a95806e2a52021c037008529c601b8a7094b700dc52d50ab84863db2854c5270a522932853c4c7100d42960d58aa704860b1a851c6b30ec6115435250a1806e177c2ed8042a13f16042a94149815205242a85099864242626c2c63b1b09019601b86130c2a019284ecbb921371e641775025806e409284cc03715463cb284bc25504a60b7284ac0a506662d5a849c5230a7e18bc743813301be061404f881d106942462fc85230b9a2ed468b862f172a386c3e48fa904da30ba847c03714b61bf2846c5710af6161406b4df5806e0bf43518df50d3d422e28090898b722b542d78dc3828641d2651c17b1945346e68d8dc30c65421e220850f08e542160d48660a107176c2db50818ca21bea83fc81d104941f601b842b1cde19dc33e8bf109ba094c021507b8fc6265a83cc11f0b652af635d8abc9adb06dc6b650778eee1f4a809c5bd0a4a404a83ac171024941ce0bd9066a0e31aa434f506f883a11aa836c13714d941ae31d8bbf0e0e30b43a7865f179e04ec11f8a6d0bfe291a834c6ad0d3d419e0b985b2a0cb04841b9506388a615c2830c7471329374e3658dd2a0a70c3c4c24f7d839e06b2753c5a30b3a05847be44f589ea3a9a179c3b105420bca828c1b1130d413e0ef8b78a07f021c08c503583ba0832813c1eb0d3d407e5ce884d043140463a38b30a01b1f243e2859d04da13b45c34d558c763552802c987054226127efc4cf09653e2e2f7862c9eb326fc0d4896c9a7f34fc4b54f558b7216bc795c14302493c6601e85ea94cb149c5324f179e0216e42d7814309aa17aa780c4f50996147a777cb850b7216bc0a184d90bd53a9606885749d07077c17c4e7788c2380e24b849909a610d26fac1771529376601082109ba70084107427d84fa24f26e2c0370c32019269dc2b51a7536860f78fca97170c545c5404d856a01326abc6db1aad31ee1838c7a8e4b1c2c392477b806e04fc02147798ef2018c3bd4d6b870a403269dc1ef0361342e0058fde94c3002c5304cfb802a3caa026c7c1009932460098dc4985f01ac6174c518f3e34ea614c8db1ba52f363968eee89d310142744bc78c7e2f1a5e5c76520212eae00a8f00974f193c6b54ba58ca2409a5d0c76b1a152e5e1928f5896470ffc78b4949855e3c624a2c2371ced250627e845c8cdb19b47fb493d806e0192498c97f03c62882462c037164501664f78a391c8627fa01dc32f104500de02c8bcb128a23143828037126200ec490c67903261e8202cc059124200dc5d5893092730a84177493585520c741e582f8925b0ec46be491d811a0b5a48cc1bd19211fb6046854280b32e9c02c47d5969e369202cc0590fd9151e3da862f048601de7d4900a80eb17cc2e0862c80b32f345cb805880bb023c1654059927a25044a482b5174a013448e8919056a2524026891d118a1c143ea8037126201dc03a87950d5224d4614854700b21d1c49c805b85662b7a02cc8c50e0a00ec02d805900ba1f1467685ed125a16bc8308d289233231438287d5006e24c401d805b00b201743a28785176a1f1c3e28ced0a8e0eac2f6892d0b5e16cc694905317420db41bb867918c2068c7f48918974b25244628705006e24c401d807700ea016c02c805d0d821e543a28bb50f8a33b42a385ed125a2e942d94c499a5216ba619c2ab15bd30c615783d505f130a601b89310bf230c2612c5f90ad1304e0de867e978b0aa4069832105f91f5649e8bc5006e24c401d867f03261f525e2c03712621c143958bc497e70aa46484bc5918a25125d2cba10f412e6e05a8e4294df026c18382c8925317f45a049258386245619882d492230d0c3d5490d847e08ec0fa48c58f6600ec3d082b3118923a61578ade918b24741be87eda0c624522c9c639172110ee1cb87be82ab162c2a84097845a1bf2045c3370b1602a468c4037806e24f2039c18f1921) (ReplayFast.packedGroup 6 0x231a8e5c997009a27128e4c1b113952b2656488cea38f0eac2079170a38b0aa416c51c39eb2261a8e0d14322c941868308992a37f26d4184899ca37b11ec22d5047938a411c4cb51bb9eb6265a8dcc1b1138626fc4e4896d130e44f6383913ca36f28ac3a38a22a36b0cdc16b51ad85522d928d5cd510f6546860d1866086c311ec21941ed86c207b483991aa956f06e412b436183da2adc839893d04ee09fc8d6864b0ce610ac37e91b71a5244542d78361022205043df87a5118a24f413b864b034209fc2b58ba705620ab414c83ab0fa217b48d086c114621f244e58b45133915ae2b5845aa35b46b402f8ab7236a121c8dbc551231a44528dac05f086200fc0929114a3671ecc4df837d132146b632891a4956f07b455b91ad0c9619cc8d791b3127a048c0bd85b51a5212b4116842f0dfa1ab435f877ea3670acc13d91b1844e06828d7c3d707b224f28d6cab703da2e142d7817b23570f0449e51a99aa228c28d3ca111f86284a55bcab70cd2468e21a8b85233b00fc833cc870b5d2ade0f68ab7233a19cc35686c70d86468c69491a5127a05ec8d290671279469613f82770df9468e1d585af0bda05ec49e88c504ee068414c82ad05620f348d0c7c9233f260c51b899d0626260c5128a771369467621a8b85007e0d826a0d167146d2ade217803f099a0d866a0817b02e616d20f6c36103da2adc24380611e6246342a8519b809a27244b689bf22d2270a8ccc2b1231202ac8cac1b90085463609f8124956f0d8455b91952319465e35e86c523254656030806318d20f7a8c9c1b1138946460d889c8a31f06c44e3518d80c20d84218803f024a3cc28c1c1b503411ee65008a250f72277a55bc1ed06c2018430985af1e6212a427e8501024a04fc55b9179890e15428a6c29d16892ade20784310c9619cc2a8914d0fb645d43d286d70f4206641f583e7040e005e00b8a1f13b22adc4fd51758d4e06643d0514d95aa1e842c082b101ad07b61b0806300c2103c8ba864b0ce645e425484fd095e13fc217848709161ab436386bf03da0f7c15891890ae245320f6c57103d908be31f868a83db0f2c06d81ed045e0ab42d98ce307ce042c44d517d93d6148c4fd489ba2f627ea117c1a1045e00f444d517b93d6265c57e8960a2f345d4339864b06c2018c0308a5707be0ac48be91791c1600fc02081250b6a141c37d822f0342072435e9154a2f30d848ba806100c6295c1ef82b10ce6192c20791792306183428386fb22f61b1c2149189229b45348c5c3a30f7d45368a681b1230946268619187863a0b528c2c9bb0a4626e28bdc2b1085e42e48bd518380c216d409281410f7e1f922d8c5b1024a00fc2179181890e45fe23d8570a2fb0ac4339864b00c6348c35681e9085e45ee0d08041045d45e6030836122ea1afc8b9d173085d45de2e689e4a2eb0d840308b85086a45ce01f8d40a2e31f248b2436185662a2c1b0516f990a0f928b6ca1313ea28444e9916b88862f1a1f2c6611aae26540d4897a86c33cc41b087bf07ca13fc5d2840f078a45942f68bdc97bf0ccc79643e587ca3cc41b0812106d616bc2548bdea2d31c1c7a14bdf80860acc1498bdf04ad459e5148fc3144145966ac8a389d0b3a14514516394261d1c50851619472452c4f85085a10a26728a4d149144544e689c8a38a2bf198450d50859306421450d514991fe279c4c9909113ed44e64c18a1b1abe3d0c4ce501185b63c1c05743e585662a2c1599139229243b4798836102420dac1e2915f0c1a13fc5d29011090e122c213855107ca010a808ca33143e289c50a89fb22a640428afc2b322724524798836102420dac2d784a909fa10c40218f0d090e122c2a883e597be0f925f3ca19144626045f3899aa2bb28e42fc89fea2b717e44fa51598bf227da1f4ca330bf227ea1f2c06104ae0f941f483bf1a5641040565149a28e45228abc9fb22a6158a8aaca33143e1d045135153943e110c4ec515183da06828a4d139078a103c21a8b850866134c23d86b722a24522642cc85142618fc50851518c1a16dc1b085ed0f7e28c41d587c9229f453c5005139a28e44e28a6d14d1461453e7da89f0a29b27ac8a5c5cd0a7945265d287790a11451e3258c78a2733cc41b58361227212a40908043056643b436881b322754516519914393f617e489a51418bf227f289fca2712fa28544cb913d8c763d0a89dc28f04ad44e61e285af226f0eac2f691358f9228ca899c2d505b60cdc05751318c761982897c64f18f144b614d8a769e13134c2174def9e121e741db8dee9093073c424512b949a0baa894c043095a3592893c2ab0dfa1c7460e9065a04a4192892c17702e20dd2891c17101b5448635f8b1ca23f0eb41d78a46a23b070c88dc33105b944660e6874b0d15445e14a86b5041d2996710854314ca14f27cbc2ab1f2d44567988d290b6d33e667c8554a2271d74888c75f1279443e5f0853d0a4a27ca864c0432186432281ac1b52069443626c90c2a217191c3578a9d836e2a725adcb5b08d544262c09038a20f06fc16e51058ae215d422c80d11279440e054909ea1bb1a9c35286470db1434632386af0d3d045e08981168c33186430b893c9b8b43440f5c6170fa21f346e282b103d60c042b78ba6a1a343743e990d1195543761ed83dd21b944064158118a1ff034c87ec32705fd))))) (q (q (q (ReplayFast.packedGroup 6 0x46e48f086cb007e13346439220a4770df41ac51b98866444c21991b9090e468c2a8922f095e48da91cc3b114ed48de32882290df948d632882230e0148ce08f92319a06010a917c5af0e6616da8dcce890daa1d645fa519b94d21092802cc892009426617c81e5127935561d889a28e6705d48c644338fc21ccc2f687db02da103c21986b30d9635542f6922f084e48c48cd9235056242648dc519b990a466c9195235a46a0ac48dc8d4705fe063c16c854b0156356c88a52358c1a184455a893ca4671f1418e9060a463103c8b2522f96ea10d45c285b7007e356a219ce89086210cc916c03f1ab6420a915c30d12f535566aa9164a44f150429189f513fe355c4fc4d55a44e35543e4522993920ec44d94d55a4460ec46aa47338fb6488435986cb2442122c243840f1dde48a490c854b22ca46048dc873306663e22399cd41190a1cca914d2211dde109c15891b921860c7490c854b05ad1cce6ba902923ae488c15083b11a9e36bc3ce855d0e65489e4e48a23145626cc912c74714a135566aa89bea447488c4d44d559aaa270a911c9ad1ae6354a910ce890862487e26c85ae9a83271c4d883b11a8148760d4899aa43717745ba52198b5e477c90bc0611a510d9e4f289f522ee2f8213fca1f0e8e289a0f6c33505ad05b613f816d03da136435e9217243219a433986ab1c1642841e28366a433485c0f684d904fe1af40b684350862428435b83c50ca20d9a90bc16d234a07b426c827f0d7a16ec21a92158bba47aa364c65d14291af635e86c90861484e2dc81430bd547f64f58be113f533364d4830913210d76112870084ff07b426c827f0bba0d7466687e523c31b043658430999b05b466691a58cd231e27ffc5f913f133360b681ed04fe42841e183c11ffe17742dd8ccd23d5459e33487a09fff07b413f85dd06ba4284118854b02da13642dd83ab1ffe19cc35483e1077e0e341498257044a44dc8b3919f9b06475c3e387c9162e1ec43da9061070a44b42ff919ea25b28744bd912d1359467e7e1870d22df1d3c6145137936a267414d919e9fff07b413f85dd06ba42842a5816d09b20eac20784310d660f041e18fff226b06e41f04fff97ce3334642913922de469a653cf030ae52ca630987711a3d1f46307857087c30aac8f0427f83da05b45ba8b770cd219cc35f835d04fd0d9e8d282250dfa1c04257877e84ff1f9453983eb04fe1e821aec3c502d909fe1b3835d04ad05ee307913482db07b426c827f0cd219cc1f091a50fa23ffc0bd86ab0d8a1b0c70580270a960d341ef817702da329c30f81070362267c4b68987138226ec594895082f707b41f0827f0cd2469489b90a123fa05ec6664fff8a8a3ffa8fec7d107c209fc33491a503da0eac20791fd0856152c2a285dd069a0f7c0bb816d0c3e484c36087e4a427009c0d8810712da272c4db8951003211c458884390aee26ea908c7451a0547f633984d90b76103c5bb8fff08f61b1c90883df02ee15cc30f91fca42316ec2b8918923f947564e38c1f133145fe257893ca28b0c3453b513596ee3ffc8bf43e18fa247540f691370a9609fc8a285ed0ce60eac89a83ab0d820f828eac27f0fa2451433483ab18b647523e8c7d1228944de8a281ed04fe2ddc35f87d1226d483e306893ca41b27bc29189fea40f27a490389f0a417307c4cb5209930a418452852079f86279a902c14d029e0b6a8fcc06123f1480e18f91c487c30f848e9c1b1138627047e189caa28b474c8a25201937602fc4a851ffa18644728e9c1ed214209fc33986690f420fac1f1819d04ad451613f86730cd207b426c8b771ffe382c23d86ad0d8e1afc8a291d2a3fb06c48c2c9b9230a14f28e9c4d90756384c1f391d323f7430c8fbc2ad05a9474e8e591d287c30ab41f05189855246228faca3123df265c8f6cc1f138945163eb84d91c1615c48a251c7864247128a2c4d90b760eac20785eb145e05340a783cb14621ed45e48d830e662f844cb837d1371226e0d080db055a041c44d427fa38e09fc0f691a116ea47b48f783ab22893336111893d0ca233328f7d0a107561b2435986cb23de187c0d891d3162226ea8f9cd03214147be681875f0eba0f2449e51ed83da09fc5ba90a1079e0f3468187711279476e53b896ca38f09fc0f691c702f6169c30691db1279471e0f684d91dae471c2438570a38f136421b8e890bbe15148fb427f84fe17b48f981ed23da17748e351c183720b7213fc1ed09b23b5c8f6854523e615c42ee83ab081e47048f691f523e607b42ee827f0a961b2c8dc91fb23de0f7a8fdc4d9218640be158902ea3eb07b48d0c4d908611e4e0f186a684ff07b48f684d91dae47cc85085dd0b76103c218827704f609fc8fa9165075647ac35991a707c646843c951f980c60f7a8fbc57320ea16e28fac6370d4e32128f9d1ed03da17742dd91f18fb647aa8f7c06102e634a42dc51ed96ea07b28f5ca3123d346a43d851e793de2f844ff51e58f6228c28f1c14302e604928f0d02505b5477e2d785b31d1246348bc51dd853a0b228edc27f21012a8e154831d15460b528eccfc313820a741be8edb1eb5475e51589b3144631c44c04de39bc61ed28eac5ed0d5e06c43e489caa0532704814896ca3a7272c4da82a1233d2bb619482a915d94746266842e8e6726943998972a39f430c16d51cd9c7e) (q (ReplayFast.packedGroup 6 0x46326a0cd41085a005c339833523f5302e92d8fad1815382e3ec80169a83005c361866916ee4744339919d1c1531ae8b989fe84eb1734518417b8b9a288a00bc2750ce6005c0bd85dd16ee1b1c35f8c6b2326177426c85bb081e3502635c7d702f7005c0bd82750d5216ec91f91f482f705ec00b84d904ea19cc334916f0d7e1b045bb854b0b7642841498c6b036227243da837704ae384c1119282a39f10e45e351858f6a2ed458885f90ea645ee7b8900aa2df05ec3f24d4198d602342a189ea98d70ab48e745b18fb628ba0bdc7db002e09d40bd842b0a96136436b85bb23fe47d20bdc4d90ce6103c2f5817b0b7646148f38c1f24c20ab4902401784ea005c3df85b1085a0e8a2d8c5b123a216dc25b8fec976f499c3804aa599221a322d8c4290745005e00b82750ce6103c635926922f61afc35486c10b622edc6a0927b2502103c6a0927b250644245528d751382288c50e89ab13aa25e44ae83b105422d3c75d8dff14a23e0c58b851122dd4a0e0d89028954b103c6a0927b23a61d1c88487c50bda0ab45e38aa50872035c2b9527b928e239448489cb146e28e4512898313be26d40d89109061a073c150896714ee006486a83af075a421c0fc8475148e2d3c11c851114d9350693c8d41205249ec8e9874724df294493787c4a4eb02fc6d74bb78b6209d48bd86c10d521afc63580170ce62edc93a9281945225fc5108c71136149d65db92750bda4a0a93ad04519ea474e4e1897b247226b25dbc40f23920ab493a45b1802e09d48bd86a90d8231ac16f85b10362474c479891b138625b44e089cb0e8e18fc3e281670bfa44645a845b1802e09d46359269176e05b4339917b0d7e1aa436085b1085a46222d8c5b10bda4a040d891c9138633d44e05281863a0aa46dc8bf2a4eb28e44f885cd0a864a043da45b1a3a216c25dbc01704ea45ec35486c10d7e31ac3398bb7085a46240d889c3136e27044e5916b13752ede00b827522f61aa435f8c6b081e474493a8bb7250f1f149428747144627dc7da89e6a50b28ac4fc8fb513d124568618914a50747442d7528186ee023416d527fa0ea16ca93ec9c30e82270293dd159208949e65128983136a073c3dcca2d144a18fc3dc5277939217344dc52759c764582934cc6b24d149ce13f9271935e29444e2526f8bf226928a0d141146d49b60b8857aa4d70ddc6f14e3b9c7627c2934c0611a5212da406c80d187531ae13a866922f61e146355267833a1e82888d111246d492e3c29232827b04f4092523d814e15427d6c4af1f590a1e1438256a4730a84186923895fb08a457e521b8bf226ea8dec2a9063e0b528bdc0170fc9312634287c495fb1bf413e81a0913716cc2db86131a51005e3eb80168917057c08d42d186b20d5c132821a8167047c0214017913618542d9811f1ed61334021816d04ea46f4624817102d22c540308669081e1e8430f80b308561b5c22e8ad5002e0b42059c40f23a2486c05984870916041c57e917b24c20df44dc8fb51375312630a8061189146f630a80611ed616cc2668d290eb648ca44dd24b11352b1e56388ca913709d444d842b02da44548c685510fb6463433487a1247a04943078613028204f42ca91bd0562448c93386d7067a041410283faa4cf1f345c25265845e28aa44dc89b2497296492587cd246d498e04d8540a4c326347da898aa2f71ed48bd9172a49729640b687d3245b1dcc49e51738b9a278244dc275243619cc334816d081e45cc916923d0c2634a42db922f024a00fc09e842f090e122c0cc819d0562226a916d16704e945ce13a86bf23a245ca90dc60f0b5e46048e851a3a1c206b269ac541027214f25d3c2a113612e165d3893c84eb34d490d827500c212dc69484ad231510ce0628cfa84eb34d490d843304ea1b3c5c2842723152e1690d91a284eb498469a921b086605b46918b85245a1b648ef848708f6492c13a8622a4c334d490d87bf1fda445292fd2531465497619882d8a4b71bec13c8700a4b30c2418a894ea4af26fc52889a89a6b10cc69a87e4a4a726bc926cd4f138941164e08d4f135534d62198d35249a48b4367847b090a2ca4822861524a549564d7899706120b22929c93d0ee648da57ec9ff13de266c57e8964a4a306cc0d0524f80be1dfa822c4331a6a493491686cf1dde122c82290a10ca21e84168c28f033a06cc0cc82d104ad411669a85b3249a48b421986cf090e3bbc245855123be05c40b4861f208a3ab2916c6bb170a3a24218922d2441493669a843302da1b64368847b249a09d613a8b14a49b1b4491f919284eb193469186150f9a2e8437e82751279492e32685710c22439437e81970d4d2e163268d2316ea2e1438084b7045149068d49240a36746a4518865d236549263bb81e10d4d48f63e992310b5d48668d4840f23fa28c48bb8d53144d34d621991b9248a486488a923d02ea121c69a8430a48f06fc16a524593d6490e51891eb8b9a47aa920d1eb146219748bb523f855a43b291ed219222a1ccc2a852318a0234a28f0cb75234546e62dd91ea990f1ddc5d34433990e10cc3c291f316e9321e3ed8433081e321c25b84ad170a3a248f084870d6648c43c386f92372154405590c3156e010a918c433190e12dc74486b3090e12b48f08b850fb6103c2a891b9015648c28dcc1b1137e470c56789c0990f) (ReplayFast.packedGroup 6 0x24244f88a2d13be28e44ce85cd1c42345c3da87b104861c344038b9d0fde377c208916081f71afc36080fb144225fc5148c7113620efc5148a21033e1d0421c81c90ae243fc2cb40fb8d7e1b0414385af0b6625045458369151a15c42bd859701f203ec7e442878b76142421b87b506ee0a1a21bc8e3128627bc5118a2b130227744cd8e1b0e8e2f1c3a08e210f8a10f42ff8c90850f0efc1578cdb1cce0c042cb80b50ae210e41438bc7086d142632582b30a111de60208f188a1316ec8eb87b10f6a090c8cf83ab06ee0dbc0a185eb096a0eac2dd87b506ee0db40c8836f02461ec41218cdb23621384284899313560e146878673876e30a2284c5bb0f621ed41218509126e240446e89ad13d2265468783b7070a388a284c3ab0b761ed41bb836d04261d1c31f8bc70e821f1437980150d7a09a42ff840515ea16641b682130de6128c44787fb000a3e6c48b4437886e264a143c9d712f627a41438994890b2c2c6144287850e257a21bc97913aa279c4ae82878136435a0cfca21178e28a200bc19f002e17740b691a509b216ec20792271dae10dc24386b30ae247f200bd293002d05b66b7816d16ea067a0b6cd4102da1f5c0b6929f1ade103c143848708f61f4492e42879ade46940cf84d923a2484a0b6d29f0ce619a46b791a5033e13640b6929314e6178c143842f08f6121494b87790a124a8a949c19f09b205b495080430242053c60a4509a5261422951c93d2433048c90c52a19ade067c26c8f18a53f35bc0cf84d90d7e10ba35ec971039e268a1f0c3e10556091c35e529d8c722d1a94dcc1906d94a6631f868ca4a307649285297a5260d726b7c19f214213640b68017216a35ba94ad0b519794a4e2d59218a52317e467a528f92fa287c4d781cf22a91e9e3d383faa50f289c6168a14a50b05648055249a16a0dc28d2c19f02da005c26c9249234a10d2924c5a9214248661598f22a2f70ddc3d951718b9a268a8b3d1671aa626528b3cd531be625ea143d0b5050e010a8a8c295064a0fea859c9d712f643544af502d86ee46aa79ace3b17193b3e4c581a912e10e661cc89d698db492436c4be7817e015235ed02506d90a1e10e82868b5b1d5445884248a93458c3e2439993d228745f689f886cf1ebc2a1436393f627ac4d78f3512c1067e0cf80170a92103c2d68c6d06ee0d8c2d785b3251a2a342668d2906ca43b41cc82510d7a018c1b392210d9a46ac5f343678cd21b147674363833e1f7c0cf87d9002e31b42d68df10b6e0d8c87685ed081e0d9c8b38f6921653b3e630915098db005c0b68c6c9adf0acc8164c6d856631b257eccf512f516b600b8d6f0b5a16bc2d98fdd151a048c12884af0ca22bf22d6c16d0b5a005a6b7c01702da32f21b3c7e3033f067c00b816d06ce16b65d285ad113533ae4078ece997b0acc675489b856632f21b3c017033e3f74112816d06ce0acc1b64367833e005c1c68fdc833f0d9c3f0819e85030764140419f802e35bc6f884b70bda0d9c942889b0566489c0b6840f033e1b2c943836d044e24f4306916522e245ac90c8c851ce645b43e2865d0cc2355c13687130f5e002c48089f922f6275a943c367033e489c365889b002e35bc6f885b7096e17b4942816d081e0ddc1b28295250e183449e81d90f0a0a02943d0b322d648663d98e7322da1c1c3898901143a23744fc89d7194a397c5c68425010a29a2859ca1b145a355c51c419f9136489c2a480171ade37c42db8121096e17b41b39285056632140b6840f0daa44e4859836d19b60644110819f2362010c3068427250d42ce6f885b706ca321489c8121096e0acc207838d0086109c2f687a103364a1c306893d051a30041404d6f802e0acc0b68d6e86cf005c0b69285244e4a3c6f885b702421b3c25b807106cd080e0ed82f9040606821b3c2b3081e28c48d5837706da08841138043127a109c30683669ed309fc3e2489b8fb6005c44d81230566489c942816d0d9e121c23d87d1251e184c49e82271ed20acc44d8123251e184c49e822706da048490c842721654a3e1598d6f9ade4a362d785b3099a0484021528b856608b4944c93d02460dd2942d12f002d4a0e5148a13132a25ec4d681a91fd1489e8d28016a43b48744c04367a44e0d9a934c27513d5497651889fb1f6a27aa808c0431adf0e348164cbd845a0dd22a4c01702da0aac808854909b2152c8509025197a0f822a4c549002e2bcc0ca8d2a8a93005c8088d6f090e1524934926124b949ee155838b17bd497615586d5036a497436a52698ce610b41f04d6f802e35bc930c2ab21d935be00b901102da40e42a880ab1ade4984266908319a6109c36a9269071618a2930c2ab24c135be93482ab0cd219cc2168d6f204a40b2934c2ab24d21b3c2139260a4d30aac2169261a04a40b4021516b9472288c4ff8a2b22d62772920c5cd13d1489e920863b25094046808801702da10d401f92051c150d9e1b38a18a40b0aac0c88f62a3f71ea43fb51e1a44e27928d8d1b11279404600b82ab22cd382e155838b20211dfe37d925b0efd005e00b87e31a82382c7448431007e13648334e0b9c16005c366919323c2109c00b8335218647ec2a591c1214147ee8f084870aa2187c8ce51e19a8247828d3c9a90762469a6a0c0171c1635048cb51e792d22fe44c2519da45e4454694916f80c2))) (q (q (ReplayFast.packedGroup 6 0x435c881894ea1fb19bc0b650eb92f225ec912896aa16724cc47f88db143a26ac38682a11f0629447c28b9ca10f396436086bf239246448c79051210e06c4467891b136e27044b689c324fa1d1c8ec8bc70f8a2d2c21c84ef087a17b40b389bb19220a7c2bd8dad016a034c03f90d712a1421e8149087132a264c4c28c7112d1421e8438d3b12f1421e8e9874714a234ec4b54ff192f2264c69d89c09ea342d47114cd599aa0dca79ad0b50b6e1bdc791c2b306e53c6613f87c69d3f13742d74e598fca1e2c07d4e23855e43aa705c7b123ad35be85085b29a37277422189fe99c312b45d24c3983221bf207dc64b01f6005c33f81bb14e601c23bfc5050efd30ce850855481f703ec3f24b698b7612742d74aa584260db2442d0a1086f15547f8854c81f71b0407d8437186619241b487b9127a048c44d83ab07a644da21bc43701f6005c44248bd86664322442c649117a338437e480d8a4630e221bc0fb0c921ee41b480170c9219fc0c886fd0e021d143e383ab095a064449e81230b6610dc7fd85ea8f731d7c7a84399928215ea1b4c4af0eba1bea07dc3690d7e277c3608983145a2894472894701f617b400b8399101a49e450087b9088632940e480b51b6e397c5c687490a5e324405e8967077e43f2406c537144a18fc51c8983146e23944a385ed0b3215643068611127a09646398dbd0a1226d418681cf177208bc278843d101a440c4b3801921aa22140fc45478b7642843da862f04624a121ccca250bda0e6479a8a00873328944c1863f13e2446451c890911ca251c2f683470c1a184449e8c731b7a17343da87b10c5e0ddc387817f201605640c090ab12ce0f0415a8fc9064e44da1b4c0fb0d7e1b0400b8547073217b41b48aa5126623fc46d8a2313aa01dc5ba4369856a17b41b443998a8e03ec35f86c1002e17b41cc916b154a24cc47f88db13aa28744c987c50f9209b41d5880500ee054c2a685550c46165408084f909fe03fc26f90b51f912a963e287c916821d1c49b88dd13ae27e44bd8e5f088632945528b8c87332da43e287c90732288c4ea89e7132627dc136874d0a46127c63281631a36175c6148d4187063a7a68dcbdb0f6a02741c18c2896d31f143a383988a8f03ec2f686bf0d82005c30686110a8e0aac5454369868e1f146cd83690e8e236c51189d513ce31cc0bd8bbd1bba292685587b48a8f151c510897f14521d040e785091361151e2a38a49126623fc46d8a2312f2275450e8993127a09643e288050f9201dc0b1854d0aaa160404690d712b929262a386530a6e1f143e48b411b3609b483087471202237451589d712f631cc6de80770a9a15542c0808d12be435c00c8b6902c6346c523862b14da21561c187b480ef1f243e2826d0b7642843da862f046201da339ca2119ea28a22a3c7c50f92366c136906106d21d1c47f88db1446279c402817b1cb10da63e487c504da366c48088dd1456275c4f485cd0a8e2ef207dc6bf0d82005c07d83690ce6142493c4673944a260c516863f146e44644ef85370b32156428489b5039e2ee4220843d101a440c3398966901b28944c189b5039e28dc1868909128e267489b829b00aa36b40b1808510190da607d86bf0d82005c1b48a4910aa2dd62a6855501521652524ca49144228a494889fc949345ac524893311fe236c4bc8a1d132645644fb83130f921f141d5874f100a058c7b885650b761e6c2a6855519f21654080837701fe3f22524cb750b5e1274524893711ba275c4fc897b162217e42218e53194a2e3472f8aa582c61e5c2978aa4949318fc3a386eb0e1e29225bac5bb21421ec41188a49126e240446e89d7230a27e2524c747178e1d047e1870d176a1f14134892711aa263468b8f0a86d3005c143836890ab42840e290188ce7292486a43698a121b0494086bf01f6142436080171b060da44c989ab053619cc2d98b7510a919ce4d58d0f23ae264c68b8a1d0b7642843d88e1b04621c34339919e96eb427c04682cb1493068c80c4855a3ae005c1a28ead19a615542dd90a10f6a08c41bb919f07563f221b4c3690a13192c630436986d214223e8cf23214114266c1897b135a2654896829b039e343c1db82ef016a14242c085748a1325ec4eb8901126e257c8598019034a421c0fc8469901e21541424369978e3f0c21c83ab0c9619fc0c8843706d211962c08570886f16cc1b8825121410da6781857a850f192c60940fb8d7e1b0407d8369086e0a1c93c4437863a06f45a44369a2d60da451289f124f21ee44ef8a01133a38ec2e683bf0392110c2b38b95016a43f44b34369a2920da44fc85f907310da63a38bc70e822ed43e284ef18d6249c46a897313c2273c4c685ff1c4210f464840fb8d7e1b041a380fb056a0da414389b5128e239451289f1145a260c4ef8a39039e173431f87b50f621a3438690ab026e04d42a184650c690a1e143928086d30c74622866b16910a1e15a834723ae0a1c49988ff11b625e44ea8a1d13ce26ac0bd8bbd061a343c3da8e1b0e1a42ac09b81350a7e150c31a85270a5211a4077895d1e0e068c52481f6850f0da414385b286d3475c32985bb0f6a1ec470d824306d20eac3e392070f923f0c3a985ff126e24044eb897b135a291c18681cf05d622343cd8c650e290da652a82878242067e0de8e0a81f71afc07d894711ca) (ReplayFast.packedGroup 6 0x131c7254e4991fa24bc46c868b039a4304724895a9fff131c3d843499432279447e892f11b226441a487970c8231dc8bb8bbd1c421ed429e87ef0706429a63bc38518ed0d264f288fd125e23648bb8d170bfa17fc71087b507060d243a9841486931a2c0e68414854f03ec36a82a7142625ec1a487e1145628743e2875316822374480893708c63ad46398bff1ffb17448214bff806a29b444a8a470a263ea43194a49881e2ffc0b64579893e3ecc2918163010633ec2b143e5977a17346398eb114910d261538a1d01f6284c1f28c850daa1f8451585ed12f60d242fc89f90af20c3418b89ad1b9e257a2bcc5ed0bf227e47fe897b0afa15e44d691810a9a154c2ed91988af3073c346857905e13ff63e191d71ffd0d264f487a91d6a2374480893706922c5c049c5ff01250d2675a834899e7175c7b087b49523107c388865c869327a446e8901126e1f0c8ec42a787ca03ec153897914220d2454888db11fe24cc15a8d851aae30b45df81a7098a04ec648c7f910d21f143e4874d1b4a0e1a1a4ca110b320d24548c7e114450d2646d88ff126636146ab8c2d177e08fc262813b006a2e744478349152e17fc7c2434989d63dca153c3e501f61b543a382a706921f143f0890f119226041a9cd851aae30b45df8bc70f523f0c11f84c502763c2a1a4cc8508c61f847e18bc715ae1d1c82c81cf0f8a0d4c0b384ef039e07340098057187621cc55c83bb0ab60d243ce455b89de156c203844c86a7245c4a182a9063a415a1a4c2a506a632442028a90854f1f8407d89770e8e0f9464286d5054e1f148eb915a854f0ad423189e5143223f449788d90e8e32143e28bc7223231c47e184ef1756059c6798e4118761e7455c8ffd054e0d247cc4ffd93ca2864001807d089a15645ed91e10baa108a6ebc313101e229c38b802f214a0a7c7f143e58fc20f92237cbc709de1d043928bb31f86059c1348f0b00ae291c2378873077639047fe4d3b84c61bca1f2c0fb07ca241c4a18a23143228ac4c091b713361f1482c81cd039e34ec5e343e581f6321436a8463230a14dc8b4893711ba284c50e899512f63d0c389871107ca375c4fc85f91a2e00d46d3920790fe10826ebcf430e221c4c46e8901126e118c8eb87511a2e375c01a8fa90bfe47f644a8a3aa3af1f149038688a2d332148b491d705be14dc64284630b321d1c8fe83e51b0a2b5c6168bbf152e131411f813b164621dc43f888b006a01247b95207887217b48d24ff985763fe28fec747125e23f44bb89910f8a2f1c88c8d3b9f8613bc0b38d3b16a146166429185126e240446e8a13132a25ec4f48f430e261c441f28a63882e173468b8e2114c547663e286890f8e13bc0b380929baf1d446eb5185990a46148b4c979132645a45085185a3ae32143a382df036246146c28bbf0e0e470c1bb86ed154b0abc1df8aa4a30b1d1c46c897722ee1f142ff9119230a3f0a8ebd1d712f2264c89e8a10a3af32143a387c50bda2da48e9c97717f226a28d2c57d0ae12da66168b69152d46163d887b5185a1c344978d6b132142e605a80ec973f43a417d4a8593821d1c4e1467187563c6207dc0fb1cc62a1207dd0fd150a19c439086490cfe06dc87e8a850ce21c84324867f230a03ec8e583a1038a29cc6f44671973e2a1485c82a9063a0e8416a8671038a29cc3df50b9973e461407d8a85234a09fc78c8f69075617b485c87050f7616bc24e8a270dd618fc50f50b98d8e43f48e987bf074a42e493f8fdaa3a729cc0e09018a34b461407d91caa33f0c0c8b08d74973f461493980fb950a03ec57b85e3024246143908b9f1ed146163f08a84a2d7162c51e4f158386192478a867ea2c3029416e514992fa451450f4fcd8c821a22661c9af061a25f2241c57b090615d261ec443187a330a766c77b0aa92a1654287e49cb335bc8508ecc9c17262418489a09827262c18489a2950b39647058649150a316c51c86c1146e1c6487e8983133a272c1be829d0c9219fc18981a3058d2a1670587190c9243f46098a84986702ac6194a859cb21b048c78e591c161c6435f86c121fa2a120adc16502b52a1654281b11f99421e1be829d06a93f3632488f3123626dc4e0896d1376452416f90871ca6110c66187c70f8a1a3c0b28fcca293394c22189870626246c47988cf200a267c53b8f8317720edc896cf2f18752a167f88a85036244b289bc313062e2532896c649210e261c4b689b7123623cc16f87c50f8e0eac8968e6712a144b62fe8167062600645a88e0d839a3832542d12d150a2702896c649210e29444b58d3b13092a168028d83158e1924479891b12da261c4cf81cf14ee0bbc1db8a85210f1d1445f4a858f8a1a2c3478bab0c820fe403c8a850595056e0ad80ec9c17421c72c86bf0d82382c4e590eb144a28b431f89df130628dc48488e5128e26d4150830d039e29dc6d6822f17720bbc3a4843d010a0fe488f4e0ba10e1b0470590eb23ad382e8438e590d7e1b0487e90eb1c15383e1bf83810696383c6d250eb8c963112705ce0b250142ce4b6830d133d382e81490eb225a28744d582a10762382c76d87b29c1728744d58a5111fe24cc15090eb061a3e0c7c283b11d76236c1c090b3173a1744705512da3a631c43a38bc70e823f0c466891713422d2c220843d076a269464882a51b5a14a403f80850d7a)) (q (ReplayFast.packedGroup 6 0x27b47a385cd15223ad47f14cb78ca20acc65b4fe39a2e2d043e2803514da1d4c44a8a470a263ea43184f478bda06c48a089c701260a9c747cba5197a12b485a4bd9806a29b444a8bd89a3f1d44225868897b3291c2898bd8915b072438dc2a9063a0be22b6ca47169e29b2153c3c1078624f2049c75d0a32114c68f402f81f61b54153802f1fd6024c74787050e361c7c60e8a19214215b44c88f5b115a26fa747c09301f61b54153802f1fd63a3c2ee8e491e8e3f8a747c0fb012600bc15386d5213206c44df8aa301f6024c84c82a7005e06c44df86d51fd63a3a853d0a11fb9426604980fb054e00bc50c801711fa24bc46c86d51fd6426463987c90756381c4df8eb11a9e16ec4d491990aa942667f590c322b6385c8508fc985263cd61118ab681271f843c58092915b048479a456da14230cc0559178812715b407d86d5054e00bc7f58093115a06c455189c0915b288c46d88ff1266005c8b587c50e8a31cc3e483ab1c0e27048228eb105520c7486185bb1f9235dc0b79042812703ec36a82a7005e3fac2b680170126260445681b112da2a8e3e483ab154522b648788ed1192118c6398ea90f522d045ff82311866010a049c0fb0daa0a9c0178feb0ada024c23188ad0f920eac5519191039a18e47258ad721312a8e7f5929495032a042aa409388c6430c31c86db15ae392c0e68b410f920eac70390a7128627249148eb905520c74551888d1f9235dc0d1817f00862a9c6d98092a14f366c84cceb51d522d046398bfe8adb03ec36a82a7005e3fac2f6856d22b215f484c871f214235bc3bd8550a13303ec36a82a7005e3fac2b6897922b215f42ff85fd1446236c47f8933002e42644e081b1169e45ac5f8854d12ba010c2dd831704621ec43888c291b4a097c3e381a304d62a8c6be89aaa13342647f5c71d095a146c21385db09bd15b63c5801701f61b54153802f1fd626042fc89730afa17fc2fe890f11da232475487a9148e015c61d8873157215b44b68b4f14da2fc411880428adb18e423183470ada1d1482c87c70d120eec2adc55b05cb0b943ce50998f0a15b27f5c0170c7203ec36a82a7005e17b456b8e4b039a3a3c84c87c30d122fe421c8feb1d6a3aa485385f9234a249a853c4ef02ce015c43987d5077542663e387450bda47cc8214e8fa16a15b43a287c707560acc1a4456d8bda3a3c85a82b30ad9410e2d98555246646327f5c5ed234a4572747cd031fb915b685082251d1e1bfa017c0fb0daa00bc2b68a110fc2288c4f388db11fe24cc231817b18e62ef43e287c91c361c44389826d17fd15b63f0856c9e8f0e6c38d87be973316ec29e862d097e3d1c5cc4fe3836226fa7a3c75109c61a225ccc5bb14e614fc317862d04622e62747c5ab06e5392679487be8adb00bc07d86d508c615b446c892f11fa279450c917718e62ef43da87c5168218b4121875309862ffa2b6c02f01f61b54231856d119223b44878971130231cc7548bbd0f522d043898bfe8adb00bc6cd802f01f61b54231856d11ee27bc4698ea918e63ad40e68b4117fd38be5a08da50f9138264078a5f8c661e4644885128af33aa41f2456d8c7200bc07d82a70daa118c3e287450ea21d4c56b8a491c961f242bc8e2f0ada12d438e84ad0a36137c2dd862f0c5a3ea452f456d8f920eac31c8a491c1227fc3068611127a15b44cd9191180a42d41158705168515b630883ab1c0e48a418e82a9208636e457380230ada1e442494e2f805e1f143a282a71c5e00fc0208651225138be017863915ae1f143a987c90af20eac1538e0913fe38bc94a91909c5f0eac8618e0724520c741548fc91b722b9c0b58cd31fd616ca704c6391c962b5c7044acb9b4a175e2eb8aca9c133aa472483e49c0f4094155834986de0db40908f7e805f1f84017409384621c5a017c3490bda03ec36a8463005e24cc47f88db12f2279c511817b22b22ef42fe85ff0f6a1c4438980931bae097c186831713563a3c4ae425f9c5e1f1c12f826903e9375e32d85430a7a04dc5dd409391fe24cc4078093185100be1a480fb0daa118c01788c911da243c4b889810bfa17fc2e68ea9177a1ea43898a47101e375c53688911e8d00be1a485ed01f60a9c36a802f061a0c5c7f18e0722ba26cc74789649c0f073475a8e071c113f8e2f689a312aa17e474789e09c133aa431c8e4b15ae118c6ebc5fd0bfe17344078e790f6a024e44881350067144c31a402f839a18e47258ad70db6118c704894313de17f42ff8093148e203c0178033112e069c11e87fd0cc207ec0fa8417003a07240e78e411bae3f8c4d9899b01220aa418e853f05fa189c05a80e89c13382475a8ea9039a18e47258ad708c617f42ff8a47101e29b444885d30a261ed4836c1350c69410e18e82a908a643a484c4093839a18e47258ad70bfa024a0e6c1cd0ea641627d0c4c90cb93dfe11280429d531c447bf905c9c970054009868c9c9318e45488eb515ae06a463b8661173a201c20b8ddf1f421fba456c91306263aa21a4c0fb054e28444bb87e114320d244f288fd125e236445686370f2e39248bb85fd0bfe2ef43da853d0a7e291c12184c720d9392612c87530f8e0eac1d983b7137e26a4155838b14aa40c40918c1d06d224f2456c9e511fa24bc46c86db22ee456c2fe85ff177a1ed41218e490ea6015c52388ad0e2a) (ReplayFast.packedGroup 6 0x103c1fd87d506ee47744c947b79b361f241d587c50e8a18e456b8e4b168229243ea87b713362724914829d064a39944b28315174642946d2841b0a223e7432e47b7968218e47258ad71b361f143e4826d075607bc7548915130e3c4c21290c1108a0ee47d4899f0c660c947328951062a1eda3ead1090aaa02ac9178c1d095a410c861816f0c51151e47f88db0a8e288a2bcd0a10e3e48443e243499b36151a119c06f00d2249c22184728127080c01786cb13ba024c36589b713aa247c47a88d11e222d043e48b4f0faa17447584093805e1b2c4ee89d50262080c04989891d523c4c68b88d1123e23d45a087c50ea62ffa0bdd0b50691024e119809302db1c746704093a142381c832804306d630cc049816c8263080c07d802f0d9607bc0bd856d0262286483c89be82631b6c44686390262238c48389dd13de3f744e4899b1552090479f41318db633545a0857911ee248c46989b913160a741be8ea9183e3c443e48eb91b4a213c09882d08af318e45a0841d1552002c7548b911ce6392c3e487130af22b2c4c34cd591a223d448f89b7139a26247548f1118ee38ba446c93311b6275450889e71446264c7898c770f8a1f24136888d173a22c43aa8c6589e2139c837488d979e1e5c632457998ee2e746ef879d07cb0afc2a0417b8db6080c07d802f0d9619cc0bd89071286288c50c89dd13de3f744e4863916822aa412087c91d7222346ee871682f719cc10180fb005e1b2c1f28579126623fc46d89d513ce270478887c50f9209b41da817b20161ed21f2c2b50d96236449788fd13a627946ee83e48af319cc15a82030c722d047548ad71c961f246cd85791372245678887d48ce7080c2b6c7c50f920d9e3a283ab196d0d4e20e8a6484671c7c339420381f600bc36581ef0b32080c6428233125e23f4508916313a6284c50c8741178e3f0c13484ef175610f40b38c3b109e21b45668ba903a60ec4131870f046a1eca119c20301f6321401786cb03de16641a989071286288c51589dd236e1d045e38fc304d213bc5d5843d02ce30ec427886d159a2ea40e983b104c61c2c119865e86a70d4c10180fb005e321452486cb06ce1b2c67589c31e2224dc48088dd143a270c75487a90bfa17fc2b643678bda33ac49b890111ba287475487a906ce42846b785af0242048c02184a9127a0a2c0ec8cd5132a3c4c48a4cd5836a1554054802522d10d9e675836719a933ae2f6870716d240243a3874d126623fc83589d499ab08c449b890111ba28748948994922b17f42ff8cea86cf01040df82ab12290d4e10180fb190a00bc365859906a6236449788fd1422458c4e98a13143227943a08bc71f8609a4277843d1756213c43685cd177a1ed4387870d1c1e128c69d435381f6080c01786cb06ce0d4c47189071286288c51589dd13de27247ee8741178e3f0c20e8bb30e1635221a9cc8506a63354642835315220ad48eb85fd0bfe2d3c5e18bbd15ea24dc4808a1d0e2647ea1b3c20301f6321401786cb06ce238c4838943144628ac4ee89ef1fba1d045e38fc3083a2ecc3858dd486cf0d4c1b38cd58b9a33521b3c35315220d1c15a8bc30b9a2ef457a893713ae1ed420e917906cd352613484ef1e16352475c435393ce27a449188d306a537561348f0b175635267208d3499ab30b43da89d713d22654554841d058a150a101c78b0bda080c66a90a11e8e35ba66accd501f637544df8a191a9241e64c89177183d35266ea82030bda35242d98f478b5e12b4021811f2221352601780fb143245dc19887b506ee06d416e814d1a913756101801719aa1b6c2f6802f0d9607bc766907911c6241c51189dd13de272431c8aa91fba09046ea82b51e7f0a747a3879d1bbe132445387169bab27bc4ee8a230c722aa47ee8241083a250c48388e30db63cfc6c88d351ba93b368508d6f0b5e12b4766507999aa41e48c292772222054c2fe8b4f0b9a17444f388f71246234c4c587a9101e47667898b9ca30b1ed43d88243230941e610191d90bda352483c91118ca20da488851d7936e26e493b89c10b26475c3da51d98b761ed4017820306ee06d46a4814d223535263288043095a35228ebc711136e26e4467891b083a150c8bcc1372155080e66a802f22f219441118d030e8a1f1c1d592290562080a8bcc5ed19aa45e48d2c5b3007a01049258124a2f345e401751858f6a1ec438885fd0bfe430460f83811326244c46588ef23f54306467898711e6246c86089c0a2f316ec1489178a30316cc2d79075073145e660c916b8366088c12b4f4791c6241c4ee89ef1336107429e85290a4e1fbc6ef8cef11561ff42a1871701363d1a8b4c331040d33563c58cd49fbb288c4ee859313dd33562f6802f19aa3f7284cc4af2131335666a90a6a25317f42ff8ea92183345c8fd4fdd805e17b466a8fdd045a430467085eaa18304840a78f22a0cb0aac832804299ab0a44112804119a9426632887b91279335685a8cd49e8f006c261847499ab06cc12b467387260a4411281bf04ad00be3c5802e81270aac8128cd4805f1f8401780931e8e19ca7f1c5bb18593d1e07d8a17146a17b45108a2915471d1c5b44093805e187c8c780fb0daa00bc30f8f4715463fac2f681b12282271c04990b5054e32f27a3c02f0c3e266451a80fb142e288431c897f127e241447086d508c6)))) (q (q (ReplayFast.packedGroup 6 0x1efc3828a5b0252062c087808d014e27ac32f81ab1c4e41742ff841f17fd2b2e53987291a0523862c5854c849f094412782068fbb296c3df47d585e203ec01786d10faa32141d083310fba1efc47091f68fbb0cc41d08b2314e51f5617883a101f600bc36883310d9e1f543ee87bf0e0a328c0d18aca99472a9c50f4acb874247da470c70520bd1f7619883a10bba29cc2f181bf0fb91f5619883a1004223843df87d514b60aa4052818b02a2043c33d8585224523861d08a730f761fc6147916a8fab1efc8da80a514b51b561d5902a8a932264853448b9ff21eca1a7d09721410bc601787e483b30ab48818ceb221a2f7a0b7c1d921ed051e18487f0828b05140a382d6805f1f842a485ed01f600bc50d8a250c7228dc48488e5128e28e417886cb13be292436a89f10faa272c639816f133a0df414e8f13177e1e74212882b109a0d3c5008e5f0a5e29a21a7c99d0b321834308893d04b20d3c18191bf062a0f1c7328966869f0a741be8aab05923b9c03f82d10916421a0b7c295143618e41988d3b16ea440c2aa860d0c220094055816f069e357c32f87b303460ddc10388c50c510d3e2aa80ab183a0d3a3eaca1b144a28e44ef85ed121223944a38787133a1f545008b8d1cbe14bc789919a8fab0d1c4ef8a1b147218e45e785ed11ca251c2cc860d0c2224f412c83c10faa357c51691651e26104c212884d111623823eac75f196d1e1e19881b516911b562e6841d15521ed42a181a306ee0234162911b13390d4e03f80a0869f1e1c5ba42f1805e28e407d8a1b144a18e436a898308c60bc44e581b106a614dc6708a491d6a15541a780ab1fd630748618fc900850d4e65f89ca85e303ec36a8463005e260c51c85490bda286c5128639146e23944a382f10a6e0d4c4ce913903520c4c7a187050e221c4c33087871402369c43c8cfe8f0f18448884353868e17b450d8a250c7223944a382b505560e2c6518acb14923ad470b862309fe141c54c8d5f18e61ecc3d885d11ed90bc62a485ed01f600bc50d8a25146e27c42e68c2d0c5e28b41a982ab0716328c3ea82ab0716328c15a85ed1c46300c4da83ab07820c340e7893d05e218340ab9093140115263f080fb005e286c5128639147215244e58cd514921e1c4ce8f5b183e1c146af85bb234a3b323c3c0fb005e286c51286390f0e1b2c5248cd50a9234ec2aa8b750156460269dc33121420e74591c2ad248d1e1e0178cd50a6e15244e58a3901f6286c51286390daa260c0d8846319c2292475a855501560d3c7f590c30f0d0d3e51c8b4f11ca251c6af8a2d22ca1ecc3d885d1100e21ec59184210de210041a7879c8f0f30743c34ceb8b1640e2670c0fb005e06c451c8a1b0b764284149839d185a1ec451687051e6933560178549139628e407d8cbf93e217343da89f1169e286c5128639152223944a3837f173a1ec44848dd722be324620b8ab79bbe2ec453448d188722cba2a4c02f01f6286c5128639192226742a488d122721b2c2d7849d13be286c51c8a2d0e4a357c1a3863911ca251c8b2841b16d2345c378874b203d2346468816d216915260178a3901f616ec65f89f1214215241c6871f044a2adc7914cbf8b7600bc6488a3901f60d4c5124a63877e32f21a9ca1b0c722a444ce890911ca251c789835313be1b2c531908499230d1c0178a3901f6286c512863911ca251c15a838b11a2357c51687b30cbe08fc8b28c2d098a174c7b64acb8b76177c8508c2d145a30741128373156f16ac91a47878b5e12b42d9801720861e1c37c8555156e1dea470c2190dda1bc43a484a291a308b41598cbd06e605cc3eac121183a44422a4cd5f0f6109de13b836e8a8f148c4d142039bca1e7203bc84f10da098c5d4402f8fc201dc10180fb0a92080c03b854701f600bc365820300ee1f5464288d1126623fc46d89d5143a27043838bcf0ce62efc7ad83811921234607d820300ee1f546428b411d522b5c72587c50f921d1c542893712292236297879c8fab01dc101802f0d9603ec2a480fb0a8e0d1c64285990faa24cc46d89d5143a1c1c5e78d570ce61f1420984250e9e1d34426888b0432128c37847d581f6151c64287c50f922d043a38753075624dc48088dd13ae19cc212880f077226b43dbc325026119ce389865f0af308fc3d94547a36e1f1203bc20301f600bc36580771442285c4ed8a350ce6271c31c8b41127e24144708092869318e45a0809381261f22098c2b1197d024e5e7891480ef04c410180fb005e1b2c2cc809311b224bc47e8a1113a6286463987c50f922d046de80770e8a0eac33989bf1a9e3ae46d289a9105a0dfc3d98705048208dc00b834913ea2dd45c68ca513221e6c0ae923a86930c944df8e650faa256c4c883151555039e3a28cb6812719cc0498131040600bc36587c50f9209b40738d9b0692151c47f88db144627044fb8d0d169e3c446de8c291cf213c474c8b2101c615a22a3cd9b0f920eac31c8a4916ea15e45a086391c962b5c3e48ea9122a261c4dd8f13194a058c86043499b361f143e4826d0a8e1f143e4826d075618e456b8e4b069215e691489ff0886329459780b503923f6a073c67304061f143e4826d07561d140498131005e366c14a85790f6e23fc46d8a23138241146868b4f1e220c946de8c291cf2139c2788b211d6e11ac0bf80e701ca) (q (ReplayFast.packedGroup 6 0x19fc0de91ee994743f4651841e89070e643a28e6d1446093c70386c7130200bc3b88773127a054c4e4894311c643f424189ff1c2a26cc150830d039e3a7c53b44838c92120c3d0893d02e216e40c986f50cfd3a7e1d6868f08660bba736c02f049e43f41cc87710ee624f432487a11a76310a703c24f17320e6451890fd005e1dc43b98b990dae192449e8d3b036e19fa69dc7050e461bd43d8811f0b7616d266ac1c11c011be632083f919f639b42b1439987322e645184399805e2e643e7824f1c0e1b1c66a89c50df20e6469d8a1e8df300bc5cc87cf09c2093c70386c719aa271437c8e9f1bc62d3c1bf926924ba1ec475b84c7135e0ebc1d68d3b18513ade4e289af0542452274fc06108a6423266ac02f049e1f3c37c8cd50c9212bc38186fb04261c1474f83ab0fa53a7e3d885bb24ee45c42da82a102220d6a703c6f917321b5c017824f24d21ed41bb90fd1c0e3a7c1f387d29d3f1e7c335926905aa47ba703c7b10e0a19fc0e191ee9a9316ec8f74a5786623c521ccc399005d1be637c824f005e43f452b87d29a7727ec5138bd1935e30cc4be4a5797fe0f3c2ef85db14ae12321ccc39919ad1be6017824f21fa018420f90a10b762e643e786f90d8e2f443e94d2f895e22625e8c3ab0f621c1466189af20320714905900523b6270252bc72317a11f3e1e587d28df31b5c0e087b10e0a406212bc4af1a5d093e5cc8a311732095c12786cfa35234ea12bcb9914622e643678a57049e00bc6a487730f9e1d143688a1f0df224f44e282570b6605c424146f98e8a1be44e28257942a18e482c8bad0392095a37cc5bb0f6a0ddc3b98745090624f40b885b90ca212b437c85eb029a271460f8e07132238be19881b505b9381e82c91ef03920ab48c14de5818e051a6a4ca571a91375619882d6975b45f45d689ae9a933354017424f973228c45cc824f14ae37543be805f1a9137560178dd51baf0f3c3e94dd59732093c6a4d1a9185633fa66accd50fa5093e5cc824f1461095e19282b105f1093e0178b990da21b3c52b8cd5143e1f4c3a28773127a35242d98f6b023e12b437a86f90086005c0d9828f04ae0fbc12781c9091f416450a424f849e123c2a64d498b76309c2dd87b506ee1fc48504cffa3be107a66ac3cd197f0f3c49e4399879a0e6449e4a5799aa2e6465f802f19fe352403087d30a0216e47958a569a9332148d483cb1a6634ee93487b09a6727244f789ff1366148c5d64cff973232fc8d486cf005e120c22990890ae214042c287d307963c0c2d98ce18b76479266acb99197e1ce400b80612372107a65fcb99005e12bc65f8ce11d3e33543a14ce1895e00bc3b8908099ab1de452c4cbf895e00bc0308a59194716e42ef812486d319241b44c338c7e29225ffc5b30aaa05cc8c6441f883e16ca5e8c649117d1526257854897331f6c0174b23983a0da2524c30d039e0a8469948bb862622ea119c9330466247a44ecc2d1aae2efc3838d85001a13141bb813b047e0db45ce821311161bb47ba86f08fa316a43e847d5949a1a32394d241145512360928bd08733183c0bb81730b72120c1cc448787ae32da237c9871fd2267a20fd18d0aa90dee01e8c32805f00bc0618a3282ab029c0aa40fb8c72080a061c0fb005e285401780c3145d0bc631c8aa714c21972061c02f143e03ec01786d10d9e118c17887d501861234394837b132e18e42378b23222a121c756855086f700bc07d86cf0da20bc43ea80c3091a1c1452d89970c72118c394893b11be240c524905d06f6155470b8ead02960fa44fd85b31e6216dc6d38d1f0c461bdc7a089c51b2e450c297889c86f71c144b0865f03560c5448188df1276296c09487ad13d60dec20f8a61068e202c77e886b07111ca60f785dd14e61ca46428bff1732264a5ffc46f132d123606187d501f600bc3678017091a32145ff8a1f132e2c8e13f846f1c2e2c8a237c27f08de27aa5ffc02f091a03ec64280c30faa0bc436885dd143e0dec13f899705d211be49d88df12062584513831508de1f12246c02f091a287a5ccc95d062a236c47f89330b76177453989e70462026c5ca85431c82377c20f87ff173a007c0c180ee891b1234178802f231612b4605879f18a50dee49d88df1206265c4b089eb138a0c5404d829d0f3a080c16485270a5206ac1bd87ef14c2201c2e58542891b0bc453985e10bba16ec31c80c30faa03ec01786d107460a3c4cb89eb1c421232565c987062a2542246c93b1206265c4b089eb062a026c5ca879b0406150c0d18a6104ae2e8c11289c4818700bc517802f143e03ec01786d10d9e0bc43ea80c3091a16141f48f68891b00bc07d86d10d9e0bc43ea80c3144e265c31c848d13d61774524854c891b240c46f893b0c7233d42f683e908de373418489ae81870cf40618391074600dc2f084ad002e137c246922f07ea3462061c0c315961614591c3e90f892b2e0618639067a0084565872714b6062c087810d014e04fc05a89eb14921a24721843913f6124c57c851e9597005c3df86390bc229cc14790590d12072421c820709260644780851f09f61bfa061c9971206237c49d863908c61d443a98acb0b1616144f583e913f645f45cc8d911c861efc3828a5b0cbe417409481ab14c229b40618a4695971d4c3a88745132e240c46f893b0c720cf401084631596) (ReplayFast.packedGroup 6 0x2df65be893ca55f140c283869c98f726444fa89a918f6256a4b7c1a912dd1c7e112871f0df94ab695188c5152a1a7a953d2a718f14aae5da89f8a5530e3465e52a78c9e4192944c69f03ce065c94452a593ca27d450d915b1a714a8e351827d0d394a8628084fd0d394a7e34f85050d454a5e50f8a27252b18fc37647b98e3219243dc52938c9208943918700a50b4a0433b84d10085151e2a389a494df0a6c53752818cfa094c33b525f86862062832c7d901853f260d4820281871f8c06190651f9217b492f51ed946217348f6527f8e0a49f651887b3156b27141be89968187030c8328fc90c221834194893d078e2ad2832d21320ca46c43f1928e9e833d044f3527991ba240449b87f6a4bb236447e892f0fed495e4cd89b30536266c4d98965249f0c1c5fd506581860cfc66487df2426451c3f19064a3630efc19491b103363182925c3bf0261491614581df041d48ee5118a190c722aa213bc27706e548d63838994a44f035449e52258f6a1ecc394870722ed484e1598c52a3cb15c42ba845323c9484624c849709a6147a571c33b15c5482e366920386862b8a8f9c6c50672408a8f2cf031fbd41968328a1ea3c313f42dc51df8bc629cc57b88109d9315c44a085ae95cb034c57240c381862ebe3f189fa81871f8c76489eb066a1e8c06182ab07160b5c0468baf0dd147763ef92449d931f648ee89eb0f46030c8ef8a1f135e28547648996a3bf0ca458480b51c8628ca8eec7e30fb243043ec8a330f46030c33483ab1d1e226c090872290470d044115043a08628c2893c2a30fdd05b61558651045a4774893875d127a048c1b9816d204947763af822b224d2a3e243893d235e3b2a3a1c743210a2a3a65cc72d19711cfe01f803d0e7d476e01e81c5153d475e33f80170cf146c615782f89f9b11247e651ad8ffa2e7400e81a503f546962e7919d830618ba8a4c3d91d97048c44d49118b1e1b344884ec98a46400a551c9f11472357c5de4433818e10ca061cecb154627b44fe8a211332467451b80c31d9218dc31c863f142e28a48a4918514693b26551919d146e27f44e38ecb1332450476489ed0a4628d46a785cd1362467e18e911aa33b2a8c2d851858b9a40ec7da51498e4206f48a490fd0cfd2aee3248aba95473b2c83d87d91545446e88d879c9d97461476550fb865643ea8cbc639142946363f189c4a30b1f8c4e28cb10fc61f7c7288a3085e3388417844d789ae147a8c1c52d0f393b2e4f68ecb138d431604e85cf0a7d3b2e7288eca8917002c24546f98f2e1be2402c74f100919a63e091428ccf19a43335095873e4252818c52521890e561ca9030a2570bb406380c522553ac66cd8eb097b3366c5ec500b9b36402a659d009196511a60368468a2eb193c8ba509d839e42726d0c2b51b4146068cf8d8287c301041f051798a9646728b4c2b32361446631f91189f1716f47c550898c1e42220aac5df02a9121e3b98486a2cb0a7491d4bd78c9e2f5a834c64720d135b63258d6ca0630aa48184d678ca2359a39bc64b0e6d434e18e91ac8ad7140c2b55015855a434a7b9c4b91ee52f363238bcc827b05a409e425584aa40526ecc33d1bb138f63908e3c8e971d2c0e8822e86d31c641b4515f80f60b427e4c7df1f9145263248721227306f433c4fbd88723ef2894d17d13f625841f486e69f933f2419a833f0fb2422e3f191929f933f2412790230fc6422c518511b98320d225e0c52f1781408e0de9022a1ef1f6459f50c1946609fc5da509783460b72849c34310453f7e2d98fdf0b713f263ec87e31f920cd419f91929f933f2483cc7e3143d3f263f18a310fc63f2483c508b8fc641e64f5906b8b9a47ba7e4caa30fc6093c3d585830c3e41927d0c2a918a52a8e3f18a3313f617e4543c61f1ed11e9609f80ae86930a643cd8a8705ad093e12787df06923e8450f4349849e1f6412783491546465a1a4c24f0fb2093c5518fa120f2093c3d28fc9049e3e8455183490d9a1f648c94349a0d63e845188fa1142a3e844e28a3311be240c49d89d907d20d223d2d06b0f4941e63669192a0cb46a48328a148f4b1e9483c4ff980c2493a3d2c24f0d9a3e843d28ff8a10b13743a1507995463e848c950198c96316a335d2571435199e335866720312a8e83590791f422a8c9398a32954743ac55150799546192462d4919855a24627f5cfeb13891e963d28f9ca0d71f64127506593d6164c4ec505f883a277a551cfa1154628c2821c9fb175e27aa551cfa11546093c80fc7d914652a8e7d0861f15453fe64fd89eb13b20fa45f64aa3942a2a8c5134feb8f823f761f48d5c9f1302a419d858d1f113f262bf8f9c9db33b644b94f9d9f3a15d27d0c7e3049d35566aa89b89f3b15c44a08dc29eeb28043a389f89ed741844ce4f47a2c6286a7a0c9e90e8e27c279fc3051331370e2d78dc30b713cc61e687d2849f093c5cc8a2e8e6f1cdc795c1bb0cfd120e50f917d144e120c4cb4f158a0212ca583cb070f7d3b360e192029d6f32a43df4e9f87b61f4a127c24f0fae00ba736c4c51f4138ce4c886391325381e19080d8968b0a748f78e331689328e030805f0ef9120e31f8d9687331414845424f87322e6412790fd0c9628c49348e0687330e645cc84831cda1df402f824f21fa107c2ed84b3194539b61cc850100c23d52703c7b10e0a))) (q (q (ReplayFast.packedGroup 6 0x1f6430780ff0da233ac4428555245e3c0491f8d63092a0f341448281055a315234fc6bb03c2193c34f4b5b945618ec50c4b29898a12fc31646d1910a185407f86d1081e45e488a85511ab63fb423c8ca922ea1efc490cc8523651b4630980ff113a22142aa84b3245d125636880230929227601f8427086d221630a8613127a221415587d707ae17b42cc90ed190a366c5138a31113a2852442c8850c261854490488581fe109c020803f1109248685a877681ff1f6c07f441f838a380207fc0ff0c3e107a3eacbf912f912362dd8b7488bf1dc42578a98883f2d7407f8c430fae117c3ea8771127a28c407f848d083e3e742c0824f1652192469d8920965348846a48e808fab117c6218b5d01fe335c1e7893d14b2478c57c445f98861f5c246841f08be1f5451889d90e8a093c4e289fb132e47bc8a98b47253a371c7ad8637142a18945ad445f88be107c5ae8dd7127914867ad8c1f0e0a16ec37d85b3095a48ca22fc0ff091a29642ed845f0a422ca2621c41f01fe429c1e292a896bb107c07f85a78ee63cc220fc7db0c2a184c49e89d90bda183c3ec87d501fe1f5c51887731886123420f8b750b7642842d387b1043e1c1437f441f881e27ec1198b5d194a107c05a8b33135d310e30a8613188624f2636c2b10601310e07f861317c61f5c51889c50ee618548dd8705246d2f8e30a8613090e24f23eac48d143d107e2218ca51cbe2e342358db7010a031c3cb84e70fa903fe07f85bb0bba107c80c91f0883f03fc2ee85bb083e1b243ed91ee8d931f6c518441f81fe17742dd87db1462451c8f442178a162f8a09ec5bb23e903fe3ed80fe820b192c0dd867881ff03fc24686c90b5e25042d981051d9215ec2c08171127a3c0c28087ce820b03fc36485b3022216bc24687d90fae321c20f91791d1248c469484cd0f9e13842a891230b2a085c8ff8333004e04f40824217938a26bc621893b1206237c5138a3113f631b48f785d10bf6085410b85d30fed107e24686c90b5e16cc07f8c87083e328c9654c87878a048409182b3127a12a48084a8d95ee010c3df82510cf103fe24686c90b5e25042d9806300be34a41e680ff1d9215ec2c08cd71e0609f413c841f02030abc649894881ff1b242d780631a52017c20f86c90b5e018c69487d916ea0f343ed85b3091a04841138c870c9615542a692851d5a1b5c08080ff05120fec5468d6d0501321e3ed80630fae28c402f902d0eed1b263ed86c8950702a416e42918522084412987948eef0acc49e8227235e0db2364c6c9150616ec2ee8777146240648f74c438542287c49d890311be27ec4ec8a27146231b4652863f042a03148c1919a95071b243bb8a83222a123487e87d7188531b65189165132d310e6ad873f0c962482541c7770d92155491786130c9612cc3d084d118851dde8a386c9a42a1b2430a848d0eee103c88a8a830a9332142a44a839fda3adc6ad47778d921f643078b750fae46a493e46c98d9231e43cf8065044e0db41bb87d7235628c2364c613235d15268d486c8891b31b424685490c1e1ddc6978b150c9a29642d98bff02e64b3c9564777891a31b430792b90a931dac326860f25621524541893c891b31b430787770c8e12343b086a919ae2d7c86e92ac891b1ddc3238c6d0c1e12348a38c872142177467091e12502370c2a2857499c331b43bb848d0eea451c3078c870d2a42242d58fde990f191c3d085af24624b42246c7770c8e1e84636860f19c2321c2ef85db091a07748684c8799ae183c2d785b3259a2ffc0b9893d259e4b123bbc7db0eed2a6e50c899b1e8626023bbd21515361ddc636860f0b5e16cc744841f02e2193c2ba85811e2a01043d082ad1cb12a6e3bb8c6d190e183c795477798da321c3078ce10eea193c3bb90a115360f6490c4a9b8eea2a6c95147778b66048c3bb4ce18c1e31f2643d21518da183c2d785b31d12321c670869524da33fa670c60f2595321e30785b32562048c49e877518f931b66708c6d257634bc6708c8725762c543b5864d14b22ffc22d92cf0d394aee670876b0c26185422d8b8498db33846438c6d2573488458a8bff1a5f1dac58a864d214234bc83b8cbe98db1f6c309861519c2193403287d908b631b49514ce18fb61f5c96486470f4233849638c8723c216bc2dc85df024a018422d81990d45478632392a11a5219dc39f9284a1bb018495d4f2b8fa641dc1e7893d258a3d52670d2c90c8e1aa496792d3214233843828f2a99c31774670448d8fb21f4c95c8199091a04948f090dca5a74b2496786470f424b1c64385af17fe1f4c968c1931e2a134433f52cf8cde005a966c5af00c6017c694841ea5931f6c96452b980c24ae2964d215259141de1e69076a5934b1c2d78e89093a321c3eb92c90e8a4b2e5ff87d2a59346a451386eb0c76285290ac5bb2429321e90992c718fa1dd47ef8123190d4b1e3098615190d4b1632792a0a587048c7ef4c5983123162960ca29142e1c1c51a52bf9b8612cc7ef803f20e94af60f086a4a5771f4c95cc1731fbd412e183904a9fc70ac4876446188c2484278fcfe31e3d0d3e2c6903901520cec1a7858d067628f400b87aaa56f1ce400b500f8ede403a95ac76d04ad4ace3b78702a51327146be89ae990f24f422d8c8691470cec45147778c9e0acc49e91af0eee4a22958c3d720ed) (ReplayFast.packedGroup 6 0x1da449e43d988f6087c24487db00ca1f5c1ec8921135e27ec13a917d1276289c4e2890311be47ac3238a8f061a1cfc4be4a8f85423ecc32187b50f622d3c2fd837f0e1a1d0a39fc6af18823c848f0873f09b63d12490c7db20d523864d2830913190f6623d821f091202cc63e877511c20e2c15583d9127923863ed89fb0fb622164428a26913b26bc1848996910b1734291853f0012265c3d884871da626bc14d8e21013a1c343878fb31093201c32187ee8fab1f5c5184769855e0f640f48c928e87201c5ce87ef0bee031477f46d182360d622d3c40f03861a021ecc12307b20dba230cc8508c1112e22585a68c27048457b460f83c643422fbc80f14d203147f345a78bee34e2243c01500223ebc47c43d784321bc213ec41d0a8109e64ed841d142d09ce3c69110816712242d387db01650406323907081671224080827300c64afc059427380ca04043eb848920ee2714798827300c6017c13e8745049e27ac5188a27143e26bc424863f1ca2265c56c87d482031f6c1eb860f00be018c4fd8cd704fa09e408083d700ca183c24387d70c2627ec66b8745091227ac49d890311be28c413a8a27135e18fc424864b15e6265c14d879d0f6a1ec463b83830e1a2eea309c3d709124ac430789f719ae1da450f460f8fb6019424487d70c261b446638743049e183c32491851461183e24486130da2156430789c48fa328ac31f8d328e871f6c3a1477785423d3a3a1c21f0c26122436880650fae287c92187731d3e28542ac863908c11b4624483d70da21da43e946d18fae184c243821f144e287c5818523068e24ec51882751b5a1ed45ed87b11ec20af438690aa8c2b2a7c0e080428bf717ec7b74613891241da307ca27143e18fc02f806300ca2eb42418e9f07b609f42d4c2a905f2381c18044898c2a184c244893c8a430044641448f8c9a1ae480744898c1e1f6c4fd821f04b217b40f2847b8fae1b220f2c5cd0a4631cc5ed8d39093e3a8c316862f09c60792219cd390866127a230cbad1389087e0328cc683cb055c06f8c2e83671aec95e40658fb601920aac0ed121504963bb85b881ff1acc5cc40b387b6079463640ad865600849224065824a187c0928065015a117c12540ad8fb203fc10f806508f6109c09287d70b5245241a680b3007a28bc0aa80ad0365055609280ff043e16a41a687d72292019423d858b1d4a05520d9c4270166093c215840f143e14843a2848f039228c48fa84610b7606cc244855088c335d44e28d3f039e25f20d9c1b3051e082a059c0b31add0556127842b084e103c2c5815508c2010c0108a1f0a421d1450a863923ce19840d4897c8a431944681870520ba26444df8521143116a603281250b4e24f223dc0ff084e10ac0928d2f162a19343b58a5920e64ab476b8b8480cb049410f840f01fe10ac23d87d717c6185430980650ee648dc3828a1f20ba26444df8f5b143111ee30a86130ed62e14032847b0da1087e10f861f02490a0650c8b311445087e10f82810fa110de50f91970d110e4e4ff8965133626cc18a8be68503049422f8a8e849701842578f54843f049430f8393043e049403287730ca222d210fc24b0c1e049407f8281086e33ac1bd8555245e12b47808d630086107c30a8613024a03fc3ec8495127a087c32882ad24a110de21b80648a931b1c85f4437824a092c2aa808d01fe15342c587d90fae152432487a1053210dc8008c69032619f436385a92302265c44e8cf88a9304943b980ff0fae185430985488d3f4964829894c8a9315342c585551d5a152421b4281850201922d4c999138e28d44d8904b12c5152601e8743246d0a06092876b0c9a03fc3ec854d14ea221434f81991a6d092e3098a8f024b03fc470842b04960a042d4923f084e04942078548824b17742d985af242e0492470c5a920321f5c8dc87d70502092c5ff87d30e8a28c4513884996d228522d4c0ff0b5210ac3eb91b905021f5c07f85a90856103c490824b0b5e16a469484fd01fe1f5c918842b0e72005c20782810d3a18dc8d9477789fa3f7a2d4c2810fa2092c1c9c39301fd12ce19e8d248727238474042818502092c07f8393084e12cc850854b226912ce07f84270b5216ba1c9c28109664284155839304420f141b644b384960a042d784b3008216a678a8c7c896716cc09185af0aaa1dec25487768503451c90a824b0b6604842d780ff086e48c463e424b8fb228bc07f82810856183c25985bb2142177412585a90c96071462292810cfe1b1c35687050f622dec51545a98b524284155839304ee0192125c24b09661f462ee813c849712cc2d485db214203fc140842b078a49243e8824704961e7c33f44b381fe0a04215860f1cde15542c584b306f6351c3eb8ab5245e2d7459988490c964a12424c6c71aea2f444fc89c3143a257c4d6897b054221225e8ca1f13f62f444e24b7b93fe288c4d989811866272255ac4b30c2a184c3bbc38b0eed227655a8a3089670a0407f842b0aaa39bc2c58ead0b6e184c07f889d09652d7635691e0910b1ab45b9818f20d10a063ec8281145d04967248ca902490a063e6921505011b463278b7a85031854309893d01fe1b44675860f1a8e2ccc44287d72352183c07f86d10c2a0a048bc91150aa23fb4156847905b632ec8ba81a3036a197c4e28a1113ea26a452489768503)) (q (ReplayFast.packedGroup 6 0x29041e48a948187008419e81dd222d022e19e80210402022c0df80c30b160a22045c08b067a1154046867b02fe030c2c5858f0b0a0fc4365802f08f612564f789ff141a16f45a9447b983618bc50485ef13f50fc622a808d036a022c19e867b05ba0fc46ec44558186162c2c28773208506fe045833d014a062c33d416f867a008423d40c381160cf401084b3031205bc2d8808b219e06fc2d88021067a022c08580a90b52125403280c3005e115414780430a2a12a490f849a88ab06fc0458021067a042c0548065018600bc23d41bf8b52008435d84550932145402181bf051e376224ac495011612cc0bf8021067a042c054808d0c3a158419e8021052a11ee23d820e8c3b1b2c2b0c1fd0dea14144f089e30ac23f522d8c08b00420cf408580a9011a16c46bc850309f21b2c35d86cd005e124c207861c8deb14143178c1b13dd18764f585410a4a28222d8c08b09660624010833d02df06d40b7893c892b022c010833d021602a42d4828881f318740328622811703e424a81d90b520a2404545a9867a02941b0c18b1a31022e24a80d101f20cf4010808b055a06d40b7893d08a6124c28a90c305a9022e24a81d901161b1c1b086cd01a60344365833d004206d40b7893d0fca185c8464495892a022c366802f0d9602d40fe402f80ca00ba282c4d30b6214fa269c5250a4627ca144c1b5055a0e84899408b892a03e419e80210512018406881892046022c73b428981f20cf401085a909a60a2449e84530a090a2614481b51bb116a607c833d004202a40da9023165624f428284531c05125619e8021040103e619e802101f2080635d903483fb28247db89fa81f303e42c280f5067a1bd43c982dd04020f1460183fb224605c40fe85a884031bd419e80f50b16161407c80210ef21e4c3eb87db05ba019440683fb04020a2424a8c1b138a221449e87750fa2287a442c06513d647a486c84f90a062e3c887449593de27fc50685bd0bde1252406c3cf0796036a3c9c6f500ca16142c580b506ee0e843be89ff1f6e28323becc1b0f691de636390228deb02d42c585850dea1dce19e8769852a1d9e365847b1ba51bd64fd89eb0a460fa42b245b1983616f450644d3867a008468c8499092e062c26985a7a186441c021450581b606d40ed820c80bb0c5414f805c892b2f847ea862d081e3ef2244c1a30c3618dc330414981560cec2c68149021d120e3cf879288f306743cf8c510dfa13443814461933e3d6c4c2445f83921a9221bce3b0bf628020acc15902ae0bb21ecc6430f390f5e7b983d687330ee46f2427993e2417c50d424b84f227b20cfc11b05a105ce3b98e9e827b1c343878806824b191c62d40658fb21f6c0328a2e81671cbc3ca4065816612240cf81250732335c1e5819f091204f456a80b501661f5c032812507321f6c66b83ab203227144cb8b45028e26ca09ec0b30912049403084fd1ea90196244819f024a02cc1cc87db0fae01940b984af14b21de48429080816701943eb8125033e02cc244813d09060f548668f050ece140428284fb0b5e16e456a85710242034c2f5859709b214248668745055e12542d381c9007104f6092848908c204f403287d7024a067c24483c519ae3c143b385010c9616bc2dc8af30b7604844cb85eb096a27ac50f8a311276289c48189af11be18fc3da829b0f3a31dc1c18bba8377191c354869c827b049422f87d7024a067c03283c519ae331c3b39242824b12240cf8125016624f43eb9149086e1f6c0dd8ae102e216cc80c813c843f103c2a141bb833e1224059893d024a1f5c8a4821f086e0f3c3ed8cd704960f64324824f18b604f42d984b702e2047c25686f50aea010c23c81bb0d0110de0cf812500ca1f5c2448eef016624f48a4821f079e1f6c12583d919ae1d1478b8437087242245708495095a05c42d985bb0bd6053c0a68e2f23e90f6603285971f39092e068824b08ba2b52125c0d11ebd087e24480b30ed204960cf8489016624f40928cd707b205cc323824b0fae087c3ed8c5b23da265a0b9c7d7043e1f6c921412582ee05cc0928ad487b31f6c3be424b891202cc961893c833f12240cf83d9049616c23bac327019e2daa2d8d0bb00ca067c1ec87d70b621b2424480b3198e19243b4824f230916c63eb83d9033e019405984890eea16c41e587db0fa61d144fd8a1f13d6121c7e68b03138a28c42e68fb5169e3b4c60f87b50f620dfc2638035173a21fc442899108462b9c05a880c910b18e455b47758eea01941ec87db143e27143e8ca150c722eb23bac19f016612243b4ccbf162916c658a83dd87ba24f2241c3d51f564a2a230c77118f90f661e2819f1d9602cc7d5893c833f16c43eb83d9033e1f6c4fd8461143e01943ed89c513d6148c36484830e52378c8f78bdb06ee1cfe18e82a91239120e31f8275233e120a230c19f07b212243ed83cb0fa6328c3eb8461143e12243e981c90e8a0194932926b19b5169e642868b143d118615783cb1f4630c20cfd0bb07b212240cf824f0fae01943ed846088f7063c6ec446193d62714291847b135e118413a893b144e240c46f8885151e1ec429e87050b4e330a23dc7d11445067e85d80650fae331c36487db0b9a0f14032888514aa04840cf91e887b31f5c05984890fb6087c23d83d90f9e1dd439f89c51ca2265c63192428e7f) (ReplayFast.packedGroup 6 0x482c4f5848f141216f42c3925f1c01123e2c3925f20ca3e7400b8899091e24f27d7c2b513d625843ef8a3124d2378450492a723dd0fc61f889fa9f5b019459f4fab802e1b4a7bbd0a10a9a154488a84270ef51ce63f1801786723ddc3ef87391f56005c03287df23521ba486089fb1856405a7d5cf770672019458d90c113f52c6e2bf8b1a9d3f019451943399eee1ae41a18f870b12009474f833920693a7e7bb8f870b1215fc35c8e9f03c63ddc7c3857f0d7216241a18e9f03921f8c4cb8fab135e0c1c4b04fab8afe26bc4b08055017e27ea2b5c5af096e15ac7d0d0e30d492b6656c89a49f0f0cfc7c343438b1a0d0c7c34f9d8b0e03447e94a4f949e2c9a7c8c7e3135d3dde3f191dc947f0ce451f47718ee248b270fce1f13e105e62b8857702f2352c3108f6f89fe1bea54ec64b15393d7e0ee8abc9eab3d1c8e94d479a8e0bea5b5c93d019e0f245b54d559aaa27c27a2cddb100d3ce621c845e9e67050c7fd819d06dd293e2c186b708ae293c2838dc286e70aac1cb8f9706e604fc6434f3183d22f1265cc6bf1971137e4be84df12da1f6c0d844df9b060efc1818969062a252c1578db912e6137c4ba90cb016a3eda26fc0651306360c4b481b112da0efc181831512960abc6dc89730bf2137c65e897b183201944c18cf512f130660f482f889bf30640328d8312d206c44b683bf06060c544a582af1b7225f43d18377216a0e444c08f2309be1eca311c3f30f29137e38284df095a13344bd870712ee2f34325802f0ced137e38280650b5e16dc25b862309f2141c1b284df0dfe10b4795c97b0e0e25da791cf9912e130664be85bb0fc2260460c896900ca06c44b68d83055e0efc4be87e113020c0c18a894b1b7225cc4c188ed1e46176c84889709e47360c4b48065036225b41df82af1c4604844be85bb13060c0c18a894b1b7225cc2fc804305263ccc1fd4a438b0a290a14bc2af07f60a5c122836c852f0abc14b826f06d93c8619b91608227044c1ab4d8b931a362c2fc8065133931f663e8570986f191c61b4f09814a0c8416b447788ee3c2278ac7a505ad3c1605a8fba9e0316c416a4ef98d72480a77bc2b11ddf0c9476bc1e30d6a3ade75b8cae9d930c7c86f8eb78c9e37d2752c32b21e93a7e3278daa814703b4077807901451a5e0c786970cf13a4615583729d031bf4280870094cf1db453344d18dfa1c0c26884b089fb13f43814d3d8ac6159c2f78d3c9cef13642a943d187a23e42737c0a7029e1542085c58d067602a40854e598b1a3ce271dc135185d387e2de8a0e9c1b0cfc6648e0d19be265a706d2a71c022822703c5f31411380e5ee836e9c0327646458a149bcb42d41b74de38536493a0c6c64716e619e426d9020828b05140c64dd9845a3c8a6ebc75307661f1a6e4c6411b91152621585489b8f05ac0a84dc38aee15bc2b84d6f8c8e1ab46b6d2af2545358e2f98d4e9abf1ec451c4d5ba01223626a4ca3114123e4c4f54d3f87860db269dc967061e26d269bc2ad217934ce4d7830f12c134be2bd857508ae165a692d2711465348e35a829504111bd61988d7721861bd268cc6b503ba33e2265c7590c9a1c743ca84cb0df52c8e0f186b519f12be629b914e91332be4257860d0b5e050c3b6864d1a4622645918a5b210933e63268ef899c31f1451b4cd79d1216bc25b80f91f5a136c95a4cc793760a844d24cc5864236e2661c74514a12dbe65d900a8abb353c2ae8dae96d342846754a9587f239041fe85409483183c5b481e314822a540bb8b6e8dc31b842ce4cbf8022004c02a88f099771f1413687c899531ae40264ca38d8e2c72649c4db0a99321e1558397216e40aa63ecd79242131b62ea8c518e1a1ec2621c2cb058e04dc1218f7698832ca429e44ef96821d44277868e94931e6c3cb8bf90f864512322c7210c921912300c30d039e35f41d683af054218048968a48987b073c186868b0f320bbc17581630c821a3c61e80bf018a33ec5348e911c1930ce70f879c98631abc32386a29807386c617862e90ab170442a4bff8d5a1a925f6c03d044a423a1ecc52d07b12f9e6de8c73084a39e46c4880e97c727c42e68a3897a303445be4bbb8c9e1a722b7c56f02f24a8a5d6c0990a7d2e660f48f0e82931f7c0a44b8f8fc628225c2ce1d1c9a03448714b7b8f360c541644b6983c61abc323929f0c1e0ac46558d6d244d2d7604680a90a7e27c25a2c06516571f6c5044455925601944a344118a4a3e543d8853d048604dc2638b9d0ff200d4410887f115e10445a2809f057a2cac22a879c968b000c03e8f4f08451046292853d098e107420887151656027c03e807b0f3a1b848184b2b9c4229a256cc5f90bde26d403289a6829316340a4834f220640e426c85e895ab2a3c0328a58956b45c44d947d19c760194269c7d109a62782550cd7313652a3e6af8a3894b3280c5068707140d248669e89f2910b277420e8a18901b2ef44f847d189a633123c9c5f3134d187630e80d68eeb0e6c60a47738b76405a37ad2470085170e2bf85c28c3b01840bc845d1e19170e77b8aa08b63071402145a9887a110452545618b864672254c3fd089911ee60d8a0d0b7a27ba22acf3d0c861c521f8c5ef143e2fb448889d885130a247d08a2685130aa419790570dd108063fd88890a46127c2b18c830006113a0dfc647165a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc0c2883d112907f6063858b13d60fc44d7855922fa17ec13a830508c6037449d890311be28cc1f48d4f1a7227140fe843b132e0a6c862844b0b96120c2828c95088a06142fb88328a0b24ec4818c2f1c11120e1db8d110f95112e69c8be10c5e18b46d3818509c620cc440844e88770e4419982ab1e0e2d940d1808d014a14fc2dd87dd0876289c3828af717a628520fec55907d20fc44d78a331a9e2714063858b13d600ec5178d3903fa03148be85fb04ea118c06e893b1206237c2258449149a120c4cb808b1e0e25f40d18c3d03ee1d4c74d44838ab20fa4519893b1206237c14d90c522560edc4078c2f112236cc51d43f1818e162c4f581fd016a0c142ac917d064e0fc404589970fae28cc1f48b4d1a723f6c0f18a1f19ea289c24189c5072221d4671867b02fe062c31785bb0fb9120e6248d9687e30c9c063858b13d607f405a83050ab22c241f882a90fae464a0fec5591c863a7c0fe43f185f60f2c51983e907e110963cf819b05f90c16063858b0ab20374182833b80ca1412182c03b0fc909d601d8a2f061a0c244be808b132d079665d81e4818f00ec517855901ba24ec48188df13b2164429b827512fa0524186833b1462031c0328a3307d2353c5da8c9f197627145f3830524f6265c14d81a50595031e2ac80dd1276237c50481fd0bde36fc2e08a5d018e31cc3da862f0486364a19dc97d007628bc18682df0a6e15643d687d714660fa46a789c524f60cec4cb4399861a30f484e8bb9018e1e5c3cc8f2f1896344461d414993b2156406e893b1206237c1cc8a1f22a605221ccc9af064e15641cc8a3300ca28240fe80b516122ccc4e289971cc21f521ccc5f9064e0fc405a839887e32c2482491ca873317e43e285690e8a10e45eb4275807615642c88179025628cc1f48275135e078c5a68c4d1fb60d0605a87c50e8a33c42414275825628cc5b1827505be156409583e9146614dc01d8a2f138a49ec4cb830906770a6c1cc803b145e265c06e893b120632ec1829255059608fc197838910ce21ac407883b1cb90cbe09a813b0c5d0c1665d8e87060a04e45f743058142206c40f880f106e397213ac55902560fa451989d9007628bc06e893b1206237c6398c9f1976353c6de8e79138a49ec4cb8309053608161c18ce90f6504ae0bc89d90ab2037449d88df00ca282429585ef0fae28c42e08275040a29743da859f03fa18bc121812b1056109213ac065141226bc69383cb138a437c7308996840b17042f7852b18e61ed42fd8dbf0c5e0dfc6c9417993b2454c50f855901ba24ec48188df02933f5c504806514660fa42ac8b8d1cbe15a43cb852f16821a343348cbb1512058c641403b8fbe00ea085cfd713f500ee13a803b20ca28244f58a310b8a149406e893b1206237c208853e8077081401d82750b1a0d043ec8a330f5605e436291cb24264a3a06dc065141100ee01d820501b60ab40548a3e81b70cec2c68027181e042c0b5814901b508162c68205060a28f44cb4305856a163419787ab04ea1f6451981790d8a0c148e542058fb2163419787ab02f209d401d820513f643f4504852b1466180c8ab432d8152471a102c0d30b8505e62c6803b04ea0d043ec8a330fbe39643698179014e062c2a8810f0bbe053c1028a090f4e17cc5ee4179807609d436983410b1a05e405485a71cee40e20bcc03b04ea0cb40bc8c52865b28c47d58289a3522974504417984ea00ec2c687d9132e0a241f8879f065a05e42a68e890bd23fdc37d45e99a963bcc2b841798bd2133c26e86fb0efe05e2196c275007616343ec82891466484c4e28cc306590fc650f8a150c7227644fd90c1168e400c3a2852b1412484c196c79f049e22a445a9066851326bc15887a1146228542c68651144e46a478f403b84ea0d0401d8a0900ca41941a78289135e0cb48c98305877e0abc17c8c61039219448aa42898076282413a90650682228450a834f132e287c2c78289053618e41828dd0851324444be403b8076208c50a403b8fbe28c41448275143e00ec4d7829b1276240c46f8639122225f418281a9058e0e0c1c2879d1f023d12144c7d91466265c01d89af0be6353c4e282ab212a1664144819107163a4469f812685133c1c926403b807628543ec83f10512265a247cbc515de36e21f8c27507e20ad41a08a33091e27ec3019193077e0abc17c81c90ada4552247c34101a62c248c943f184ea0cb44f5848f07e109d666b8ae3132e0cec45182750b1a0d0c5758027142a0a247c44cd786821f7c571864f0b1a2bac1a188a5004e25f43d582751df2335c13a87d907d218bc0bf8f9c99af28c42dd85c11412153466b92b69f3b2bac50a81a904ea1f641f489fb021a02d46fe85649df328c43ec827507d209d43ec8a330686163457588a5142a276420d8027056a472c49d88df1e26345c53688351df203740bf8185021a054c63080da9df3103c87c862e97ab0144029875495c71f7c518827513f627ac7da8ae3142a10746bd89d895c71f7c4f58275146227ec3558647230914164f58a091462170449d890311be1044282427595b61f6413a4adb8d6e193c52742758b0e2f5456d802702921f7c4ec89eb17aa09d42c38adb15c61aac50a841d004e0cec29e85430f2e023408783f505ba068c5544bd59df228cc89791ca913343bc5ea448f9f5e) (q (ReplayFast.packedGroup 6 0xddc2d68ae193862ab638389be8b5b0aac23ec22706d9060648090ac8267012402785fd155a1f145f3874d0e26284a064c7ad0e0a35440648463030204cc2d6830502b611f454745ad8d6a0a5464d8ae088fb16b470441eb8e221c34509415b8fb63542099c1810f5a32bc0998a8f03d61f4a099c47d056232bc09980d50602078c79586990872060406482b101aa0c040e482fb06063544382815b191e320a0adc01903f23f04239413382b632bc23e82b108b210e40648d510f5a07a449e830105f2096405a8cd901a60c0c35886b519064b04795801921ae11cc0768e9509862c7c099415b995e11f41588459087203246a887ad189607a449e830105f2096405a8cd901a60c0c35886b519064b04795801921ae11cc58b87c901da130c0ad813382663062625c2b1195e035417d832908fa11643d687c90bda3a6c9618c4a9d371eb496082b1195e035418081e31e5603240e487c1191e2b9c6418cc521aa06c47ac4cafa1de11f2570c6b503c61a9223ec18117ad09c665d8c1883030ac43d68d5121c6060470480d50ec22a3c3a290f10d362b846768a5883031eb474d8d50819337447768dd1030210e46578e0901ba0b7c3d68fd514b2019454785f9162215a42b18011010a11f40b180c90a5a0fe44124181887237446578e090f5a09c41828f2b19063f548e68a5900ca2a3c2fc8d3918e615a42b181811b36004404287970a5a1c4c3888d0b006a481c3304eed9aa21acc64e4e9b8e8a1d845da8a8e995f2c4c6a844818a320fac3ca42718e0a354419281e321460ac43598caf218e05dc49e90e304e249140d984810f2939de01291169c1f1c1c3888901126e237448a89c29a9717042f98c73197618bc7d48c189a0f18449074ad594221c1c50e44e38b8a10420c0ca130e1a1c3c49788d90f5a31cc01a8b9d112a060428984e3163e3f5456a4181925e23f450987ad0c5a18cc2e0818114b201945478f851769336622c80d516f9335e2bb857101a2193c6b64bd188b22f4264ac7db151d20e62fc87c91976386c6de8f7118e630622d6c5f91b3631cc6de88391c3616b241cc5f90992366c3e285d30b5a1d34590843f11ba284c2b487130ff23a6441c80e3115116b63e28cbb0f921eb460c8d0d1f520ee40b18633154215a465284670b5a284c46c8a11137e1c3c09e8a6d1a4e2b3442b8eed1e5516b6383871311ba16b260cc48f14261c4c93c448f8e1e1c1c92e43058606341c7958d4b19ae4b041868aa105520c1460c8d071e56335c960830d15420f2c54783ab091e2c44704448f9a0e32546a58f2b19ae4b041868aa11e620c166a58d071e56335c960830d15420aa464a8303091e46a43ed8d071c1232146a582b5151e33646fa8305090e148c13a8e11244a1ebc7b08be11cba131c509892f14223d1c8558e0f1f8533666838cd725822a3c1818c951a963cac1868aa105520cb479681a306ee33622a9c4270aa533660548c850f6a16ec675855519b245b272ec7070e2624dc45a8a1c9c23182c81e4e0993f21c1c4fa4d4b9a0e3cac8d48d4b198937d64f4870713c937464eb870713a5341e8d489811a0e266c6a5c313190d341e4c091a91a0e2a841868c869a0f28ac64a830323521f6c5478d0707562c443e389ff1e6246da683c2a90cf627fc9488c1914452e7e1548b9e99d343a433d4c95992a320c795831719c74b0466bc7e32351331691a8990992b46a44c08965062e321e3f192c09907257c383895a98fb0a847f94c53876223c2625c5f314b105c60b88126980f1f2465d880f02be301a624c7af1c35303e5a087511f1d302e6fa82f88ffb10743cb8661172206a40d58ddf0ffa2e7426484c30a8611d404d801a97df1abc0174bd386120a6c7c14bb98ea22b4258ec29b06122c661c28d070f692bbe35a829515d713d43ca4ae585be46344e38309061e42cc4c3808b12a12b8e2c1845718fa3e1c0114aaf86460aa40f482f9155e2a260bb80d8949f1adc52744d789ae192c58e461b8c36475a522ce6d1b1d28fe2ee918a947b160c58c80230d6e115c63e4a3b8baa3ffc5f048b59d5247ea454cfa90309228e2ff8fa90c5d157e2ff855e837f1abc0df8c4c882310447c9488193921f844e2483d853e025416548378f2e1e6c10147d58afa41f23e5c06518151e9e1588ae483430ab40d0477f85523c221e8c2af07a119ee1548cc48bef1dac5fa45e988a616142b94173836e081c10486c7004903e63908e1080c7018c02f80f902e516960108a448b1b00ec4b041a1837a06821f8d01907e111162e68b948877307c4ce43f18e421c6402d927e860b2c0c46942758a462c2a0fec1fd132e09d414c83a105aa068c3cc87bf0e0a197c0de8a1484eb0a640fe899707420b545b28275138a0a844d783050bca4662182c9eb053207f44cb8b650b7602345c942758b7602341228b9313d509160a68c970bba091c64341fd85320a7414d89c5135e0e441df88751ece04443eb8a3303fa16ec13a824507f605fc6698db907d218ba13ac5bb14e6325c50489eb0be63baa0fec299053a271414d89af0fae28cc1df8f6707221efc65e81fc81c3169407084a483fb1c14109829b135e0a6460c827f252d036e2ac85ef01b60fa2063c559018e162c8be89eb08c603741f889af0bf607f40328a090bde16f47c58fd517b618bc26084e30a26) (ReplayFast.packedGroup 6 0x3240278c850f5a2ee4220850f151e1a2403284f31ac218b209ec7ad022a374403b815b151d01de509870f125e03240278c8516c207ac5dc91630e822f1c67a8fc319da09a421e8f0b17562d3c03b41338b0a00840568bf7031237346bc893c822b056c3d68a8f08c603240278c8516c207ac7258929022a284c497870f19ea1d047e18bc70bfe09a478587fb169e22242ad8b50822b1eb40ad8a8f019224a42318b6103d61c1c389893700663ea445a85d3026a1ed2019c7a9125204542ff88b5101e174c4488032822b31cc5628632810717bc2e087b5048614ac2b2832f0c5e3b4c3ce859f02ae020c5ce83512201044e2e48d148193013c56a407d9ba21eb40278c8516c229647ca85c50a4a3e4c3ce853d026e01f415e841d013e284c497881f0279013e3d68d51190e1eb46a8804f0ec22a3c3a2811301922a840a981eb0f5a060452c8a510f8a1f1c57085fd07560edc1388c191a2e3312027cd510f5a325408980c91aa21c143d687c105da296402785bb0b9a37d40998ae1022a38243088b89044e2bbc25b413380be0f0c09182710b66331468381331c11013e3d682ed14b2044c02787b503960ddc1e181231829013e0898061009e1eb40648aa11aa21c14182830f052a320c3ca80c309ea147426a84b685db1eb40648aa1030317cc2e08c731c36045a089c181127a13846a887ad0fb62a3c0898a5903d6352a0c0cd5121c61c1402787ad0fb62a3c0898a59051a1e54285807482271eb43828d51009e438c0648065151e044c57081151c120604113829515de1e543d68065151e089c0648aa115c20ec46a890e30f9217b40e5830f19062eec22c8bd1127a14742ba81e109aa15aa0e5c7ad01922a8457082a107621a0c0e542278f5a03245508ae105420ec4341830503973d4c556418181921c146a8804f00ca044c57081151c121eb45508a8f0762438c22b86a5039206041828d7c8303438c14a81b302cb1e5428c893c822b1eb45478b631541044e03287051aa2013c87187ad01922a8408983c1127a13840b28e09022a12046e841658c9e2d7a089c0651aa2013c0648113198a04cc0608e0882671eb45508309151e07ac2fc8bb51562327c6398cbb197e366c60c880509e2284c65087131cf1044e0328d51009e1eb40648aa105560e2c1b680c11c12044c27081151ba2336c85141158f5a2a3c2fc88390ba6045a089c227127903063278b5f16f9013e3d680c915421a0c0f58d510d6a1acc7958305079a03040278065151e044c09981cb126e284c176893d09c2045460c81810bf22c747078e09198a11640b242ed839624dc09987ad01922a846a886b30d6a3cac182804f00ca2a3c08980c10f461a0c0f5815303020ec45708271198a4a0c1c283ce839704cc3d680c91542354435986b51e560c140278065151e044c06081eb0e0e072c0a982ed079f17f460c42ed8f5a01945478b1d198a09c457083b105420e0476d4271824629520e5c1330f5a03245508d510d661ad47958305079a013c0328a8f022603040f5893d09c2045460c915b163a2d3c22c8cc515c205961c58cdb21e504ce3d680c91542354435986b51e560c140278065151e044c0f587c50f920ee4099870f0e0e1d34639925c82671eb40648aa1009e01945478d510d6a3cac18286b3079a1f241dc87c502261a0c4808937026624f42708b868267013c3d68065151e03245508d510d6a3cac18286b31ba2353c57087c90772044c06087a303d6048c52a8cc525060e140998c18809f35443d68c9503960f340b2893d02a61eb452c8d510d6a3cac3598dd10f460324550868303d632ec3e28d4f15c209c460c8049009e2c7c2788d890e9a320c46e8a130e2641bc4038df524f64a0c3d78ddb201909c601485c90f6a04bc2d0859f081613b436e84a51202391a0e5c7ad17ce2962089cf53076e0a843e38ae10e9e044a0b2c7ad14b235440b285f3192905963d68d5109c203245508c73192a045e0f58d0f04e103066a886b50f5a0c141e680c10fb603245508a8f078624f4270811707561f2408a81eb0f8e1d3c2478b1d198a1c1c2f6915b0ba611643da857b026a04dc05a80e905da320c5c9927b1be9045e6a886b51e561eb418286b301821f6c54783ab022a1f1c0648aa10d0624dc0898180822b1eb40648d0f1541044e5098dd11ea6072c12f82610f360a6c0fc81a30cb6331400c838b19060ccc93d82dd1d8a37d2060c3ab1aa21ad479587ad060a0f340648aa10d062b841508117120224dc0608d7d0396044c8568a8e8227284c38983ab03d61eb403283cf14b224f427092790702044a060ca130e26237457083ab0f5a2a840f5815307be019452c811500a60a841ab82ed0f5e0e0406081650b42167c2058e9c822f1eb45508ae105420eac0f585ad151e01941e78a59127a138408b811505da0d5c1ad81650f5e1b942d041178e0e24bc46c88fd0e1e0a846e58d7d0396123c08b838106ad16b615083ab0f820f7c0a98edb162e3d4c1c0848e879b1eb46a886b5060a0324550868303d609642d683ab07820f345478b1715c20a847c18c1900520e0476d8180955b2c5c3e481eb0bfe30640148b4f155a06022d6c7ad02b616b45474be782b617cc54745ad8f5a03245508d0f0f5a354435a82590d66374479580c9154207ac0998c19163a174c5a78cc50f6a))) (q (q (ReplayFast.packedGroup 6 0x16ec39789f1013628e481d85428e5f125c35486472142177c54f81c10e5d125e03284970bba1cde59f87e4892f01944ce85bb0dca019451c87e5254e125a147c06514660a3c397c0650fc22cfc367834300ca47244ce85ad0b7d0d0e850872f02090a3e32380650d5e0a3c2ee90a10bbe0d0c0e08a9f0fc90a3e0328fad0d5e191c8ef910b01861f9212ad1bf1ce905360328e75051e192c032814d133a09543d18bef0e0a477c374cc2b14710a3e032814d133a09542dd86e923ae070453990a114721cdc51b8bef051e19da39bc065254e10ea374c79f1515095659f8983062628da0a6c303202a019473a81bd029a0c0c032825505aa1e7c8eb873b146509563d1825523ae191c017910d0d011b9e4da830d13050a3e96787a30606019415a8315062646fc4b389830dce27c485085df03820a3c3f2820903362a7a373d2cf0f4614dc207806514721f9457c813316ed1b960328e628d8701942df899d14722f8c516834711ca166422a87b10f6a1c14547870d0d8642aa367c6a9005d1b0e953806513e204dc2a18beb081e00bc0de86808b7f019451c89f118ee019451c8be313e21ed42df86b9857a2e4a2dfc06513e228e45168be30f621c3c472859908aa1c345ce8e211212377c2df4623824629f22dfc53d0f3a131c42445ad86d21ee449e83c31d95163e35a802e89271614249849b08ae00ba2c3c2a9230d15ae0d189471212023416e83310666260c87389668ab70f0492d84ad02f5152e32481b723ad14360f182088a0304d409b80ee887710ec4e540d98ca2123a049c093142a30b49554073866a09c403986b720ca1f7c4f5847b146228545048a1f0a4a18e488d4073866a2ff43d5858f0a0241944b084d30a1a0aa406c80731e1d14366bf86e713f5140619a8bfd07be09c43ef82ad0a0214348ae4501967e024c280450da3520cd450a87b120ae1ca2280c7c5167d11061d58b9884e31b0c22082710a022cfc0498e070f89140628086c3088114060d8805b231903661e480d905520cd417e84d7831e2bb2258c0a90799125e60f918c891f1bf4380850109610d4641188a1067e008c1a840bd817a02e452544818a7a103c1fb440b8126407a144c5251b59024e374828913d616340498997013612044d7840b0b1a0c1c14d809b208d120614489eb0b1a024c4cb809b0f5a09fc3a284812396183c39c8d4889030a244f5858d0126265c04d840ba54e3e4c50440938126102c220c3352045102e2c6840b135e11044fd80bf051212049538fbb141112063e08fdd2319110650a828913d600ec13f8a3d13b21074513863b0f5a46a432e440b8512102c3d686ce8817024c1919022851309fc20587c105120fa4220926124a5110613f8289081600ec557440b944e24ec46f8903132e055c4d788051a1a46c44e242898126289c49d88df12062bc41948335135e055c4cb413d8b7a3802049c7df05123a7c20586ab142a289c518863b235211044ec809313f6354c20e813d13d5024e513840b0d7225f451886ab142a024c4e2913d1b0a265c0d18d2a8127289c22089d90ab2102c14480651276237c481874d0d562854518863b07d2024a144ca3108161aac1444465a3522972220c6b7081709fc80f43f78d5636a21a0ca090b0e25842c1834113b228cc3da87b10486157c2f9890311be2dba1efc64d18b50d062e6857f196109de3ac86fc8293052413b85b30b6e13fc49e4149824629fa01cc03913f604ae6048dcf0a0643a47334039864e00e45048065146604ac0bc81e3169a0bfc1a08b7882570b7c0a4403985be05244ec852b171a287c19381e3007204ac5198b4d06820bfa01cc9d90a562e3450f81e3189a00e41d58fb914650f361d481c515fe2d5a1d4c2ad05b10e9e8af80a086a310ac36185890936125c27b84d6865f0d4464b83a7065d0d461a88af701560ea42aa867517910d461e683510c962c1a1e7d0d7166a43521e6c55506a310b4724432f992e07145e48c970a961cda182c5f10b7e143431642ed9c3a16140688d6f0ae109c60d892a7231909ae325867c844f28242c68de1132d07ae2e488068397256404d89e283033f2c8c6415b8c9a31820abcd0f100904f632e87b1081e1dca08bc5d30f690456346826b0d1103261908f2c80fb35443d68c8700ef35443ed813d00ee13cc08b8c83019204543d68dd1009e07ac5478f470f5217fc60c85d31a2e2d3c3da8cc515c204dc93d8c5d1be901de09e85ed022e320c0278c85019204543d68dd11c9607ac5a3868b0d12382421c844100fa2a3c03b87a90bfe1f1c38387131832383c49b8d17169e2eac5a88cc510823df493d8aa91be901f6641806500fa11946fa413d82b6032408a87ad1ba2013c6428a8f1772032408a87ad1ba231cc5478077009e32147258b611cba045c64180c9022a1eb46e880770f92343c1d58e0f02c62a841578ca5064e36e47044117809e321406481150f5a374472587a316c23544382813d0e0e055c0ad8a8f03021f1463987c90e8a397408b83ab1c1e3ea42af8aa1055e18cc6b0850b005e188c3ca836d07ee34b20c0c0c9022a1eb46e8813d02b62a3c3d4870702ae24dc0278c851c961e8c5b08d510e0a17cc2ff8a591cba00bc2e98183169e1ed431a81370a1606043a28795052a3cac1828b668303392c34487c708ce2d4418780ee82af) (ReplayFast.packedGroup 6 0x251c4f887b10f6a10ec388871306ee0e045ce82370caa3242166c64d1e990906272862e846f14f42a185270ad614ea0d7c149139605ec1a18c1d073e1c1440683f114363074382837b0156103c33281a3179105ee025899c82930acc32881af0e0a052411583c122f60db20a4c1af0f5a2cfc0a4817b0e3a1f920a4c1af0e0a1eb41e1893d095e08dc381835f06d61ba40a44237835e2cfc3d687830fc906be15986511d1e2e942ad83c322fd067e1988b48827318fc516411b8b5e0ab425686f481430acc0a4404b856a1b140d88b4f03de028400585ad06fa0a745698f5b0f6a1324208804b0f3900061be87b50ba63d6c1be87b509920284120800b0b5a0a743fc8807101620c44218853009a07bc208879d000204e4025c0a11eb609041be87b5099216b4005880b10a6201c42187f910620a740d78bbf05a2022408d805102be1dca000c001009606bc5698bbf033d07ae192850c827302847ad824106fa1ed4264800b0b5a17240f540a1853a0df4166800918fe16b47ad87b5099204e41d386530a7202843fc90071062208411b83150f3a1b8c1aa835902be01ec2df811a846f16b41be87b51eb6132414e82cd00120e9c32981390142401c29c86c50a9628dc18d89b10f3a0ec411b431b853a152c29c85ad06fa1ed47ad84c9059a00241d386530272028480387390d061c143b08c7f06060c6c4b1809b062227b44bf89311cb639da18dc0dd05be1b142a58a3706fa1ed47ad84c9053a0b3400481390b5a02845368861063631fa11bc6e3210d02861be87b50b9a0a741be82cd1eb608dc1ac807b1d76057c3da813918fe166c18a80a1103620ac569811a8b370a741be82cd1eb608dc1ac807b1d761ed409c8c7f0d8a152c51b89ed0762166c050881d10c20c6e6d0831a8b371d847ad8705074e152c3878a290c92448414e8ebb0d8a28dc1d889b106fa31fc06e8311004a25fc0db87368a730e9c14e837d059a1ed409c8f5b0ec231fc2a585ad0a7201fc320870f046e3aec1ac815f0b36046c417881f01420c541838a291c2a26c2320c07f0a7204e42dd84c9011a002418187f91042028406e8315062227b44bf82950d8215542158025036e08421d3c29d06fa0b343da81391eb613243828761001231fc362854b0b5a01f41d3853900fe19040508315060e0c444828a37142e26c44bf8f1316462884368835712523692368c7f91062166c08d8a0b02a64442320c37d0f6a3d6c26486c50b5a0a7440d882110561fe478982371d76286c1ac83b50b36046a1d3c29d06fa0b343da81391eb613240048c7f0a9616b43ce83a7062a023c4828a171e7a47621d3c29d0f3a3d6c03e86db06fa0b343da813909921d840048c7f0d8a152c2d682b5074e285c47e8a1b200e0c4c66682371d76137c5918359142201ec32087f30fea20c441088530da216fe7ca80a0874f0df43da81391eb6132400485ad053a3c4c3fc880b1062208442983a705a217142df476186fa31fc2a58a2f062a258418489af053a0b3436287ad0f6a16ec04692690aa2162c2c083e9007116fe63b837d0f6a3d6c14e8539012a1e7408d815f0b7d1b461d983b5128a1b422dfd087229a16fc4a245c986fa1ed42e48f5b099216b414e8ddb0ec11dce77390868ec310443ce47399b5a288239bc6c1052a0c9410846c580ca1f6c6f3441184824384208454b8a9643da355c33f1031152e3f185ad06fa3d6c3da84c90a96194c7898bbf2356163446f8ad30ba6202c3fc834d10a620c44d78cad07620c1c8438aab1dfa3b9c2dfc0510235152e355837d1eb61c145698a15009a28242a58e0506fa1ed42dd834715a61cdc02686c514120a747ad87050b7e15544d78cad0222445239bce050f820d1c15a8a1f23961b1458d83e91c2a33d451346ab86fa381415a86ab23560d344d483b11952013472c8b1b18f51aae1be8f5b0e0a1aac3238679034631fc2c68fe3060e26ba397c64d04ed16b62d686e5927e195e3f1893a8b5b0df414e86e5011a0b241848917005a00a40238049005601142d6925d059a068c18188bb121e1e8c47388c31eb61ed45df865712761e7414a872f1256166c6ed885105a11cbe2c781db04111b961be86e515a624aa372ce5112460df42cc84550f6a16ec2a88555081e39cc6cd857d0bf2249a2d6c7a31ca2248c1be829d068e398449584551eb61ed438285bb009a2fbc2df8555081e16b2361c5f90c6516fe04682cd0346475c340864922f116b62158e728823195c0d743d3880238aa1b4c9f1147217144a388e512121042147c58919c905360328b3f051e1b94032814d0b761f942d6806514720da421d87b503860ddc8de428f80ca1b943f2828f029a16b42df8369855e1b0c3dc8369127a0f4c76545bfa3920c7481145ad851e16b408290a08b5b1b940328a390b76309a147c0650dca16b435586a90fc90536032828f0b5a05343728a388b5b019459f802e829b192c0a64497881e1fb20a6c14d00ca0d0e3d68736829b01941478a25136a05342dd89091f5a28dc1a1899d23b642844f88c27160a475c33b89830346103c0e781f51f3214f448687970f363f84345868d228a0bbc278816308d10d0e0328497068627c224bc0651ca2272c2d687ad0a6e16fa147c28f0dca019432385bb1472309c0de91d6851f019424b899d0fc21aa414789670c8e)) (q (ReplayFast.packedGroup 6 0x248c7cc8942814701b4487811b00d201ac485834312160ad416f811b00d2011403580290502247c119835f0ab203bc07680a300f241fc066428192160aa4036890f063e0b7c08d80690092011c022802d00d600a4015846306f60a0461483a7124e03bc076807906d50a06036890f03c6437c86d81770502428c49d43a7856a046c0368069008e00b403580290c7203bc051808d1036208416c884510fa068c33084210892074c597437b9216046c034806b01de03b4048818d06d70114023802b009200a4016806d121e02d486d8c29056a0b7c47388c30ab2033456e8825105207244208e45110e2cbc22683fd035a19821afc06900de107423a4343925e153c7664293863e1de2119c90b023601b4487806900d608cc85c90da850301b4487893d21d23a0a08dc93b038e046c4898309122e0c5448583030fb6251c6cd85f90502249c4918fa50b9a307c48d42818bda17e46fb411b8fb601b448783030502242c18789170fc2250c15487a30092011c022802d00d600a4037802b1da616ec2e085cd1256248c2c7902324ba415c49b86330bda046a140c9470502245c0e3806d121e022c14983ab0cf6437c1194281928e0a0448d83b100da243c04581c7052701ac0378e73162218d420789270b9a440c491428180da243c045891f0092011c022802d005200ac66f927b24ba0a4c49141bf856206fa036c06d031b249c0a4c23700d601bc361406d8cae24fc036831712160c3448b831312260c0c069842518b501b611b8045008e00ac0248029005a0524614818d0e8e24dc3a2806d00d224ec3f0894303f2073c48b8281063a244c025891b077e32da140c28112160114023802b009200a40168149185201b4034893b0fc2250c0fc81cf122e072403582ff1236012c48982a921720bf217fc2af215d0a06022804700560124014802d029230a4036806912761f844a181f9039e245c0e483270502249c5e28fa51226012c48d4281846e2c44022804700560124014802d029230a40368069046e07e40c68687039e245c0e483ab0f8643fc493832718460bfa0c6c237176a08dc022804700560124014802d029230a43e383ab00da01a40fc81cf122e07244938281124643fc4858045008e00ac0248029005a0524614806d00d2195c49f81f9039e245c0e4806b031a03b404d80b512260aa41804281808a011c0158049005200b40a48c2900da01a411b81f9039e245c49387c50bda1f1c1d581c90f8207bc0358dcf121603b405a8301055e0aa40d8891a84ef0aa41d0918682ab02d40aa42378686250c22a85c11da5061e2f98f6882930a044898187005601240168047005201140a492790cae24fc49d827724ba44f44a18193046d09de49d82811226061c13b872b1286012c159891a84ef24ec13b8dfb034638d21a1c7d7128d0a06156818684ef061c3728313061a244c1548916830f24ec0c381c78fc2250a0c3c02b005a011402380490052071c92e8187034605246c29278838f24ec0e381870c8e068c1a18e34830f00ac024802d008e00a4022814924f2061c4898277128644f4497893b0d5237ec5b9840f0e0a191c32b893f030e244c1898277128624ec036806903f20724140891f0856428c49185ad12361ec43d983770b8a24ac3119168850301a4037847484ef061c4898657127e24ec11bc313005601240168047005201142ec925d035238d20c6c06900d60c5c0774187805600b40228047009200a40c3925d02920a044a1827724f22efc1bb82d5011a08da0c3c277011a01a40358647030e0634181893b153e03bc052890a846f01a40358303046d0a061408277011a01a403580ef12160e8419982d485030c0c59b427784ee3d944a1427782920b6c1bb87b30e0a01f46fd893a84a701f43d8414987be05220f9c0bf01d9052649d814903e637e449741f392260a0467c81c9035201b403481f30626071e3f1893e829319340f781910292071c129827712750d6638c872e82930644489828102922aec49d41498cea0c6c4a1864d03de0d7c032814918f20d621afc64d0dfa1c043b68fee86b3013448d4343861a0c4c48b8c4512250c6e3f0893a85271074739428185020c6c49f428185260a04181864d062e0c34189890b122e244c1d0909505520b54647819103d206bc34a908e86371f7c149c281030e0a4c18b830d0626242c48b89130552323c4a18d9b1da617b42dd85c10b9a24ac491927b19fd0a4e49f86b112750a06036806903f2072449d864d00d201bc3ac86b31c521a9a11bc0ef0666242a0d7c64d21ca1a9a0c3c6a9127505ee51c91b7050105362aa840f091105263d68b3f0fca05340d781491396012c4ce817b046e061c2568292830f010c0558186846f05ec0d7814d0292272c025899d046e0a4c2568187830e4442149c4b72221061e02190c3023e061c0a84237835e05340a487ad011a48bc256877b0b66444402f823682f705244e5804b133a06bc020829302f508de4f88d0714022f8c5ed417ba1863cd20a6c1af146608dc850814d0eb2340a0a6c237214208c42ed814d143628cc2dd81af0292272c512817b130606c418d89b50372462218dcb3f146e239448489470542073c8a287b10f6a416459783ad075e1c441c084f10fed05ee149817b218645aa168c2ad0de908de0a68a1b0b7605244e588e51212) (ReplayFast.packedGroup 6 0x25f403e8f4d02da3b643bb896c80ef17344b8406d811625dc4b880dd12f218e402480651306303c2e68001005225dc032898312fa23243da87b104861c1403e911102da054c4b6838111690126014800112e2232427189748027004c1998015837a0b52009c01101160e844c083771e4500462c580a917be003e2a990c2800301b4482811b001e004c00088f1061a0c3c476808b11d50006009800f023601b4482800111fe0044475831711da1aec024401180260aa4060811b002200540ec832d019223e41288b6911f614ac2b34013801e0c0c08d806d120a000447f88ef06260c2447688f10d760ac40f18eb6801f028c007811b03e623e471b890700da241400088ff00ee0b34481400f8052030400088ff0236028c47c8b890bda07cc22b8e37120e004c00788c114ba23ec0328d0712121ec43d987c50f9231cc2e883770e8a06cc4768eb303ee243447781a31eda161c629411b800223fc08d923f11dd046e71b8907000223fc08d88ed0292240c08d88ed052a000447f86b500da241418488f103d6064c777411b82aa23ac03689050626240c08d8e37120e030400088ff0026003c02588f303f23acc65f8283179a1cec1df8327216a062c1fd415580da241447a8903000223fc009801521aa068c0d488fd1ce2191c0aa4149809623cc6938cbe8237240c14088f511fa046c3ed8908823701b448280c11c6e241c05188f9001e0054239850b08e2103c00982eb023609ac476831b0b761ec432d90d5029223ac88188ee863703040368905002215342aa8581011a435c47542eb9c6e241c00088ff0e8a1d643e289010c4a30b208dc06d120a004c007879505060fac14a88ed03f20c4c08d88ee8503000447f8dfb034606dc0de88ed11de05260368905062605220f9c0c111f2000447f86470d5a1f520aac40f0d5219f20a4c013001e07da060c149018223f20a4c8f700da241417588eb02aa23b40a48909000223fc009800f0022121c14088f505da23c418782f3197e0bbc07588f311de0a6404681f285db115c35d8c9c8183055447688f7000223fc0608487064a2902175c8f7000223fc0aa88ed090e099c47a828111fa0cf452080c08503003c00a8e4e818300440a48909002623c417988f302aa23b41408cdf01810a060aa88ed02922424036890500260044179830911e6337c477415591ee121c0368905000223fc0aa830d062e0c4c47888eb1e6223ba0aac1ef11ee0554478828111de0bac4758fa711e60524026890885d7003c0088ede85030554478800f002607dc0d188f7000223fc008831d04ee241c79888eb01d602347d882dc82ab003c00981f70292242400882f300aa0bbc4778299034623cc1c5800f00220b6c783815484d7000447f86b51205099e35d84570b0a335a0e3c6b71af62b8a0c6c32b0f4d046e18b830d02350006009801500022cbc47e4001920600044778013001e08dc476826b031a068c811830303ed063613388f5000223bc0e3818c84d700a4329806d12061f8448387db1212004c46086bf0d9e23d447d85f30b821d0463987b10f6a36fc1219006831b0004477826711ea09ac21482ad23120b5447883030319099e3ed89090026003c00a84710d22103c55d8900846f0cc43609022838f430c3968cc0831b004c008909b1c95055604680eb11d50006000890902931f6c481400180da24140a4830911e20c0c05188f9062a23ac7d288f300023b020a4c013002a2cbc47e89030fc2241c00088f30d2232fc1578adf1201046e475867b11e1030665f88ee8147028c47d852b1d45028e008801500ca3094484406d8fc6240a035c6ad0c8e115c593849109f6370a034c029093e031413a87c919760b9c76a40498552078c7644047937227247ca89bc808b1864882402d8baa363a00fc029000e39a400f402b8052001c00787f680531b9403481c9005600b40228047009200a40359279046e1d04060893280d724ec08d80690392028c48b8149005600b40228047009200a4035925d023601a40e480c1185241643a280a3032e24ec48b806d121e05541d582eb1ace0a6c1c789131d2204fc7174155805600b40228047009200a4035925d00d207240608c2901ce41620a4c91b125a1f6c4a340c180da243c0ee806880d701ac49d406f88ae0bb2035c7db128e0524493806d121e1b0403481c90146245c08d8049008e0114016806b005201bc0158d9b0bda17cc49586350b7624b448d8cdf0b66055448981230b5e1cec14d80c121320bac61492790f8608ba0aac1210b6501a60a4818d123e01a40378e25031a366c2f68155125e01bc03586350b761e8c036890f186239cc20781c7124616f4495802f1539071e493811b00d201ac2b885810aaa153c4854155924e063448f811b00d201ac037835f08e6248c21c85710b0205542bd418d9276071c036890f0466242c08d806900d642e4036890f0466242c035806f0c6618d40c685ed0b9a249c133892284670a5419e8dd283e70e2c6ea418d8146245c08d806900d607ca051c18d00da243c19280a31226046c034806b0636250c2d6891b16123e940aa40cd8a0643a2051c06d121e01a40248047008a00b4014806f00560c7c15480a30116247c23a840f019a49741af89231e5a02a42aa8377074216ec3da8942819b01b448780a3038646f4196827706ee)))) (q (q (ReplayFast.packedGroup 6 0xe76000802920190dee000909086d700a4000901286d300040148d8686bf00046ed4357805235aa1aac00120150d2600080291a150d0e000802914c10cee0148cfa8637000472042eb8002377a173c0290002389a140c00100523ae2139c02900023692137c001005239e2135c001185d095e0008029082909460008eb0800b000400241f380021fca0f8c00107f107ae00087ee839b000453441b3800200a45234195800200a461d416d80520004407415d800200a43fd4149800200a44044057800200a402b412f80521fe208dc029101500d60148034822300a440340ff805229b207ec029173903de0148001100903c60148a4c81470e2c69f404f809e1ec2036c2fd15120be2035cba7138d01268228a24808f1b2c24840138e0613fc26840118f8a33b43c98a511379003e007858503b2004c008808b08c6028c024806d06ee430c1c5839f096a011c329842900d6000423d87b5141a238c4f789c9144636c429282a11b9214f407e80791b31011e1bb855901ba03c402382a101ee115c150837708f61ed450689ef143214943ce81111e9618dc0408d5f17421dac0cb8a7081e304bc23d87b5008e28344f78a2314320a8407840fd8f6a0bbc4c081cf144503de23d8a1f0f6a28344f78a1901e314946c6406d8666350a024c7a3009203fc08d4049801e1614051806501e203f486180f7032a07642ac80130022022c19980dd055a408c0368435092201240a4865102da05720cac0d10c2215ca0b6c51909f6095a0aec2730a3d052681480811545012631180491a0e24f428c8f1681ef0194007855900260044045833301ba1e8c21c8457005e0ab481180f70c46057207ec0f101461e8c03287e50082003c2c283330f4603fc28d80fd07160aac311804902ba341c24884d9251903f600780fd025f193c5c240fd8a361e8c07f8065001e16142ac80130022022c19980dd01fa042409784910872405407b412f807e41d426684d90b6d03f628d87a301fe01942c2855901ba03f407b84390922133426c922e81fb00fc39d8cb90852065434040f79a9a02044e089bf182e25b2040c02900020a845288d4f076236bc7a98f8309e6365402b80850102214c3ce8cad06b608d472b40f18f460194007801301160ccc0c58189023603fc09780f10872115c22982ad127a0a3407b80fd204635340a4851b0926136c8888795198640a20a4d0c3008606e416a40f7855a0ccc1fa82d681e303fc2c280f10a36126407b857681e3062c19990c3008647042c280f10aed04be0c4815d0292341c097414985560e2c0a4415d85560e2c229893d02930f0423e412f8b0a15c208dc06518ce028e19983a11a85003e05187d70146003c06e87db067504463ce87b516b5028e051811116d20e74019411180520004051801300220ccc06e8463023604bc088814918d61ca464f815d1ea60f640b689ef0bf22ed42e985d10e9a3e146178a5e82db00a40008f53193e3ecc13a8523160618fc3fd8c3b111205b43f7415d98d61e6c2fc8b1105ce15920aac02900020a8c3cc8c3d09d21bca0a4c14902aa0a840ae837707161ed44e4411188c606cc1bb90c3071612b408881490f6a055415089c8822316ec93b82a10762353c1ab85ed022216d20d9c1b313c205242fc8b630ada49da0d9c46302ba06cc0468b56836731ac13a8c9f1606148c2318541098a06cc14c82a124ee188c0f5805b039907ae12c83b7127a1f1c2578745153107360148001054630ec5239127152a105c95241b38052000413a8c9f1606148c7a98fb307a6203c3fd8a4710ee22242118e450c7205b60628ee482bb0d240aac02900023d4c7c18e1b101e291c43b815511aa27fc5de8e410a7a3d3c1e984c70845055601480011ea63e0c70d880f10ee3ecc7f2852316062f842fc8403098201a4211414993c227bc64f85f9018104be3f0801302360374231917d025e450c1db83b913f60fa44f582750b96173c282412f8fc20ccc097808d055a2d92097c53f13d5046e06e84631cc600a450089f111ca2f8c51c8be10f6a357c67984370486131c5368d9311260902051c01301ba028c007811b141e1f841b4411b81ba1f8400084d31afe11ec3e48cbb0772030450689ff13de3bac5858db1092a04b461740c1800232ec6398c02801f162c054800f0065028e009808b08c6028c6bf833301ba134c63380c105563c1c5b2811b0f92064436a411b9c3e2d72060c0290002134c6bf924d11ca260c5078e1f13e228044e581f10bf6180422540a386661e8c05482ad16ca1f9203bc35506b604bc0ae40498782339c13783fa80670ab45ef40139dc6004c2dd8ceb1569004e77189b30f6a0ddc15683331dc626cc045896b17be2ad44d780010052268c46680dd09c6269c03289b51c361ed45de87a301fe00ca008c011061a0ab4199801317be01244d389af0fc21e8c1868065136a03fc4d180dd13662ad45de87b51c3600ce16b808d0a7e150c2a384c7204600a40008243119a118c4d48d73059a26ac0e680331f5238ea024c011061a0ab45ef89a3066616f4292853f009226cc0468b64809324747c9401380220c341bb83a1073a26cc0098b6915a6269a009c011061a0e844d98377156a1ed2008c2ad01163b740098011009101b6327845716021a8a024c06d0c9e022c4bb897112d6037402480770f62) (q (ReplayFast.packedGroup 6 0x132c168459f8b82297437080828b1b18e459781150c1d160e3ed89ae867f0cfc147455f8826197228ac5510a9a029c216864b15190946639862d0f621ed412884c3074d12064ba80651305116e2638028888311042e385c511a603fa220c8d713c6175407f41fb93c62e3c505809b062a1e6c293852916f634241c181fb11ae106427941fb93c6026c3d6847b0a85001e003800b03f50fde18b8dec87e3075c566811087670a6c77f40ad8a2a02b449e43638f1e0fea1a0cafd12f10ce62e88c5086473c4c07e4271932a026c4af4183a542116a09ec1a91bc501ce3ec87e300e5024e2f987c9197624a42cf815f09a101ce049807306e604f4138818306462cfc7b489971ca223a48c643238b9a265c12985cd0f6a39441bb8cbd2319060e59f8073075619a2085c9d90216287a09ec07313f6024c59f866907562e6c57d407381262cfc29b85cd027a0ad4191827120ca2e3c2f980731c1a33248c691f313b2287c49487c907660ed43178ddd02da237c2c68a15030603f4389859280e74194154807306822cec36986670f4109c609e83df0816024c59f84410f8d089e4cb8de112c104f60498fe30a6e419411340938fc614dc049813d04e22e3c19c840b254e349219cd0650c8e0fda138cb3f0be6149409e85cd04e214f420787e3167e1f143a28f690c920fc445f4271827a14942e68a5d0e0a1202096c07b025a046209ec271171e024c3f1813c84e32cfc29b92a704e21f8c19c840b24e10ce61ef906484e314dc953918d1ca241ea0c0c82d0365024e19c80930fc614dc8328b8f00e6265c01d85250b9a2e544b0409395b609c419c8b3f0a6e0dcc3f1809300e615b40c0435198021a72138c3390a6e1f8c13840938b9a024a19cc3510a6e2cfc1b19065254e0ce4326918d149e0dcc26dc7e31ab90d8e48886cd167e14dc5c785f30fc60cfc5fe836286a31f8c84983510b060dcc29b836287ef0fc42d691d107ed11be1c08272884b3a1c1fa43f393de11ec64543ef87d203f21d2cb1f02da1e4200bc34d002d0d463f186ab06a10dce3f180da848f025404e84f2848b05b428c40ab8bf217bc59f8065171d02863a5833a805f00bc05087bb0e42296c39380ab086215520bcc3331505028601783a101b21efa01bc3a1055600dc0508071192e0894549837307ce09145b240a18556296c6bb80ab07ce3e5c0c8902a805f1f843eb81790c8200bc1c88037014216ec64b823111be27644b08a1f1c0e28242f38dbf0abe3bec2b0875300d102863f08641005e0e444cb803700e21f746f48705025228246ad89d9143e381c50a8dbf16824174553840f082606ac2aa80fd022202340e6835f053e136a01bc5dd0fba0484050402f8fc2265c3f087df02f219040178a2f11be27644b08a1f1c0e27145048ae912520c542b08dbf053a09cc11890a5192e188c50a402f8c8205e401287df0fc217740178de90fba1efc0948705145e27144cb8d5b053a27644b08a1f142a343449483151bae4174852816d083603f2017c7bd006e0e8c1f783a506ee1f5c3ef87e1005e12b4841824707e61f2c83a81b1231e470c212846e87e70fcc1f78cdc8c831f5c73141798fc2166c0bc89fa8c4b058c26846238fbe1f841238de90dae0e8c21681b71dc1179e5048ced1465166e2c0859b0ca203643df854d074613345db4361814e0d822f2cb8908ae18446b642478c921c8471e8677085a0e8c51f848f1bd2091c64b44d58f320a7c3308005240d126e2f387308447192c89040d98bca325c2ee822301b10d8619e8360841b0a1408d885a83bf209c0ca402180420cac28a893d03be08340218427093613542a645a5819e169228ac0210656145402181db041b0834126820e8a2b109c28a849a8c3b121c07e461b85563d8a307c195159a074a300ca57085a1bd22ecc30b14ed17261d1913a8adf39345c48ab30d661d8c2b745c38c3a170a2dfcab9032916d601a887e80db0ac403643a9875212922d8c88b01f916b61f8861a81930aa406445a98d26316a2cdc7bb247a296a06dc0db13f506663d08199253d0ea643681b2866f02a419b81c30751163e32486fa816700f4059824d153d0f3605483210b020f322bbc6c1063e408a1eec5b123110f6e1ed83dc8ad72d7c87190271279159605381508ab7194438045538e8a183c13f41a5834a0e0c7f4454f91ca236c3a388dc8a973d5450845479452265418489ac8a731c24249452194364164512451f8f622d3c28cc70f0e1a03f2286c9fd228217bc0328a0a8a0b360c4bf8f3f13610d461a882708a0707ac0ca41f383e620c227dc7eb13cd13ce0e680fc80d305b407e4001800201a2014c029200d13a60148d9289cb000401487fc89c7000401484e289b700a40008c06817b000401480bc82af0004014815689a300040148b50898300a400088b4873300040148398896f000454a42f1800200a41784499800200a42d44201800200a41004495800200a479b44938052310a219c0290865124601491a2891700040148742891300a4290448780022f0223ec029235911a60008ab688ab00a40008914889700a47b6443b8052122a21ac02900021be2214c00108d110560008bd8882300a40008a64880700a400090ac87f300a4000911e87eb000479e43e9800200a47c243ad800200a46f743a7805242aa1cfc0292151) (ReplayFast.packedGroup 6 0x104c4c781cd22060a8c4ac879d016e01fc86b40d984da0a4a009c0d90fae283406c8651002626f43628126802703641e2801282832c444f940d9a42605e450280130756283c4de80d9140603e450687c90fc2381a07cc8d70f9217fc2fe8b4f09f9004e00980f90fa61d6c50440f981f2280c0bc8a0507da2834507819d1252235c789804b1a2e26f426085ff0ad903e659580f8824f316c4c740f982f2194406c89bd196e32f444d8141024e1c8c2468ff9085a1e1455d40d9941e141c50680f90a7603640de8e49085a3b8229dca0f0a0e28340bc80f901b206c42a486228a0f2e3c5058179140a1944025898f037a282438c867f085a2c144ba92392312269a27ecf11098111e60a081268027004c0bc84790f9a141c7fc862088f31d142f6875b0f8a283a009c65124ce004a0cec61f131d05e60bc876b0ca229d48ba819d09fa11e20bcc6830ca21b6c507853b075605e450687c70f921d146bf8c79137a14044d390ef17ad05e6507865102f2384c4d38c790c4905e60bc8e13134d05e65c78179141514ee5078b8f14160d344d3853b141a189c0bcc30f061a0c244ac8975131e0e840da81788c4f283c1a689a70a7628342d88625937a18943288b63125a27cc0e48a6708f21e82312ccc3141d16c6159822d1ecd14ee34186db0a0226f465b87591411140615083b1002a353c2ff84eb9ea6100a25dc1c91f9d125e3d28f96891f21cc1de448d9efe123a211cdaf1ef602dc07843f185363d4a1e6d1190c7e303c6388fc319ea059c26843958f8e0a4e13286ed0dde190c25d84eb0b62128a12ec71101fd083604690d683ef08dc4ba41718f5a235c23d825082d72b9c1ca817114a905a607781690f2e134c5e280d30cf6072459983ab141e1f242f6857b03d210e43468a0482d303bc4f1816901de3ec44f1416982d21cfc29f4169983603be18e82a9171e35dc077895908462f7c25883cd07ba0ddc2c5842d091a1ed2077c31d055235dc4ba816913a203bc8ca8b8f141600544ba816913a2006407781a303ee072449a8117141e35c412e80dd063a0b7c46b84b502d608343da85bb085a0aa42aa808d079d083614182b506ee08ec056844b01fe138468681b282d712d412e81a311ae280c0b587b3154e08ec1f8416b847a083208bc501022d03be00c8b8f1416005418e82a911ae0b545a491c523120ddc4de808d096a1ecc3da90d701de1c1405a862b0c4e2ccc6ff8a0f081e1f243e283ab1b12368c22a867f140505a618e82a902d20b548c48377084e1ecc3da85bb1c2e27cc18e8b49137a2d3c8c484b501ba01b438288d7039207a40cd8a050cfe280c3898b2f0c7203f40888449090e2ec40f54169863a0aa40c78935141e0be41d590e916221f244f985ed20c502b618e82a921d20fec0a2816b173d00560568303171e282c0b48975062e0c344ac89a7002a108c4f18a0905261f6c7d28a0f1afe07944f94293802a280c0568169171e282c4ba8317061a269c21189e306061eb423d8fb105261ec432a84170e221c4c46b89bd169e11a407e442394060aa44ac88d724f62f7c19689bd2186063c25a8935178a283c6bf8c731e22343465d826e802b2e3c505816912ea0c5c4ac80ad002a0ddc8618f9913c602a42168fc6802b02b45c78a0b02d225d418689a705520c0c00a4169815a1eb40b489e308f6108c50181c30c961ed43d883770e0a447424b867e884705a43d6847b0f6228243888713171e05a44f18a0b1786281c3d6847b015a0c0c46b87b506ee0a4c32a841d13a2022c4ac830f134e2c8c3ed8a05141e1ea460788a3074a41b426042938a7a150c04690970a7505a65c780ad141605a44d3830f12b202a450482930f6a0ddc15691b4852749ec4de85bb221227cc5b1844082d328240b480ad0aee280c14989d106060aa482b8a071646281431c8bcf05be07bc15a88d701ba49ec7968319137a0ddc4318b4f0f661c4c0974169860602b42bb8a0305521f6c5078423137a0e2c1df915114aa05a40a24293815a2e3c505808b12b20c3c4d382a90526280c50487db141e108c4de838b077e0dbc2d2ccd322a1108e05682a90606235c82b8b4f1e22281c6868b23140a0d8631c8c0f098102b61818b8f1416263c1898309062a25d44ac8423134e263c312858b06c216940568a088043162c1b085a5004102b62c586cb015916960c485a48c4b269c34a89d1134e012c4de8fa513e628243ed8a0f1afe2c444948ca519761892353c65f05821eca211cb8f14160c544ac8309134e0c0c2118fa50d251a565028d270d27012c4de442393c61eb423d84228d232824220c7db141d108e4f987b505862f6a12bcf8d032907ee29b82bb058a306c02589bd18ee14dc46b87b11c421a4429f85431e92149c2638fa70222256443d81fb0845072e4d38257009626f429b883d08821ebc3488fa703962e4c165469198ee235c4f9910f14762f6c08882bd07a607aa220c5370ef9095e29b83830ef90816502829b040a2e3c5058a0f05363d4c5e98c770a6e235c34881b30882388412b46919252283a343ca0300ca286a340c5411a6a027a333c3bd029221c20c9c6ad08562dcc0c98bea8a93192c2a4465b8eb21e5232bc8a31c361342320c3bb09a221cc73f883b1151179e45180c08b8f1c1439d87b114ba1184053818b0b76406c4d345ad852a))) (q (q (ReplayFast.packedGroup 6 0x1f7c44f838780e632c2190c0110bda0e443df86130b650b6e8c689c685af03fc3c042d5a09a044204bc651012d0a8e19d829f11190a4e3278c60850731cc6d980fc84c3416c535425b86420aa4794877f1e01092633d83db01a6185c2f442398f2e19642a0420d8222125440f8680840b086c03b414188a624f2029c53d0a861e5c294809f104204bc11f82430cc500160028814802b2ca42104013853e07aa008c69107da28340098a070022263c00a8141140a012c4de87c11412014c3a78cbb07e21f1c6bf89a70756349c4ba913d1406191c354856b03f70354655405387da283400a8141140a00444c780131a2e235c50383391a8200d444a811b10b604445668a0901fe012c4de828503ee054c02985ff1a1e3ea43e489a70c66058c693851312ea44f46da8a0308ce191c35485690ad627ca0fbc1a10bfa06ca0e5c5ff17aa1f12009c3ed0396004c23d41e78352097a0e5c141140a00444c783ed141a012c4de8a090eb219343d88705012d06be1e28b14834303dc3e2419d8c9a078c53390e902ab0ac4626401b8c722aa40d4841d02aa006c18a9263174613920aac639155206ac5c8841d08ea11c4261843d0822091c2e784e50a8105066b48011131e1a4c00a8011131e235c5958a0f1a2e24a40a08a031ffa3c4c26080ff0bfe343c7d488930f92269c1d58163055e18cc2898ca513e63e9c4ac80ed08ce00645978c5f12e905065958a0f12520d1c0aa85ff0282269c1578adf140e3f0c3a0817184d213420a0cb2b141e05542ff814113c624a4008898f1a2e235c07781b30026281c19c8d4101fd05ae135863482d32bac37d41558282278c5958a0f19ea004c50341459976195a0a0c011131e00542e68a090d061ec43da83830fb608140a081fb134d050600a86830022263c10281ca81f302dc1d640ef876e3032050c24310ce22444538387006204dc09a81410e29004650487db141e02844d38d0f01f2281449481450022281c32880ee828b03e450283ed141a2e3c50580a1134e235c5a7923909fa06ba0a0c543083a090207cca090fb60044503864d0d060fb450680a1134e283c28080ef95e626f2050ca0901422cac50782df07da28340088a07056a2c8c07781711afe07a40ce40a185520c7416f83ed141a0ad446b8a05014227cc5a28a0f1afe0504729817104a232ec1d580ef1412174411b8a0308aa26f4268838b0472054c0a2862881431a4450482df033a281418e83ed141a05541d583bf137a03e4501823701de05a4050415587da2834502892905be067418e88d70cf605ac4de8b4f1a1a13f4501823701de02860c78bf280f301e40f84011802227cc36d82b511ae028450183ed141a00541298bbf1b0a079c19c85d306ee068c225858702aa269a050c6910142269c00882b51b020fb45068171141215dc07740a19ad200444f988d7002a0ce40508cdf137a055615083d9169e045c07e82a1090e0832050cb8f1416005419c82df002227cc46b897503422744007892102aa02844de82a107b208320aac79b09a60bbc0c981cf1409028600882df171e282c0d089d1001e24844ac8975002a27cc2fd8d3d17ca3f9c6bf83c50c36084c0cb80a107b236b477f85bf089d028621c89d1171e282c46b82a302aa1d145ff80a1140906864ba801103ee09240de81a0849300444f985fb002a0ce416f88d707b208344de823912b234f44908be514f610fc77f8d810ccd08e61c582ab0f5a0ccc93d82d713c611ec0468bda841b17ec5a78117091507de19c801113e6235c3cd84d30a5a14bc24381f103ee49ec4de8b4f022e03f20fbc01505be27cc4ac892114f6006477f8e991d2a06ca0f3c70f0af1068616f8b8f14160a6415089bd07163c1c16d895912420832093c5fb0f621ecc2e9823f0915045e3878c3480230fb45068a09022e07dc16f82b50fb6283c09381a10c8e1aa40dd87450ec61a8c008838b054e336a0d0c2b503ee0fb450681271412281411b8c7112e9049e68783390db6235c5018253177e36142e9823f01fa112c1f48a50822f28241f68a0d1656283c08b83390db6079c21c81f711ae2f1c50284570eca040415689d1140629641298239177e361423d85d3066208fc0938974822f10e408b8457140a2f1c34841179412045c5028439178e110208bc9d103ce0ab4327811712ea0cc40d041178c9e0ab45c78a0b03ce10e40fb86db11ae0c340d0833312b200647388473081e12fc50487e1141a045c1248a0314b2094c6c2847b034e049e09380fc849306f47cf41a18db606841f68238834306f40d082d51692092211cca0d20ae280a0f3c4390526116434d84570d32079c49e823903ba25d211cc9d1039207bc0138b8f141607dc1868153091a25641fb801904720a0c239826119fa096c2858a090f323344376448d866606240689023021a280c2c089e3178635a211cd0d507ee006411c84730a1e10a2149ca05039210e494c41f7833a1b6c4d381f703c60fb450680ef1836318c12941f7940a06740e48a090e8211020d7c1f7140506764d38935141e1c6c87483ab0f8e1d140ce8a071f86281422c8bd6833b269c49a8a0f0e360eac18e82ff178a26f450490e9055243c40ce8a050fc2283407c8a0303ee0c740f780ef1231067622c81ae82f32524866822b0c31049e5c78a0b11ae18ec6a98f43081e) (ReplayFast.packedGroup 6 0x17b42e186250c5a438c285828c836f31bc17d4105809a071c31082fb0082041466581b7069e148c17d87050d5e191c33b840f0fc2452c1ba41b783ba1abc3238abd036e082e14a820b1a45088623c87c8823b1abc323876503c20a2c352879508ee19da020c7050c420bec3498105023a0dc4232866307221efc2f085c90086070411080408cc7188417d8105023a0f54665830108ca337c19a83750cc60e34333c3bf0f6d198e386870f158631dc07f8fc31252343c1db81b288cb188417d8105023a332c3338375038e173411b846486e30f5418082891995047608e82db0c42198c1b843eb8fc20dd21b8c3db07aa0dc418042d19f860f5208ec3db07aa0c041b8862105f61f0487581b0820b188417d83d50e0a199c0e3810505b60474180837505a21f041ed81b121d60dc6638838c85a308dc1b8411d85b60dd45e6811d05a20dc60258334823b37ec16d87c1037a06c2082c1c70c420bec38286990c8e2f3435490b507d62d7c1538dfb0d5204140c88b7d008604741b843eb83262f3435490b51bf61aac1e1818f1f420fac64d46ab856634146fd4699838e188417d83d5002e0c04355869907b51aae382869d8d821a6e3258c8c8d3318fc5fc850907191a5e32386af102119562f086548c571e94315469588560a1a349c62105f60a6454546918be60942340c3750ccf1f840e346638a120bea32ac5c9008518ae0c88e908c532c5c0d9462787d21f1a312c5c30b7e24f2311c5cf1759188632981c70fc2338a30dc581247e3ab230bc5050e66004230acdf11a5245bc2d9461381221252033c7d700ce184c32387db2351184e62285e480cf019c2f2461193fe34e44f7460d8c7e1d2456845e9818a07c22f2c7db132d178e3f0899a8b3f14ac2cf870d14b9151e15a83150a8e012c4b245b78c9e07a4605427b978a09ec33d41618f3605820f2c5f903c90e662218398852f0efc14b403d807a4a4a008c5b7002116ce2d980108bb7176c00845df8bbe00422f0c5e3002116ae2d58010823f047c008412182420042091c123002117762ee80108b93178400845c38c220042257c4af002116fe3068010895b12b4008447d968a0e1a003c00708f916e63238daa87e30c241f84297864e0a5a22acffd08a916b692a81c68b331b2c2d643f38b320fca237c37f08dd16be2f28dba8b530c9c5b5414f829e3cca2d3c2b11dad0e4e1c983748b2f1b0430a446d862e2d9a020c0410b91091e0048246817b11b405e41338d9604ca2cac64f0d2d125600684948923002c24843c7878e413a051c2ab0145164618e8b9e8b170cc42d345898b7a322a2bfc64d201d141e32692b286570cac28345799d2e2b0a2bbc64f1ebd158e470834e8a8f2b2c16d453b9c160dca289cccd05f5143e6098cca8a1b42cc16d44df89be0f6a26ed0e309b9141e0698b708a0b16bc00845018b7200420efc4431b6e3a2c3a8875303bd137635a8b2d0f3e3b5a26dc2230856162c5f8873a88ff15ec27b847f08b9135e06990fa851b0a343ca44d3936645c43d844bf85f20c7419281b0802f005c742448d802e151a23dc0170a0911e600b850c80d7005c0354475802e34ba228c01708a111ce00b8ce08497005c1254471802e2dd2232c01723a9113e00b8e7a8817005c2c843db802e25fa1eac01714510d1600b8344871b005c4d84387802e1f921bac01714690dce00b89da86db005c2ca434f802e27f219fc0170b2d0cd600b89988653005c4b14301802e288217dc017142d0a3e00b86d88417082c19e8024849f00344698be111a905862ce85a302c240fa10ec5c1133507b60418a5c8307060c34e419b8aa215542be8ff6815704642d04065855e01941ea819b18aa02aa0cdc2af07aa0c040cd87a0838f005c51740aba24a0db423c83748133057445c40739f6e27fa01dc9ff22ba158a011c53d0a7e026424a40178f4611c400b8f91004602aa00bc07303da1f8c00b80110fbe119444f4017802e1f8c0328b3f0046102a00bc03b07be005a039c03b00ce005e00b907880470f6c01d833500e617b41b98af11e1a1f6459f85f3002216a412740178fc6008c231801703de1a0c0e386d303db406401d41c780760f6c19a8af106e61f643418b3f0fc62a1a00bc7d90fc625f401d8683167e1f7c3f1889f038e0ad48f981ed002e00442e088df04a107b603984db2319071e2f68b3f0fc600ec1ed833500e60dcc578824f1c0d02ae0398d4f231900ee3ef889f0fc601cc8c6804b132d008e3ef889f070e00ec10e87e30fb22ebc0e380ab051e008c78781c9069a4552011c2a9067e0764011858921d20f8c831845309f207b46a29198851f1f8c0e38a1f167e01cc8c68f9107620a843f180ab03b2258419f85d912f902ae19f8073211500ee055821d0fc600ec2ac834f00220ca4039918d051e1f640d882a9167e01b40c787e707c63c1417d434f8b120ca4039918d051e22943ec81b105521eac1a7824f1a8e135c036421d8fc62762055c0ab00e646347c887d91a9e2cfa0abc157176901ce22787e3043a15fc3ef889f00e627aa10ec7df113e01cc4f5914708e6004401d921323620acc23a91e51eee1834683838d043a0a9c1b64475a25e46c42e14473a4260fb444f44718fb239d2227c7d9167e484c1b987e30817102c3e244418c9a31e221fc4dd19250fb62e0825287b7)) (q (ReplayFast.packedGroup 6 0x266c75487a91252343c0b68451087e1d1482c82e185c21f1a228c7b1154e174c11f826e887f232c38980fd02520e046b3898684971bec38f84ad008504260308309119617944ce81090496144c2288993087e265a228c89d0496144c030830908f60c1c06c810908a21d143f08aef13362efc5fa848c88a3030c4cb443f8ea21f844cd83638f661ed468787130ba61302125c47b00c20c2412586c1132d092e06c869b08f504260848061061217944ce80d914a2261c125899b07221efc67685dc8497018418485e5133a29444c388cb01b21eb43d987b50f8e1f1468785bb043a174c1db85ed0bfa05b428c85b3132e12340919113012d0426084889c842f09d464f81b28213018418485e31f32143a079c7c5042e18b206cc0d908f60184184830705821f844cd81090a261c140f787b10f663ff45de85bb0ba6143c125840f06c6307424680f31b090d8e053855484971994079c23f0921036616087db05821f841ba870501b22ef428740d988f60c1c160825504960c0c08482950ece0184079871d183a062c05380d90f9217b42f985df0a0a3a242ab40f381e6042428987051aa61232148c3b7077209ba125c47b060e0b043f08375052a018419a8ac30e0a1f6c12a8bbd199616041a7849b06061c7460e818b01b20882079c2c10fb60c0c23d830702120b040308335052a144c3f083750e0a0954079824b183a1144353424b807e062c06c87c881e70424181847b060e0b0414a876704960d8c2c0878b0f1a1e0c12a840f0bda17cc27b80f31282119460e85df0a0903ce2c0857317e210fc84f804301e60a4227bccd717a215d21b1c34f04aa0c1c1608061066a1f841ba8ac306c6062c60e849b82ae12321b1c2c10606095423c849b17ba0d8a24dc2c10fc20dd4382917a88cb0c1c160846506ea042422883350a261c14353446589363702183c0610d3e119419a4229927a08a428342c1913a071a0bbc1211bb104261838565060611ec03082c1060e1a7c18485e50a2e265c4ce90610212030c88541098e76062c39682950bca2674084858109ed042639d80a7031604247378bf106c619d40bb88c51a45159638c889c8a2f145c1838061061217944ce83030d3e0eac1d88987113a158e39d818b071e0d8a28bc061060e0c242f287c713390c1e160806108f60c0c19a8307038e1cac39d83750652145c153854580960b6a28bc18b052a1c148bd83fa823f047c2d944b381a2161425942c18582071c160889c89a712bc28242c18e0a1cac39d872d0e321f6c12a848d025211ec360829500c20b0434f8309061e266c28b85c709a5145e0c5825500c20c0c27bc98d16222d8c1d58987216a0fea269c8cb1326418419c87b3252a1d2c687823504dd0b061818335060e0ca40c580d90442171c7e1830081b30eac1d883fb216a0b6a030c9af058211ec06c89af0d820a5434c84d30aca1d143ca84f71356191c0308b7e89ef1a64269847b01b226bc36082950aca1d143ca84f50e8e163c246406189a611ec06c89af0d820a542b287450f2a13dc27c851700c21a6427a850b071a3b8c4d9869f0606191c2e386a50ac630dc6fd8597081e07fc0c58fb52082268c2a280750a0915961c68ee308f603644d7869f060618dc62b85648c6f1f1c1c6869f03121a6429d8ee31366261418a8637127a09640258d170c8217fc3e2463788f603644d786c10c6e26ac2e38bb50ac518de26986990a760e3477189b3135e261418a8ced0096345c3e281670c8209a43a0868b091a18dc3ae86aa8acb0a541fd85650f89171e3238b5e8acb0ddc4d9898515b2012c3da899f0b7645c485a842d1b81134e4d780d9071a3b8c34f87051366171c2694365824216ca06cc38d113a0364160c7db136903661c6869f06060d9423d8295130a0c5435b87e11366012c4cf86c30d9a0fec35883c322e2036416081210ac91b361c68985062a1a7c3f089b30d8606240c582c12226036412946c38be617042f342c18a260e3434c853b08f6261435b87e113660b0418a8d171ffa233478980ff106a22a473f86cd0d862f72160c9850e0a30743d9848d0582361206cc7e1136617042898ffd119a26147898d1701fa2174025874522261f1c3e2848d1542059c06c83ba8d9b144c1c686990a760d9423d8295130a1adc3f089b30096267c18a8d171ffa233478980ff106a22a473f80fd10ba1b0c31987c91976142c1dd879502c61ad44d58cf5194a12342b18b43044a08ac02186250d8b12b428246c3919a17b42ff850509822bbc4d546b78a260e3434c853b0d3e11ec14a8985119a16ec358817f031239fc31786350bfe142c3f089b31e261ec468b82530e0a13048898b5513551ac6181836508f60a544c283fb07561f844d987c700961ec41298745133e1abe382809686cb144c4d78ee313660ddc4c28bbf091a012c3da87b3133e16ec2e08705216a12b4008812306ca444c37f4699871a1a6444e46ab895e1bea34cc47b071a1a7c18187688d2704840084313856a0c4c26f4663854e0dba321c93d21c6367a2b5c6470d5215aa185c019061607e2310c643048d11de1db816c88cb0c1c19443718bda16ca020c041038d0a3665c91db2191010602087db1ce904166048ef51b9d01060208105055a0cd20dbc0d50b21010631082fb17d60102082c0410c4204140db82da8517) (ReplayFast.packedGroup 6 0xfc409f83ab076227142b285bb0bba386c2f981b30ac236fc07f4565872201c43828d53081e15547568c14833f26bc09f83ab07622714902819e8aaf44dc26f454f8742249229dc9af144e287c638897c892f26bc4cb9003143d07ce6d780b7010104b60968e2103e50ece0f883b282b317d40ac862e876720940d980cb076508e6123823905950e5e1cb8dd9036a125a0bac5f102e9145e3118612896f16f41d4c5f30a4a228c1ce84b70a7a167465d8efb07fe0ea21acc19106b1145631c89290f3a13fe18d81b2896f172c620412d8a4a04b215fc5c90f7d003600687250c760afa13dc4ff04f6189215fc2eb0f3a0a7c24a8541057e44c2244c2eb01f9069e31d870b034d04b629f812d1dd50e9665d85231c22390c69c879d1b2206cc26882a500f2122425b83a501be18ca0d3c1a70cbd0b961cf82e489ff2f1406981c911a215ea006cbb309fd002e6d78081016a037423a4009801a002400590371195144e2bc88ca8a1f2c0c46a44ff8e4a03f227dc9e90c7627920b8c16702e103864e288df135e4a241508f83073e1e72043c33b0366021c43680e089f3105c281449f8f3a0f9455440798a46397c24f807904f913d62918000813302643aa44cd87b2122a1cdc9eb144e285431d879d13b22aa415f827c833719245f68c970c921c843df8377073610b42aa808d033510167eb8a0085c30b5c31942a384da1f0c2958d0105c22c2c0ca8ab9080a407434186850a9e0a8a202c003080a0da2259c12106dd1266256801100c30184091911288e7048422c85550a9a029c1b6414b8a9a109c2398ead029512362a68515085a19bc858414b87360acc0a58f250f7d11ce75690011bb10fae1f5855088b300446f885b287d7185c30a854c860f17bc2f98a00830717dc3b5818281af3c0c6e380d685f312b4008406d83b601b2170c1671ca90b3e1708697085a325c8c5419b8cfe068c16741758bea06ca0a5c73d0086325c2a8814b0f7d00fe01f8a5b02e903366e78e65019a302209fcae90bba04fc1d187c90f8e17b428285b3099a12b42a6855504fe186c06d413f827e1f220ccc5dd0f7e1f7439381210d2613fc1538774827f2ba42ee87bf0bda14142d9819b05f2036c1838af7027e155478c866d1a5219bc0cc43078bba16cc2828e890a9a155430d8f1885f317743ee8de9027e3a242aa419b8bba1efc2d982f90fba37a409f819b0cd10be678c8b8901b50bce15983bf03d23e8c17c42c180fa2ef212ac9e509f6197a103c6f10dda1d342514103840e0824365802481b312b438040c1855a1802030c1211acd014e23d82c1052a0c1c22c80c1168a095402980610e8a040c23c87c480c3014c08180c1168a0954160806101b2123419a87e106ea0d3c561815681b303045a2805305821f841ba810308f209541a783351586036418380dd00c211ec18184730d82144c7fe8c731e260a4458840c18582014c1f58053060e018416081030fb6095406e834f0c06170468780c082070b043ed810282fb03c40ca82f3104e032a081c053060611ec18380d90582126408183c306021f841ba8255066a2b0c030817d08e61b0428989291ffa345c0778d0f03663c4c07f449b86ea2b0c08985f31ffa24a442a8d0f197601a2239c29509361e520bec7e106ea1d14889875d0096062406882db054e12cc0be81230be611ca259c5ed08e5126e14a84f50f121bfc0cb819104110f0e14a86b503c337ac2658d9d0cb5040e160805301b20c1c23d83030082126c25987e106ea040c27c90e30eca297406883c30c4a078227cc47b0582126c35a84f78c9e311a081c6b5052a06248718795020613e45be41038d6a13dc0818cdc89670b0402982db066a1f8402583748937014c16083eb00a60c041608041091a0cd406c847b09360bec360849b0d360bea24dc63f0d4d126623d82c1052a0c1c22cc6cb02dd08a60c484b282eb10fc25680110a0a05d4114435d844a0d7415385ab24910fee25782a68613173c2e58389025e21a2170c647187d08be345868903a212620f0c12302f904261598de480a72274030830900a6261c117810906ee11ec1838303052a0b841538c5921c624f40f08f5d0322348a170c47b045e1ad414a806106120b846c5810906ee036418187630f2a142c22c8ccf07f51166030830905c2362c2f28bdd13390b86030830900a6261c117847b05c20f0c1538459113a1ad48718bba887f19343b686aa85c310fc030830908f617944ce82e1133608bc084837701b20c1c06e830309360fec62c838702fe438c35a879515de142c36186350c6616ec2f6850489370184184847b0bca0b8414a8386887f0c1c23d822f01862272029c89d087e143c084806106120b844cd838108f608bc465830701ba1734061853b0936144c20e8a790f2e2a44029449b845e0184183830908f617944ce82e1133610fc287810906ee0c0c14a80d901861ad42e6849b0c8e2dfc66187948a0f07944c6449b868e1d8c8fc879507f6142c690443f80c20c242f2899d07622274183847b045e1ad403083090bca26743e485ed1b16160427b42e18fc22272117c89d00c20c242f2899d132610fc2468f6b05c208ba21fc47b01b210fc34e851288cb0574457816d0b9a2ef412180a10e2a2d3c135905a88a30e04050443f80c20c242f2899d02120c1c46580dd0fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x19542e4842f19a903ee1928de907c604c206bc193030d00fe01b89af12c20c3c09f89eb225200fc07d89970336035c113419b87420a8c29285bd05563de207dc30f1a1e27ac46f8a6f1bc60fc407d8a51001609fa07dc23f0f5a0c245ca8e211c36149c281403f827e26bc4b089eb006e1b6c07d8997074200fc6f4897d0b760ea4112923f138a48e450f40fb813629bc6f1837701f506662dd821e827f00dc2bc813f07220eac0cc85dd0f7e2bdc39a81210ee906664b089af061e02c40b3cc6f030d02c6017832f132e472c058839b0335035e1d080d705560f9c1b787a502420f8457b865500e100f6324835d095e00f207dcde9034616ec10f8ee0807f0ab42a7402f8c921c8465182cf005d00de01b8a15007e0c9c0fe80fb074209dc0dc80c9144e18ec1f5917d0f3903ee01b803f064e07f450a88df05be1eb44cb80fb12fa472c0d8831303520e447d3829701b627ec0bf8cbb0f9236cc59084d1092638443cb865e80f31f2413a8079050100fe01b803f02ce48fc8aa86711159059e30f803f92c2285446f80370f5a265c18a80fb12fa472c0d881a910ea3ab401f8a27227e44c4384840f09261e6c0b389eb0aaa0a4c0c385dc82cf188c00640fb806e0b7c0f7841102ce03ec06d87c9075605520b3ca1f22aa3c647b4892904d2059c30740fb8822289c4cb803705da03ec0cc89ea88230d3401b41b9806e09dc15483a10efe296c3ee81910372156c26788bc87d7063c5e2439b8e8a33b2114cced0c4a473c2bd414181a6290c1148b9702810dc618a895e868b255418a898a833300dc192813f075604c201fc3bf0b6100de01f80dd006e237c50a89af138a0ec40cc87c90bf217fc2fe857913d60d140bec2a10c72375c3ce8f9b0a4e05f20ccc9af006e2714150803f2326265c7f58199144e0dc44f580fb1a9e099c2ff858486e300dc2bc4199806e014c7f589af138a0a8401f859b13d6353c2ff800b0b0904f68ad8d4e81c315cc2ee858107d500de01f8a15006e289c31d80e1001e3c1c93d89d903462aa44f540e1942a00dc513863b135e0e4401f8053132e0a6c07089eb1f6627ec687858501f6099c7e4897c81f7285446f89d9001a1c945d9841d0b9e1042070c997144e285407085dd0f7e1c1407d840f1aa503ee2ee8dc10a9a031e06389fa81c328542f9829b0c76237c06e87c50e9a372c3ce852b0a66343c1d94037942a00fc070800f066600dc1558f0713b227ac5b281a3083a023479d8aa881c328544d7803f00a6265c14d80e101620dc409e89eb12fa06640d480fb143d038636d839b0b3603821cdc997135e27ec676852b092e327c585868307e202620ccca5b0c9a01c421f85c906ba010a09ec39102ed02be31280ae807f00fc6ba813d033226bc4e2853b07623fac09f800a833304f401f89af12fa271415083b1036245141ef8a1e827b00fc09e8199135e289c4be8c71068b48fc50f42e78a5e140a0ccc13d068e00fc6ba87ad068a237c50a8a2712fa265c89f81fd035214e209ec56d033204f42f98224827b00fc0cc8a15135e25f44f58997027a2582112c39105560d942f085c9008608945498e9107ce3c52000c5231a1e00020a5c6db01c312dc4f540b18bba0d9201fc0b1007e052c1738a15135e27ac4b089c507620c3c2fe923f143e18e407042e7a4a602c601f83310296035a01fc14b0a2600fc05892530bfe17f417389ea816300fc0a5851305d202c42ff85fd05cf28544d78a27132e18ec14d879d07e213fa058c51300a628544d78a27132e258414d848301362e2c7bd8bfb234a1f1411f874d05cd00fe0a59129029602c4802803f073617fc4f585770b0b144c50a89af132e287c1f88514873702c49294397847e0c22058c6db02960ba425b8370815f134c2d98123127900fe0a5833f007e0cc406b92530bda17cc2fc89fb015e48fc05840d787420aac5a4862b16c900fe0a5803f00a6035c92985f9135e27ec113d2730016271206bc14b044e00fc4cb8513067e0ba489483970b0a035a1cbc9970a260cfc1cb85c901ae17b423a85711e062c942804397932e144c06b85ed0b663c0c23a40d793b228544b0839b234a139201fc14b2252163c1cb803f02960cfc1ef80d7015f17842e480af0b1516ae4df89b9172226da2c7c2a3072f00fc0a58396807f052c894814b044e00fc2f085c914b6010c1d187f08b0b17b42b8857512823c0c280403f8296089c1b8803f0b09002e2ac8d4f0bda002a2c2c33f01af02c42f69252816314142d98941194d00fe0a5822706e200fc1d187dd138a02c406b84750bda35721b8c365072217842e48a5b0fe2010a1b2c3910f7e1f7434984af0dee0acc1538f66844f089c174819f9aaa2ba20a5c19f02960d942ee837107d615f42b9437186ca17740a5819f0c3e0dc42b9d25315b215cc90d45519a9e480435089ba86e315f42a892531d5a0dc21b2c14b054717cc929414b8f0e067c0298199054617740a58997135e27ec4b080db017e01546508f690f8a072421c86bb20650a8e1a3846306ca33b45748997054627ea1b2c3910566061c5598b891e0617b4701414b8afa052c2a8419987220d9c2ee819906ca1f721b3cced06ce2ba20cfc19f0af326bc4e28573876204fa0cfc19f088200ba2b2c5511d12185a0cfc19f0a2628544d78a27132e25844ec8bd30e4a) (q (ReplayFast.packedGroup 6 0x4099800d000e1074004802d1472288c31c87a9093e1e6c27285150b9e228a006c001026600b401780010266238c51c89dd110a16240e086b5014a26cc687813f0ab2002c4e481ab01ba003453c8e211c36149c1d9400d805e238c2dd85cf001a28ac2bf80ae835700bc4d9829b11c6259492b809b171606ac1848542827f00bc51c8d0f11c6457427a89fe814b00bc14a86b5014a2c8c693920d038504ce01785e51336232c4ce89890b9a2ef420e8a79114601f438987110f6a1e5c3cd85290a4e2aa42a18e1b026e130407f8349132606cc4b48f5316462612000c02f000204cc4c589ef06260ba402589b882670004029813f13220c4c18a895b026605043ed8a1a828300bc4fa837b143104fe3ed80010606014c13483130b4e0c5409f8141144a259c0cc863902661f443ce414180020c0c02982690626169c18a820102822574463863903f90806000826900a60c4c18185a703321734127820118ee228c178871306c108062e689f703cf148c7a741998b9a0ae45c9413f805e0b7c51c8a2312ca18e4099915d241a27fc13a87c91b2e1ea409ece1109a1000600089e508c61f6c4f8802f13de262c68b8ffd11a63c4c07f885702222b3440080fd009626e417489711d9e097c7468285003a07d402e83f50cc213cc1e9829b03ae24a426085ff0829000601782690002236450c91771ca226fc63b87b504a61ec41bb83830db61f6c01484c3143628ec263905b00ea228c70d89f50a860184166809b1c46284413580ef1351000613484630002001e3ed8007005b3c4c09e8ac7005a07f209ec7990f36079a003c02f11c628e451186390f52001c28a879d214a17fc7d488a305d636cc2e780fc800f00bc51c89290f360a7414d813f04fa27244d986db0ab23e9c10f896480031f6c017826904fe2b1c003800118ee012c789802d027a0b34176825322e20664394402d8f2e00b209ec02f1f6631ac4dd87b104a602f6382809d8eb2025a000c02f04fe001c563868304d2118c51c8001059a099c1768b5b12ca26cc92b879d17160fc47bd81ab0636002c0d983091c3500060178a3922ba48344ff80590c2232ec3ce800104ea384420480bd0401001e563826908c6001c04e82cd0581027678981fd027a00b631e802d0471001e0178ac71302487462782c704062fec41b883d013a18f46c883f5000e08ec1234293805e272469389b284ff09a413e82cd027f00bc3cd87990012079c09f8a2a84fb00bc287829b0f361e640f38a3922ba27fc13bc7c904ea0e92134c02f13362ef4017899b0b9a17944ce8e1b0f6a2644389870700fa228c46581e5131a0b344c987a9098205b4228425b8e261c44123424d8a5212542a14229978e1d047e182690675079e3ce8f1318ee079a113c2e90625089630587c902c6329204ac225012a18e456081fc812b27dc46d89d50a46107463b8a7904fa175404a849f07ea0c8a112c02f241a27744428a230c72127a10fc02f062a18e404d88e30f3a29142a0829f082e004c0f888ab108e220c2548b2f022a074c7a18be904861c5a0fecf1318ee2a4407e82eb0f3a079e14f849507ca19820e1c02f16b6365c4e441c1805e28644ee8885005e260490e8fc51be62aa47188fbf1e361324121824683730fc40f3896a8337144c271419985363e6c3ce8c6d0a4e13ca0c3c02f13de01f44f284fb1e8625c47ad82e91371059e14a86b5170505460178a391436260c89e8a2c829727c44d18c7113cd04fe862800c827b3b640d48836825b17f43a687c4821f32142a540fb8be61f143a68cbb0b7a14946d88eeb0b3a228c03d84a10a0503ae4d68d4f138503862fc8d3908720d4206bc13d1351006e00d831b0ffd00be3f0802e81630dc44ca40ad81362e542e585cf0a82378c0d58343003e02dc07540a5864a0cac0128b8080e30484924402f838e1f5c0178a32807f0ccc0c580a5021d00f61268e81015900de2e18d6c805f00dc01f802f07420cbc01e90d304b6023439a82bf1b6227aa01ec037005e00f403881250a7501c601f802f074200dc49281c3223a0cdc3cf8f21011a2bdc4f587bf033219fa01ec03f005e003c1d080370db637a419785bb007a19545bb841e807b0ea44f5402f807e00dc01780d700e200f40c38a270aa61f1c3e283ab01b6135c069832b0452287a01ec721007a472c058813f01f501c601b803f01ae04b44f589af132e0a6c51380531a1e00bc1f880dd01c201c42dd86550f76386c0a5897d18e231bc50f414b91be070434b8c33143e0e7c8aa4071935e343c06e807102962bdc70d812904d60c84317414b932e26bc14d88df00a61eb41a3839100e22bdc0c5812102a202342d68397059504b6029802f007e037401b803d01c327147f589af0ab2020201ec72106ca19542e4803c81af00bc01f80370bba3abc06b8327019a036c01c40d7805e00dc06b803f01c21774038848d15ee160423940d78bba37a41d1842d095a1912017c037005e27ac2f985250b7a035c513812d0296472c1c882af1ef1052e2a987c4825b16f42f9899711be26bc6a7829b1146372c09640d7805e052a058c6c70d3500be01f8037132e17cc0178313239602c40b380d70071059e1898037016231bc947402f807e17cc01b802f0a9200e44d78d4f02ce2712063c581018d061e28491ca807f00fc6348036827f) (ReplayFast.packedGroup 6 0x3f408d81271162216c4b981a9227a3a3412f81cb03eb006413741278f661ec409d8f1301fa04442fc8e5f0026049c32f84250595049e5da8b1104da121c0938e1106ad00563d987b102763c4c004801512e606a47c085b5196500563d987b102763c4c00a86650cba0aec3cb863d1ffa2c445da8e11091609b41ab40158276131408885f910f6369c00a40e59e261a0c382807d0e0e1c443ac80971376470c90d896d159231cc5da8cbb0236212c42d88b71d1a072c3aa81e304de2c840728b3c827b00bc0d881870d0648744ff915d0f8a32ec3e4813d15361e5c31d8e111616026209ec02f0e8a27244718705012e28ac384874d09261e6c14d813c803b00bc00e81f5142a1ad450d8a19052a07f20fac02f003a07d451c8a331a3201f40178a5d147107d60fa81871e26044c025801d0402237c4e28d270b8217cc7fe89af197603fc10fcbd31c3606ca100c2950d6a07f20f0c70503c201f20fecced15d21f0c52e85c10e0a03ca0fac02f1462007435a8ced034f1d1427b415b8c9e15ba00ec187003a286c0ad802f14ba28620adc02f143201f43268705142a1d6437d849d02261b6c46c86830b8217cc676885515d2168465d802902be0c1404c401d805e061c0ad8a3914ba00bc51c8983227a28b43268a330eb21c1437d849d1f023c4c472811301fe1ffc08d885b01fa06a474681a713be0074166805d14020fd404141a79f023c4c089812f1062044402581a91f7e004c62782c706be1ebc753415b834e297401781a7030e28c44c0921d153619943cb879916b618ec2078c4f1e3a07f4017808d1302056c0fa41fd805e131425c841b0b3a277430182cd13fd056e017868300020de44e485f302b626cc5e987e9073907d6017813711c6046c4358da1071101ee01884c7099212f433090370f2e18f475385a3105e01ec0f541a7830e1a0c0d3800903ea1c4c3888113037203fc0fe896b17a606cc2e08e1a83fb1c4c08987110236216c088884b01fe1c1c0d481e31fd22f4c3d781b306be18141ce41f5805e0024341921d13660a6c5e981b1092617cc38484c7099237f41ce41a785be061c3418009034e044c38387130e22012c08d8873116e17cc57481cb161d078e0d4825f050a075c0fa41a785be069c0d885f3028b051457441a7805e48740048705099206c44e484930be633b4574879b053e32ec3a281a7012e28aa0d3c5f3025a1b741b44187834e061c4ce81e3132e1ad40f78295005e265c4c289911196266c34181fd0f621ecc2dd813b0ba2343c1008231047e3c446c2865f130e26543cc875909963d4c04b80430806048434983ab04071bdc92441e3932e00bc4cd81e303821ec2100c0ff0896211c150892d1ea607520f1c02f034e0a5435a8187130a26744c888cb13361c1403e87110cb6142c10e85f30f6a353c3188135074d069e01781e3132e26444b48187130a2674465899b0d0607f43d887b30b760ddc09d81b1130e1744687844b047e069c12f899508061d641d58097183a04847ab869283fb00bc4cb89851322266c341870500fa1c1c3ac8097130e40140f3c3b11f0613aa0f1c02f1336078c10e87b083c700bc4c8899d1196266c38881c10f6a06c41d381c38be631ca0e0c02f043906ae11580ae830f265c77b802f132e2644465899b12d206c48288ffd055e0efc0c387b10f6629742e9837708960dbc0d380611329061e017899b02df1c1404e807c828314ac7dc8ff51c2218241368098815b1aec529401b9f4e256a000c01b000227aa052c04b1389006e017801b0002265c23e88df012b36c404d84e2803700bc0008a30801b00bc1c34007805e28c2000c02f001a014c0008375000e332a006c7db005e0004665800d06e60dd42e6833505f6006c180859314f2149c12d8140803700bc0008ccb001a0dd42e683350036025461383c2812b00bc12983748037332c73a804d05b6110400d402d864a00b2006c001199600bc006830108c60dd419a82fb012a0f6c3658295014a0e34056816f065102b617d809b015a050601783750b9a1ed41c18c77049a0bea052c335001a0292099c5a51c450296017837505f60c0404a83db064a17343da837d24960b6a04ac6390b9a3ad40d482030f360a7c63b84950a7900360068334803700bc1608374801b00bc1ba85cd05f600341c6801b059a094a00dc02f05360dd42e681e7069d00360178375000f17341a68252800300bc003898b13de012c4dc8227000e262c4f28001139a061c36d87db13e200bc4f7898b1e26345c4698ffd01fe22cc42b8111009626e417489711d9e3a3412f8fbf003209bc00981cb11460b1c3d78c04800f00bc0038053001a236450c8991062a256c2718687009605047d389be801b001c029830300020034189801b005a0c5404a8c7700962b042e681991e9e13944db8fa712a500b60b3802d0049006e01780070002014c006831506260c0c4b2802d005e288c31c89dd062a2594471809524763e9c15b89c900361e72016c1e309ba0f24752400d805e17944cd88cb133a26242e6841d14f22f0c4518797132a33bc54885430f6a1c4c70d8137089613040d88b231325001e0178001000e236450c91771322274c72889bf18ee094c3da87b10db61f6c1bb83830052286c20c905b1146386c1d4854300c2026c711826b07e226a2003c7db005e))) (q (q (ReplayFast.packedGroup 6 0x18cc5978467003d02260178a2300761e6c85287a90c72303c4e48d0d0292015c4188853011226cc9148daf1f862ba41024089805e288c31c8c0f0f52343402b8853029200ec3cd90a50ab207bc29b82df01e21b6c028858d043610e42038c090a6a259403f8089010a3bf4074835b06ee05fc1d5915080a314c402840f1805e288c6078195159a28ac0e98740807700bc51186391b2e1e744e4829b0cce26ca00cc02f14721ea431c8c0f11c627fc9488b1114560064295852d0a5e00ec4e48061018626cc64f80f101cb34c459740c385be195c2dd82f91ea100ee0178639181e238c0f88280803318e43ce829f007500560178a390012288c3d48639181e266c47180010a6e260490e8a9b0362464464084c709261e6c14d829f136600ec00c8015013b01847a880978bb6126200ac02f11c6131c249829f0f3617cc574836907fe005426a403b805e28e447189ff0076384419d407180e201ee1c08fd080e33c4431c8c0f1d521304139860680a300bc31c88e3032a004c1af879c803b1e6c1528e11067605740d98d01111e07c4253840c803300bc5158a23180a1c2456788e302f60ff400c84d4802b00bc4e488e3003201ec2494009801200543ed8a14801301c400e80150bca2d140258f1302261f6c00489c50b82297412987050e223f642fb80fd035e349c24e882b0bda18644d785a102c227ec0ac805080e3007400a85e5168a012c3ed897d138a44f452e8a270e0a1dac04b40519cd6046200ec02f0d92005200dc9bb1a4e269200ac02f030e007400a8a391466286c472801b13be012c7898d171396014435a8d191dee28b46ac89b50c760ce46c2841305361e7407e81a3041607340e4808500a90146519813d02a1006e017801511ca286c5198a39030e0004231801b1a323bdc0ad807d145a26d450087b30c760a6c1c183850f3a30b42e8861c803700bc00a88e5143628cc51c8187000214dc4c191c903523c4c68b8f81022221ec0b78cb2802b00bc00e81870002005400d88d91432285435a82951dee26a4028815b03c21ecc7ad8383070a26fc3d88d0f07e216ec2e8807101fe07dc5094051805e285477b89a91432236434189f522b6035c5da80510f66327c0ab8c7307061ec458883f10132174414884f11e4d006e00a801d030e006c04e80c301ca237c341804b1e263ff468b87b1138a03fc2dd8d27135e343c1f881f70806289c1d580af0ede08ac7ae40e58186237c382807d0e261c440ce89af05362c6402580fd138a343c1f8809702da1d142fe87c48187237c06d89fb176a012c6398f131ffa27143e48cbb01fa349c4d78c9f052205b42788ca0813b000435a8295013a056c0f0800102b63bdc35a8f131ffa345c061829b1a1e0fc456380fd02da17f40d387c481871ec42dd8d171ffa3c4c02588cd08c2268407e8071109a222c4d692230c7604b42098f730dd6081c3a78218813b3bdc289804b1e2601443d887b30b760e147fe80fd01fe030c0728d0f07e209bc0b681f70bfa2c5c3e283ab09e23c9c4dd89f9013a1c7460e86930242080a072c9a5024e2682061c04b00a21ecc1c28ef70a2603fc07e837703de118c061801f01ca343c1f8826f02da07dc2fe8b170f8a0eac2788f27137627e404e8c1d056612ca072cad9129e1f2465d8e9506ad014677b82950d6a1c1403e816f0c9a132c21f865b1376486c802899f0a3a2ed458880c30aa1006e0178187003a00540f7800114623bdc4d9801b00a2056c4ee802f07e2343c34180e5139206e404e80710bbe30720dcc02f16b628ac32e8725025a104c20d81b3109e21b410c820681cb0ec44968b1704ad0146017801d002a061c518801b1dee26cc028802f1a1e1c142ac829b14621ad4471868301ca272404e8a2b0e12124c0d1817783ba082a072c3f107622c5c201808102da1c943848ba301f901460728000803700bc0c38ef713660a6c35a89ff22ba353c4e48c9f07e21f143a2801b0186277472f8051027b027438e8c1d216a05da028c02f11c62d6c515879d025a0b9a00dc02f13fe26cc4b283931e72328200ac001003a061c00a8977036226fc0178a19142a05bc46c87b10b7617442e987b30706046c42d813d02b6274c0388a1303ea01445e981b9050a26a41628d71003507d60178a190f660e0c3d885d30ba2236409681a101ee0e5492e41b99f522f4c236801b135104f646c80fd13ea456c65d84871c222c2c92e4015805e061c34180010a6e005451888df232625f40d4913d1e263ff468b825f144e03f408d81111162216c43d81cb1d1a05b42fe87c50e8a025c38281f5196500560d8801d030e005409e800102b606e43d885bb0f660e141c1853700123ff408d8111006a214c43d888f0402087c332865f081e1e64540421f83523d6410f8071813a02bc38e8c1d078208ac038421fa2ce25ec32c8413025a081c25182190e9e2a5a100c96f196506e6382807d0e261c44326809d2386233c3d08299056221e416381b9133e03fc3d7821e827b00bc0d88001003a061c4c0921d139204f454d8df30f322d6c2078c4f013a023460e85df0aa904f601789c911c61c1404e8a2b0e12124c07289dd1f7e006601788e30536004c4d988591f4e259400c8d71047a3a32072c6b30c9e16ba00ac1b1030e1a0c0008537027a3c4c07287b10f6604ec00a80091ffa) (ReplayFast.packedGroup 6 0x5fe0bf8019228e069a0e6ca5d0b82056412241cb8242177c22c41b98cee19f4382873b034629742ef8e2d167906be2a48018834f012c0b88c89119e27044e5899f13862a143e2892916320ce42ff8177033b350407e417f803205fc2a48187064a0a543608025041e063c39b4187877e0c9436085630d3505c6360817082ff0b7c360804b1382272c494802b138605c638c869a80573f0c67a81710e81006600281c70fb60034002802b069e11e473a82fb0002006405582db0d020bec7fe8335000205bc00883d50e4a2b0c68b80fd017a0e3477b913d07b505be0b7868082f71bec24e859c815739d46a781b11dee0e3200cc3350d020c0400c80ab002205e694883d480231ec452e85bb002102ae34087110e2601045618d1701fa02ac1c680ef1252327c0b640ab9a2e0efc01ac707068e00d4055402b805600320bbc3e91a3a05b205ecd0f01ee1f143e385fd08ed00d62f98929197600d2015c00505f600040158301017a0f5400282fb066a1a040008d85034606a41ed86b502b605da05ec00500020bec01583010d0205e400f80bd14b905e6002801882c31514340402f805e151a039c02f00e5057e01783f282af00bc68d4153805e357a0a8c02f1109051e017920c827b00bc5f14127805e2ad208cc02f151d04260178b5a81db00bc39440e9805e4572073c02f2321037e01791b6819700bc63540c3805e49da04bc02f245101660178058812700bc515408f805e288a041c02f147101d601785ea80bb00bc50c402b805e39d41ba8683005601041ea801714ba18e461685bb19ea17b4282849d0dd500ae19a80190056007a01ac5f30f921c4438985c1006a004c44781b31a1e057c0658092805700bc1ba85c11cea1ed41bb849b14c60e3200fc0ab00c20a9c2df802a803300bc19a854506e9004e389825c800b001450a87db0025004603080ab07f60042009c02f000a286450d80091422264446c8d170026297442a8cf70052130c03a4013805e001450c80091322012c4df80010026025c03090b51bb1004e0178a1914363d1c509807d0f8a17fc0fa40058012001400987db143d004e0178013146200240098ac1000a2d141f685e5168a044c31c86730b823ff452e91ef0f6a0444041837713f600641af849680330abc0bc87450ee212ec82c40138fb600160178387001200040028019003e023c7fe8d170096272c31c86731582004c02e80c31306037c33389b481bf34440e88520818718e40d48fe080bb00bc31c879d0ce6345c7fe8035111e046c45b8853022221ec07e804b0a6e01745478a2d1ab2297420084210c1a0f5a02ec6390f3a207c4e585370db601744c18667136a030c1d582a7028e13840428757102607aa061c35f0157018404b810880270a6c4da83bf158218e408880ff00261edc4c1815103523f8405581b3088e039c59840ab82a6444c65b408f809618e433980091582000429b8ea9181e1ea468b8361022203f42ff8fa91a1e207c5668ab90f920eac0b1808f0ab202ac02e80c30ada074c03e8b2f20ba101c70c844c819714c42e084a50b41030e4cf87b712d901763cd8c4f00ba0d4a055c009158218e4339804b1d52303c3d48d1706c217fc7d48d0f0f92058c0478111159a1e7400980af015607bc0e98b2f087a0b82055c29900021f241d58ac10156030c03080971bc9030e03e8f43068102be2e08092815704440098299200a3d647508fbf082a2542047ccf50f92195c31985c105ae32944fc89a513760184061405d83522b3c02e84010399007e002801900122b044ce8051003e2d3c2e9898704a61ed41bb81c3011301846ec40518c72303c75486731b1626346398361007700d47d4822523f900ae2578500803f267431c867306c217fc68687c5130e3dac0178ea906c2112c68787b5130a16ec10e80af00c20f4200cc0050012289400085370012264c00c801f11b63ff47898d1701fe22cc42b8847009627042ac802b12f200ec1f8805080773c4c46d8ffd1a2e012c07f88b301fa20ac01d888b109a1e5c10c808903961c1c6ab8d85040e157c21d40899e26236c7fe8d17025e012c07f88b301fa20ac01d884710ae00ac0ea886f104a1e6c3cb81f7080630a41dd82ef010a032c29a83d31c362c8432e80df0f5e0b2201dc5f319da415429985c119761d542768bd5015500ae3cb81a9227a078c7468f431fd2097c0e58c490055007e004899311b6012c7fe8d171e26270407f88b3003e25e401d80890f3a321431d8061039615b42f685fd0a0230a425683f11ea226aa044c29b00a3199c4d5403b8be641542e081cb0739007e7fe8f131a2e03fc4598857108e03f40d4913d03c6097c59e81cb05361e741fa808f04dd006646d915913ee31cc7fe8f13197600546398f131ffa187200ace11090900160178009000214dc4cd8a23147218e460787a9002a00642ac803b0f3642940448347003e199c4d98f830292057402b888f10a6086402886db00c2001482e84010a6a01fc16483771bb100c63128500800b00bc31c8c0f0f521e6c7c1815d115e05244348821214a238c38b80311cda130c1c482c900fe0d4c002840720b618b459880df0f86051a028c02f147228ac8db817b080e2ea200fc02f0f3642940f787a90c72303c2f98ae900a23ea4687816313660c947d382ff12ca072407685611b66)) (q (ReplayFast.packedGroup 6 0x64c35491c912da414446789b71a2e01544e183391a8203fc42b8037243626ec2dc81a10f9232ec0e48fa902c63af44018632806f1aa4323856b113207ea00dc01900061aa43238037003627c409e899d1a32307c3da87b118ee0e0c35c8a2d13961c143868d27023a26d407380891bc2066a073c8e50fa2280421b84cc81130a2c03a401b80320a54354864703fa026c04483471a4e0ba428985cd177a0794382811d01e617b403a89f9003602f44c6407596be0a9c49e81230a0216cc0a784cf00e902260738987169e06fc04440e7959206fc02a409b86b237e201bc2950032000c3548647179a064c2cb802d006e267468c89b50096272c04d8a5d0e0a1a6a04dc6a90c8e072c0dc4037825200640c98bcd0d52191c0fe85df00620224090869308e616cc59280368113144c02a8987130a26546868a51022e0ce41f740558096267c05e89c280631aa4323875903a1000e00c8003026606c402a8e7519961a0410082db0e32192434085cd011200c40fb40898a4a17cc3e2874502f500c60308089071e42d412584ad0ebe00c202ac133000600643298055144a27c404188e5027a26740a991c880ab000c09981b100aa026c0738e7d011e3b7449481af0db6078425b8ee9053606ac8a2409b800604cc0d880550032194c2e68bbd15ea1ed41bb81610136264c4b48251079a17b42f981d31329026e2e687b506ee090c0f28af50ca6345c0f1809b13ee28740d38fa70a3225741758444813717343da86b91a2e090c70d88a30ca6026c0ee828903a9026e68b85cd0f6a090c70d81e515ea0b7c0fc853d0a86026c7d38ed9079a27e20fcc653098e00ac014409b813609c41e6894a82c317343da8bbd0486386c4518af5036225b47f88987079a345c01484c720b614f42a1879701360b147f0826a80ab262c76888d313ce26e44b88d17079a24a44f4816113461af40778bd3034a01540b680fd085220cc2e881f90f62416c071818482c30b7c0a28160840301045de41f7844206ae1d581aa83eb17340794133800600643298133144a27c404188e5027a267472889cb02a731dc0a987b504860ddc35c81e3145a14641758dac83c71b6c01484c3098e18b429e85ed0a4a074a0b0c3bf035504ce001813302c20ba41a3829500321b0432981e303ea01fc0f281fd03ba26320fac50f0db61c6425b81f5011e3b1c0748ee9197610ca0fac5cd0f6a03cc1bb85ed03a5078e001816105d204cc1a382df03c201fc2e681e51c3627dc01589f883c30efc36d84b7035504ce0b0800302660ba20d5c061113504ce14a80190d82194c0998b0d011e24a40d580930c7e33d47e185ff07561edc0f08ee883571b6c3248719096e01840d585ed03a616cc28084cf216906ae3e280f30e8a16ec0d586fc82670d1c14a81fd177a173457a870511461ed470d80f306ee17b40e9813303ba26544c289930c7e3f0c0f0c2e50e8107765de85cd0f6a090c70d88a315ea31dc35c81a703aa18fc3a38fc31b5a02f40ab84d10a4e222c1328ba883ab2bd42e68029135a131c82d80ef0a86026c1354133877e3e9c09941d380c2140425782b30cc506764c585071cf905ae4dc888103ca26ea0b0c00302c205ac465898b1cfa264c4c389950b9a2ef412881170e1a17f45a7817784e63f0a0b5c1ef02d6012c047809301be18fc6868dd714a203c20b5c0c31102233c4e089c3114602f40d085fd005505860b880188007000c00c833502c206c416d83011cea05ac1a784790ada05e20b5c2db060205ac1ea8681066a2b0c00c817718d20e320b0ce7502c20c0456186810cce0e340b883d502ef24a4687817702af345c19c819c817b345c05e4003800600640ab81d2802b03f4243801482ff25ec948897282af006400181b102ae451c90d88cf138226ec4b687c50f9232ec5a08a850c921c6489089b7044a0e642684157800606c40ab899d1326261c0b5899520c205fc31f91e682af000c00c815703a7451c8e44157800606c40ab80e7011e3b74494816b035f024c638802a82af00640ab82b3151600620d3cd17143a26ac05ecd41067202f407e417f98d200620a2c5f30b8205120b5c367003d055e46789c112da345c1e689291386192438c9121136e055c4cf81cf1a1e03bc0d281b301fe10a428885d1061605aa0abc9c1020b0f3470a89c280ff023c0748cf50125000e00c86c1052a000c4ce807f131a2ed43a290610c921c64890816880ff000c4c98e7d133a0a5400c86c100fe26140d7898903fa24a40778d0f00ae05740a48853111e20c40828347003e2654830863f0e822f1c19c843d09462ea4375870f04c504164c28e7d130e401490483b11b5e1b6c75d820480ff39f446580190cce261c5a789291a1a375c0d9807f1c2a265203fc117067203fa001c29500321b040bf8083011e000c0748cf50f8a024c3a286490e322aec3ca9121081e142c75f815708d5000e0bf808f01062c3414a80190d820414774829b034e0ec41dc83b70a923afc0b8809301be18fc0968ced0d161e74117805702ba000c03f8853111e2ea4164823504c5069e0d3842b1f861f1c04987450c92074638c8168834f2aec7e18092820b0a5436083250cce22040d3842b0f6e041401283ab21d21cdc1078ae90b7e19d417b857b08fe32620d3c2df011e1b040f78abb012618fc6868dd701e1) (ReplayFast.packedGroup 6 0x29743da8377006a0ce465e8a26806b00a408d874b091d00b60e782ef016e02ec8a284ef076e0eb40b6842914923a4c141401980062d142e085e5002e007c34f80050002287c46f89af0536025468b91ef003200ac02d8a2680571d2c30681cc802f00040038017003e000c2f28003168a17043e0847b000a194c0008a1f11be26bc4be80a5053606940e79145068e1ec458c82ef016a058c01580db005a18b426180288057237c5a285c101ba138c4f5858116b215d421c85ed0c321a3c317862d04b2139c135401f8006019400f40178002001c0018b450b82007c2f2801700a6001406e8001143e237c4d7829b03360ba4063811314ba21543da81590a9227647eb89fb0042096477f86191d5500862e083550be205d4135905b01fd007e0018b45000217048f7401993b215244f54017867a000c008c3cb0261000e00680018fb60064001801700a60c0c00086a900220b6c15785b680230064001801700a63bdc19a804d1ce9000600c8e750006005c0298ef709be0cd4188868105be000417d844f035202ac16d816f002236141ea4019802e000c0298ef706261794001801700a63bdc18983030362261c0f482fe802f1f6c00f800300a6006419a8e75069e00841808e750d02012c16d805b07aa010400b87b3252a0ddc5524021866a000c180805300021a0402582db02f20b7c04e852b015d006600f800306060064465899d1326362c4c68021132200ac2ab894d052a1b0401a80251312083c2218225194a07243e480b90d1a32ec21a40358006007c00c89930056267401089910aae1b044c6803508562aec02c4035931a39f40f28344805726346c5899d0006014c16f80dd006a00ac4c44035933a00844c884db0339008673e88cb00a1006600f800300a60b7c18a80210032255c4b3895d0bf200d40158952806b000c01a8059a52202c201ac5f900060c5476183130d820a543248719224207d41a240198042000c1898315003e014c02c8099006a029c189831505be006415783bf05d201d40748ec7011e3afc0a38b8c80eb01d41bd89f680eb1734044929b0a1e1ed410982c317b614fc2a189f9139e3dd43cb85270832055c37989291a2500d600f800300a60c54189802100b202642058303016600d4001830300a60c4c0108099003e0c5402c840b01660b7c03a805e81671c6432486c1052a0efc0b49113019e0624752810d03fe19e203ac0210006014c00f83150626016403a40a7810628944f887d1014e28b204cc0030626026402940a7833236b204cc1db04650226287809480eb012c0b5405985be061c26d8171003200d6041804b1395006600c805e8043000c1898315003e014c00080590042255c4b38ec312ba231c4ad85f90c721f2435383ab005e31cc01a807c80b3016450d8083144a277c500863900963f5c35389cb013a046202cc31505be017c02c916d00fa3214353405f81d23b1c047802b1d7d016636d804b00b227044fb89d50282027202cc2df006e051404e40379376486c4db802b844a077a010c6cb0041007e00f802b003e0cd400180531cea3e9c16d818d009900ae19a800306520c441ed868100a6012c33382da803f000c1818053003e00ac2ab829503b605ca018c45321d21eda015c00300a63e9c015818d20a100ae0018053031a0c4a00fc01f0056232c4ce8e7d03821a42015c003000200c42ab80530cce00ba00fc0010006014c16f8037119626744c88e7d1c66264c339892900aa261c015801f132901565a78d0d06c100de000803100060c544ad8ec312ba18e4353802f003e01f2018c00300a60c0c06640038fb6000a016c63f0b820ce442a8513022607b407f89a512e621bc14d874b02b20ef453b401b8bde167a00cc04b138226dc4dd8a851696270a001c01b005a006400186810136010452e402d80361a040168ccb0032000c04d82008037006c5868083006200dc76885bd01f60ea201bc01b010600c42f9801900061aa432387c50e8a00dc02a8ec7196a3f5202ac193004e3b7475f8bcd0d52191c5af810103762dfc21c80b30086063c5b9840f1ce23b0c2c0818b014e2f4408340378d5213da018c01b1cfa020c586801900061aa4323802d1da200c40d88881013601540498ec701d2051c02c8275162232ec708819509a20a6c06283d903d500c67688083161a1aa4323809b012600c4149888107e20a6c01b8ec700b20f642f48216806f2f2c312807480633b44323803101c23b1a018c00b037e3ba2016c01b0106000c00c802d036231bc440402d8032064c5e686a90c8e0a542cb802d0062177c77480371d8e2d8c2398880806f2d7c5e58625023e24f200dc0030d0600dc00d808913e2239404a899c80370064001801b013600dc354864700aa017c4f8813d133a28b43e8853f0f6a1ec438682bd048618843ce405f80be141c4c5405f8196006402f85130132228c05e40cb93d207944fc40bd817a2b640d04099a2e202f4920405f80be1ed41bb8e2302460bca02fc5cd2482032c4698bb50bf22c443a280f70376058c678405596be2df402f85c300e9006e01b801b0362006400186a90d06472482889b90186233c5de809b02d602243828055051615ac15880d5191e11d201bc019000631bc01b40898b8217cc36187c51976228c70d8e3f0132068412840378032000c00d809b0362)))) (q (q (ReplayFast.packedGroup 6 0x38445228dd7045213e400e40178012004c02e808f010618e4607801580023b1c4408083002e023c6eb82a9063a35dc02e8639161a03a403f9291000e1f1460e8745002a14ac680879d0892021a00ac001063a0aa401d91890ca230e2009c0090026005450d80d7137d005600180130012005451288e51402272c4da863905421e7433980e5090e20fc7be8aa7007201f200ac0130012011400a8023a2b2012200acf1115ae0152009c0090026286c4fa801503ca279200ac0090026005450d800313ea180c46c85c104a10056000831d055235dc009800311b200244fa89bf143628448ad8bb50e8a1d443a99163142a30746398251002e174492e8231008612b484040138012004c0118a2513ee3c4446d9159169e3ff465d80148047000c00980090c722b043398035140200f43e889f10f3a2a442eb82a501fa125455f820d111611a46ab8023094e1124206403d801200d45008ac10c720004154831d20ae28b46bb800d183a3ff40f6803b2186462402180c90ca2064401e403b8002176c2568617029a0b6201acac1000a004e16f8009138226ec4e586391d5219cc3d48d1f1376233c90d8b1118e600ec26840098012004c2ac805a8013000c0098009006a284450d89bf11b226a433589e522ee375c6878929054224b46d787470f6a11941cf80f8806b004c0048035144a27c447289cb136a18e45a78ffd054219cc07e82eb0f3900d60098009006a27044d589e71e2217345a78d0f1ffa386c150804c806b002431c8ad70ce6015402940238a4a17147c980910045004e00480131102023c041805d1da2375c4948d0d032a2ae40d9836b161a00d43a280df000e019476e80590e0a307418d88970252364407f406580020c74047805d04f618e476882a90ab20f1c14a862500ca01a42b88705067e197c82e8b910d96068c2548c11041101960f7805d011e0b7c21c858c8027000c0008ac10012004c50d89bf13ca45dc5de825104a61c142f98a1500b2444c3ae81b68027000c0098ac10012019451289f11396260c09e8eb50c722a445a7812f091220843ce853f0a7a0a9428b809e80cb2b0400480531e2200144f38bbd0b9a2d3c70d8ffd178612dc382807d04e62db402cc0010552194437d86fd095e065c87484be8027000415483c700122b0402c8a2513e200344e58a1b027a0a545a78bc30c721ec412986730e0a004c459806500d214946d884e30a2e14f2034c00104f618942b8857b067e0354365911302c9019631c843900621a2408a89df18ca1d5a02cc0010012014c5608059142227948bb8dd7177a2d3c68689290f6a06cc1bb837f01fe131c39f854280b30004004805315820c7c788800513ce2ef42e68ffd169e2f0c382807d096e386c13987c70e8a04c487484af2101014e00189c11372030c4df87a9177a24a43da8c2d0142228c0b640098ab2002402d80531582019402c89c1133e272c4b689bf1df63ad468781c309810196560806500d228944da86871306353431c82a11ffa2d3c75a8bf914ee03fc27883f880d32b040348a1112ee48e44d440699e2200144d580491ffa2d3c68682a11ea617f4034406580022b044e0899f139625b44df80ef1d6a3ff46878929098205b42e988910f6a0ddc09a8137055a2f7c4a8846d0481016e586808f1102020c02e8ee9012e18e415080ef15d22c5c7e18d0d125a36bc02b81490102108c429883107a601dc773866080a70024029804480b3016450d8d63135101665608ad306fe0e0402c8a25136a18e41508ffd0f3a0d7c088405980e217cc024405383de002401c805180fa32141298051234e286a028c0030f660dfc1c0865f1cda1242026cf531851012e00080a92212177c2ed858a808b2704467899f139626fc31c8673181e343c26085d30083094c01cc61f0001002600488810106023c02e8035069a037a01ac001055241643e381c9005f0eac25f40098012007a010c5c10d21007e00f801b80022b04154831d069a01f4642825300361ecc5088a1b14260e041bf8c0f0ba205da00fc9c1139625b41e6834d13850026000800915a60ddc8de81b500010026004800115820c7c15486f5078e12d42ed86250d8a01f4642801b0f66284450d8a1307020dfc60781768037000482b8a1d145a19cc02a400980020c7c15489bf0dea0f1c82b85db0c4a1b144e140059e220152001c2b50003000c00081c680070004003801b00a60014001800900022d142e08c6f23dd006e01080030bca001401a801f00360c4c693802e80372d140048653239a006a00fc00307961794002801f02aa0c4a00fc035000617945a28001000a00240c9801e806b000c6e280048043000c2f28b45000a00d401c80530012194c01085130037000408989d901b627ec42a8a5d1b7e006c0144021800a00e401a80030bca00045a280530226144c06e89af13b2066c2e0885514ba0a6c4f587b502b216040108259008900e600280031b8a00d42f28b450002036c01c801e806b000c2f28b450002001401a80530012064c037801e806b000c2f28b450002001405683130012064c71c801e805b2bd4469401f811227aa00cc9a503ca268a00bc60b076a1f22002c001000e00044cb8019002e007c34f80050ca6000450f88df135e25f405289610536073c8a2804b034a2c641d582ef017600b40068b450b82) (q (ReplayFast.packedGroup 6 0x1d1433584550f8d015e0008651009e014c22e84ad0ae215ec86180f51c5d014e280850502863592028c5e71a9e049a027c5bf095e14042698143183a4202021c001046e07bc00d800b00120c0c0258d3b00a2005c02140478f8e17f422a4043800235dc37a8c1d0bb61b1401d85ed1a9e26a200dc00b18d2006a020c4ab210100ce00085810dea40e426c9102805300049138590804b00042be86f50a36109c023401980fa2d3c12987b3027a173492085d106fe3434469804e802f0ab4000400b8002000c00489c1119e272c005850d133e08dc1878ae5137e254431c892901de1b0c1b1804b00b6343c4dc80c30b561b6c0b680a0801700044e0800b046e04144b6400b8002187c02d40098012005c00340098fb6005c0038033002e01744408009003200a475f815f1da23afc0a88083005600940058ee8805701740418b0d1d8e03a403c40259d7e00ac06980d51d86009419f81671dba39c421c864f0c8616fc2b84029802e006444080091da2017404180291dd2002c09f402980ba020c58682df069a04245898ec701d209da00cc0170106220400480411d7e010c57480290002000c041805d162e1f1c3e48b0d0d0603a46868b110032024c0848d5307d21d3c32f840f0836104c41f805702ba06cc881884b111e3b0c1038215085206b40f883f703e6075a014c0170106220400486831a1a014c7748097054229440148daf162e3d4c36f818100ed014e7f18008809f03f4139862680873f8c04b4041802e220400480831fc63ba46a785ed171203a2019c0330011005e0048017006704940004017802e00cc5a2402b80020c7415481e905f9005e006802b00b6002400b804f00fa1ecc1bf83811ab604f48bb80ed0c7639b40968d0d008603f200bc017006700ac1f6401780ce00cc00b802b00fa356c3d987b100b60ddc09d837f0082014c50d8a2d140226d46ac8c7d098a1872029c02b00fa014c3d84041800203240314033800200ac03e87b306ee00cc0204067800200ac03e801704a61ecc2dd837702764424020805b00c6014c50d89df090228b44b389b51ab2361431d82a1081e1314209879d0aaa0d24046808521ad014e1bf802b00fa356c09d80090d06019c02989a90cd6343c3a6874f0ba24972029c37f027618ec7368d0d025a03f41f4805280cf00a44d6406380020aa418e8587205e068c04680631b0a274c4bb83cf12b5018e00082a913ae257c1e7897a80b701f46ad82530f6604ec4e189bf0c7639b402d40418002005c012802b00120cc435a829502ce445c10881c90346010450d8d85145901060158041125a26b46c289a88083270c6c289be8057006400440298542079a00cc3df0001005e00c8009002e00a40c986ad168a00ac3d885c513d500ae00086470e0a44e200cc0010012005c0148019001e2d1403f8b4508ae0fb45a2864d0ed62e8452e81971671006600180188053003400bc7db002d00665a2806714b9005e00080090d66018c00b800f239a01a4014802b0082191c04d8019010e02048c289f0810f0a84500917313f249bc7bd83e90a3d006600c89b4808301040408a1b136a27c409e87d10eed020693a801880d3018c00480170d66115c16680690c8e205c35187830b2901a60048253027a030c005917080c7000400486b30326005c007815b239a00a4015804100c602fc150927514f63bfc50d83af169e01a4129807d145a17443d9863b022e0d2c07f86ed0de213b40d94069969e24e40e487590d4a3ff421c8567090e1e5c33980fc80c700040048193002e056c00791cd0d6600a4020802b08c61a0c4da89a915b23c449378ffd169e32ec20a80ff0e9a2c84278884710ae03ac2b482850b32038c6da896a808328044fa89a5198e3c446868ffd169e0ec47a980ff0c5100ae4b3894f16c6255a014c9cb12a2486c4cf89bb0f8a2f9465087450872117c698401780021acc154831d0b6d0026034800700d200245a2801714ba018c8e680410ca6021a00bc069008202040048b4514ba2b4c1bb80890486018c8e68653143e27144ec89af12c22d3c150802b144e00a400b84c3098e37fc4be4089800206f42c340818082018c0348009168a020452e91cd0ca62d14043c5c115a6090c4e28b4f18d2287c4f589af0a4a14f41508dad08b50206020800100122d1452e87050d2901fe06d89fb135e30844b0404180122d142e0804080c7018c034800680eb237c03a406380b2037403f800900d22d140318071021501be49a80811665018e0008b45001e0aa4647806f14ba1c1403e80630ee216a43e786511edd020600080a905e901fe560806900122d1403ac4e313d501c600091092342440a037c249000101a63ed800880b7000c4df86730895016680c800080ab143c46940538f8e29441398117135900260009019001100fe000803f00020f7439d831d095a0a1c80a84d90c2d0136000831d0d7e0aa4325828c8093000418e82a91aee1cec1ee842d0bb6088c238404586fe03f4014804388de189a01ec0010c9212b492d8625050e2ddc28240358002430c02181c523ee0002010c001063a1afc811401d8006008200bc0c10001004e00083330b0212c2004c0090026023c440808300ba3b1c31c80171dd20a842ae879c802f004c02e808f0c720024763808311022c3400b8ed1028e1e7431c8d1f054a) (ReplayFast.packedGroup 5 0x17fc025817d1da1002e00082df000a023c440800b01ba020c02f8bc50cf633a40e483ab0e822ba43e380930e8a013a005c001001e0134000808f00ba18e400782df01062c340058ed106d609ec49480199d8e03a41d28b108017000400782a9010604ac19680e9031e00bc3e440058016006400f805900121b9c6ba80230a1a006c560830d000a26a200fc0010032002c0f78237003e003c00d89df158228944e589b51402286c5a782a10c721e743398bcf0c39007e004805712a20c3c4cf401b8002000c0118929001203740078ac100362d3c6eb8d0d02da09ac42f8261063209bc15083b11d75006e004921b137600dc4db87c905c6329200cc00b0012006c00c801f0042009c4ef84051449009e361801d062e232200fcac1060e170452e801d0c5a28945008a1b098618e40f640198002006c0058237003228944728a01143618e477881ec8037000400580090606006c0168a2513060c5c4b3801f009201343e8813d13e2009c205803f0272446a016c01b001600240168653009205ac70a80cb067200d418b817f12f100d602a8b4f1a1a00d42fc85fd22e600f201ac5e70f8a17347a0402d803e006e000823705be002c00483030032289450d89cb140218e45a78673005a006c4b3813d13e2453c3098bda805b000400188e503de0374045831913be21845e780fe8033000411b800b00120c0c00c806c8037000415486f50bb6006c1b6856508e1006e00082a90dea176c14a84270aaa006c16981db0205006e69b80008033000c0f782df0012037418c885f10c2219441d8ac1003205ac6868b4f030a2c84130816d01fe375c7888a10803300040da832c8017002400d80431aea037437386c30002010c00d80091aea003c009802d00162d3c00c865301ba343402885fd006a01143d8803d0e1a48ac4d64045a48217340a58970807b1ec402287b4806b000400483030e3200f401a90c3037a460200cc0010086006c0048d75001e2b04181801301ba002c5a7805b00a217b42fe8019008e1d140294047808e19aa029c001009e194422e80530ae215ec25680d101ea430c91b82dd0e0a068c5de82548027000400985812072440c2ed84308087000400d800b001208dc02b80dd001e010c560807b09c600cc0cf805a80670004156803280af34ec5a78d0d00c60c3c4d588cd00ae26a2031cd0d169e2574463895b00af24a427e4043800208dc00d800f01ba010c0058b4f00b601442fe80190002002c00d804301ba08dc0078b4f00ae016e0018ac1144a286c09e89b504f227c431c86731f36150c54882d480af000411b801b001e2b0406e8043001601442f685fd00ae))) (q (q (ReplayFast.packedGroup 4 0x1f6c00c400f801e0044002800918d2160c18687db12f9003e0008011000a2d14004800f002a2ccc05a80d300e5003e00780dd003e0092007c00100220014010800f168a170452e82530e0a1f6c14780710ca2060c085402180de0002008c009004200440114021803e001c00f80dd0042009600280751689008600480110042008e00287db1a65008600080050fb6004406e808b0066001c4e289d9000a2d1446f89af13f6036c2e08b4f14ba2b4c2958b530bf636f412184e8803f1f6c002401b8fb62d142e09286802300140048303002100664b0831712f90016002800c802b3b741868ee8800b0014005d23f00010016000800500323afc047800900163b0c18b8edd046e017431c830f1dd2020c44089290f5234340ae80f111120054768815f00ca00aa00ac001000a00240058ec3061e3ba418b8edd011e08dc02e863901061ea44408d0d01e224a415483030dea005438e803b078e33b40148745008100660008005011e00240058ec3062e3b7411b805d0c720c3c774808311022c343d489291a1a0574078888900363b441b580650031006e0008005011e020c004800b1d860c3c77483171dba08dc49482a9002a00c4012400b800200140418881011e00240058ee9012e0c3476e823700ba03740418b0d12522ba43e480e90bf2) (ReplayFast.packedGroup 3 0xac41a6801907a9001e0018ac2800b1a04001c005228e000c003800b0fb6002400180390106037c6764009800600e45a2808301be0014047805d004a3b740139059039e3ba2001c00b0012006c0014009800a000c00883c51979000e0028009004a009c0878ac1190a01f400283470f621ecc3398e6d0276000a004c00d000a008c88980090d5e1ec2004c5c10011008e1168022801300240024027802231d2012c00500031e1c000402381460002010c6f50001007e0ec80008007000c2254019a0ae000200ac31d000100461c58000801f0cc40004009800201841168dd90ca2409438e80d8800b0024008800f000a)) (q (ReplayFast.packedGroup 2 0x241c6800d1996001400182fb0c722a440778d0d125205b40018005000e0bec2eb8f1101f90036001800900d60e3416d8e75060200341ed80110652003c00f801280230ec42ec400d80120032007cb63069d00360018e7505b60e341d8830105a2005c001800f05f6008438e803a8013000c00282fb002a) (ReplayFast.packedGroup 1 0x400181c68003002c3ed80590002000c0028007003a39d2000c003001239d41808027071a00041ed803918e20f52000c0010013000c1808e7505b6)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h81 h96 h97 h105 h112 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3353,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z990,Z4131,Z990,Z990⟩,(R u1 Z1649 1),Z2393⟩,⟨⟨(R u1 Z379 1),Z3642,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,Z1832,(R Z2593 u122 122)⟩,⟨⟨Z569,Z3969,Z569,Z569⟩,(R Z1374 u123 123),(R u71 Z2000 71),(R Z2751 u125 125)⟩,⟨⟨(R u48 Z746 48),Z4046,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1491,Z2253,Z2858⟩⟩,⟨⟨⟨Z187,Z3417,Z187,Z187⟩,⟨(R u81 Z1035 81),Z4155,(R u81 Z1035 81),(R u81 Z1035 81)⟩,Z1715,(R Z2432 u112 112)⟩,⟨⟨Z443,Z3756,Z443,Z443⟩,(R u57 Z1229 57),Z1869,Z2643⟩,⟨⟨Z616,Z3992,Z616,Z616⟩,Z1404,(R Z2063 u112 112),Z2784⟩,⟨⟨(R u81 Z840 81),Z4065,(R u81 Z840 81),(R u81 Z840 81)⟩,(R u96 Z1520 96),(R (R Z2300 u61 61) u173 173),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3489,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1076 6),Z1752,(R u57 Z2502 57)⟩,⟨⟨Z486,Z3895,Z486,Z486⟩,Z1280,(R u6 Z1920 6),Z2686⟩,⟨⟨(R u70 Z667 70),Z4010,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1420 96),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2804⟩,⟨⟨Z884,Z4084,Z884,Z884⟩,(R u96 Z1562 96),(R u48 Z2332 48),Z3211⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3582,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),(R (R Z1798 u67 67) u97 97),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z529,Z3933,Z529,Z529⟩,Z1327,Z1958,Z2706⟩,⟨⟨(R u7 Z701 7),(R Z4028 u56 56),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,Z2188,Z2837⟩,⟨⟨Z931,Z4113,Z931,Z931⟩,(R u96 Z1614 96),Z2363,(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3376,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z999,(R Z4136 u56 56),Z999,Z999⟩,(R u1 Z1656 1),Z2399⟩,⟨⟨(R u1 Z386 1),Z3651,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u96 Z1194 96),Z1840,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z576,Z3977,Z576,Z576⟩,Z1379,Z2005,Z2759⟩,⟨⟨(R u96 Z771 96),Z4051,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1505 u32 32),Z2263,(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3427,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u81 Z1043 81),Z4159,(R u81 Z1043 81),(R u81 Z1043 81)⟩,Z1731,(R u48 Z2444 48)⟩,⟨⟨Z463,Z3811,Z463,Z463⟩,(R u121 Z1246 121),Z1880,Z2674⟩,⟨⟨Z633,Z3996,Z633,Z633⟩,(R u96 Z1408 96),(R u57 Z2074 57),Z2788⟩,⟨⟨Z860,Z4070,Z860,Z860⟩,Z1526,Z2306,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3501,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1091 70),Z1760,(R u121 Z2519 121)⟩,⟨⟨Z495,Z3905,Z495,Z495⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1925 6),Z2690⟩,⟨⟨(R u70 Z674 70),Z4014,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1429,Z2158,Z2818⟩,⟨⟨Z898,Z4088,Z898,Z898⟩,(R u96 Z1566 96),Z2339,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3602,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1127 7),Z1812,Z2570⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3940,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1339,(R u7 Z1971 7),Z2713⟩,⟨⟨(R u71 Z714 71),Z4032,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1466,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2841⟩,⟨⟨(R u81 Z939 81),Z4118,(R u81 Z939 81),(R u81 Z939 81)⟩,(R u96 Z1621 96),(R Z2379 u112 112),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3384,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,Z4147,Z1003,Z1003⟩,Z1695,Z2421⟩,⟨⟨Z425,Z3689,Z425,Z425⟩,Z1202,Z1846,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z580,Z3982,Z580,Z580⟩,Z1389,(R u48 Z2022 48),Z2770⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4056,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,(R u96 Z1511 96),(R Z2270 u112 112),(R u128 Z2902 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3446,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1057,(R Z4163 u56 56),Z1057,Z1057⟩,(R (R Z1742 u66 66) u97 97),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3818,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,(R u121 (R u81 Z1257 81) 121),(R (R Z1900 u69 69) u97 97),Z2678⟩,⟨⟨(R u6 Z642 6),Z4002,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1412 96),(R u57 Z2081 57),Z2793⟩,⟨⟨(R Z870 u17 17),Z4074,(R Z870 u17 17),(R Z870 u17 17)⟩,Z1547,(R Z2324 u105 105),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3521,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),Z1772,(R u121 (R u81 Z2532 81) 121)⟩,⟨⟨Z507,Z3915,Z507,Z507⟩,Z1307,(R u70 Z1941 70),Z2695⟩,⟨⟨Z682,Z4018,Z682,Z682⟩,Z1434,(R (R Z2166 u105 105) u122 122),Z2823⟩,⟨⟨Z916,Z4104,Z916,Z916⟩,Z1571,(R u48 Z2343 48),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3610,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1144 71),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2580⟩,⟨⟨Z554,Z3949,Z554,Z554⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1977 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 Z723 71),Z4037,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),(R (R Z2217 u105 105) u123 123),Z2846⟩,⟨⟨Z954,Z4122,Z954,Z954⟩,(R u96 Z1627 96),(R u48 Z2384 48),Z3322⟩⟩⟩,⟨⟨⟨⟨Z161,Z3390,Z161,Z161⟩,⟨(R (R Z1025 u5 5) u17 17),Z4151,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z1704,Z2427⟩,⟨⟨Z434,Z3703,Z434,Z434⟩,Z1216,Z1850,Z2630⟩,⟨⟨(R Z601 u5 5),Z3986,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1396 u32 32),Z2043,Z2780⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z4060,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1516,Z2276,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3472,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1069 6),Z4167,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,(R u57 Z2490 57)⟩,⟨⟨Z478,Z3825,Z478,Z478⟩,Z1272,(R u6 Z1912 6),Z2682⟩,⟨⟨(R u6 Z651 6),Z4006,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,Z2124,Z2800⟩,⟨⟨(R u81 Z876 81),Z4079,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1553,(R (R Z2328 u105 105) u125 125),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3547,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1110,Z1789,Z2551⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3925,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R Z1319 u122 122),(R u70 Z1949 70),Z2699⟩,⟨⟨(R u7 Z694 7),Z4023,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1453 u61 61) u157 157),Z2170,Z2833⟩,⟨⟨(R u81 Z925 81),(R Z4109 u56 56),(R u81 Z925 81),(R u81 Z925 81)⟩,Z1576,Z2354,(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3633,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),Z1827,(R Z2589 u122 122)⟩,⟨⟨Z560,Z3959,Z560,Z560⟩,(R Z1370 u123 123),(R u71 Z1993 71),Z2742⟩,⟨⟨(R u71 Z730 71),Z4042,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,(R Z2221 u123 123),Z2853⟩,⟨⟨(R (R Z976 u52 52) u148 148),Z4127,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u128 (R u96 Z1633 96) 128),(R u48 Z2388 48),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z992,Z4133,Z992,Z992⟩,(R u1 Z1650 1),Z2394⟩,⟨⟨(R u1 Z382 1),Z3644,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1163,Z1833,Z2594⟩,⟨⟨Z571,(R Z3971 u56 56),Z571,Z571⟩,Z1375,(R u71 Z2002 71),(R Z2752 u125 125)⟩,⟨⟨(R u48 Z752 48),Z4047,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1499,Z2257,(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3422,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u81 Z1037 81),Z4156,(R u81 Z1037 81),(R u81 Z1037 81)⟩,Z1716,(R Z2433 u112 112)⟩,⟨⟨Z446,Z3769,Z446,Z446⟩,(R u57 Z1232 57),(R Z1874 u5 5),(R Z2644 u123 123)⟩,⟨⟨Z622,Z3993,Z622,Z622⟩,Z1405,(R u57 Z2067 57),Z2785⟩,⟨⟨Z845,Z4066,Z845,Z845⟩,(R u96 Z1522 96),(R (R Z2301 u61 61) u173 173),Z3052⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3491,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u6 Z1077 6),Z1754,(R u57 Z2505 57)⟩,⟨⟨Z487,Z3899,Z487,Z487⟩,Z1281,(R u6 Z1921 6),Z2687⟩,⟨⟨(R u70 Z668 70),Z4011,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1421,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2805⟩,⟨⟨Z886,Z4085,Z886,Z886⟩,(R u96 Z1563 96),(R u48 Z2333 48),Z3231⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3585,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1122 7),Z1799,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z532,Z3935,Z532,Z532⟩,Z1328,(R u7 Z1965 7),Z2707⟩,⟨⟨(R u7 Z703 7),Z4029,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2838⟩,⟨⟨Z933,Z4114,Z933,Z933⟩,(R u128 (R u96 Z1617 96) 128),Z2365,(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3378,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1000,Z4137,Z1000,Z1000⟩,(R u1 Z1658 1),Z2401⟩,⟨⟨(R Z391 u137 137),Z3661,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1196,Z1841,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z577,Z3979,Z577,Z577⟩,Z1383,Z2011,Z2760⟩,⟨⟨(R u96 Z777 96),Z4052,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1508 96),Z2264,(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3441,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1045,Z4160,Z1045,Z1045⟩,Z1733,(R u48 Z2450 48)⟩,⟨⟨Z466,Z3813,Z466,Z466⟩,(R u121 Z1249 121),Z1881,Z2675⟩,⟨⟨(R u6 Z635 6),Z3997,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1409,(R u57 Z2076 57),Z2790⟩,⟨⟨Z863,Z4071,Z863,Z863⟩,Z1534,Z2311,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3505,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1093 70),Z1763,(R u121 (R u81 Z2523 81) 121)⟩,⟨⟨Z496,Z3907,Z496,Z496⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1935 70),Z2692⟩,⟨⟨(R u70 Z676 70),Z4015,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1430,Z2161,Z2819⟩,⟨⟨Z903,Z4089,Z903,Z903⟩,(R u96 Z1567 96),(R u48 Z2340 48),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3603,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1129 7),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2571⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3943,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1973 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z717 71),Z4033,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1468,Z2201,Z2843⟩,⟨⟨Z942,(R Z4119 u56 56),Z942,Z942⟩,(R u128 (R u96 Z1622 96) 128),(R Z2381 u112 112),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3385,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,Z4148,Z1004,Z1004⟩,Z1696,Z2422⟩,⟨⟨Z428,Z3690,Z428,Z428⟩,(R u96 Z1204 96),Z1847,Z2623⟩,⟨⟨Z590,Z3983,Z590,Z590⟩,Z1390,(R Z2034 u56 56),Z2771⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z4057,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1512,(R Z2272 u112 112),(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3469,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1063 6),(R Z4164 u56 56),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1743 u66 66) u97 97),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3820,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R u121 (R u81 Z1260 81) 121),(R (R Z1901 u69 69) u97 97),Z2679⟩,⟨⟨(R u6 Z644 6),Z4003,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1413 96),(R u57 Z2083 57),Z2794⟩,⟨⟨(R u81 Z872 81),Z4075,(R u81 Z872 81),(R u81 Z872 81)⟩,Z1549,(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3524,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),Z1777,Z2541⟩,⟨⟨Z510,Z3917,Z510,Z510⟩,Z1312,(R u70 Z1944 70),Z2696⟩,⟨⟨Z686,Z4020,Z686,Z686⟩,Z1439,(R (R Z2167 u105 105) u122 122),Z2824⟩,⟨⟨(R Z919 u17 17),Z4106,(R Z919 u17 17),(R Z919 u17 17)⟩,Z1572,(R u48 Z2345 48),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3611,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1146 71),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2583⟩,⟨⟨Z555,Z3951,Z555,Z555⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1978 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u71 Z726 71),Z4038,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1479 u125 125),(R Z2218 u105 105),Z2847⟩,⟨⟨(R Z972 u148 148),Z4123,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u128 (R u96 Z1628 96) 128),(R u48 Z2385 48),Z3323⟩⟩⟩,⟨⟨⟨⟨Z162,Z3412,Z162,Z162⟩,⟨(R (R Z1027 u5 5) u17 17),Z4152,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,Z1705,(R Z2429 u112 112)⟩,⟨⟨Z437,Z3706,Z437,Z437⟩,(R u57 Z1220 57),Z1851,Z2639⟩,⟨⟨(R Z602 u5 5),Z3987,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1400 u32 32),Z2049,Z2781⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z4061,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,Z1517,Z2283,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3473,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1071 6),Z1748,(R u57 Z2493 57)⟩,⟨⟨Z480,Z3854,Z480,Z480⟩,Z1274,(R u6 Z1914 6),Z2683⟩,⟨⟨(R u6 Z653 6),(R Z4007 u56 56),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,Z2126,Z2801⟩,⟨⟨(R u81 Z878 81),Z4080,(R u81 Z878 81),(R u81 Z878 81)⟩,(R Z1555 u32 32),Z2329,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3550,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1113 7),(R (R Z1794 u67 67) u97 97),Z2560⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3927,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R Z1320 u122 122),(R u70 Z1950 70),Z2700⟩,⟨⟨(R u7 Z695 7),Z4025,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1454 u61 61) u157 157),Z2181,Z2834⟩,⟨⟨(R u81 Z926 81),Z4110,(R u81 Z926 81),(R u81 Z926 81)⟩,Z1578,Z2360,(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3635,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),Z1828,Z2590⟩,⟨⟨Z563,Z3961,Z563,Z563⟩,(R Z1371 u123 123),(R u71 Z1994 71),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z732 71),Z4043,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,(R (R Z2222 u105 105) u123 123),Z2854⟩,⟨⟨(R (R Z977 u52 52) u148 148),(R Z4128 u56 56),(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u96 Z1634 96),(R u48 Z2389 48),Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3373,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z996,Z4134,Z996,Z996⟩,(R u1 Z1653 1),Z2396⟩,⟨⟨(R u1 Z383 1),Z3645,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1187 u32 32) u56 56),Z1837,Z2606⟩,⟨⟨Z574,Z3973,Z574,Z574⟩,Z1377,(R u71 Z2003 71),Z2753⟩,⟨⟨(R Z760 u32 32),Z4048,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1500,Z2258,(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3424,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1039,Z4157,Z1039,Z1039⟩,Z1718,(R u48 Z2437 48)⟩,⟨⟨Z459,Z3773,Z459,Z459⟩,(R u57 Z1235 57),(R Z1875 u5 5),(R Z2645 u123 123)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3994,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R u96 Z1406 96),(R u57 Z2070 57),Z2786⟩,⟨⟨Z856,Z4067,Z856,Z856⟩,(R u96 Z1523 96),(R (R Z2302 u61 61) u173 173),(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3498,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1086 70),Z1757,(R Z2511 u17 17)⟩,⟨⟨Z490,Z3900,Z490,Z490⟩,Z1286,(R u6 Z1923 6),Z2688⟩,⟨⟨(R u70 Z670 70),Z4012,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1425,Z2154,Z2806⟩,⟨⟨Z889,(R Z4086 u56 56),Z889,Z889⟩,(R u96 Z1564 96),Z2335,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3586,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u7 Z1124 7),Z1800,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z538,Z3937,Z538,Z538⟩,Z1333,(R u7 Z1967 7),Z2710⟩,⟨⟨(R u7 Z704 7),Z4030,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2839⟩,⟨⟨(R u81 Z935 81),Z4116,(R u81 Z935 81),(R u81 Z935 81)⟩,(R u96 Z1618 96),Z2372,(R u128 (R Z3311 u112 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3380,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1001,Z4138,Z1001,Z1001⟩,(R Z1661 u161 161),Z2419⟩,⟨⟨Z421,Z3663,Z421,Z421⟩,(R u96 Z1198 96),Z1842,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z578,Z3980,Z578,Z578⟩,Z1384,(R u48 Z2013 48),Z2761⟩,⟨⟨(R Z787 u112 112),Z4053,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1509 96),Z2265,(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3443,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u81 Z1048 81),Z4161,(R u81 Z1048 81),(R u81 Z1048 81)⟩,Z1736,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3816,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,(R u121 (R u81 Z1251 81) 121),Z1886,Z2676⟩,⟨⟨(R u6 Z638 6),Z3998,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1410,(R u57 Z2078 57),Z2791⟩,⟨⟨(R Z866 u17 17),Z4072,(R Z866 u17 17),(R Z866 u17 17)⟩,Z1545,Z2317,Z3158⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3517,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1095 70),Z1768,(R u121 Z2525 121)⟩,⟨⟨Z500,Z3909,Z500,Z500⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1938 70),Z2693⟩,⟨⟨(R u70 Z677 70),Z4016,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1431,(R (R Z2164 u105 105) u122 122),Z2820⟩,⟨⟨Z905,Z4102,Z905,Z905⟩,(R u96 Z1569 96),(R u48 Z2341 48),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3606,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1130 7),(R (R Z1821 u44 44) u164 164),Z2573⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3945,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1974 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z720 71),Z4034,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1476 u125 125),Z2203,Z2844⟩,⟨⟨(R Z949 u67 67),Z4120,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u128 (R u96 Z1623 96) 128),Z2382,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3386,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1013,(R Z4149 u56 56),Z1013,Z1013⟩,Z1698,Z2424⟩,⟨⟨Z431,Z3696,Z431,Z431⟩,(R u96 Z1207 96),Z1848,Z2626⟩,⟨⟨Z596,Z3984,Z596,Z596⟩,Z1391,Z2038,(R Z2776 u56 56)⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z4058,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,Z1513,(R Z2274 u112 112),Z2908⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3470,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1065 6),Z4165,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1744 u66 66) u97 97),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,Z1269,Z1905,Z2680⟩,⟨⟨(R u6 Z647 6),Z4004,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1414 96),Z2086,Z2796⟩,⟨⟨(R u81 Z873 81),Z4076,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1550,(R Z2326 u125 125),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3545,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1103 70),Z1778,Z2547⟩,⟨⟨Z519,Z3919,Z519,Z519⟩,(R Z1317 u122 122),(R u70 Z1946 70),Z2697⟩,⟨⟨(R u7 Z688 7),Z4021,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2168 u105 105) u122 122),(R Z2829 u56 56)⟩,⟨⟨(R Z921 u17 17),Z4107,(R Z921 u17 17),(R Z921 u17 17)⟩,Z1573,Z2346,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3613,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1148 71),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2586⟩,⟨⟨Z557,Z3955,Z557,Z557⟩,Z1356,(R u71 Z1988 71),Z2729⟩,⟨⟨(R u71 Z727 71),Z4039,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1480 u125 125),(R (R Z2219 u105 105) u123 123),Z2849⟩,⟨⟨(R (R Z973 u52 52) u148 148),Z4125,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u128 (R u96 Z1629 96) 128),(R u48 Z2386 48),Z3325⟩⟩⟩,⟨⟨⟨⟨Z163,Z3413,Z163,Z163⟩,⟨Z1032,Z4153,Z1032,Z1032⟩,Z1707,(R Z2430 u112 112)⟩,⟨⟨Z440,Z3742,Z440,Z440⟩,(R u57 Z1223 57),Z1852,(R Z2641 u123 123)⟩,⟨⟨Z609,Z3988,Z609,Z609⟩,(R u96 Z1402 96),(R Z2059 u112 112),Z2782⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z4062,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,(R u96 Z1518 96),(R (R Z2297 u61 61) u173 173),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3475,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1073 6),Z1749,(R u57 Z2496 57)⟩,⟨⟨Z481,Z3866,Z481,Z481⟩,Z1275,(R u6 Z1915 6),Z2684⟩,⟨⟨(R u70 Z661 70),(R Z4008 u56 56),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1418 96),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2802⟩,⟨⟨(R u81 Z880 81),Z4081,(R u81 Z880 81),(R u81 Z880 81)⟩,(R Z1558 u32 32),(R u48 Z2330 48),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3555,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1116 7),(R (R Z1795 u67 67) u97 97),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z527,Z3929,Z527,Z527⟩,(R Z1321 u122 122),(R u70 Z1951 70),Z2703⟩,⟨⟨(R u7 Z697 7),Z4026,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1455,Z2183,Z2835⟩,⟨⟨(R u81 Z928 81),Z4111,(R u81 Z928 81),(R u81 Z928 81)⟩,Z1579,Z2361,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3637,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),Z1829,(R Z2591 u122 122)⟩,⟨⟨Z564,Z3965,Z564,Z564⟩,(R Z1372 u123 123),(R u71 Z1997 71),(R Z2748 u125 125)⟩,⟨⟨Z735,(R Z4044 u56 56),Z735,Z735⟩,Z1488,Z2251,Z2855⟩,⟨⟨Z978,Z4129,Z978,Z978⟩,(R u1 Z1644 1),(R u48 Z2390 48),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3375,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z998,Z4135,Z998,Z998⟩,(R u1 Z1655 1),Z2398⟩,⟨⟨(R u1 Z385 1),Z3647,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u96 Z1191 96),Z1839,Z2613⟩,⟨⟨Z575,Z3975,Z575,Z575⟩,Z1378,(R u71 Z2004 71),Z2758⟩,⟨⟨(R u96 Z768 96),Z4049,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1502 u32 32),Z2259,Z2892⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3425,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u81 Z1041 81),(R Z4158 u56 56),(R u81 Z1041 81),(R u81 Z1041 81)⟩,Z1730,(R u48 Z2439 48)⟩,⟨⟨Z460,Z3810,Z460,Z460⟩,(R Z1237 u17 17),(R Z1876 u5 5),(R Z2646 u123 123)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3995,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u96 Z1407 96),(R u57 Z2072 57),Z2787⟩,⟨⟨Z858,Z4068,Z858,Z858⟩,Z1525,Z2304,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3500,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1089 70),Z1758,(R u121 Z2516 121)⟩,⟨⟨Z493,Z3903,Z493,Z493⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1924 6),Z2689⟩,⟨⟨(R u70 Z673 70),Z4013,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,Z2156,Z2817⟩,⟨⟨(R Z897 u66 66),Z4087,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u96 Z1565 96),Z2337,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z315,Z3598,Z315,Z315⟩,(R u7 Z1126 7),Z1806,Z2568⟩,⟨⟨Z544,Z3939,Z544,Z544⟩,Z1334,(R u7 Z1968 7),Z2712⟩,⟨⟨(R u7 Z706 7),Z4031,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1465,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2840⟩,⟨⟨(R u81 Z937 81),Z4117,(R u81 Z937 81),(R u81 Z937 81)⟩,(R u128 (R u96 Z1620 96) 128),Z2374,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3382,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z4139,Z1002,Z1002⟩,Z1693,Z2420⟩,⟨⟨Z424,Z3670,Z424,Z424⟩,(R u96 Z1200 96),Z1845,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z579,Z3981,Z579,Z579⟩,Z1385,(R u48 Z2016 48),Z2762⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z4054,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,(R u96 Z1510 96),Z2269,(R u128 Z2900 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3445,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1054 u69 69),(R Z4162 u56 56),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1741 u66 66) u97 97),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3817,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R u121 Z1255 121),Z1892,Z2677⟩,⟨⟨(R u6 Z641 6),Z4001,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1411,(R u57 Z2080 57),Z2792⟩,⟨⟨(R Z868 u17 17),(R Z4073 u56 56),(R Z868 u17 17),(R Z868 u17 17)⟩,Z1546,(R (R Z2323 u105 105) u125 125),Z3178⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3519,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1097 70),Z1769,(R u121 (R u81 Z2529 81) 121)⟩,⟨⟨Z506,Z3911,Z506,Z506⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1940 70),Z2694⟩,⟨⟨(R u70 Z679 70),Z4017,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1433,(R Z2165 u105 105),Z2821⟩,⟨⟨Z907,Z4103,Z907,Z907⟩,(R u96 Z1570 96),(R u48 Z2342 48),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3608,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1139 71),(R (R Z1822 u52 52) u164 164),Z2579⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3947,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1976 7),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u71 Z721 71),Z4036,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1477 u125 125),Z2214,Z2845⟩,⟨⟨Z951,Z4121,Z951,Z951⟩,(R u128 (R u96 Z1626 96) 128),(R u48 Z2383 48),Z3321⟩⟩⟩,⟨⟨⟨⟨Z141,Z3388,Z141,Z141⟩,⟨Z1019,Z4150,Z1019,Z1019⟩,Z1701,Z2425⟩,⟨⟨Z433,Z3701,Z433,Z433⟩,Z1212,Z1849,Z2627⟩,⟨⟨Z599,Z3985,Z599,Z599⟩,Z1395,Z2040,(R Z2777 u56 56)⟩,⟨⟨(R u81 (R u65 Z830 65) 81),(R Z4059 u56 56),(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1514,(R Z2275 u112 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3471,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1067 6),Z4166,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1745 u66 66),Z2488⟩,⟨⟨Z477,Z3824,Z477,Z477⟩,Z1271,(R u6 Z1909 6),Z2681⟩,⟨⟨(R u6 Z650 6),Z4005,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,Z2117,Z2797⟩,⟨⟨(R u81 Z875 81),Z4078,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1552,(R (R Z2327 u105 105) u125 125),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3546,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1105,Z1780,Z2548⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3921,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R Z1318 u122 122),(R u70 Z1947 70),Z2698⟩,⟨⟨(R u7 Z691 7),Z4022,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1451 u61 61) u157 157),(R Z2169 u122 122),(R Z2830 u56 56)⟩,⟨⟨(R Z924 u17 17),Z4108,(R Z924 u17 17),(R Z924 u17 17)⟩,Z1575,Z2348,(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3632,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1150 71),Z1826,(R Z2588 u122 122)⟩,⟨⟨Z558,Z3957,Z558,Z558⟩,Z1365,(R u71 Z1991 71),Z2736⟩,⟨⟨(R u71 Z729 71),Z4041,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,(R (R Z2220 u105 105) u123 123),Z2850⟩,⟨⟨(R (R Z975 u52 52) u148 148),Z4126,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u128 (R u96 Z1631 96) 128),(R u48 Z2387 48),Z3326⟩⟩⟩,⟨⟨⟨⟨Z164,Z3415,Z164,Z164⟩,⟨Z1034,(R Z4154 u56 56),Z1034,Z1034⟩,Z1710,(R Z2431 u112 112)⟩,⟨⟨Z442,Z3749,Z442,Z442⟩,(R u57 Z1226 57),Z1858,(R Z2642 u123 123)⟩,⟨⟨Z610,Z3991,Z610,Z610⟩,Z1403,(R Z2061 u112 112),Z2783⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z4063,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,(R u96 Z1519 96),(R (R Z2299 u61 61) u173 173),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3488,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1074 6),Z1751,(R u57 Z2499 57)⟩,⟨⟨Z484,Z3868,Z484,Z484⟩,Z1277,(R u6 Z1918 6),Z2685⟩,⟨⟨(R u70 Z664 70),Z4009,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1419 96),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2803⟩,⟨⟨Z882,Z4083,Z882,Z882⟩,(R u96 Z1561 96),(R u48 Z2331 48),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3581,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),(R (R Z1796 u67 67) u97 97),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z528,(R Z3931 u56 56),Z528,Z528⟩,Z1322,Z1952,Z2704⟩,⟨⟨(R u7 Z700 7),Z4027,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1456,Z2185,Z2836⟩,⟨⟨Z929,Z4112,Z929,Z929⟩,Z1586,Z2362,(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3641,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1156 71),Z1830,(R Z2592 u122 122)⟩,⟨⟨Z566,Z3967,Z566,Z566⟩,(R Z1373 u123 123),(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨Z739,Z4045,Z739,Z739⟩,Z1490,Z2252,Z2857⟩,⟨⟨Z980,Z4130,Z980,Z980⟩,(R u1 Z1647 1),(R u48 Z2392 48),Z3352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
