import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227913) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 14630469649) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 140202699612375)) (node (node (lf 1695879) (lf 3424567) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 125358553464916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15503777987) (lf 128108608643271)) (node (node (lf 5838659603) (lf 3506533) (lf 5838659603) (lf 5838659603)) (lf 7583703085) (lf 15906611405) (lf 1080994218401956012)) (node (node (lf 14832345243) (lf 12483338298) (lf 14832345243) (lf 14832345243)) (lf 136351858458776) (lf 12617996332616565440534) (lf 679987))) (node (node (node (lf 172037) (lf 3178773) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 92369177608216) (lf 125906229469349) (lf 125906229469349)) (lf 1441185969645944864) (lf 23622975520)) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 126458467762266) (lf 1417261) (lf 1417261)) (lf 14564253833) (lf 16712016103)) (node (node (lf 1261025489527685128) (lf 3375473) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 483379) (lf 16040730831) (lf 132507192090831)) (node (node (lf 4228112407) (lf 16644087928) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 14564384921) (lf 140754200232120))) (node (node (node (lf 1122313) (lf 3244315) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 117659019165736) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 8634112179769926238370)) (node (node (lf 1220629) (lf 3211601) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 139653412798566) (lf 12685025453) (lf 12685025453)) (lf 50033081294923) (lf 131407546245291)) (node (node (lf 32437539397651) (lf 3473785) (lf 32437539397651) (lf 32437539397651)) (lf 1387141674136125460) (lf 1080978823360118928) (lf 9372026984762097385646)) (node (node (lf 2214846489) (lf 14227767303) (lf 2214846489) (lf 2214846489)) (lf 33539064504365) (lf 122610379350171) (lf 1720444884026638398))) (node (node (node (lf 1417349) (lf 3162411) (lf 1417349) (lf 1417349)) (node (lf 92919941079177) (lf 131953475846196) (lf 92919941079177) (lf 92919941079177)) (lf 117111747289283) (lf 128108474179749)) (node (node (lf 117108525670547) (lf 3391835) (lf 117108525670547) (lf 117108525670547)) (lf 11879702699) (lf 1679437) (lf 68727060930637)) (node (node (lf 120407194820755) (lf 3473791) (lf 120407194820755) (lf 120407194820755)) (lf 4228276263) (lf 186922681532436) (lf 132507192074417)) (node (node (lf 6644129827) (lf 1015815) (lf 6644129827) (lf 6644129827)) (lf 103916332548268) (lf 6376087631) (lf 3195139)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 15435874321) (lf 55528894341157) (lf 55528894341157)) (lf 8523341855) (lf 140202699579599)) (node (node (lf 927837191354318982) (lf 3359035) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 136353669906516) (lf 102816082665643) (lf 102816082665643)) (lf 118211393151171) (lf 1071984270166999238)) (node (node (lf 118207768879251) (lf 3424615) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849709) (lf 5436465223) (lf 69826572574823)) (node (node (lf 12684861589) (lf 14362386518) (lf 12684861589) (lf 12684861589)) (lf 33539064487963) (lf 12617996332616565440534) (lf 2039929))) (node (node (node (lf 1220741) (lf 3326229) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 117657945423896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 175926021586976) (lf 6778806307)) (node (node (lf 3422740499) (lf 3227973) (lf 3422740499) (lf 3422740499)) (node (lf 7315234859) (lf 14630748250) (lf 7315234859) (lf 7315234859)) (lf 14027366537) (lf 16175145189)) (node (node (lf 101715094462601) (lf 3482023) (lf 101715094462601) (lf 101715094462601)) (lf 3959840787) (lf 14966972615) (lf 132507192058031)) (node (node (lf 10805829783) (lf 17046741118) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 136903762026649) (lf 25502392428))) (node (node (node (lf 6198790635083801870468) (lf 3391779) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 783718705347707014) (lf 15704850472) (lf 783718705347707014) (lf 783718705347707014)) (lf 15235342531) (lf 55531981545509)) (node (node (lf 46732801122323) (lf 3391829) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 17047568510) (lf 15906349229) (lf 15906349229)) (lf 113813212455107) (lf 131407411962027)) (node (node (lf 50031738707987) (lf 3219847) (lf 50031738707987) (lf 50031738707987)) (lf 101716973740197) (lf 5704933395) (lf 62129856716849)) (node (node (lf 270365) (lf 14630469639) (lf 270365) (lf 270365)) (lf 68723570860061) (lf 122060556427418) (lf 140203773386943))) (node (node (node (lf 1679533) (lf 3309867) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 116560715481146) (lf 128105521160359) (lf 128105521160359)) (lf 15369609413) (lf 1062975421309026468)) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (lf 11745452199) (lf 5436448837) (lf 13429734148748914294828)) (node (node (lf 981871590655615122) (lf 1089543) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396149972701069334) (lf 121510330671253) (lf 141303419347153)) (node (node (lf 12013838499) (lf 10200743953) (lf 12013838499) (lf 12013838499)) (lf 1564735) (lf 8523604055) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 16107044881) (lf 95119098552483) (lf 95119098552483)) (lf 139650796044462) (lf 1144036915530088606)) (node (node (lf 401425) (lf 3277117) (lf 401425) (lf 401425)) (node (lf 129205167038635) (lf 125358687682646) (lf 129205167038635) (lf 129205167038635)) (lf 8486466157489704943750) (lf 1071983720075411622)) (node (node (lf 963853893275631750) (lf 3195245) (lf 963853893275631750) (lf 963853893275631750)) (lf 1080961229026328720) (lf 6375989323) (lf 69826572574767)) (node (node (lf 1302559) (lf 15301910628) (lf 1302559) (lf 1302559)) (lf 11584834534455803985946) (lf 122060287959190) (lf 3080313))) (node (node (node (lf 73735) (lf 3277079) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 15704719384) (lf 56627600613411) (lf 56627600613411)) (lf 5033730115) (lf 15772459235)) (node (node (lf 82814444134824463330082835) (lf 3227975) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009381) (lf 131956697071716) (lf 4094009381) (lf 4094009381)) (lf 15638077577) (lf 15638241449)) (node (node (lf 119309428007061) (lf 3473779) (lf 119309428007061) (lf 119309428007061)) (lf 12550824099) (lf 1712209) (lf 131407411994831)) (node (node (lf 12819095707) (lf 10200743943) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 52232909905947) (lf 208915598770236))) (node (node (node (lf 368669) (lf 3309861) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 1603336999258325028)) (node (node (lf 46732801187861) (lf 3539285) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 16644014200) (lf 3288719399) (lf 3288719399)) (lf 129206375243971) (lf 1071986469458690218)) (node (node (lf 10404369013426501148690) (lf 3441021) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916265447573) (lf 6107586627) (lf 13577312605488510795824)) (node (node (lf 88521156264080) (lf 15435874311) (lf 88521156264080) (lf 88521156264080)) (lf 8389107757) (lf 121510733455565) (lf 1153061708313116862))) (node (node (node (lf 647185) (lf 3375413) (lf 647185) (lf 647185)) (node (lf 128105521160357) (lf 126456320278586) (lf 128105521160357) (lf 128105521160357)) (lf 1630279) (lf 61029808365607)) (node (node (lf 7822230220957683957892) (lf 3473761) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452263) (lf 13758980293) (lf 132507057873101)) (node (node (lf 4093878299) (lf 1187973) (lf 4093878299) (lf 4093878299)) (lf 170428463366166) (lf 118761551593620) (lf 9445818464107210014928)) (node (node (lf 15235080355) (lf 12080021521) (lf 15235080355) (lf 15235080355)) (lf 8523341883) (lf 52232909938767) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 3293455) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 1015825) (lf 125905692565667) (lf 125905692565667)) (lf 4228358193) (lf 23623090256)) (node (node (lf 1450129) (lf 3440961) (lf 1450129) (lf 1450129)) (node (lf 129205167022243) (lf 136353804124246) (lf 129205167022243) (lf 129205167022243)) (lf 13356277897) (lf 128108608659625)) (node (node (lf 18143619768341) (lf 3244399) (lf 18143619768341) (lf 18143619768341)) (lf 434227) (lf 7449862223) (lf 13503584177088541343790)) (node (node (lf 6375612447) (lf 1917061) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 14564384981) (lf 141303956054201))) (node (node (node (lf 1122439) (lf 3490073) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 139648178307096) (lf 56628003266595) (lf 56628003266595)) (lf 5570617411) (lf 15504007363)) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 15705358438) (lf 11611234469) (lf 11611234469)) (lf 1044953874094915720) (lf 16712016041)) (node (node (lf 7969822186296669536392) (lf 3375481) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661834789) (lf 12396716465226540220432) (lf 140203773452495)) (node (node (lf 14966841503) (lf 12080021511) (lf 14966841503) (lf 14966841503)) (lf 4094124085) (lf 1558297154224209946) (lf 210015244632158))) (node (node (node (lf 1286289) (lf 3408169) (lf 1286289) (lf 1286289)) (node (lf 1333088032240467976) (lf 119858847760436) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 11953868503918561476612) (lf 130307497681093)) (node (node (lf 86321931657363) (lf 3473751) (lf 86321931657363) (lf 86321931657363)) (lf 7449468971) (lf 129207314800843) (lf 1941613)) (node (node (lf 102814874558611) (lf 3359103) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 186922681647172) (lf 141303419363565)) (node (node (lf 3422855203) (lf 16107044871) (lf 3422855203) (lf 3422855203)) (lf 95509714816837451367415836) (lf 121510666272924) (lf 17249059056))) (node (node (node (lf 1433745) (lf 3506485) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 12483264570) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12027664488512300269574) (lf 1612349146651181094)) (node (node (lf 2080579607) (lf 3375461) (lf 2080579607) (lf 2080579607)) (lf 3288719401) (lf 14832771277) (lf 132507057823949)) (node (node (lf 10478020867438799962132) (lf 11275378728) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 136901614280857) (lf 52232641470487) (lf 9445818464106941382832)) (node (node (lf 1351717) (lf 14227767313) (lf 1351717) (lf 1351717)) (lf 8523341871) (lf 69825364451359) (lf 3547567))))) (node (node (node (node (node (lf 548883) (lf 3326217) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 14630920282) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 122610245099679)) (node (node (lf 1433759) (lf 3473719) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (lf 14430101703) (lf 131407277777095)) (node (node (lf 5838725143) (lf 3539301) (lf 5838725143) (lf 5838725143)) (lf 7583703081) (lf 8707854109071898132676) (lf 1067481769849749676)) (node (node (lf 10805813397) (lf 14227767301) (lf 10805813397) (lf 10805813397)) (lf 136351858360472) (lf 1540282755446358038) (lf 203416228479026))) (node (node (node (lf 303109) (lf 3195157) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 98966247473176) (lf 125906229502117) (lf 125906229502117)) (lf 175926021685296) (lf 1859683)) (node (node (lf 3422724115) (lf 3490115) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 15705260122) (lf 3288703019) (lf 3288703019)) (lf 15637995657) (lf 136904835915945)) (node (node (lf 1261025489527668744) (lf 3408241) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 417827) (lf 13893198023) (lf 132507192090799)) (node (node (lf 6375596055) (lf 1015813) (lf 6375596055) (lf 6375596055)) (lf 105015911276715) (lf 136903762043033) (lf 136904768684216))) (node (node (node (lf 9739988966106397196292) (lf 3277083) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127004935774371) (lf 119858042454056) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 1876069)) (node (node (lf 29138736029715) (lf 3260753) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 16108044400) (lf 15906250925) (lf 15906250925)) (lf 50032947060803) (lf 130307900334251)) (node (node (lf 50031738724379) (lf 3506553) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 5839167571) (lf 9372022478413690945710)) (node (node (lf 270367) (lf 14228185172) (lf 270367) (lf 270367)) (lf 33539064504349) (lf 121510733373595) (lf 141304358887647))) (node (node (node (lf 1679493) (lf 3195179) (lf 1679493) (lf 1679493)) (node (lf 128104447402149) (lf 136351522422836) (lf 128104447402149) (lf 128104447402149)) (lf 125907840311491) (lf 1062977070778040516)) (node (node (lf 117110136283283) (lf 3440987) (lf 117110136283283) (lf 117110136283283)) (lf 11879702695) (lf 5436448843) (lf 68727060930605)) (node (node (lf 120409073901723) (lf 3506559) (lf 120409073901723) (lf 120409073901723)) (lf 4228276247) (lf 121510599237829) (lf 141303419363537)) (node (node (lf 87650737709102135901454371) (lf 1106044) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916332548252) (lf 8523604059) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 15436226662) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866543) (lf 140202699579551)) (node (node (lf 1187857) (lf 3391803) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 14228095060) (lf 129204361732267) (lf 129204361732267)) (lf 127007486173379) (lf 1071984270166999206)) (node (node (lf 118208171548823) (lf 3457383) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849705) (lf 6376005711) (lf 62129856897103)) (node (node (lf 14832345237) (lf 14630469637) (lf 14832345237) (lf 14832345237)) (lf 94902964506261946789871642) (lf 122610110881991) (lf 3080313))) (node (node (node (lf 1351813) (lf 3162391) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 119856968712216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 175925887369248) (lf 6913024067)) (node (node (lf 5570224147) (lf 3342661) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 139652607492186) (lf 3288703013) (lf 3288703013)) (lf 15638143173) (lf 132506789388457)) (node (node (lf 119307280507017) (lf 3359091) (lf 119307280507017) (lf 119307280507017)) (lf 12550840499) (lf 16040714439) (lf 140203907735759)) (node (node (lf 12819112095) (lf 1187847) (lf 12819112095) (lf 12819112095)) (lf 7010609527555859234970) (lf 16711884953) (lf 208915598770236))) (node (node (node (lf 237585) (lf 3178789) (lf 237585) (lf 237585)) (node (lf 1035920284480454790) (lf 131952670539816) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 15235375299) (lf 59930162274341)) (node (node (lf 29139004497941) (lf 3424597) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 136355548954736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416455883) (lf 131407411765419)) (node (node (lf 10404224882845128286226) (lf 3375485) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973740181) (lf 6107619411) (lf 62129722499121)) (node (node (lf 270361) (lf 14630838362) (lf 270361) (lf 270361)) (lf 4094074925) (lf 999920078253801626) (lf 140754603065566))) (node (node (node (lf 918828892453732484) (lf 3178801) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222821) (lf 117660227125306) (lf 101716705222821) (lf 101716705222821)) (lf 15369674949) (lf 1062977070777794724)) (node (node (lf 117110136348821) (lf 3375457) (lf 117110136348821) (lf 117110136348821)) (lf 12819226795) (lf 7315529805) (lf 13429788193594314162220)) (node (node (lf 1286173) (lf 1106053) (lf 1286173) (lf 1286173)) (lf 170428463464486) (lf 120960776315076) (lf 141303419347121)) (node (node (lf 15235063971) (lf 10201735192) (lf 15235063971) (lf 15235063971)) (lf 516155) (lf 6376054815) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 16107315312) (lf 99517145063587) (lf 99517145063587)) (lf 139650796044446) (lf 1144036915530023070)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 126458199326806) (lf 102816082649251) (lf 102816082649251)) (lf 14027382981) (lf 132506789404901)) (node (node (lf 963857191877664902) (lf 3309933) (lf 963857191877664902) (lf 963857191877664902)) (lf 1080961229026295952) (lf 7449731147) (lf 69826438291535)) (node (node (lf 2214846491) (lf 15435874309) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 118761685827734) (lf 3080313))) (node (node (node (lf 188423) (lf 3375385) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 131951596797976) (lf 3154452519) (lf 3154452519)) (lf 5570601027) (lf 15369789635)) (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 136354743648356) (lf 7315234853) (lf 7315234853)) (lf 1044953874766020804) (lf 16712081641)) (node (node (lf 6789122479188201341064) (lf 3506547) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824083) (lf 5436465229) (lf 131407411994799)) (node (node (lf 14966579355) (lf 10201653272) (lf 14966579355) (lf 14966579355)) (lf 846779546229620890) (lf 1558297154224275530) (lf 208915598770236))) (node (node (node (lf 630813) (lf 3162407) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 102266661453876) (lf 26940786663461) (lf 26940786663461)) (lf 55530505150531) (lf 13134568224772871192612)) (node (node (lf 83417800140907063963435012) (lf 3359063) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 139654620758136) (lf 4228259887) (lf 4228259887)) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 87421711769747) (lf 3473789) (lf 87421711769747) (lf 87421711769747)) (lf 101716973625493) (lf 6107586579) (lf 1657386792661942320)) (node (node (lf 1335331) (lf 15436144742) (lf 1335331) (lf 1335331)) (lf 8389107741) (lf 121510733455517) (lf 140203706269886))) (node (node (node (lf 647199) (lf 3391797) (lf 647199) (lf 647199)) (node (lf 101716705222793) (lf 15704997946) (lf 101716705222793) (lf 101716705222793)) (lf 47834057990211) (lf 56631493189671)) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 14832738507) (lf 132507057873069)) (node (node (lf 2214830101) (lf 10200743941) (lf 2214830101) (lf 2214830101)) (lf 1396149972701069334) (lf 120960574849172) (lf 9445818464107210014896)) (node (node (lf 12013887651) (lf 12080783412) (lf 12013887651) (lf 12013887651)) (lf 516143) (lf 69825364451415) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 3326223) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 1187964) (lf 125906229436579) (lf 125906229436579)) (lf 4228358177) (lf 23623090208)) (node (node (lf 1712273) (lf 3473729) (lf 1712273) (lf 1712273)) (node (lf 837765199746654370) (lf 14362312790) (lf 837765199746654370) (lf 837765199746654370)) (lf 14564335815) (lf 136905372803303)) (node (node (lf 13745439023113) (lf 3285391) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 14027448523) (lf 13503584176538181550126)) (node (node (lf 2080595991) (lf 16107044869) (lf 2080595991) (lf 2080595991)) (lf 105016045559963) (lf 136903762043093) (lf 136904835801273))) (node (node (node (lf 1237127) (lf 3522841) (lf 1237127) (lf 1237127)) (node (lf 6912532515) (lf 98967321215016) (lf 6912532515) (lf 6912532515)) (lf 6644359235) (lf 15504007331)) (node (node (lf 12013723795) (lf 3260747) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 131956831289446) (lf 12684992683) (lf 12684992683)) (lf 1044953874766020744) (lf 9150666052579048063144)) (node (node (lf 7969822190145161576584) (lf 3408249) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834773) (lf 132505178595533) (lf 140203773452463)) (node (node (lf 8191210140627843104918) (lf 12080701492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124077) (lf 1558295504352788506) (lf 210015244632126))) (node (node (node (lf 1417361) (lf 3424553) (lf 1417361) (lf 1417361)) (node (lf 1333091880732508168) (lf 125356405981236) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 11953940561512599404548) (lf 125909316706469)) (node (node (lf 99516071190675) (lf 3490135) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 129207314768067) (lf 68727060930661)) (node (node (lf 120407060603027) (lf 3383707) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 186922681647124) (lf 132507192107217)) (node (node (lf 6644080675) (lf 16107233392) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 121510263619740) (lf 17249009904))) (node (node (node (lf 1695889) (lf 3522869) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 139650460008506) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12027736546106338197510) (lf 1612345298024710182)) (node (node (lf 47830836387863) (lf 3391845) (lf 47830836387863) (lf 47830836387863)) (lf 7583703087) (lf 15906513101) (lf 132507057823917)) (node (node (lf 10805813403) (lf 12080021509) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 47834326425623) (lf 9445818463007429755056)) (node (node (lf 29139809902627) (lf 14228267092) (lf 29139809902627) (lf 29139809902627)) (lf 8523341855) (lf 69825364418639) (lf 3383707))))) (node (node (node (node (node (lf 548899) (lf 3178765) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 15301640209) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 140202699612367)) (node (node (lf 1695903) (lf 3506487) (lf 1695903) (lf 1695903)) (node (lf 1342097980676988962) (lf 15705210964) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 15503843527) (lf 131407277777063)) (node (node (lf 84023517438318590189256710) (lf 3359079) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 91882494582086001678942224) (lf 1695823) (lf 1080994217999302828)) (node (node (lf 12684894365) (lf 14228168788) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 1540278906820018198) (lf 1859763))) (node (node (node (lf 565253) (lf 3227925) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 102264782405656) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 175926021685280) (lf 6913040483)) (node (node (lf 5570207763) (lf 3178821) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 131956025983066) (lf 3020251173) (lf 3020251173)) (lf 14564335813) (lf 15638257833)) (node (node (lf 84122774184073) (lf 3441009) (lf 84122774184073) (lf 84122774184073)) (lf 417811) (lf 14966972619) (lf 140203907735783)) (node (node (lf 6375858207) (lf 1089660) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 16711885013) (lf 1153058409375531192))) (node (node (node (lf 9740061023700435124228) (lf 3391773) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005338443943) (lf 125355600674856) (lf 127005338443943) (lf 127005338443943)) (lf 15235326147) (lf 59930162520133)) (node (node (lf 46730922074131) (lf 3342673) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 16644915320) (lf 12684992677) (lf 12684992677)) (lf 1486230763086635074) (lf 130307900137643)) (node (node (lf 50029859659795) (lf 3539321) (lf 50029859659795) (lf 50029859659795)) (lf 11363464594523139899412) (lf 6107603027) (lf 1974385)) (node (node (lf 2214830105) (lf 14362001415) (lf 2214830105) (lf 2214830105)) (lf 68723570860085) (lf 122610245001371) (lf 141304358887615))) (node (node (node (lf 1417373) (lf 3244331) (lf 1417373) (lf 1417373)) (node (lf 101716705222823) (lf 12080611380) (lf 101716705222823) (lf 101716705222823)) (lf 125908377182403) (lf 1062977070778040484)) (node (node (lf 99516339658901) (lf 3490139) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 5167996997) (lf 68726792429645)) (node (node (lf 120409073868947) (lf 3539327) (lf 120409073868947) (lf 120409073868947)) (lf 3422871575) (lf 121510599237781) (lf 141303419363505)) (node (node (lf 11208532131) (lf 17046683655) (lf 11208532131) (lf 11208532131)) (lf 103916332482716) (lf 6376087583) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1916945) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866527) (lf 1144036915530088654)) (node (node (lf 139273) (lf 3440955) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 139652204838996) (lf 102815948431523) (lf 102815948431523)) (lf 127008023044291) (lf 1044962122311188646)) (node (node (lf 118208171532435) (lf 3506535) (lf 118208171532435) (lf 118208171532435)) (lf 132503030833321) (lf 7449747535) (lf 62129856897071)) (node (node (lf 14832607389) (lf 14630821978) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051498) (lf 122609976533143) (lf 3080313))) (node (node (node (lf 1613957) (lf 3211543) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 125354526933016) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 6913024035)) (node (node (lf 3422773267) (lf 3162439) (lf 3422773267) (lf 3422773267)) (node (lf 4094042157) (lf 126459138850916) (lf 4094042157) (lf 4094042157)) (lf 14564237449) (lf 16712016101)) (node (node (lf 119309428007063) (lf 3391859) (lf 119309428007063) (lf 119309428007063)) (lf 12148170915) (lf 16040845519) (lf 140203907735727)) (node (node (lf 14966595743) (lf 1105937) (lf 14966595743) (lf 14966595743)) (lf 855787295844221098) (lf 1117012018962530456) (lf 25502392380))) (node (node (node (lf 368657) (lf 3195173) (lf 368657) (lf 368657)) (node (lf 1035923583082487942) (lf 136350717116456) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1017924579749298371) (lf 1603340847750594628)) (node (node (lf 46731190542357) (lf 3473749) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 16107143280) (lf 1433647) (lf 1433647)) (lf 129206509478091) (lf 129207851638955)) (node (node (lf 10404368998033204142098) (lf 3391869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99517816152213) (lf 5839151171) (lf 1657386792662171728)) (node (node (lf 88521290514576) (lf 15301640199) (lf 88521290514576) (lf 88521290514576)) (lf 4094074909) (lf 120960977551514) (lf 140754603065534))) (node (node (node (lf 253969) (lf 3244337) (lf 253969) (lf 253969)) (node (lf 97318121808009) (lf 119859250413626) (lf 97318121808009) (lf 97318121808009)) (lf 125908377247941) (lf 1892455)) (node (node (lf 6641530511650192507012) (lf 3408225) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452267) (lf 7315497029) (lf 13429788191944442740780)) (node (node (lf 2214830107) (lf 1187845) (lf 2214830107) (lf 2214830107)) (lf 170428463464470) (lf 990910679573102740) (lf 141303419314385)) (node (node (lf 11476983971) (lf 11274616849) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 8523604047) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 16643981329) (lf 125905424130211) (lf 125905424130211)) (lf 139650795946142) (lf 1144036915261587614)) (node (node (lf 1187977) (lf 3375425) (lf 1187977) (lf 1187977)) (node (lf 129204361715875) (lf 15705227350) (lf 129204361715875) (lf 129204361715875)) (lf 14564253893) (lf 136904835916005)) (node (node (lf 963857191810515078) (lf 3342701) (lf 963857191810515078) (lf 963857191810515078)) (lf 1080961228892078224) (lf 6375989319) (lf 69826438291503)) (node (node (lf 2214846487) (lf 15436128358) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 999917878962077846) (lf 141303956185305))) (node (node (node (lf 319495) (lf 3408153) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 136349643374616) (lf 56628003282983) (lf 56628003282983)) (lf 6644342851) (lf 15369789603)) (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 15301836900) (lf 7315365933) (lf 7315365933)) (lf 972891882010476680) (lf 136905372803241)) (node (node (lf 7969714099905612644488) (lf 3539315) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 837768498751226002) (lf 7583965263) (lf 140203773485263)) (node (node (lf 12819095703) (lf 11274616839) (lf 12819095703) (lf 12819095703)) (lf 855786745484361882) (lf 12765570287405265141786) (lf 2089087))) (node (node (node (lf 630829) (lf 3211559) (lf 630829) (lf 630829)) (node (lf 1333091880732508196) (lf 116560312827956) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 55531042021443) (lf 1603340847750348836)) (node (node (lf 83418980732527781374738436) (lf 3408215) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 17046683772) (lf 7449485359) (lf 7449485359)) (lf 120410416439491) (lf 1062978719843958954)) (node (node (lf 102815008792731) (lf 3506557) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 1744981) (lf 1657386792527724592)) (node (node (lf 2617548835) (lf 1916935) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 121510666338508) (lf 141304358969585))) (node (node (node (lf 9961593105864873607174) (lf 3424565) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 131953878499386) (lf 128105521225897) (lf 128105521225897)) (lf 56630687883331) (lf 61029808136231)) (node (node (lf 1677910035) (lf 3514795) (lf 1677910035) (lf 1677910035)) (lf 8781505959783715651750) (lf 15906480331) (lf 130307900350669)) (node (node (lf 4093911069) (lf 10201636888) (lf 4093911069) (lf 4093911069)) (lf 101716973658265) (lf 990910679573102740) (lf 8892402629997261095088)) (node (node (lf 15235113123) (lf 12482723857) (lf 15235113123) (lf 15235113123)) (lf 516127) (lf 52232909938719) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3358995) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 17046683665) (lf 99517413531813) (lf 99517413531813)) (lf 4228259873) (lf 193520355377184)) (node (node (lf 1204243) (lf 3506497) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 139652339056726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14027382921) (lf 16175145191)) (node (node (lf 1261025489527685140) (lf 3309935) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3557187619) (lf 14027448519) (lf 132507192090855)) (node (node (lf 4228112411) (lf 16107217008) (lf 4228112411) (lf 4228112411)) (lf 103916399648939) (lf 119311441764505) (lf 140754200363224))) (node (node (node (lf 1368199) (lf 3162395) (lf 1368199) (lf 1368199)) (node (lf 6912598055) (lf 102265856147496) (lf 6912598055) (lf 6912598055)) (lf 6644392003) (lf 15772442819)) (node (node (lf 12013756563) (lf 3342667) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 136354877866086) (lf 15906218155) (lf 15906218155)) (lf 1044953874766004360) (lf 131407546245347)) (node (node (lf 7969822190145161560200) (lf 3424633) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 29140480991253) (lf 16174948559) (lf 8855513644349823500462)) (node (node (lf 1318945) (lf 12482723847) (lf 1318945) (lf 1318945)) (lf 4094124061) (lf 12765570287405265141786) (lf 210015244501054))) (node (node (node (lf 1679505) (lf 3457321) (lf 1679505) (lf 1679505)) (node (lf 1333091880732491784) (lf 126455917625396) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 14295802051) (lf 130307766132933)) (node (node (lf 117108257235091) (lf 3539287) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 981897982156300482) (lf 62129722662989)) (node (node (lf 120409073885339) (lf 3408255) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 1531270608053633044) (lf 132507192107185)) (node (node (lf 2886000675) (lf 16643981319) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 1826911) (lf 3162371))) (node (node (node (lf 1302663) (lf 3359031) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 117661971955796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13893165251) (lf 1612349146650951718)) (node (node (lf 5838675991) (lf 3424613) (lf 5838675991) (lf 5838675991)) (lf 3288703017) (lf 14832738501) (lf 1080994218402152652)) (node (node (lf 10537361557) (lf 12080685108) (lf 10537361557) (lf 10537361557)) (lf 101716906541208) (lf 52232641372183) (lf 811091)) (node (node (lf 55528088969251) (lf 14362001425) (lf 55528088969251) (lf 55528088969251)) (lf 4228341807) (lf 69825364418591) (lf 3178761))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 15302008932) (lf 55528894308389) (lf 55528894308389)) (lf 8523341871) (lf 140202699612319)) (node (node (lf 1695919) (lf 3522871) (lf 1695919) (lf 1695919)) (node (lf 1342104577880981547) (lf 131955623329876) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 15503909063) (lf 131407143297191)) (node (node (lf 87421443301523) (lf 3408231) (lf 87421443301523) (lf 87421443301523)) (lf 97318524526761) (lf 5436465227) (lf 1957999)) (node (node (lf 14832378013) (lf 14362001413) (lf 14832378013) (lf 14832378013)) (lf 34638710399003) (lf 1540282755446259734) (lf 1851570))) (node (node (node (lf 1122437) (lf 3277077) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 116558433779736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441185969645944864) (lf 6778806339)) (node (node (lf 1812127763) (lf 3195205) (lf 1812127763) (lf 1812127763)) (node (lf 4094009387) (lf 136354072559706) (lf 4094009387) (lf 4094009387)) (lf 15638077637) (lf 136905372803301)) (node (node (lf 101715094462613) (lf 3457393) (lf 101715094462613) (lf 101715094462613)) (lf 3959840803) (lf 16040714443) (lf 132507192058063)) (node (node (lf 10805829787) (lf 17046683653) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 14564368537) (lf 1153058409375531192))) (node (node (node (lf 11342651529) (lf 3522845) (lf 11342651529) (lf 11342651529)) (node (lf 127005338427555) (lf 126455112319016) (lf 127005338427555) (lf 127005338427555)) (lf 13624729795) (lf 59930162520101)) (node (node (lf 46731190509587) (lf 3375445) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 1917052) (lf 15906218149) (lf 15906218149)) (lf 1486237360290627659) (lf 131407411962059)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (lf 1387141674136010772) (lf 5704933443) (lf 62129856946257)) (node (node (lf 2214830105) (lf 14362402902) (lf 2214830105) (lf 2214830105)) (lf 68723570860077) (lf 122060556427466) (lf 141304358756543))) (node (node (node (lf 1679517) (lf 3260715) (lf 1679517) (lf 1679517)) (node (lf 101716168335497) (lf 139650057355316) (lf 101716168335497) (lf 101716168335497)) (lf 14295867589) (lf 1044961022799544484)) (node (node (lf 117108525703317) (lf 3539291) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 7315497035) (lf 68726792429613)) (node (node (lf 837756402579759250) (lf 1105925) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228177943) (lf 119311307415701) (lf 141303419347177)) (node (node (lf 11476967587) (lf 17046757502) (lf 11476967587) (lf 11476967587)) (lf 103915929829532) (lf 6376054863) (lf 3260675)))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 1917073) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105015844126878) (lf 1004422578034032798)) (node (node (lf 270353) (lf 3522875) (lf 270353) (lf 270353)) (node (lf 129204227498147) (lf 119861129461846) (lf 129204227498147) (lf 129204227498147)) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 711652314142883974) (lf 3539303) (lf 711652314142883974) (lf 711652314142883974)) (lf 797232803100295312) (lf 5302214727) (lf 69826572574799)) (node (node (lf 8117414157133615939732) (lf 15301640197) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051482) (lf 122060287959238) (lf 3080313))) (node (node (node (lf 1105927) (lf 3227927) (lf 1105927) (lf 1105927)) (node (lf 2751782947) (lf 126454038577176) (lf 2751782947) (lf 2751782947)) (lf 4765294659) (lf 15504023779)) (node (node (lf 5570256915) (lf 3211591) (lf 5570256915) (lf 5570256915)) (node (lf 7315267629) (lf 15705342052) (lf 7315267629) (lf 7315267629)) (lf 15637979273) (lf 136904835899561)) (node (node (lf 101715094446217) (lf 3424627) (lf 101715094446217) (lf 101715094446217)) (lf 12148170899) (lf 8781650092566125297862) (lf 140203773485287)) (node (node (lf 10671579287) (lf 1187975) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 1794139) (lf 208915598770236))) (node (node (node (lf 630801) (lf 3227941) (lf 630801) (lf 630801)) (node (lf 1035923583015338118) (lf 11275305000) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1613893) (lf 1603340847750594596)) (node (node (lf 46732801155093) (lf 3490133) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 139654083887216) (lf 3288719403) (lf 3288719403)) (lf 120410282221763) (lf 1071986469458690250)) (node (node (lf 10404369013426501156891) (lf 3416479) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103916265447589) (lf 5839151123) (lf 1657386792662171696)) (node (node (lf 88521290481808) (lf 15301927012) (lf 88521290481808) (lf 88521290481808)) (lf 8389107765) (lf 122060489179290) (lf 140754602934462))) (node (node (node (lf 385041) (lf 3309873) (lf 385041) (lf 385041)) (node (lf 101716168319113) (lf 125356808634426) (lf 101716168319113) (lf 101716168319113)) (lf 8412670172895966150788) (lf 61029808365639)) (node (node (lf 7822122132367603810436) (lf 3440993) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226791) (lf 14027432139) (lf 132507057873125)) (node (node (lf 1946378261) (lf 1089553) (lf 1946378261) (lf 1946378261)) (lf 170427658059798) (lf 120960776315028) (lf 141303419314353)) (node (node (lf 12013854883) (lf 11275477032) (lf 12013854883) (lf 12013854883)) (lf 4228341791) (lf 8523603999) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3260687) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 16644186232) (lf 99517413499043) (lf 99517413499043)) (lf 1144019321196232862) (lf 6376005665)) (node (node (lf 1319057) (lf 3408193) (lf 1319057) (lf 1319057)) (node (lf 129205167055019) (lf 131955757547606) (lf 129205167055019) (lf 129205167055019)) (lf 15637995717) (lf 15638257893)) (node (node (lf 1253401) (lf 3162479) (lf 1253401) (lf 1253401)) (lf 1466419) (lf 7449731143) (lf 13503521126143398363182)) (node (node (lf 4228128799) (lf 1916933) (lf 4228128799) (lf 4228128799)) (lf 105016045559987) (lf 122060220711062) (lf 141303956185273))) (node (node (node (lf 581639) (lf 3424537) (lf 581639) (lf 581639)) (node (lf 6912548903) (lf 10201563160) (lf 6912548903) (lf 6912548903)) (lf 5033746499) (lf 15772475619)) (node (node (lf 12013707411) (lf 3195211) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 139653278580836) (lf 11879686315) (lf 11879686315)) (lf 1044949476048404616) (lf 16175145129)) (node (node (lf 7969822190145161576596) (lf 3252619) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1482805) (lf 7583965261) (lf 140203773485231)) (node (node (lf 14966579351) (lf 11275395112) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 1558297154224275482) (lf 69826438225983))) (node (node (node (lf 9887797121271134814212) (lf 3375401) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920688686960707141640) (lf 117659824472116) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55531042086981) (lf 128108474425541)) (node (node (lf 83418980840616371454885892) (lf 3424599) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228243499) (lf 129206509461699) (lf 1071985919098699946)) (node (node (lf 120407194837147) (lf 3539325) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 46734814781461) (lf 132507192107241)) (node (node (lf 2885984291) (lf 1917063) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 121510666338460) (lf 17249059064))) (node (node (node (lf 1302673) (lf 3473717) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 136351925076026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 1612349146651181126)) (node (node (lf 47830433718291) (lf 3539297) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 14027432133) (lf 130307900350637)) (node (node (lf 4093878293) (lf 11274616837) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 1761367) (lf 9445818464107209818288)) (node (node (lf 8338730055520019054755) (lf 12483436602) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1040447) (lf 69825364451407) (lf 3514795)))) (node (node (node (node (lf 73733) (lf 3522835) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 17046839422) (lf 125905692598437) (lf 125905692598437)) (lf 4094042145) (lf 193520355377184)) (node (node (lf 1543675923) (lf 3522881) (lf 1543675923) (lf 1543675923)) (node (lf 1053944578930204834) (lf 125358956118106) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15638143175) (lf 132506789404841)) (node (node (lf 1261021641035644936) (lf 3342703) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3557187603) (lf 14966989007) (lf 140203907735787)) (node (node (lf 6375596059) (lf 16643981317) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 16711885015) (lf 140754200363192))) (node (node (node (lf 1630343) (lf 3195163) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 116559507521576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 97322144410151951708749891) (lf 15772442787)) (node (node (lf 801725406134829203) (lf 3178833) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686309) (lf 15436054630) (lf 11879686309) (lf 11879686309)) (lf 1663051) (lf 131407546245323)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (lf 1387141674136125476) (lf 16174948557) (lf 9372026984762365821102)) (node (node (lf 2214846489) (lf 12483354682) (lf 2214846489) (lf 2214846489)) (lf 8389107771) (lf 122610379350219) (lf 1720444884026638398))) (node (node (node (lf 1286277) (lf 3522857) (lf 1286277) (lf 1286277)) (node (lf 101716168335525) (lf 15704948788) (lf 101716168335525) (lf 101716168335525)) (lf 15369543875) (lf 130307766132901)) (node (node (lf 99516339626131) (lf 3359067) (lf 99516339626131) (lf 99516339626131)) (lf 7449600047) (lf 1053955576194228418) (lf 62129722662957)) (node (node (lf 102815008776339) (lf 3441023) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 1531270608053633044) (lf 141303419363561)) (node (node (lf 3422871587) (lf 16644104312) (lf 3422871587) (lf 3422871587)) (lf 851282596235411612) (lf 6376087639) (lf 3187075))) (node (node (node (lf 1433735) (lf 3408183) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 119860995244116) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14430036163) (lf 131407277777123)) (node (node (lf 2080563219) (lf 3457381) (lf 2080563219) (lf 2080563219)) (lf 62125695672361) (lf 15906480325) (lf 1080994218402152620)) (node (node (lf 12684861595) (lf 12482723845) (lf 12684861595) (lf 12684861595)) (lf 136351858458792) (lf 1540282755446358086) (lf 811059)) (node (node (lf 55528357404707) (lf 14362484822) (lf 55528357404707) (lf 55528357404707)) (lf 4228341791) (lf 122610245099727) (lf 3211529))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc2c881bd18d12db65f8881b12e60dd44bb8cad106a1e3c4c9893b0fe223245b68987195f30042d38982995b2fc440d897306ea25dc5c3899b106a1e3c4c9893912761fec3f88959119223ec5b689871802260c0748bd719571c1c39289a719530fdc3dd4bd7804a008c653898f0ca22f5c311822d0d15329e235857096db2fc40798bd7045a2db25c3c023003e0c0c5c34ca586f21e82651c3790f3d328631b8688993f1ea464ecba71295326e2d187a299331ab43508c6e992f1c7c5a54c95929e2162649c5e9191d2fc64cf8bf112f6008c0108319068621d43f98951134632461e787ac991f0fdc3de4c8d96f215fa645c93f11ad322658e857e990f256c4694bf1903625cc1bc8bf1182716ac3d04bf1990e1e5460889770d42304c5f84c87903625cc642c37918c316ac3d14bf18d5a1a845f8899318c2263a641c6b50fb1320611086ab0cc931fe318878698fb008c0108319178131ee11086ab0c621bbc3324c298a1630a2631c56906b920e601280210ac120d611b8bd6903720d44cf8021003e1e3c4a187f71072318a3f7c0750fde206a41ac0fd106931e621487490c3d31de1e2838e98eb152c2ef85b698e71e143684c7182ca173a637c99318ae263a636c8c9129e23b2635c7810ab920d64c380f3004a008400f81cb024620d441b87f10fe623244778c6916b615844c14c698bba186a633c5dd0c3d31963f888c90ac1318e0e5812298c3311462b4c5f82ca0ed262ec6f900d5217e3fc885e98b71c4c3dc485b927e216a62ccc530f59315e012802317253156235866298a72b7c43a4c5195be232a627c709189b189433b4c4b8c4a19ea624c6250e1219e2623c5e90f793116611885898871824620c7390f9530fe2438688987b186c3dc8c3b974e23aa61cc2ef011130de3f988ee96232c444ac4c358d361e72619cc27112d30c641c8c2f8fee250c3c74c2d8bda30ae30f8c298a1a1ee25f8c023003e1ae45f84c27929e21ca612cbc30f71308e4a788fa984323d441c4c1f982a1e3260ec6b30f39306e43e8c1992b6225260bc7f3127920f64a3883c982b24f449f8898982708dc4c94c118d722eca607c1b9082930363de85190f75302e19583ae902701d40a68813107f252441f4c098db62d7a603cc0310e12ea63c78ba90f7930162bf85170f71300e3fd89590f793006012802117ed2ffe11086b10cc92ff64a08bfb966a19e25fcc46d00d52fde2a1855c90bb0efc3d647f58fea21725fac5ff17e713642e74bf184b225da5f7c7250f992fb63c887ad17d724ec5f4c94f12992f9e3f8894d0f592f962cd87a296e300940108b7097c71a543d14be18bba1ef25efc59f0f392f7657d887097b7178c3de4bd98bba16425ebc023003e2dfc12c4b91972221725eac6030b2d2f4e1b58bd1971a21f25e7cb3b067d2f3626d85ce90f71fe443d4bcb978e23225e4c7fb12b21eea5e3c7f1178b24ec3c74bc397521e3a5e0c7911276253c4398342977f1fdc4674bbd88e2164a47fc8ff125223325ddc3431773233c5dbc8f510f12ed64a788c897670ddc3d14bb18ca22ebe5928876975b1c245d5c7930f762ea649c8ba792b625625cfc625173d2e9636d898e974719dc5d0cb6112712e7e0128023173b19445cdcb3d0f212e6649e893f12492e5e3008596972b1fa40a64b938c4a19425c8c92912812e3e3ef8861050922263fd8888971b1fec49c87909717008c01083429713121c5b74b8784ba2dfe5bf885c970b11ac25e4b838d2a1e725c0c70f0f752dfe3fa8b7392821e425b6c025004600845b9848712762dbc3f88983119223ec2ae877d0ca22db25bec5a50f392dee23b857f0a3219da5bcc8d7127e257a5bbc4870d192dd640a88b1926e22c25b9cb6b16e517c62a585f108ee15fa5b9c791133d2dc62a2855c96df16642c94b6d931e18bc34b868c96771e4459d887290cf15144c147e990861fa4433828496d7121c5b4c59f0b252d9e421891b10cd2d9618d83c5067d2d8e18c8237068619ec4388b6192b624125afc6250c9d2d760c685d909e6140436a4b5b8b3616425acc31912b2257c3fd87f310e222544408341084a04641b64b578cce199427f86fb00d52d362958b4c96ab1cec295808896a70a6436b4b5184861a8c3464b4f8e3a1b5a5a6c2f301112d2e3ea87ca969318ec00d4b4789ea17325a2c67904aa2d0e482895b10ad2d061cf85c8967f18d43c34b3d91f62cee4a7893a9673040c0808ae6966f220c59ac92912152cce060855a966307e43344b2f81761e1a596c40d0c161f4a595c0c106852ca60c683ae964f05942e44b258fea23fa591c0fd06d92c8611b836a963f03f406785830ab62c7658888d2963714043674b198fe221cc1a04b178c6e1e1a58ac7e1000d2c4e064855a96231fec4634b0f8cd2198c357822495ff001c1048afe961b0cc4199801a96171b4436b82c909ea01aa584c813100f015c3f18806960f1f740034b058c7a136c36a4b038c7a18fc00d4b01800e2bfe02b87dd128e201257ec93915f7256c43e4af99022251c45f4af789b22bd630285c695e710043dd4af18db62bbe1e787aa95db121c2c74aeb88fa2ba626a844c95cf08ec11e8ae5800e01d43f0894910252b8e409807495c31ea456fc7f312a12b763c1878d1256256c49c4adb888a110c3674ad981d215c256bc2210ccd) (ReplayFast.packedGroup 6 0x285c6ea8dcf142601e44d7805b12e232544f98e15076e0efc4fb832b1c36385c3f888fb1c22280c2e087870766188c0fa829d0c622c0c50380e30db60d7470fc1f90c9d38462a58e111c3b1ea436d8a069c2f382c50b8d730bba385a70dce0b142e35cc2ee894d0fe2385e4768e169c33152c6a74e178c36072c4f585a51949385664a89f30d7227bc18187ad129a1fc444b892308460fa41f589f706561f34383874f0db6281c63f8a0e992b0f3c35c89ef06063252709cc59067d325635086ad1416281c11b86db040e1ecc12a8c95129938466ad8e0f8d5a1e726adc5a91ab538361e287ac9c172f1c50d8dcf142621744fb87a919221b6c4f98a07141e38261958c7e9bff0cac3c34dcf943637546d5807b00ee37fc3e387d50c1e285c2e0878f12761fc44a68dce9c0f21744fb8d5f1815381664889f29c071b6450789f70d9e1e141d74dff9baa286c04d80991bfe285c6f787771c031e2c36c8ce09bff37bc04d80991bfb1acc3bc4dfb920a1fec4a587a89bf31adc4f74df7846e0dba6fac6d91bde1dda6f9c7f11be325343d44def8e3e283a6f6c7090f7137ae3c686db19c137a61db8bec978f2f1c4a64de78c4a34426f2cc8f1bc70f3c6e44de196c2252a6efc77f0cf137763d682071bb7255c43d833e9b5736ac6eac5dd00f601dc30985c11ba937664ac8dd792b624826eacdd11435374e3a086ce9ba3287c03c8077082a323c4ac87fb1296373e3d683b7079e0efc4f98c0b13ed37363c487d69b9703a409e4dc9993a1eb26e3c7a91b8b32743dc4dc399c21e326e0c709184936fe0e583cf1b7b186c6ddc7ad1b732fa44764db78e8e18626dacd6113d52d4e31f8b529b671ae44f74db186320cfa6d7c3e90f9934fe2388d3e9b4b03046d24dad81c60d726d5c05900ba18042ec4da98836186a6d3c37f01d20e0a6d2c44f0ae1368e6b587869b43081c5af4d9f8d920ed26cec5a31949366e1fb87be9b331a6c3bc4d978db219325bac47916ea01d26bacd7511d5365604d80951b27121c350859f097536462cf87a29b1f033c1a14d8d8d5a1ae450389ef0c4a362e11b86789b131fec49583190f05361e1b58d8592be220649f88809b07257c6c0c93f1211337666e87909aff1c245058a0f1afb18dc3674d7b8182157a6bcc78f1aef24e46bac7fb12b2323a6b9c05d00b2176a6b8c05b12e207a41124d6f91b623d44424d6d8c62283a6b5c015002e19026b4c8d5129e24b26b3c09b012a01ec4d7805d12e2124423784b69acb2c0c5074b49935e25c431c8b489ac735243c74d6183961e3c30d8c37986e24f26afc3b70f591fde3fb88cf1a6932266448d349abb0c0c12d4d5b93d6356607e81cb0b06234c3fd88eb0c352c7e2a18b1e9aaf072c30d4d558a8630bc2c14d53990e24e26a4cd49127135462a18d4f81fa160a6a6c319068130be61788da9a97231c6a4c0fd0ff6234c2c14d3b9a760d026a3c1f50f0d3516181874e9a87150c2ac4d4183d61e1a69fc7070ced34f65ee836c9a77321c4384d3988e212da69bc3770f3d34d62a1855a9a672e6c3274d3189be173a697c3f117b534b63208786913f10943fcc7f9113d34ae26f85cc9a5317a43dc4d278a86156c62887b09a4b072c08e4d2386420db2690c7b115bf2b7c47e4d1f86d6347612984229a3715343ef4d198bba171a68bc0fd1a2b0fac1b64d13889e15ca688c2370cf5343e2a385491601343657e836c9a170cb4197801a9a1301644b8835706be0cbc0774d0790fa256c4194d05935625b404580c5019a2c02681c3b706ad34060e280cb0239215600388550fc325243f04b15839610aa3f1c7e308aa2c5267fc1c916132c2403a4cfd81fa161267dc2b1055610aa67cc0fd06dd33de18c836c99eb070c1fa842899e70ddc1404cf181960d025fbc0cf17ed33be0e5861e99db0ee42124ceb8aca0d72674c27b0e0e08b433c4ce786360ee419f4ce58d4a1a22671c80500ad3386570893c99bf150c583c0cf0ab51f7e3ef8b0699bb250c5df855a99b7033c1a04cd980ea1c5c40c88e91239335e4a388b487c7110c278846e87c30f8c03283e099ab1eb4669c94b19a31fec4ac8af2999f02ec0874ccd89f613dc3314ccb8e523326123868a9957123c6554cc780321234344868d0e520922662c4fd08dd330e39487789983016c02e809b0e061dea65fc62f0ccd32f654e859b151932ee2c8849b0b2d32e6242868890e732544394cb78b3a164a65ac69d0d1532ce22f8666919323243f888ed0c3532be5e5855c98fb305c3c5483597e220d463e897a99571c9c3444b6d8db2198a41acbf1103625cc41a879312761fc44648caf16d931a6116869096db32ac41acbf11966260c41a8bcb180120d65b68bf10f2624ec3f888c9106a24f43f988ef12721fec4ac8c6899672db440d897301e603a441a8139095e15c25c3c5df0c3520d65f8881b12e60dd44bb8b87106a266c34e899296db2db45f8881b12e632ac3c7893b0fe223246574cb18802311a655c81b12e6261c2ce8cab130532b616a842899572fc401280210f1e319449d4bd7976a24ea5b6cb6d103625cc0798bf10f1e24ec3f888c912721fec4ac893d0fe623bc6348c01130603a409c88fb008e25dc41a899317ae2e1c655899a98d303cc4c38c6913062dc44c585910c02177464789a698d3206c4b980f301d2)) (q (ReplayFast.packedGroup 6 0x3632749ca1b0db62c345058dfb8c4a37ec33b4e8f8136025423884b49d0318946e74e458b4a35ca3f8c7f1143d1fde06787f712a9374638387090f96287a586ce8f141e18dc72287f30ff625c44d78a1b0f0e3a4c5868e5f1d02287c2f48dd09d2718dc02d805d09b6173c72f83a91c062d3c3824e919a52287a747c05900ba2e142ed4e81941e1fec03c80770e5e3a023f8c7f10fa52e162d28b849d1b252c4ad895919513a2e6288558919724fc4654e8987521e1a743c55915c32b844654e7f9be6248a6b2c8ff0c9923f649f88fc906f24fc41b487d840e2d8a3f9c7f310fa285c4ff805900ba166c2ed47f3943627fc3fd859101e639fc4f98d650fe627dc742c3eb1cf51fce72287fb13fe1644079858f12e226bc58684470b9e0e943f98a1f1d070fdc73d4d659c8a21f450b87fb13fe16446b98e7f12e226bc74181091ac93a0e2c88099012a01e403b805b12e226bc03d805d021e02cc2b88591002a163c3c38e6f0c6218dc115824f092e09ec1be87a29cff39146b9887d142e1fec4ff859100f201dc4d7807b00ba32544f5810f199e02e473f8a1f0f0e39bc2e786c71d031f4c3f887ca9cff164405c807b00ba3a041f484011cfe27da740c591017203cc50d87b500f201dc03d805d082a072c73f89f7077e0c842128c1b06d939fe47d83b50f0e39f636685ce9cf70c6473b8c909cdb1e042ad487d90fa27fa6e6c59915d921f67368a1f143621f45098dcd0f1e026c04c893b127a253c49f894d12be1ea436c87770e0e32a273cc1750c3537367368dcc9cef2544440836c910f22844434e75927e257c3dd4e738c62198a5d1c625174539c607985969cdb21f45098def1cd939be00b80b91a6139b63fd8a1b1cd71e2c49d894f129a1f2c494c85d12511fc63f8840e90fb35cc2cc887c9cd31b341da4e679416399631b8a0e8fe71fec3f94e5f80ee016472dc0bd02cd38463a484289c0b1cbc3e5490b8e0e1b4243eca1b0ff6397c4858a0b0f16163c246893b1272253c4ad894d10fa283c31b80f312e226bc3d683b71a1627cc706831913ee0db458683e9075a396c14c81090035342e4b889af1a161e1a485ce5f01e6286c3fd858f1cc6287c3c689391216256c383887d0fa61f2c1f4836d064224a63f889f6921711c403b89af127625044a78929129a242c33b867d0c4618941168237140e27bc7088099012a39941ba8e049ccb1ac413f4e638e1239863c5893d127e257c6544e5f8ff6164272ec3e90f75396e03b89af021e333c05c83ae9cb30fa42144d659aca1e1a72bc57f0cee395659a88d89ca7026c04a89af00f612ec25e845d09212e365c689049ca30cd43c34e4f93de393c49f89251a89393e4848d8c9c9b249c44d4e4b8d421e72724c6a10f45386e04d80990db2386c3ba4d7f8e0e35fa723c2430d15391602c805d0bb1390e34a868a9c832f1c42e48d7927e235c2bf4b858d5a2e1271fc5e31af138f6617857e970b026c04a8b849c7711c42bf49279252249a71cc07900f618c4317873c97af1e2c5eb85589c6f1a5c3314e35865e1e1a719c6a918a938c62f18c24976f18bc11086990ccd233e4678bb7068138be22785589c5b03f46a783f71ade0db2715c67b1c531dfc1b54e2786da2ce41b54815902a01d2712cba30f15388e3498662916b251c45a84c49c431c1c6124e1b8e3a283a70bc1cb0c4138562a585df1a9d384666787869be330ec30d4dd58e5e283a6e5c3e91b551fce3f987ce9b572f441b64b038c4223ce47a88f28fe3017402c85d90fe61fec4d789710fe21e1c58683a51ba91fc63f987c507d21fec6d58b4b142e1e3c507893b0fe225343c28a1b0ff626bc4b88b0302ca173c3668d5f076536ae3c2805900ba176c50d87fb135e016c4b88a130fb6283c581863102ca281c2e786db0d9a0ecc1db83e70f6632544a689eb0fe2072c44b842491f7005c0b28d308fe71fec02e80591b5623ec3ea87d30bb2176c5078a1b0ff626bc02e805b12e2372c1d683170f0a2c341958e0313e61b6438283cf08ca1ecc4a887f310ea0d0419f80c103f215c43ca86669b9726bc4b886c90d821e1c7018b0c91f71fec47d8a0f0e3e1f4a47dcdab0ff601e403b805b00b21f4c6f883ad075e372c0b4801511f61e1a6e5c1651b961e1a705cbeb0f65381e5e38c909be337c450b4e0389b62c141d485ce9be326bc4b88b0d0ff6017402c8a1b0bb2283c26d85cf0f1a0ea449d8b050fe21b646f84dab8ff626bc02e805912e236ac586839f0bb237562e784db141d373e36d864c9b571fec03d805d00b217646d587d50fa61e1c6e5801702ca173c1da86cb09bd372e03d8079135e25c45a48b030e7936ae50d83b71ab72fb450b48fb8d920a723fdcd731c16285c6e78a131baa36ac4ff85dd00f601dc47d87c70f86183c2df85c114361fec6ad88ed0fe225347034c95812e025464a4d5b812e025430d81cb13d632562d283791b951fee50d809b012e025402d805913e60f9c1e78319192a356c4a5894d12a21fec3f887f311a623b443a861b0682072c06089eb0b4a12ec09a847101e6161a6adc85d1c061eca47dcdab13fe382c50b8d731436177403d807711f61e742d48d5b13d6183c3c080fd0396170430d88eb11da1fec3f8887d129a0db442e87ad07d227dc1db83cf181627ca47dc5dd1ae636ac4ff8a1b1c16) (ReplayFast.packedGroup 6 0x26cc00d492b93a6006a48dc9cf003524464db801a91eb26fc00d48e99396006a472c9af003523864d6801a80ff01fc00d407d80fa006a01fc03f003500f601e801a807300e400d402f805e006a449c96700350206040801a807700ec00d40579126015a003c893000d200e44988029053224c414407591d201d23f5c8e90fd5202e48d880a8fdb246c3f647e792361f9a461c91b118522ee48d88ba8fcb24dc3f2484f926e213a417c937105d209649b8824900324dc40048df9292244245bc949116d218e4a48862909b252442648239292208a430c94710c1214e4a388529057251c415481f927e207a46dc94f1259078e4a781e282f3253c0bc48a3929e2382445c94f111520764ad881c901f256c40748a192b6237a40bc8a1102d02c645080b0911f2284447483b914220ea21fc8f5087d212647a88e4908f23d446d4783926a1e0a422c9330f05207e4978782903b24ac3c1481992621e0a21fc8a3087d078e42481e282f321140bc4817908e05e2058c81f0161203e40e80b080eb206403a480b902e01d202bc80f00ad202640480568fdb202c02b40078fda001a3f5c7eb000d1f9e3f380068fcb1f940034cc78026331a59cc03316712b9e01a8ae69b4702f46d147dd80461f725d0c62517413d363188f4c9d2f169474b4cc18132330278ec37b1e393c361bd8f0c999718ec6654b55807e2d52082c03302092d3e31b8b4e860b024418240d58042035206bc02101ad083e011820e8417008c105420d8046083211fc035047d11e601b847888f700dc23d445b804a116a22cc02508b12d4631d8b508087007c0214539812614e2022c01f0089034e01080d29edb1ab46c84f1985723c62662c02d1989333e01d8cce892300fc248454181361502076c02901d903be01480ee81e300a4078430f81320c3a189c09906250c5604c8314839f025c0e74049807201220e8c09703a12d3601f8b4c821f00ec08741138076044a088c03b0221093601e824c849300f4124411580760452188c0990621073604b81cc849700f4125424f807a093a237c02d08dd08ae015822a844f00ac1134229805608a2112c02b04493c6e0148f1a9d5313c475443e3805a0f8a3eec6250c5618b4003820d0fba251c4254f6b8efe0c8c105864e9ed306342ed8f6780d20f9a7b2c4d90b8d3d8e4af8c469ec3136436a4f5f8bfe171a6eccdd90f753d7626c86ce9eb7136431b87310d9d3d6626c852e9c17382c3c74f5784c212da7aac4070f753d4e023813c9ea31b043324f4f8d8a173243ac93f10e93d3637a86cf09e2198a7a5c1b3075d3d262a58a7c9e8f1bc4379806a9023204403a4f45857a0a727a1c2b3067d3d061eb87ac9e7f0b7c16e836a9e7b102479dc5ef0f793ce631b86909e6f032c1eb8340901b015c474880c9e6b17cc799c54b0afd3cc618c80fd06de35bc2c34f2f97d22352796c6af0f453cae3128a808fc31f840034f2981e611c42ca4c7398e60eb2454c93711513c9e2438ca09e4b0b4c168836a9e470a5c1d64f218f02353a453c949114d3c7e35c879e9e3b1ae43d2c5ab0f493c6e05a817d01e13c660f3822a9e2f011c0994f1583de07b41d64f138f0a18c431a829d07593c463838f0f88e21a22786c0470b5604ea785c0fd144d3c265bc8d4e9e0f32743d54f0585720eb2781c72f0fa53c0638387d29dff17a46124efd847618b433c4af995f201d277dc29907593be623f85929def117c3314ef588fe163a779c6010fa53bc6357879e9ddf1b6c3d54dd78db63b92482cdd712093bb635c8d909dd71ae43d14ee989ae1132773c54b14fd3b963a787ab17d2248a771c4690cc53b861da83ad02fe2c2a76fc07510221ff262ec6d90ea91bfe37d8c5c8dfb1bf403486fe915b251c4564909927e242433c4edd864210041c74c19890a1a32209c1b503722d6a208c41301061042469c1cb1a9e109460c88d29db725444778e790f593b6620485fd0f7939d673a89089daf0bb414e4ed584e209bc25e4ed38bce187c768c5090afd2e863c68ba10cf53b3e1ad8357031203ba766c3bf14e53b2e01686669d930c84763c3eb06d53b1635a8d36925b24b43c14e95846e3a5433b4ec38faa3ae261cc03d18713b06396840b0f993afe185872d0ef13af601e82ef04913aee014802d0ae13ae62cf8c1c9d6f1a9c3354eb58b3615ba755c2071d563682759c9df01113ac60da85969d5f00647284ead8c4a2ae2408c94710213aae5d7833e9d53110c26f4ea78b4a2a9a6b4c7831ad215fa752c029005a15ca402ca1b0fe2281c4028a131cd71b6c50d894d9b86285a49ec7db0f9520165058805143e286c3f88a170ff61c94735480594361fc450b8a070fe6022c4b685e90f1624ec49e894f127e2534477895f0f5a1ea430c861b1a52311c0ba82b50db61b9461482df00ae1c5c4028917928e245a751c31b067d3a862ac88ff0ca13a5659b836a9ae71b7c3274b0d839610923f8c7f1142635cc3f987fb161a16a44f58e95143e3a7e2f48e9d83963a6e6ba861a9d331f543ce4b0d8fe2284c3f98b0d1ae615dc74bc6b31ca53a566f78b4a9ba31b643d44d8d929625664ad895919251fc65868a0b0ff601e403b8d8d0e0e1c243f88dd09d271b64722c3030ea936363f98b0d1416286c6b98e450aee2e147298a070c4a1b6c7498e8f089e193447c895b120a))) (q (q (ReplayFast.packedGroup 6 0x168c6038ab50f3a1a9c1f883b908460c0c566508f8b461e7434a86a715422a94846c70915e52f765ee89c29777033c5dd8b06a1171ab45ef50898a8e15243ef4147948628fc2a285e3136a25dc18d857707e20ee43de895f12ba2594440881f1116228c3fc838f071a16cc5868149028e078421e87e1105a04141b650858bba40d60798b5a971f409481a8b8f147629642f183f10f7a257c44090851fba298a842c59b1fae08dc7258a5ca0cb154c3f24b8fa06a41948128b8f210a40cc54f85e31fb9421e3758057122942168428a9f0bc6347a842cc07063617742f18aa716b603cc69ec3f11a7a270a5c7c31b206a41942aa8a451486178c1f883b90f7a257c4ae896510ea220444587f9071e0e34586814302920ee418d84231d460d041558f2504022e3a841c59b0f39420650489d1161141fe1038da4a06b419481a9024a0fb072c090503594ce294455b903515a6270c1dc8c27112e26ec1818eb9159d36966118c270ca236941a15035a06a2ada832d06520f72b5483cc5e3155141de2a888daa0eb08d41188ae4a0cb419456a507390222292832d06520e33f74568506f9b9a2e2461f852d036e184a836c6670cc641ae1638224a0d30f04833c203067d41968309024a0c70c0c58a50618b36383a82fc5530aa2051c572503f86061d4a812cfd9204a190c81f8a8b14ca27844d18a9b15aa0c6c82ecfa32033150c4af89631196322c80c881ea0b7250c4798618a0b3116c06988291155415e5bc87b8a07f40947ec903f15522a6c56a854b0d5a3e8c4af8c8b1a9e1e742d48a36a0ab2d6462350538ff22592828cfa3080208dc827cd851fad41366ab8a22a0971a9c33250498606108a823c341071e2c34212816d0142064c822c14d01aa2094420504388020db2820c62f0d2a1a2281fcfd915a23f7456a503d85f22e3e06a8b8f104140ee232844ca07318bc33150259fb240945228a5b156e347e18d8fa312be259443a88810ff20fc41dc8d1f1d4540967ec8a65204a293a81bc40508062c2281aca5120672cec4e150318232186a817c0d50fce209a816c69b0f3d40ae4af90298642207a813c149160140966038ad4a047024c047861ea0430c6446d48bb908622ec262501f8c4a29c43978a72a03b2a442ef8a9ea0372a6c2ef8aa89407280c009800f002223a280cc8f30afe400c30c501787724056181898ca027116c00388aaa023116c45ac8b51149400e21d85090ab6156406484e92005403e19088daa01b1e3c559500b8636236a804c78f154d401e0ca80a702da052a802c6250c523fe2801c45b114a22b43ef862d08f5400630c88eb174e3e8a7ffc82f10293ff646d895c9fef18a43138625006e34d40648ff69ff70c6c3c1887b13853fe601b850f1fef11ec00388b29feb25747d14ff388ae15627f8c4c50fca22e27f7c62511b53fb62ef8a6a97f7250411b8bfa9fd729642ef8a569fd329fc2ef8a7c9fcf2a543978a92980f0fc460389c29fcb20fc5714fe395c6208c0694fe1916e13127efc54b0b053f765e18fa293870ee44e14fd99fb23f6e2f185e9151d3f6654e85df15553f5e190836a9fab0a2c3694fd38a3e14a425d4fd187d63f3e1df84229f9b0a647704fcb8a6e14d45844fc98b063f1e07e8a309f8b129425587749f8703f42c34fc1836605a27dfc07b00ee184a7dec2ed05e207da7ddc2470d213ee614c8f470da13ede7a386ce9f6b021c2928fb38dae26b414d4fb18d3a1a227d7c03f0076164a7d6c1b702253eae7d18a249f533e8c5394fa78a5212427d2c1b302cd3e1e7c38ac29d9700ac7654fa388021ef26f3cab714a2379c5604fa18a5a1d047cfc0830c293e7631f8611865a1e1a306c611010a18327cdc08100fa18527ccc75f0ece1b3a7cbc63d0f0d3e566b7836e9f27119c25a4f9188ba12d27c7c1b702293e3631c86889f170cb43c381eb06ad3e261ac835f065a089a7c3c6db155d3e1607e8a2a9f0700640f984dd0dad3e0631e863f00353dfe4eb85d90ad5275e2b8818b0ad51fee3fd85d113ad3df615b86d09ef703a409b49e7888611844f349d3802a0cbc4e94f799c1a1ea436d8a5a9eef1a2c24f86909eeb0f1436d89db1ee7314c3d54f7180ce059a7b7c02b00520d7a7b5c03f007a1a4278cc625046e331e46d867b0af715ec1b749e78d9e26b438249e38da219a44d2c1e71349277e31886d10cca07cc4d249db840e2d924ebc5bf0ba626b403549d381c6273e1ad8359058a089a4e5cce3032a20424e3c5a51c91270e18d89bf840e0cfa4ddc3eb084526de26d844c936716944d7c6ad0f4526b636782bd0dad269615c8224931b0c841f5823706d625c660d842292d708dc12d8d4f0085259e1028b5e92b70c647b5494f8c72331a00dc99d0035251e4c48946927f261449f4937934a24da49ac9a1126924ce4d4893292632664498492f92fa24ba496c975125924ae4ca892a9237264448d491192f2244247ac98111e923a64c688e8811325c404448e592e22392470c96f11c100e60138038805f25a40174893803a224a4a4c02b1e3101260138048808702340214045811a0112021c031008501160188044811325ac044401380260222008c0110111003e00780888037276c00d4947938e006a49fc9c3003524de4f1801a926b277c00d493393ce006a498c9d7003524be4dd801a925b) (ReplayFast.packedGroup 6 0x40c41b644c3943a27944d38a3901aa2e3c4108827153a1f7c3f6854b098616ca830d0611fb1423e3f48147211e290c2009148a25b18bc62a508f8fd2051c2009149225a1e3c5539147229228044e490ad13b62a7c8478a2b226644d2847d1491c1a252c5d38c47211e2a3a8a5c187027945262f19134a28732743de513989c618623f4c7e9227229440a39143228f21ec4ab8e0ca28b066c053814ca28744bc569831b078a0d044ed8ab701822a348a0c5a5194d44f60d285e715c50b5e16b828496772cec1a051398b5e051c2009139227944fe0088910a27b44d485689b513da0c6c1e285ef0bda38344a8894b10ea22245d38341071e0e343dd80a1102544ee0088934a27344e4856c31b078a42b289cc5af06360f147068951129621d44448ba71d4641a41a0838f071a1eec3de81fb01420b642f78b94a26f1e3c4ee50ef86360f1487790ad9e8225444a58875111242b2877d0ef226b1ef4895895ca1df27044fc85af063617a4706913314fa2fa48778a26a26717b42f7831b078a38344a8894b10ea22245d38341071e0e343dd91318186204a897c78f225b24ec895cbe91c1944a64aa912791e6186a892c1d7054a0a12891c09f0a9e160a890c6310cd1206e010801f1036047a88fc46b0cd521e643c8c21023d4476235856aa237153c0538582a23311942b547e9828e1fa488a8a50a22f065c30d51159c1a254460b887511960c6c1e2878f1d460d044ed8ad303f2033c55b8a39171e2a742a18d432227207c227862322231ab433347e9828e10043f441e1863625444a58875103e22241c7838d03c20a140288203029a03241a2510f907a338a885c31b12a2252c43a888922160e3a3f4ce0d12962e9c3de85ed0bde1eec1e2831b11120e3416c838f12a221d446585af10722c4c3f489ed136a202c5718843029a03441a2855b03ae43e2886c0d106891fa63de85ef0f760b6443a85af1d4641a488581fb0fd1442e18d90ab068203240a64b138a922c4a602c5fb1809442628b857e991b17ec6468c5aa18f17b48634147828e2992883ca610e122972882c5310c31440e0e58a22a203204457190f919ba156422b845519c6031c3f050ff846e297287ec69d187d434687c8bd6a17b03cc691504f813e0db269ec6290c4e1f820e3c5e92169051e0a38d3d149e2b5485e8a3721a22b4406789a31432278418d904f068221c443c8889174e2efc0e381fb1f4617bc2f690fb15c6100c1c682d90f7543ee58390f98a8e15243f041c7819e0c6c2d790d115a2413c1a08879184221c45d3888914322784200838f071a311c3de87bb033e0b6454d85dd0bda2b8c41f81c7023a03cc87ac59f0b21071e0cf81c7029a15245dd504fa1ea10048278a9b0bd2150c784cf09188d413e1038ab5209e2f7a87bc6310cc9413e3538695159a2afc3848237209e1eea87ac0cf06360d0c43c8bbf10e22e9c57d83c10786268c50c89e108021ef43dd85ef0bda0db41b58f3f01ea08bc879c811102a1f942288ce2a1a3033c50c89e1063616bc3c7893b184e0d0c20090d0a1cf07b414d50bd949e0c6c2d790e715a20fc41dc90f113862ad48798a9b188e257c4ae896511161fe485990bca1e7168c3ce86a70d2a2b3480a8abea1e321c46138ba7188e2a6c877c5a321db21fc4ae836d0f7a43ae0798bd8a1d3216412a50e7943227843c7893b184e0fc48688ce6a1cb03440648ce310121f7c400823100860962871c3b9217543862d58e0ea1bf150c54e50dd919e34d286dc84110861f9422887eca1b316842438592a1af0234048825ca1ab0b5416e8254a19f1e3c49d8bb5219d43463c78939174e1ef42f685ef0f7624ec61390ab11162ed40fd80230636433486885470ab2434e21a88daa1a31f9c3f28843102a053416c8394a19f204440a8ce308a21f94866c54901923372228c54708a21562865cc17111943267ff80a7071d3ffe1b68f3f1ffe0412863cc290c3143162cf8e4aa18714dc30e50c18b56392a85fc59f097942f643a90ab06360fc41dc84231d460d041c7838d05f20bf40fd80c9172942ee0678b0d217330cc1a050b78c7e0a3c36850b58a86160a859c3b903861092858c0fd144142be2a1881ea1570c6c1e1907181a20d027f2c9650ff22574445895f10ea0c6c1f883b9071e0e341a08423014205341678fe49a7b34f48388ad4a153004c007803ca0e341c456885e90bba1e3c49c8afb063642a43db90aaa15b0d040b7838ea1572a6c5278a8b06d608dc6e68abea1532b443c78cd199a224e2835c6670cc6079483550a38c5e1bbc85150a78c621bdc33450a58c5e428e3498664a1431b7429b874ca12b0c6c1f883b92129427e1038b3b1d45426e6119099840e195269ec1470b5e2a2c5278ad5213217742f48a9b21062d6c079909b1a7a2ad43538695213b2b348468abe9a7b0c6c69e509b8636257c4409042a133411c7d15097959a1c2455f504792ca1fe44ae888b12be21d418d83f10772411a409c2d9102542561a0838f08462c3421280a102da0be406a8825102941e60509044a04b149475450178b4a15ba0a3c14714c9301e38e8688828f051c56a4b8f8b461e7434a86a71582405c5674147971e40940a38c0720f23f72834c31b20d1424e1a190918efa155c3284c0795162aa456885e31f46178c2a2895f12ca232c3fc8b07146e)) (q (ReplayFast.packedGroup 6 0x491e23884b896332c6443f524587d629ea921c3af05760ed2920c319247f0f3c755523d94a248ee1df9014a4731d345cc878ca46f302c1d982eb1e8948d61108664a4670f3c103922aa3eb188c8fa864ca4631e1c05b8331007d48be6a28c23124507161e981c5085548b61b6920307ea2042915c8fd10ea48a632792278efe0cfa912c4e508b1476e8ed864ca44718a418e881e95ff080457f4c078c6e301a910c3d50dce1eaa90dc629063a236a909c6db0c4a1c2490c87bb242619dc4838d8117d224943d584190e9d484e36d8e7f2425485601b9214a4271c2490c87b90a2a00dc3dd9213034a189436d91d90fde22cc90d921f8c9a487659289530f51486e28a842f0bd211e290cc6db193d485e36d8e7ea42b201c90352138e121b6c16d82d3189224143a75211878a483e1a08bb90ab548360d7810ea41718e4904c63b1261481e28a9205834a2b8a901c36d05b60dba900c0c3063e0d025fcc56f0ae206345fc51ff8d6247f602384b89f671e147d951fb8022004c01d51f98bee316a8fbc71d0d1547d6227856a9c4711b471151f38be62a428f8c5450b6d47be892838c9793033c59d48799792252a00fc021003e2fc45c5887912e547b641d88dca3d71b6c3aa51e98db61d327f2c80d1fc9479e4a588a10b6547964478956a3c72efc42251e18a8628fa8efcae31a7a20728eec7b90e122ae28edcb251031476604980910ea5100e20187110f75475e86b82071409475601b80330b09474e40891b78ffa010a8b0c0571189445622b86dd213141a63179160828f41a453391b7222a051a8e8c3f122ae1ef28e7c6770efa15fa8e6c69b0f45472e8e291c719c6472637087a8a38f0f243d651c5878e470e37187aaa383322c46590b5023234d28dfc44f1a8546f64658c8b11e634d481890b4a3770f1c3d551b9923e1c5a8dbd06914c946d640386dd0ea946ce0e58428a36308dc7eb51a98dbe1d3a8d3c62d046219e2896c5c922de15ca889c3f11619442e34b912ca0d3078483491a8a1b736e430e506994a241a455b89dba28e276a834d147225e2b4c8d88a8d1c1a2544440831b078a336c51c8b6503f241a42ee91a711960c6c8898558a0d3269c5288b6503f638344a888cb2156287483489e5078a0c6c1a080c921b6255c3fc90f1235a070c4dd894b1142254446582f9083a43cc88585070a8a16ca8d8d12f15a60f1418d8341235f03048a051ada25238328d5c80703860be457151a983c22b528d3c543153a168c2c880f31a2946964008808a347072c06a51a18c320664310519f8a6e13b43a6519d8a8a15628cdc1c90c3546462cc856aa293027c082510d8c4a2b02595c1f9165543be2ce856ea15b0b4c12d50478b3215ba68fc5ab135d078618d8d1f078a07844f689b5208e38344a8894b119622245d3840122920e3c1c687bd181a1eec0cf82d90bba2b8c41f8a43027e28fc2e485cf09e6176c0b58b13029933c65f4887e83c3347c1e281470636411c2009149215a38344a8894b12ae22044448ba70ff20e3c3de8c0d0f76067c67881e1012226ea0f0c31b129622241c682d9071e254443a919100ea202c5718869108607842a490f9029a07ec88650ada29243bc53f50798d5a1992629cc530681411e68f83c50636155482385e30bde10048cd90ad1c1a25444a5887511120d0483c838ea33738348ccc957232f1fe484750478aaa10048a490470f7946562a6857ea3272fa487642ff85fe1b8c3a751918042008c1a250f19c1a36e430c503d81263f2a7f2c9130dd1347e5278147063640f44f08a1915160fc41dc90e3146e347c2f185ef0bda17a454d90f10b4642ac7f28af321da222c409518f88e246362a1857ea12b1a8461f4e498b563922576c59f15d940f618d8555212a2aa42f183f107721ef44af895d12ca21d444587f91d460d04834838d071e45ec21181fb0286052481e518b914223aa8c4c3b9209138ee40f86231c761a328b5c5e3191d44c628e8540a12b051c2aa85af0802411c50c89e10aaa0c6c3de8c47181a17742f78a9b0b362d6c0799131146e0db487690f115f6222c44a9094a2631ef42f78c0d0f7628644f085af06360ee48bd916b1132225c43a888b07860d04898838ca30f3e942e651858bba17228c1c5a5223945ce8b985c6828f1f5c0a351818dde198a8bfc0d11a6945f60ca836ca2f70fc48bcc3b9161945de31f8786a2eb06cc05f5173836617328b8c4bf0d9d45be0be80b501d945b60be8572a2d70c6c1dc8b0d071e45a64458896a2cf0ee41c75165846e458e3c68afd95fa3f5a61bc093011e30da8b0c697187d204e18d8341071e0e34064819f1025457e20090e299e300cc01a837287870c6c1e18cf0a2bb07ec87950e38636438a8adc2830da14566049808f142a30de3108c370f1d455e3f4895c85530f1c3d582a9071945568a28edca2a71b9c4b3513381e6410e190904289870fc484741478986051c8998a66a2a303840c7514f89d62c228a6c6a90cc944d611b8bd2a26739045319115880221744a58be9174e311c52b83210b3e43b2847c3bf161941864f9800f0026004449749df93be1e1a5c7c93b0fd32fa442e44c3828e1fa48478a51078a38344a5888906360fac555838f0286052488a8a8d12aa23cc4508951182e220443a8ea320d20d044ed81fb156e1e3c56990610986) (q (ReplayFast.packedGroup 6 0x1a7c3454089811226a41fb914f13320024005800d011226a41fb805f039a453c4ba83190052009c09a80f306da21fc440888712be25143de85dd2562308c8a7897525520c64031800d001600241bd87870b1e2444311847111b624c463f8637132224ac103909116c526662bb8975063225bc4b4800d001600242d189350f1e433449c8ba715f63cf43dd8c0d1ffd02268a789751a3a0024006800b0632018c3c386230112168c2ce8935130a1e3c96392d88113018c8a7897500be07343c3802d0052009c09a857101e62614004800d0016347430092c70c461824044805f1f82018c92a88f5263e266292ac31924a94c4628a86769a3b017c0e6914f12ea0cdc030800d0016002449b83e7262234742d18e07126936ae992893a9a3b453c4ba83190052009c006800b00124aa409a80f31a3a36ac49a4d1d879e453c4ba8319001a002c004837b12220db44988881192e2264824801a86d30c644a8895710ea22043fc833f1a3a0da2961c73925854c460318061001a002c00483e907d623d41d693110fa54c9e44b932597d23242991c2970dad4c861798414a63f0a5c20583b4a63b0f3c0158899112e21d440f8be9067e188c57782070db241e44c8531b879e0fdc18c895f12ca21d444087f9067e0dac98cc253262f0f3c211531586320fd4081836ca0e30f348385313837a04d2676c3eb19d94c4617680890e6a0a72987c5770632018c006800b001203cc08a81af06da06d41f5930d875e23d2985c029004e002409c813d035306a408a53098d461e8a983c4550fc94a0e1f383aea29f00340058009126e00340058009250624d43c789450ff2250c479893b184e2fa40e58319079e3cdc19f8b0d19f60fcc1fa81cb12de25a400e8d610f661884285914ea5070c64006800b001224dc9829283127d4c161e780cf25fd4c0e35a837c919f033c4678cdea6031e843ce86af06f94bfe1a0887525fb254464852fb84921a42204c40906da068c3de52f98dca1ea297bc0a102954bd61ea91c2a5e7102407c836ca5e31e3c6a98584a5df04fc1d748918fda2242976c5f325d722144238d4ea5d318946b452e79abe0eba972d2570c5a236a908c5452421445e2f59116a5c7040c2c152e195f60dba96fc6070f9d4b763118786a423033c90852db9abe0d7296cc81d12714b1e006800b001215142a192c697fb08dc5fe878ca1670fa42ee87d29e770fbc8594405880a3cea96bc70f0bf61efa96ac42902ea108a969c4e91a854b46967842502e634d2967c1771a694b362d08590883b250c4798941124e1d4c20e8620a5971c3c2f687b8a593070c30d52c7928e180447452c585f63cfc3a752c38e760222960c3c51c154afe49f859d1d754af610483cb067d49b62038f3f0f75018e031893b17d249b295dc2970da149b6004800b001a24dc648926ca5730fdc1b552b797d24acc3d452b58e3a43f2959cbb511b619142ac4063801a002c004806325631e2c49a52af879e24da956c2071a654aae0dc81b3076149fe07981bd02653dbe0e58ecb983e1092031cecb12fa0cac0318f6f00c2017c1f24ea59096082a031cea50b3e018a4c0c68d0e520922031cea500c61e5c4c08eb913392606765897d001a002c00483771222018c3cb832b130224dc1df8303131a3f444ca889717062fa4777899080c73a943ce8ecb12fa0cac4c083eb001a002c004831700c61f5449b89a921da2fa493f4ecb801a002c0048ecb126d4aa602f8029004e04f409c810b03994a9e31386290fbd4a9613e828105c60c42951c8cf0ac14a861bd87a0a53f0c0c12a526b846e0952765c317001a002c0048ecb0d5a1ae435086b313222444495801b247f1b6c91f4ecb9d9621d44a8927e9d971e1476589911d4a49ac4c28317001a002c004929f019e25d42d187a306f624441e789bea53f0c5c94ec3cf06813dce7b98340a53725443d55299860626ea69dc543019e34ec6a752978be6323a94ac37912e94a4e1f48b22a52304f409c81a90399018e016802700c64a3e25c913109794a3646d928b91aa353a944c72f0f993a96752805f00c6176c941c5a51d754a061e786211b721eca937c6db00353a9675289850012002c006893713124a0c9378975251624bc940899d0d6616ac3ce5281930a4a044c886db25114a2e030805f06560de41f28f6ea513150c4b78969003a0f3c3d98951119648ac69a855916260824100928781a24a1622b8455160149be2a1800d0016002407e81cb24de23444ab8b0724db217493652838012002c006893713123a944c28543062e1e14030806324fe25444a58ba71926207c4d487d5250226443828625132a24c4350872f0d161b3c368868905d2148c044829b09ba103430387d2a5031e14016802b222149fe006800b0012217447a832b24fb3244497527b903a252a93cc1cd034e49a42e44ff78a123fda93bc1bd0c3549d629285cca4e716ac09a52718362103a937c317001a002c004883b110e04741b680cf07d649b64be832b11e949ae2cd8ebaa4d306b40e6526786f2304a932c6e724c70f443d952618dee1bd4035525f846e18ac1b781010fc949760748358a4b7019c03287029cab161472a867aa4b31acc25e525788ea11dc572525587d649241b652538a8a2c1a928c15d0b99493e6a18a8ca49b1104248524b8bce3f0a924c8db10fd) (ReplayFast.packedGroup 6 0x3ee60048fb89f9b00247e6407f801201fa7cdc0091f353ede0048fb68ff700243fd407d801201f201dc009007502060048080807b002401e4faf80123eba01fc009007d3dae0048f6a8dff002437f4ee180123b827a3c0091e8d3b3e0048ece96af00245ab4b0f80122c3a035c00900d52c2e0048b0aa6c726ac4b690fb819e072c996812321f61ffc0225361831a06041d8535f8be61ee29aec5a701d94d6e8508ce2a6b3169c09a535180124d429abc4f109b94d561608310a6a70bdc13d53518b363eba9a7c17f02cd4d365e18934a6970ae414d534180124d029a4c319179d48162859204a68f18dc3978690a68b0c0c9a1d1b312594d0638387091ed624aa99fc35906ba0ddc113533d8a8212d299dc5fd07f61efa99cc5e90c312bfe22b845515fd4cd63129331265e4ccc99a53378b0a14542c1532f96be259c9975335a0ea2b8c12a82af100d4cce11a90d50cf14cc6102932f83fa2c02996c201063a0d0a995c0fd0239451e8a38b64a65318dc39992baa63b0f2c1048346a627152c2ef857ea61f180c2c8530d85fa081412a530b924e3512972c3b906363aaa96cc5f90f794b1e38f87cc8bf717ec62d52c3a426006a93fc54b24fd4abe1f487d2a52b14c425b528385ee108a93fc5f30b05453e9828781160d419e1fd8b089f8317cc3de4f258a96177c2c14ebb8a86236a68ec5430b0926a62e389a18a5a1b3a4cec7350c0a1f4a0ccc19703321ef24cac2e5062126263e9875f0f9d261618183cf1dc925f621189798f5625d65f4889687bf0b6c1ef496f83be075419f43df85a2108a031c3250a92236a005c9350f1e24ec5f4800a80c3072c6b0802b8c42142c29c40299606227200ec05f084900361f4842480171eb449b40098012002c006801d12fa24dc0318029005601844d483f706b60d741db87ad12a2255c60b87f90f1e10944d081cb25290186004800b001a24dc004800d001600744be8063005200ac1ef895112aa255c60b88f30ff21e3c4d0835b06ba0ddc1bc83b7122224b458a81cb0606109430d899d07d201821efc01d12fa018c014802b25b5022622a855880c317743ea87ce80bf2f9c44b402d8a8a156a00ec01d13520fdc030805f011225943fc802c811302244c4801d192626a202fc0891312007402f89a880c302244c4801d13520034005800900c224d43c78959127101868a785ab12e9017e440802792be324a00ec089229e25d419b8029004e0034005800907be23d400e896f00be10344bc405f930a0cdc004800d00160f7c47a801d12de453c4ba8029004e018409a805f026501864c28009001a002c1ef88f5066e06bc7e0405f80c6018402f87990f9e06cc9414985866e0024006800b07be23d400e896f0112453c4ba8029004e25e608a927292df018c030805f039a06ac4bc401d8012003400583df11ea453c4ba833700c6018402f8029004e24d43c78939128a2bec3fc801d005a0fa44b78135039a25e60d3928292df0024006800b126a02244c4878f12722bec19b806100be0f9c987402da29e25d418c805f0052009c1b680f31a3a04d200ec089131200340058009126a1e3c4a188f31272321c57d914f12ea0c6419b8ebb130a00b4128837f12f200741f9896984660daa00ec319011226243c7893b184e2154838893915f64c544a188f3176a0024006800b07be23d44b78969003a2b8c8678807000208bc969836b06de265430c49798a8600a401385e71da649fc85a48558796419a016c00d0016002449a878f128a1fe449c8afb063200b41f98f25255e108a016c979063202244c4800d0016002449a878f1276309c75d898520e224e457d9315128a1fe4016836d06d604041b3885503aa4abc19f52bf88160eb242ac5430f1e24e4643896f12d2007486785e70afe495c2398855047d0d9e1e5833f029f0aac211402d81123aec18c8989001a002c00489350f1e24ec4c2854312722bec98a894311e6321c1ef88f512de25a400e814f02020d9c4ca857f08e200b4972892a805b00b401386a5220a12da954c2450d1d26561f4878f12822cd449d8bb500c625bc4b48061001a002c00485dd0bbe15f489e88e91a864aa44ca87d325861cec3978163053a0ed2954c969003a19ec31684350fc1053e18c808913121e3c49d8c2720e2150c49c8afb262a25146438bb512de25a400e836f216a16142ef913d0bce20fc40a814f11624aa46a1842f15ce11ea954c0c901613aee8a785a712e934760de81cd0356069c68e43dfa29e25d4006800b00120f7c49f85a70012003400583df1d7624fa1efc3eb011226248a78975063200a4013800d001600242a192a926160f7c4d0837b122224dc73d931d01e64c4c67643df866e018402f838507be0ee41f580891312453c4ba8029004e1e3c7658939037a2bec9878134a553453c4ba92a90f1e16ac4d042a5854a2c02954d14f12ea16ac1dc893b184e3a8c044898907d624e457d8fd703aa08b498a831920e225143fc8c870a8625bc4b48027001a002c00e8009005624d421182f705563c9412990cf12f2179c13d857f0d4a11dc4954089a29e25d42d08088a4ab1c7c3ed4089a29e25d4044810b00be00a40139091826a49a42c84fc180c6018402f92829a3b018c006800b0012109467683b7261926662ce85708113453c4ba800d0016002404492be9323))))) (q (q (q (ReplayFast.packedGroup 6 0x283c3c58939174e24ec5da8c230c7a18fc47286230136026471c8e650ae6113c32684ab0b321b6436d89ff14261dd4383871f1d21399631e863f11ca281c32c8a170c6e282c3c5893b176a38e45f4878500b601749ea8e65044e4b6a732c659142e1e2c49d8bb51c722fa43c28d3f03f24b6a69fc659142e1e2c4a08b351276308c311809b013202546048d3314261b6435b84b71a7e1dd271ccd6700f201dc03d80c1016a038c2e489fb005a280a6dac24f04ed359e32c8a171ace287c2ee87850f1624e45d387bd07d2283c31f863d11ca3efc7d18e3913ed359e32c8a170f1624ec5f48dd10cb2285c73293d91426359c34e8a0b0d6e27bc3548a070bba4f7c4fd856b0b4e36d29efc659142e1774311808b00f201dc4b6807b0f1624ec4a089391286308c5da8b35190e23cc8a986190c364f7c501860113fe150c69a92d316f605cc8b0d1610a714f7e32c8a170f16250c47986191276228c5f48c17011625b42a287a91db62f5c2d984ed100e141c9eec8c10a71387650786311c394f669e886591cd54f5e2a28bd6a43f1b6c90f528b91ca3a5e31f8a0e9ccb11142278659142e188c02e8d6d140e4f547328a131ace1adc25589ef0ade1e2c49d8c230ca2081c50789f30c7e038c4724e658cb2285c22786230db62e6c3264d67813602643ba87c30ef5196632c93d09a071fe48314b499b0219da32cc6590b4a2d2261ecc8726252d267328b491426190c32c809b012a01749ea859f0d66340a60ec1cb18792d263a28b491cca282c50d86db2426287c4ff86430cb2026c04a805d0b4a4f5460e8d039ace112425b4c1d8cb216944fd85430b5627ac50587f100f201dc03d879b0f2a1ae44f793d7251617742ef87cb14061cf436385c69693167c32c47438f321e5414046598fe2340c4fd856b088a35b45038659142615bc227862300f201dc03d8a0f0c7e2394071906114361b6c3268b2512a62bc232cc7f11a0627ec2b58c1d0136026403c807b0faa2d24503862f0c62195c32c8742969330743ea8a1f0fe2340c4fd856f0d663a5c5a48e1b27b93a5e02e87f11a0627ec2b584450c861acc60e87d5143e15bc04d809900f2016c03d8e9727b24f74472863f0e061d0e3a18774a7bb286c03c807700f6037407189eb20c2072c1e78aef07ee4f6e4ba8424a7b3026c04c807700f61b643ba8a0f0d8e18fc47280b50166173430985909a07026c04a805d0aaa35b49ea8d0324b2284a733c1cb1be1340e733805d0aaa35b49ea8a07183a1e1404d809500b612f425a87970d721a0422489ef1416286c9eb88971246391429b8a0f0c7e239411393d9164a254c3d98aef1a054f6604e89ef140e1e1431189ab011625b43268da108aa27cc99789cf07a6036c83189eaa7af1e143118c2317d2193c6d087b303f2340a9eac44508dd399e6b68a070db6286a71cc1651cd217326d9c1650b99340e68189f2983b35b450d8db3143e30745098a072426399a6d9c79d1b661acc5094df5813602646fa4db39ada38e450d87a10f3a1e1402d8a070db636cc4f9837706f227bc4f583030d42282c72782370e0e1f3450783e90c7e18f48d988e5267e226444a8afb0182038c465836b1cda27ea6d9ca0714361e746d986db0c46081c32793d3964a254c5774e3994361d143d0879d00b601649e987cd0e0e19fc71c8a070db60f9c727ca0b06ee393a9e9c3b714361e8402d805907d20f9c1bb837913de27ac18191b3112e2fa477793d1941e18c450353cf984623527fec54b1ffa3f029e6c577012e025403c807700f6150c66e80c1026a03cc08a85831e4a02e42ee85c914054f2e3178786a793025c04a8077277d4f1e5078471180d4f1620387110f7d4f0e57183d1100d4f06227866296db113c5b687a8a77f04ec09e80b3022917ee2f489ab011625b43c5893b1272250c60b8be9174e23cc76d87a91a5217ec62386e70dca1c5488b8b08a77b03a42b753bb8ca21dfc1a153b98976493425e53b7892211249dac4470d9d3a3e2278e8ea7671bd423186cf0a5611329bdc69926f515ee3c0857aa7631fe421149bb87d60c844dd916907194ebe14c86d4a74f0d6c1ab8189274d4eb6195835727570f6c1ee806aa7530cb431a835b06ae1994333818909fe4e9e164806aa74b1fbc48f53a38bd21ee42bf851708f54e8620587370fa54e7e14b83ad05e61b429cec6a31765473e5b08c87239d4e6e1bb837900914e66159833d00ae236c48a86470dd14e5e02484b6a72b18d433453938b3615aa9c8c501031a01aa832c55120c94e3e195925ca71b121c5c490fd0d1e3e34084863b00794e2e45185b323e21ef4289819d014205bc16f880b102a2b8c42187e51a7a052c19388daa71323f443a92270ca14e1e34f9385848a1a2a9c1cdcd171206dc0875381865a0cbc9a8537f9d8e29e29bec32f0c6e0cb47b5832b1f6613d422184470d121a441248bb726f71a7c3825379804a008c32a537780c60c8c3f2537588022bcc1b5870718d14dce07180eb02d149d693a85c898db03448cd8c6d1a694dc64f580110026003c49652e986324ba29b7c31906d54db629b9338a6d706240765369a6ca0dac1b6823701fa28ba9b3ca3b14ba298480a8a52a6cb2a4c8d88a6aa3f70c045845195885e4652004c00923f54986004926097f300245fc5231801248c2854c0092151) (ReplayFast.packedGroup 6 0x24e46438a0f0e5e1f4c34885dd08e2121c7e189fe996b1c9465a541581e603f45c489fea8271c543dd82db1c35504649d8625281f308c326540d86322c8aa05c01701d950266e487baa80316a48e653eb8bd2150c9fa857ea6fb0abc15a842aa30b13ac3105035855a0c127e5c8070ffe010a70dc6250cf1376636d8a130d36386a6bfc3b703f20d5a64ac6df19c51d2e1fb8625046e39d433c47038e9627bc1fb87b50136026450d87031afe1b6c5098c95141d35fe507807700f201ec50d93c914061c0c3a589ef07ee190c2fd8fcb1426484c4028dd90e0e35fc36884db206a327c8c28c8e9bb337646a24fcb8e9627bc38183f70f6a026c04c8c959f961dd43bb86b30fad1c0e50d864300b6017436c87050e0632544a64dfd85f2204264ac74b13de1b649b189f307ee3f2c04d8099192a37f29b1c20706320f3c6edcddb15dd325603b807900f61b649e48c9514053f2e383871d0f76282c4af8625121308dc4844c958eb22cac3f885fb00b2005c26d85c70dae17347448fa4965717ec685474b8c8617ec04d8099012a01e402d805d0e96284c64a87071f96285c35a87750db21c0c50d8b2b13e60ddc13f9363049e4df43c353c9993e45aa595c3f716564f1e4a88aeea6c7026404a828103ca09fa7e5c74b1426325438387890f6a1adc7e5503580ee016481a80150532059a81ac07900b623940b2829a9f97026c04c87d70ef1325664a8e61142d32561fb87bb0e96284c35a83f70132025403c895f1102322c81a8b2b13e60ddc140827f0426093c6ca89ff192a4d8c4fd4b2b910221d43f88099012a0c649b78fcb278e08b44fd89ff04f62cac75a503591021ad41fb807900ee01ec2ee85e90bc627fc50193c920c20c647e5836d206a27ea9e4c7f11cbd4f1e04c809506324dbc591822d13d60dec13f4c95992a27ac7908b22a6c7322c35a8543278e15fa7e5c88110ea026404a831926de08b413d827f03f20dec6c789ea8e971d2c50b878d12722e9c1fb87bb192627fc2fd87070e12282c3528c3e8e9750049e4874b13d60dec2d18c1127d91d2e9e4940113f60fdc4d5808b12da072c3a585ef26c62264477842508520ab417d86211f960f349f5536390ea20dc465825126c64fae35c859f176627ca3a5c1cb04a20fdc045896d191e257c4b1896511fa220447987f92336187c21284290a6e14d4156874b27d62024979884f12b54f26a0089fb13fe17a42a193c913d6353ca03cc8b004d4f261bd85ab279150161fb81cb180623ac30f4db58d4636d2a00c7f107ee17ec04d809500f201dc02c807b0b4a304435c906109761e8c18c847106f627aca0089ff1d6a03b4a01c0b70f0d50062f48b231ade3f0a9ffc6d916614ff61e78d4c93cf11944f353fb8e821b429fcc7bd27ef06842c153f59be623529f9c54317ad4fc61e987aca7df4c6c64753ed812e025402c813d027602cc07853eb9356022c4b691fb85f647ea9f4cdd50d214f9e37183010e9d4f962d987a9097e1b643674d99813602643928d98a7c71a543cf53e1a56e116a9ecd3d920c14f7e1f88f08a7b3033c1e78319163238727aac7111ea94f461e893cd8dc6382a884c519221130166438ba718094e6610d835ca5b70fe438a87baa517323c872c95f12ba232c5f48b6d0ab13a5e628802c99d3136c6744e5f8bf617243c3832b1cbd3a461df87aa9d1f0f442114e6586560d72729c50b0a321d3271cc1f916bd38761fb8b229bf3136c2e34d6d860610aa6b3c0cf13d533a60e988e49253112424847f3855e108a2fdc5fb143519661f48b0c8bf733a42fd866d0c5e20122fdca0b27a2196450b8ce90fe617ec3c58a1f12762fa449487a89a7f05941d9492999d21b6c50989291be933a632c8a17173633a470e89fb0ad6359c6b68a07088a113c69f862300f201dc03d86510c9a1b6c5098a0f0c6e18fc47280b301c616448308e53040e37e270ecd3f0182359c32c8a1700f201dc03d805d1c3a18c431984df0b8e280c5e5cbcb0059387669f80c10cb2285c66e8d3f1ace155403c807700f6151450185c9141e399478d4d3f9a7e27ac674856f13f6196450b8e3913fe150c3c78cdd1276033c5da8be913e6156470e8e97142635b46748e8f089e026c04a8e650c821a7425e4e8f889e026c04a8449096938e632c8a17178a359c674858f0892164469f89eb0ade27ec03c807700f62ed474b88e50172172450185451ada2c1c4f98e65141d34fe6b3809719d215bc4fd8095026a03cc69f8e3913fe163c224928a9c73196450b878f12762ed42a192f11d1e350a69fcce90cb2285c08489ff185e4f32674cd6d1ace196450b807900ee016c03d8a07141e18dc31f863d141623943c5809d12762ed45f48c271c7241841158ce91d2227ec97c8d3f13fe16844f580cf005a280c59389f706363efe1e283409a7f196450b878b12762ed469a80cf0cb2285c3c5893b176a2fa49108d3501a2150c4a087f51356022c4b68fbf08aa2bfc69f90e513dd3efe0688c230c46022c4b6864d0ca21b6c9cc4e9180f601e403b8e3920c2016c507863f045633a432c8a170f1624ec31e88e51ace15cc05a85c9140616644ff86230a964082674ca070cb2285c507863714161e2c4a08b351276308c311809b01320254227864d0ca212ac36c86db040e284c4f78ce90ee938e65038659142e)) (q (ReplayFast.packedGroup 6 0x18402c894c80bb0f147b94059862e50ac4fd807900ee01ec02c80b7066602ec19789f720c20f143d8895110ea017466d89ea80bb025c04a927280b3016c503809913de016419589f70f52255c3fc805d0d4e03c202ec059065627dc3d489570ff202644f7805d01e3284c045c3bf253101763d4894b174e1d0c4f58ca306f21e8c3ea85a3143e324c4ff405980b227aca1589fb00f601e403b9061062e4c1202cc07b00f201dc8308aef12a2232c43a942b00b203c404c8d7100f601e403b906113de0c5c4fd805d0bb6016c50385fb012e025467083cf15de2154838833f068207ec064808b026a168c3cd89ff237e199a045c95511e626ac045807712da03cc096811506d20fcc1fa83eb13ee0cc4472842d0fc21f7c5718ce30a66186403c807700f617742f0858f1406111c2e34ce180b203c404b809500ee338204cc07b00f201dca12906100b6281c3578317285627ec1e78aef12a221d404c837b260a27aa04cc3170132025414081f9067d33869f68ce1026550ae02d8a071b862e1450b5429a64a2352a13c6af2839509602d8a070d5e026404a8cf2a84717b462d542181d20dd41ad4cf3844233caa0fc3c50f5550762d4941b86f61e8aa0ac3330f0d4f6e1fb936ea4630ac41568254a45307bc1244dd5849236d60f787869ab715ec6a74ce992462fa45774a0f86f63baa381c31901820d361e78f7280b7016c030c5fb0f0d016e5078703143e016c50d86db1baa1f54509405b80b60cb46ad834d19d227bc19589f70e06287c507806113d636d465287d51436284c6f7c3bf1d22376e4ba92989b6b01844f585ab141d356e03089eb141e016c1bc832f012e025403b8133027a33862d1811480b7283c3818a1f143633843ea8a130db6016a670ca1b1baa016e03d807900ee418418b864300b60f3c67089f7066208ac67489ef040e376a674ca0f00c227ac04c809500f20dec6da828099c30f3c18b8a0f00c227ac04c809500f23a444a8887513860cfc4f781f906f60a0413b86a303de093a448c1e7044d0f6644883d8941f338450787450fb5283e6ad8a13143648a4670894d0dce1b9450785fb1bde3e6450b8793127633a45f4875f0ece1b44321805b0f5a21741db89f705320cac113835c99d32fa45da806113d626ac045807900ee25b403d80c101d2036c4fd93f10ab600b4671908919d2280a914ca1b14261adc6f74d5b943601e403b807b20c20f3c6ad4f1f85321b426f7c94d0e06287c04d80990db237bc3ba4ce1942e338450d4e6b81d20d72670c7931baa3382727c3cf1c1537d62d3856e9a470fac6914dd986ea169c0748f529983308c613922880c3330450d8dd5243a01826eac703143e1b6c6fa8a129a131b6c9204cc180c22c944a989410e06287c50d878b142e1f549f48a1293e70fac8474805902211dc925474383960cac4fb83bf07d64f6c3d54269884a10ac169830480c309a45098703143e286c03087d50d661c0c50f8643013602643bc871f19810186134808b12da285c3c5893b12862fa44798dc30dce1b949f8880711820182134c8051416189450d86db0c9a113c60481f90e8a17ec04d809504d21f6c3c389f313de1d0c35c84bc8e87026404a874293e7081c18189f3065627dc1df898c84d3286c1348e6a9a0b2bbc8304269900a282c3128a1b0db6193460481f900f201dc03d8d0520c2368413489ee9a0b1c0c50f88051416189450d86db0c9a113c60481f9013602546ca89ef0606454c0fe8d05046e342425e84b51c9e11c4383867b0f9a243c1f487f92365342622788051416189404d80950b3e1e6c2d289ff096e27ec07e84710a863952682c1170f42167c2d289ff13f6342422b8455076e341469a8c511ddd36561bb8f1e84d33c7c1348099012a1ae413d4269889e201404d809500f201ec127826900321e742cf8491096d34662ee8d60900b045c402941513e6365450b8dd50d4a1e3449c8c871bb248c42438d1913fe1e0407e941c9a33365450b878d12722bec68c848719f227fa918c5fb24621a429f4c6db0f5148c603c8383049200540f781e51d9d3766342868327d137566ca88050e06287c08b86431baa48c26cac703143e375435085fb0d12376440289fb1b2a27fc2a180fd283a4fd450d5415900a27ec68c8703143e17ec507872f282a285c6ca86a113fe1a242a180fd06320dbc6b7941ca82b1c0c50f8a0f0e5e20144fd80cf022e190c3c492310d4a27bc103878d12762ed46138e6d1b1d48c62fd809b012a01743448c3f090216b423784bc900b20145074d9986320dba402c805142e346458b8317282a2f441b748058c8619b44028703143e17ec04d809500f2016c02e86a11b32169425e84bb08ba1c14507872f0da21a2c87392310add506618c895111020dba6eccdd9143536663ea8d98a82f18a40ea864e8e374e9438d53e98bf61c0c9f48a1e9a3317ec3818a1f045a190c336880500f201dc03d805d2832505c4428887108e25143c68a171b2a1a844ff868b0d1a3c9439784710902280c7e184df1a3150663818a1f0bf608b407e941aa82f1c0c50f85fb045a505c3c09419142e1e3449c8c8727d2507623884870b0a27faa0bc22d282d506e4ff848727d1505e1b683e9282d50662fd87032832287aa0bc5fb0e06287ca0b8a1728331a846ea868aa82f17ec3818a1f0f1a) (q (ReplayFast.packedGroup 6 0x3e02c800e8027016400946ff80b21bfa770c0591dc13d1e02c8f4696ab01645aa4b5780b22d5a024c05900912d3602c8b4c80d701640354b0b80b22c2aa77c54315b953b62a3854915cd53ae1048b5f056a0cfaa74c4850d1d539e5548fc115a9539602c8061001e004c008803f0d1d538e02c85d30ba201aaa70c0e929bf061c2b754dd86362b72a65c0e92995536e162822aa9b30b1c1ae513b80b2004c89d4eb380b218143038eb2a9af13fc2808572a9ab016411092350cce13fc9d354d387ee2b3aa68c58d1f59533e3bf836ea99b0fdc1b653ab80b24eaaa65d25d06b6532616294c7831a0f92a62c2c9058e0d7aa61c4c3298325d474854bf8c32466c8b054bd80b21a8425b84b30b560122a5dc58f0b2e1684087513f80b2004c89f54b984420d6aa5bc527296b173c5cb85c729670604a1a54b18b2252be059810ea95b102c1d682ed0fa53d2e0dc8f4aa95708dc31282070ca223e44818afb10be21ec1b5825508320cfaa54c7850d1a3e34a53c2f1049146d618191b3146e0de421183b725aa28644f089a30c4a08dc8da8a7906564e3c1ab8a8b03f2095442c885718462d8457d8b5f0ca219ec1b586dd0dbe10bc83a8808a36b189467a842325aa3f5c1dd8883124e2cd433d86790a2e1c3481e91b515c552966c18e1aa94717442e654a18daa1b3c176829aa3530c048d4549f80b20044007801311e9525e36794970da552761f58e26a937208c416549980b21c7c7db86d30f9a525e31f949585d60a6aa49c18b06b1524602c846b223a198c33389d70a020b1c03551758f0a06dc8ba548f8a46111c26e548d8032135c14e41418d461a2a058c8070fc2031c0a080b096ef1a945bb548b86660cc449754898e761f4aa1ac1af2869521e0dc947aa90b1a4c345548382ee201aa40c6970d1551fe0ae83b2a8fb120c2c7547b83621722429c853109551e611b823b041551de1e8830108454b1667188091022213c4ad92c490c3218467152f78b7616cc0cf92f6a8eb1cac3e55473821a01f2a38c1b5017d51be2f4854312be25744b188cb19162fa44798d431a6a15fc3d487ad2672115c0bb84770dce4582a36c05904e60122a35c37b1ea551a6200832106e5519e083807ca8cb051c52954638f52518664e8c8ea8bf484c530545d8c0e4182a2dc0ad029551668e0861aa8af150c2a28a570c022962a2ac1c32079514e121827ca8a33a4464e8fa2a89f2fa47484513974e22843de87b90b660b7c2898cd8a89b0c84529544b89e6137aa24c5df0c31511e31286db288b150ca21d27b0f51510653a8a6f147a3424538543f94de081c51e536794a60efc9b3543d836a103aa1dc5cf0b8e06040b3543980ca176aa1bca750db629baa1ac0b902cd484602c87cf24221f2aa19ca2313e6294a004c059001e0022a18d42d150550be312864ca85b29748a78a2ea85707e411682f704f150969f685cf0b8e060427c85daa7db146c2778540a7830f8c2e785c7030213f42ed53b382161642464c1cb11922c1a692c0cf1a494ebe0c483e6a70f150c6b4878308ee11d44438e26a6ef270c6199188a6eb182439a87caa6970bcc39e5331863203f406781cb1646341c08e5273949e3c7451b4b1996322c8a92bc0590022004c0078936a47f12e425d84f708dd48ce8718a36a44b0b9413f5211836a2d32906c7351529482e9828a20a40f2a4454b923f14814816023827ea37f0bc403051bda60a28a2030c05900c1439e9198a46a1534c14517508186424dd2801c77d200540ee128903a83c30cdc0f044c98c7a132269dc3191a75175e02c817d00d517562ea80670bad41d63bf9376a0771ed40a3500580464cc257fc02315fd3fe601b925683c31ed40f04fbb806a41d2264c4c927653ed618d921093cf11144f34f838f0a3e0a711c9932101359e37c8e229a9710dc7fc4d0b887a401267fc52d1f6932e6394938698cb024c9024c59806e481a61cc63b1f7530c631f93ae970b10c49124b2b8c6640ea50dc2e921cd285e0f3934a942702e49064a0b8c6e482a503c44f096527fe25c851d097927ee02c8011001e004c49549ef997201ea2fdc0590e722d5403b868c86d31cbc368407b80b2003c00980111ed501e606e80be80ef016461c4061802242a202dca8b15aa071c54d405980b6281c2fd80590d5a1ac43548697142e27bc5098a0b06061e344a087f506d208dc12a81f90cd2113c23584ab00f601e403b806120c2285c4fd878f12760dfc63293ed1acd27de08e89eb9076234202cca1b00f601e403b806120c2016c50385fb00b20f3c36c866503f21fc662c8db08e8711ac2b9409588023f5a030ca1b00b6281c2fd80590db20184331845f1a15018604a8a170f1e25143fc805b140e1ac435489ef1426022c4fb832b00c1026e0e580fd1862047204ac05b140e1fc45c286ad13f602544ff85430136347c4f58a1b0e86352c8de409b93fe0de44f581cb00b6281c5c289fb0d5a1fc450d91bd176a23b467f409580b6281c356809b012a167c25e845f165546f602d8a070bf6016436c8e5fa782350a6b8c01504363b3a67fc7430c3533862f1861a98770f3c6d84a1f86621e1a4d5cc9120c125b60e18cfe929b30ec99c48e5976a350a3a1c07900ee01ec2ee85df1cbe280a1b4c6d900b2286a078d0e51a5102664a891bd12a9025e0fc866680b3) (ReplayFast.packedGroup 6 0x7dab1ac40b081a0042b18d03b2a420fa422783e31862171c0dc8011081658c4b1a86b30bba58e6aed8ac9155e1ef44af88fd0c9a58de7c38ac6ac6b06e4008840b1862571ab18c5dd0d42570a8c3d213158540ee00c80152076195c23783e300ce461c2e3503baa4212bc255844f2c62198434b86b10d5a1aa481d8ea92aa600440dc955328f60042b19c1470f1e29dab14c7bd0f76577c38495e2ab5f44d45104bc994ee29a45e48a24aaa70bcc17586d0a0770fa4b1485c70bba06e4aa9801100ee1b3c17581f7062e0cb42e6813f02f656bcb1987bd12be305c3c78a4d207629dab19ca51158244d456955af83720fa4300837f277e2b1c9b395af2b5a58344458c76ac63006423783e300ce58a2b17c78d15a558b619091daac5358a4b15c1b90362172ab14c01502ce1732b13d621028e29ec5378a71242629d2b12c21700d5588e0be8166ac43051c53c561f895615bab0ec31b18ed36d66da8690aa435484b0dc087010a103ab0cca4714e2462452e561794e229748bc8a2eac2b29d453090e31465584e19695af2c1a2a142a18a99225e295ab08ca870a862a5aad7d5af1509583e2a18a94ac1b29ac2a18a68ac1712acb04c4970b1d581e30285caab8b1774ae15521aa421accae2560595921ef44af88fd2c072abcafdd5db0ca2297cafcc20714915716ae2952107d257e4afd85dd0a4a30c4ae155fbaa425714afc85c709b2149c28d84ab07d215bc3eb877705ee2b14afd9601958a57fe3c795fd982e2b1c97e8a5eabf703a43c989450ff246cc51855f9a4ea0574042860515ea132c29184ab095e1adc2c7806b039a15bc6d393bf22de085c9d655c5aa421acca9086a92b8957de5698bd7151957d63c58abcabe70f3c76555c587c630c42e385dd0c0a5712af8c207173957be18795ed8fae1ddaaecc6af2bad542e1bb950aa3bb576c7c38ac3159257648ee55eb86ee0d5aa55cab5157e293c5328319295557a656a85e91535579eaf192132bcb17a454855e38bd22a4aaf0ca51156e2b046848a66abbf2b3c2f48a96abbb0c4c16555db9d5a2abaaecc95f2b5723f4ad555d7849a07da927d24f153957560fb86b104995486a9095ceaba717a454a55d18bd22a62ae7c0872b9b021420a55cb927257265d391dd1591571e2ee95c587d2570e56487bd12be305cadf55c18c761e1aadfc78b158956f69828a2cab77350c54a55b9974e56de3de8ac8ab5f2f5c5625521ab5e1ab430295af0662005493a83a7073605742e387870996149c0f587cb0d725482adac3e30b8d56cea8687f9120556c618c9134ab5f1f6c30285c70a4e1f2aad6c87f12761e2c51a940d153156ae3268aaea6834d043848a0b125556a6573836aa5874b0c48d55a780d6134c7db55a586561b443788f4728ff4eaca3f55a3835e02e408a55a18ba63ad212cc20704b12e365c68e1aab3f0ff41ff8ae2aaab0044aaa559d8db634ca6adc8d510fe356aacdd2751d521732accd52906b9565e2b980c1167556563bb877105c20adc355830eab27350c2ac8545151d56465e38af0ab1f1aaca6a558d8f0e0cb4197803eab171e141ad555d8c5e090caae55898c5e1a2434886990491561e31b872f187d56162ce93bcab0703a44cc5455a8aa10a2ac0c1090b2d55fe31786990d15409e0a19026aa67121ca99557d87c612daabdcdcd1712182c3048008a71b1a749c65579821202faa80c62f2a011bb602b89150dd955de3178697292155d61e2941f2ae747941c755718b325242ab7c83d029555b622f863320d951f62cc947caad715c44eb80eca9d31ce4a7449918e4a2642ab4c4db0d9d559e246803eaacb004c4985563879e1092aabd5532aad55868df868caabf113c04b555d8d321a32aadc2e50eed556625f85b2aaaf06e429682f32aab003c0098932aaa714b40dc82f300215546a9a8690aa9f1ccc3988008aa9b2144107554b8ef21dc4161830eaa93213c404554789b652829d8d3b112ad5516246848f001e00faaa1c013001e00444a35541a9ca01ec3408596aa7f0ef481e553d8ffa0112a9dc7db0f9d307e60f950caa730efc02f908eaa6f09fc13e82bf062154d631d8639007554ce352868eaa631ce439d8008aa5f113c90f552d8e460c2c3ba552b83de07a413d5529865e0cb449955278a864bc2a92c0e506b1548e2f48bc70f5a1e3c49c8943174e23cc6d4cda9188d5486043808500d605a426c951f06261bf4165551f8ede1d9c165551d9d6a4e4c0c484ff00d5214e2e485c702ba134c035423f879e0f7c211833f06ce094c11f88530419546e440881f0c56389aa8cc42318660cfaa8bc59b0b1d234e54c8a35154e29dc1f585df11a554562d286b31d31544e67a903caa230854333550f8dea1a54820868b291e07b436b550d860646caa85c21306ad542614a8010aa0f339c52b55058e761f32a81c3ad076610340b455018d2e27baa7fd3e9152d53f61ab8da706b933663dd8c0d19b11fce15a87f2829f0ac40a754fb864608bc95c54f9851a0eb2a7bc7cd0f9e0bb4296800ea9eb0e9ca4a54f38e421c8c00754f1a9e218f431f8910a9e31b3c36a82ed0e4244fa9c8c0dd1be9016602c9390a73701649cd53a780b24e9a9d6c05927594e5e02c9396a75301649d4526180b249825fcc05917f13ee602c8fb89f9b01647e64fb780b23eda008c0590021)))) (q (q (ReplayFast.packedGroup 6 0x2047b886a70d2a5a7e3a0969ead4f59e43e486d12d4b0e8c3c356798b920e9463f534daaa24d0c32b955319fe40ec1f496792d4a06e4b4b86ad08be4d32b52d6792aa24d0c32b95530cc233fc81d83e91bf22c9ca3d8081126641e434b86a9227627ec5d6801aacf34d0c32b8cff2aa259e43e4969f8da25a6e1d18c7eacf333fc20695512686195caa9866120760fa42278df9164e171c49f8081007a00ec01f84d3268e2e5c83c86b113f6251c89d89110a8644d46578317063203048309345a7560d729a1d3432d36521c67f96a52d3e5a5c81d83e908ba246c0408933126e4d1435986a10036484c4fd5345926602042ee9678a6875a6ca438cff2d4a5a7cb4b95512076113c3e387c90c0a2b6c24b8077094e4d1c25589fb123618941f49257268624d435986b90036244436d8d090c9a418448193bd0ff24d129a1d25712360fa49a1569fad4a5a6ca438cff2aa240ec043840b2d3e12ac24b93910ade52bc5b78614abc3578456756a5ad36521c67f955120760fa42278df9164e214c2e4807f12360204148839b0956129c92b96a712665aa436886230c6e27ec909801b0d6644ec9a18b9b2d495aa6499807f01020fa438396a3175644eab53d03b2aa233fc5938df900fe0204a4385c90736495c01f803b095616541d288530522019401e80390b8e0fa4227934713f618943c386c70f965a944818b250ff225043c78935192e1ae43cb8f81122207349df9344ad4b47d432886db03f2547c00d569b99fe554481d83e907c658ac6d985c72d3e5a843e4852d00261774040969b2d471acc3508740ad431b4c1d385ccad3f0bcc56d807e9ee3003c9a64cff99fe11ac7b84cffaaa23dc432b95532076113cb4f8cff0d5a06e400780130bba0fa4b49969aad3f55447b886572aa640ec2278df90956125c356947b1eca00ec2ca969e9ecb3d94007569f927e24d49f98946acdb37e449f80812a86150c3308657089e41e4b365679975244ea7b8d4871ee2103a9a1c013001e2e743c5893b128a308c3fc864d0db6006c3bb86b705ee24441039061277a4d0ab2ad6550b913dc681d95511ee2113c17995532c0e2b6c31184d300fe12ac24b856f01662dbcb3c569d95662b4cb18cad12c622af2b3cc0e327220b9417583e92cf207e411486b92d3a2acc5318651184656b2b4ecb9d2ccf1e2c5378b8f15693dc61f1962b2c0e3dc42e38cff0a5a4f5403494969ee30f8c7b885ccac0f0bcc7ea9496aaa340ecaa896072cce1194b3bd59b02ca24c29a6c9330bba4d32b33d5510d5a40ecaa886612c0e59dcb33569b926a2ea4499534da69a1ef2b4ccb272cd759942e35667acce59ac20a5677810e0bac1728ea91b66173403f839b02ba118cb3b5697801e14946d956959b6624c2b33d66b089e102cb3386052d2718047598013001e5a46aa1968fa7e624fab33c40b2cd62c9cb32966692df25bc11f568d9d6a166c0598592ad172ae43848ac29b5b0cbc6d6568995921ef44ae8be90f5a2b1ab43c31b2ae95a162cb858f0b46284ab41c73f00f559d6b3a8a78ad0329c43848a74acff29dc56981e114c559f618c8a5ea6cb4d945205607ac0e1042b3dca7714c60c6c1c7567981c603841f09677859601aab3ac1e114c948ce9198a64ace7206c4b95671877e0e3c447895710b9581eb0395510cae59ac3028ea920761e1c2e680bd081e117c03f566fac1a29ac6a78a24acdb2f5c49a566b810a3aa4b1551678636459ab34c14714f5581e2e485c703623aa4043840eaaa3554481d959b02ca59941d294872cd2581c20a56698816599e57a9564accb3aa42218080acc750fc529566181c601fab2fca6f156e28b4b20d6411f4559767c392c114bd596e766963cacaf0dd41ac5551aaa2566c0d89655ab96587aadac76f0d6e08a41f082caaaa3554481d83e92caa595cada85dd2c914bee35192faacaf40ecaa886b32cad59661d28786acaf59541f183e92b8a171ab2ac3e32c562bd4b265551aaa20f8c81d85cd02ca0e94b03c07f088a1e1aaa8d03b2aa20f8cb15841707c62bd47b896072c993dc6009800f1ee211bab26c0132c73003c498555187c640ec2e685c70bba0fa4227964d2caa55443509638aaa3020c25582ef05e6021c24b83e92aa21852ae5c0b52c4555462ee9551158a2ea42ee8acf2b961e2aaa8c59301725542b2ac5dd07d21804b2886a1158e576c2278f871b46594c222807eaca71e1c18b91db131e28144e68aad15224e1c54051db8c9a476c592960d12a63a42b28cac52c9f1e2cb22893aac9b0b9417984a70eee1f1c208564995921ef44ae964597d22b1cb1fcf870f5158f67c387aaac63484c5655603958a1e3449d8c232c05581653c8a651386293aa90c06700d20f9281dd521290e0044b1896052c7e40eab02c6350cc258f281dd6312a4240eca4380110816566c1cd8ea90b8e17740ae833105ca0bac1f4844f2c8a5704b2495db2c0a1ad45638f8715921ef44af895d11fa2fa432687ab2c970f3c52d564988ce01ac10b82caac8f1e5c7c55645ac62548475485c7290e004420595c6ab7356e449c5631aa42521cb188010ac871f643d05641a0a6130ab18d6312c7f18fcaa95631810640ec00a959b2c46587a81dd521207658c431a86612c6a58f400881630372172c75482990da21a5c3548740ac7b0cc4177963b8526) (ReplayFast.packedGroup 6 0x3d64007800924ae04d4b8289349eb3181439a8f58ae0b1e1431183810f1e09dc49d935518460ecc0b2891b1b9e3e0233fc7850c461aec58b867f127a5c1c75956ff8d3a1adcb7f82911ec21c7c36984d92df3003c83089fb227e56c449a56cb881a102c1f497052df21a94b8482911ec21b4439a800f0012418492b8935079e04d4b655709abb6593ab83d637281f1e3449d940f155d5be620583132df15c1634e86b72dfe0a44b81c71f0da15bfeb7f8ac4ae0303f473d56ff8f1624ec61195fb155a2914ad88a5aad3f18042c7534586564d12a18ccff082e331432b86610d2e1aa4a18969eadfb0a3449856c5aaa60a4436886d509b21d02b4fccc52d8a5804aa996a72d3e136436a83a70b9d5a7eaa9969eadf706d400456f9872e1e1ab7bc93b2deb2fa4b6dcc9114bd5b1627e832b2dae176aa18ccff198a1aa43588697095e195c255841709fa113cb7994312dda5b6c1bf840d08160fa42ed815d030e173c9df84d92c6a003c89d9543127e150cb62439787460e5c1655431881a13f41f4844f1bfe0dfc2ed9431030e4efab79c6012c1550c65638ac50f165b1449d8781176a50c489a8a48ad4f16fc367852d0e81105e20b8410ab7334a45354417ab72105c32b8cff2dda1ab4b5356f198365432b77d36714c95bb62df87c90d9d5bae53b8e0d14c55a9e67f95b92ca6105c23596a6add30cd472d8bf3001d5b9e32b8699162e1cbc24b92290d215b2e7b79370ad4f582cadc84170cae12ac25786970d621aa4b6d955307d2113c1bf840f287a06ac09d96ad11325a9c5348a3f150e462452a56a7ad5a2264b0a96a70f1e29dcb658a4cadb70fa43c38f9d062e0cbc4958935226a2442b29c01709b6594aadcc41708be56e2b53c93b12722ed457d8d4326c956e6adc846b082d56e6b5384170cc2195c83c86b12db617741f496e72b7258cab73c787065a0cbc49856e59516150c54d56e38bb65b5cb6fc32d065e3ebab6dc1b9089e1e1c3008ac52d9a1e2c49d8bb517d25b7cb6d96e19516350c54d56df8c0a0cb419796dd80fe5a4a951ca7714c60f1495155c59196305cae256db9c1a297a951ca8914ee28d453180cf06364a8ab6cca8b27e62a6ab6bc18b031a0d72b6ac78b12762fa456396d394be383453956d194d603f451256cf85e61f2ab53ccff082e195cb53866129c6174cb58840f010e0bac1728ea90596173c1f08e3502cd5a9e20b86610cae33fc25584970d2e1ac4b5356cd94d258345eb56cba312298ab64c1f700fd5b1e5348a8d03c22952b62cbd7150e28fc60f8a26ad4f41e42c784fd07d2113c2ed8ac5031606040c68ac70f1624ec49c8bb517d22bec3d696a706ba0cb419796650b9d5a9e9b28d4314be0f145345613ac2607da9a1c52d0025105e9a18cff082e16fcb0396a6ad7f598c5ce56a78372103a20bc417082159e65598abd0c4a5a9aad7c5e91b8d479649a891b2b5a24da7b0c28f002218fc7b0441799fe4d0cb3c845d0ad212bc25584172b5e4792ad6cdeb00354796ad686b90d42479417987c5081e50f43d081ab036204d41be85cf1f3a1b1c71a807ca3cb538c2e983e9216e1f2c3cb96bf036a06c403e80bf13a61e1418b86d105064794b61ca7914ca5b061dc96baa3cb4d9ca2083c51c1a47941c656bf839a103c09e95532c0e01fc08987850b8602faad6c3e90fb61f2c179840f287a06ac0d881350b9e1b1cad696bd9c6a5ace7ce807cab5b56b453c8ad114ca28dc1dc8f6eab5b56b45128a7714a60f3c7b755ad877e1eb4b598be92b5a298ab5cc0bf00f95ade312921eab5f33fc9a184a7095e12ac20b84fd089e1c7c56d846f0ad2538c85b871f16961a7435b83e92d72103ca1e81ab036204d41c1807d017e274c18b91652d5a22644a896172d6e1e34ad7893915f62c8c9b256b98d6e1a7438f83e905d60b94aa987770c461e1431f95b52d5a2544b5c916594f22afc5689165149d5ae63d683b706ba07e4b5a8651164a25043c696b790ba29dab5ac85d14dd5ab64408c170f1a29dc52691b11579105e24b84170c025ab220bd34319fe582c0dc85bf2c0e105ab56c4ab0b1d556e179955aa687104467f934329c6158c2b485d3089e5ab40dc87c70f921804302849700ee129cb5a96b72d72004c00792570022246c359921f00355ae63d096b505d60b943bb81cd08ba113c25786b90d425ae432081eb05960edcb2296bb94f22afc5669015149d5916b1b87a92c8a254444b88fd0c9a29bc558808b14895ae63c396bb1c6a02ecb5c56bb80fe045419696b9826a0df2b5bc6050f921f1c0dc96b72c73004c0089638ad6f0b943bb964ead6b188c34895daad5b5ac4b56840eac9f593cb5356b38f1624ec5f487ad1ede28dab58c08503625abe75485cead5b33fc9a185d3010e020c1798ea90b9e059c3e58da30d421a743ed56a795662b4490f8acaab8b1e2c5448d4315314d0e67f84fd27aa3314253849707c60fa422793432d4e5714b55c6b30d4258b2b54cecd0f595a9e67f9679998a0f8c00b9653a076173ab16cac72c6e5546aed9550ab572a2c54d93f315a155463d4934dab5625429a1c01720760fa42e785dd03721f1c3e486010c0a01dc009869105ca576c3bb96372ca629e455a8a8b1536150cb16503b830206c40b34cff87d240ecaa88cff2686195caa9934d08ca521cb5396792d2e)) (q (ReplayFast.packedGroup 6 0xf8c2e394310e765c8e3ed87ccae371004b56895eae1b0f141c956cb8b2602cc7d756bf880244d2806c63f2a121b4267fccff201a113cb8684fd198a15a4a7186b7094e1a74b8d96bf0e0e5c8c36396bd2d955c8eb90807d02c2173c2ee81b72e520cbc05f57218c7e0a3c36a56bfae361f5cb8b8777056e0afc16086d10f0a5ae41ae80f3028e5afc53b571b8fae5c6c39194f30e42004449b88f51c8224d2b8dd0b70eee0adc15f830905821b44369878509b20d74b92570d8d6e5c32951d17309a6020cb8b85c9036e02fc95195eeae2f055c0b092a300d55c3667f900d095e12acb8697170e0e45cc1f186c70ade369cb8d85dd2d7a5ca2b8dc5c902fa02d4a1a81a702765af40765717ae1a403434e84a7095633fcb8b84672e4e15bab8bc08308de01a4af7570da01a1a74b8687070e4653cc3908011227e27ec89d891b2e1f08dc5c6570da01a1a7467f8f61092e12ac1cb970d08ce15bcb2a971f0bba1364b9097230c7e1b34b8b9713049601ac18482f4ae1b3d84227846f07c6019c2e385cd0d9e3e942ee813f1cb650d4311863f013a164cb8d970f289a323c4af895d103e5c34b065729828e29dc6128a7aae4f113cada85dd2e425b2e0a38a7714de598cb658a70967b2cf45c957238da25c84a84972305165c96b899256ae4701ac14d80e100fd5c8607580e300d642dc49988f51fba24d2b8fc5c72d56173267fd00d19fe125c2538f590d3a1c7c66294e3216e1adc2b48f612e3a181c3fd85bf0f0a1b4c7ea82b905760d74b89571d872e2622b89c00f227e527c89d9061213f246c1df909ead7f51343c7893b1272308c57d8d1514de598c5c98a70ab6b1724b2a85d7016a4a8e85b807c99ff12ac35b8397201a1a7438f87cd19fe1e1418b8f990da20f8c0f9856f016e5c5267fc397201a2624303871f0f9a1adc34e84ab1ec2125cb4f84af0f0e188c31f971724d25c741bf93bf19fe119c2b7806b2b9656d436685cc99ff113c1f186d30b9a0a0c09f92a30f1e24ec445944d19fe5c4cb5f571dae3615bc9de80e3125a23d449a8ecb83960efc1f58ecaae3711bc1f180692a4217341139719ab960d72b8bc06708de15bc07580e1289a5c56495891111ea24d41f59134ae270fac1ca544d86325132b88ca952c62311ab87ca1d134e279455b8a7b15a62b045288a8d064208dc3c8893b128224e461188db166a2bec32885471bce386c1b581fd0fc2145cacf56ab8366572a806d6ab201a17745648fa9958a1e2c49c8ba71f51570eb1895c2835304f44e981a902715c3644583bf1db95aae806869d0d6e582c5648ac50f1e24e45d38afb14e610046239364ad130fc453c563187e229caaddc38306b156ce1038a64a01b1adc1cb900ca8631814958c6072c71432e0078166a01b1a744c486070c0a1dbc7b0844f2d521e1c4a888fd182e432cafd900ca19738d419692b09ec329e41f591649a5b171cb2a80851d511dbe32081f5002207c439687cd0ede0bd267fca6f1566296c18d83bf0f16432c1c944179d9a2fb21cbccff09fa105c6968443088a4d0cb5883970cc23d84a18841507d25c141db839b0b9e1774b44543187d201ac0ae818b0b9e4d1456485dd0f7a25745f496db158d41e6add8a84872f105c6969343072e113cb554f61ac6250c2696c39720f234b467f84fd072e1acc20b83e9089e125c23785d30ad2538c25784a70d721a841488f612d8a1e1431f95b30b7e170ca8b83b3076e4eaca5595e11b9258a2ad9c6d305e65a8c2968c7101013d861f4840b081a3d640e68f6113f6003c0049257227e006c48d93590db6189432695b326e134b61cb8d2d20f3195c3309078ae1700444985707866224c2696ccff09fa0e5c3598417089e11bc2b494e30d721a846969550a69b576c9a64d2d86564d1410b8d2caaa358dcaa894aaab8f0cacb834397872e117cae3570585d60b9416555c7882e0e5c9a1845d2b8d4d0e22284430daa554c56d83a70b9e06e49a15659950a2a549f98ac4ab8f105c1cb96b12782571cb18c40b0c0a004aa18d6590b9d19fe14886d4872f50c42358cff286219fc1cb86b70956105c22784970d4a538cb1696c50c465c141f4970b2c5e1e34b18570b927624e46118ba72c52373e55b8acf1b9e2b52b82d4e32e0a0bcc7ea85bf0b1d58c6b188ab2872f50c42358396ad6306e4b5856ff8f0e5abe19983311f5d0e5e20b94310cfe12ac1cb83e9092e1aecb5796ff0c6e4ca420a878706660cc403e56ff9592574cb2456af87d23734b8285dd265259221cbccff2862105cb7f86610cae19fca7187d72e161054042816303720e5cb57570b894e556ab7fccff09fa1a74253867f2862538c2b48417089e1f5caad96ff082a06d40b181b92d625ae43c383972e0f0cc411456b98f0a18fcb5c439785221e1c3688761072d5c1620a81b503721652b7fd4e306564eac9a281f90572085c1d98165123624d449596cb8c4a2e7233fd43108d619faaf9ca9b14ca503451b467f99fe50c420b85d3081a073420594e30ad212ac27e83e9089e125c25784a72d3e5b2c16282b92dfe5c1433f86a5042209c4b84813d1eb24dc4007906124ae072caf989348cff19fc50f8228ae0b0ae4162832b043a5c12b7fc6b72dfe0cacb82c35907660e0cad19358ad97103420583e9268a5b2cb7f867f0d4a5c241488f61049e) (q (ReplayFast.packedGroup 6 0x3a86bc78ab5157e293c54d8a650c4a081c2a18ea0af1f5df44a888cb1a862a4454996b7152d5e1ea9080672f0e01a4bc78786af2728fc52a97918db64b925d8ca4f14ca18941038bb113855e3eb8f835d03d64cfabc6c6ad060d5e2e543923b147d5e261ae835706f203babc3c5cd22e6396a472c8e510fd5e1654187d1aefe28fa183c3070d2e0c1c35487d0af0721744a8978191025dfab79c93b2dc72fa4bbe47d1ade61f4455e8ad315961c2456896d994ee37de669885c8fa35bcc3e8830709561984227849708d61ac4b6c96e32c4237dc2ee81472cd229c46e08a749bef1654079944d0f1e24ec49c8be9174e2becb9b9781147a37dc53857819c1a299c8468a5cadc712ac27e96e2adb35b64b66ce412d995bce3e8830708d65bcabbfc2371d915d3e197974eaefb1eb4bbdc3bf079e294ababd6a9158d5bce27e8661089e176cb79975715a22a2454c8d4311962544b7596d7065a0cbc49a5757ad9a1e2cb6c893b176a2fa470697572dae0cb4197968f128d5dc642e8a749ebf0fdc58647d18fa20c1c7af97710d261aac5628ac92ef35de455c571baef229c4b8d92c2aef329ccb408a48aeef1fe45398ac7098628c2bbacbed158d5dc67af87d12ee20c1abb9cad314f6390456a5771958a1a5cb188ac8aedf5a2c612576794ea07845305765817200eaafbd0df2bed5d4e1f88a70ac635a2c3c58939174e58c2b94d5d115a55c565d397111591437e86f8a8cad7f50c43dc5595ab2a1b42adccaf32b713d7e18386a9060e1a5c7af49a989b226a2b40c3212d7d59567ce807e9ebf0c1c23586b10fa2113c7b097472eca595426c8f5eacab1f441838469089e11ac3588f612e8e5d94b2a97150cc2195cb0585dd2ea659a40a396812e515d4ebb3835706ba0e0c07280db00d65d4c14596c8aedb5424b6449a189b22682bb5c5e914d55c5618386972e2926ee18189baaed3390453d5767865a0cbcb5e807f2ea55c561f083070cae1ac43c38317065a5c52b2ac0852caa180c2e45715865e5c52b64c6d1237e5b243a057658f1624ec5da924f0f2624e45d3962907e229e4a918a6aaec717242e686051d515d865498d4f145d5d7e7e48a94aebb289c8318a3e872735b452342d787260b5c1c7575b82ae01aab8ece0d14d51f463e88607072e5c74a9d57599a8629aababca571a862952b8ec6072e395d56b9a806aaea744ecba8d49f1c82495a5c5cb8b12f51f46183846b0fa15d3e18b837f065a5c52ba6ca6b2e970fac9b25749877e405400d5693a27600445eb893eac2701940ad807f05351f4618396130d521f6c57b8397089e1f343e8873700225a4aba3ca77149a2af491d8acaacdb390453447d195ee5bcc1cb87d10e6e003c008966cac270c1cb7986610cae0e5c22797472e5a181475485cd017a5b740f781f32c255b7630296dcae8f0c1cba1c6570f0d584eb098ac697932f245295549aa92082ab98c303148930e603d8c391ed55cae11e963382023fe2a7bc54327bd02ce059803aa21b0e0c4e74eff95025cac5454cff8d9e0bb436a430799fe113cb1986a51dfe1774183969d0f1624ec49c910d18462e9c6e79431a5861c247d18a74a5873e8c538510d927624e46118ba70f72373a7b7c00f1edd373e55b910d1b9d3dbe92b89fb00224b0caaa4307a86258cc3528cff092e3bfc30384a71eb20e5c22794f72cf23dbc3c2830729c65cd48facb9b1d010c1e2278cff286258cc35284ab1dfe125c2538f59072e53dcb3c84670c0e15bcb9883069edf33fca1896330d4a0e5c2558eff092e129c7ac94f708ce181c7b791f529c616fcba09739ae72495aba0c7371fa947d667f94312c661a942558497094e3d6477f8607072e53dc2338f6f089e15bc183c0c12e8201ac5e28397089e308c6138e810e6e0c1c145973505ea098c165944d076e5d0cba291f506822992ba2c34114b547d636d91f4ae870d045304e81801e3a02ba0c0e10f1624ec6118e810e6e403403f4f6f889e5cc42b48f6f29c55cc62b780e301d601ac3c5893b18463a0439b90b700fd3a0692b89fb0022246c740801aa9ef181c662846f07c6019c2e68fa521961cdc36987db29ed56d654d8a8b14ca2fdc51b4eff99fe50c4b1986a52e625a749e08467092e12acada856929c6163c77f8f6f065a0cbc8f24effad3a5ce45668a9b157e2b543848efeae7f08440fb573d839a4d62b2ac0830e825c5aadac5c709b215bcb2a95b52e77020c3a057398f1624ec5f497389edf08741ae835b076e0dd43c7893b17d21eb453c8a3707d63dbab9cd7371ef237ac537573794ea383453057358e6e0a2c36857338db6507ab98ccff072e54eab19d43119fe0e5c22786bb092e58ccb55d7311e0558ce35d86372c665aac71a91e4ae6318dc7ad92890c0e1f0c9a386d105d201eab19d6332c42051c49d943714de598c6118654ae5f2b7ca0f572d8fa65c9c2e3565d889e5962a18ccff2cba50c2b18d6310f7509c61ac827106b95cae54392131505597622786a52e1150c6255849728622b24b2e858f0bba570ab2ed65d15915aae19695c09a5b34b4acd96ab0add5c9e2938ea8ae4b0aec1ae565daba6570aa18ccff09561aec1cb844f2e4a5c9c2e98ac52c9e188c3c397230e761ce4a188ea90b9e396c05e807d065a29ccb2e8ac6ae4f34b4acd856f0c0e572ab92c6bb198a) (ReplayFast.packedGroup 6 0x426c6b284a71c414a8e61885c51e0938861db8e211cd236cc49a892f2d062442734c7850b8a39a2710c44f1f7a13c47108fbd0b8a17749a083b505220a5c365806b03122cf4951969687c7593c18383971df61adc1f14efb86623bea1f1c6610016593c1838d65072e113c1f186230f0a0eb41d78f4b0d9a0594a788935125e57c448d43e3a136198424b84ab0016593c1838d65072e113c1f18e218ec22cf21f1c5dd1c4217141f183af0ade0cccb658f9aa7f73ef42e28f05135217741ce83b505220a5c03581891b825a4cb4b4dc1926a24ac00d8dc112650e76199839d00fe4feab64c5dd2dfa1714be383ae8cc31aa43304e219b661b3c49a8e2112654d06199839d126a24cc71086d09f7b17341d086d48cc3198432b800b2c9e426c1838397089e11ac4d48fbd2dfa17149a08f0586623c12b49c1b7017d3ef630387612dba0cc47de47618c0e0ccc0b2931f2d2d002eb27909b060e0e5c2278b270b8e172442984d902c60a4400587610d6e5a4c1d68331126a01fc8fa56938522058c5938b41058a5a4cb64863f2c895a4e0b193a123ea44ea3b0c00b1aca593c1838853052217240b185c709b2426c1cb844f0d765a4c1d68c732b8e1d841655693964e2d041628b3d0c7e3ef67e68fbd00212cf649a892f123624ac488878f040e2cf2005c6b1060e593c42982910cae1b4438386610b92058c2e384d9164e426c1cb844f00160eb4165833105ce24d4495891117fa11ac3be96928017593c18385c709b217240b188530522195c36891bf0cc22c9c1db8b412f7a002abe9c30f0eed5f4612082f4acef05741f3564fac9e426cb3b8d65089e1adcb0157cfabf62ab2be6d68b0f71593eb3b909b2bb6113cb2757cb8b8e1724278815d00d55f26562878d12722e9c56497c5ad1632a2b3bc3070cae287cb3b8306af874094b4a509b860e0e5cbe18f5b26521a7484d833105320044b73c1630769426e35297c32d565b9c18386371aca113c84d93418bba50549a0509b964e426ab55c397092e5aaab73d7c3060e5b9c1988c7eadcf5f0c18393292dce1a4cbe285dd18fe5f1e1999341926a006c499934118495f16be18307265218dcb738b2710a600fc49a803b12660a443c786d112721c1c5d385971a52251abe1c3072b360594bdf8930af8314a42968690af7f18ec50f563b8c7658ec1238010af7b0a340fb57bb86624792bd9d68b1b895dd67de873cabf32b1452f8aaf2bf24d22ad9d5b3149d5a0e48d82072691426e49a892f123624dc00d89110f161b6c84d893aa3cb01fc040807d2d0527de07e89f69adb2b0c6b68a489e0b0a641da4d65860e0e5c1958d6523ca13f42b494e327563c149a251e589564792b5bc46d2689240e41d8902a3cb35942b780e301d60c1c1cb91e4ac4f3ebc7cd55e7959235e456251e58656119c9d5806b2c4e0eb26b2c307072e359427e8cc52756302c0b296b69acb12ac18383972bce36cc22797b308de125c03391e50d661a84bba96452d3e3592bbacc312eea0edcaed9637155e193459289532c7a2b1abbac32b075a079cbc44d65927e24ac48d801b126e251c31286db1aca350a8f2d7b3060e0e5caf38db32eea1a748f2832b2b815dd6bd9846f09c20c1c1cb95e71b660cac22797bb0d6e5ef461897bf0b8e45cc2ff801105260eb41db977515895efe2278db308de1384bde8c312cb15ef649a893f122224ac03f891b005e238449b808100fa18943c5969312762e742a38549176a2fa4802856102ee1eb2bddd7b3060e0e5caf38db3089e5ee46189650af7324d403f808100fa47d2bdbd41316115ece35697b2af6b372469457b3860e0cac63f844f0cae5bfcb2c563bac760042b85c1632e155ec638f95a6af5730c404096fd8d9e33fc3a056b78cc20cac23493ab268a0eb460585d72c4f0a44b7e55e7865613c41f193ab0cc20eb4605934502ca175c148828d2cc90c1e18386a1060e1accb134f9f810e3e7a8eecac9158e2b0caf391dcacbf5c7c2b7564580fe020403e8f6eac4f0c1c35c8bb12f1a589c5d883070d725e34227923d2f5e597caed9644acbf1ae491e97af089e597cbd596b6af5f2afc55a8acd149e5e76384874aad6f48f4bce965fa47a323c4ae8be90fb2499cb5b86232cbe487cbb8579dabc6577cbce97ada42629babd5c5dd2c1548f691e8ad4af232944bc88a66ab932b1c561963d2b92252abd4c8811a295e9e53d8ac1159e405452857a59b1628eabccd71f2b363aa404295caaf0f2ae480a8a489ba733fc4d48dd2a47b29ec560923d159d5ade71a8f9d2f0d583eb078a8497630c1c3508bb09d431b1c3c34bb1af1a0e5c1838ea10d665e6422786b92d6e29e455a8bb1157d5ade18386b9072e3a84bc686b32f32113cb5b93d394de598c5388a75286e294c9e98c08ad6f5df44a888752f465adc5588a4b13862982bd1caad148e270c52e57998d725e6453c8ab5157e2b34bd0ca4f2efe5e7e1f58881113246d2bccc6b9089e5e64bce8abb155a291c36d8deeaf3b5adcbc18a4a99e333c442e56b7ad6e5e6e91d8a44af3329bc51e8a7114ea50dc312864d1846248c6a287070f9a29cc3cb8f9d13a623d2bcbc73700215e561f58a72af1f2becbbf5787922223d400d892b247624da750c307089e5e34662846f07c6125c25586b30d725a7cbc38ea115022a2c54196b7150d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f549a085d3089e0e741838017088611142e78167010a5bf4b16439d88de0a7c00593d5092e545c9a08397089e4774a71839d05222c129eac6ad08dd4d06359846ea58f4d1419582b9258d3e861f58a788caf1c7c56d446f88de0a7c1cb953b072e11bc14f898888df002c1cb844f08de195c22e8307073a5c226b2c2412e7d0e76a71839d0f0a18fc92181652c89195e237800b29c60e5c32b8465060e5f241cec67f0522170c26c8fa524860e741d8446f8016158c14f960908dd2cf601f803b0b2911be22e800b08de0e5c22783071aca1adc59e96029683173c7d292430666599259ed4e305222efc3c2863f2486059459e446f80160e5c32b8465060e2d042378bbfa9c61b542e18fa524860ec41999341128e17a44994b4188ca538c148846f96820cccba1429f853e002c2df85dd09fa570c23786010bfe2efc35686b90d424f54b7e8ac92d162abc55c8c8f12be360470d823714912cde59b977e9f373244b4a4bbf88de180400585c1072e158ca71845d060e490c7d283332c4d11be7cd86070c0a0e5c14f95c3001617042df84fd089e3e842ed818d2b924f5423786b90d42004c67f8aaf2bb658dc3268901164a2efc4a995512d525b82aa8c3af065655427d0c29f0d42570c7cd95c90016538c14f83970b823e845d8c45d17613e86921832b1f4a0ccc22e86b92916244400d8937123634244954f9bab860a7c00585dd09fa57247cf8f9b08de4f543508fa12d4e58fa7cdc00b29c6117400585c1072e3e6aae4c6ad053d3e6e1838fa524860ccc7cd55c38d660a7a951c7d52c753ea617682e90d213706bc78938853f3704951829f001617042ee84fd072e113c2ed818d2b86596430096ab088a11045648fa907620ba417686912bcd570e00584fd1b82176c0c692a30b8217741cb844f2bee1804ae48ac90d3a1adcae18c0b2c055726afb84a72546180414f96ab001613f46e085db031a17042ee83970d561a4caf695c92ee557b630083b105c20bb4af655f79b824a8cb2e55c58f1624ec5f496a92b6b358451b52a3853e111400585bf089e2b6c4d08cff0e0e5aac0098dc10c0e1774afb87b92b8a257a6e0c45d053f002c1cb8307053e13f42ee844f254611bcba186a90d2e0ccc1988dc100fa5b72951c5c129c63e94921833312613e96198828d07692d06b839742853f002c1cb8307095616fc22792a3053e1e1419986d5126a3ebc148894729c65a3a14fc5c1076a5d0c14894e31989002e00584430b8e58f40058443088a0f8c5a08019002e0e5c22796832d265d8c30286070c025c7c7d2934f002601940bd829f2ce212ac257845d0d721a8411383152bb658dc557864d1846248cad1824b026a0bd438395b506ba0c5c56191db2c9f351452755b5abb658dc557864d12022efcb77944d2c9e56d2b38d763027e5d0c563831714e65e54b38565b97d2596c56356ab8bfe180c00956a38a5a1cfab41c00b088658f422283e3089e5a4c300845d08be5a0cb4acdff14bd5a0e56396372d062bbab27caef12a223f4b2795bd15015a4e00584432c7a177422283e308be592656483f72c915a0e4a888cb20f158fe222844100324bec56497cd12ba2fa4563845f2c7d593e52f9099149158f63598b40ac77181430387cd0e5a004a5a0c00b08862d042e355f1a69e5c62af3d76f158933e667c8a26abb30fac53755c9ae3629dc8e88ad0a9f329541038a3e9683002c221844507c62d04300845d2cb94d3607e8d989c433884a8f4b418016110c22283e316814b1e9d583ac9c43571c1d64d21a8c22b225a0c5dd2bcd26a612497c087c745cc4d48cff00250e865308a97150e2c7c519400b80160c1c6b2844f1a4238841db83e30b8e1724b4c97cb16823aa41d095c1058a1acc04392c72c6e1ae4a55934d2c794b1e32b95d887c70c1c7108d21204a17341cf917300163594be195c107c618140088fbd2e86113c35c9550a4f35f3c6c58a449f7b1f5476043e3860e388469090250b9a0e7c1db97c32b8217741f197432b913a8654a8d3b146138866908307072e3884b4c97cb066253e2710d0252d2a0cc46a383ac9a43002c18383971c42348459385c70b92214c5a0816307420b147de8ea10fa53ef635984d9060e3ef431f963b2ed93ef635984d900fe5a8c36886572be134861cb830725460f8c71083b70016113c7de96ab0ec224ac00d89370d5a246c31286db1a4219327dec397060e4a8c93c92c71b663ef4af8c6372c894b1e1cb83072546002c2928e690d420e743c35279872e0c1c951800b0cae1a544d4839d18fd388600583071aca0e5c77d8e21164e1724429892f007601fc03e8039010200fc49b815d05220eb463983170b2e5a8c3e792790f2a1e5c9df80ed125a15bc982893e9c430f8c1cb83071df6002c6b28e212d561d84495801b125e24dc35692c6a9e30ea436a52c792361ae484dcd09122138861f18397060e3bec0058e21213636cc2e696450c6e3a2674486d4a13717141d786a106665912710c6ad001519863ea92c687c71acc005d64f21360c1c1cb844f0016198495183e31c4253c42278fbd09e24a8c9fd87612f7153c673494f09c43426c33083e3072e0c1cb27800b2546113c71094f19b665ee2710d64f213619841f18397060e002c951844f0b8a0ebc19997b887c71adc1f18397060e593c00592a30cc2) (ReplayFast.packedGroup 6 0x42766118a8512822cd4a09893915f6454c5da899713aa283484e8c0d236158c6002823108f219eaa18c4570dca19328d8c23729f60dc40d19100a13b2a144cb89d5141a1edc84e51338392188284ec78d12722e9c4a08b3512762ed46128677234e1eec28a81a522012f3e5e7878c9e9f038c2b9490b8642459c68a819b014e2b9a32fc90b0cbe5dca5e7cbcf1275278e2e7818124c1242e4858abd13c62b2c384865f14ee2b444d08af312ba2fa47a7909d04422b1431886690db23a4284ed6eb15a13d3e4858abd13c62b2c384865f14ee2bcc4af8881080246c45264cd18b4e2b62485c90b0cbe278c4d086b11e9e1e2cb188939174e427449c8ba719a250c43db870712762fa46e8832112722bec49d888b0c625b6433486d10d9e088c10d8283142e134c1ca807f00d604fc19780df226602fab40c62b0ced3d3e5388a75147a1c245fe878d0efe250449c8b35174e2bec7a753ff959a5a245d650978b2e127c2c84f4f937a27d45388a3d0e122ff411b8f5508121ee4315836f0cfa15f428a8b74979f309c5f4941f27fe2d92485c9e3179e197c7a7944d0c621e2c2008939174e1eec883909712762fa460b83c5283e1b644854f4f8cbe29c44f18e6314e92f3e32f963113c7197c4d08f4f0c621bbc4f18bcf0cd2088c10d94a109b654a43c34bcf95aa29ec37786311342299c18d83c50cd22b4c53381f9179d278e7a786ef0c62197c4d089e30cd2088c10d94a109b65a0471a8934ad0326844f18f4f0dde18c433482230cbe086c35594a109b65b34b7096811c6a2442b70ce3512555a4e0759692ad9b38d447a49e38cbe3d3c37786ab13c62b445318a7706360f1431884012d5a242e446895f071a1eec141890a93c7197c7a786ef0d5626844f15601878a0c6c1c650ad902a3166316925e966308d485649e38f1e24e45d389e3166229c24f1c63113c62bca598d44d0f1e24ec6138b8b12722bec4a08b350c6226f44fa8a3d14a608dc89a836f080e2cc44f1c70713c52cc66128679234e19f462c862b0fc2027c59883429e9f2b2432f86ab2ef22b124d0c65d073921e61e28cd48cbf268432f96cd0dea498443c815d06564eacb6b8f4f076521e64d096010db21ac443c86d90f1e24ec5f496e10f520fdc5df4879957a2b2c5698ad114c61c2456996c510f22bbab70cad515de299ab6ed68b0f755b36be496019342197c37786ab0df21bfcb009345275a5b260728382ad8b0fdc5695697a9c6172289dc40d0816003c89d568389be36caaeed697164d44ee1f4840b081a44eaad8d5dd15e944ee4fd913b227e56c4830563b8c0a51d2ae9c3af0b8226229fdd049149149f619883b505ea058c0084d3f866634fa890c3e91ee3574c60149a180161aa4b41863127f644847b896d9126658ec4d0927d2aa606e4aaa5121a242268493e9553037258f29fdc631066230c414c96cd09a61364368821900d61d040ae95531e094486b6c963b12693dc6b418e092d0618c4354912113425bf426d927d07d2554c0dc80111ee149f64d096fd09b617142df84d31e0a4fecb6451218f165a0c31886a9001624e45d391212db258ec93e89372f562afc56682990432134c384885300d61eec1f49360a4fb002c3549683224224ec5f486312db258ecbd5927d09a6136414c82190da2214c03587412aa64d82b1dc33302ca597459385cf2d8a554c26984d900d658ec007527d801649f4b6cc4db089a1b3c29596fcad9b30c414c81f709b21b441788740ad075a0c5645695993e1eeab49d4e30ae5570e19581652b862c9ab48c47f08995a3e0598570ad071aa47308ac4ace317242e3815d099e01aa730d68b1cc159760b28b2724860ebc2e794e3031a596627985daac7f538c9aec57326ba15aa575caeb01010e5e4d28397044958ee0da963aac7b003c89d563b831602fa95dc723257558b67b483b0ac13136439086ceac070f543d655f78e2a2042af6c32b002a059459380e32b8617441119344abcf490ca7155dd89aa0202ae4c4d5002550e60349438ab8f18cc31a8930ab87173c27993ab2aa3302c1d982eb053948263f28864977f2afc5278ad12b6229925a0c2c507cd129e497892b126a56c44884397858a0ec214fc6330c6a00ea005c39d0d420e5c14f800b0f9e26243ed43078026058c2e7400b853e129c005830708ba4f02005c00b092e0a7c1cb95510ac6538c2c792090886170c9218b410f0a2efa904d551073a0a7c00584a729c6173c0b295c32b8e111431b9208ab8f19fcb2855c38d3a0e72ad5d5e5191d55462539550977f0a445df44a78d2e0e761ce84a72aa30a7c9e053d5879e298a9d0c1810b9d129e253845f2f194d06b6695aaa4f35b6456944a78d5a129a84dd68b15913a269d5832b2f11129e1ce829f001613f41cb844f094e01ac0ae818d26c20ebc19883330b9e599426d84d9052e12ac7d7807d176344ec0089690894f002c1ce84fd287111be11b8a3e873b0e745d8846f053e002c27e93d5092e0e741cb87d30e0e2624a718569089e4b1c253845d0d72426c0b285c31d1258dc9a087870c820a341d683b72bb652ac3d9895111fa3604afd9278a683571c198839f075201fcaee4e8982c605949d08f591d125c8489f925713f641847c08d091235426e7d2924329160ccca55891b0036426c49551dd90ea30ea1cec29f0016)) (q (ReplayFast.packedGroup 6 0xd7aa3fd49300d540de0ae85ce87230caca3f806a855f0f6c1868291043a0b2a0bac175158a05d4b8c8a7715a2197c15786d915662af43798f470de251440b58a77149a0e446bc81468723177453b8ad10c4a28544ee899f151217a42f685ef243a2b7c81b8390ae3305d4562817515a20abc36c8a4d0cbe2acc55e87450de63d1cb8c8d792482298ab8cc65f157a2acc5268ad12fda05ac36c8625142a27744cf8a890f52487456f8951129625544038d81174e23cc460974318b65c62bf6c15d02d61b643128a1513ba267c2ee9697151217b42f787a9243a2b7c4a888071b025d0c57157eba336186440385092fb72304bed57e9989622c423c42af82ea0abc56257e78632207a157c65f02ea0abc43155699f9a24d431e9568afcb0594199965d17ea0ed43018297001d3f3631f83311f995c6657185392c63066430e4863949a218c55955ef86665972431ca63040e2b449ea87f0855f05d4568865f00162acc55e8a4d055e334451a886314ee59042ee97290b325a448c896df0ae2538c0718b3d0c7e0a3c10b90b703ee1c8c1264863a13a5e3c1f488630f7a258c4798cd120a3355c51a4863a13a5c64383874a855f05d432f8ab3055e2af21c8c62507221c5473a974287232b8c40a88b110c6201c0b591c70792176c4a8894b0b923604444813f2c620a141c842af9512293415795ef20a229daaf7ca4d15a22b7c312874506564874bf2978f00d2134c29f95ef0e0e1c8439187b92c7a25740b18be925cd57be3eb95eeafcb28544ee899f07d21ef44af895d12c636045f488f32e864fc402b8807118a5f6c389874aafb72b8c29c81c30c390abe568800b0bba0abc26997292d22173c09f8e5d14ee0fc41df885d1bee252c38388890da60a0c1c84e5d9862059449a42af8bba2b4456f8a890016189450a89dd133e5ca42f685ef2d224874bf282af2f1e5f6c72e57e595be257c4ae8d8117d25d0cbb757db942a27744cf87070e2a2b8c403816b00d6176c85b8b2712694876372921d28613ca643f977e95bf454c56f9264855f5e0c53b41758cbe3ca40ba82af2fb61b643798f47156a35e47278a5aafc7538c42957db8cbe0abcbed97df94b65f763c6893b17d2324455a56918c7a136cb4857db8cbe0abc7948175001633443c589450ff224e45d3893b17d2305c5168ab5213a130c537978f07d25f6c3de561f94a64ab451e4d79a9c65a4c075961e855f0abc6bc577980860972157cf2902ea42742ee82af2bc61664bbc86f329c65a5c2eb856eaef33ca40ba909d055e2afcbbc8e4114e15de67948175213a1e2c49d8be912722e9cbee509d8de2134c29f84670ba2140a157cf2902ea177415786f329c65a5c2eb8b9b0c4a365c2b942afaef22f0c3c5800b02ea1d14bef83f7128a1fe460b909d2fc20abc0a3962125fa294a157c55519a20ababf0c08f012210a2b11c5c91bf23d3c2b997172c450abe4a08b352e861894868893b1846315cbf08a370f6e0ababf0cbe929065dbabefc93b17d25f7660b83f72fb7002c79481750bba1eec38397192fb637e45938853216e24bc97e8936afb7538c14886d10f0a5f3c1db87ad177d5c662ee93ab06565f3c5938853232217a4b8c57cfa9c60a44be786d282eb05d46bc57d9828e29babebc00f227d5f562848676af9f170c1d957c989a614fc28157c7917e14e2be1c0b506b95ef68e39036abdf57bc3bb82e10da55e3e9d5832b20cf0ebc1d6815d2e41343e582893e92272fa4a4190668f6f250c479893b1846072c8c2862109d250ba157c5ef12822cd4ba1862521a217b457188df114e24ec6118c57128a1fe43758807285e2d7c0e48459085e19dc33d87b704a610a20bac9130e8a0abc50489d11326291c5418abf0f1624ec4a0893912862ed45f487f5174e23cc3d485ed0bde1eb437286e702ea343c86a87bb05a60b6c12a4d0f83fa192c2b08bd702ee343a0bac9d1141220440ba8e22af1b50c440342af92260abcbbcc977136a27b4527878b2dc324ec4a0893917d2520c59a8ba70f52504c373976e855f1e2c157891282eb22fc0ba91018a721882157c9411276308c3fa87452dc22864545910112ce0814157926aadc3250c47997731276308c8a9948312822cd4ba1862521a2315c4a188f317d217b42f78ae31022201c45f85390f5a05d431049b78c7a26da880c941166a5d0c31290d11276308c62b8bb50bd217b42f791012dc22052bb9c093011e1882bb7c5ed0bde2b8c9f88806aedb1c1c6c55743846a1c5470d509d928a1fe449d8c2321395cfe048808d046e096ab90c29100d55c6e36c864eae330a4485b8b05128d5c2649d8be927e1520e5f492f8a1a300dc01a867a9227197c556891314892feebbf8a6e92271e2c49c8ba7156a2a044e68a05131e24ec5da8be912261df496d85ed0bde1ea43d685590ab62b8c15a84ed2905244e4a08b3512762fa454089cd140a263c3a285e90bda17bc3d487ad056a2fec38a8075102a2b8c48988b10dd258c427690d09d1f134c28142fd85fa3a3ab83c4ed0f515b8645896309e533ca46bc4d97889e365c1ce51b185722242833d3f120cd3ca655c865f155e576c794509d8fe6259a794c78b127624e45d38ac7149242742ee85e9152a250459a8a49236229242cc893915f6250459a82370cf63ca41b851b18f6e362a880c5ef2201) (ReplayFast.packedGroup 6 0x42dcbe15165809205d438f90b705421e2c49d8bb11f12002c3a286230f0a18f49a083e917d25a8404e878f07065ab44a089391286273c44c87f5166a2bec64380b50b921774300966f2e9a4594bc2534182ea26243e68ef31f4e1db4ba74dc197623e240ba8dc10f1624ec5f493412f6201ac1f2878509a65c7cb2b53418e3e42dc10e93412c121b443679735057652fa9a0c3750c7a562c06d96a09b832ec49a08a8314d2370451f534182ea1c7c0058f892f9201ac85b82a117621e2c49d8be926825f0eb0486d10d9e5cd415d82b9297f136ca5f96a1afde24daa5fd7c3001e181c2e4534182ea1e2c4a287f9128623cc49c8c8715f6250459a87f512762fa45da8c230e8a188c31e98431a1e0274ba68c010a8645947b083e913125fccb5a85dd16f650c4997d023297d45962a191d5176a30044798be9184645949a097f32d6a5a84a1884550c965f8442e92d1265e28f2b50c54323aa3004bf996b516f650c4bf0885d25a244049998a3c9a1f24dc72088f497633e240ba871f0656343c033816b00ca0574bc78391263e0fa420696a10532577426c84db126e24fc495802f1126238448d803b007e1e2c3128b971276250449c894717622fa459a8afb190e150c22b845524ca2decc25c8092b7741d47134d0f86563e240ba9849055e0f6cc1a8d0f01de56eac24c00b0e3e01ac2698e8f2d421db43e64d0f9f12002c0ba871f2f9201ac9d590b7052260d468781750f1625143fc894311e624e46438941166a1fd449d8bb518460cac7c4871f0e8a01a485b829107b660d483395a5160a56c449b892b005e224c470891b00fa01fc48883e90c46610ca188bb12a8644d46c584550a864b445cf83250a3217ac99a5847881a58d4009800f127d5fb654d908f14d55f4e2ee8d6126e1524e084803a9f1350e40ba871f0d6e3e24a4997d303160634c2586d111220e0c1af57d3a87205d42ed984709a65262a49c6b7287205d4bf697d3308e019c1c19492b08f1db435b80492872002c0ba871f2f62176c31f863d09a61b4ca7a89891de63e9cba7c5ad09693e2635b8175308e50e4aa3871f3092062c0c68f8930961b44448974f06b9612e3c2863f044e5b5ac24d4392a8e1c7cbd885db07ca1e1431f84d3044e1b4c1ae829b01b601fac23c1750d6e1e2c49d94392fda611cbe9c32b2dae50e438f85db0a7e3b04be9584797d21adca1c97ed065605d438f96d72f62176c31f84d30da60a5ca7a899d1312574c3039845876e1eb492b4b9fa0462e7c8a98b7b297d53d63e394f50b9d610e30085a1167a042484b4df581ce37d2168cb35124e1c3470d82d10e9d61061e18ce2a3431c343a391a115c52bfe0648afeb07f5c7c2b9583d8f0241c2c1dc62516be2bfc3265839a2de15bac1bc3f51c4d60d61488d3eb0672ce4624583182ca0202c17d19b15fd60b62d3856a84ef0b141608276b05718946995579a5e211d4573836e922726b4bf1465f82ca0cccabc41759226197c55b8ad502ea2b3c6f5969ca98b5314a71439db04203a4668839d29c560a619e8650b00f016442956e1853207da489c65f02ea5a744898abb155a37ac55f49139226263c50289cd15622ad4384878b1276250449c8be9124e2e9c3d493e70f761ee437083f92edd244e489878b12722e9c56687091951244e9098a11133627643c5893b12725b845d38c5b1846315c5f486250f721ef4384871514222b34c038912a11b2b348468a78830b060c0c283589deb3bd4b6f5827944a217451b5823950e484c5454e65952e484c54d40a5814a03520bac6b702e931c62a480d282eb197c0ba8a5115aa31c42ee8ab71582189456987451cca1e4c4778951127625046118b351b2e454cc118d6114723344c12cc9114cd608e2ee8625134e287454694312336186440388c10a721434bea58218b4e4ef21ced4c50739607e2388c4ab03b1bc461857ed844e07ac0f397eca203338c40388111182070c8804c7182ea2b5473289511abe31c40ba8a7b15822b4c35b8a511b8337043c94c718cbe05d455b8ac10c4a39944a88c7115922c9c6fc893305320cc477d83b303620574b2ccf472ff531c656a8ab715a62b2442e8c7114f539960ba8c7d15a531c656a8c710db23d1c0c5878b12764c946998a6703f23992638d7192cb25fecc0e893309b231c2b2cc1632cb25a5c1488d3f07660cc4499565982c62b543c5893b264a299c1958c0b076606d414c8933017e173c0c59658b03b5fecaaa893330370a5c69f581986620eca5d7c651175e36c2c0bc2eb075d6056487888706e1604e14483acb0233d1c3918fd4a127308c613909311b5603e6b59414b01b36cc49f580b867a32bac04c3b90845601e3738d3305621eaaab4cfcd2ad224d43798f4709b6538c928580586ea28d2c01c20105ad60060cc861aafff0fa436c9574aaf30374abc57bd847a386a157c6f3055d57de2f685ef238e5ef467195f70f75397672e85ceaffb0f6c10e832b06ad46ee37391baaff718fcb0497fb0021551e00c863d2a8d5fee391900caff31e2c49d8be92d692e8e5d1878eafef084414782caafeb18f426d89acafe7217453857f190ba29a2be1c32f2f855fbe42e88f482eb1adc0ba4c3189a630c2b2ec4d3031601aaa38c3332cba51c400757ed8722134c36a57198c7a136cb0492bb060d524e03593ab0316))) (q (q (ReplayFast.packedGroup 6 0x615ea4f926f1d21615649d8be930a71ea43d683bf286d02c605886df1a660aac3a7526f801e0044937891ab0a32aec9f48aaca01f58448074b1b89a62c6a663ca791516331c54d584f8a02171ac26c29b0fb561265458a9b19be2992c21ca4d10ba25444409835aefe2af214dc6a905355f3e20695ef00f95f2637d86ff02ba5a5abd8c6312c115c660d3817b21955a861df96a0addb13cc2e7561394d211bc7eb55ff8022559287fd0ff147555a683083c5293d24ae38f86ef125526262e485730362572a495c6312aa61dbe3688a170cd10a6e3b7829b02ea26247598ac512561d9c760492b852e1cb420592bb12561b4a3b0ceb30e5a102cab487611cbb0ccc4e9498982ea39744c44b499692254272ec29b02ea1dbc205840d2c7a3974b1d53a189b2456c9d08af6922713644894e5d82ea0a6c3b7840b081a58f43b38ac509b25c6472e55e78e5a1f32a8fc321078a3aaa90ac5eb15cd456e7a39608998f150c190881c97630efc5f4888b1d220e3436c915a8edf0a6c3b7887f14ee2af435b977f14991dbe53b87e915a11d7e49c8afb12822cd449d82370642331a14dc6b7176205d43af878b0ede0a6c3a292149c43040c7fc4bb182ea1d7caff876f0536576c3a28aaf157228344ea8997152a2b1c3c5893b1846365c35b8cd11492584c51885eb0bce072c49d8c2322a625143fc894311e61edc3108539117e2304408880705f207125cfc0110026246a3b7c6012dd91d7ea8f829b0e8a05d43af85dd0c0257fc3b786b70f16250c4798939190e250459a893b1846576c5578ab9158e2a145248a952862150c5cf476f865605d43e386070c0a1d9c005876d0f0e1dbc225801313a6140c35b8bb127560a2471049d38b82579a3afc1750ebe547c14d87450d6e57fc4e9878b2f624852be1c5eb233548564a188f31272321c57d8941166a24ec5f48c232bb62abc55c8ac7141a265c5428a49152a50c42a19153046e2e7c33d857d06e24fc41f99214af632cb477990970816002424194bb002a2c9ca1c95c293a70cac35b875f0ece002c3c58cd112860e0c61089d32f625c4c2b989cf06b6085ca7157b1965a043c84b578594be0f3cafc57578cf60d9440e55ff853657faba7c23b06d55c4e06095d2adf32a6cacb8a36aba7574c54a56f3938628fab76cd0f212e58ec4c4872d2df55b2600b801908963942698d0cb002634c2b56d5c909bd5a86190838e97f72fec522569392762fa4b54561f8c0206d484b56139ac228c2ae9ca312b2f072c995551f853626ae3c589ab127552fe53c8a6526830ee4682c31b2b2d26ae5f49756853705d44d5876726823b0438f86d905361e2c49d8be90f9618143038d0524ad52662058fcd00fd4d064d586d905361e2c49d8be90d6e45968b28e911ec145965378a710c4a587a84fcaef14a53e66007949f20c2427c89f4d798b92572c2b949bfade61e2a4d5c29b13561adc7cc49ab8d6e26ac14d81750f1e35e449d94e310a6309c3b083e30c0e5fec497891b122224dc1e789be93571adc4d543e38c7a136c1f14e7d96ca50ca618c1651cfa34fa4d5c29b0f1e24ec5f489ab18613e663c78f8992762fa4618d77d1ec126ae14d878f12762fa46138f8902ea1c7c618984902ba45943028f9902ea4d048b287610c0e181438f89ab0f8e0edca3d82970026418489f891b137f0c644df547b8da21e141da5341aff6103478249ab82ea1c7c8b286050c0e1f1c63982971356495a618c1750e3e3da4618963b1f3344ec3e64c3182ea1c7c7cc806709a630c4bd886d30f0a53d4ae94f9982ea01ac0ae91650f8e16fc83387851f3145960ba898917e644ea7c4c1751af21c7c85b822907c23e24b1d87cb0f9a181cb828dc1802637027c4c175287235e41f0871f216e08a4a8f828b1f121814303925700265c4a7c4cdf913125a84a3d8f649af305d438f90b705222c1436886d309b224ac1f4840b081a5be2495ce6913110a6e14d892b1e8e1bcc6bc492b8d6e24aa747c0652d2524ae14d909d12562ec66bc806a925705d414d800b0f1624ec5f4909d0e3e42dc4958f8917621f343e5963b2dda181c7474f8999a2427438f85731e9e588cb8f85dd09b635844964bb182ea1c7c85b800b176226744c486070ff63a3e2df863d2e82370600796a0976333440ba87c72ca65a841c189d2925742dc668832b2f1e4eac14898352f9e0fa4205840d160a56c489f91910f1e24ac4a3892d01fa08dc448c93915f60dc214dc6b705361b644488bb09a1f18043e54bb18f1a24ec5f487a91ec1224637886f31e8e0cac1ee839111224e9cb64835c85371adc14d47d1a2ca2a6a14dc1750e3e343c3688bb11b820194aa3889105361e2c49d8be90fa2005419683831d9d1f46b50832f1d1d0a6e6e0806502ea1c7c68786d11762551c0338f8905365fec30397170b910a6e07280650536584c03f85c9065e177430080bf01e61e2c7b0893b12722fa457d8c8722ca42d454187d114d1459642e8a6a9a1f2ec46e080652a8e3e243c2863f0d6e343c3c5893b17d25a84747c0df2219343e032822702ea0394c21835d1a1e05fc3c585c9017e24ec4a089390bba03cc59a8afb190e5d3485a858315022a0c51f87811e3137065d88f89001605d46e0806b09a63a3c3b694989b8305d46e0878b12762fa45d88f8926821adc8b253418e3e) (ReplayFast.packedGroup 6 0x484c0f08a5aac170bbc12754b7959a1c2456a534b95621c2455b52e1810a5cea8c3ca7915162b5451b8a651bc35a2487147afb09228da3a0c5010e090c5605783150f5e26843a08de1062a538c3d789a1015e088c85386af312640ea3a0d8930f5e0c544d08e8f015e1d04357903b958635c45634f8b8c6a18423a0c9a124c21d023d7c0af0d721eba6f0c56b13121e543e748f980fa020403f8d3084ef0cb47c5878703e209da3d7c315015e624c2d29187296e23e437e800b1d1e33442b585710092174407187af076e378499e96471d2b1f3c3e5961b26953786c308541096a24a422387870b9e40ec72d8e6f0fa51ebeb1b96bb0f5e2544440987291f33e746f0844f0016119c22e84af0db21c1416482c7035236b44a3891b122224b447a86250c9a03f4190823725c223e26f0cf9d0b4a33442b5857100921744071933d1f2e594c4db83170fa611c4383960b1bc229e455a8e95149d37866f09787af3629ba6f0cc4d1bc2614ab05ca7514962ac474ac3eb0c4a3a5299ec03f01024cf28c3c3153126582c5648aaf230e5ebab05d8932c16002c233845d0e0a0b241638dad1f3a5912b05d893015e16942b880e31f3a59147cb834b2c853d76bc58a689ae33d745394315815e1ab418a476f865a35c23a0c6310cd25b64111821b294213643a08e3500fd1d063a0876e862b0c5435c80ae862b0c5455a9893159a5e84a5b8ad50e1229e40578a4f0b3e425c2c780f308e23134487888731010c56bd094b731265eb418a8ab1156e1c24a5b8df7156d52de05786b9015e167c84b858f1dea02c4241847f24221e1c3cb960b0c7e52dcb23560b8166273a18ac0af0d72624cbd09885015e167c2c7847f09063bd484b960b1f3a1e1c0589787049602cc36386cd08220bd418a82bf05820d7259bcb371b1562168c38ac8920b35144828d8aaf5b5eb453d57a1815e1ae4c428ab531262b3453c97a1015d6276b54895131372204c365885815e1ae4c424b9f801e2e7ac42d893310a25fc4fa8a7514d628f4534960d137a29bca1b8303312e23f4604989983fa6252c4bc303113224944a88cf51a8a391477792650e1a0f4c81e58958c4a1ea490f944512a2254c4ab8455064a322c6c082d10ff21f845bd8cf515c56216c4998852f362ac2c42d8930c4a5e2c79486db1d2240a64a888812e9a18942a190289e53292c8078f28af5b5eb453a5883b10a1ed473298232426266c50895df3105624e35980aeb123350c62897f2af035e04c47c95110b95e06bc08a50b11b290451484c33117306cbbf56418bd259020d4c0e906f216a40d458899b0a0dc2c43c1e500796216af291d0b10751bc7d151e1a3c22902c40c23728d161fe2008a68a967148c058c5c72966173a057c29b016202bc56886b12e8d61f61f590e2acf3156c57fc0d115fd55ce8148950a4130c841df8e9107d655ca057c0b115660a6c5658ad10db61ea4b3c8951129622245688ab3157a2b2c47e8c0914ee18941df8dd713ba267c19083eb071e0e3440f81d7224a10cc0579208a15f42bc54c4dd785f61c346eb587b90ca4492c3cca751a8a28f2c3bcce714bd61d629384deb0e761b45395871957661bebbf8a4ab0db2ae4bbf8a48b0d72a545918a30b0d3072c5184e51803218cc7285867a6961f3ac32ca6b2b2e2892c31ca692c1a156ac30c085002e13540b385ce82ff0b140bf806aa4d729c453a8a3d060649aac2dc0a1059d5e1e84b9787172b043400442cf88461094167819317292d9e5b3814caf0f5a4401d9096adbf296c3128a5ca96f548426f4f5d9d9a5e1a737c08501061cf25e7c7351eb90bfe29594b681db11fca5d40b9817239bc2e784f30b9102c64d5985b0e0e03b455f80b10d62293c3c58941166a469c49c8afb02ea1cd439b9257032229e450c89a313422f3c54d8321046e44d41b7867d07fa58ca076c0ed01621ac4c2d81750e6e1cd4318870713420a6c5e7878b1276250449c8be9124e2cd457d82ff1ba219a450b8b0524bf1e1cb5e81e900fa08940b094390b912ff66fc943913c50bfea4f89fb00260044aa1800f112644fc470802f0036471c3d482ff234e1b841908bfd24be20225e7c6312d22425c3c38009035e043401d85cf03d21afc33440ed81621ac4c2d81750e6e1cd43188707134203b45e78a9b1346278450c8abf14f2495c5278191064208dc3c9894112722cd457d8c871b160dbc7eb877d0202551e1fe985e979f05d405889a130b61cd439b8bcf2a8e18c4b5e89bea4d749ac51e554793c61bdc85382b916092f3e3188d79293e538c8538bcf04464182076d6910b32425c3c3857113ae5b7c004810b017603b24f1c4db1bf2278caa3585f8c5618b43f08ff9227a15fa3b7c6310edd61762e994e324c2429c15c86d0b0ab13644d6584d9bc2386a058d84d053605d4c2a8acd1346278450c8abf156a29e4312985d15161e2c4a08939128a249c59a8c8730be1c1c8508e1b0cee0c8477e823d293a2a6c2a1847708ea2ce485a85eb01622b8aa4ed49d0f9d617e3c589390c4a343c663585db0aa29e40ba985b0e0e1e2c55f8ab50c4a28644f089a3128224e459a8afb0cee11c4c2e8a9b08ee11d41f2585d8b325a7ac2dd84d0f9605d2c2ac29b2c3f61543c5549d85e6587c84b8b4d296e00221f2c32129390aee58582bb07c961660d581b50275)) (q (ReplayFast.packedGroup 6 0x31dc3bf86252dbe4c146308a2c98ef2d9c05783c32efa255447989511b02322c46588fd18ee1e049398a7514de294c604833d0ab549ce3c083bf06360c9c1948a6114b625ec4dc89f114ae1e8c2d58d431bae2dec511845503961f8430d85eb15c50f0e534898313f227045408a7d14aa2a1c1df862515e20c6c6eb895112aa255c63088fd10ea207c47987f9144e30242a6854f161a0f0c0e5820904021f8479d903d227a187a63bd77d12a2207c2a18a5718c262f25b3cb670faa1f3c0578e990b3e0fa464b95db18ee29e455f8a8b1536150c1908783110e2c8cbbf927298ef2d9c3ea87cf169602bc74c859f0f3e0fa43838c9718ee0ddc55c95db2d5225444a588811b025d34b098543103a0c846c58a3c98ef2d9c0578e990b3e325caed96a9289a31da8afd6a918ef2544b07881e96cf2d9cc52915f18ee62ba8afd15f14f22a2c56a96892bee591c8718a64abef0ddcbd7515faf5a5e04b23837b289a5e448af92132bed5e061bb83792f0162965b387d931495c5636d805d86360172a1fd44d14c228ccb9b83c5019e314a8cbd82315012d9eb8a919716ce31de55f8ac12ea65fcc8cc8be90b460de4a2690ec96cf465cb8a8b6718ee29e45458ab515aa5a24a1f8a652c42438e871837b146d50fe3128a7906ee293cbbf823711062cd42e4867b08e25a1263bd1972e2a2d9cc618c772efa2544465943f14ce59a48a7837b147150febbe89511102167c2c880f3287e410c5294c7798ee2a32c61c3790b92167c5098590af035e0442e895112ae22043fc84c32efe28828cbd7150e8a465cc5758b7903e4bf28cbd8c3232e051cc5b9464a32f0dec8cb58c386f2465a64ed711193a5aa2afbca8d2aeb63145334c7794d2260c4fc89c11502295418d83f10b9204fc63b95751116223c37286e712ba255cafb8fa2a017150c7d1900b12b962e6648862524f55c56b8a8abf15825d4cbf9894b174e311cc548a92ae2b62a4b8a417f81de0d641ad952102fd62a60578d90a05740ac7d157158e8a02bc3d185ab232d5b0eb54942dae2a252a077c0b502fa03ba5b3cb671a8302bc55f97f312a2232cc578a831a825b0ca1698158b46506a6a0cd410f460de48cc4d418b4646621a2c31b2efa0efca21895111fa21d4329855706892d9ec5480af318616442c787a301e611c45b38a7b14de3504a1f8a529a830ddc51e83f7046e60546254b67b15202bcc6187a30b2203cc2d78d41028e62e4a1f837b14ce5b7c5b34d41b15202bcc6187a30b1e50e4a63939b1dea11fc662925909f2176c0c596d71a824cfac61c59f31512cce18b878116660d62c5bd8c312fe27d45358a7b14f2583453785e928de5df43dc8c4712a21c541fd88cb1916488c58998ad9ff215fac54c745316e465ec6198ad3186465cc5458b78e8a62dcc6198ad319a0de41bd8146b19b02bc3d158b7b18662dcc5658c9b1922b5451c8a6731970c6c98258c9b18e0c6cc5e98c0b18f295cc538a64b18b4c1451c543f8b5e62e4c628a792efa0f3c4a888cb10ea453c512837b289a50fc19f58c5b172051c1bd915f0c4a2d9c56a92451cf562e653496c706f662e2c61d8b314d1630654d95e9317f2c7c51b58bdaefa254440f8543237946665388abf15825d4c51791992fe562eea26930514a548ce51c90e314cd2d9e200923308025134bbe83bf12a2252c4ab8875103e2e9c44487f90a9210143dd838d071e50cc73e8715224a42ac5b358b995162a345138a552efa25d48bd58b7b16662bcc5485ab232d62a6c548ad4a32f465c54d95e9316b53dc51b51978802474442e85e912ae465c51458b395162a34c58d8a714f962b64bf89f5315a29aac57ca71157e2b04af191d0b15b29ec53c8a6f315751bc64958a9956e437c42e86252ae5629e2f491d0b14b02bc3cf58a394d629f48718a28b1431fe48bc586fac3230ce61997a297bb292c53a8abb156229845ee986eb13f1e6c25a58939b466202c42cd4514755856b0a8a86b103005cc3a85ceb0e70ee45ac5791950e534cb0a573b828e28f4b61979d2e75457e5378a5b156e2a048af8a2cad87051c5384315a3c61562057c0af0d5a02bc35c831531262afc55d8aad0db629c43d489570ff2547e0458a46862b02bc356831492e325c49b74315815e0c54c4986b92d86624c05786b93092624c18a80af0d72547c2d286252f221b6ca2693d326ce3a441df895111fa365c2b880c11ee515e62bc951a92170fac485551f862a624c057951f0d72425c07996ef2d825ea6bd49848ad835b0453c57a9a89a4f4cbc886db1d225ea44a8551f862a5134c4980af0d72547c53c8ab5149e299411b8bdd26fd547e05786b92a3e6126bc38ab0aa3f02bc35c93d3289a3fec36d97c30db6189435c944514ae547c52057c394d22954a8f8a3e9ff7189453a961114963fec53057a1801e246abc9c6b92f26263c4e68ab1140a2a045378a4514b62a44b5a83bf0636150c4a88957103e437464587f90192462479d9546af271ae4bb397910db65e4cbcdca3d26c6294abc9c6db0c4a1ae4748895112a6255447e88f319323024326943108aa481c1689792a40f295c18d9206af27360431290d11916150c40f832906360c9c51d89f10fc22dec80297c315c55e4653a8a4b13b62982bb3ca872f2629a2b23d73b2c425eb4b239791156d5ceebb38aceac8f) (q (ReplayFast.packedGroup 6 0x350c2388a06a8d713f433147f78fee383258cc0cf163150b62d5946a9c5308dc7148d8aa0bb1994814c1f91b61389e1bd87a682ff05fc53c8abf15162a6c2a1902915aa57a4b448fa312be2204645857f08ea11dc50c89e113460c847134cf387d6072c07e8d17110a22046108899024254342148041149e0bdc679502982fe0f0c814905d015e2a6c5458a79284a50b4b32ce7d146d50b62a181cb01fa345c43f8885176a30844238d430242161422780411a7141765a5872d0e565eb492b502982fe2a2c54d89e1134629e41e1864314ca0c6c8148ad52bd24172a0dc3b90636233a814c0af02fe2a2c5329029234a1e8c53c8a9b07d64cc42d58a36a053325c563417f878602bc0bf8a7115062a4c2a198912fe6113c4a889570ff240a455d941b0642022c40f8a470c462b5aa0dca7114ba0c6cbf989511526150ca0d881ea05305fc81498aea837188cb324e5fa836397c42e8951285a2204377977f246a2902a0dc6312d85397e42e8951285a232c3778e5ea4bf33fc728ca170da915e618d977d21e239ec4a885e70af105fe1e180af02fe394492f941b14f6590653585e92c1a323c872863114e5506e0578e51190a506aa94c55710b9506e05783c302fe394492f941b0fb21e7c1bb923d08026234b14854312ba43945f486312d51506e4d796c30c621bbc91a863117fa1e1ca9496413119497e64297a914d139460bf9053028e39443ec8f1d111e26bcbbe98c912a2255c3be88cb0ff22c1ca19505394d629ec6c6977c9ca305fc1e180af028e39442d5941a9ca3223c72898c90c621bbc3be8663089e3a2a728d42d2ef926be51498a71471223e53e8a8d14aa289c1f8917b20a6311a0bfc3c31ca2223c4d7817f1cfb0de468f417f87863e2c0bf863117fa5b320bfc0af0786509474a817f0f324e6c89f49af911e294c1e78a6b14d258344de8e5114ea27d44bf83c3015e5094a26930521ba28940648d1f0b560dec89f8a3d00820c0c11b825b12e2215c1f483f307ea2d8464387d330be5db2447ce51078602bcc528e7d135e509489f939b111e0dec92f5665a28e557c745ce8b2ef9497eb779425313a18c43c38bfd289a0efc057925f2cca04fc72d815b03020cd457b801103d21cdc33297ff0fa5599605785cf09b25df424889510966232c440844f2cc9497e5fe8631015e497c33286670db2113c3d5895111962204b32cd432e9944fe25d84bd249a14ac7acd61b0fa539f61e18e51314a39f42d58799111e02bc7c5942502fe18c45fe987d0f0e56341978f59007200f403f801b2a6e0efc80a913e82ff3e2c05798a9318605fc3c2832f1cb6019c03281810e0259942e358c38b92173ca1c84f30bb6531c380818b06b21e141979665acca198ac54c0851cde1f4c0d896b10b92173ca1c84f30e02137c3198662ac2b063c0d581ce911f0fac447944d077e58541c7813f3151223e44789572ef962a6a2683bf0b5e17242e784f30bb65df40b589511296255c46588890ff20e341c7943331462c4c2a1881f0c5a51dc16758a5af165ea4c50c37b1a3d5ea61f597a89cfb39441e180af0f9e1f2c8708e9505e6103c0d88e7d30fb18c45fe96bcb093085433286671ba2113c7454e7d8c62173c35f977d0cca25444ab81f910ea1fe473e4e518faa1f3c1e18b4b0e561cb464b840f03623944bd6c7d50f9e02bc3cf8b4b0e56325c0d896b10b92173c27984df0c661e1c1a486669ca317242e784f309be620472857a994fa289c84797919836345abc0c3790f450a96748894b11120efc1f59209071a0284152564792a2220468bc3211a2d584e2388531096540a664b8ab896cf325c54a43c396ce0f0c53c8abf15162b3481491a514ca0ddc1bc8a4f146e0fac939d88b2a19469653c83b930fa28dc1bd96baa0530f0c55a8a8b14f22d9c05787a30b5628dc7ae98a91ff70fac1908abf03962b3450c89a31536150c59180fd10fe22144408bb5184222647f98121236a10949688045077646927aeca7914ca61f454543c396ce0f0c7fd837706f249ccc248b6707863fec1bb8379273602bc7ae93c1284a42fa7aecf5d205257deafb8a24a0533d7481498529ebb3d745414ffb815e1e8c7fd85ab2d6a255c3fc8a6f2c1f27cc5164ffb815e1e8c2d58b671ff649ce53898510aae28ba7fdcffb015e2d9c9398a251b2257deb068a6b14ea50dc4de89f512fe03f40e5862530a6487ca22895108aa0c9419188370fc2625409087ff06060112939c0af1b220c845b38ffb30a6255c3fc89510c4a207c2a1920793e628a27fdcb6714d22a1c51383bf0db61eac2abc9570ff227ca1e1cb670786481cb078ffb2bee49cc90385572c1d57de5b383c3240e168c1bd859101e65ea22abc55714c2294ca1989751ef1155ea268557287f4c145124557a89a18941df8e0d287e254436d881f1ee6155c90f520794e22aec5568a5d2bee3dd41bd8a469ff7583c7fd8ab114de2a4452d83bf0636233c516837b2f0d3feeb0786252c260dec7fd944d27a61b6ca229206ac271894b098a6114ae1b6ca269444ac270f3c3d689511196453c512831b3179583e5348a8114aa2a1cbb38af106f6255c1f598a1144d0f0e0578d91078557de5388a8314ba632c517527394de296cc658a2c98ef49ec57843c3815e0f0c5388a8314ba0c6c9828c61145d0f0e5b380af0786) (ReplayFast.packedGroup 6 0xfa4316862b0c4a1dfc3be86232bb627344c78a052aa615e436c8c6d1d163dcc8a384e905493a863ea800f00260044870891a9a77579c7508d3b15353a861df8ea1201656f269dcd3b146d579e9b8930524ad4ede30386050c4a188c5348a8515022a2c8ae98a52017402c6d74345868a2a4c5388a830a86631455f526b99be28e28edcd4f14714576007801323b536be3ea95e6868b064c1a28daf14f106b62d580470d723f4c30a81b7035a3c326d7c1931b5e0d14935915c9d0b0cdc7428d1ea4d70ee419b8e852d7616ac775515d83260d148f0915c9a770ee469d51e19536506c51b4ef186f63bc28edc011127d40be6d88341040240ba6d7c193068a36bc53c515f8c62402e37795529b5f064c8ae83450bba36bc54d900b15a936be0c9834522ba281c3ea86070c0a0c6c51b9257077242ec3968daea2bb0d145454a078d6616ac74c4345866e457c1a28a6b14e6414c4efca690bba31b41e791db0c6229d458f8a250d5a16ac19b86050c0e527c16690e11a3e1f0c1bd8a3d1e9a0c0c11b854112e20fd450387ab0db2277a503ca75147a0c641e790dd019227d44bf89bd12a2281c465885b10ea1c2c935885522b9476e4fa89bd286e29bc3d6895111fa232c589983a868b17748f0915f0bba4edcc5e834531c25c744a888811a3e0decba5434586360cdcc6296110a8615244fe971d138a2a444aa86db068a476c479982ea76f181418d915f066e2a14bd498a5150e2a04bb386db23b65e4c2d58f1d008e113c3e184b9097a4edc27dc4fb0a81457e19b915f14d629a482998e38bba2c7c51283cf0c0a181c3ea949f0e5a1f34172831931c6438453758e38d663c743b98a3d0db23aaa8afc5dd22be47868f098e12f87474454e51e18bba4744546515fa2be181c19b97c30faa62f487098bd318a150cb8e8a9112a221d44e18f1d23c162f618d833731795f0e3ea871f0f9a5ea420782e521c22a0435987730db23c74be158e18a8663126b4c54d08ea35a28afc31b22bd635ec6b87e4b1bf2104432914505ad637628c850b0ea1636e8e28951119601542a18b1320261562c6ccce30fbe635e0648340b1ab03442ad58d38dbe08245af4193866e064a152c02305495fae01b97eaa71715149c5585f8efa617a997c021265d625e36d9896ae7b011cb9e56298f6a58a2acac6ef2b292c6618c8b18af770cccbdd56b98c7a5ae2c68c5450b75426e3a2909aaa3b0164a8e58cf8e5e343c31b928918861f2c305807b05d61b5caa984f500ee523c34855a986da040c08095a8a58b4de496242a586420a92bf5d0232fd54e2e010938a9027146440957ad811e5eb2696cd2d0ad53a060098e80a8e30594a38550f8c76543a801c03720054cf601c933cab2b18c4aca55fb8c8657ea646c4771919256e9bc895aaf771e14bdd5551865655427b7c0131edd36d631d8db4aa830024aa05237865648da11cc62d047149be009926eb0bb18c4c2e53a18c0a4e82963c069258d5e662b49798a9530064a5454b58c0252d268ac3191a2937d62e98df4b0230194c0854998e6e526284dc66d21355c3618d970caca7594c6fc550b865a542aa8ec2c92a3952063179480b19b14043804fb98c7e3ee2a46c0872919359e3178d66aaaf1f24aab548b8656522a9abc44326ad01661648058b197201c6718ae304721f7ac64c1032169631618d927b1c19630e8cf845ab15b14d430c58a9811e024421558a381a24372bd6c1c30c2e62b2aa3c5eb259108e638682390cf1131e3858ae2887f211c21f857f0bce131a0c9c17f2f5a05fc2d781932cda551c7208a64aa8f16bc18d83b90f1e44bc49d8939128a2afc4d189e114322a6c613888b190e1fe41a090ab1e7603242a1831b29de18ac31687e710860534aa39166acdb59b45454193933e277455e8a891532298c56893d50a860c6c70689511296255474588cb215e222447984351626156c312862d0fd61f9c00380d110d2210c455845b00aa13a416b862103260532c4ec3f90e2a1efac48c62515b962361828426af631bbcbd857d99516381c52a57ad94ee29e47038a52aeef49ecbbe573baf522a2ab0cd73b2fb14a5623892949e1729f468b8a269a83167c5d94bfd894a1dea5efd8a314ad26568bc8c1b28190f0e7858a7c82ff5eb40bf83c3015e26549cd8bdf0f3216442c78bfd284a02c485f8ef5090631fc7544bfdaf5a2f7c3cc817f078602bc5fe8ac7015e0f0c0bf97ad17be1e645fe87d5132a0ddc1bc96191a812ff65fe9776ac3329cc8718a31234b21744ba84c297bf05fc0578bdea1c728e49228a513116423a742ca8b234a29924cac17f078602bc2cf879d0b22163c079848308fe3a143ec80b121c618c43c3831701762cf40f481ef0cce199424c86d90dee1afc3e983e9132a09ecb7796c12dde61f455d97f312ea5862c3ece7714ea28f4b61c3cf046e0c0c4b84e779cee3a42871c0b91d52137c14f96c29d0b05fc2cf858f08fe0f0c057879d2f5a1f54bbb8e8514f22a2c5328ad52c425a2487157778b2218c437787870cca02ec0f48b3c9d0b5eb40bf859101e63a141bd96691d065192742d77714d23a1452a576daeda2a32bffd52914715eb60bf8f6d07855ddebb6977d2eee255abb6ca6715aa29ecc658a38ad9b4c1451956c389ea198a68dc54f1a354ea610d93a8940f25444a588cb239e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4c62383f90fc547863de87b907d21c1c7e651bd8bd2150c6488951129625544658c8b24462e9c47988391626627430c97ad0c35465e7428edea3032b0455b862521be45566489143afce2542742c78903263ef43ea963b1d0a181c830915d0632281caf350afa2862bba81bc4d9206e456a3f1c5e90a8632444a889551196322c4798ff31a8630048ea90230fc65f6a805ca9b157e2a2c4d189e1143257a41fb8319270d3fee92b800f13f6457400980112a86246c44988e131553f8e04181630b92173c2798f692872176c1d9818b28e23e5426f801905393e5626d829900f93b7e53e8a8b151a3a2e6f18c929d0b1f547de87cf192e58d4206964c9cbf39945484d3b820658ca5b6d197151926be5da8be916da350a152c2212752341a0c9c2a50326298c54c89af157a1894559862314ee2a245688e8b10ba17744a880af119622046a19835089e2b5c52649af854a26bc5684d07850209f4171824e93bf072c68b8d07265526be1528a8914ee21744a88321215d1efe3189180887708dc07e8f94854b05fc2ee81930b5e0a943be87bf13a22a0c4c98a09152629c452e89af1576277c5608fa312be25744b189651102322c44588f30ff2071c2bf936d233610ec0808d3b155a3a1452394fb25321f941dd88089a7718a495387e519c621041dd915493bf1774302860713f60b3450489d1157e5fcc4a889551196322c4798d35216a466caa386190c36027c29a81cb1fc526be5498a8314e205fc2ee8745157e62bc42e87d512a225544ab8ec51196322c47987f9148e0fac69a857f0c320bf49698509265d1efe152877d032618943df8a6b14a629bc0bf85dd1ff51efe15281930f7e26bc0bf85dd3166277c1f5877f0efa3a2c4d18a1913c22b5476f908c935f1efc0bf85dd0c0a181c72f817f0c0e181431285dd135e2a5c5488a9b0fa20efc4ab90150ff229044f983771e5a16ac51449af935e34ec3be8e8b1e525992745c62d0c5618943be83bf0f5a25444aa88cb191623cc6a18c011a6a475485a8619013e4b4c8094d3b9a762a2a4d7c62515022ad4502898f135e0b345cf4e5f92f627c452b8a5520c20b3453289af8c5a1df41df87ad12a225544658c8b11e634d485a857f2a8e027c7fc47bf82fe17743df8e8b3166277c31289af0efe1df41f586a71cbe268c50c89e115aa3e8c76fcc8d2a36257a4d7cab523a22ada3dfc17f0bba181430387bf0faa3b1431189af1dbe2a5480595429dbf1f543538ca30efa188c76f900b21e33ca45184edf9e524dc24d7c6250efe188caed8ab5148a576438f977f176221fa3dfc6232dbe297c8059060854b064c1528a8314e205fc2ee8a93064e2afa152c193054a294c5358a6913ea25fcb06817f0bba26bc53a8edf14f61c241fb87bf12be322c6c081c70afe11dc23a8b39967219e276fc9af14ea5834535817f0bba1814303949f059a3b7c51e90f11ff629ba878ca6914d627d44bf960d137a29e4c4b88fd1196322c6049863216a15fc0fe809f1c413b7e535960d1dbe3fee6ac8e7d14493b7e5348a6f182216acafb8a78935f29ac53489f512fe58340bf85dd0e8a29e46ac8a25140e29ec647946f14de1a9cb2042a5832626bc1524e8586ee05fc7cf86ad04424ea4127827926aa0c441ab82c30f0a48d24d7ce851dbe05fc2ee87d91d1626bc1bc81ad0b5648f43d386ad31065eba7fbca2d1e53353c6b78d169dbf05fc30386051d0a177476f4329976a2fa446d8d5f16650c9e2a1885d12a225544658c8b103e23cc6008d431a6a47548ca8329064e466c30d87df039620840694edf9e522a6c50c89e114ca495c5668543059a3b7c7fb8a4e9dbf0c0cbbf8883110a22043fa8b35108e22645bd896b19ea3b7a7fbca9b159a1ae460885ab146e33cc7fd8ab49e5343c47948ff7235b48ec52050f19fee295c3e88c1112ae16ac3fc9206a0a7072c8944ff78a860c8440e894b10b93a160bf8e851d1617744d78ea186f231863598c60935f26bc54d98b515a926be4d797c30a860c849464e8bb18e299a742c17f1d0a05fc3ea8ec50bba281c3598e8b1536293c51b854325d65dfa745c6050c0e1f5476287b50bba3a2c6d792a3001e00441f588e1005e224c75095429d17555c20782e51d161b643b94ea186424e1a745c7a912a255cc44085432e993a16a2b8a65289a5dda152c19314aa62cc54582a51a775ea4bc585ab18210a9650397a883270a9455e8e850c4a2a2454c81930bba29dc69d8ad09d0b0a945448a990a8629dcc628ad09c4f1ad47134345afce257a152c193068a0a945498a830bba2afc53889930efa32444a890f11a76232c6458ff70afd15e66b7940c854b0a9419b857920a629e22bcc2a50bba15e44efd7c31535223e50b86d08af30a9419b81470af218942ee81ad1a7647822bcca69028e06b444742a5854a4edc30386050bba15e45358a7313be29e22bcc62d0c561dfc2d78579130e27143e883b912a2252c4ab8875110222243fc8db11a2a33b41f5814f0392635cc6f45798af218947458e8515693a2e3128d3b8efa0cdcbbe8e8b21e2254401288cb1916400c2bf45798efe579c8f082cd237a18b431586250efe5b343fb91ad21e226c44b981c30392636c81e42a5a76e181c30285dd054a29e4c718a6a854b1f54312877f0c4634ec7508daf21c22ad45488337077e) (ReplayFast.packedGroup 6 0x3dc02287fd0fbe18b418e867903aa363a66fccdf183b34a451c4bf78c862fdc46a88d911ba2ed459a883b183a453c4d8953c97ef2fdc468883b192230725fbc6af17ee24346108c1d229e350c577844f0db239cc5184bf7a42a150c8ea864323a654f48a781cb17ee2b3460e8a191da6630c419831901fa229457d922caa7b474c6008817146e57dc6a18efd1626404a90ac7451f7a1f5440b963b229e33e492b51d388ea5a0221ac7fd19c6010c101825c81e323cc99c409781e2054402d91d31196350c227843514760c0c51d8d8110b61ab4bd282370c46025c12a44359b02232c6a184351a6a6284128897b1372288c0e580c51b0220dc77e80fd0fbe54f409051d380b605448e98a191346220490a8a4f2b7a08dc0808d98a42b20dcc508c1ca3a703c402d815111962c4c2a18c8b23aa350c41c8d812bee10d43218efd202510d623a84350ced205e5198fbd0faa58ec67c937081e336040a8854300b603c440b91d314c2299c51d86a714ca34a487286231b15474e0a888171196150c02d8c0123a6322c4409214a3a7232c1e78d43089e474caf397b5159d579e35387be902f1e240c98ee501e2054440b88cb1072232c5898a071422292cadecd81234e220411b93150cfa4dbc4bcc3f31ff1205e02d8151106e3074465914f1a8628cc22786a7102d03c602d897901e2299c2f48d2912c66284479904c81e325e402d81511196300464588810a8603c490aca1915aa57a490a40f18d5e232c2a18d43089e474c31887bf01e22b3a8e9cc9112962e9c6948ac892f3054402d8789032625e4772ca611f7a1f54b1d906119f3181c674c40d0f9d25e6c50883712f2307651b80cf2df125e635788cb229e350c519844f102f1efc518415180b61e240c98a8314aa56f40a8895112be25e43848817151925e66948a8d14aa205eb208a8a82a31e240c9805b2b7a295442d8881191605443c4819315061c24546963315161c2c3868817147e0c0c5418979022e28fc4e089f908de4c548e9825a92f30f3c4bc975c902f2a0c3848a8d31421c1c5138817063242cc5914817944e0c647e1867519f1054602d878903262a0c0a88a8d1102295440b846f27b5205e02d878903262a0c0a88a8d26aa17a460e8a2682a356f452a83850b5e2a2cb198ee50bd6179c43a89c113f2260c0a88a273142579a0a8cce9079e072c9008e4d05f647ec5718f41019620fc4ab8151102d39363a78e4d0855593629b86191b722bba772d63315163b94af3c985147d3b9654583cf1dca579c0e4861b11da2fa4b20caef2c671b64542863125462f3c873928d22b93b9618086e31dc9579e1e795e72bef1b84674c53719d21d32af3c25113f2260c321880d10a2360443a8db11dfa0832adeca55150e4b7c5468027150e2a2c1e786a710ea2a14318905d8dde417296fcfbd0faa58ec87392df22b955ce1fb9628aaaf300447f8c56a933475c4f65133a266201aa3dcd2523da42d290ac57f08ee4852917d22f1b41485623a831907ee56a24fbc1cb2a8e40f406689f71a6943ee07e854311fa20dc6458d810c9a4cac6a793371c36115406292149caf232c41b887521f5373e7228a48963f0bec3a747e3806e00cc01a8e5480b71f8c3c4819300b6297452d8a6514c2484c5338a5f254646a4504d3b720c1016e3f18a09163e2a6c55f8a8b1346278450c94b7156a2b3456a95e90a8618946368e571b9e11dc23a8c8b1b0260cc02d4a098fc61e240c98a09158e515e8d492a324ae4ede206928c94131f8c3c4819314122abc99dd1a925d73bfc9468b9f25474cec1998165263d4a360b18f05270d3bfe2059635081a004cbd04a098fc63bfc3c48193254627445048a9315760f3c36d87b312a2232c43a8d43251a34d2951d2a30db64bac9e353878106181c9b697cea5d71b6c47e8da11196453c9758a4114524d562d58a0ea5d7322c46588fd0a86635458991d525d54a8e54b9611079e4a8c4a887b315861b648d49355270e49bc39b829726760594a3d53878106181c0b195ef1e0a006c9b6c4db060d4d56205840d24dd4a8e1e789d9119621d46a192a30ab53bfe5408eff150d4cee39b8297293218f48dec4db0dad3bfe77f8a82a35318144ce84d90e6a2bd42e794390e820e9c36950e78816611a77fc3cf0c4a29f44e089f913062bc46eb895111fa302410091969b9f18942a18e5708ee23bc492895f26da627499d88112352338a58fc7d91b9e3bfc58f8aad2bca4d2c6e28c90963f46f454995e315762c7c64886db145e254478e90e6a37b46f47324dcf95822a344f28a1d21be2adc56783cf0db61ecc4a888fd1196373cb3c8c08a5d70f3c36d8eef3076255c3fc98a8a5472844946caff1b6148eea1c8740a32f36044408319262a207c2a6854f1ff21f9433b870b1029460626c87211f2e2d4c040500b86663d2c92193af017d3a1643a902e8fc73a143a287e313e225ec52e8a5714aa296c53298ab14cd1f8e74287e320162ad28aac88119164c549b7836d2e5615fa805cabf0c4a402c56a47e39d0a46048cb87e313fa27145498a91192218944a8894b119622045d3914f06320fdc8aa8f3d06da1eec60680ab1ffd1f8e8cb8e852302150c3f195e511923244516895112aa232c64588f31a8615fc30c844f0d6616acb0947e38a861d1464889511296232c9118ba7180a)) (q (ReplayFast.packedGroup 6 0x408cbb08715102222fc29c93389913150c644551b951a2a2c6e48c92903734d446388cb174e254440d485382ca105400795dd075e0164b04435582ca0cac042810728fe0d5469f8f4b10a551fe0b280bf1f5a51c2083c0db020e02faa2bc3b71b914cee39182972b49206e3d6881a9ff71d147cb9181126601fc03e8ffa9223025c3c4819300520caca3f92a31f2e515c99d91a929ea4e1c772800f00c249bc8ae89fb0c463e0401c88e1112600bc2a18910a9eb4a8c008963525192446a7a8911312e0c0c47e98990c9d53d61bb86b92a6d51fe04b8789032600a41958ee50c7a18fc3ec964516da05946ca926728f651fca7a8c3118163e7c7a58414a9eb059419593ab06a2134c05f8fad0b9d51fe2a1958b275a03042698d350b9e231c2ee8ba7190e323c8ed547ba362089c1628d3e96db2db4541545daf5e2b529d2cb1b00d54cc626993aa968f1c143a08b4690a7059419588532bde173c1cc84d328fd4a2e06d812b017d417626d8dd32db233fcb5393c09f93181cbe74ee38df23b8a04bc789032600a47048ee50c6618d404b8a852b8e4174ae386350656562c1ab80c101b60f6cae185dd0a8634d44638c871f9141761bc921500d250e46d98b270a4a137a04bcee50c6a1e240c98029012e3824ae382230f12064c19581652b8655443038355017e39f40894ee58f12064c6ff80289d17019c7454e939a4e2b1a744c6650cce13fc7448e8b80ca1c02496c6310656086cb7040978f12064c014832b1d16025c353905d1d263b9431a892d02ca485492186fb044650e41ed94872e0a5772496c6350c6624cc49685e924c724fc916c5431ab1485619595c302ca3eb4aa88351017d3b9619591111dca006410d8b5700ce5b5c1ee815d0722302c1498415010a137cb154ee5a2223b9486e511180ca088c5ab50dda75601ac0ae95509d2741740148e8b012e1a9c3c48193275248540348ee50c663a4c234853f04424e5c7d395c3007d3b9637c866321ba3b94888521586564eac9d68359044603bcaa84ee58df23b92888c4f108c613f4c0650dd89e2118c27e8db31265417673e80289dcb150c33184f108c613f46d9893721ca324a749d3ad1d1b1be42348eb6812f3a2c0148ac9150a150c04b85e9191e257c645975e812f1f641bc80969d1700a43c48e090325307660d83708f4b0de43d24bf78c621bd42698cff2dfa374cb5384c90b9e0594bd54bcf8d5e0ddca6a47a586564eac9d683590446039403540978d5a1e9202dc66900161992014c7890326016c014809714132a5431892a317ee1034aa18605179e136439a87cb0dee28225fbd2a3133a4a34aa140978052295c549805b153a2a6c64883cf12a221d404b8a950e1218c454b86a720b9025e54d8e8d192100a602d8789032600a452e8097157218c49518151081a27ec302873530aa136450487ca82a34a8c4ce928d13f5025e5608e8b157d00a63c4819300b6025c383815117ee1ed460e80291dca0f3c86e8e930bba179c2f58b4b1422276463650dd85aa0b7c16e89709d270c642a18e93191615fc337881e9d271ed438388ef2a8e18642988e2d13aa27643ea95949c5b408c30c850d18db4e9438c40298f12064c38386430052297c31892a318da1814a2e4c6da5461f4c3e5840d20c2615426c8a0880531c2c3868707079e4bf44658881191631b4049808f005262a2636c54323aa4c546a18319079e43740648021314620544548c6d0bba1f4c1f4936f047643cc371947712ea2bba636d19508b613b4b264c1d8e0e30745668fbd0faa2d2cb1d860724ad30764f08a191346299438385430e1a1c2c18c8c1d1102322c98a951b103e19bcc2f81010b0930765328ac70c6238b451b92a313c228644d1889911de2494c508a4f060630742ee87d307d2103421492570c2e3a4c5e74c1daa8e31b430c8c1d21670f2c81e4e2d81fa4cc4859947a97ef054402d80970a862fdc716911114ce2b3c1e786a7063232444a888cb10ea350c6d8844f03f2199c311881ea223150c2f48e8b14be441c31886a7251538b63c4819300b6025c38381510a862994a5b8ad52bd21a9c56386310dde5ec495d86650d9e1b4492b89a51f2a0ccc7f181ad063238b451b4bf78e8a1c343858709213652dc5338631079e2fdc46588751a86113c6d881f922212fde1e78a1d13ca269c47789512a8e2bbc57183190dc61b84c51880694132d4c467d4f50dad03de921829c812f1e240c9805b17ee03dc04b8925119e28ec7728d4514be1b6431892a3179e2822467c05b17ee03dc04b815112a2324432189a3149e28644f086ad119e2b343ea8a0706fa1e7a467c319124a22646a283030ea648544678c1ca42b14dc1e583cd0dd9307629a8537060633d418c98a308460fcc4088c1d20793b4e66f903c97ef025c4af8bf702a2025c4af895100b6206c6948aef0db21ab45648631177139ce6488ad49b370f3c8314c1d90aa21cc21a40f781ee25ec4dc8151012e2544477889900b61e240c98c1d1dca62845328a230396188466f89f70dc6498a66fc3f305f610a260ec0f7012e257c5fbcd2914cd2ee61e786650cc6113c0fc8d43177236c207bc7890326016c0a8809711de24944a8895f314203da40dcad52bd2366a07bc2510a862fdc60e80cf0396337c46388d116c2321c41d887b23a6475440d8d250246) (q (ReplayFast.packedGroup 6 0x45d499dd87114e945d6b5f89650ff2257c6c0888111fa4cec384930b30da3e748ba533baea6291c5388303208610a407981bd0b26128c09d51758e124c2c9988c4f0c4a45d2998d77f14894c2e51e874b14dd4c1e3ec90e099370de464d52df9aae28c2945d851157d482e64796e312b9478e67b8a54a2eb11c42c981090076365c4db50dd80c254da04bc00d0b3e025a732c29d0761025e3ec8097001a383cb1b90dd158e39942ee9463159139962c78591090611fc73290ff942643ee2e7944b0b91399655792671cc943763ec8bf6a1530c64aba4e0f8fb2383a70fcd811c3d417625c8445247d399656483f70b1e164423880f31cca33dc87f83709ccb5a2c4418b351c3f313455c4b478b1e16442238a130b9d025e006809706563e7463f87871f2e5914bf2816507862fd4301800f26420a5c69f93ab07b6134c5a386d2812f025c0068e1f1bbe399431e863f2c8a578482e8c311ed22c9a82ec16517ea17743018ffb001e0edcc0d4e65812e00342cf8e6520ba287cb224e658666399282ecddf012e387c82e86d9247637e4af085dd28c53996bf2816517ea42a43018e65001d42a60b28bf50b222c9c7f18f6924764e7c0044ffb9b92323a772c2e704fd3a4e16483e69ccb0a5caa98d3f1c730b245a34e1f812e51746efc00d0fb2374e2cf8bf78d721e72237c37b0b463baa04bcc7f062e1f6404b8a8314aa2a1c5458a8d0e120f3c1fb8d870f7611bc5ac8ef1144d025e04b87d918fe0c5c5fb90e12aea377c52e8a3b1ba629826efd6cd241642a46e9c709046e0fdc6c34bf78fb200347788dd2812f1f64006863118fe0ccc1988bf7126e2afc56a8acd09b652dc04b85db02ba173c5fa85dd1ba65bf46478ef10db225849858a4e9ba7167c98040978c62374c04b85cc9b0f361c3dd4d29a3c62c1a5e7d1b1075928265b68aad15762afc36d8ae11a6909b655b934b1a51025e0ae92608053171c2e7815d0bb500363c48193001a00a404b8a9504da4a8c8d4889fa9ea4e1caa1426d9f7a1f54b1d8cf92a85025e006878903262824014c00d152a003454e8a9314fa27144fe898700521e240c98a9b012e2a4473286250a7609b45208adf0e9608dc90e87130e2a118c4af895d11022fa495c93f10f020d54404446387ee3cf46478ae32ede201c4ab81c907a6227a136c3f715262a443128a7d138a27f44c3832b04a20abc13687a928c625444a585ef0bda22045d387bb0e2a20541aa878129da4ae21aac8cb103e15641928323260d09b690986250dca1b9c136895f12ba232c5f480630f5a4fc41db8809267e03041aa855f103e115483a435591021e042a387e504764ae2136c3f70f76303479e8c8f0e2a5dbc571807512ae201c43787f903920f4cc464097801a2a743c4819300520cac3188bcf14820fdc04b86a72f62579c377853b26764444332954302c609b44a38355020e0d4ca3f426d88c64d0cbc74097952608dc54b96290e12257c4408d811bbe0daa006c26d150a003413687890326025c7de87d52c761f8e67c9638812f025c014800d0e8a09b43c4819306562ae456387e306f227dc5648997141a62aa4fbcab72bca48b451648ff8faa3b123f1d5db155e1f8c56387a912a223f44658d350182387c1ad47e3955e150caed8ac715921b9437385e9132e2834194946f11aa23b4c4e97eb0afd00361368a85001a09b404b8789032600a455c8ac3155e58dcaed832b11fe0de43f189f691ff2abc56385431c720edc1ab835903f2030460488ff0ab538e65578ac71d261ecc060895106b623f471c47e3958e555c2a187e31462283452483d107a6356448298970bce17ac38688fd2f1a2b8a726c975162927deb1b8ac70f66255c3fc88bfb0d235b240bc7b3158d003601488bf102e0034a8548bf84da2a1240bc02906ee09b43c4819306560034af58359043a4374aa8806702c6568c07781cd1e190036014826d012e576c40b9637076e2abc5618ab90a860ddc35c8c110b5622fc3838ac7146261a43d98d5912ae17743fc800d0fa524465939671126122fe45f87b312a2254c47e8d81124e302470d942b0e9d22fe2a187e32aae286451b81cb1c9a43ec17d830111de27dc310481b864a1f9240bc26d012e00a4b1b881728ba1ea44a58ba71035205e5b695db102e206e6498ac8902f0ddc2a1895d06522b1a136c789032600a448887450a7609b496f8c970a8617746ac8a07102d14ee195863f05324cecad287210022058c1d9981d275509b60148911012e1e240c9832b1dca3fec1e18f9f12221e240c980290656025c772826d1ff61d1429d94f30786059420a800f2bba490c1d7851f00b20c3c35987748a770f0c2ee8165065606440838f4b22ea0edc9d580c109c2206ca8d43c382ca30c499885ce84db00a448880970f12064c19582af1ff605941368f9f052e173c269839084db1e240c980290656025c4888ee51ff605941bb86b50f4618f43a283c329e6105400795dd2f1e57bc1d78cc500b2138429d85dd1f4e0edc3ba951b04da341cac5928b018234d440d88c7190e6322136c26d096d0f0e3c4819300520cac04b89111ff605941bb86b5055e1d140428191020e0d54a3f95eb1a0e4eb406083b70082138426985cf0bba206c54683c3144e0fdc6018833023d206e2a1881b191234d401b8517118e2ed464388ed23b6) (ReplayFast.packedGroup 6 0x12144f785211e2a57bcb42801916a23314a5e5685a7822baaad5ca81152257944c789cd14b64064ad54f15ac82003404380850d4227bc398870718322c9cb4280811e2a0edc5648ac707ee50224fbc9f715015a1604380852b92171ab3cc31914b5590600695ef14163a24006967924761a84b209561abde512c9948013002200fcab04edf9dbe2952b3cc00d2cf21a84b20d68109025902b40c68d0d120bc439f5679abde0034a258df90d42558401f8fcd0e660042ab0d561187159de0068b271415599624094a8aaaf1a2c12381ed2dce53929eccb270b8e5a6401f803927da12da998c7a3094209fa8f2c68d237e1a22744c00d0c5e1a547448a1f0f0e0ccc04b95670d1a1a2499894a9048a149c26d873e9d13003434a862f0fb257bc3cf91e5010a021c60c848521c2555c4f78b5103ca1cc4744837ca3cb003434a87d90f3e18bc87091e51bfe0df28f2c7d9001a57bc87086950c5e3654b3294391ed24f64c6686650cc6085422f91e4a7b357bca258efb27b201fcb34c48108be26dab32d5ef001a1a5431785c902c64f641228a1f0b8e1a34223807eac8b149c2918688ac835eec3c34eab9d565f5ab19c40d081658d40098b9f001e27ec92b97d70036189436d8904a053108c17b9029059558ae2e78165074a55b43c355bd881a102c1f4906121ce495caa195bd26e15866206840b07d24184b1a8013001e27ec92b97d72d86006a902c6b906f64812b04c523096549f6198927d075a0ed41609676a8bf517c51b55e1857a34faaeecabf15aa299452794b7063208dc6c355bd879e2c62ad2ce571a7e0cc403f5599b10a2982917cabf156a2b34532922f149d387e70f8950ab2b18cc31a807eaaeb317c03f556d8c6618d4040555795d6117c0404c5f8666317aa9ec28305e93c1e78387bcaa370c3c15b82c10759542e15e8e9307654aee3778631257553ce5938293051259c403f53d9a4ae550c8ae955527b24dc2a68ca6f14e229ec53a921314f151fe318829124c21b52a32d45d0cc613d40354e5f9cbe2a4a66dc31919b5517e5178a33242628b2a2ec667058e198aa2bc31925fd512e40b81632bde3c1403e4817810602149b6417f86f63cb2006c00d005218040bf859f2d3e1644238848308fe48443ea928d0012102c9518ef32bde1c1c04b8331143e52b4b1b83b7155e2ae4626890717d2205aa15c7a3025212f2946c085165a10349468e6ea7df02147f1534b959e1b6c55b532394ba299c532945f14b53a3603380650e092c26bd987a890fb265c4ea8a0d161103664c789cd140a2c2204bc03f0076165a014c02902fe177404b800d01b221f4746527395aa35048cccd85191d3a363598e8ca2eb5fcc55f4e8d993646648ba8e8d21c7438c53d517595aa3a36647896311e625745f48e0f9aae609a6a0ca792efe293a43ec09701b2003435a8d4081b30034014817f0bba025c06c88532c4259a40a3946527de28f2429c6b530290366bb6920b230d00a604b86b3001a167c3d1802906564e6c1bc878701b24174241847f069e43fcc078ac70c821774301801103d6214c1db8ffb1591214e195978902ba395a1a7c32b0f0e45dc01f81650786180ca68800f017e0d4472b40d986f20cac2cf86311f1618cc87f96270bfe180c0b2800f1cae4eac1a78e8c8053025c006859f0d661e8c429837d10fa03645638ac91c1e167c35987a3278216442c78129090611fc85f853f09be00a206cc6b30b3e0a7c2ff860301b2287cab68fae943f18d450f40d986660594084800f017e036437f8e571ed22d046d98ea91d6d395ec0b83b2853f16442c7810908fe0a7c50f8fae90fb00342cf80970d661e8c429837d0e8a45d48bb930b0bba17fc30193231f5e0ccc0b281090f0e164c05f862308e2030472b8ac114a2299c43e8ab69caf395c93953238c7a136cb55872326454c2e9e085912d22524a939ca8b157e268c5328a4f143252ac55a8319046e115c95c887f1846309c6d0907110aa421a85dc77b0ee20b9c1874ef9889611249984e0f8bba4c2c6474c318212164a429c097001a214c54686b50b3e2eccc0a90a915a9214e429800d012e1ad42cf8bb3302a383a429d273001a025c35a859f17660944c0a91771862214c2ee85ff0c062d1c72bd7e50666059400783e905d60ecca2b87bc968f3ebc0878ef890a72d1c59e8b271ed2214a618ca8b134628dc5328ab513c20c641fb8e57217623bc1db88530bba355a429c591168e2cf408697e5066630c442982eb1a7d4cc6b4285cea6175bd44ae5177866245da983c8c50a7149ce04b86b5001a60549398a8d15aa3504854d0a914cd49ce00680970d6a60542cf8c1122ea383e87f85dd191e258c479895d17d2383c30d50ff8b1e16445a3848321fd45d62cf95e718fe117cb574e0f8396288c6488a369bbf0c649824097812e377c8ba8e0f14f649145608acf14a249cc51c4e0f9bbe383c8ba809702fe1774b5f895f12ca22043fc933b260e1c24985933124265172707c00d0b3e383a9a1c7d90f3913de25d84b909ee1502983d753148e543451751759bbe025c00685a322ea29ecb348ac1159e2944bd38ac906f239f4bbf8303046e0edc7ce87a3156e21fc441862518461fd459a8d970cf60954b48847103f25b2cacc5175801a168c6ef809702fe1774b5f895f11024c1cb0c83790f46)))) (q (q (ReplayFast.packedGroup 6 0x2cb1f84b500d215024d0c79d0ae22684b7a448b85da0bccb95848b0f0e1694b8e879d0f421bf4005956b069615c2ae3c3cf067d122e17982ed2e561f3c3008bf712520124ae386fd0b4a13dc00584b5091615aab95c7cf0c02317c6b5cd6b0f0e38d418b972a97ef16945fb572b94e62b1cbbe895111020facc354d6bae3a35aa4d0c79d134215c2b8ec6ad16f95bd637e800a97e718145f953858e664e12b76ca9b1a2e28dab73c4db2875592636c86632c6d56ae39986d68e7f00fc01e807f2d4e1a3c31b873eaaaf173c2e3818130c10c1e00681e7060e181c2068f032f7e39960b1840d0c0e020c07b832b0b9256aca1c8e64860f00343508306a0bb018401f8c89a68e24c2183c1e7060e181430085dd001a555c82e8017066605940078e570e76102c9518c5f05d2592434784712d9a322454256cd86f23922644c1650666044c05f80c119122a52998c3772661555e31d8331002258d439d9556a0bb079c1838605001a417431796a723ca37fc0098b5508821a2cb61c24520d941760f383070c0a18042ee800d20ba5a8e39d807f09023e3282ed5430026457491696a7007e00e49b885ab20b90c1e0f3800d2d065a8c3508306830b06140e656a3801a079cb41801502ca2c9c00785cf09b2132cb66568388165222183c00d060e18ec0f380110e7227baabad7310845162ebae8a86860f079c0068a0b060d122e27c8540860f5a9c18396af2912004a183c73909161a220f3c00d03ce06b431c863b0c6e0c1c0b181b91dbd0c1e183800d0d3606b431b863b0c721e140f38a0b02ca402c04387291f3e395cb24858b0d1e01dcaba458b8b1a162c05f83510f4559267b38f692d0504a631784870b3e41742c987a302520122183d6bb060d58464408cf6860f00340f383070a52121c30a4307801a06b431b863b0c721e140f38307010e02040b2900b882a03da183d00b00ee0c1c347500ba0165394347807f2aeb0ba462f500bad460bb4aba4edf810601f419980f69b9337243dc4d2ba3620eca0d6c1e7001a06b434d8e391dbe00641988ccb0022058c0dc8f4b1e0a37fc7b48f671a553b7e00681e7035a1a6c71c85dd1bfe402c38e8c071fc61a2c23895a7045a0574b0886031dbe5a9c26d86cf0db2592454e90df14ce2b542bf8f2f15dd5926647895f12ba22045f487a929515846b5796e729c9402e00681ad0d3637fc0f3900b0106058c76f96a72c22111c8b994391ed20a749555611801a079c0d6869b1bfe1774344868d0e0e08b456487b912be25744408be92db652a69ed8a64a0171a6c71c96af20165a9c00796d918bd402e34d8e39002e402a71cc5290a5a1a22690ca972c2215fa341c6a12d5d06b600697bf001a37fcb6181e7035a1a8c34a8d211c7252a40b18edf00fa136c8b9923b0d9e002c34189b6a953003c00994a89c734ca439982970dae171426d8e392b4952a6830807b24ae5f5c00d870724de2612690c1e7001a06b434a8dff0bba297c5638d212c6e2bba0d6d6c3001a06b43c383332d4e120422f89b72d01402e30a956723c906b6b6181e7001a59240d6861523ca5abcbf29566835b59240068dff03ce058c0dc8edf2d4e136c8b9923b1ed21b3c1d78707001a120400681ad29513b7e0db81b9201506b630185dd136e113c76f81ad07425bb4c608a64addb5bb43d487ad0db6592ab76c9511296232c5d387b9249d59260f385dd2c9103de07b83b4adcf1ccc14b86d718be136c01f56e185ce0b8c34556d985d20bb434556c383ce003404397c10a5214b434486a31ba95a7e47d8a0aacef296cae6ca91281a28b29f7ca9d14ce503451c526b951a49ac54e4fe385221bcc36841e7801a079c31d86371416059459388fb0b9e50e404384cb2ced23ee0b288fb164d079e00693ef0d36079c7f18ccb2b9a00349f7869b1fc60cc4b6181e688e711cc3ef55ab9ed217227b3c0671ecd3f8e00693ef0d363f8c39396450d12173c24598309fc74fbc0f3800d0d365abc0da81632d3e0fa46ff8fe32d62173c18b833300fa111c34494a90d1a2f543838edf2db22b243dd8a952b5625742a192b7158d5b6634d8cbf0cc6097c3ac879ead3f003434d9037001a5a7cb5756cda87259de2ed829d031a34fab20c4d90e622d4a9f7c1e72b9e00349f786372c8259dc0b288fbadda23ea9f7c00d0d42079c9f78331001a5b0eb578fe39bfe3f8a9f7c00d0d424fbab5dc6a100194fbe0f3800d2d5e5a7cb408163001a37fc9f785cf088e5eeab4fc1632d3d5abe8f28077169a1a2ab4fc00d1bfe17242e78f6909e6136c2ed96a703160ccc744ce5728e10c1e179873e83cf0034744869b2bde079c78a8cab2f7e0c1a0f3ce892bde003434d8a0b03ce0214043872713dd3b3e6498a7c83cf57bc006869b060e0cc4665801102c6490c1d783b503ce3b3cb16c18d0b913b3e1f38ecf06f2558608881d103753b3e6308ece860f57bc006869b2ac25a9cb4f962d088e0c1c2e7872902ba1a2c2ed82e30a0213e43ba56a7807a00fc346569f8b8e17240b191e52d0b111c01f5561abde558438e8f471ed605745e6562da872003434d868d0d121ca48df829d02c637fcb164ae989162ba2b20ca0b001956beb1b8a952b5e2b1a04bc0130022025a78ac6390c76025a744c00d2c823a2431c863b2bde0202744d641010e0214744800d0d42) (ReplayFast.packedGroup 6 0x16947728641089211147c884b90ad614c43cb85d11b9e4eb449281f91f9323f46044ee583a6292411b89050e1a265c4ea8a0d14622a5407e8d7106de0dc43c0832507ea39567fc8e549ae32204c4b49138c0a1cd426c89130b9e18f4c184d5b97ba4a8c49790610c7a181439a89129a5b003c009803897e707340c194de97bb02149c3492fa5463f24497906102ca2fca1e1c00f0026006a13bc605078602020f5c1510faa15546ad80af03d6045c2d48ad90f460decb7796c104ee2d6c093899908d62f7213bc1eb1ab602bc2d487a306f605443ea8555022e2b64b7796c11a5a2f720f5cd5b015e05443ea85af04ee166c5ad951701e6284c058847121fe5a5c150890303d629e455f8acd146e2ad419083eb03960db44418881166a2264625950d19da10a41168a4f14ca0bdc99849038c6252420f5c59b12064a7482289511296255c0f58cf911fa22243fc80c10ae2113c6b88a71286e50bc5374d71a8660fac679c3cf2ac65804b0e81c91837075cc2d4903a7da1e8c024837d217e3bd422787870c46306c481921f1559240e90f978684ef356c05781510faa240c53c8abf159a28dc54d83eb0396345c07e8995110a22046798c2111322ad409091b50082293c13b8ee49207240c696c5a51ab602bc0a887d5230611aca4e94910ba215c4042961b0c6255b4ae598810fa5240e0a887d5213e356c05785a52c1e35c494e913f00d234b41f487d3232e43744ce84910a8213dc2598041089e0fac5358a71144a29bc07e81cb0c4a19344818120a37f0faca4f5197a27e01a4737989328765c9cab54d2da5625134696513fad2e538cc1c4d718b4a356c05781510faa01246b8913f27da171c2e88541224f586c4ce50dd802e006419a8f969dcb1f4c05783771dca020c73795371f3a093a772c7d3015e3b944ce85270b9e368ca1d4ee5a1ba46fc7724e8585a2465a696ca6b144a294c07e81cb1a5909de05783771cee020c0d895372d2e09dc1274e77ac36103c03b92249ab705443ea86010c0a356c73b8ad90b52299450796c09cef2b642d481170aaa283cb778bdd0d5a52725eed44d17ba4f4c1df83eb30de5e1c80a86250db62bc44bb89b5241239dc4a880a711fa207c74284330c9940ee06e85709d0b0efca0f8f73241225440b78e8495b316a49de80e906f253142d4837915b2002c3d14d5b82a21f542ee86010f8640ec6ad86310ff6460a6adcd5b14f228dc54d81cb1a2e449c4424d5ba13e583c958897f137a27d45358a71144a29bc0e586251ab6294cb268af112a2255c0f58cf911fa322c3fc80cb018633ec100864d232a2c026adc5a5182228f411b87a912a22fa46458d5b1f854ac62d283bf2b8e28bc51690150c4a288494e92b0ac1f427ca1b86db145a423c54855c7a98227ca81dd03b158d52762d2918308d652442e889290a8212ca81dc1510faa180481d944d14e6297c1f58a31152a61a407e8d2ca88329e41f58994a5633a444a8895703d623f43fc80c10ae2113c326960ea07740ec94ec5a5182148be4f98a30a13f28cc54b8a75211f5e444f94d71958e35c460dca3314ea4cec60d89f282a32fdc0a85045ad6a5cdc36d82ec99f351344a8895710ea1fe4ae3943298c74c5ca19499594f228dc5328995153530763e48a79146e277c54d47c985da07aea26895112ae21d43fc929d28650546a8a81eb0f9233e49519177183a318c4ce815124ae003cbeb801320c2006c684971d25d5318e60e81eb0f92545463187cb0e6a5862631c6052c3130760f587c922ee4a8c67c951506561e1c7cb8c7f0c46499c60e87cd133a05443839257001e5f5c9378905003530769518cf918c630743e54c638e0e1cd4b194c1d87d2180430293712a8627ec00797d7039603f400d8303046e307421447c9aa2a07ac3e4908f015e181c82286050f9a5e5c63150458f925454b7796c1289a15542d783e90b4a5c743d0944117ba0df4c3781172f0e1b6cb43805d30fa05bc050819b2089423e3ce879f182716a41be47c9aa2a423c0f58f9d18c61f249cd8c130091423e8418601293a1f2a631c7cf0f9a2674303873724ae27ec00797d700265d24a4f47c983d63e74a8a961b0b4a1e7405786070f92103c1758c630ad615bc4f3966098c7538c2e885bf0ff615043698785125212d402c82c718c53a564db8f4f00fd35ae18c8d2c85db3a4484f41eb85da021404386052c761f3c3e583e9169a148429385c70b9e538c6b5962b074a0e6c1d396370dfa1e1c0f582291d2940a62d492a09d2b2b1c52f83cf15de25444ab88750ff240a2114c3772ff907ae37e8313059607ac114864124ce01242d28f909ad70bb4302963b1d290bb617695150e7a4ac43e54d2d86da306cab14d0f9646306c8474ca5881e1f240d885cf2d9243ea176d51505d926865168a6f13be2a42245ca2f1526277c538434baf4629c2176c2ed0f9a343c205834b0b524a8465289a1289a5bbc06096c106a70f3c97f434b86a61e1c2d2879d0f42268435c834b06f90d4e2058d6b2b2a1bf42d2879d0f42268435c8d2d06fa0d441a9970529c50bb638382f305da1f3c300848b0b52268407380dd0f4204bc0608ca50f3a4a84b1f8787062e4384b1b86fd245e002c2b585d10b82150425a84711f4e006419a83b1076e2abc3d9895110ea36041a08c4d14b958fe49495950dfa)) (q (ReplayFast.packedGroup 6 0x128c6d38dceae935944300911d0b4e11acba4409baa86026c9b856c38d2e3a2a0f2c697197e52040f296c2823f1e3c4a18c211276309c358827904fe07e4020834314ae288c07e811ead871a5c31794812d865402b28c1512ca15f3e0e0903caf87140c9d557c1893209eabddd3ab2d415ed619589d2af671704a718fa51cb93326bd48cc8af5b5ea4ae657ab888e3e9ab92c4e90c315766b928abeab9b12042265397abb257329c3cbe9270d1aee35d9396ae935d242b957a98c7218ec03f456d81ba169c2b657a788165c8abd1c6a504f15e8636d9686af374edcb1e57339fc65f8ab92cabb14ba29c4b998aacaaaf42dc04384d92aae02043698fb301c6285cb9257979bf2171c2e484d302ae3d1cb8b488f8dde223c332579383621f4abc8c223214d201607e920310095e36318945c92271cd426c8b53122535a63158d68af172afc9048a70af131e3c49d8be91b8159ee36982b70ee947168e2897528ed5986b308a70a2d359ec8b48b0caf0f60d468b980514995d9e6d688f8aebf059447d98810b9e146c3ba82b7058234fabaed61b2e595d4e31a82190cc952766bc8e6f29395d2eb58840eae930304b95c78f12863084ae957058e5a102c3e956f58fb6619c3e55411a8221e2ab69c60502ba06242e68e5703d6137ab64c30d05020b1c3ba56a1866200441499635075959c61ba94d4acc3390455f564f94e61e3c49d888b158e297c1f5961c92630044498540fabb6503ab26c78b2c7f24ec4a28be90ff2609cbbe963b94f245e45325633956a29949568a4eac33058487d560f8e5e55da745c62f2c8a3aa43318e8b28c958163e787250fb5580656295e1a86a2f12ad8c08521b955de3e581510fb5558631c863b00f954deb278acca9d3345c54d465d8cba002aa6fc9ab1589531639d893ca93b26243e95435984e2fa4b5493d9ac0a2ad29c3ce912f3629ba9bbcab315a2293453b8f7514c54db6302860700f54ac6071913e95d318e457480129cbb102c72e807e926307ac4984d099db63422822c62f08ca287c8228786a51b02040b285cf0a36148c3478249061a1dd416495e0a49718bc50f866328ba1e1cc669671208b0cccb534cf3ac8a18ecad84c63956a592cba24c1d848a55fa0a8c151183a18046e64c1d8b4a054435095772a2a16bc9258c1d0c6e1cbc58b86890d16120424281ef007a02dc71a80bb0ae215bc24c94e30ff60a8478183e900ee06ac09a89952c1e1f24822894b12ae33e444487f928660f3c5868cf3144930769258151251a3e4494681510b4a55dc35095152c6e492c4e38c1d089e1174bcc90fb249a15bc09f94e318c6058405e800f17e61e1c39d94890c460fa403b868f093204d477292b1253a4db4816ca9b149e29e48168a36a6db5aa44a588892d42487c53752b187d21bf41f089952e0a5b4c0fc8cf898c7169435089c72aee58dc60e97990ade538c22e90fb249a3aa437e92b1287618ecae081f303d207bc0d3832d0d1a0f8424c82cb026a0bdca2096d312ae1fe4a198c63079e10ac0e592fb87d62892946c1510b4a55dc350879d2a2a58dc92589c70c0a181c3e194e5183a1174946807f0c7657040f7868aa51b169435089c72aee58dc60e97990ade17045f985a5089e55dcb1b86a1138e4a343118785017e03cc7d696cd141e4bec5668a7907d62f7297dd6d312a223f4440944d06da0facaec96630ca54a36a72878723ca1a2c71a80bb093209149ac837c983b16942b585710ba203042a084bd273604bc60e524b8b4a05443509515138e5efc925928d2d064bec0428739090a53a44f78f8d04921e149ec8081141e099c0b28113097215a405f52fb91f64ac6958845d007200fc27b52b18ad6174499e8541090212ca946d24b02a25efc2d286a10f3a181430387c70f865394b51833302ca274cacd856aa49b02c426f90fb00ce50d2925c151162e1cbc31b917725460ccc4898f6b03d64db2920c0b7066948960e48424a32f038c505513f86564d141ed82b9076543763e981b121f6173c2238f8ca13f020c3e981b121f6173c00c8639088e4bea816d7912a193e4639c8f589f031f548164ee5a13e2b32755c7251695395600b833302ca5f3c0898b270aca02fa70fc40d02c655826e7cbf3277d2f765278ab514f24ddc532465f8396289214fd24d09ed09de2b585710ba21fec06e863d267907ae3028607002505460f5815104ee4a8c8bb8bdd1226495a13bcac702a307ac0a887d504ee18042cd8b5b2a2e4a342388dcf21fe51f414f847f0cbe0024b1b8b3d155e102c14983311de60eb438383b71c3e1eca6e7d2a322ee244c0044d71879e515a629c3cf15de0c64629427783d605443ea82770b4a1ab42359491293a1814ab681650b9e4fb4b0444459ff21112684cd1b19c5111607e924b15ce366213bc5a503d605443ea8445254645dc5ee82771ab60f3c48992eb13f6003c93780131a5a0c6401f84f70d723aaa13bc15103d61f54222917717ba4a8c1958ad9253a1e1c7cb862304ee4bac4fd800f24de550c9b897d71f0200bc470889301fa08dc4828d7106e21c341b783f50f020c8c1928e54888b1694b1b844515b2283c5578ab91b9e29246848a5e9b9f2ac4530924114951116c0785a5088a2ae4b1b956b089e2abca178b2512a62bbc52f4445ac6e0cac94e878715862ae455780492bb6) (q (ReplayFast.packedGroup 6 0x2af454c96eb0c4a1b6c4a88e8512a54d6e3c5893b128224e45f48c27124e2bec64395d9100b51349bb97370f5a3de48ec897f14a629ac5128a6f100a0f5c9ad5377a89a2b344d18a19156a29e454d8a3714ca2014850984096934d743c58ab315a22af4b75862516914d7649d894117d22cd4aec86770c4a4d365588a6f1ef22ad29a0c1510f9207047df841d04ea4cac6ad960f0ba2150405794e32fea124403e86bb216e08441618989045a44b45318ad1153228d4b7580fd28314cf64408d98a25b1e2c49d893917d22bec88b97371ef2294c535934d1449445e54d8a37269a29926add63d0022495c00995ad173d10760a8827503821f247df94e30542244ca7a93b726e2356cb1e92570026550c3c78319112600bc00d80fd127624e44a18be915f623cc7a08b232406445c49e903d0e0e1072092c1c10f923efc13a960f0ba2538c0a885a70ae2429c05789032656150489693b302494cae04284d9287544b605780c10a824ee4259804708e2124449484db135a1c1c89692b1a6ee2b2a896d44d0f1624ec4a08be9184e2cd4aec8677189a5b7c5378ab5078a5d12853c275122653d49db956c9f7f09d4728c1511acb1cdc49e4989870209e2092c0af0b4e15c425984bd01ba0494b73859109211f260e0827502a22bdc6fc85c70b92134c9f687c930423a3c7a791910ae601ac0608d65013635e44c4807d1e0618fc1968217051e02bc24890a72bae07dc25b822d04ce4e9cb1187071342373c5c69660813705440b1809b2c79359604192a302cd1f260e084488c2329bc21cca2d152220148e54277892212ca0e0c2750c0a181c0e0843929c617442df85410c2209dc66887c903d60184008800f007e4d1c6b247c999a209d42df861129c6181430087372e821fec02c82c70c6e18f44948dad1ac91846a7185d30c62617493090a70e6e394213bc43904ee054421c85bf0b82538c0e0860104ea128c39b97410ff61b643c2863d0c7e01fc7d680bf01825c8c1f487c91329128e30386052e723aca13bc5d104ea169c2b880dd09461cdc3fd863f04ed10e60e0860104ea10e430898211d1e3d3c2b9971f09b6134c9f697ab00d65e446b2c6070c0a09d40a886bb1a0a3acc92b878b12762fa4c2b4d0580fe0a2c31f832d1ac918460e086070c0a05443088eb324ae527c83095691a092cae35895108c2309d439b81c10ae65c7c26d80c10ad6169c0a886070c0a180459586310f0e02dc03f900d0db218443c5893b12863dde6138c210af52cae30081c10ae603042b585a702a22cac5658a6314ee2accb8a8ad0887309d431b872f26da070421c461194c629dc02e8ad08af7513430898651f7e5be221cc2750e5e18dc2b58573162e5c7c05b84db00fe07bc7bb41c18c0e181430085dd04ea054495194f51d6607ac0309257001e550c01f801b11c2224c9a381c10ba6538c2df947f1bd64baa0e0c275254627ec3c58943184224e46438afb0ad615cc2d380c126e2353c7e1932b0a9e10e42bd847703822b9a865c0c11656373e53b8a9913be28d2595c78b12863084c3293410c23288cacb8a56893f298c56893d51ee509d60a88ac5225a11ac24f82751b9e18442278b2a8c230544a62845d2562174c3088f911d5118462e790cb02c25584308807ca197173c7c890caa5635d2cb96512d9b9e09d424f912d256202bc7478f8b293a538c2e8822328ba19ac31980592ecd4ac6b6186970c5e3e2cae6924b9c6a5a9a896c2750f1e596c49d4dcf82a22b1413a96d498bf1a5c317945c95d7148c22390fa922339bcbc94449b05a44b213ac49f18be09d4af6924b0892132e235832b29c6174411183db1b4e4afca0793452d42004c2b2933c8893127c13a8c5f08d6492caf6832b0b8e17242b98163089201a41ed92bf281e5ab2224c5d709ea2444189c21b272909d60a88ac518be0cac96e849f04ea117423396370626538c2b4913f268a05940fc82171a66246a189c46708ba05449ae85c684eb317c1958cd10dfa132ca7185d11b4e09d42248165256109d619583db257e0a3410b801105964eb49a2831328da159413a89fe8893317c19584cb29c60f6c95f8da70ba2054424f8dcf19a25594a3e8aeb010211243c5893d1286148461086bb043a5c4c9a252bf8816604a265c151093e317c19585c70b92058c265806907b64afcae4935db0ea24f295fd4f3257d132e2e485c70ae605442eb84cb122258d4a9d4dcf865605443c3893d0e725a7a62fc151158a127cb28924b08d6373ca71935d0ae2317ca07816501ba173c9f68523096612d4358804898bf5944235935d0ae2030424f8dcf0ba223ec62f86d914be0c64aea86350c664cf2aeac66903f22f02ab6c01326794d7624f9651249611ac6e794e31caa503c9ae4e558b32169c00a8e54a81f021c235956d15d6517410c828d066257529aec49f2ca20544b7a924b88d61a5c9254dcf8b922c9c0ae935c9b4f10340b1924298bf370c5634b2bac6e503a24fc151158a594423585dd2e92127c66895c50b821744a71832b227e4ac41ed8e570aca128a24fc49f2da9128e303860503d6004499e449fae92538cb28846b0c0e1814251963908160a2462f956b0b7e538c235840b2b2a5ecca2e849f1655128eba496510c0e1814b1c846b0b4e15c406e85bf0c0e18040a8840b2b2a5ecca488b2b0d62) (ReplayFast.packedGroup 6 0x41c13b86a92b2a524462a86671dc651742d386d90dfe538c2b9916f26d6173426f8019044a538c2b980c102a2180408f944d093e52fc3c78e0b12860efc6109864823f041c185916f01820544300840b2da60ec41c0831705d2047c5624277820e09dc2df828f02a20a6c30094e30c0a3324562828f06121cb4af08ceb07021e3c402893b045a2fa42ab96a907d226526add73d06fe04da675c5a72bc2011c25c8fa712523aba147d7a9051d3326083827729c60c242df872d02a2102c14489d32f660bd43c297ad089a08b42388aaf158a2e8455c4c639a2e28d2402c78f127624e457d8be92d52445a2abc27912920bd2265d67918c50a7ea4c89f0851f573465a824700fd09de3008573018215ac2d3827582a20496b958ac4820f09d40a8812508d6119c13b828f0aae201419780e3199202bc6ad8dcb1bf602140b08ceb0b92041c05f8563021a0a7c26580489bf7003c7b287352aae538a6e5c275051e39426adcc390e092016092827708ba09d4b59812504ee0a3c6ad815108d609d44028557089e58f45cd8e809ab709d422e8467100a11ac04192a30e6e01fc806832d0e0a0b2416395f106ba15a42e4461186b2084c1c1428f84ee049423382750c021814303828f065e038c00787370c224e447d680bf0b8a056c0358fd518730b241638dac8c23538c2df84391fa90a3e3038605024a1174235844f04ea05440e0828f23ea3aca147c275024a1174b2a82778c2209dc13a8151051e51f42cc8591021a3594007428f9ab6054409286110aae113c235827504ee332414780af08ce372c3838735001e06440b08ceb0b920a842b1829f1872011c896803526b530e63c7893b1282308c5f48b35187257626e5c6112aed356e0a886111aca09d2664d2a31d091f2636d8a608c230494227846b04ea181413b8607001e4a8c0a8860119921844147878b12722bec3e447fb949e1b6c52547c99dca1f2435d86db288118463028607001e1cdc31b8b170ff602dc308856e99930544092846b04ea181413b8607001e1cdc951844f272217043fd87850c6e01e414780f3289a1f6c6e587cc972b2ac4516973116292cf658a8a248c231254255868884ef09d413b8611100b244c995461182a2049423582770aae11742278275167a4edc03e828f100a18442cc858f127a11c4383935d0f1d201613a812508ba2cf403e93b704ee155c0a885a727663322147cacb15662b4436d828e8c23119c67582a1032211ac227878b1276250449c8c2317d2309c4938b3515f6321caec8b950e0e184401a88048c23513470d91171562263c50289cd0c2134161c0827c99d75d6cb4b4cc9815e11ac233844f0b4e37d414f806b008e4ac43c7893b1282308c5f48b352bb22e543838c39a69a1894bd28651040e598cad98f7914952e5685b86d9285e296c5378e0d15692cf60a8812508d609dc2ab845d089e09d4bdc8d6500211f263c5893b1272308c57d86bb285e2a4c5178a5d14e203f468a46bba72e296a2abd60f04e9128e30386050c7e004439b87fa84ef054413a8125089e11ac22e81c104ee181c30284a30e6e01fc80686d9051e1e2c49d8c2317d25764a178a5b14de4b0455a428f94c629dc5598ad1157a5cbca1742778c0e181495194f525d63acc4fd925700361b6ca0841c18c0e181431b872f18724db47b584971991049613a815103821f24a7185d12c1e04946688277002e0cbc07185710b320a3c057978d0872132c2ab87352aad155e2a084910d75132e10e8dad076e132c3c58a7715a228d42ab87ac899724ec49c8be915f61eb4c138445a9d229e221cc05929b10a3e951891328e109de09281c104ea09dc2cc96911f3a2cf213bc12519a209d40e087c92c1e1744a71815104ee02bc995978d0a8211146ad819109961c1c21c84b30aca0a3a21cc47108722b2c5598ad1157a26de36d8dfa88731e2c49d894112722fa459a8afb190e10e2147d78d136e12dc35d807d043a18fc196828f06b6099c0fb44399692614433e8677006a1ea43bf8625286e2ac44c78a0508712d2655a8c4d157d132ea7185d32fea01f4248863f065a085c14784b3161633aa222c0832dce124468286ba84ef174413a81512546244ca7a93b7214e132c4fd8013173e58f492b85650c4a006cace81f9268904960e087c91f7e09d4b0794e3024a3a14057978d04ee51f42cc8b950b2109de13a81c10f92583c0928017083a3efc74280af04ee2d2422242778aca45bc2e784d927da09da5a4c15104ea07043e4960f024a10747df8e85013a538c15087070e6a2d24007803703224d6c4cf8a1514c62b4455e8a99146a5bac23a847712a203f4573933c888b054413a81c10f92583c092841d1f7e3a1404e85d3289a4d040c8903b133e28545658a6314ee2acc5688abd153228d4b7583c50c4a1b6c4a88953129620741688881191648ac2a68201088940ee957903aa68309d4742801502a2044cb7480bf027e1f4c1f4903b1596298c53b8ab32f422b4281dd44d0f1624ec49c8be915f640ecb9b8f7914a629aca068a24a0772a6c5918a369d0b244c9db800e883b169c81d412584ea07043e4960f29c60494ab58599083a02bcbc687c904ea0704092956b0b32107499581512c1e3efca7182a11ab606449a08707169200dc23889b700fa074c9ad899f142a2b2c5318ab315a2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dec9ac8dd909323d84a5a96a912a2220460b974d0f1a5e1c53b4167823e00f405c85d329c6174408a845d0ad204947ac811f007a02e42e994e30ba2045422e8569024a0544083893102ce5ac43e9416788ba493487d85690ba2538c2e981cd1cb634c49ac8439061212a43ba412582a20cac9d59345227e369c1ac821d042e05940e68383007200ec9ac411582a2045401e8cd102cd045601e8cd101721744a71811f02a2041c498832b2756369c95f847d100a0454395832b27564afc08a853d024a4d1421c82bf0ee90456bdd95648173047c2e380b91d5202140438115081e5cb208ac151007a608408f85c701723aa4a3e846706565a64be593ab042e04941ae40b9807a15cc0609191304209d201ec0b90422045401e85630ba602e4bcc845d08d6047c0a8810712625804023828d010a14f432094b309750a3687d924d0c82069c9ac4115823e00f42e38ea92eba02e601e845d023e041c05c97270e5a1cac2e788fb2e1502e601e846708ba11ac2278151020e047c49880b90ba6538c2b48c39022a190440287d307d2102c149810713de539431d928c822b041c146840b001251f4ad181150666542cbaf428dabde3bcc08a40b9823e00f4235844f02a2041c49885c70b922c9c754852319e6058c0ae853d28fa568c05c916f051a0fa4149c29314c62b4454c970114690a4eaed878f1272250c57d8c212cee2e7452f95d3067a61aa146d7cb2d320a341988107075a0b241608fc50add02e62d38641097603040238ac50f1a24ec6118c272bf6132a01ec0b9007a0842147ca6314ee2b4451a96eb12ea45e2108c15102cf047c22240b984221744a7185d3007a047c0a88107126202e437f975328ba107431988f88173169c01e80b9023e0544083893102ce1cacb008047097a1d8c65287ce82cf08442e885d3007a02e408f8151020e24c40b380852b625804149828f03620ae657585ce851f054401e811f1de6124422385cf027e127a0b3c5a7020e34c40b3841d287508669ea9169146900f608f803d02a2041c49897c90892442c3358c5529c6174415c821f058a08643c286332ebe0eb41f484a6807b02e408f8151020e24c414782110ba6201423e803d0e56387caff403d82a2041c498811f042211f414780b9187200f223ec1071caa2d8a01ec38129c6174c49895ff0a7a11f401e956a88fb012425b848508fa00fc198828d2bf20edcbc283ad07d22efa01ec53d061a5b243ba84a11d260b1c15e852f04f2170cae4981900790a3e08f8151020e24c42d38b63051e058c2068c390b9e1f3c575876309652d8e47d816502ce173a147c11f020e054449880b90b4e0a3c2e98b62987310343e94b638b4e0734aff853d097a12cc0238471090a2d8ca3e837f0182045409b4b63abb62b143c7893b184e132cbc28a65157e56cc5b18a4e851f171c2e48b2702c657240b3801109be00fc696853f1f25059e29e96088173054408f8087010608442e9828f02ce005c05c90fb2b961904222c445100b166487f4641839a169c6ad4167851e08442e885d30106021c08f8151020e24c4a1d84df089651940a8810712620844041811f051e50ec2e9816715d65804149810f172e1116562878f127624e45f48afb304e5aa422242938b4e47f2147c107023e5c12108c449023f0544083811f0c0a181c00782110e5a40941478c39052618042ee8641100930e6233959b1b66597c0ad806b061230e47e24641823e0a3c071832f02a2041c3028607001e1cb42ee89313042538c14983090872318c3ba428f82a2047c3028607001e0a3c00a80171cba18042ee86411009332615e87748c830a3c2e99269020e047c00a86050c0e003c00b8e5d29c608442b4856308d61cb42ee8151126233243208b2f1ab533266d18cc9149a298c53b8ab313b62b426d1c309048a368c34782c71b97124c3ba4da3848a33ae023827a99930c243c7893b20b650d42988245008e1dd4163827a92631a7414d44ab94c629dc5598abd25ca2932147c1070c0a181c08f800f0422119cacd815b00d60c2405e813f051e054423590250e5a597c96e84a509563f143bc86d9057a1f1c17a8da3048a18445318a7715a20facb4346118f1e58cc9c3893a8423047c3008211065e3d3c0718cd10b8215b67d680be84231814303811f001e084400a80171cba18042ee8151083a2012108c605023e181c007828f02a2180408f856d0ae60304108428f802e05946d9833308160ebc7b384de823f181c3029639051e119c22e811f0c0e181430085dd020e0544396807f065a5eecbcc86110ba6538c184843900161dd49348f8f09524d6440246118c0a181c233845d00fe5eecbcc832d02a2566cc10934f0c2257c2147c6070c0a24c408f8cd10c0205442ee828f05262012631c53120b61e3c56886191b725aa2402d5c514ee2b4454c8a352c8e5aa2149c40b2f690a3e08f857319a218040a8812484235cac6e741258182049208fc6070c0a58e408f845d08d60544083860100fe0a4c2e994e30b8215a44029269051e0e04108943510fe24ec3c78a7718c62a62108c3090d6e09041088278900b102c7d24293823e566c09f845d00fe0544149849fac9e2b12149c151020e1cb423586070c0a102cb508293076e49f412095f8851f169c7c78277826e4d64023837e823f181c30289310c0a) (ReplayFast.packedGroup 6 0x32bcb92845a824b180454a803d0bba01e43c5894311e6408c49c8c8712822cd449d8bb52bb60b3454285431802463485a91d515862ae4557919b16f63fcc086c47502060404c658ff90dbe07fc6994079958a01e44d541078c5e1a5c8f284812b1902c65628a5f007a1774300878b128623cc8118939190e2bec49d80b1059a2a144cb89d5152a2ae48c690b5020e1dfc339836b262a0404c2f41078c022a5401e8a8506323aea05cc2f72a7902c656280790e7600f430086070c0a17740588697290218bc1168245048e4794a26837f0f1e5a8c49c8afb190e07943c38499092a02dc05d836b02720facb3740b18bba1e2c4a188f320462a1452f878b128a1fe449c8c871276309c5da82cd132e275454a8aaf14e661dc2a1917f231a0ee418d820104123fcc67188071e762cec57180c908e5026e35292a880f31cecbd3403d8136538c083803d0e3e174c7a390b72fea02c484e80b900f201f4b8b832f01c602fc0da87d280f30434083803d0e3e0544498809b29c6174c7a3816700f25d44b1e410d8172041c01e871f02a224c404d94e30ba63d1c0b390b72fea01e484e93b71d0a0494696803f0ad2159425c40b98136538c083803d0e3e174c7a390b72fea01e40588151126202e410c807d043a07042cc810d0b2108763e983e9035650f410e828e83831f4c1f481ab287a08743c7893b128a07045f487f9304e03f4bf6421d8b4e037413b4219807a05440838931016201e404d80b90e3e538c2e98f4702ce42dc108d7892c79059e29e84d92cf5047e31b89ee8173538c083871f0ba63d1c85b815112265ccc9db829129ca1e140308d2d0da61f4c2e1913b07660c345a0827a813700f405881070e3e5e5c03c8af700220544b1e878f12762fa46e080b9304200f405881070e3e5e5c03c8f6515ee00446fc8009007e2e5c2e4909d2fc6057404d80c1024902e601e8af700f202c4083871f2f2e418492b81512c7a172409f878f1276222c05c949f237e587205cc03d15ee054403c80b1020e1c7cbcb963d24ae41841e78f651bf2004418c80090f1e24ec613834101820cfc0fc803900c224c4a7285c902ba19043e98d05227501e60588151020e24c401e909d0e3e020c95181150172174ca718f47039a059cbfa981105160c24bfd86230f0a18c42e1877500fe1f4c1f4811f00f2038c05f811319a23764a65844f1ec2084453b8a9919e25e1a108c78f1276308c5f496b50ca207e46af8dac80f30f8416581f900f1047e2cc858f0b22124cb474079823e01e407981c10f1e298c53b914715a10706a268d0c823f0a3c089878f017e24ec4a180c11eed02e60588107007a1c7c9518083213a37e42e495cb017235e42b7811f02b6595205cc03d2546020c05885c92b96070482380b8838302c42e4813f007a37e408392a30106054453b8ad107d6084410c40b98172054408380b10b9200f46fc871f12620454951846b089e020cae5813f213a08442b7878f023e24ec49c815b18462bec03f86bb2ff61b64a17978a822b020c0438f030c6e5aba05cc03d2546020c6bc80b18c0e18142ee8151016202e47598009002234b46b0937101d2169c5f98134817300f40838115016260840a88601007a041c498909d0e3e3e7405c845d00fe0cbc071856f023e056c2b6411f9e8e01ac1848fc481733e7495186010ae63d3c74a971f2d465eaa058c03d020e02c405c8115a9c616fcc0840b181621174235844f02a2041c30386050c021774498803d0e3e3acc83094e5001e495c008954313f62e7c18c8893005e23843c7862528222e7449d8c170dca1b9c1008d0911b502e60838151126200f484e871f023e08746fa8107007a1c7c84e81511262047c10e80b907c202c422e846b0c0e181430081cf070204540e0807f2ff618fca8486d90dae17140c780c11342122c31282751d7e0c2c12084a904fd09d630884aa843b3d1c03583090ee5059e7a39754823f1f1c08380b907c202c422e846b0c0e1814300803d0e3e05440b38211039e047c53b8a99043a045449a81c12ff65424be886d909550876083845d0422054451a871f1e8e3f142b780c113bd047e3038107007a02c422e8211039e02e41f081670f8e11ac300815112621c7c10e8115038201fc31f811e843b1804083803d0c0e02c422e821101720f84235844f213a1c7c7a3806b1f8a0a2cb9a856f0596188c06081f9173a2682108d3911bea596403f4167a13a1dac18497fb00d601fc6fa81cf022902e6058845d08d6113c30386050c0217740a88107126200f438f85af0ec24a8ca7a8e8525d624bca7292572a8627ec449802f11c21e3c3128319079e24e44a1941116764d2464388f30dca1b9c8cd91230402338c66b87df1a3611d421f40b18c0e18140a88107126200f438f80b10172174ca7184a330ba16fc7a397f530221b4c759806124ae34b450b82b704f63e6208fc38107c21e2c49d894317d2309c610857b0182063c2e286d719fe0ba436c855722c904560ad9150817360b4058860102a2432c2b940b18c0e18142ee8151020e24c401e8761254653d474281eb1a5a00fc3c784b70972250c29885a711e633bc9b8403d823e00f405c85d329c6174408a845d0ad204940a88445023e00f405c85d329c6174408a845d0ad204940a881070ac6059c39297270e5a1cac2e780b12e32)) (q (ReplayFast.packedGroup 6 0x42432f43098c6e04543b39552855301e46b28444854718bca42428b81065b9c03f4247890e2e5a10cc21900f24a8c04180870f1e250459a824711f60a2c50f80ed00fd0a2e2058ef30e0e021c03c92a311f65a0c04195db0cee11c4a5d4247817a4a8c54a421980f25a0c9518ab8817b00f42bb8309017a064c9518ac4817b0c2401e80790b5e0e2c05780bd2cda0864b3082471c821e3c49d8bb51a86113c3df8a72848f150c2bb82cd1432268c4f08a7906420fac3c7893b127225145da888b15f6321c3fc8d171d8e0db419e92d1047604047fc82470bce2044405828b1086338c147d145051d086601e807906120e2cb3680bd015e0a8c2228631087e150c3218577059a2b3450c89a313c21e2c4a08939124e321c19e82190bce2b8c66385e70c5618b43f081012a4e19bc1544445871626aa21fc9af17890a8e55f8ab90c6226bc49d95f4817b0c241c58577007a0b343da85af087e11143a280bd2cc20a8c239c78b12762fa4b5a878b12762ed46a1845508ae34d42a18939190e47542f585e71802250c4798afb12822cd45f4885d24ca27d488087ef102a031c45e82c5a0ea0b14abc42a39432268c4f08a790bce17ac63682a2888b0c241c5803d0f1624ec5f4928b088a5fe43c5893b0aee18946f5900f14e911162bb878b127224ec5f4928b156a1894663443f871600f4b36438b80f2102c1c5872d0fa510763c5893b176a30049678ce3056a0ac4699438b80f2102ca9d4365a5e20d9433d433d8bd64b8a184c079298a5a0ca6f948905de0b3e31b8cb485972a2c534878f06422a1449d863717610b162f586250a8615f4080867b15ce115421f42a98bd61fbc45598c327e50a8e3c9894112722cd457d91d307c90a4e9f6957c851f0eec21182a307150a2e40588270f1e24ec6138bb500aa337487980d303aa339a0f5c0170c721a44223943a83cb2004181977880f300f4302860700f207ac030800f002200fc0f28c89001909fe34a862f23c90796303860500f207ac30095430bba3acc0f2810d807a45744fd8011001e00fc4708893005e150c01c878f19ba24ec4a0893912862ed459a8c8711e6350c85a918d2246466c30c9547089e4654b9284770a6212dc14d801b021a404c22d823920e50436080847708ea040c573878b12822cd449d8bb50a8618947f9810d04ef1c3470d41e580f2079210ec061268e58e20f2c1eb0c0e18140e0c00f0022417203cc27700f2070401e800d048208746d7863725460b3430386050c02177413f81e505161f4454b8a41051b0efc6ed428b84fe00f42ee86010c0a181c1668079254607040068637043a36bc13b81e5007a0034120885d12a225544658c8b11e6350c30c844f0a62463ca5e41e5937a27d453a8a6b051611c48c688d519162ed45f488ef315a0792145c6a123c909fe13b8079038200f40068241043a36bc95186010bba2b3454d8a79149e0fac816827f08e2463446e87f923125b34532427f807a003431b86070c0a5aec8f24277807a07040068079043a36bc5438241147e4a8c5348a8b077e18dc39b83eb06424a6413acbb1112d090631b86a32709087601e800d0c6e181c30286828433286455f89a314f20c843c58543127624e446d8c870c5a463469d90b4838300f430081c10bba01e49518193043216bc05e41dd8fca246205ec1dd02a21d1416680bd2cc2091c01b847708ea1e3c49d893912862ed457d88f31802408c1f240bd937a27d4538878f1276250c05e8bb511e611dc6a195470c321fbcb92930683bb29f45458a69077e0fac3c783212e1224ec49c894517d2222c57d8c870ff20aa41c6838f1fae077488d82ce84330b34b3082190f1624ec49c8943017a2ed45f48afb11e600dc3e8847708ea300481183e503cb300453a8a792336350caa386192e4a40f40f291c2843329f45438a69138227e44c183eb06421e4c49c8afb190e3f5c1b6823b0202040c7fc91cf0afe1c2c2a683e4838300f430080792546177410c821d15322a2453b8ad10a8621740e0894a843b01e41208471254618042ee821d048f02f43c742418c6e1cdc7d8421d8c6e1cdc951803d151629a41df8e0b0db21b441748cb4843301e431b803d0c024a8c2ee87db25120bbcaa993470db211c410c878b15322a2453b8ad10a8615fc1df8f2f0f55086649d80bd17d22a2c7488a688383321c57d8a990afe0fac2389347045a3f5a03cc03d00f21cb40e0800d1b5e1f5434d82ef05ca30d4347849b198507968cd9547278507065628601152a1e3c01e85dd00f21d145428543059a24ec49c8943176a321c479918d216a47548118d430c32186cb9285090a72065457c416788ea1f7a0a8cbc70fa104e6b9d8a68817b24ec49c8be9190e46343e840b194ee583471e8a6a80f301e40588139158502c601e800d0e761a54317904101621a2c122824720da126424a87872d4611a45f180bb017a02dc1be9763026a061c2ed4139820e00f403c8307001a18042ee8a95155e29cc2a181392d9a43c209cca9514e6297c09c8a4928364d5451841399eea2b1a092c5430b01041e01e8a84816300f400686070c0a041a03ccac50c022a5405881250c8601e419b803d059a1774542878b13aa283455c85431272250c64388f30b0646348cd847708ea1e2c4a188f31272321c6a7810302022b8c41188a701a6) (ReplayFast.packedGroup 6 0x2e5c147878f2cc211c449e874504260b2c123421380f601e405e8097018e0a2c0da8591276e041c5cb828f007a1e3c0d885c912762fa4c1385cf09a6176c0c589450ff20fa42509439015e10fc42e8f6108a2084cb1d4451928a1fe457e81cb045a4d4c214443f836206d4b5c965307d2525436896bd0db23a44b1d42cb92863084b39893b17d2609c47989bd13ea29bc53c8e0f0f6e2e84932851905ba4402154c3eb04310a3e08592cc848f29bc5d18a70820f01e405e807b018e025c78181b5048d031e03d8079017a025c0a88ef30f9e041c39e8763018e02bc14794b517aa5c9c079810b0f1e12dc49d894300822fa4610907d304d0a3e03c807b017a025c0a887cf1de6041c39e80c70eb202bc3838471051e11fc92690fb0b22058424a803f0cd61e3c7c582151f110a3eb3095db1c49041e03d8079017a025c0838151836a06c415c8b96812f003c04b40c780f602f403c803d11f6025c0b18e65003243ea03dc0c700f601e401e815103263c0c1f4872f0f9618dc53b832115a21f6c5d8869d10fe1a2c1168ec682a30544063807b224d054606382a90c6200f403d80790b5e0544b3682cb015e598421f828f14f10b2e063807b055218c405e80790e5e1f2c3ed8693111d0aa601e807b017a16bc16582a8883b1c34bde42a982a20aa4b30438b86426242154d66d083a0a3e2a1878f127624e44a28bb511162bec64387f918020e2c154833d06420fac76397e125a20db411e823b15c6040441f828f21e510764bf89bd13ea29e4a4f8a6f0f1e0644312893b1272250c9f98be9190e23cc22b926505524c9424f83f315c62044403841d23363bbc23942cb807a01ec06380791e061cbc31b87cb07d21f6c16581510d3a1a2c1168451066e458c24fc54312fe26f44fa8a7914de1e3c49d8939128a33745da8afb0ff20b146a14451a89a2f4a184c1ed0491086652a9179144d043630b875280f7031c05e8079007a01ecbcd873509b22d4c57a85cf287205740b2806b021a24d203dc0c7017a01e401e807b113e1cd426c8b5315ea173ca1c815d02ca01ac4a3810d8c7a2c6a03dc0c700f201ec39a84d9127a4e842e7878502ca460203dc309081a0fa401e8079017a031c03d90e724ae003c009801113f6224c01788e10f1e043449d8941127225142f38bb5124e2cd457d87f91a864b44228893d04321c1ca3b84aa88a3103492b803d21ce1e3c49d8bb51a86113c1f489450ff24b4449c8afb0a863374007801100262384017889305364c9425187bf25d50c2603c80c705171f4c92a87ce80f73c0c3978637081a1f2c03d84d92c82615446741679012338c3f283090202480a063c0c71589041eb0287d2818f26ac54a84510516041c06385430f6a1e3c49d893912862ed464388f307162b1c6a1833d2ee62ae4154854319ba03043c7893b176a30044a287f912722bec4a08b35264a297c24f83f3047a4b441b8836b01fa04043bf832301a619ec0b38820893f190c57188150fde229c48f871923a63bf483a87e502020dbc22d823709c229241109344818f2ae4aed85af0f1e24e4643838b158e1e3c49d8bb5180225143fc894311e624e46438afb12822cd45f4854316f6350c66e8a0d155e4c947f99265265e031c162d2d10945031e3c7893b176a350c22a8be924ca150c7f98a0d19ba24e4643833d15f6250459a894307e644f443e8815116e031c162428b93562a5401e849f020e01e439287d3081a0fa405e878b051624ec49c8945176a2bec3fc8c01141a2b1c83c8d35264a4b442519501155d128e5f48bb50a863fcc93284550fda2024413907506da2c8c08080d288a32a5401e878b128a1fe44a188f31272321c57d8941166a249c49d8bb509461d143ed8a8515720a2c6008a0d158e41e41549547094e0fa4968947709561c3440a887d08a256ea255d1d3233e612a253c0790f9d128e3a289ab093f1f6c03c8c41017a1f8a248d2d528a9122e110837506ad0aa623b82a888fb4764600874f0e9a4b4c8fd4445863253ba1e1c1f904a90e2e01b80331a3a2712184c8110fbe040499b42a98bce4632145c0370066549c4e24219881a58d41e141eb8e7258e2095d597144d02f605e8079025600f4576800c825701e401e80bd001a04ac35081148257021c01e80bd001a1cec03c948905de020c18381eb29022d2cb1b82e507d243ec09f86a12d5e1a3c3118471025608649048acc84331a8410c9209132a4cc48164219a40a5b349048bdc825758345358a7928865aa4a2689512d9a322c67e8a24817b086401e8ad100f202f4145840b14ee21744ab87f9129622244a88881077e0bcc49e8a990f960fa40418321071e27cc09f8a350b9204acb29830922be33140579835149a1684023930b097a1da4bfd412b8b9e102c53b82ef05e6020c04390fb15d607ac5cb858f015e60d4095812d1cee2932145c7cf0fa61cb43ed40ed802e03b210cc44505521cdc05e821902a23bcc8af878b12722bec49d8be900f208642228737055202f40a88ef307d21f2c1849661015e0b94145838b0f521b643ba90bd19750e2e49c8afb1276308c39b8ef30f960c2405782e505de0fa455a8f61064218941b680f3172e1644250849b04f654b40fc971a8517250c479893b17d201e439b8ef30f960c240578a791ba20b9404197fb0eea0a2c2988cbb0c42))) (q (q (ReplayFast.packedGroup 6 0x33ca095c62f0cce113ca80824719a206b49a281551fb203041d583e90f7a257c4b188cb106e23cc2b0812b1a11334666d83eb1fae21fc4408be912be1ea432fd5e9191d091e2278ad5153a437c51c865f048d260634d898119a1346e3d48ad49a1b2674773498188be12045db89809a13355c51449818c5e260417f4d058396289a679ca37222629e266dca6b14d24fac53c427f85fe1c9c13f4cd18d3618bc9254cc787ee0dc21d5c3dd075527ae4f58122998b1ad45d94bdd86322f72661cad5296e1ee265ad243275e0eba0e6c1a7039932969d584672b05325664783f72c22257a5d1d20b0bba2d6c079977d17462542644cad5146e299453c8bfd22f5318e6478ad49873299c9fe8ad497fb22545d388991102323c84294cc97c7257c44092b8974722045d14bdd877242e46764bb19cae10525d1d44d29992e5e35a87a296c71b7464a4b55844601aa5a2c2070db648aa5a0c87519b62a3258dc4b9097a14742a084f923052bf65af874f282e0aac129954895f3151446446e9a54e1ba257bc6a30f3d2bd622384dfac8a137a575c1b70c1d277e240845f096d27064d08a88889b1e14226461595362e1c554460f8c1e00f430a49ab8c12163a0bac03d02e926862ad899d8a8a150c54749958f162b4248fc5df123d24d672f8a9c925f18bc71b491f927624e44a18bb5190e23cc6a193130c32113c94a4919814605dc580491381d6450247cc54b1ab11906555854b0c8104f607583790b52538409e48cf861e0b8417283ac85cf227c33182e7094a1dc244fcbfd0cc5223e11b8b44900b151455547e386f64c223b0c6bb2612003235dc37706f61aea39ec1e72ed91aee533831914722a349828ad48d071e0419283230b0a0cf47fc466f8c622b22320c5770c81197e2bb830721be19067ec8d588c230304308811d23da3c92308caab03ce038c6ff97bf0c7224ca303d3ef1472220444c8b0c8c0b0f3c1819327084518061e783f719224bf44ab887511021fe419f93192571176e19b977c8b8b00f453645c391024bf22bdc1ef0f0a306434587330d7e45cc008456d94ee017453140bb8f861f140dd403b8b1e164c304860b017600ec00487371f05158e31892610cd2088c10d94a109e601aa2abcf0f0afd13560cb917c8997081c55744ab8de63df43b944a784461992251c3250fbd0d9634c923480f34f4403c429b9af60d6a0f5c5311c89054610f8b5680f31e3c49c8c8715f6250459a893b17d247245f493f10a86202403c90750efe11d41b240bd8e761f2a03dc62f2b1901e62a194ef0c5618b40b38073306d00f601e807900f6003457680bc818f50fc52940bd80f6054401e800d0d2a031c39786370d1602f40f59229162d091e743813883d700f403d800d018e1cbc0a8830700f23c0cb2980bd081e18dc34a868b045a0fa49aa824300fa521c71a943914361b4436c81eb1329054601e807b060e02f403c800d018e3c0c3978eab24e218dc350868b02a217220f5c1eb12a20bb20f5c88105350546a1c923b14361b42063c03d00f6003403c8eab018e02f40a881eb048d08fe11f936e88e72a2c5348a871bde28fa123c62f0d2a27bc5aa827e83d700f403d800d018e1a54745862f00f2171c2e79439319a055ca35806a82a300f41838f910019031e01e807b001a01e4063847303d61c940a887cf010a0c1c539824707d60c8409f90fb05723be45cb858f01e61e54b2d868d10fe08b41b9447380f600f400686a1018e01e423987cf0f961c940d880852d62509487d82b9096e18e4a5e868d04ce1e7a24fc6a31a6d11ce03d87d500f200f4a1293c108e6031c0428307001a127c87d813f2c6e2b1c9048a72893f1a843ea9637090218e425985ab2cb61e1c09c8897062e127c9178ac6893f29ac5378a79203e5112239c07b018e01e40f5429b9fae4dbc5294247ac6e482456341eb810a00f4006909f21b9031e063807b007a0c1c05e840e818f01ec01e800d017a01e40f587d280f701ec03c82470536031c01e899d0e6a13645fa8af72656056ca1c85db309e525a063c0bd018e58f4568829b14ee01ec03c885d12ae0a3c3fc843f93e628d214dc0c7017a01e414d8247087e5e6a14dc0c700f602f401e82472f361cd426c8bf5133a46a45a9815d02ca0e9c14d8934848f031c562421382c643ea063c07900f6031c109824688a32a2c165ca871bd62a02109c0c700f2084c165843f8e6a5ec449e42cb80f601e410980c705963bcc3e7872b0fb50b2e03c962b143e135416542ff8c5e1a4c3444213818e01ec01e82130e6a13645fa899d23522d4c0ae8165074e020414dcf471609084e03d807905360bfc063808504250a6e17f803d018e141403d80790f6a11c429585230a3a3bcc49e85c70b9e0fa43a2829b02ba176c280877505ee576c3c78941128a2ae459a87f91c4a434433d84292fc20b740e18c6c85ff00f403d80792782031c04280bd091e1ce45748db5059702f403c803d01022c9ca1c829d2b863da469f424785fe586c7794213b01e52ea083c5a10b1d031e06381070c6201e405e807b012e4edc14583e92ca606d45cb958d051e5932083c107018e01e405e807b012e4edc14581b5172e11c4b30878f12822cd410987070cee2d2431297f8842700f403d8079017a025c063828b036217242e784d30bb605ac9db8107036a) (ReplayFast.packedGroup 6 0xc8453c4dcf8d12560478a4dc1a4a63144648458d8b1a06dc8f24dbb819a156a6dad38b0f7136ce03b8aa89b5b121c6c990950a425a026d3c631154534eea608fd09a3b18bc8208d0fa94e1a3261aca6b075622047b14a019eda4e6c85f491588ca15cc02c86688dd3280401e8a1c80072fa45da85450f5a1ea42ac82b502ee13b467187ed00ae209c45589150006034c19d86e911b5000e00180a327c127de00180a131a247c4499c5110989158e71a8f8b1bfe3ebc2328563223118460e481710855126e2d4813d15b2560c9de84fd0bb10b8e915929a80ef01dc322837906ee04ac17185dd1d5628e424d81cb01fa15dc7ec88cf065618446ff95c10c6e18e4499947b2b8601a49a248cf94f60c84687449b85c6177403b864506ee04e46e68a9c85c701dc171849b119e072c30d88ed17d234ea467c2e3007a1f544678a8f319e2a8a467c69b0c8a0b8c24d90530e4a1f541bb87a90db21dcc3b885310c3223b445188cf0a8a27dc64b8637319e4a2471c96e10372550a4fbca8521062a52467c7ad076e16cc2db84bf027e35f4b54832b07660adc467449b80ee19141bc8a391d8628a2171c0770c8a0de41bb869b13ee28e401e87d50e4a28ac2a5849b12a2255464588f30afe186423885310d1e552c1718778893719141bc807714721c9434d8e990faa1ea451886d9180e126c3b849f780ee1a6c0e5861b11de322c7e18e1508e2301c4a3cac9007a2a8a03bc64506ee04ac3da813900ee0de41bb85dd0bc617a46e68a8f14524694535832b1bfe570431b8639128e34741ed921480ef1ed4322807706ee04e41bc869b28c21eb41db8c8f12be258c41b888111e64b7c31b871d0d1608b44fb84df075527de2d28c350c8a4e6c1bc837702561a6c4fb8cd5865600540718d1d0ae215bc99f84fd19a301942ec49f78656282c3458cd50902621c1ae80c101d627dcae940778c8a0ddc3da81390b4a30d49cd83790d36364c6e6848717124e0c29e87630d1e06dcb4680770c265ed4a308cd09af738545164d1da8f636b2668c69b0f525aa436c8c070c6e1c749da8d1c8fa3178c8e846459af65b347c086452bd21f446d385e914f621745f4887f19a1369e7c086452bd21f4454e8a6b1b4746945144cd19f0219143e885e91472345c53d47d18c8a271c7c083071a622b242f18aa28c8b271c34d86450fa22a2c53e8c9b144e072c30d88ed17d221745428d3114d11f468e68f810c8a1f442cf8a9c8fa31a6c3228da3176a232c47689510c3633443e88c9b1c1d334634d91cd0c8a334446589510f5a0edc19583591b4e326c69898689b5f301c38e948f0d9d369e5da88ed1a12039406d8a95141627da6d1d1cd138e19146688d7b1b460cac18389a101820d64b6683b71b7634226d1d1d114d535ee2cf91cc99a3167c54d4645ad9a19124fbcc070e3a3ee4b428fb68c8b04ac4e38f810aee27dc6b28645147248b45464645804e3344a318c931196289c4ae8d430a8619141944d659aca28da6bcca9d0c8228e2687c4df15aa2a7451c8d0f14f5359656a95e919a1356e162883299a30fdc3de895f1102322c6684cd58d121d8c25d4cd19e423872162cba722d504e634d8139193601246688d2b058a28e40e58cd51a77217453d8ac91a6318dc6ff4cd592aa23cc6988620858b1a6c64d8cd5144e28ac2f1916b0a8a4f244ae86d911460b145184cd58d36326c09581cb009234ec66a8a7e9a770fdc0e58d2d22d630343dd89c913162a7c5008d310c4223b447b8be90ff21ea493284290dca0b542314d318a62364a696c95f12ba258c4b288cb17d223cc3fc883927e21ea430d86212ee610a4275937d0bc617b42f78ce3139237f45214d2b946e2b545548d0d839633562f18df122d5334634d812b0272326c4a783071a3a33444a8895f2d522b5464785dd15d9334656388811196137c6688cd52d5229bc4bf8a7b137a27d451e8a2529f6343268ec69b180e18dc7ce8e35007d34360e5894b12ae2e9c3fc8f3d181a46cc21282fd05f20f4c23190f319e715247f94cd5affe22042bb84df077e21748d28cd512960c8482189b113d22e9c44491d1034630348644cd1944e2a348d28a68858b16cc31b871d22e104e666881392d9a28a209cc139060e334416296cd14710b1609585cb066e324c1fb895f12ba259446588810ff25b344d889e912e6289c5168a371a860b142ad4cdb805a2a12668c139060e172c7ec81cb0c3623ac5d38d59191e2a72665c1811a5504e60958ccb2d9a04e451c8a251452629c51b41398272137c66889f719b62b5453d89f306424adc44b4cdb8bd23c22668ca9b153a46945354ccb89be2604b0696e5234a5b94b06898131625b94b0689810f02150c2a489fd138a1f446fb91d112a217b42f788811ffd300e2f48c4716f246324cec5f32319260686f803d0b9734344ce8a7c89bf0fdc92243ab9fae5b441b842479f0a2a3a095c12b05fe1c9434d8981275218bc00c821b214a1d6475c86ef0e0e1be426f8b570db20de419696d70cce244c0d6c247035a030407783ab1b8e17742e58fda87570fdcaf496f9180620ca0d6c35d268a0edc0d68ca8825711c4095862f0d36260410d8667092a1e72095c9810436429437c86d90d364ea41bc862f16ae0cb466587d50eb20a8c11681ed20d2244c09541ad92ba25945f487f90f56)) (q (ReplayFast.packedGroup 6 0x145c8c29100812f004c007801111ea006cb1e878b007a280c01c97d7007e2384449802f00120c4449c8afb046e3f5c1fe83ff0642321c2f890ad0ebd018649c8afb046e250459a86790efe0dbc1b581a10c5619f48d387f501fa04047fc87df236e2cc201cc0110026003c01f80610cee2e7c4bc89fb003658f43c7819b12722bec01c809726de08ec11e8cf7190e2424aaa80130022003c01e8a0311c2224c98a81011ff24c4a01cc677173e006cb1e878b0d6225143fc8677173e418411080110026003c04b803900c209f413d837505ee46cc9b849798d3218bc3464677a4ae006cb1e878b12762fa43d48097003658f492b878b1212555401e8a032e12003c00880131c0e25143fc893915f6250459a893b04a200fc4708893005e018437287f30db620246719639268e27ec33b83232e9d19de3128917109e228c1059065173a236c19287df085e10c433d86770b6608f428c871883370044009800f033624fc01f800906232dbcaa1421185860c420cdc0110336006c108419b803658f44bc89092aaa00f4501854504a2004c008800f112600bc1c28b3906320c941918cdd0f1e24ec4a18bb5114630842ac85b70b6605bc21890750fce1f7c42088270ffa052c0698045037e066c0904b3980262ce400d963d1212555401e8a030a8a00440078cdd0f1e030449d8be916d6246c49b8545256d2dae009948b20c20884c22835c9673006cb1e8e0724ad25e60088013001e24dc4849555007a280c2a2801b2c7a004c008800f11c2224c3c5893b176a2fa4451802d0ab24fc442e87a90f5a0ad42768ce3107a335c97b84311265025e4849555007a280c00d963d0026004400788e1112600bc1f492570f1624ec5da8be91146025c49f85450f5a4fc470397ef0f5215641db83d120c213b46058ce307e60fd409f881123e21444c684097803658f44bc95430022004c007803f001232dcbe9809692f3004c008800f126e46fc1f483f307ea58e400d963d121255543c58939190e24ec4518be9007a280c2a580110026003c01f88e1112600bc030934713f617c44088c9120c225341db83d107a6302c671813f0b76139c3d4494d80362fb4b1e4909803658f43c58d770bba17a404b9542854f0e5476e82a7050923a62a28bba8e7f08dc3dd8d8712be1dfc484427f86de0dc4192832312f1070693f85f320ad006e39f801b038227ea0f5c5df11f1006e008800f002609fc00d803f0072495c47484f70d5a1ae448d926f2fae18943d4921f12a6113c49381eb096923a639f803d0026004400788e92a86280c2ef85ab0b4a498c9b8473f8022003c009827f0036555439f89fb0e12003c008801304fe1cfc4a689fa8e7f1a8439f494d91d2550caaa85e90cda1ee44af8b391b02253259cc8e92a8609fc0088013001e00fc01c8543127e169427b86ad1edd2536474954323a617a4008800f0026238444987b9191a257c6458583167223a4aa1827f0022004c007803f007218945cf86ad09ee16ac6a793708383004c0e048e98b3e004c00780111f5d09fe0098011001e09fc9a88b6a84ff0044009800f007e00e435995430c1e09fc2d295150972555420a8467129a23a45f98df51b2e59aa6fac0130022003c01c80090ad24d6474f93709b2f17242b780c12b965e3c6cb9256929b004c008800f04fe1acc01c803f0b4a5454aaa84bb0a622534aa1427faa860044009800f127e150c13f85ab26e2071caaa803d1be2280a13fc0110026003c01f80390d6648fc25d827f0a62003474c8a032aaa25364a6916a96d71acc0088013001e00fc0048b6b0b3e00342ca8e990c25071e07e9407038d37c62ef8d589b2f35c48304cd5910222642144c9587d24dba2dac94311e6186430d893b114638b45718537107e22dc80384c50b69320e67a8cdf216610aa5accc830f4119161bb86448ac7158c695800d03ce461c9ce85631a56079c8c3800d1aca04e45f745639aca2d642b18bef0d3637c25f7c7d921892d665ac8377198a590a5accb5926021f6456386a712052d665ac8abf26121a8c1bd879d17de1f625accb5919130dec9508c8399061e8a5accab50c4a299456a8a371aca072c64483851bea08b411d823d16b233545634b5986322b541fb8a1913c2268c554907b22d643b446d8c9516b2228c055906501f20f2c1e68841102a20240a584c10b7133568bb8ab50c4a19b4532831907ee37f466a83b71ece536c212889911fa21d4440834119ee030407985712b42164c6cb849900d60b0413d4dfd8826180ca254cd599aa120c8bb9257052e34fc5a34df59aca322451b8ad507ee52a4440889912be2c348b583b715522b1c8bb8cd508fe24dc69f97e5052e104c20a4cd58b1e164c30185ff142600246678e568ac735942cd8ad507ee158c1be95dd0d661e8a2b1cd650b363354563863118fe4e042b1846513ad335655f859b156a2b1c6fa832b22ee3e5c66a893701c637ee2b884fd1d6937d6527823724e635042ee88832a2e2cd4c0f4cd58b364eac8bb8cd5126d37c66b2859b0f4628dc56a8bef009237346c985dd0a6250125f7c69b06ee29945f7859b1d322b545c48dcd01e6177464a4bef86ee299418c8a37153637c43cc8d65007a2aa470a88dd110e4a4c5f74df18d3637c2644ca65063232226f8ce991ac9376e2d48a0e9acb359454d4dd9a6fe) (q (ReplayFast.packedGroup 6 0x1a1433247218e421c8c0074b1d963a299a773c70b2faa1d3248dca33152e03f448d4edd94b2299c52b85f328c5114e3f08453100d262635b89889d8f0cac1d94ebf84f61284256844c9d770c849248fd68f8325444a58881174e1f049f74df586420c6453c83dd14c90d3e75d832b010e0a5c72b83ad05e6284c75f835d06b245dc3c3834f044e37d431e859b00d23f5418384dc89eb1b4436b84f509b90d3e043832b22ee1e1c2c982271bea18f41a7806909ba3f5275fc32b1cae0a5c1d68a13081602d4077859b1f2e2d6c8bb96269d770cac75f835706b246c41d683b303623aec0074ebf86563b1c8d8829906ba1e1c31e807d016602d41d78ebf001e06e487a4ebf810a3afc20a4ec7875a0ecc74381b11426003c75fc60926ea1e642c84ebb816a05f407781690b3617fca584345868a323a759c7cb0f9a3b040dc800e988b3024622929e9d6315fc2c285df1f090d469d583510ade3abe27e85709d2f11ac4eb4c4f8c4a115422b80251b0215146248709189e207c86887b903be257445191f10b6602b42878ff095fb634c36f8afc9aeb35d418389b912f627c452c8a6114b6151453293e912a225544ab88cb11e61fe49aa8a230ab63fcc74581cb019a17842f2862119be47ec81e83d1085535d635798151aea0c1c776837714b22994533859f1d2e5054757807d08fe2d1c305858e9d5f1514c244e978c62297a6bac3071aea178c74a8a589aeb35d474ac3771dd935d66ba8e8ba6aa4132743c3b3075a06c420a4e858e124d7a45dd5470c32052c28388ba9cef443c8034e679cce45aa621cc431cee3a06206840b001d39de62187cf2a0a3996305800e9cbb178c6e34df981c201f26c7c3191b1d2c9e6fc8b2700f9330e6618abe9cb72b04528977f14f5395674b87a89ca311943334e3785326062716c6312f621bbc95d8fe30d9e1b4400795a71f2a2c9c0c594709c3f479c3d44e1d8c5641da595c46b165512ce240845d0965383693c8ad08b1b164c2c6858e935326a40074dfd8c5e1a5c6df4df5858e089a6dfce3923c935de31b84f5291e35da6d7cab70bc62a7a6cdd379131d1cce3988733001d098e34482630d210206243859680ff06e4758407d80fa020403f800e9b2f2b4c51a8aa714ee2a642f9854b27bd361e49d893917d22e9c3d494e7153535de35f86889a9f58bc49d8be91a3509d613a8ad50db2370c56942758fae1a7c38e86370ee21dcc17b8ad504ea35dc6a7427594f6137c19082751fa1353e38e869f0fae1dcc186806b15aa2b4c18582f70ee218dc367851b001e05543c7893b128a1fe46c38d4f075e0f749928a669a9f18dc38e86cf0da20ccc7ca8d4e9b0f0fa40da81ab084610a41e781cb14ce28e41ba80e51e2d35de27786ce9abf055c2e64d4f8c6e36ba4a4c94904f52c764c08a9d24d62c748ed4cb78e521c9c00749ad8be62aa23a0cbf509b217fc2e381810e6218dc7ad89ad22b61d025fdc4851f612fce5f48ae325f2201a5ddc63723ed2e7e5388d17145d2de634f824896e718dc7db4b6b953628a452b8a41192225d46cd4b39954a2a5c5308a33159a177c6df4b318c12182c243809b001d2626675898894072aecb878a4a93f70c84535494d845a361a49fd0eb208524de2a2944292373f045bc927e921313f447cc18d0bb123d650d86d691c322844a5489386ea011c35882212ce24ea41528cbf065e117cb53475f807a1d7c36886cf292a01a4a47475f807a1bd437b948f292a1b5a004c60b0c12002233bd4e3307d16d6232956a8afb00cc01a8d988a231ee416f87bc87ff1ac462a43fd9102207c3128bfa870f2a447fb8a6e8623586c3e6852d0f9d087627f856a838f28c447c8aa2812f28bc5608a93038e2a0a01fc56b0ade13fc2eb4039865605a472b84151815004e2cd84870d423734008cfd309ed003e48495550022004c007803f001208744fd402fae4a1562004c01b2c7a00e4beb80972aaa1e4c49c8afb174e250459a893b176a0044009800f007e2384449802f001208dc1fb94fb06e24ae43bf8781064a323c0ee87bb0cf617742be81a30e2a550c57185950fc210bc2cc8559127d09f611b809483bb316c38985150cf9025e004803d1406006cb1e80130022003c3c8893b012e152caa18545127e00fc5b74097803658f45b980130022003c04b891b0c4a495c46d8c230f6a00e4beb8893005e1fd459a827d1726302431282371b160c9419193331896145c21781dd0e3109f60098011001e006c04b891b0c4a00f4501925711b60c648308317184600e4beb915317d22ed44708893005e07e40fe827d127e357ca7e427d805a50c42ac84550c9624643d84097802600440078937003658f401c97d70022004c0078097127e1e2c49c8afb1276228c5f48bb5007a280c2a288e1112600bc01687ad0f522f5c0bb82b509da201c13e88f5046e3f5c1c3959f31a214442db427d8022004c0078097127e00f4501801b2c7a1e2c49d8be90f5a2ed401681770f520ad444988e10a8a2f5c2768ce3107a202445488a30c860e140d0d2f70862116a04bc09724ad066e38685b4812f025c01c801b002625341db819b079e07e4830948b29f9066e1e980392fae08dc00d963d0f1625043fa9231128623cc59a893b17d2004c008800f11c2224c017825506060be420c841f226a1dfc6c5867b0f52) (ReplayFast.packedGroup 6 0x25444ab88fd1b021fe48a98d8b189610942118517039246aa01cca4b047e2aec11b8acd29a600e41ce8e7d14c10e762e1936e8073534c5668acf149608fc55d8237141628444ec899b156218943a587130e2a270c530832b06f216341ce8aa51862397c61a9823194a0edc1ac83571e5a036c8d880391a43020c7434ca58a8a3fec3d685f912a20d5440a4c358656329492e458d8b561632618c6251f823ff44af8323064a22046c083711c42312a584d287068d2c062db85b302de10c45804a0b847e4cec43f8be92ee22b321cec39d001925362d58ef890e72154439930c847f43043ec803d047e0e145528acd129a2c244a88955191623cc4a48a970bbe152c2bf847114152c2664887ad14c20edc1bc938e941741cc52586190a6252f4b66846b14c22ac44e1c3cf063237724a6c949154a2b3454b85df0a96045c508899b150e253446a88ed1e4a348419e919b0c361864079810108e206f429889c31a86113c78694bc9387231c46588a112a216cc2db87ad09c6052c1e8910e929b2a1c5528acd142227644cd8bb50006268211fc5ab159a29d4336894d063632444a8895710ea22043fc89c3156205fc525914707d607ec11f49c3959a29d44a68c9112a221d44e187e314952536b668a6092931a8486c8c9d11f70424a9a468194161a04618489f8d423dec61f47c18d42121c61f868d0e0e25323d3c1b92d5d1d062d1817f001a414c25987410482003a2ebd4e30ad615bcacd84670bad1d9607492908ec7169477c47298392187a393c59b198912ce35c81e7028200f417a84b28b1b1f643d344b3807a24d4b1b8ac7159217a4584449387ee42ba17ac7d9210505060f385a5028109161fb8a6682c3288c74f8a568283079c351803d0f3a050412287d90e521c9c0b0424582821a8c3ce803d26121f643b1824504ce1a1c25d42458d46079c0a0879d007a1f643b184b30b1a1d9465b9073273a1a34122878720b601f4ab584992a55091635181e702821e7401e87d90ec612cc65b90730ac61c1c9ce85dd037206cc12297bf1dbd091626f87c12ef905060f39309273a1a8c3ce9073007a05041228161193a1a2c344822d04860994240807d007a1e742b187d905ea124c3ba86d924b63a4c7a28d3f09be227c7488c3514f5227e26f889f12a10bd603e94030ae10916242868f04ce12ec29e87d882c3282c007905d02c105060f386a30f3a4e74839803d010e091404d953302821e1450585630fb23e7c18588fb08223c5417a849912913c562b880c122de32d4bbe8951129621d45d3971118710586505863b0f0a188c01e86a30f3a1f648398563273a058482d85dd037203dca26920b2eee29ec78a8a9ca0e716a43f141e7801a079c830c37b1c91414e2d1810b261d32762c68c3e83cf41840068c9d03ce2bb4a998603196d079e01e81e720a6137ca26822d230e5aa44a8888106d53276829873d007a079c64e91868e7b00f439e5061a0a600f40f3963714622b1c542944d14be033c1a6505d8c06416e00b80852c31415e35187d91a6d414e00686a31a6e191401e87d89f8712046874f8d8f0a0cb47e14c41891a3e3257bc37b15ed02f63e78c41017a4136206800ea0970ecc72b829ca08f07e444742ef85de093281dc6a71d311cfe3368a3b14ce441c1fb873ea05b0fa43e7502586321802739c31907ee54625a2caf1079e2d144a84c51947239cc6288b06a047423455f501fa8be28e2809c1e11449403e3ce93030f413fde30494749fe328dc5838a8a9fb73f6c4a84f5d9eba28da3f8c3cf0fe13fae39a8737001d2d1e00c80170b3e11fc2c78593036e2d1a7edc8cb150a28c4551925314bd2dde1218b769fa718bc243858d20813f165368a69144a494c5294fc3865e559c6874fbfa51238140dc83110c1d3ede41b81209f5f217c3c14fad87d63aea7d2c5e314fd3e665218545147d3e56513854514553e4e54e854b15553e46c3f8a8c9f1f137c5358a2914ae61cc6474f8994b2151452a40bf817e01f2794ca571fd63ca4511472d801e183c3968b4a9f0b06e43e64805900a2a327c1d67d103d3df61bb835887fb47cc54f434ba89a21d41fe834a913f22041d542bf913e0afc332458d8b3e1a842438aed0a5a16327bdc59f218a1a8424387d90f861e8c2ca953102160df27bcc9f5137a01d2771d3b10f590fbe3548ee287db2fa445187ad0b6e0edc09f83b083bf18b446d81df0cf50eee1f683ef077654fa687cd0f0d113dde30d97cf0c313dae52b8feb0bd200f453342c383de5702140c62f06ee08841b2828105863daa7bacc7f158d3dbe072914a9ed7088495240118022163a6c9c59f0d5a364c24390690a4213da7b4c6af1a6d3d9612f897885cf18d411242bf85ce0afc1874f63861e1dd27adc32d1eb30cbc03e40df81be01f27a7c7cf0f9a39bc797c52d0c1d162e51381cb0b161f6444e803d11e62e1c53f4f2d86f25492790c6310dde412a152c6af054a3cb4256866683e7569472b81f306670ccc03e4f158aee26041f5864514ce0ee478a837b28013c562bb86069e1f16944814f098c62198c332925f134a32f69ab85270da116d619b8ab71e120cdc55b86310aaa509c51c917718fe0ccc03e84650b6a198c65e92610c82174c26d92509e1318c48bb8c7f20da0ccc232807c9df31e8c3d086b30fb13bce00c8015310e))))) (q (q (q (ReplayFast.packedGroup 6 0x5dec36c8029165e0bb44ab87f90c2a254444084730cee18c4a268e1303f2199c2278d432e9a2554479834d01820f842ea92610dea117c00480870e6e137436b8787052a0bac01d83350fa6126408485dd24ee04d230aca47253229c2004c0090c2a1f4c20792710356063a30ac735051e006a2c5c6ad0c621e1c152863106620ccc22f906c894b0024674801a82372cbc2cf85ab0d5a00a415292610dde1b64318837d12362ce43cf811b143e41b422784a5092a117c03e833302b21ecc1d783b70b16350c5da88cb11da25443d48b810c291ece36c83e90f8a1f1cade852f0d8a0ecc1db858b1a86231c4658afb12a21eccaf9411ba89a046a5c0c1cb146d2dae4a8885b1ab92cbe3568f0e963b2cbc088491b96d62a5a197c7af152d0a96318832f06ee0884152432f98fe0cb4197807d24c2246c075846513c716942b8491b9cfa00a463f832b062e1bbc36c8879023711cc33b891b023629e455f8a371a820facb78411b86061ea469d895114da29c4512885b1102151411b8d5d06de046c2ad491b947a293c47ac3eb2a72288243ccacd14ea54a451947af95362a4c8d68a6a8e832a2c5349539144d19de46388cb15f625448ba87a91a8115ee71a8f9700f9017602e8ace835b137c91e80e10f525a544a8895711021fe499d87092a3e29c20c9cc8b23b5055e56a8a7915364f7c51b40e1957e35046c2902280bb246c55240298dee00f40c5805d0326055c070802882af1bdc0c5805d032603843188e350d2a055c01e86ef24c21bd436c87d921c21e74b34807d065a086cb6b8cbf092a410438386bf0359064e0c9805d0c6238d47c5807d08be5a420c9c7410af601740c592610db2370c0c940e18c6219dc0704193832611ac74747418af600f402e818b0dee1b640ab8e0115a629dcae894508af700f402e86ef03161bdc56a8ad114f25a240ea8abf1fba055caf441d595aa52dc5d541578c62055c26d89e3091a5aac7d495aa82af18c4070c7871f163d6202ec03d031621e402e80e11a7e2b4202ec05d0dee538c8c140e1807a062c36c80e11b8659fa070c6f700ba538c43c86f526f603842bd93ca81c31bdc0c5805d0cee538c930807d01c21d0a02ec18b0db2334c3a0815715a229dc5318a8900ba28d20abc6310db200f40c5874110f21a540ab962103aa29ec5468a3900ba299a0eac1472d8e329452987a9019e254446588750ac2557c6c741578dde00f443c87f703161b643a0859f02ae1ebc11681d48fef1f645c147af95aa57a4b4487bd1b0a57ca0eac1d514f62a3451c8a670fee2a720eac7a912a222040ea85e914d610041d541d58f522554479894b174e25440ea8b8128b23eaa0abc03d10f218c437b818b0d2a23d436c87410482006c930815729021c1c35f85cf0bba2c743dc895f12ba232c5f487a90f5d0176067805c8e83334c43c86ef03161d0401e8ddd1c371f648604ddd807a59fa47ac4d90e6223d460c474199a621e401e86ef0316190c6ee8e1b13462b544f08ad114f22a2c3a0831b2bd22a6cb4490190f79386e01e86ef1c42386c5694e218db2062c3d4894b174e1bd437b937b0c62388453b8fa3007a1774b94828f1cbf4e144f74e21807a1bbc70dc7d915ed37769aa8a6299a71b646698dc314c9334e01e88790316334c69fd62114f22b54b44878f12722e9c57d87bb1fae1c1c116957e99a71b647274879807a1bbc0c5887919a629c455f912f14b9334e66986d92ef6382a669d3ff15a921e601e86ef03161b6443c8acd159e2b2c53a8a610052507c0f0894b0d5e0bd45d395df2d7d21e6669803d031600345688ad314ee2af4531870910f1334e01e818b0dee1b64a71918315a22b4c53b8abd14c61c24669941e82b7056c03e4ca5a026288a33bc4db08ca19da0eaca6914aa2a347c881d49703295c54e8a6b080207561e28f068317062c5c083068317062c2ee86d903aa32943d4894b174e00f456996c50f79329670081d4970349840ae86f71701075670486ef031649840ae86f7159a2b440ea8a8b1703538c2e684db09930ccc63f41d593c200f456a8a65134617740b581d50f1e24e44a18ba715f623cc9e283190c36186426a90b283ab177450c89e1007a2b544d1816b0f1e25143fc893915f62e9c49d8c2707ee0c646d893c526de2e04212836703aa070c867418ba4c205740c5962d1c6d062e930815d179a0ccc37b8b27099201f402c818b1d11132659384d90b9e06040b2806b099201f2636c54318090cce198833293df003c39889ee979f15dc2ef8bcf2bbd30c6aae9588915b22b423d40e781ce174c2b74bcf807a2a92505c5a90f45170e18c862520fd096611b825880734d5401c423f90da09a201cca4b047e2aec6188ab1159a170c1f983f507d200e45058237138629841bc832b18da1eb41db8bcf06ad31b63da8a1113b225446c08e1b1896145c6364c318b860fcc1fa8acd007200f45528a4b14160e1411f8abb142227644cd8e7d14c20f3c18c94571922384c06089511296080c0fd914110ea2284543854520e2032440f862b31b21f94420881509824bda2e1cacd149608fc55d82370b860e7453045c3959a00e401e8a0b149608fc55d8a1113b2266c1bc8e7d06562ac461893ab275a0d6479685c298630cac01e806709c216341db835906ae170e06d91b12a05163631282370f5a) (ReplayFast.packedGroup 6 0x29c411b8a7b09be3b7a707c53914de534453d8a711c1e28f411b859b09be3b6462584712a2e164c2ee80f31dbf62246474ed9921e2cd444389611d1f0dc48428c8e9c1f166c53c8a7b174733145d14539801a29b429c8a7b1c1e34345124e0f801a14e453d8a6914da15145388a6f0c4a383c2f19355068a28f4529979d19361acc53a4e0f94d629c4534800d14da14e453d85f3191e29e453d8a6f12fe27d459c4b758bbe026604c93e88a7300345368a6914f215145388a6f0c4a25fc4fa89bd1c1e14e474787d514ea50dcc29921f12a2254c4aa895708aa23f46c0892711e61fe45af8ed9182228f4c3c830303fa1c34385823719ea62545ba8c4a9db316ac2cf8a2514d6072c5c34e8f8f421e7c2d5859f0d66289453598530396177c8944e0f801a29b45348a6f14e214e41bb8e0f147914e653c800d14da294cbbe85391c69383e5378a790a8a18944bf89f5137a0de451282371d1623bc4a88e0f1b0a614a745c8cb10b60d547f9855b261a03344044ddd9bba29e2744c77f0ce60dba71aca7114ea190c53c9437079e2bc45a28dd712a2254c4ab8a3d11fa21d46c089270ff24d54c6983cf066e25fc4fa89bd144a2c34900944d07ea3cdc49e8cd315c533a61008ce9243538be5d38ed88b8b17b42f085c514f5126e2cf87a314a629d45378c11147a08dc53c9437188a2414102870d1c56126c25795829c570c0c4bf89bd144a4fa44a989571c4b249c3fc8e219c8a0714a894e038b3e304402486a1090e00426eec97f0a8a156c3d681770ab21ea427689f5056a338c6c7ccd7107a16cc21880729187579c539445b94de29e42a28559089e00b44bf89f5137a1eb43d482b502ee1b6427680570cc622ac31a863308b639f404e80051c1e462c57e40738a8a16dc2d989f7029601cc262453994d215143a289511296255446588a111e600b42ac84571b0a16dc2d980a102de4b2430c814b0a0e14e446188429b0b178c2ef8a7b1d8629aa6bec0c1017d35d63c7893b17d25c1c9f94d49a9065eda69fc5ef3001000e5da8003005934ee18f80c9068533a63be87812125334e69e864f0c9a08042294cc3860633d496a849110222d8c7224ca58c7218ec0594c59836e553a4f5c9eb0ab52c0686898ca95fb00845804813a156204a02ac05515f92dce3da8f8e9673484ca3749cb8efe316249ec6251dcd24660108918920b189448246419d3e1902488c1b312211d8601e8760823f1cbc08f47b382be3b7a3a6c71d16e504e6322813882d3380c19940e38e5e35f203ec0e300f905660ac807c82a7054c03e415f82be01f206ec0dd00f9036e06d807c82cb059403e40b7816e01f205ac0b500f9027604e807c802f005c0b44111802e044200ac01502d1043e00a810e8ceb120c2d085948ce328cc5109189144916f60678c52866b52dc08487ba83470a945688abf0f6600a45548a8b0a8a1bbc56686d90f1625044a1892711e6068c1f28bd70e9a1c1ca5b893d0bba5c920ead4b70e0e5c8a0d1c6ef159a0a945688abf0f662a2c3c58939174e2504493802924c205ac36c81d503461d3c383833507d25c8a19ac6ef159a2afc4a089270db21d3c385870d128a1fe449c8afb24c228644f089a302d610a4211833514ca0f2c4e58cf6866b00a455487b3151615143188dff16722afa0d1c6d90dde49840b5802915a22b343c58941124e24e45d381d515f62aa42a28a1913c2268c19a870b23f616f42ee81a5034619c433a83708ce33c041f48b3912722bec4a08b35127638ac318867111b60c64641cdff14c90cd63778acd143227844d1926102d6190c36c8ad100522aa41808809066a47ec2f286ef159a28644f089a324c205ac32186d915a200a4554830110120cd48fd85bd8f16250c47992c8866b1e2c4a089270e9a22a449d88a30a8a394c28385091c4a18b431585bd08b61f940508cae83ab2b345548a1913c2268c56a94b703aa47e419a874e967324e457d8941166a29e46ec8d230cea19c4bab47b38336166474b926087cb15142748bd6833700a480d82a51536066c51b8aa90a9635244ca419b854a2b44014901b0dde2aa454d854b159a2afc50c89e1134649840b586d90f2624e45d38afb190e45ac98985f11e4a0cf423a83e50336169c74b419b955224e4643931308ea17c44a0892712762ed42a58a1913c22a2c0cd847c8cef17d4c6442a58c621b6401482a5001219dc15487b3151629fc53e87a90bbe255447998a112eb355c51347b38f66406c3d48951119662842e58f6b160e28a47b58b070bbe28aa3d9c7b30f52299454d98a1317d1ece2e5895111961ecc53298a11fe120ee01c8b388f67255447998a10f663a2a154c67700121abc152802924c205ac37798150552268c56689e1143229945548a8b146e151492988d1176a20ec3fc88ed1702349446486210346178429b91fb1905246e83d8cc2855300a433b80090d5e605415286ef0db218c415487b31aea1ea44ba94328f671abc3d489511196453c7ca87f103f238bc33342a980121abcc0a86d9054a19dc5a387a912ae1fe415484c914d119de2c580088c2b37c4511458b8d5e3c3a19ac3fb23f50a5601c8a32835b172c55495f3146e4bb454d411b846e0e72084c3f715a9002637780090db2162c0d6403b8fb25c72004c58b02361ab437782a50f460df401c96ef2d82)) (q (ReplayFast.packedGroup 6 0x3e1c17c8ac50d3620d40f38ac912d228c474f8a950b361e8c0a0807706f926460b280be92d30be456288351f0e079c56483f70d3641cc5058a4906f2297c0a3931b004e324c8b587bd152a2a8c2ee8c412a2e5efc0b282b8906b0be45628f8703ce2b2409c8e9d2db62a8c3f1c2c512951dc603b8a5e83cf3e1c17c8ac50d361b643ea8771017a1f8c0f38a5f194654a451840bd8faa02f428f8eb2891f0c1421442f99dce1e3c49c8ba715f6105c4c882f915920fdc6498f3d191e5c243dd8c0d152a177471a82cd05ba003c1b8848f1ce10be620b83850f1e250c4798939190e24ec4518be91dce00f455187ad2ee60ad41e982f9152a177c2a58f250c3616dc41a8e7685f300f43c7893b17d22a8c3d683d3082e3e1c4c88cb7128a1fe44a188f31dce1b644b485dd0bc217943e98e3507d229cc0e584290c420bdc17c85310eea1a7c5244a7392d21e3c49d8be90f5a3e1c20b8991196e0edc7038a5f06561774a569541091e28c434e8dce92d3105c01e8aa31c0e297c195878f12762fa43d683d3076e3e1c4c88cb7128623cc49c8afb174e228c77386190c36358429881c3083628c4539800f1db21414247852f1c6a373c25f869f0b6629243c0896894e73b9c1668e571c6a04fc28385b893233c2454a8a731462042c042878f12722e9c7c38f0d159226446478aa30bba2f54246821294e73c2454a81910f1e25143fc894311e624e45d38ee71f0e27cc0e58a731e1a2b241fb8c2d2e1210a43dd82d51c693c363928b2c9e131e3c49c8ba71276228c5f48c93159200f455185df0a96381cb5487ad0b6e297c195840d076e4bba4c8c5e31272250c60b8ba711e63b6c8638ee71e7a2642773c6e5155d3b7e29485230b8d3b662ee800f0c1256da4c8c5111c6925c62a594290afd132e30185ff001d079e0f38a49078a0c6c2658e1283cf3e1c1c289711592629c54a8ed915462e8c0f34971807a2a8c7c387d50d6a0f1418d83851db22a5401e8aa30f5a25447c386d90a96207c31195db0e4a26443b9822d05ee5e544b84ed99f0e1ad41c28ed914623ed4542859b1d322e8c5644ed990a63e1a769c84325ed3a7601e800d02720c1c0f38e4b828e009a47dc5930b1e042c47d8dbe9c6b2abc373887c8bfb17f49fc4e0f976a26826c2cd85035e00526c2d765035e005a4b6c6190c3613ac4b64cf98e161d1c89991a098b7316c3899310993b1a640ba4beb8f162fac7a04b3d863210222fcc5f907f61ef219cc62518462fa446d8c0906721eaa29cc47126250b4e4d788ec804f009c3508b3d004e29e429c82d30b7b18bc64e42d3944a1f8c1698a69004e50dc2de8e0314a514e659e853914492cf60138b3d2d9a294a59eca7906320cdc3f18a7505a629a44fa89bd167a29bca1b977b15e2314c709895115fe232cbac8949004d2cf6013862f06320cdc1698a692ef61eb4709895103f2232c3338665089e1b6459e85a32eb12cf616987e3066e5dec3d689570ff2254c4938a691ae2034418c8e1314ea25fc4de817f147a080c181860519ea0fcc81e8e448fc7009c34d8a7919f21f8c0958a531d322cf453d8a2502fe409451e47e394f2009c3f1807714a51f8e0138b3d144a29bc67c8a7913861f8c51e4cf98b56289459eca7905a629a4013807731750b4e01382d30bb718bc34a85a529210b4e6c28a792ef6294c5378e0f144a009c4bf89bd0bb625444aa895710ea23cc3fc8b3d161a0b4ca268cf909be0fd479b8209007a54545368a7503d640f45358cef0bba373229cc53914d538ae1be89c69c1f009c8398a3d1b0a294c53c89c31ae246bc5374d85804e5b346c241bf87ea06fc2144d859b0a4e6c0138e0f14ea01dc53c4e0f944a009c3a28539002629aa6c2c9c7004d230e7ce807c8b8b16a4a05445b8b4a392a0efc6a11939009e461800d14da383c71588ef1916009c2cf8a6b0bbe59ba013c8c314d2383c512800d14da151471588ef1196156422792531f8a23dc3fc88ed17d2360442d8a711b0a072c01386ad0c861e8c608939b147a12e453c845b046e0c0c66f84710f5a17142f282551ef2077c1e8954c9c57230c0068a6d1b0a383c51281cb12fe26f430d86210bca29e471588d111961fe44a893f10f5a0f447694e2b918600345368e0f144a072c534861b0bbe29ac3108531004e1ab42a28fc50ab2113c5004e0f804e4d547078e7d14a5383e01386ad1186003419b8a7300123c226c2c8c3001a29b4534897f13ea26f453a8d8514f2383c08b8a0714f6323c001895c9c1f230c512800d14da009c6c286ad1c1e167c74c8e9d14f5383e4618a69144a00345368d85245a29aa2a0c6ad18a90b9e23584fb0a823154335806905cd230e01388c31c1e16944d9846b0d5a4e6c58d48c3804e11ac4614e0f94a629e40138ddba35e35c229cce9f14f600f40f58a6c835318cc03e4027804e14e4a8a81a90a7229bc71a929d14a506a601381a92a2a14e224dcfb712a106a66ed8a2514ea29c45378a3d0a7229e471a93e927a608dc4a8837910b6126c6ae80410351376e5388a75147a045c537823714f24fa4a1b8c4512a608141688e2a804f383c5378a7b0a72376c51e802714e208dc5358a7b0bd225fc4fa88811b025d0c76c94fb020604047fc8c4a8d071a0c1b74ddb94d6376c74f8a24804f29ec707802714d52e8e2cd8ba29db3) (q (ReplayFast.packedGroup 6 0x28c24cbcb231586307c08b899703961c1c310861b0e921d1c2ee87a90fa6255c1f487f90851265e47b87f91462265c4f98026932f2b0c3ca8b23183e00f438688ef11da2fa455193e9155e324452f87a90dc61b8445188cb141a265c38583851ade2a546b68a850a8a4fc4016855910fa338c2f28d8e9adf00f45518c418bbe071a5b4cc67146107c66b787070f2a3104243868f0d1207c45b488351b9e28c25b4c33308160ba41da976516d135be5618c6794be32444aa895711e61fe438383cf0396558c21583e90e92319c3e94d6d86562f942cd878706a2166c0d485710cb60d7268cc0f3027e02fa591cac3158e35b45918d191ade29241fb86049adf1e54bc08a5e9adb2c8c1bd968b261234662d58b229893152c54a4b2394625a2c3da87d91d3e431454a4579852a2a9454b85791c291d9652c8a231c2a35bc591413d86f216a409e8764983f426c560479595861ab4b1b86a1158e5a2c3838ac915721c3438586a115721ae452486ad155e4fa44a888fd22a6255c3fc8953124e360442d95db243e113c506899713aa08dc33d84711c8a0c0c661825b0a620fa402087cd0f2a12d25f0d4b7157d1cfe39f853b07d22f845934bf98d2a40e25f9c71d0da12cfe22a8650938f037c05f4915a2de32d2299c35f04462fe42b8835908ca3d6a1afc35b0a660d7a42ace851b063122173c46b0d5a169425e84b90a3a0b9a2fbc70f0bee309239fd78f0a76134c37885d10b9a0f8c0b2467186664f2a299c785122a3d6a0d4c63503510e062ef90311e490bf62f085330c3104663c48381070a1e3c49d8939128a04646138afb0ff200f467384df028e3b240fc9809045a0bdcbd1817504f1046649d8c2719ce07e449c8afb0afa0e14a2683b906822e2c4a287f90f120e041f58d1519da3b24c04809f02e6046411682f7145619c413c86a50d62585c516862529ba38742a2902e83df121c31786970d1a343c0f78b3e84ff43642d0810b1bfa163a07cc0f914c907763e587cd081620d207cca3b0c2a298c4e38a5d046e288c4f8897b13721e3c49d89411272251459a8ba715f61fe4bbf8a5304fe296401e8a67048a215439f81dd25b6297cb8482fd06e21c1c64780f90bba2fcc7168a5a84ff24e46438afb14c608dc4f8897b183e295c07e854b25e203ec13f4c1f94c634645318941166a24e457d8c1f01e608dc6b6836b0efe19ec23885969adb0fa4122828b14bd307e11b837106de0fa4122877f1a323c046c549c78c2a298c60f878f12722e9c4e3916b14cd271e511861514c6307c6b6878f1be2295c68c8a231476297c39786371e060fa44e34df19272321c07e854b25e2386493f84710bba299c6f883e91e06297a6f8c0fd06e208b49a38a5e9adb18545e88a62938f43f44e34c1f94b218545318a3b007a299c42a8245144629644e387450f2624e452f8afb174e00f4533866d13e226e431b8787062e3cfc9798cd8938f307c530461586fa288c4e3861497570c1c01349c78d42271c3d18a550b3e295c7b5922c8c2b0df45118d6d001a29647c486151eda37c452b461594ba0df45118a3b0c2a295c2cf8baa8c2b35b40068f890c2a29626b6ca3b14ba0df451189b30b4a2eae52d823712f626e43d186b314c20c0c53293e9188a1b6c4a98957040a0b4471248558f6a09145d5473f8f6a1cfa0cbc745150a292430283cf15461eb44ab87f91ada065c4a88875129615144ea8a0d132e072418c8d711876215440e80c903f618ac1e798d90fc2131cafb4c9f993e5f1274dc3f72d165b744af88811b022ae47148a489cef3e5c06d4e3586320fdc8c98aee966f18dcb7f4a7383120ec215ec2bd07611cfe39f8a5c928f0424aee44c78e1a131a446cabf149e189459b48618db63a42142d1c51d76236c40f881d047a08ec44b888d12a221c4676838d15de0d040b982850dc221822faca2b019e29fa2c1c72b05f341343e741e785f22b140f38a31155e160c52f89c326aa29222c1c2f9158a079c51885ab1f0e1accbc041e785f22b147c381e7150a545456481170396160c2fa85e3154617742d290fe8beb0be45628f872a2a3a6c564458385f22b147c381e7150a54545648e9f1529079e17c8ac50b062b240f38555001a3434551458385f22b147c387d503ce15540068aa30a8a3ae454a89471ab10be673b82f881f7152c2fa80fb0b050be67328e3503ce576c17c878d12822cd4868893b14e62b2401e8aa3132e3e1c3a28a3100063b645424e359dce01b403780711c693c2621582f70eed3b660f3878d12762fa45398ac9007a2a8caed89971dce1dc46488bed2d522a5452f83b706563b64ac295831cae13f40c085d89db320d4a3e828f001d3a769898a949cef29cc564803d154635842f28a73159200f45518e65132e3b9c7c38745039635843c785e11286251471a88f30ff201bc310937d22c139c61ba876494e70be43c58939174e4b6c49d8be91dce508c79e8a729ccb0f4c5f64a73a7e238d2252c7d51f7a3fdc25249478bd2177c4a3496986c2236a3b8c5df127624e44a18be9190e23cc3d682b50ee120d63048e648ee3228c2a585831cf2186cbb988db0b6e06540548ce3071255ba17ccab903cf3e1c0f3872515921c1c1fb87bb12ba2fa4b6d8f8705f201dc56241e785f22b147c381e7159220d4551916b12ba2fa46488770906b) (ReplayFast.packedGroup 6 0x167c8628d9d0ac62db4141901f191e0fdc0e58d2c80bb25347ec80e1032626ec350893500ba5ebc24c8e9f132e3fec060901f06560edc1bc8358937725347ec80e1032626ec5b68935191e3a7c4af8963203e232c64588f30b5621da4ddc94d1fb203840c996cd1a56265c6988b232b5d265ea309852929b1f640708193001a0c1c35096cd0a564314772894d162e2c8a1fec3fd145a3544548494d8326244c183802709be32a44ae896517d21fe443083bf2ae9244e51b810915361eec07e895f038222045548d17175501760c98039159a47440138913164601741a783b71ff50176006803900b9244e0c98abb14961d2c55848cfae861c541fc8e748f4b1ea470f894b114216dc36d87a912962e9c4a888cb0f721ef4288870f033a2b8c45b87a509ca115426247a5a43e157c0508d3c850736bc14185e320f6484c5504499926a3f645048ded0b9625745f4895f1196156c54593e915010a0e2f18aa483c31ab40048288832f065c55040e181c2126435681930c2a0df40f08027060e0a0c14482a50fb24f8a144c631119d0a0e24c80490506064a070c4990092064c0708b230512003418387a5004e137c579895f12ca22043fc89132dda0efc9fd49139466345c54b42898326038424c804905123a6c3d2c6ad0c5e36b2144c19301c20a2455185f315290176a69805c851303840c98499191e257c6458a851462354454a428396461ab43ec908b0b963f6414440e18d5a03842958c7e81c318c400486ad0cca198c111821b0f4a11a4035845f2b9e03849d581591815038631880090326009c14180e10da21c1c6fb47a5801a4d5cb7e4283804e064c14180e1077e1e9499d8be710fd1e961df89bb148e1c246fb44998d5a126431889132d9a002400686650cc611a422f87a5183e497c490ca17010e4d5a489ce1b093218c43568009001a233e33289a50cc632f436a48779a86113c30c961323190a263dc8b110f72257c4b18c8b11e6342430d86190afe14c423884b7089e15646824259a4be198c9ab846908be021c50b8c1e832709643568289159218c40c9866503f2198c22f846900762b5443b8a67134a451c0138307183d21de12c8ac90c621ab40c986630d07117c7ad8786832709641448ac900761b6400480291c362b5440280490f52364c4a88a9d1fb2064a144c2590d5a0a2453386830b4a11ac4d9891327361bfc25e8eb70a7e2d52341c2590512299c73e82590512299c095800d100a2aac56a8a8d15821d143568049147235e4871859f0d06156c2ac80c1089e1efc50084b90a7e11fc9d593450446086c03581592aa11a0e0e58ad5143a269c5da88cb11da254430d862127e21eb468d85e107a246148b0428995aa09641e78289192225445a08a390632265a144cddb15a909661448a670d06233c2d289210d662b541e78ab715821894528820718762ebc43b844f0fea2cd412c8de70082491a490c8cf0b4a2adc3418ac114a20a245338acf0606360a467ca51156e0a245338ad5151a28744d389e51005220e6c793e89007081c1e78c9126c6384c4a886e7063e0c7443a8b0927111a0e3508289159218dc3c38147004e45dc7e1833285130a2456486a1162e14aeb328f5a85132adc5288ac10c4a0a241958e5b046e220c3fa8b350cf6362c28b86830a56233a341c4711eb610b42bb859f1dea164c23c81b71166333c401811706f2010c6308d5d159d0a2656082890d0624848718ad49243248414486830b3e3be4564835186a20d3a490cab715821894528823705121a0c51c8a1d134e2794546800d100a3eb40138ad51d1625443d68ac9076e0d3a341c59f06f23be2144c2890a570de44a64289953a29445608237156e28744d389e5009228e40e580fd1af200342d28ad5119e1a0c567852b0a6214fc29e93ab05120fa41b88b0311090a2683383ad075e175c1448163001d14ae359800d0b4a49649dc84bb08ce021cae78edf0a564eaca8d8e871992538a341c0fd046e0c0c36d8683188a24144908895040a1c347104dcf89f212d26c7cfc912a11a0e5b08afb190e1074341453381d214ca6c1c237040e170c8744c8581ba15ba620c32b0af60a645858e36983f1b4436a852709b92ee603485012175265e2d586ad1d3232143568e99079e2b2479081f91c251e56045802689332b2470d85ab141e3a6a097c6ad08d62f94097899882f705ec0f88a94839b0edc831417b983e05ec01e9355038e177c6c18a2a82f729244cb8c412d9a2b1c3ca8d8f02f61b64b1b8a5f150a18bc5dc417b83e231046c789972d9a16ac5638ac30f2a1c1c6e78aaf1be218bc820948120d6568c78d8499026a05ec0e64df1958e307c3d48951119607c44cb87950e0e2abc3179041290241ac2428481089e350c23990e71ade287c19980f69b9f2d14b668a5e9b1f2b1c56189970bb65b345578b4514bd360e01e81eb154535be04380830c1e5a0a6b6c3330f0d321673e8a669883307c01e8aa3183e00f46204c6780fa0d620f8c79503e2364260fcb2315912da65988aec83e3265c5618b2315922da41bd83791492297c56381f12f2a18125b4cac316462b2460f8b69158d307e7018997958e2ae45618b23183e1e544cb8a5f18ce28c46428a0b06f629245a28d71235e2aba642cb231586307c01e899714be319c5189355032d265e3ca8997190a)))) (q (q (ReplayFast.packedGroup 6 0x48c31b825117765b6418442578e3a27c450c81230c6e01c4037806d009e012c026880501b228244dd842104ae2aae1168bba88430edc048808f10b21fd4895889b13ea3b841f4842094130134027806d00de01c40258123100a036450c8c0717762d3c223822d0666095c4fa912b10b126ee026804f00da01bc038804b0246201406c871d13e2286431b89bb045a095c42c912b13ea0ecc5a786d11e8e05746bb4257840e024404682569377048c5dd490183f228644f88091011e0f3c21591dd113120163778b568ec31e345c890d68e4f1b443b984ab05c20c3a091c1230d422852091c78d12821fd434b82510122023414f825b21ae08b40fc81230f2224e45d38afb0ec20d741db87268ec318dc1958f5b13ea12049a3908114391c9e3c68c1531511aee22e85708d2318dc3484123a1ae1a5c128829f009a013c036806f00e2012c09180d88d231234348858f18b2164a091c0c1011a023c3c8893b12862ed4610812313d203a44fc86bb0c96158235dc09101261a744dd8a108cb32aa479a8a9a8b6b064c0d044a78c62129a118d1a70462312c28b8478894718dc95a402b8056186a24fc6310052280462a43e1a9c62822186c7ad0f520f4c372880c8327064c622830d07c21a8c9a143e187c22b240c9849f0b162ada24fc30d159e2b04312849f07c215544d389e515aa1b6c2da8aab1f263f644418e1f2886487c2188b8503b2128c45245b5861a2b3c56a86db1582189424f83e1188a064c0a8856b089e19344808c210b6a1f6478e45b587c231142b780c1153a565c51c449f861a064c1f082f58d720bd21f0c3e1188a064c35d87a287c31ae40c9430d988a064c1868a8d0ec2201432c8c51198a299a186cac903262b5435a874504a2269c4f2830d1556196451c83e1093e072c53380c3079e324400e894b12ae137c1f983190ff2384c2158cfb060a16d4435886d04024a9c8328d888cb3064c6228c88893f2b541f08d7114cd0f860c987271af10c360c98c4502a215bc060865914f6597c26984db061a28e40e58bdd14ce0ddc24f430d95b2039c06e83e11e8e01ac18697f68cb331140c98659191228e232cc151188a15bc0c98c45022e03040a88ad5198a45dc533916f164e0f3c2e68c3909b6309c6b688970cb239a2622c5a503262a342cf85ab130231445338c45001a35e2622c13920ad2fcebb28596973318945484ae593ba267c5724b978c625c0a3d3ce390f4d2d5e31b8bf285af219416b4703807a2722219c43321a519be3fe87ff107a201c27384ed25ee157a303d1c91f963572114c78b12762ed45898bd731aa4a120a8c03d02a22adc0c98607159e19bc56a86db04522b642d4907314ce2b045ab88fd285e113c381857096af00f40a88ab70c0e2b3c337822915b2299c56a86db278d08a601e860702a219bca7185af0dd208a2150c5a51dd508a655b8acf14722b540c987d90452374c54e422983961b6c150819304a2279407e908f14f608a45338aef18a64a046b5895112a6032c29a853707ea23f4440892725891cf63ec845a8cdf19bc01e800d060e29ec30384df151a064c82b92328cdf00f40c985ab0ec1181e01e81930c0e003409c87610b561cf2303c03d0ba62b540c985a5093e0dec1bb8a3914ce072c1e7866f0c0e2a745ab84df00392d5e1e7833316460fa400e4b23a9c6274c9218a1316b5181e2e985a5007a064ca71849f06f60ddc3378ad514ce0f3c51c8577211e181c53d83e906661e1c92181650c7e2b22337c45d281615c224fc03d032616945cb441982ca0eca0a8c03d093e10640a88ad4883300f40ba8b230325054601e866f02a200f424f841916ae003456494e30052087c02d4b57807a068220cc03d032606820a8c03d093e2b040a88ad316ae299c88894e3151a1e3c49d8941176a2fa43fa8dd11902016c3318a5103f2113c11b825517da15643c084192269054601e819302a200325abc03d066e127c1e78b57001a2ebc5694b57807a174c0a88b57032607e49a48ad2893f00f424f8ad317322ebe5338bab9c0e2b5224fc03d032618bc3578ad5093e2eac0a88a8d0ec216ac8544151a9c6174c0a84bab807a127c0c98ad50fb21fdc57b90a90b4a2a3224fc03d0326127c09587d8973300f4569862f15aa0684349911129c61e3c49d8bb517d2374402d866306ca086c227924f16ab121c6874b41a652003a591c6af02e90cee19d8e6c962314d42f086189613168425a84bd090e05d2087cdcd171206dc0874b038b32560c8c8857113ae012403e806b08fe373a504d1730c1e171a4ddc78b17321d520d0cd4f159e2b2456a86db156e18c437186e10db22b4c4dd8a8d03421e2c49d8be910ba29ec5008c9114ce48d4195866314a2113c2348bd72f1e1e049e583e9226a2b02500c69702e906865468ad5143a269c55588050f162fb45eb893b077e0f4c5da88a319c62024016883d115206824ddcad50db62adc37186e10db22b4c50e89a713ca11ac88583ff18aa19a45608a5102ea07e43c58303155625044a18bed124e1fd447983d304aa33e411a903f0a6a40f42f2896c886b179496442ad8fda202442187e508624bda0f2c20703ca35cc15692a7086907960f28808929b06340c48d5f09b602fa260c0dd0ae1126631885408293189c0a490271a7a1304571405d81c2064c3ec894d00ba) (ReplayFast.packedGroup 6 0x180455a49b194ba291c4e18abe935b23f45c947778eee556c187488d911a2ad20d9c7cd076a06cc7974971864229da47dd2c31581236635286371cbd1e9631c863b28e51d465018ab08e071df46888f988d7736142c9457d81b6524c09b42a7809600c4445832115e63e8c200904324da102428c8fff00ea029c43482a6872b08cc11e8a4686e729b46ee8a68857f0e341ca8171228900d602580310a8a1b6c3d240339eb6169c07486ba806300c44ee8bd1057e274401a803306de0c5c58b89d4806f1a9424385a111f500c60188c8706e600dc4e2403190660dcc4e282bf13a200d4019803113625b344dc831906de22144238037806600dc2c38f250bd215f2018c031006641f22bec70313c90dce15f89d106e6431224dc63703bd0dce2cf89e1057e2744019837313b21f5403b89e51d0626e21b9c2bf13a21d141b989b50d46121c47d859316a22d1ca3987d92a622da21b9c373139a278436d803500622dac3d44373857e3f4c4e842bf8ea227141b9849b0cda00d401b88d90c4618944ea89cd055215f433e87071202279438489d90d4e3c843b9879f0f3a09ac15f49018f9a1f2caa9883491b31d444e283730936374c868890f136a1d444e28373110e217c01a8031006623622bec90f110e217c3a889c506e6126c01a8031006615f44dc8f69136a23661b783710642009c6ae83f713b212944f2457d921e221c2be437393ba23644f2878b093600d40198037128224e459a8afb0cf619f43bf87070f9a0fa41b948d9806a00cc5e88cc690372dfc6ae449b806a00cc01b849b128224e459a8afb06de1dfc33d473f8b32329a261c46b035215c224dd1370e7e130c24d89cd13ca00d401b8c4b121e221c9ed473f8986126c4e68035006e26e440d89d913aa312c4f280350066243c59a888712c21cfca3489bc8e7f0cac33691770f0e18f439f916b13911cfe006873f02ca01f42e8913f29c5206e26189e50936273490989e08987126c4e68035006e1f544f089d927d225446c08c4a85772c2c14c82ba893700d4018849b136a130c4dc881b13ca1f544f089d916d6324240dc4c309361ed44da8751138a19b440d89d90d4e051c01389d505521efc79089a50c621b5422184c8903700d401880370e1219f45a18d5c8987278424d89b5006a00c401984c313ca1f544ec8d5d10ae2d8457d94cf21a1130e336881b1392003456c89b1006a00cc1fb83711102226426189d51c12009a40dc6ad0ea227140188033193626c46ad907c89371d444e286af302a26c44f080310066072c74a89b9093632423a8c81b1392152c3368035006600dc3a889dd0bbe162446a88d911462cd4625867b0cfa2734311870713aa0a94aac86ce91e31d84a4847518ea2206e01e89e5280e00f44f285e9006600dc2c347519392152c3a847618c6a18cc26047518f22354c8ea46e98646206a210c4311fc10b4e0258c87216a04045d38c6d0f7a14441b191de853f056c05f427f952233f4516415585320a440af815509a201aa123c9ad1535090645e84c481274184046803d0126090454d81eb1551090604986a30e5e18dc34484710d1608b4046803d04822a3c123908f004e09fc6ff8a5884ff072c7988d6b0bba0fa4781424181261a8c31b8241011a07ac13f8d090bba3c0c1f489ef081a54e4013427f83d61a8c47688f717d21fe464889f314ae009c1bb864506562a5ca6a93e91521024e351872f0c6e1a24238808d007a28a45158a370bbe024c4b88a22812728ac2a584710d464e7432282951d6223545f493e9145a128414040918bbe3cc2047caa9146e07ac54d408d8c6e1cbc84a404b811a1ba4025808f01250236025808f0119012e4f48c37142a012c9aa89ec811f286402589ed186e2854047809081273a7c4fe4091809627b461b8eed1429023e1bb89f1264e1d42046c1eb13f901c6243827e80df166474b406d8d6208841ab878519663d6a027c15900d5013631e8dfe8097456450c829f14225dcc47688f117d2249c9f48a050096216c14f86ad05a61082025c29f142201b4037804d00e2012c027808d1c4602440478093113223bc49287530e0e1c2450e861d0bba39643e94751879e62a2210ca110122024c3aa87530db243dc0bd429f853e27c4036806f009a01c4025804f011a388c21098a92fc20edc1df83e913ea0cac1fb8a1d094a1f543e787cd1e963cba210c89910b601b4037804d00e2012c027808d2e7e388a14fc251066e0f3cc54889910b60a7c50683cf3152226442d8f2105a707e486b408d80e201bc036804f00960134046887c84af11742b5412381e602fa046c1230c6e095c50a808d140a0b4c50886ef214a07e43b042d38122024c3b0878d03f22504332892718b9023612b8a151432024404987931282249c04691eb142102360488257142a0234091879312821fd4555825a84af095c50c809100e201bc036804f0096024c026807714220b4c06c86db242e1d52169ca1904ae048c12880770c6e5b340248d9313fa176c4fc82d32ee5095e50c809100e201bc036804f0096024c02682571422108406c86db0eaa27c4210892510b6475a210c42104ae28444808a19024618dc04880931376199438386d91cfe1d424ddc901024618dc33280291aee1b5a210c1230c6e0944b6c842106121a2a210c901024618dc7a8425784ae)) (q (ReplayFast.packedGroup 6 0x2a9439a8579081a009c1df908f202a28ac7788a429a7b1774547971d21c229fc9168a2a9a5b1e9c9444d1798fe2a8a688c44d0665341604380830c1d33263c08b61190e33223fbc59b0fed22c64588814925311ac25c84bd0a3a24a4a484cd18c620a94264925f0cc9198611b8b2125720fa433081928a6716a41bc853288db11b42624c9da556184a622c60928f9306611b89b897c7021c3958f6297ab01a46684bcf80fa15ba5e3d467017d2f0e5e78a9696b3021c3c392291831274e6bd8a9e8af3183c00796cf0f9d0b9e53083eb0af104be09782e6916f18e4ae6446d916e27421afc0e906ea08841af412d88da04b24ddca33152e07ac55249b997c645aa4a6c46b0a0213e476a911e8df33a642b146c784424e741bb8bb70ace0d7a2b4cf3f0e35112e11086b1223d0e5e318925f0cd10dfe0db8cce83172bfc21483bb0855016e317805a82eb18cc31a80da825b1be433540f78106058c0ba80190ad204b419580f70372173c2258786825b15a40c5837f025a1774363895d05732fa4160412d8106058c2b4837f057200f40c9818b02ea02142e485cf0ba63aa40968ac7057a252c1cb85a903a244840dd4397807a0af44a58ba7032615c406083968d8f00f432ecc8f032504b60c981110b5204b45ac89b9158d0ae626582b92a2d0dfe2b4818b02c6020c1bf84cb057200f45ea80f30cba1e3c49d893917d22bec15e8a65021233da32ecad114c65b1473d456982ea205c26d863d22e6538c148867f05924aaa1bfc03d03162b141bf95e9099f2f1c15e437f958a0f8c0f3837e87c704245d48ad486ff2b145e18c8f1c9e299a096c12d024e15c2160cac7057b079c3d44267826e04d4133837e84272b4c55b8b8d158105d60b182bd0b920cccb4b9243007a0f8c3eb8213052234841608059036a173c0c591770f0e02fc31b86c70aca03740ba87730b2226ec0d043e382c60af42e49697007a0ccc9218213052234841ed83b7036a064c2099177017e03042b280dd0ac61eb44a58ba7072f324c62242bd84260ccc0dc81b713a60af48b942138666021410981b902c60ed46a387b283170e5c2b4818b14010af60b183af2486134c782894d00d5062e15e818b160a0f8c14894e2857b11943198019072e15a40b1808301ee0cac15e84cf2d2d0af6a2e8c9d0579133e00c808329c60a742b993af25550e5e0b18083143e0e5ca71969722e606e432e85731402133c26d806b053a06249554a01943e13243d9465d88ca1324acd439782c60e5c232833309925ac49214397943e058c32e92430f0a0caca2e86af057b0e5c33482c90579197601e819302c602141f481b90826172468286950d4e4b84c2e8213158e3dc4319894b1f3515a60b181b92d2e15a432e8d0502ea06e40b196970ad2317c32ec16303725a5c0da865d2d6211940c583332ea602fa2b4c16303721724b4b856914023416042945d2f1a18cc1094b1f8e1a2c7a67ec1650b9933ee29d93ab052205947634cf992e22072671ca992e52177c01e8aa699b31dfc49c8afb00c2272c79f881499a724e46438941166a3326bab858490ef23cc43b4cc78b8621fa662c8a317d21ea43d685b70b661b8c3708171086e143c661c057048132f65f488a327c92e7e5cf8a92996710f4644c7e710851f7659087dc98db0f349124c6594ae152c52c4c5d9e562a0a5cccb99152500d601a8aac98b32d8457d8e2898a71f7c4e64c51902227324d8c9b11559311654d8d7114ad1ba69cf8e86861b291c9098a44806300c437442d380620b4a025c04b06192b960258ae49873012c7f2466f809619ba303c04b0c0d08a6018804b04510ab6018804b05590796025803103c90526018804b029130de025803119f125b6018804b12d9200e025803110050a160258284898f00c402584c6982b012c0188cd297bb012c0188cc297a3012c0188d4895fb00c40258afc8b1b012c018858c800700c4025800280ab012c02a43bb80620eea5b1c04b16c5114e025803108a52e460188f7680c300c40258060923300c4025891896ff00c40258db48e37012c018871a96d700c4025928496d3012caa441678062012c0b344918062124223ec03108f901e6025803100f12d4602595a89687012c8aa4b39806240ba580c04b16012c2e02590868ddb012c37644638062012c231435580620d5257fc031009647ea573c04b00622bfa571c03100964682485c04b12152b6602580312edd2876025803119b1286602580312b3d2856018804b204d284601892a6941b012c59c4a09809653b2289c0310096144a1ecc04b07b128160189064940700c4025900493fb012c018933493f300c463249cb8062272a4fac04b239527c60258ff893df00c487c49ed806242224f4c0311a79204e025803110252796018804b219d2786018804b21e52776018903c93b300c40258ffe8fd700c43f540078062001a3f3c0310fcd1f8601887e093ab00c4025905e8fcb00c43f247df80621f7a4e8c03100962b8a40ac03100962052408c04b006220423f7c03100961fba405c0310096202a03ac031009601d23f6c04b0fd92036025880c80af012c02b480980962022403c04b100d27360258ce2939300c480c49c580963eea3eec0310fb926f60258ae6937724d474f901e9373079c3d48d8d136b295c52090251535180652d9679148a) (q (ReplayFast.packedGroup 6 0x31fa057cfd90bba1e5435080ae8f2b064c2f48fd9060e1a8401d8934865f177401e80090bbe2d9c3ca803d0012177c35086b9065d1e5601e80090bbe17743e787cb081a48342bc472b8f9e1f2c206872b0af11dbe49d89391c3a2bec5a8474b80c21e42244c4891dd11c4e6e684870c0636fa381c46b0ec238ca380c6b70a7e12f237ac04706ea3dbc7384661901a21ba322ca9b29fe2a420d7c53d0975069e1038bc08277069c0d7813a8bd7001c45544a587a24df47054099a012002655484a5154a0264521830300122a7c36d898b0f52254c4aa8957124e23cc3fc8d451c8a14dc2f58645145517ae6ab85eb038a46cc1e8880705be27e2322c4a5154a002454f86db0f52255c3fc895111fa02645218b4514b20de47248aa1181207e4322835706561e52322c0991486002454f84a5154a2d1452c83791c922a841db8645065640540134645894a2a940048a9f0db61ea44a888fd0132290c5a28a5906f239245508c0903f2254c4938d450e0e2a8c1ad80e51cee0aee31f82ba8bd739343d5458385224cfa252caa30132290c2528a5900122a7c1038aa906a21f5438f8c9713b6009c7608eb30a3e552c18c8c3b0d3621c45508afb0cc112963598db315422aa41a887d50132290c3c48ca30f3a28ac2f580270b0612942ee8a8f245a35222f5d88b13e5179e36d830312f9005e195835906ae46c47638d2101de05f400a801701b50d4604c8351004e051c2f38aa50bd63a8451545eb83262aa41a891a5004d0d46554835114b2002454f80991386290a1a8c19308c629fc0048aa3013216943b1837906a2354c51545e788c629fc0c98009153e1d1455492130e7a2a822c6c70f13a1118e0048a9f0132290c5548463154a179c36d936314b1118e55481930132290c231902514b1118e2318a8f1fb215540c98aa900122a7c4c5813915422834647446383262aa42aa8009153e0264521898b07ee409452c85e702722a843128adf119e1d2c90e87130b1a2a8c23183b7077e0f4c4af895d004e2024465888100c60d3c4128b2129f62dac08b80d318d5179e2aa809900b907fe4658c8b10ed06fe40088148133026453f8bf703fe296404c8a7f037e1ad43ea8aa903260f3c64889570ff250747af8a2a837f2aa42f381bf1541179e5528009153e1b6c0ff8a59013229fc3c4898b079e2bbc4a8895312ae23f443a8d81124e1fe4c698c09285e2c7c1008ea7141e28ac9fe9201161a032c22983f5127a274228ec59b2726275c2ec41ff81324a7453f41bf8a3a1f6204cc09926aa28aa04ccaa9037e29642aa8009153e30442cf8a8f0b96026447f8aa50c8a2a8491686db0396262c2f581ff11de24944a88621163e3bbc93283d313b907fe2f385eb0c4a1b6c08b898b11fa232c6458d81285e2d7ca188d3508aa03140668b011d6207fc20e89f08c8b026428ec093154502660df8a591822167c5478009153e3f6428e8aa10c8a0264552451d837e2964608859f1fb215542e5837700122a7c312832911da355a101d4a50f7506fe6ef8aa8832f188470887ba801334f43c4834903261f540048a590d5a39f40cb8049037e3a9c2358b1a837f34f41a481930faa2a940cb8a430606002452c8e7d00921ab41018799037e113c25e84b90bea147427d86230c5e18c43358aa102f6411a0dfc98b1a7a0d240c98aa90faa2a940048a591cfa28ac0cb8a4314fe080c37a8799060601240e586ad2b2615642b08d930022033455084710e06241c486890f17d223cc3fc81bf0f591bd618181cb11a22ed43fc88ed20c607140dfc1bf19be18841e889dc8beb517433184bd0bea333438045f58cc612f425c86f52261080e53f86ad155236445478da7135e1ab46c88a8f0692064c0048a591cfa28ac69e819714861f54552830303962aa44c5889711da418c0e286212a8e0f440fdccdf13b9065e0048a591cfa1ab41a481931a7a2aa43ea8c1106ee088494e859f0ede01b453f8a8f1a0e0edc25686670cd6562c36c80c11a4d002669e834903260cdc3ea85f51456002454781971a7a0d240c987d5154a17d45158009151e168c0bf8a4306060c6455483cf131629fc6488e131ae218144a8895312aa07e40fd820301a203241f983f51196249c47989e113ba1864c6e8d1f0db21e5c6d38664832f168c0bf812e801334f41a4819315520f3c68b895110ea36c40fc88cb0aee0c643ea8aa51ad629fc2e58d43103e113c31186670cd21abc34a8009032d35ae5548d1712a221d48d793fc9a2f324455445f595520c649828ddb14fd0d2655485f5148635ac55283f7069204ac52c931b073a1eec116870705450d266b58aa50d4e0d242fa8a4315522a846bc8c9b1a2d35e6554834907ee2a3c623895d17d2324473e8a589ad734f43da8d5f8e8a1f621a4cd5f0bb6357c51585f514862aa455083491a2f296408dc3f702350d2669e87b50fb21a9c3208a8f17ca345c3c28f5b069239426afca2b14fe2aa46ef8a59234a009c1958d169a0f088435783770502341a2facaa926aa357c52c8d71018245042fa4d5fa6aa28ac3578aa90f6a0ddc6c8806d1fb20edc6adc1cb1b7934f68708a2b1a7a064c8458d539d3e2a3a2c1c0271f7a160c3e54d4faa1a316444a4d499d4e29fa69ecaa31a8e422c69e4d478c621a54696cd2d1c0934f65478aa9154234f464b87cb0f9e) (ReplayFast.packedGroup 6 0xf414d901b153600242a584ad05761c3438587530b860cac08b832d060608dc8da8cf507d220447e687fd139e010c06080e91aba2a2c7078858837f2434487884710be1fe44b58cf5037d0aee18186251b1624344878d81108e217c3fc892512d646d467a82ba8ea700f4004829b1536152c80d86b9149e1acc56683030d422afc3568ab50c4a1c1c39b87351b16003c486890f1b020644423885f0ff224944b591b505771d4c3fe83f30a6a204214dc32d0d72293c3598acd06061a8455f86ad156a189401e80090b3e0aec25685c3065630d40fb8a8b0e0e15146c58905111e241c32581f9176a0a6a2e1c237004e5e7c6ec41f7807a2cb419581850b86006431f82991f9a2d4c27a86d105de1334746962503ed170e026857c895b293c5668303157e08dc55a862513462994ad98319111e4a7c439870b10b2215c3fa94ab1846309c5b08afb113636846d883430cf6366467a86dd079a10bc04f8b008577167c19686b9149e1acc56683030d422afc11b86ad156a189401e8009146e2e040e6870709320aec53295b306324a7c47488590b862a2a24cc0271bb20fac66a42bb869e0cac59683b707ba10ac15d8899139e3604a578bbd0cf5073651b8a4f06062afc55a86251b162234447890f14f256cc3fc81cd069d0cb635c8a4f0d662b3418186a1157e08dc3568ab50f2e0cb424c9267146e2e0425687070e6e353c41a902c895b1f340ee83e919aa376224cca4f159a0c0c55f862514ca56ccb60888f0e0e0772196c6b9149e1acc3508abf046e1ab455a8625159a00f40048a9b0a96023c1bc8a652b660c647d7929e850b00f4205829726c21b4c27985d8808b094401e80091516151446480cf24a617842f289eb11a201143fc87fd19be204212acd050fa504363198dfe815f18cc221866280bf0cb49cc402980be254449288990556016c01480af1fb21f545e18303001217743ca85e50bc24fa44c3901d0f521eb443886e30dc20f4c08a89cd100e0a1440884c7021a337a02fc0af0012177c02f41158c621a5439781152082390c7a6948f0d9e543c124405f8556016c01480af1fb21f545e18303095a1c1c02f8f6b079e32444a98957124e1fe43a986170855017e3cc8029015e3f643ea8bc3055612b47f38707001217842f284990c86360442d805b06060cdc02f83d1046e3bf41f98255041e21344e8405f8606017c58a8e7d14511e660578fd9095a0aac7f387071b022204714805a895b02bc43884990c623f646c0888100521f545e182ab00b617743e983e90c0a3dac3cc83b7077e12b4013832b295a1034714800f050a1a54721964516a63af23ccc029015e3f643ea8bc30556016c2ee87d307d20c0c77144ad805202bc7ec87d517860aac02d85dd0fa60fa43028f6b0932232c18183b7077e009c19584ad039628a41bc853306b229f406089a0895b10a444b889d17d223cc3d484ab8e8e188224cc0af1fb20aac02d80290faa2f0c18185dd203a1b6c3d4895312ae249c3fc8d451c8a1c1c3e983e9065f185c21442ab865e02bc155901d0d5e12644388631054a48d43f88f6a893302bc155901d0d5e0cbc0fc8871084f18c4152866485570cbc14280af001200a47ec87d50c4a0aac41d8f6b0db62bc41e7895112a6375c47e89271812315c72982010bca205450297e6855702bc00485df066e02bc00485e10bca00a47ec87d5152e1b6c19782850c8619144a98927163e205442789570ff225446c0888111fa220c31282510bba126438387d307d212ac1e882ab0eaa185c21344ab92b651e41b544998cf24f9ca3c428184421a8c5d98281095a32fa197c0af1fb2024c43841698192034462940af805200f43ec819302d21ad405780771ed64c9443f93db045a2eec43840af805200f43ec81690d6a02bc013800d283a0cbc7b59325112e1e54903432f82d24a740064169815e009c01e819300521f6402d814700ee5e0caf140af807a00a43ec830710e203dc2ee97e30e4245dc03486f32fea05a467d81651ed6490c64883e912a2220467b8d7101e635f2014c5dd015e00a44388c971fb20cbc4678026865f21c401485dd192e064c1c2832f0e0e455cadc432f805217744388c9703260fc40578321065e016c7628f6b264a126443f889712ba578c8218ec90812303411e88151ae220bc3ca89f322910cbe01485dd10e2325c1df8193015e1264af1898d2efe0bdc43f832f0ee512661c28637177612ac1168a1b012a2d5c43f832f8db2513a142c7951525016e3ca8a4080531774438805b005238147ec402980b621c43ca8bc310ee009c197803d032600a4af283f1077e530c2f38a2915ee290202dc8710f2a016c7ec89350932003202dc7951526261c5e18877004e0efc19780af0bba00f43e7800907d21ebc4fd8e911a6e25444ab8f6b10ea22043fc834d2d0e384c1b380a10b621f74142402980522fe402d8b830f324f8a24cc029093121de0578877119f2df418348778bba3f643e787cb081a15e439a88718f2a2a523ccc6310f3200f424c800d01c212547b247998bba21c2197c6d9015e17745e186db0f2a2a54548832f0c621994331879910e33f643e5925f0e6a4d5a3ccc027007a12640c9800d1c36368a3cac5e90bbe064c01e8008865f177454a8a910f2a3f643e787cb081a1cd42bc40af865e1acc057479582d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaec004419b833600340958160857762842f1916b12ba258c5f488f30f5a355c1db8a2306ee01b20f0c1930aaa07840cd800905131f8c64841e183c2064a0ffd8a103261f648458d9502c207866488ddf1296256451441d19446295c4d788d51aa1060e2888b90828b00f40f040ff81260a6a048c0cd018a072c2a287a910ba4df42768027055a0c8c19587870c462112047c18303a101563f28864808b015404880450bba2bb4af4405581fe28dc2d5804515aa015404786b3151607fc0a28a9a83ff0154048815789462b1a0a2c1ff191d03fe0228055011e024409c8a65151603fc1a8907b15f10246047809115360034022907b00aa1acc56a82890212311a048c08f001a011483d8a8b06a215140488ab5157e189456a8145103e257c08487bc828b0c6402a86b314ca326c0a24055811e2a2c0488ab5008a2b54566805517de2afc006891b0506055c1a8895f00ba56cc47e8c4f1725055e02a859f1822299418c8045011e2a2c0488ab5157e003448d862506a2257c2a2881e80ab023c02a8307001a0114b7295e91c36055a144c96311e6257c0478a8b03fe186c2d591c1146d091e46a8c8b176a257c6a1855b08aa2dfa0ffc95f03fe258a02ac04515aa091c02a804518c508ce0af83ae80ab2b340228ad512be258464589270cb201543878509046640fc5274233811e011456a9355122501560488ab5011e2a2c54d804506a2257c46582a92dca2b54123828919161964238896311e6258449388fd159a268c11988070dbe015455f86a105763514527861b0fb23c745c042bb8e0e32840bd423381222ad40478a8b153601141a8895f11960aa4b728ad5048e0a24645865912c2249c47e8acd115e08cc36f805508f61154313864c80ab2b3456a89a3296e015442a42a988ae350a144c95d1146257c465855b02de16da119ca9b008a0d4456a895f191649fc4b287f9048e023cb728acd01222ad44d189cd021204040818a1115fe40ac1a283d90845039e61488112f8d023e047859b01ce01142b1408f811e039e0738045283a1ad43ec902881cf08cc0738091008a2b5435997ae84675b345328319149e039c34d8acd01222ad4ad9804515aa16a44d18109158e0c0cb3a86371ce635b41e583cd0512216444b892312ba4a7c11682330d222a6c96b8bdc85131a6c5668091156a011456a89a31846309c4518da506861df40608571089e279c84c86850db22d8c348800b14220d4412381ad814216da073ca0b06f2299418c80910b5201140848a4f156a039c55f8cc71641039e50583790b52011456a879d035a2b340a38a79149e299418c82891552039cbdf8ac717763d1c9948248851330644dc8abf15562b1a0d6c0451abd03fe0228ad501fe2a2a0a2c0450df2166c0068d2a81230114048908b028a1f620cdc6ad0b7a00320a2c0910d5a01142cf81090df2051423588f0828b39f4532831926aa293c0228ad501222a2c0a38a79060e0d2483d8c190a8a0d1455f86230f810246048819b0256051432180452bd2299418c8a8b15aa2a6c4d189c91925066e022814501220384c508a371516011456a8a9b02120a0453281ad16320c1c1dc8026828b176c04840ff860e37840134091957e011456a808f0b564d5473e8a4f128e299411b831913722aa400680e70dfe1c0a047cd65008b00f40048145008a406c54d854b011e62846ac8a36811f00f40488145008a03fc0478e7d158e066c1444045828a03fc01e8d910b3e01142359491223a14742b88761129a06a41be4045828a422c3ea8acd0b3e0aa45078e95146e2e040228a648553051404880ff007a0aec73e8ac705520a2215dc14521161f545668a4f0606024455f823701fe36445c0837d093205141958f74839b0cac31a821b2c6a109cbba87d2828b07343ea8a071d72051451b41cd861228dc0e6859f028907361848a3701222afc56681cd0e161c1c56380ff007a00244d18b81065a2ecc53280450632023c15d802719da226444b8881111638744858dd8857700f45a38c45165a0ccc8bb800f08160a5c15d931e865b024407f87a3061228dc55f8ab5159a2b1c01e8a4f0092023c1be82370022170c238834f18960edc681890e8613024407f8308839b024407f81cd146e0c262d593550f460de425642bb875a02d40ac8f670bb23ad20e6cacd028a045c5638b8101222ad455f81cd01fe36441bb8a65008a00f400489a3057611c45a48907121a243c6c08c23184223cc3fc892531a6337c30d90a10bba17842f290f513a203cc68088068577167c08b858f16de0044305883501e6284c6678041263e0484013883315f6348a0a2c1451535024604880ff26aa2b1c14dc03d0c6e1cbc3458689090a120427a81bf85d20c22048c1bf0faa0244701803d011d02460df8b81146e1f5456680ff14ca02440098045013704a444f4013890e1f54a8b957b00261f0c04d8048812328dc54d8ac70c6e1cbc53280ff007a00243458689045a11c404841bfa18a2a6c8608a37028b00f40f5800881ff2b1c01e829b011e00f4004829b1536152c80d832d0d72293c3598acd06061a8455f82370d5a2ad431289a3095a170c19582bb0e161c340df867b08ea1d4c44c889510b6322c94f896b03f207f43fe87ff06b61f8440880c101fe0c940a2880e8ea71a8455f86b3159a1ab455a86b9149e) (ReplayFast.packedGroup 6 0x1ab42cf803d054a18c4213866304de11a4008948f19a107460cd80bb003e078481d86a70b4607420f0c19b0136007c01e80090a8a1ab40a281d1a5fa026c00f803d0012232c43a9253187607e42138a30828b1ab401c98a1028a05ec18c8c91079e25444a98e13103e249c0fc86230cca292436c8d448337007c01e8009013602ec2bb819b03a2078417c899315760c649f486db079e2d146b89305058625444aa8e13148e030406880c9145e18a431388fd110223cc104942d182a05a40de820721850be600f803d0012026c05d8577033607440f0862506320b0e00f803d0012151469494430db60a520f0c545155a263cb3c81e11ae24c144a8894b12ae0324440881f11421fe4315862d0fc21f944168841040e16dc16184d507ea558a161c1051a2a04e2103c82d0bc217944e88105240507460cd80bb0136007c01e80090a8a081c18c81d085031f5412acec11fee20d417c42078faa00f400486232bb6325c38f85dd106a077448087cd05d65dec36c86d70f6212fc8f341d1803e00f40048545316d066e05d809b003e00f40048a5d12f65b7c52d81951d8629820cac54527d21b6c441895112a6510c90f81d91b02249c168832508aa115c00387e1127a22f44e885e5098a387a05dc09b003e00f400485450052066c05d874503a2065452e897b2dbe296c9f486db288e25444a9894b1c3e322c1aa82d11992143c19e8814832b15146488951129625544658c8b114223cc41c855b1a862c4c79285b30b6e186c8ca8207032a207cc628139063a3222103d18d1626342c12341d194ae19145cc9142817702ec103801e8337066c05d8029003e0744103ca0700710746321801f007a00241e782ba833702ec04d801f26aa04ae0a28a5e817700a405d812b245a295a095c0bb003e00f46e08008822b274c54840bb8136007c01e80090a8a28bc5118319017662e451640bb8176288c18c809b003e00f43578c91079e384c0cd83088177288c4b98a29013628bc014801f007a00242a28a21017628b40a28a3081770c646b4862525d2081c46d88190f06207418a847710b223544838b2510f6231c22b833d1a7663544fe409b8d4204540e8809b017600a400f803d024a1cbc31b825505861a2a08ac1d10176007c01e86950c5e04ac3978d47022a1f1c12a412b803e1a54140812b03a2026c05d8029007a00242a2832d089e15645da88ed01fd0cb631786672c92086c3d48d0f12aa11c4479832d1a110a0632181d10136155405d8029003e00f4004861506fa0f3c7c082bb0741074604d80bb0052007c01e80090a8a1a8c1a286430c5e0a040e88dc1192228a44a889550632232c64588f3048e207a140c12b05010d1600f8093013602ec014803d024b0af44aa88f301ff071c68440bb8176007c862859f090e163c3e18b308177007c04d80490d4243142cf84870faa004204dc01f0aaa5b3435085ab1d3202ec01b809a81774d54014801f0d4216ac07f803d0012151405d87850c7618e43178a95057a25444a58955119622844798d351a8616dca2480c1089e04fc298942b017d02ee8608029003e1a8407f96cd024a00f4004854504aa1ce439d800f068a343c24087b328ce5decbbe894b114236f42db81bd01750d1600f81250d42430412a87390e76003c01480ff2d9a00f400485452f7e1e1cbbd977d24522a544a8894b0d1a322c45084711b7a16042db81bd01e602ee09f80ba84ab09546ea868a824b007c01e80090a8a43043e286a112924d5407f802905865204347868b057a2a5423884810f0a18ec4a8894b1196322c450855b024a16dc0608d1885870b0c75e432d935e23548c6430d89ca22ea184c5551fb50aee2a287ad12a2252c4aa88cb114223cc2ac85b316225c94144c4312021091e8c68c01200651220ffcd57052907863d487ad19221f24b25419b83f2109a0c1c54512a2252c4aa88cb114223cc2ad85b71aae466c05080d2827302840b7814a825305ec6e282bc802f0de400b409786aa205200fc0970252007c3a281930aaa003400485e301c3323c02ec95f12ba258c46588f316e200d630d81cb0005007e0c98555001a00242f1878901c201749918319003e00e41868c19132600d200fc3190bc6151480f80cf160e34a400f88e91caa4bfc4638bb50c8e0acc1eb8ba711da060c55841298d42025c0c98555025203843178139033600a44da920b0a8626bc18390e511aa00243dc8f111339066e31786a12116121c8348d1d0d1a1d6477941298d42025c2aa819b0252077a0cdc6a10cda025c0c985550052066c4cb805d060e26d4300883b0012172c9f486db12a2387c76e93eb1caa488c01080c91a95066e33681930aaa1e2409c89b50c02482c2a183070012091c4ce8f2508e22fc460381e7057a387c76e8e5512a203249118d4a812f15540cd83070012025c14481928337025c0cd81930aaa009c895895d03c219742f18463001a126c0a041e1812e064c895895d00523e8a04bc19b0aaa064c9aa8097001a0c1c0a08637004e077c01481e1027205820f0c1e10a8653dc7d58a2d06424adc4ae41e1952e2a4490c8fa2812f00249aa86b90326078469b80970fb107862f18e671445025e0c9800926aa066c35c855502722ecc1bb859f0a8a155404b916b12be257464583290c4a0ff20cdc1930aaa62840ff81e10336)) (q (ReplayFast.packedGroup 6 0x64a047c6e1158501b618c83f721d9007e125824d05de0bc47e64011803e00f40048545013602ec095806d00222aec4cd80391466167c6088a4b10f208dc0e5808f15621894077834f076e1eb400e8dbd12a20fd41f985e1012d03be0bd984d0579023e7048ac2802302ec036859f011e177477a8c11025600443d689570ff203bc73e8c7f117d03be00f803d0012151400887ad12a2232c4ab87f910b602ec036859f011e177477a8c110256026c2ad80c101de2e545569731148a0de411b83c306b503be2a287ad12a2232c0868953124e03fc30b87ad0a8a2544465810d12ae1fe40778392821b0094010855e81ff1b6c7228124802302ec04785dd00da167c77a801f007a00242f285e10256026c2a283b7077e0f4c1e88027295a004407f93e90db625444a9895711fa232c49387f91b361b6c7f989cd15fe20443aa874f0c2e0b7c21440ff803e026c05d812b00da023c2ee83bf004e167c77a83b7295a00444c780fe8023167c6088e7d021a1ab402480110906003c0e6947321e903fe05d808f0bba01b42cf8ef5076e007c1df8027295a04ac01e80090a8a03fc088855b0ab20304227835d06b20de49cd8a2d0d5a088c2fa89ff21ea5bec789411181fe0efc01383d107a602ec00f806d0b3e304401e8009011e17942f0812b0136231c46688d111962d8457d87f50ff225448e489cd1022337c20d81111cfa28841ca8606822328b455681151c52291207fc3d107a6007c047803d001217940e580ff11a22ed408840ff803e072c1e883d3077e00f4004808f0bca17842a2855b0ab2031407f88e7114604463fc88ed03f6188207fc54501fe255447986210a6e1fb41448ed281ff15148e487ed139a0ab44218cd7000a024626292f6811f023c05d801f007a00242a28d5711de23b447b88f311962fa445187f91072156c0488558811f03fc04d80bb003e00f40048973145e03bc516808f065631fc51840ff8176023c036812b0136007c01e80090b46326c07f811127d21b6c4a8895311fa249c64c8a0f022a3514092c0ef148d04561bc85a30e0e07dc0f8411181fe02ec03683791b3a168c047832b003e04ac04d803d0012283c08883b71e5a0d5c8d883ad1d8e1f1c77f8d850ce904465568a45046e5cc44c783850a8a1eb4557895112a6252c4ab81f71196216c49388a10ff21c1c12d85b70e9e4f9c02186110cdd03fe73e80ba81df18940ca408f825602ec19b801f007a00240478619162214dc0778545129622842d989511196156421882411052060a077c85d004d023e2a288ef11da232c5f488a30ab21ea4b5498530b66113c36c84bf072d01b6014808f004e03bc0368d091b722172036c0ef003e00f4004809b025600a404780ff004e1514088806d070e2dd41909447145d01b605d8377003e00f4004812b0052023c07f864300da0edc15d411181de007c01e8009013604ac04780ff004e04440bf86ad054a18c412c842681df007c01e8009013602ec0958029011e03fc2a283790b56347c50798530f5e25444aa88cb191623cc0774111822228bc5ba8aac82230c84a238a2d148a10ec4e940ff80723b92047c12b0176007c1958029007a00242a2808f022239f4356819b1072156c2ac80c1089e04540928c8b11de03fa092c545137609bc4768cc51d390456024939b2971044601480bb003e00f40048545057a25444aa88cb191623cc09285ab06f22a54077cf250ab6186c07980c1037a04da047c08f025602ec00f832b005200f400485450aaa3e7408881b301de04542ad85590182113c1ac933f06ba4e6c0348291058e1b4c9f6948f313e0a4a08ac12b0052007c01e88c7176a232c64388ed12a204549f481fe8223382405d408f81760cac0c28c7f003e061439b8735001e10342aa803d01763e741958029001206cc0778f4b075a023c2c140ef870a15141db93ab0f5a13844a8894b12aa232c64588a111e6156c2ac85b30b6e34248cd9123086222ea047c08f01de06ec08880b2836702ec7ce832b025616ac01c8379141e273c06080db085a04ac00f8385005200f400485450ab6231c5da88cb190e228447689511db616cc2db86452392446c45d4185825602ec00f832b013600a401e80090a8a15542ea8e6f036616ac73e83790dfa0af4aed81e70f4606144a894431c3e4efc46584bf095e12c428193ab166506ce05d801f065600a401e80090a8a066c2ad80c103663df41db98691b7906ce00f803d001215142aa80bb0336156c0608559089e1c1c095809b0052175402481b30f8a4b1c0f081d1143e3b5c1f688d511da09be30c8d090a6234e48c641d1833604ac014801f007a002415e81e712a6255449388f303a107860cd812b013600a405d801f007a00242a286ad0f2e576c0f3832911da248c0e8c1ff086a2c448cd847d1a1106ce737832b1e9e15e45a685210a4e12dc25a86ad0f361bf4be18358833700a45da88ed25bd04ae05d809b003e1f5447f8a070d663ae4024819b06561cac760812b1e9606e49d583db0f9a06cc29f90bb0e3e0a7427f80191f4e12da0cdc0bb003e1f5475c88ff0136009c0bf8c970e3e1f541888f850e5905fec4d988e82571f54760872b0d661cb4797853d2a9502ee00f80bb1d86026c0e8819b0176007c0f085a302fe04aa0f0c1d10136066c05d801f1eda0df452f8b471eda) (q (ReplayFast.packedGroup 6 0x15c4628809104a27344a188f3176a2a9422784550056011c35b81bd0482074c00080d3134216842be847f097109065f487a90dca27b495b891919b905ce1e8898b07a61b9402b88c5101220040048aa70f1e250c47989410fea010c0fe8240808700ac021841f04b902660048aa70c860bcc52c8aa902e602643c6893b18460d240748351076e0efc536832b06220d7455081f9044e2e4c5ea8d1286a300245538bed15510d260048aa7068b2aa45158bed15520024553898b077e0f4c536831115421e344a287f9039612944a188f31bd635843db83298c42015c285930681332aa40048aa705e629644c580991276250c5f488f3065229b41958deb0f521eb493286e5076e0f4c02b88c5065a28ac19ec1cb00550cb6074965686532e3c04c431185e629646988aa286175c9422c42f385e62aa2184ce890b090be618f87e485e700247038aa685e344ac7fa42ef8cf219f4315847885db03b4a4942c387aa4f3215dc70b15c50ace31f863d0d9a14942918bf31d8d05ce551863f003235b40b98a6c84af14b4970861282e73e740b98a58844b095c11240ff8d6203fa156c257179d0a963f791b8853b08b49ed40b986420efc7648fd1071a08b405c4293879e0e7418c896e82ab5c8460f40f5a0864bcc07a89bc809f0a5c1488155001e1334a46804e85131b94403427b890614ba137c403102227d2133c62518b62f42131c5a70dea6082130c221030a224a12fc3f513a109363ed928884871ac4481417387d60ee404c89450ff2109418d893b184e0d040b9836719ce222c1c68c1b22cd09064c582b3139a0024553864b032b1e3c49d8bb513da1562099c62d0fc9046649c8c871282249c8848e531da248e2063ca9f007a2ada05bc10306da06946aa40b18f1e24e46028d7518a101ee34b862f00f61a0c56b407b8c5e1a5c3d3807b0bf606d4040840d0e721f14392824d07d202c43da8153130200f434b80b700124f8c5ef80c708e225e4116825f075632fc43f8885089e2ed44238e151a86289a063d44d30d622144238eb0816f054c01e87b5130202dc2388119018d02de0a985ad289a1a5c27b897904c208b465f844f04861e3c05b893882631d047ae8011032902c634b862f00f617ec206824d035606d41f480b1026204ca108ca8b1c0e2a22098c047081a18bc098824124821e1a058d8a10e4a1a5c31785fb007a011c0a980370f6a2604126840d0e720bccc2c84f701621a1c67582110cc904ce3da8153006e2604c508047289a00f434b8133026a02c465f844f092a25e41168bd304872a6454488e506d502c60fc825f12f211c406395bf1276309c0588ce71ed5031e1318a6a816324e4643893b184e02c42bf9506816f2bec1d5407b8d2e18bc344848100f655fc34b862f0d123074a8081b50356054c61f80c7008e628424082430d2e18bc3c380b70266099c12f8495197d046679483b90231098e05885df14d90466a268bc90232234a063c40d0f6a260401e83e9018d0656bbd8bed0329031e3a080c704b7004402240c7a89a3d7406381951c0e3ca2126c6970c5e1cbc46c957f0d121034121875e82a71a5c3178c5508d61b6465f9571292216942d381e9176e092c0a9926104f637e43a1824d07d2096c39786710ebe098a126c27b0d2e18bc62a81e902a649842358bb72922169c2d295710db20934137427b8d2e18bc62a81530dde11acae686bf04f509be1258df90e86096c26484de849b1a5c3178c5502a61bbca4885a5093e07a41258b170e5e35dc60e950104f628047d9415382a619c413741538d2e11ac0f48153197e1204126826112f109ee0f4869708d632fc240824d04c21a3a137c1e908d62edc12586970c5e315462f8153319a1d0c92093ca84b7174c7ec8d87132a1ea40ddc951129622045d387bd27dd054e34b862f18aa07a437f94910b4a11ac5db8d670496169cab88c5f0db21e1c65c826f062e096c238848509022bd458e8df902a60ccc1f08743030e09ec392860d1b2e06ec3c783e91b0d09ee151822d05120fa413d836a851306ec2ee82892da209ec764428986de221442388f30b0e342213dc87f110e2fa44a282ed132909be0f4869708d632fc3178c5505fe25e43ad8f5684b732dca8042598bba3f64a71844883d31a5c0f4852b2795093623586970c5e31544ef95cd0a3613ea0f4c6970c5e11ac65f906d03d24f2a125c6351655090610a869928a508962b5856f08ce37e403542238c6e34b210fc0490d5a26cc2d2846b125212e41be847f098656320ffc1bf0da107ee35a941c83ef1df43118cbc83e3169c38141e18f521eb49f882b509da30e20e8c8671409073611e83f306d506ce4a287f912722bec1fa84d50849066e11b88910f19065651a8a7715122a9c7da8a62830b05d4ac541838e6e20d20bfca8300222afa095c12b157d04de112911e825700445418ab90c620a942a041258a762c9a08ac94311e624e45d38d3e82231fcc0a7982a821b07246de409b922a15bc04d8570812f064c04b85dd005216440798e8281ff087c88f40ef801e184c2c894af142615bc2b889091cad02ee5a383330d721e743ec858b22ee02ecb0595cf0826003c390830b052e03bc35c94db2a3a09ec3ba849d09525b2c2b840ef8832395c64e97650b2102ee48a856f0ae22c8c04dc4fd0bb2060459440979bca) (ReplayFast.packedGroup 6 0xfe01f9177003602ec093806b075606c410e82578666367c6b6421da2ee00fc093806b075606c400d87071f2e18f423084d1065634442448b0f19fe528ca058471091a003c0858b5b0bba060c0c982570f72214c4af8d810c0231344d841b1816a3e5c31e84d129e1049e01f91770b3602ec14881270ad63ad40d8816d8f0a0ccc221867e824f02ec01f829100d2049c9218333160a1762093c0bb0b3600fc093829100d245dc1cf816d0bb1049e14883ad07621e14199867f160a111c35d403f8b36006c05d86bd01de1b0435f951d0f0e37fc6b683b1007e01ac7a38127043a11fc688421d8b3611042c785c117a9049e2cd856b1d6a11048b785930b1e049c0c19642807f01949b0803e831b11744eb40ef8a02087200dc0ef00360ccc3c28291031a1b3c56d84d100d616944eb418d80360ccc0c6844101de1e1405d8fcd03e616940424283a8c6064a112c02928c5063607786c500360ccc22e844c810b15ac7bf850109e61b3a00dc0bb1f9a03bc148801b0b4a089200dc0bb05060ebc1db8fcd1f2e03bc0f98009052e0a440c6806b008a021400d82c7017e0eac079946715d600a43e98193072e1eb2163c0bb05063e5c1cc408581763f34077829105060ebc0c6806b1f2e02141638399918632d2163c3c3017d0a0e07780bb1f9a3e5c1488159016a01ac14184fd13c50a0e05d8fcd1f2e02d480b41f3852e0a4407b97e329c6003c292927519fa0ea47cb40ef81763f34077816d0f0a46f4199416d9f2e05941da40ef81763f34077816d03633e5c05a83b482db05b407780bb0f0a0cac19986d7088615ac2d4940b22de29ca0b6c0bb26c205b42ec40efa02e03bc0b6c50109e61b4a077c0bb202e4d842ec9016817702ec1d39177074a3e5c05a81b10742405c0ac816501de176426694d70da503be05d83a7074a3e5c8bb8165016a05640d883a101de01143c3863718fe0e6c0e0819302da1b4c36c94d700d60b1c1ae93230506124a077cf470da603bc0b6c4dd26ae13cc2b940efab9e14945a540bba2ee02ec0778f970c7a0e8c0b6841307421b5c22384d72a2e0704309416d81de3e5c1d1863d01760024022816d0dae1b5438383a10db2103472e819282db03bc7cb83a30c7a07cc05d800907d2134422184d703823dfc0c98045070a16a401487bd0376258c3d488f30db21b440b087071a12580c0b641c1881a102c00d40ef83e602ec1f48333099235b40e086cd076603bc7b3840d09ba149464b8398838335b4264833303e602ec1f480ef081a102c00781c10faa1f1c1ccc0450732030405980dd1ae22d6c52b8f6b18ca35645114399808a188c05f80f3188a20ec08985a90982113c1f341c1817603bc022840d0816003c1ed8d6d0c46132419981f307d207743e5851f07320ecc14886c303820f8405f80f3022616a426092a1089e1ddc01c83e7a43e39ec52d43e181ba15943d08bf706f9070602281c1022602fc0608df900d6140c2278567201e20ec90f96792c964bfc52d439981de10341ed833303e60e643698e9300b237e40e08113017d03beae7833303e602ec1f4804507c20f9c2cd841301dd0f9e0c98029037632440b043e1866603740e080bf17aa06d41ce8bb087b735b419983e90e0e1b241d083b3081a0edc0c9940900890f0e1d581130b523abc0e043ab8b3637ea0f9c32b1f2e45dc6ff8e09118602fc0da81f307420eac1488399267d0eae76386d329ae4eaa1d0cfeb264107ce3668ec7275613cc2788572817700f407b841501760bac76393ab09a6528a05dd17701ee00f41f495cf082a4c840f985c90b9a136c6b681c10c6e03dc01e860f0b3602ea0f9c03d032645dc02294e32fea35b40f98637076e01643d68fd5129616fc5d387bd0052166c5ad9493017702ec1be8762873b06341f341c18b5232120b6c5e30a964d7c4b188490b6616dc479895f106e0704b39861b0c3205b480384e3107a27321cbc95112aa322c479927f1a110e5631e86c302b20eca1a3c02100460d1a1c9c56b0b8a15ca1c3caff0856337c1e58c5086ef009c53b437183262b4a1b6d0d50e350d9e40393dc86a31bbc64043498dde18c471943458c7e3c7a188c4ed161502ae05589d885e7349416ec0f301010a9e8c287a884bb097441080a301a605dc91240a38146413a12ec82b1022452416e837084833374736854913b108be35487748057303419082a700022762004c02b1552002455382f314b21e3c49d8be910ba37fc536402b8056369c54f41b38352196cb5b402b80122a9c015834481331df43248cae80570024553802b0132382c5544099845e0024553809914fe1e2c49d81b30efa1dfc959422f8dca2aa20d9c09914fe00ac0048aa70f1624ec5f482410b9609742a385430a921e0449c8afb022e262c0d98311101220bc3f2810506de08ec1178aa1006e290a12ed3f11551090604c8009154e29fc3c589450ff2250c479893b0056262c46d8063064609741f98311048207248cd8bd70c4211543f089f886231b9c554425d884a1fcc0e4824196d62f5a015c09905e600ac5544173976a308c2ac85610efa152406988270fda0ac415a86528057045c0048aa714fe262c3c783d107a624ec5da8be90f521b9440488250056156463885608057296408b8009154e37ac3c7893b17d21ea40b98a4306ea0f444c583d30dca)))) (q (q (ReplayFast.packedGroup 6 0xecaed808d0136079c6f9892301ee00f42cd817b0f52254447e864d089e4e4c2b88bd5018235c462281c12b3200f41958787160607d407740f7800200ec0f3804d193e064a04dc0010136297c046859b182103be1da891126e5026e04680450b36026c1408096813700ec00084b3011a011418c833703ce166c1e780ef1ee603042b8808d0b3631149aa845d03820ccc04d403b8076023200dc011003500ee01d80190c66119407b8533284e1ab483640f78b3600ec232857113ae18cc6ff940a8077287c01d40ef8326166c0008e3514bd02f60008a5e807700ec059873e807702f4199859b009a000405f807d1bf203744d986ad01de00f42eb803b043e1bec07f40efa23a2f542ec894d01de04da05eca1f016a1cfa026c001009a049c0f38044809b049c094804d0d3602f404680010282002407b97bf02da05f45f2860f0226059487d4113811a04a40268141001203dc34d817d17ca01140148a0b196e044c31c868b045a04e43d4417d817a04a40268193008a1a6c0be894f044905f605e811306fa023407b80010d360134bdf816d001e32dc0b290fb271a3e7a0b6c08716b21e1431c816520150506094804d032604a402287a912aa23cc4a58ba70e8a19b42f18e5d1e7a144486382a4825305040008045005205b401e8129032505b60a08045022600040bd80bd107637cc4919885130a2922009c949002505060468113017a25247154113808a0234b66832b028201dc3ec816d001203dc35087872f7e420c8cb8639022626420b6c5af011a0504022807703265b3400085e302be323c3fb895d03ce37ca0afc0010052071c54a4141809a00040bd803d0012011405e808d2d9a054c70181e71be62354491810f1a8a26ea087ca211c2a290205ec08d20e6000405e815f03be043c0a98b89168e1e143d28141194a5d941e1900b1d6a23e472b415f811a1a8c05e908320e6004a05ec08d08b61a8c0468001017a00f407b81410fb241143178cb90f0e2ba419940bd824e02348398001008a079c3d4895511e6254401480091a12322c05e413992a222040c981bb25720c64122412782a6023205ece151461023612d801a809b1a6c3928eab0faa3ef475980bd2a963e043bc852904ca1a3a00dc0011509005e31b8297265235dcad54001808a004400d8017009a00040468a828003049c1db80010656006c0228011002e01341408a871c122a0444181f906ae57ac1bc834e824f0114008801b0002005c02681391c122a0454187ad12a6249c1408a8712a2360436d893d11fa50bc441841d1306049c191832502be0fd41b08815189610bc018415f8f5a255c3fc801d029e070c0e4845313a104e600b808d0099049e00d83070012011400887ad12a6249c4a88d811102000400b804d05022a1c2bb8983039a38240a88a810c4a1b6c40f893d0aa2154c40a89bd2fd1000600d80450022005c0268281150e15dc4c1830700120e1452a831919220f3c6b8895112a6252c4aa89571c2622046c08927114223cc3fc8127150607340a8810507d2057c2ee85e10fa620544e88707109e20fc09c800102da3bf40e8416d903e16ec0ed843d0fc9000644083190002154c04f881f1b32189411b93e70419057e0af85530359057e0b6815f19de072c29b8535070d057e0af80d482db07240b7861d085616dc29a87490efa15444de867882bf20845888810820b29548f18c6d01462c3406a949b0209054626a83f50039049e049872f29f241a4540404d808a004400d8983060e00241c285cb005229f40268a55063232441e78d7112a2252c7098881103e228498a81db0b6e16cc0508cb30271013600d804500220c1c2e5802914fa3564513832b1f3a0de402680db1a3e4d544e74017808a004400d8983060e00241c281931f4a4f24647895f12ba322c5f488a30f5a32441db83d107a6295419580170b963e7453e85b70b66190409f84e7144e0ebc72b89cd06f2105441e8cd706b2064406d814b085a0404262850f0b11005e022801100360c1c0c98fa5191e25745f48c9114aa1eb41db896311e6049c704801710a625d200bc01b060e005c1a74127808a00443ec8a8727d2422c54040bb88620c3202cc787007f1e141ca401b807e006c38380bb22ee016409383331ada05940af86c91fd60eb41db81931fb23724022412780b202ec7cb863d0752049c36a844302a24d848b6415180b23e5c1d4863d024e1b5422184d122ee06c419585d90725049e05d80591f2e0ea409393610a021b6401f801b0e0e011401485d91b8e0542093cf970656016422e85730ad605f42e24059a2ee006c05d82571f2e0cac09386c10d7e0ec4164805902da1184232806b0e0a08ac0c48b4f0e461d643ae87570ade093c3cf8ebf182505b62b9856b03121712093c0bb0036095c7cb8127031a278c230816d00d506368bb80bb0036095c0d88009024e3e5c19583170c7a10b401f87070182502c2d48045005206340f982910d9601ac27084611a222c3c238821d0e3e1cbc01c8d7114b626dc52e421d88e21c1c0c9854b008a1e243dc895f12ba371c6e48c8b103e228c15a964b0b1216dc3148bf1020205c462941f38c7a0ec436a8b5d088615aa0d8c1f31609063601f8f970656295c6b88044824f169405d801b031a095a01fc01b017645dc01f812702b2095a093c59b0319) (ReplayFast.packedGroup 6 0x5fd49d2404d80022652024c1b9036a173cb2e80be808b132c5fa90370c7a059201cc00115a22a6caf48e3c806715642ad80cd16d500a60008ac4804f560c27e832d28424eaca6440138b4e24a2008c0112c7e1e3c0008a352a722b42008ca5314f2381c1bb400d8f1e0dc2005c0010e8a0682000c00b0002045c019400180160034000802700260ee41f58a2900da2c32005c0130002009c1dc803910ea0d1c440800b0f1200a41b8803d00120faca268795281a152c7eb8045002228bc11d8b4280230114000802707d600e44408fd70f1200a41b8803d0012152c0058011289a0dec024881f0ce60a840bf40498f2a235a022c001004e0fac01c88811fae08b43c4802906e200f4004854b0f2a322c008800b289a1a8c71d40398002009c00983b912a21eb40224033801a28a49aa80108053004c000802707d600440068029006622644af917b2c52311c8308a28806700340088049001a00cc005800100224d545b940338026000401383eb00520ee465889650ff221d41a380391d46082444093150016513495c83df00660a5463689dd0f2a400201cc039002200345488e9f26aa28b201cc001004e01347d1803912bd0136006801100930aac02240398026002c000944d11024ae411688750092009c1dc83eb002200347d18b7312ca00e43fc92828093004c0008027196201244ae40398d5e0004013837b04f207e475140138016003452b8001004e0fac008944d0f12004c1b8803d26aa1d92009c00b001a00449aa816080230134008801302a600a4005800d0002009c01e82e700b6296c51d80390089016e014800b001a0004013803d05ce0fac004944d077201dc79d92990846290402d8a4512ee0c0417d854b008a1fecbbb92091c3e18a40a440778002009c036c897009344ac0224013802600a4005800d0002009c01e82e714ba0fac5239189025630ca009c029001600340008027007a0b9c00480110aaa19b402296ef0f5e152c847809b028a004a01cc001004e0fac005977b0bcd004e0058001004e0faca2680290f125dec3d693671cf6007480a8d7112a22fc404f81c9148a21d41a58551167100360058049001a01b40098001004e0fac2cf944d0052011404d96ef2ef64bfc01c812f0c0a03045238a450ae21894a9740138026116a036c04900230114000802707d600a40058011150e29543028a3e8093000401385770016513402280112ef61eb44a8895710ea22043fc804907d629541a0815102090126000800b008a5dec3d689570ff2254444088750d72167ca268027283a50cc5b2834103f20fac9b78d151fa2030411680f305ee15c4be08b6e801b002c0008027028e003401482f4801b000426f800b004e051c2378049001a04c2024c02917dd00ce1f89054805300cc0148f81008a00440058001004e012452a912b228e21fc44b80931d923f441bd8253147d0126a8a80298002009c0058147032601140088001004e002c0148a5522560fc444b895d04323e8c15585a300d900a60199073032600040228ba3005100ce0008045001600cc024819300ee07eca2680290b362ff404b94328053002c000802700520bc40b0407780920136005804c80935454019c0450022002c00080270f122954006885d0012254443a87d106e2024c2d587d5008a004400080272076389cb798a80803700f4004400b80ee002c55c825b0016006c94e8a848037002c5248001004e0fac000802706422c8443f8be910ba0112005c033012601dc019929d0092002c05e8001008a006c01e80092a2a02344a89852811b0004013888119162e7cbbf810e803700a400d400b8b4a00040138b2f00160c84a8a80450326137c3f490ec801700cc2d2800b1eb63bd423f837f16dd002e2d28f9d055a00cc7cb88c30ae203bc5ea8439007a002c04640ef8002531c99f401b8326000426f9199003500ce07780e90b520de4505813d000200cc257925d06b653242ba40ef86f200046308d1f26aa00e4022801101dd03de5088b6281df2a0436d847281370114000802710f223d4146885c812701140088001004e0fac3a0408d808a0044000802703261f6484191a5144d01deb66808d00ee380a046d6cd008a023400080272a5228a2046c001004e15dc0468045002221744a888812d9a3c2a046c077011a00f439e408d80ee023436381e8811b023400080272d9a15dc0228ee50136024cc29828d11e9026e02280010f2a265c0c9408dad9a3f1c0048f2511ba221c0008d23004d01de03b8044809b0004725403bb19e3efa00dc001004e0c849b4904321625d32000c08d0076013402280290002006c32181e72a2a0a0a026c00100762a5400d86430002026c25980ef001201347568045253a152c3d48f8312a103be00d8643000258da04dc0010036190cb1b800102f62b0c04d800100362414524409b809a000455c401b811a1e2400d83712a2a00ec0008a950f12006c1b8803d0012152c022803b0136057a05ec5a50d5a24a204dc78900360dc4046804501ee01340008533028a297a00dc04501de25745f4801b192202f200dc01b0076000454a8e9f013503be01d8029191d026e5578533146100ee000804d1572026c00080ef0502064c524808d007601140f3823707ee37cc43f895d1d1d03be077804481ef000455740ef800200ec5578001009a)) (q (ReplayFast.packedGroup 6 0x29e455a9033149d01fe00082cd1ec201fc720878d1b8625fc5378a71147a250c373823711e62e845c6851712d901fe000984314ed0046000801d010e005c38f8083201a00f41f4840b2aa60b94b0387850c7a1374a9084ef2ab61dd43e39097292602cc1c183590021007638f88350fa60074241800f036a425c38f88350fa60074241800f036a005c01e807f291e01a42778f6280ff1c7c3e98e81002e1b4ca4b82b719761dd200ec0010e3e20d43e983e9023e005c042801d00fe0d14740859701e6026c3c2863d0166524c88680f91cf62efa04dc0170e3e1b3c7f1809a80ff1c7c03f409b8a362f8a00ec71f106a1f2c08f8017010a1db400e834500ff20d43e9807f081d007641a87d307d200f484b858f00fe03cc2d08599039e003c2ea852f09ae5d94059840f003a026c55f819b149d026e26b84cd1c0e2fb404d80f8803b000426b84cd15a22acc5268a350396270c00e8a6301370edc159809a823f005c0a493290e3e0d140718637007a2fec34e8fb1023e1204740948f066602342bd8f6682a3036c78b4149802e038c38f86370da200f41678a1b05d207b4034948f16f2301a088cc272dc64f6202cc00115a229dc08288e110b9005e01e86f3002e016401d87671aee2eec50d8b4e80b3005c36c8085007a002402c81111b8629e454d854b025d04460008ad115662af454c89710c4a02b62a5944280b3000400b8f4702d61b64042803d00121d1402c80ad15a22acc53b8abd0f5218944a8894b12ae21d444087f9306a33e45268545027a098c54440ad822e05ac01e80091b86268c53c8ab5157e02b4097878b282215542a985511276113c1908c272b0629941dc8b38815b29e45458545025d016600b86d9010a1c7c01fc001007a002401f83e90fa6177497d8fa11be6358444b89f314ed00fe01f878f127624e44a1894517d22bec61087f90f5259cc53c8ab5157e2e046ec81110c4a08ec1908ced028a60aa01fc00115a229dca9c8a34802f1b6402c8dc3015a09543b3871f1e8e2cb402c816b0db2021401e8745156a00fc0a48017157d05264d18577070a00f400481411905051646d8e1d1642154c3ef8ea482831e3449d8c23285e189432789450ff224e457d88a306324ab4100820911b638740e68553140a1f84420886d10120c143db84e519ea081c0a585b8807f000405682550ed63d1c02c86f10db2021431187850c7e18f431b86c3007e05641da93ab29b6582c4c49632815b01647a386d9007a002405687850c7e18f431b86c3007e05641da83e91d02370c282878f13462a6c55f8df50edd02b602c8f4702d61b64042803d001202b46e189a3156a2a6c80d8abf2822152c312878b19a660ac56e89391286251423a81d9064a321c47987f90fbe3c94b92836302222732056c71f007a35bc056868908e2016436c80091b862a6c6179312815b1c7c34f87670f963acc3e681b90a4a2d4c4d4405980023d1c37886d9010a1d145688ab30f5225444ab887519161fe402c80ad0c46189455e81410d3a000438f8ce30aae2a620a0c001010a2acc3a2871f1e8e1bc4568803d0db21ea44a8887512ae1fe402c80ad0c4a2af43118b2d04aa1d9c00bc0171956003a02cc16b007a00240a0813d06563e7402c413d800215442a985450f02267c9ea813c828300042a885530a8a1e044cf83b7275604f653189c318762ce410082090396281411f40ad80022b4401e80090db21ea44a588a10de23d1c38f9443062e02b412a87690632298c9d581390fa63a0409e86c504f504f61d9813f0b7612fc5a9803f0dad04e641a87c71e4502b60008ad1010a1b6401e944300121ea44a588a119c616dc056810512aa23cc4a888fd15660e147a3816b00022a6467180bb0c99009e0139584826f0d9c30c41318dca1dc2097cabf07162ad2093c8a30b6e2fa40fb87ad0712236a05ec6270c52059a042c6ef0c6238cc38f8127017a0214b4d87d28137063c0aa4085807a1ed40428981013618c438f86ef0d9e12fc00485dd025716cc094cc7d11c5049e318871f0dde1b3c05e803d0d52199449087be821f21747f64085813618c438f86ef0d9e12fc05e803d021e03bc093808705d64d5c3e985dd025216740424129807a00243c5893b176a2fa445183730b66151442e8a8a824f1c7c37780bd0c621b3c077803d106a1f4c09393571255049e38f87d30dde02f431886cf2c3603be5968345052e003c41a80ee821f1c7c31880bd021e1f4cb52871f021e1f4c8af86ef0c6202f450b914c821f026c05e85dd106a0a5c057c78b12762fa46b098268137000438f810f013628d40e586ef0c62240436780af045e000438f863115a202f417082b7106a0c3c3e9835107d24f5400e40af807a13bc28d876d015d043e000899f0c621c7c37786cf097e190c01e874515a2041447188491c66232c4aa81131511026e000899f0c621c7c37786cf097e02f4321803d0e8a026c544810f15a20414471884911962554089c1e12b25043e354803d021e13bc28d80af815e1372087c5a10eea0b8415b830f008e12ec25e848326ad0416000803d00122a642a58ce30b6503be26b85232926165a05ec6ef172d026e37781f0812f00f4004878f1272321c7ef8e0714ad024e01e800923e22a2a046c3330465013e368804f0d9d01de000824c80db3c9454d405b8c7a) (q (ReplayFast.packedGroup 6 0x406c55f8a8b0126293c21a93130be20aa48cd911b08ea27f201ac78b1276308c637894311e62fa45da804f007e2a4c54185df0069013e0898a80807f2fb41e883d3076e1e2c49d8c2318de01f45f4885d0f52228c4c086e50c4a273456e883d062e00fc25f86cf0da618fc31e91b106ba036c086403f8b6616ec0cf945a803b047c0088017010a1c7c3a2801d085a18f436784bf003200f4004803f1536406c027403f807a002402c803f1526177c0274059807a002480e8a91009f152c095403f807a00243da86250f162fb449d83d307a2308c5f48c6f0f52012c372891d101200c40834019800218f436784d7097e006401e800915a22acc55e8a99020a0164312854b11c621240278e81103e255418b92e6803b0004008811f002e021438f803d0012007401f806d10c600f4004878b1276250c61188a3022223cc6378385068a027403e8ab51536406cad9861b0c4a152c2d985b70ca2072405d407d92762fa43d487ad1922592c52b96df026101b601f803d0012021408f8011003a1d14036810d00022b4467193d51ab628d2036c00104a200fc01e8009010a047c3a2806d15a2026c559406d8f1624e4643803f007a004400b871f008e169c03e86cf0c7e0374036407d8d6e01f4278870080fb1374a4781ae80db169c023803d001215bc2b884670bb2061c09a80f300da381c7b58096807f021408f8011002e1c7c3a2803f04c600f4004871f010a005c008811f003a1d1401f810d00f9047601e80090a96406c6b18a36821b043480d95b4821b04344c38a9114521e2c0e58d6117da250c3db85e107a60f4447983670c4104362a585df1ac225cc516862501af1e2c05480a792761dc46f9407d80022a6413181eb146900fe000803d001200742aa803f15a22acc54c8ce3149a00042a58625133e029c04e807d068a23540938a76814f152c0548adf015e273441e80a708ea4c4c46a8c8b17d2228c477885d0b6e551c0a540a7901222a45018459014e2e4c9e785f0815f0f4c08640a98dca37cc70f88ed2271029e501880906ce22a430c8459135a23ba03ecfdf0a9602a488d8845109216da01fc78b1276308c637894311e624e46438941166a1fd4451803d0012007401f8ab51536406c527861b0c4a152c9898b7b1e4a551c30c81c90b6616dc23a80a709c627f201fc0011eb600f40048bed076e00fc03f834500fa443203fc78b12762fa408780ae807f3d6c73591b10da218fc1138bd5304100760008abd13262afc5568a930a96177c3c98dc317da24ec49c86e70dca0f4c4518c87139a1dc42db911b1421004608e80d70e3e005c01f825500fe0074008863d0cae122200ec32b165a3a0400787d3263e177409f801d0252024a008c53d0022120c4d540118c1200f42ea8011007e035c157871f002e0d14091806b01be4eac195934506b209c413587748247133428184950a5d047601f80d70e3e005c59683450b3231141568285001d035e38f803f04aa0e1403f801104a215dc08f8085007a00243a280d7178a2fa408e8c9114b904765f487a90f5a2fa4611803d00121ed41db83cf2c960f4c1e8897b2dbe1b940258809123a041c18b8323006204e45b487d30ca23a0422a8c4514a9041e3c6893915f6250459a88db039a2814076c23b1dfa2e8428b871881af268c55a8abf14ca189418c878d127624e44a28c23184e228c46d8e1d15f61fe4a758553039a035c1e6814116161edc27384ed0ca2080450287e1108221b410383050b7233d40a540d78aa6151418c93490402281443682690392072c59c403f80fe047c042803d001200fca2689bf134629e455a8abf1f4229941dc86250f1a4d2449d89390402222c46d8afb140a0e340e6987a807f03b4042811f002201fc3a2803d0012599c3c7893b18462fa48ba8c6f0c4a25143fc893915f6094438f8a791f420c841b588db039a08ec2a28a05151621b406b803f17021fcc24740ed810a047c03f8745007a0024b33878f1276308c5f48c6f128623cc3d487ad0dce1b9442e83d3100e23040768a69067a000a076c085023e01fc3a296670f1e24ec6118be918de1ea437287ad07a61b9c40388c110ba250c47980d7067a289206bc263002101fe000801104a2047c042803d00121d145688ab300fe026e9ea8be7112e00049ea87ad12a221d45318abd0c4a267c18c8db1103e0804104813d140a072411f407f800200f40428ab30022047c004807f00022b4453b885d12ae1fe404d8263087d026e0008a7710ba252c55e86251512151467c407f8022005c38f803d068a2cb4157807f0bba1f4c740848328fa14f4076809b0b2e175429781cf01665d94266806b2756063a03fc0010e3e021400b8ad1007a0954195801d023e0d143e98e81066e2af4559899f002200243a281070f5a1ea493283b707a61b944048825029215542bd8f9711860cb403f82b3013a28d447786d301ae072c41b83a7024604720a4c001133e20242828625151215141b3861906aa23ba083c00112aa23cc6ab8a350137120c083407f80020cb4828401d807a002441a8139052e4c7c1db86d3027e1eb425f88e10b71004600080170e3e00f4004801d00221f4c2ee807f052e31cc36886d3076e1e1425f931f027e16e44718849182e25543c687ad15a101fe38f80110fa6177400e811f010a01fa041c00115a2) (ReplayFast.packedGroup 6 0x194436e845880fb0dac11d814f02890106020803f14b6297c008806794c237ac53240418382019c01f8a6100fa023451d804114ba08dc40d408d8082006c0e3803f008e1ac451181cb0f2624e44a18c87184223cc09080f3011a2f646b0408d94ae3dac98996130c3d01f60338041003600fc250807d0f26011c4a18a23184223cc0e5812101e602345c38a56811b00fc6b085dd0b2d019e00d803f14c2071c4bd80670f26250c4a288f30ff201f435881cf0b4216645118a5503962f2c21a8d611622188406685dd0a6214dc25b8aff08fe10a421583e907760edc52f87d314a63fac77d808c839f250c4798939190e295c7b59313123e11c452a84b70b4e14c46778a2280fb00fc3c98939190e190c52e801b039e295c7b5931308ea01f42d38d61144501f652b854b1ed600fc3c9894311e624e46438a5500fa2f2ca248bd723360f9408b81d1a24641620e7c5a101f1019e00d803f038e019c0e7878d127625045f4892703a214c425a848314be075436c87a903450756318803f14ca01645f6977b1202074e74081830219074651d8a611c8a40fc36c870714be18c402c8900839f006c01f81c714ae3dac3c789391286321c479931308e2441425a4067807e006c358928f097a14c427c911d14aa1e3448f894314ae23cc31080672205071e01f844f08d64f5c52a40678d6200fc8ff928f13fe12f423f806709f613e4335911d042a2954a498bcb018242420e0c01114bd06f60818cd883771e3c01f41b98a8a49ec3d640bd8efa02f20d8c5df048d06be3bf8cc8835b307461841a18b5e17620cdc5af0c2500562d78014832716bc26e40098b9a00220c7c5c9001105960b2800882b7056c004418d8ba200220c4c5d3001105760ae800882c7058c00441878c0600220bfc4d9001105f62ff800882f7136c004417389a6002205ec77f017900160028230825f04bc02d416d8efe1f720b4c75100d9059e9bc8c1482c31c4c837415f88a201120acd66100690556b19805a829b00840b4414b89f22ee20a4c63b1de505060128b6a827f01a489f413d86ea098209cc725054504de37b84a6826b18ec5bb41138022044a098c62f06c904ae2e380088253173c004400180020842093c001042504960008ce2824700044b8411f80022b9208ec00103a9044e0008274822300042b6410d80020a2a083c001306903860008bbe81bb0004b6240d780024f5205dc0012d3902e60008f60813b0004ba3409b800253f204bc0010705024e0008a4c810b00044cf407d800216b2036c0011595017600087d680b70004568405980021f6a024c001153101160008a88807f0004531403d800228d201ac001157900660008ab2802f000400b8ad100220dc43eb80190bba178c00480350e0e1c84706944b02c60fa42e785c92812134c365943907224f5201ac00100221f5c5688a89002e00641b885e3001217bc2f685dd133e00d44a8894b12ae232c43a888111121fe401e8a771c1a0fc41df803f009204fc2e785c9008a134ca1c81d300d605ac02c89d105b225c41c64059907e27bc0a680a10ab501260008a7712e20e3a022c00106e229dc1f88ad117ea173c5e685c909a63d6ca1c806b01be0a7ca39800f082202e201fc00115a229dc1df801106e20fc42f1881314c500f60228049164e00fc01e9439073a2f3419983ae809318fc1a28fb905320cc47f1815d300e0eca01ecb27007e50e41ce8bcd066600f2022c32b024a14eca1c803f0b9e134cbc793ab007900fe0ae805b02c900f65fa8e57179a01240074035800200441b885e30012177400b8ad1133e324442e87ad14c60ddc1e8832b024a14ec716943915664be456c82cd008a003ca258163102e012200cc01106e2323c0008a8900220dc48e88377015e267c3a2895f12ba258c02e885b17d223cc0048c910f521eb46ab861b0c32298c36c83d1146a06f429884eb0a76201c61c81730ffe2304325844f008624c4b4885a1161229343bd80db04e63d4a00bc00115a22a240088371133e1d1454c8ce30a8602bc8e88377002e00247fd83d10032019c27084d3139a1d3455e8c8d003a257c4ae8a0d11962fa40f08d42803b3cf42888810803300044cf93d507a25e3c1f487bd1806257c4b188cb11e6350cb9286190a120d9a00bc01106e21d14070401180021d143da803d00121c7c0428017023e004400e8981003201644cf8ad115662af454c8ce3151200fc05780a9089e00d46a140598f6a260401e80090e8a01b402c8a9b151604743c586b7008e247a036c02513064fcc4c3405980b23fa453e8c5d01ae2a0202cc059203a17843c58bed17ae24ec4a183d307a2115c00188f306ce385a02ccd61009f000c5e2403f80021ed44c0803d00121d144cf8ad115662af454c8ce3151202a405786b7006a564c22a803f11de23b46458be9114617c49328cc3020900fe000899f0c32355c2988a350006011c46a8539096d00d64638bb51196321c47689510be218649328366803300043da8981007a002401a899f15a22acc55e8a9919c600645448a4d01521894057880315be27344048327107a335c4128377068a027401f88c7176a2d8464388ed16f604da01fc0011512338c4e0959301a611546ab918b00e500d601e80090f6a1e2c49d89411272250c6118bb511461fd459a8c8711e631bc01a8ab51536))))) (q (q (q (ReplayFast.packedGroup 6 0x2afc96d8f3d049a07ea0abc78f1276309c5f48bb50432055c577922103ce128c124824b0f1e24ec5da84a304921dfc1394141a44205045c5824b813209ca0a0c78f12761dfc3c0814081331df4314809882af0a043c7893b184e2e2c0ab8ad50f1e24e4af4824b153502663138ff301310a0618c8219838229944bd8a5b14ce370c3c7811503ce1b9c49d89411272250c5f48b35174e23cc3d690c707a6548c5e8821914ad09ee1eb80d125fd05066118bb517d233a446d92211e820c7c0a098290ab9070e02b89cd11561f7c22c81c284f3004456341e982ba3d1c0f442758c4a316c59e8bd084e71e4449d8ce90f1624ec5f4922118462faca1889cd13da2b7418f814130162e72138c9c300b502c63c78939190e2e9c2fe80b0830f000c49d416384b61e2a09ac9e9100e030c1048342823324e457d8941124e04642b4874e810318dc04086a5090e061c6df412b828a003a040c13501022364509947302f604a2007c12b031e058c007426b8d4a3c9a0b0c6a50c6e0582132ca6115760c647f7425f8a8a3d22077c0ef0da108ae115878f12722bec4a0892712762ed408c856908f908ae11586ed07963d0a05ec5450632099421a8085009204946a894490afe00f4298853708e2011c25b844f1a86234443d825f017a0c52132c0d1079a483a130ce1d0266236a04cc14d01320d0a12fc209079636c20e8c72f0c6e236467284812d7906fe318872f02621b440df9480805f15142ac8bcb1522177c70a821d232a00bc0e8425b8bc6151449d8939128604545da88a3174e144c479802f0ab216cc28891f9086211b211fc3f7127624e446d8625047d09663c789450ff217b42f78a0904b107ee312878f12722e9c4a08b351276308c62d8ce904b620544f281fb04122cfa12dc6250f1e24e45d3893b284633a456e89ef13a109662f685ef101601d4418886f045e072c8a48cdc84a717b42f7825281131e04044803084af3dac6474255941225a2129c07501e621bc117424f84ba0902126d83d31a9092e2a18e2f05a5008e012802100464eec4bd42499802261a123c31b077247bc67342438a8a635211fcba715f617e49368a1c84670c642228e1d0c5a1f9408083088463121c79c422f885240d4212422b89da350a112c54305a5087e2a28ff283f70c7417c414387720c6c613888b1c3a236c673834122ce0e342a985b10286075c6b087e7104e02920e1c201173902363c78939190e15fc23a89450ff2250c479893b184602340fd81c318f108760e48b868433128c52e417f82f605fa10ac4370b65066e1628938810f021c0cd400982e600240f4c1e902c61c82109ca251c2a29aa03ec62506420fac03e419383261b5a108cb9b0ca9081e30c82038bbe178c54e41ff8b2248442c741fb834a4fda06ac0a301a907de1f9825e83eb1664121802882ff117445b412b82fe04aa0f9c62f0d2e2d520f8cbcb00b507b63c2863f0c7a319a0f5c1730da907a60ae81e91f7205920f4c17b0c7a1b3a0f0c4070e2a08f410141df8c76391a009c2430025076e3c2863d02ca0eca0ecc7110b1903fe86d8f4080f718dc398807a816b1b3c7f1817300d502b6056804881670044014407b82fe1b3a037c54b26be14442fe93a3221222c2034ce79056a2022009c15300d201bc009802908d601ec3c780ff0b6a24e45d382592f9901ee01486d90f1e16d449d893917d22e9c3d495e92f9901be358846b08962b5c3c281a90ae610e4c6640138036054c034806f1892004a037c1531571004e014815300d2027c0098319152a28c43c680fd12722b749788afb1d11004e3588153008e004a034c59904961cfc35895710c6602cc2c885dd035201a4b4587b912ba2fa4b6d8c2500b501a6125873f0d6255c431980b508d606a43c29191018201bc0ec85b5003601ec0d080691ece412ca26834d158d0766125873f0d6255c431981a9016a1e14060846b23221b6401480ff0cd60e740fc85b500f6412ca268bc083671aac0d941d586b20d741108096827304c43178693214a04e439286630436092417f96e11b95073e31984650cc506ce1108c81036619aa0e3c59908d6464418989d7160601a40d041bb81d21e1c0d9899882fb164414782ec82f32e9c602801c828b061c0be800e8243353401f40f99a0a063a079c1c90386314203dc04100f601dc52f409f808219b401f897b0036051452d81bb0d3a1a943c68a61147624ec4a089391286308c49387f5190e23cc0e380f314ae4c4c2388a5f0c6e1cbc9a3822d261a4a7c0fe809f0c4e465432686d903fd027e989854b013e1ca4722903f16c64424456409fa6263c9429a853708f622bc3f08807013e446c0e48e7902f103ce02081bb007e1e3449c8afb0d4a048424380f90b421a0407990d8838f01040dd803f0f1a24e457d86a5024217747b5848701f21684340859501e703cc085836f2a6231a20ddca5f0082006c31b872f2b0e06ec3448a57127211c461e41458036010401f869702a629543c7894311e605146ab8a23038e0a6c52f41c7806e011c48f8a56828b01043178697007e1e3c49c8afb024217747b584870d1a08b416e836e8243010452f8637062e1e1a066c4e90386185c4e884210b65023626388a7061636dca17407d8f1a24ec46d85530a8a38744a287f912722bec611836b04761f7c452807d16be) (ReplayFast.packedGroup 6 0x3d045e84039801600e452e8bc5264a2afa01cc00b00461e3449d8c2317d231bc01c982515a900e63c68939174e250459a893b17d2308c312803914ca05fc026cf3d033900e63c68939174e250459a94130c4a316c643893b184e308c3a281b71e7a274402880ab153600e42a6854f009a1f82028c78d12722e9c4a08b352826189462d8f3d102221ac4e888df128a1fe449d8c2300a2014c1e681c904d21bac6d040ab8f1a24e45d38941166a504c3128c5b1e7a274441189450ff224ec6138c230aaa02ac1e5820929d64c74660831f23464df2055c78d12722e9c4a08b352826189462d8f3d13a2201c3db85770f1a24e45d38941166a189462d8afb127640843c083f70f7602ac67b41279e7e08f409341d98dca370a004c18d0de200220dbc78d12822cd449c8ba7127618946118be902fe2bec5f582748073189446d921b063e2b544d18a9b007217f44f841a784ca1b6c19c41a58f1a24e45d38941166a504c49d94830c4a308c5f4817f128a1fe40ce819907f65c24330822e833b3994133417f8dce1eac158864e828f1e3449c8ba712822cd449d814707922fb20a3cbe92376189462d8bd108024b62026c62513460c74100932d257a0cfc5af865102ee0c42005d7df009a1e3449d8be927d2002a037c8d9081a01da005c04d0e8a002c04f8ac7010e1e3449c8c8715f61d1400d8a9b262611c4037408780b2633a037d347045a325403b404d809a002c703809e809b002c13c8acc80170134005804d001e008c0378087033a051c3c6893b225605fc537419dab222aba0bfc78d12722e9c0bf8333033a1ef48f083e902ca37a41d7419d8bba3734af24147801e0134ac8808780461e3449c8ba7158e021c0b0865e810f59d40378ac7004605fc0438a9b0b322cda043c5e907c501be026800f00de1e3449d8be91e824bd49f4878d128623cc49c8ba7127605044c788070bc638c46f981d90e8e58c2037c0230f1a38c449d89390e0e228c5d38c87158e021c336826b00de2a6a043c6371146178cb3a91e10cda01bc54d8dcd171206dc04389a880df178c2a5806f262505063708dc2817b2bec5d38401127e1ef2026c141159e02f40264141801e051c0a0407b80f62d020a3c00f1c0e051a0abd76b191d051e026869f001e1e2c49c8afb158e0a745dd404d809a2ad4558964b028e382a0aac3f70525051e55a805d02690136007804d0283381c566404d801e01740268e4f026b1b640f380d18c6e1c7434e8726809b01340a38023001e293cad98a790f1a24ec6118c27022605040aa90990efe2b1c227834301a204d20a0c14714f2008c36c8ac7026b18dc38e9329016a06240954113abd20f8a068c0c11e8e06242b9404d809a38fc56780bd82262b22037c21500dd02863c78939174e020e0848bda809b003c0268ab70106370c55a4083956a079c31b86d915621c7436784bf0f1a24ec5f48f41128623cc49c8ba71146263c33685e31c62580c5ed85b90a2230e40ce82fd054901360078bab009a370c02681550f1a1df43bf823e809b003c703800f134656cc3c680831276250c4a283851846309c45188f30ff2028405e804d0392338205ec1090fe5028602984ed09ce19449dd877d0c52189c97b85bb108202843f2404d93462c2a007ca5b14ca37ac52d878d12722e9c49d8be914ce25ec5328a61009a09149328c8f0f763034b8485dd1b861c1c0118afb174e19b436c81e70dca18dc4e689170e2e0b34936944d016a0624007404d94ce19b402640918bc63b6a026c78d12722e9c79e894311e629942f18e3117b62fb428882a5083630aa011c1410046006402680bb00da016c02280350c4a1b6c01f921f0f52254447e88cb18122b9c00d802d00890136011801900b6050403686db008a1ea44aa88f312a2322c44088cb007e013400d9253007a2d1404986a5006e02f2026c02306e2006402d814100da1b6c02287a912962e9c4a9892712a2232c47e803f010a019c18c8f3d1eaa09ec026880719e6059a033c3d5041248aa026c9d103b230a48f440238282057c0a080d10046263c55a8a5b15622ab43c582c317d624ec5da8be916261eb48e4833b1012019c00d804c80cf1514130404d9562250c4798ab512762fa43d4898f100e0aec4578939174e250459a8ab704da04545d692cb01b20b6c17740238282008c0a0806701a2013449d894311e62b344d1809100360692068c0d115162a040a08deb150d0346bef80d10282008e011806681a30504026894311e624ec56689a300ce024400d80d0812333a44518c27176a308c2a28bcb0486087c58890cd17ae08a457384551ae6489c3f283c1108222e404840d18282019c026893b19d224e45d38c27176a2b344d185b52596055c18c8f3d1eaa27444f78ff331aa236c09a80d082af01340ab8938834b1e3449d8c2318de24e45d38941166a2f8456a8abf171a1eec5a487b90c4a069428a825481a3268c5668a370f1a0c6401b893b128224e440e8a4f2b66308c61387f5244e44540d38d3b01a207920a0c14103f7005c014409986e2016c0928ffa80471e3c49d8bb5184e2fa491080991846008c13940998efe02620abcad5174e3cf44d195e9044a2a6a0a0d7d904325f743c7893b17d2050400882c082831e3c49d8c2717d22ed410c815702821e3c49c8ba71276309c5da89a315aa)) (q (ReplayFast.packedGroup 6 0x3e000803f00b6019c011400b9eaa02c2000c00b000229840078a3b0606027c533878d12722e9c7aa89450ff224ec5f48a6512f60914b84947708520664088400f8016027c533878d12722e9c12b80230016000404f800f0d322984533878d12722e9c7aa89450ff224ec5f48a6512f609143dd970928ee1c1c60e81ad03be55140c881108017381c0308a9b0f1e24e45d38c931c0e0154545800100c22a6c3c7893b184e0c64838893915f64c545da96e5159a268c0058643004619b411540619c0e018456a802300161a5cac38ac680c30fdc011800b0f1a24e45d387bb0e0e41a202ac00b0083054c011c00101fe006c020805500b6021406b806d006a0c640308023008a190c64881b912a2254c4ab8d711c2618ac3168881124e1fe406487df0fc2212c051862d024208340b680b713090486a3b93e7016f1c2c0fb40a38dc21b8c0a6406181fe010402a8319006a0004036805b00360184024854b0146006405b895110ea220440f8c3b03f2188c98a8319039a021402d846b0cce19a435886d9012626144e5870b102902de02a80ff00b6324402040a38c4a31da030c0ff00aa007403081210051018602a800100b607d404e405581fe010400d80610286268c55f8a8b0f1e151418c893b12722bec64381cd00aa2a6c2f880b704662052030c00b01fe010400d80010286268c55f8acd0f1e0c6402a8a9b158e152c0d1863100c20ffc5274055828603fc0208055077229e40908ac680ab050c07f804106322cec5638143157e03fc02083190f1e24e457d81cd003624ec70e888b184e268c0908a791f42376412380a3047601520a1c0ff1c0e0102090c0010237016406a41138c4a49ec43040ff800216d407f805b01ae01b401a870901ba502207fc0010b6a044c7038001021203fa089c00114ba09145d68a6080e724cc0394111a59627448e48806820b17dc0a08c5080c308dc49d893900c2236c57d870b037a0dba009c599002503fe55f80e1975a2b32029cbe9238e1014133400180a602cc00040538002004456380011c0e0702000c05306e200fc02d800100cf19b400e8643192225444ab88750ff20552029cbaf1c7e0004033801d00a607bc08940cb8e3a1c9a029c01d0002019c02996f70f1d019e5d780010196044c0008067019629943c78939174e3cf4545894318422bec00e862f0aee32e40a28109181a1eec18c90cd05e62762065c0cb1c0e548c52b40cb9c0e128c52f4067803a054c0004053900a2694851400180a607ec5d7805301960004033810901c1032e02981fb175e014c0008067157e1d143c78939174e03cc12880ca81e7324c54d40cb8f1e24e45d392db14ca268c57d857702121ef418c836b04b233da033c78f128623cc49c8ba712762fa45da801d0c861d146e18839022a1eb486382b51b5629749f892db102230e441084ed230a15642b081cb18e100060008a5480a70074065805b007e0dc401a80530236024a029c37100a6019c1bb405380b644ac1f8895d188e014a033c0670051032e00e878f069257f2061c18900d5019e35586ef18fe073c199403b833e16ca00ec00b0032007402d80c300da4fa44a886db007e008c2aa806701ae4d8c9158093040200a402c806d019600d4037803a8197006c02d93e9129622844448953124e25446c088fd0db602143128dd7285e24f4065837701aa04142728431116a2e1206ad37503a60772065c31b288628144ea82d68187002c059801d8016006400e80bb00460dc402d803f00da2bc44a58ba70186016c5a2809302c200a2061c125191d0076005805b007e00746f1804906e20374623401d8016017400e80a5894600a2029cf3d00b60c6c8958af307e23e8c43f88970a3245e41a980a313b1007600583710032008c2aa803500a600a402d80d7007e02142aa801d12be25744b2887511022fa43fc922125f23d043f6882701ba048458680d4803b1d141b8805b28463cf400e936315de0b8c4a88957041236043fc9413102221ac18280dd262d00763a2837100b6021437386e5003a17742f1800903d2063c094818902f63244035833312a2255c9218d810ff20fa4a09827104a5007637286e70db23cf4a11989d0f72007407989d10e0e273405280ff12ae14c43fc8f08814b488497c8f41100d014e312803f00b602141bb831b22560f14483895d18b6504c202881500ea2744412886900a6030c3d5811105c625444a59125103e2224b86816f0149030e1e2831b0dce02ac7a0894b25fe384c444816f3005014e02d803f06ee0f14042805301561eac08882e312a2030c10488fd02cd02ae373828880a70f1418d80cb25fd00e67928b87200e31d2005d7df001600e40298abf1bd62aec046c011099d014e01c809f0036002c01185550c4a014c3c6893b128224e44a18c2317d2249c64388f318de02ac56698d3158e01640a18645043a4c4c2a585df08ea236c046831f2142070a0a1c01b0aaa16640ff818303ba29e47d081428157002c029878d1276308c6378039013e006c3c6893b17d23d043128c2302fe44ac49c8afb12822cd40ec8809101a21a40d38781140a080411d8efd06d6078c16f828680a700e400880518f1a0ae449d4039801600e40288abf1bd62aea028c00b00721e3449d8c2318de24e45d38941166a4c8c2da862518b63cf419a8be92442) (q (ReplayFast.packedGroup 6 0x2c2050c3d304cd019600080e921de560c23382bd275606849a28065030238dc113409f800203a42d398210ae206240c6845d00d64d1410b8165027d00de01b8ad50142027a05bc00106ea002c1958de924b900de000809f0e8a045c1318037134e2a340c3800c806f1d1408b8037012b151404a409f813e00040078ad5022e002c195878b127624e44a28bb5174e2bec3fc8f3d02122ea462387bb181a57a412e802704822a2a05acc470f76303412740b1899e002c04080a3800207a4051408180021e2c49c8ba7001607a41958de91d8e395c60583e9181e10543dd8129036a1c1c366817b0d8a020405a409f8f1624ec5f482bd0002002c0f4809f01470a6471b863f27561bc40f5409f8002002c0f48375065637a472b8c0b181e10540d58129036a05ec0a840378002098c128898315021e3c0d2893915062e9c01b8ece80c301844cd409597ae009402740878002382c6bf8d328103271c00040678d521c9a013c0270001004e3548ef68017004c033808100160154563406780162ad404a8acd0f1a25143fc893915f624ec53c801301020c8400d87b5134619b40438a9b0a96236c5638067149e3e8469190490606040c08083bd01ee0462043c00b012a004c0408087158d025600582790103002c3c6893915f62e9c56a8a7900262b1c57980950e0e08b41188cb1153501f600086d9027101a60df800080c32e946cd400b802601f4005841700ab000400d86970c5e1cbc09b8f4d29021a2450d84850902064a005c78f2d26004c03e81530016015412f878f12762fa43d486d9125e113c0304055802601f434b862f090e41a4346805500d207ca02ac00120d21ccc3178bb708be5af2005c001002601f434b813702a6020426f809f0f1e14ac49d8939176a2e9c57d80231c020004009807d0d2e18bc497866508d2117c10d806b01be056c0b580bf217a004c03e815300aa29ec0058a74813f0004009807d1c0204c2040c0010d2e4f2c7c6807f806e020203ec0552c3d002e5348a6b2c1a4f4400540699c020522033c1d1000101863c7893b176a2fa42ac97f080ab000400980550022370c36c813903cd0156009869d00aa1e3c49d8be90f521b6449c8ba700c225143fc84df00ba004cb54871d0ee60bdc7e7406182ae29ea02ac0130946105a029c47513e2271413b401d8f2224ec49c801d11b501365da802300062a1a00ecafb190e0c22009c053003a006c030804d134629e45668a370f2624ec4a18945176a23cc3fc8b8100262a2c2a284351b762c4431083e50315004e0268061003a014c51b8abf0f2624e46438afb003601546a08e1500262a6a02ac00f009a00740298a79159a2afc4d1801b00fa2ad2026c001003a006c03380690f1e24ec5da8be90f525aa436c863100aa0884026405580ce014c00e801b00c21e3c49d8be92d5218c43d486d912722bec4a08b352cc2016402a807f12021c1c0c18e2907d20432048cbff000101a6033878f1276000400e801b00c2014c5f488a30f521eb436c82b50896071c3c7893912862bec6438c2111e6084cb3991c700d21b8458888070122152c2ef931318ea1dc42d99761086e18b450a409194324d92034cbc3152e3864519406180c201a4000813d017101a6030801d14f2006c0488069151502460008263017101a62a2812e80c3014c02c806700c2007400d80752cc21e3449d893912862ed45f488a315f6321c47987a90db24cec3d681412d520244011974d021e31d40538069223618ac0994091800218c42d0890103063fac0be810b04360c4c2c984970cc901d600080e90b4e329a038c99b009e2a1a033c0532c3d01860008053003a006c1ba878d12762ed45f4985304420d7c0c287a90db20136334844f10ba0132029c01d0022014c563405594423b2c51e4053803a004420b404da33a29a2020d58f000100760208abf15aa5a2407080010082007405c8c7b158d0106bb481590082137c5d68e4114e90106bb4801d00ba1e3449c8ba719521c1c49d8be90f521b64354804117da3b3431887268083000400e8c7b082d00ae545816315a9008e1248982803b008c00e8a7915aa1e3449c8ba72bd23e8a011c57700560076011878d1276250449c8c1718462cd45d38c6f003a01045388a7b147a29bc8fc91531e7a02445e8401d8f1a24ec6118c6f12722bec4a08b3517d2013400e8ac1018e29446f38625064207648e391531b162c844038517143100763c6893b184631bc49c8afb174e250459a801d155a09f4522401d97d246ec00e88fb03b2471c202832124da17b4628401d97d20072026c78d1276308c6378939174e250459a8a7114f628f45379153009900ae4d18abf14f22b5455a96890c4a0c840f0878d127624e44458ba715f62f6c3dd8c0d080a02548218075101600ac07a8869108610cc15f91251739008e1288e41004501063c68939174e01046978ab680831e3449d8c2318de24e457d8ba712822cd45f683c70792010456085b50c4a0c843a281d9024e236c404880d140a24740764041828e178c47d403f95b2186a011d4d114e225fc53d8a6f0e8a069200ed1bb00a5003e19b80018002016c06b800f06e2006c02080450f5a255447989511916232c00e8643007e0c640118049036206e2011c0010082011401f805b1ae2033c01e801d00e2008a020c0410039) (ReplayFast.packedGroup 6 0x10a43fa8095021607e410890d5019901363da83f307ea1c6a023c00f001a1e3449d8c2312722e9c4a287f90026293c0188acd1282249c72295370e0e14340208a9b15f62cd455a89a3046e2d7c0238f19189607f41fa832500a5012e6498ad48083003c0068acd0606002c020804300b20772023c967285e13a4017404180362b54084832f191d00c60078013149e00343c689450ff2250459a8ab5159a58dc36e86df005e0fa40848077157e189408e8d8a805f003c0068acd0606268c005838520924b540674013801a003c3c68939174e002c01780131536010494b8abf15aa01bc5634013802600bc128800d001e1e344a287f912822cd4493893912762ad456689a3001602540138a8b0a8a00c40238abf00b2310a023cc230c4a24f45af942f103a018c22a83230fd61f8442881f7029e0282018c02f001e0192009c02f001a003c3c6800b2c6e00c4009804100de2afa020c02f001e2a6c2a5800d0f1a24e46438941166a2ad456689a30c4a107440e8323064a03d4545867713e206ba009c00d001e1e340178031001658dc36c8ab50026188c3128abf0e5e03bc07140138db20034b1b800f0f1a00bc018800b012a009c5458545159a2ad436f86dd1276228c5da893900c620741918bd70ab62bf42d085dd002500c649c8ba7001e010a017c00f0f1a24e45d3801b15aa323caf4800d001e1e345668939174e006c56a8ac702122eb455f87bb0e0e09aa015c0950c6e1cbc1a2810c8047308c0308be91562292c55d8a9702d21b9c372804b1e32189411b891d0cf6145c23a871900620b5416f92d5101100865588abb0dce2f42009c041008e05f41a287351fd63a0409d8f04801f370c0158021005e097c0078013001a045c36c878f127624e45da8be9114601345d380230f5a1b84371808d009e2a1403485b4805f003400580590026310c017400f801a00ac010807502be045c3c58071127624e44a18deb176a321c479800e80eb370c0068059001658dc06a802f8b6a38fc010c00b002602549e58dc3001a006c2da800b002600840c8802b001a057c3c5893b1272250c4a28bb5174e2bec47987f92a4600ba015c02b002600e60058095279500ae3c6893b17d21ea4005800d002602dc04a86d92c6e18dc9948bed076e042c8d883691d0d008636c807b2c6d004e0068117002600ac01c825f00421e3c6e1893b12862ed45f488a3009a23cc01187ad0dc21b8c03a8079011b045c66e817700ae202445e882513ee023203cca7d150630dc3a54075947e291c03c8a40804303fc01040398026003400d85b50f1e24e45d39572805701d4010c00d00261e3c49c8021128623cc643893b11462fa46118061001a002c1c286450f5231d401c87ad0bbe152c0b88843056a16cc27387ec80432e9c00d95730b69004e0068059022e002c0808013020a00ac2da80d503ba2a143838bcb0f1e370c010893b1272250c047800317d223cc58893d115724fc421a8a4918b20fcc43e4105801a006c2da802b820215dc3c6893b127225145da8ba715f61fe464781051e7a17b40154105801a2a1c7318a828027004c07fc00b012a37a407f410180ea004e00680590016004c080810501aa133a082c00d022e16d45b685e317961e2c5d480af00e204546e1802107f21b8c0824101802600342bb801b0b6a2db43c58115127624e44a18945176a2e9c57d88f30ff200be863802b822e0fdc3dd81010481004e00680590016025405c802721de26646e184fd0db258dc3c680c901ae035449c91b10b6a2e9c374916b0c7e076a006c00d00222b1c006801100361d1408b802b0f1e24ec5da80130046000c542401380ea004a007c00f005d00060d98000823307b4000411183aa0002087d585000104362bd8000821739ac000410398f60002080c00f04b903fe245800081f32b5c00040f786be000207ac263000103b60d4800081d7310400040e99f1a0002072cec700010386098800081bf37fc00040db855e000206bd3450001026e04d800081a7560c00040cf801e0f62064d3ab0001031e6058000817f03ac00040b981d2000205ac00f041d0286007820a812b0cac000408d801e034a033c3dd0001017e110800080830dd4000402b8002003400d800b00260cac0dd80110e8a045c04a8a84802700340088ac7011a00360098745001a010403a802a80830004005832b001a0104009879312722e9c02f805d15aa042456387bb0c621c1c033401f80020cac318801f125a15ea02fc0010dde1bfc1ee815d01ca017c91b40839c120002020c00106ea08840c28040809f4a5c53e4013801a002c03a8745022e004c04189a7009e2a32041c00d001638fc009c00100ba04f419580830dde18c405181e90026019c06d8bc70e41020e000805d0d5204f419580830c6618d40ba8165027e02fcaa8946729264eac805814b01f1020e00086a907de44449d5806b02ba039402f9550801b003c006808315161e344a287f912722bec5d3893b176a2b5408b8f3d021202d2041c00b013e0034032c78d12722e9c021c08315a900de54185f90141003601b8745022e002c05c89a7156e2944006893b1282250c0ec8be911461fd44798043013e019454e820324ca081c2a5821d0b66141c1b3404383b2269c5468d1b24ca2fb49f880ab139a1ffc46080430c9607f40ca40b99c7e)))) (q (q (ReplayFast.packedGroup 6 0xc05d801b0092152c09280f51ab200f2009c003000202ec018800100060014008800b0176006c00c86db006a0ddc0918861077e0fac904811312a2254c4a58dd711fa3604493888916be24f41c681d713a90046000800300d900060018000801f2b848ce4001800207ea004c00306e201240928da90131000600780090d26004400d872500fa0bfc2388001002603a49e5401380060014024812527ea3cca000c003001e0024008807d01ee000401e801306ed00460018029001e0044004c0030166000c1b88009007a003c74f80a50091002600180b3000a000c07a8371001e017400485e328c61b6406880288013000c00b80f50011005e002800301ea0dc41bb83f1077e017400781351d223c1c4a581250b3a02f2007c0030166003a009d5c70009003e00181fb0006003c1a48028801f000c009800f006a000c00c800306e21d140018005001601242f9854b01523234057801707f21c54c4e940912c60f441b380f0802f00142a58c8d0be602a400b8df311da2574aa380e72671005e002800b0dce25b44e6817911d5003e001800f03f500260048028801f000c1b8800f0026012404f8e9f0079004e0018017007a0dc46868012802f000c00780950026003400b80b9021e034c01384fd0192068466580d68027000c00781fb00060074014400f8006003400b800f00060ddc0018005012633c4083400f80060dc407a8003000a00f48d28376801b000c014400b80060212002c05b0007003c563800b000a006c009800f001a1e3c49d8be90f5a0edc0018095022203045da8cda802700340058003012a1e1c0768de902210016002801300050016001803900090046317869302061bbc02e80ca800b00140078ac8800b0014730800f8006020c0054005800a2b2455c800d0f1a250c6109673128a1fe44798939174e24ec5f48a3125b6072c252802c8003017c3558001025a1bfc05f80d6800b000c0058103003d000e0018ac7001a000c51b800f15161e2c4a188f31272321c002801b001600c40f88381153500160018ac700062b54006878f12722e9c0028acd128a1fe44a188f3170204240cb40058e8a002c001800f151600343c789450ff224e45d38ad51702096c79e81e9000a2afc00883e9018e032403381730e9900463dd8cad143900160018ad5001e2a2c0068a370f1e250c4798939174e2e046168f3d128a1fe44a08b3512762ed46118ab51346504c07988110fde27442bb886b11660044527800513de36ec7f989cd26fa259a008c251021208ba007c003158e008c001800f004a1e3449c8c8700a2006c0068a37001600c40084025957e2b3456a81091759004670a8a9a801f000c56380030f1a24e45d380110086003a00ac01b012a18dc015872f021a3a347e680eb081a0052001c4cf0006008e00580218c6e037a007c00b001e0022001c4cf1b86000c006878b1276308c63789450ff224e46438941166a1fd40128021003601040118a2d148a2ab45588a912e624f440a080fb0be2071406c8809047208d442780b5253d008e001802100821e2c49d89450ff224e457d8941166a00943da86db00450096010801103ce000c006800b2bb60092010c00b0042576c0f38003001a009604a8aaf012e021a010c025004100b6153803e804b00bc3c6893b128224e46118b35174e31bc0168dc317da0ad40128a8d006e2a02016c003001a1e3449d8c2318de250c4798be90e8a02c45288ab7158228e456f8d6103961edc9f883288013025400481e9019200b4072402f8006003404b800b012a370c5f686d9076e04649cf8e87005b46c404d401d812a00240f480c91cae039409582910185000e267800300360074012c54500160e143c58bed17ae24ec1e983d1004a2ed45f488a3005a1ea427680570fda22f442192f7086201ca00ec01d000600441654003899e000c010c78d1276308c637894311e624e45d38941166a2fa43d48be9001a407c9a58c8f07ee4fc42f785ed0f76072c2558020800700741288745005e1e3c49d8c23176a2fa463780470a8a1eb43d482b5000600b48ce93f1018a13b461c803306464ada023ca8d15020694541402f8e8a002c00e8251001a02540f480a30f1624ec49c894518462ed45f48afb0ff231bc0408a8d156e2b0451c92650c4a50c49f88bed0396202440683b7011221bc1d781cd07d208ba00ecdc3001a00bc37086e30db628b44c78aad008e2a443c589411272251459a8ba715f6321c3fc804b0036152c07d85f104fe03f47448475003a0c8c1928b0113e20bec0e2404b8db62ab43a2826c808f00bc36d8aad0e8a079c0208e63269500be0f3802f003600444cd8abb15621b943128041152e029c3c54041801600c6008811a805f1e3449d8c2318de00bc3c6894311e600340cd8ab714721b945f683d30156230419e402f83ce09440078abb15624d2c4cd81a4801f002c006809501b600240f480c900d60ebc05f81892c290036007800d0027002c04a8f74801b003c0068acd156a1e3449d8941127225145da89270fea2e9c64387f90026293c01895371c8a1c1c28680411536012c3da801b008e01340278a8b055219dc017820506d9013e006800f159a004c527878d128a1fe455a89391276228c4a08927006254dc722850d174e0c0c38380411536012c005801b0a96011c0269049076e) (ReplayFast.packedGroup 3 0x3e0088005000e000c36c86db01c20062003c0030052001c0008003002e0012003c0050006001c3188013008a1ac404880f90db2113c00e800f003500760088005000600d41b880dd0e125a52009c0030052000400280030026005e04e801f000d004e00386310d6211ac07c40078002002c0018005002200d400c80bb0db6189400d8013008a24dc90f87a9064a0c8c22a845712a2254c4a580071b02249c16888a1117a24f408f84c50a8a00ecc684013800600a400185550026005c049800100060014008800b0176006c024854b006a006431286db024a220c70f81fd015a487c5c28431064a17aa00bc0130002)) (q (ReplayFast.packedGroup 2 0x6436d800f1bde024a004c005000e000c0058011001e024c181837100321b6c3d4895112a6252c4aa895710b6249c5d388f30ff2351472280090e0e1c44118822d01ba4c34248400f800e000400786a500b2088a007c00500060dc4009800f2791004e003807f0026252c4aa8ba711e60022009c0050f52) (q (ReplayFast.packedGroup 1 0x1c000805500220014005800306ee003c0498371024610040458899112e22544408be9174e3034204826e800300040038009002a0044001800506ee) (ReplayFast.packedGroup 0 0x680070042))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h105 h112 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z3997,Z854,Z854⟩,(R u27 Z1547 27),Z2420⟩,⟨⟨(R u71 Z310 71),Z3575,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z4116,Z1003,Z1003⟩,(R u100 Z1775 100),Z2623⟩,⟨⟨(R u27 Z490 27),Z3782,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u32 Z1178 32),(R u70 Z1951 70),(R Z2803 u126 126)⟩,⟨⟨(R u70 Z668 70),Z3912,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1424 u91 91) u96 96),(R Z2192 u44 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3412,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z4015,Z886,Z886⟩,(R u32 (R Z1608 u28 28) 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3620,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z4134,Z1057,Z1057⟩,(R u100 Z1834 100),(R u100 Z2681 100)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3826,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1994 71),Z2835⟩,⟨⟨(R u7 Z703 7),Z3934,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R u100 Z2258 100),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z141,Z3445,Z141,Z141⟩,⟨Z925,Z4038,Z925,Z925⟩,(R u65 Z1670 65),Z2537⟩,⟨⟨Z421,Z3690,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4157,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1854,Z2730⟩,⟨⟨Z586,Z3862,Z586,Z586⟩,(R (R Z1292 u28 28) u58 58),(R Z2061 u112 112),Z2857⟩,⟨⟨(R u48 Z746 48),Z3957,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1486,Z2306,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3517,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z980,Z4059,Z980,Z980⟩,Z1724,Z2583⟩,⟨⟨Z454,Z3735,Z454,Z454⟩,(R u71 Z1139 71),Z1905,Z2767⟩,⟨⟨Z619,Z3884,Z619,Z619⟩,(R u27 Z1333 27),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2892⟩,⟨⟨(R u1 Z811 1),(R Z3975 u126 126),(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1529 u96 96) u126 126),(R u48 Z2384 48),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z4003,Z863,Z863⟩,(R u27 Z1553 27),Z2425⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3589,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z4120,Z1032,Z1032⟩,Z1783,(R Z2641 u123 123)⟩,⟨⟨Z504,Z3787,Z504,Z504⟩,Z1193,(R u7 Z1965 7),Z2811⟩,⟨⟨(R u70 Z676 70),Z3920,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1434,(R Z2196 u59 59),Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3420,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z4022,Z895,Z895⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z382 1),Z3635,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1067 6),(R Z4138 u126 126),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1838 100),(R u100 Z2685 100)⟩,⟨⟨Z561,Z3830,Z561,Z561⟩,(R u57 Z1235 57),(R u71 Z2002 71),Z2839⟩,⟨⟨(R u71 Z717 71),Z3938,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1471,Z2265,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z188,Z3479,Z188,Z188⟩,⟨(R Z945 u91 91),(R Z4043 u53 53),(R Z945 u91 91),(R Z945 u91 91)⟩,(R u65 Z1682 65),Z2551⟩,⟨⟨Z431,Z3708,Z431,Z431⟩,⟨(R u70 Z1103 70),(R Z4161 u53 53),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1879,Z2739⟩,⟨⟨Z599,Z3868,Z599,Z599⟩,Z1297,(R u57 Z2074 57),Z2869⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3961,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1491,(R (R Z2325 u105 105) u125 125),Z3257⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3524,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z4079,Z986,Z986⟩,(R u100 Z1731 100),(R Z2592 u122 122)⟩,⟨⟨Z463,Z3756,Z463,Z463⟩,(R u71 Z1148 71),(R u6 Z1918 6),(R Z2776 u53 53)⟩,⟨⟨(R Z628 u69 69),Z3897,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u27 Z1343 27) u28 28),Z2161,Z2899⟩,⟨⟨(R u65 Z826 65),Z3979,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1534,(R u48 Z2388 48),Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z4007,Z872,Z872⟩,(R (R Z1582 u91 91) u96 96),(R Z2431 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3602,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1039,Z4125,Z1039,Z1039⟩,Z1798,(R Z2646 u123 123)⟩,⟨⟨(R Z524 u91 91),Z3811,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1213 u96 96),(R u7 Z1973 7),Z2815⟩,⟨⟨Z686,Z3926,Z686,Z686⟩,(R Z1452 u61 61),(R (R Z2219 u105 105) u123 123),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3427,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,(R Z4027 u53 53),Z902,Z902⟩,(R u1 Z1647 1),(R u121 Z2519 121)⟩,⟨⟨Z391,Z3645,Z391,Z391⟩,⟨(R u6 Z1074 6),Z4149,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1844 100),(R u100 Z2689 100)⟩,⟨⟨Z569,Z3839,Z569,Z569⟩,(R u121 Z1260 121),Z2011,Z2844⟩,⟨⟨(R u71 Z726 71),Z3943,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),Z2289,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3495,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z4047,Z951,Z951⟩,Z1698,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z440,Z3715,Z440,Z440⟩,⟨(R u7 Z1116 7),(R Z4165 u126 126),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1884,(R Z2748 u125 125)⟩,⟨⟨(R Z606 u5 5),Z3876,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1307,(R u57 Z2081 57),(R Z2883 u64 64)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3967,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1496 32),Z2360,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3563,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z992,Z4084,Z992,Z992⟩,Z1746,Z2607⟩,⟨⟨Z472,Z3761,Z472,Z472⟩,(R u71 Z1155 71),(R u70 Z1938 70),Z2782⟩,⟨⟨(R u6 Z641 6),Z3902,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2167 u105 105) u122 122),Z2906⟩,⟨⟨(R u65 Z834 65),Z3983,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1538 32),Z2393,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3388,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,(R Z4011 u126 126),Z878,Z878⟩,(R u32 Z1589 32),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3616,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1048,Z4129,Z1048,Z1048⟩,(R u100 Z1829 100),Z2677⟩,⟨⟨Z528,Z3821,Z528,Z528⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1978 7),(R Z2830 u53 53)⟩,⟨⟨(R u7 Z695 7),(R Z3930 u53 53),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,(R u100 Z2251 100),Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3437,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z4031,Z911,Z911⟩,(R u1 Z1655 1),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z405 65),Z3665,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),(R Z4153 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1849 100),(R u100 Z2693 100)⟩,⟨⟨Z577,Z3858,Z577,Z577⟩,Z1274,(R Z2034 u36 36),Z2849⟩,⟨⟨(R u71 Z732 71),Z3947,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1482 32),(R (R Z2300 u46 46) u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3509,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z4054,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R Z1715 u36 36),Z2573⟩,⟨⟨Z448,Z3721,Z448,Z448⟩,(R u7 Z1126 7),Z1892,Z2753⟩,⟨⟨Z612,Z3880,Z612,Z612⟩,(R Z1318 u122 122),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2887⟩,⟨⟨(R u1 Z800 1),Z3971,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1506,(R (R Z2379 u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3569,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,(R Z4088 u126 126),Z999,Z999⟩,(R Z1768 u36 36),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u27 Z480 27),Z3775,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u32 Z1168 32),(R u70 Z1946 70),Z2791⟩,⟨⟨(R Z656 u46 46),Z3906,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1417,Z2183,Z2910⟩,⟨⟨Z845,Z3993,Z845,Z845⟩,(R u32 Z1543 32),Z2398,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3359,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z3998,Z856,Z856⟩,Z1549,Z2421⟩,⟨⟨(R u71 Z311 71),Z3577,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4117,Z1004,Z1004⟩,(R u100 Z1777 100),Z2626⟩,⟨⟨(R u27 Z493 27),Z3783,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u32 Z1181 32),Z1952,(R Z2804 u126 126)⟩,⟨⟨(R u70 Z670 70),Z3917,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2193 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3413,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z4016,Z889,Z889⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2488⟩,⟨⟨(R u1 Z376 1),Z3629,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),(R Z4135 u53 53),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1835 100),Z2682⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3827,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1997 71),Z2836⟩,⟨⟨(R u7 Z704 7),(R Z3935 u126 126),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1465,Z2259,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3446,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z928,Z4039,Z928,Z928⟩,(R u65 Z1673 65),Z2541⟩,⟨⟨Z424,Z3692,Z424,Z424⟩,⟨(R u70 Z1099 70),(R Z4158 u53 53),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1857,Z2733⟩,⟨⟨Z590,Z3863,Z590,Z590⟩,(R (R Z1293 u28 28) u58 58),(R u57 Z2067 57),Z2858⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3958,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1487,Z2311,Z3245⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3519,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z981,Z4060,Z981,Z981⟩,Z1725,(R Z2588 u122 122)⟩,⟨⟨Z457,Z3737,Z457,Z457⟩,(R u71 Z1142 71),(R u6 Z1909 6),Z2768⟩,⟨⟨Z622,Z3885,Z622,Z622⟩,(R u27 Z1334 27),Z2154,Z2893⟩,⟨⟨Z814,(R Z3976 u126 126),Z814,Z814⟩,(R (R Z1530 u96 96) u126 126),(R u48 Z2385 48),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z4004,Z866,Z866⟩,Z1575,Z2427⟩,⟨⟨Z315,Z3591,Z315,Z315⟩,⟨Z1034,(R Z4121 u126 126),Z1034,Z1034⟩,Z1784,(R Z2642 u123 123)⟩,⟨⟨Z507,Z3789,Z507,Z507⟩,Z1196,(R u7 Z1967 7),Z2812⟩,⟨⟨(R u70 Z677 70),Z3921,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1449,Z2201,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3422,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z4023,Z896,Z896⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z383 1),Z3641,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z4139,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1839 100),Z2686⟩,⟨⟨Z562,Z3833,Z562,Z562⟩,(R u121 Z1249 121),(R u71 Z2003 71),Z2840⟩,⟨⟨(R u71 Z720 71),Z3940,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1475,(R u100 Z2269 100),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3488,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z948 u91 91),Z4044,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u65 Z1685 65),Z2560⟩,⟨⟨Z433,Z3710,Z433,Z433⟩,⟨Z1105,Z4162,Z1105,Z1105⟩,Z1880,Z2742⟩,⟨⟨(R Z601 u5 5),Z3873,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1298,(R u57 Z2076 57),Z2875⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3962,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1492 32),(R Z2326 u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3545,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z988,Z4080,Z988,Z988⟩,(R u100 Z1733 100),(R Z2593 u122 122)⟩,⟨⟨Z466,Z3758,Z466,Z466⟩,(R u71 Z1150 71),(R u6 Z1921 6),(R Z2777 u53 53)⟩,⟨⟨Z633,Z3898,Z633,Z633⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2164 u105 105) u122 122),Z2900⟩,⟨⟨(R u65 Z828 65),Z3980,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 (R u27 Z1535 27) 32),(R u48 Z2389 48),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z4008,Z873,Z873⟩,(R (R Z1583 u91 91) u96 96),(R Z2432 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3613,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z4126,Z1041,Z1041⟩,(R u100 Z1826 100),Z2674⟩,⟨⟨(R Z525 u91 91),Z3816,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1214 u96 96),(R u7 Z1974 7),Z2823⟩,⟨⟨(R u7 Z688 7),Z3927,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),(R (R Z2220 u105 105) u123 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3432,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z903 27),Z4028,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1649 1),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z396 65),Z3651,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z4150,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1846 100),(R u100 Z2690 100)⟩,⟨⟨Z574,Z3840,Z574,Z574⟩,(R u121 Z1261 121),(R u48 Z2013 48),Z2845⟩,⟨⟨(R u71 Z727 71),Z3944,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1479 u125 125),(R (R Z2297 u46 46) u61 61),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3498,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z4049,Z952,Z952⟩,Z1699,(R Z2566 u58 58)⟩,⟨⟨Z442,Z3716,Z442,Z442⟩,⟨(R u7 Z1118 7),Z4166,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1886,(R Z2750 u125 125)⟩,⟨⟨Z607,Z3877,Z607,Z607⟩,Z1309,(R u57 Z2083 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z792,Z3968,Z792,Z792⟩,(R u32 Z1497 32),Z2362,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3564,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z994,(R Z4085 u53 53),Z994,Z994⟩,Z1757,Z2610⟩,⟨⟨Z474,Z3762,Z474,Z474⟩,(R u71 Z1156 71),(R u70 Z1940 70),Z2783⟩,⟨⟨(R u6 Z644 6),Z3903,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2168 u105 105) u122 122),Z2907⟩,⟨⟨(R u65 Z835 65),Z3984,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 (R u27 Z1539 27) 32),Z2394,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3390,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,(R Z4012 u126 126),Z880,Z880⟩,(R u32 Z1590 32),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3617,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1051 u69 69),(R Z4130 u126 126),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1830 100),Z2678⟩,⟨⟨Z529,Z3823,Z529,Z529⟩,(R u57 Z1223 57),(R u71 Z1988 71),(R Z2832 u53 53)⟩,⟨⟨(R u7 Z697 7),Z3931,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1457,Z2252,Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3439,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z913 27),Z4032,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1656 1),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z408 65),Z3666,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z4154,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1850 100),Z2695⟩,⟨⟨Z578,Z3859,Z578,Z578⟩,Z1275,Z2040,Z2850⟩,⟨⟨Z735,Z3948,Z735,Z735⟩,(R u32 Z1483 32),(R (R Z2301 u46 46) u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3510,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z4056,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R Z1716 u36 36),Z2577⟩,⟨⟨Z450,Z3722,Z450,Z450⟩,(R u7 Z1127 7),Z1895,Z2764⟩,⟨⟨Z613,Z3881,Z613,Z613⟩,(R Z1319 u122 122),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2888⟩,⟨⟨(R u1 Z802 1),Z3972,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1512,(R (R Z2381 u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3570,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z4089,Z1000,Z1000⟩,(R Z1769 u36 36),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z481,Z3776,Z481,Z481⟩,(R u32 Z1172 32),(R u70 Z1947 70),Z2792⟩,⟨⟨(R u70 Z661 70),Z3907,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,Z2185,Z2911⟩,⟨⟨Z847,Z3994,Z847,Z847⟩,(R u32 Z1544 32),Z2399,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3372,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z4001,Z858,Z858⟩,Z1550,Z2422⟩,⟨⟨(R u71 Z312 71),Z3578,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4118 u53 53),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u100 Z1778 100),Z2627⟩,⟨⟨Z496,Z3784,Z496,Z496⟩,Z1186,Z1958,(R Z2805 u126 126)⟩,⟨⟨(R u70 Z673 70),Z3918,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,(R (R Z2194 u44 44) u59 59),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3415,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z4018,Z892,Z892⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z377 1),Z3632,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),Z4136,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1836 100),(R u100 Z2683 100)⟩,⟨⟨Z555,Z3828,Z555,Z555⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1999 71),Z2837⟩,⟨⟨(R u7 Z706 7),(R Z3936 u126 126),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,(R u100 Z2263 100),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3452,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z931,Z4041,Z931,Z931⟩,(R u65 Z1676 65),Z2547⟩,⟨⟨Z425,Z3696,Z425,Z425⟩,⟨(R u70 Z1100 70),(R Z4159 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1875 u5 5) u53 53),Z2736⟩,⟨⟨Z593,Z3864,Z593,Z593⟩,(R Z1294 u58 58),(R u57 Z2070 57),Z2859⟩,⟨⟨(R u32 Z751 32),Z3959,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1488,Z2317,Z3246⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3521,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z982,(R Z4061 u126 126),Z982,Z982⟩,Z1727,(R Z2589 u122 122)⟩,⟨⟨Z459,Z3739,Z459,Z459⟩,(R u71 Z1144 71),(R u6 Z1912 6),Z2770⟩,⟨⟨Z625,Z3886,Z625,Z625⟩,(R u27 Z1336 27),Z2156,Z2894⟩,⟨⟨(R u65 Z821 65),Z3977,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1531 u96 96) u126 126),(R u48 Z2386 48),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,(R Z4005 u53 53),Z868,Z868⟩,Z1576,(R Z2429 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3593,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z4122,Z1035,Z1035⟩,Z1786,(R Z2644 u123 123)⟩,⟨⟨Z513,Z3791,Z513,Z513⟩,Z1202,(R u7 Z1968 7),Z2813⟩,⟨⟨(R u70 Z679 70),Z3922,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1450 u61 61),Z2214,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3424,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z4025,Z898,Z898⟩,Z1640,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z385 1),Z3642,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1071 6),Z4147,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1840 100),(R u100 Z2687 100)⟩,⟨⟨Z563,Z3835,Z563,Z563⟩,(R u121 Z1251 121),(R u71 Z2004 71),Z2841⟩,⟨⟨(R u71 Z721 71),Z3941,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1476 u125 125),(R Z2272 u112 112),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3489,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z949 u91 91),Z4045,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1687 u105 105),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z434,Z3712,Z434,Z434⟩,⟨Z1110,(R Z4163 u126 126),Z1110,Z1110⟩,Z1881,Z2745⟩,⟨⟨(R Z602 u5 5),Z3874,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1303,(R u57 Z2078 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3965,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1493 32),(R (R Z2327 u105 105) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3547,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z989,Z4081,Z989,Z989⟩,Z1736,Z2594⟩,⟨⟨Z468,Z3759,Z468,Z468⟩,(R u71 Z1152 71),(R u6 Z1924 6),(R Z2778 u53 53)⟩,⟨⟨(R u6 Z635 6),Z3900,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z2165 u105 105),Z2902⟩,⟨⟨(R u65 Z830 65),Z3981,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1536 32),(R u48 Z2390 48),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z4009,Z875,Z875⟩,(R (R Z1585 u91 91) u96 96),(R Z2433 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3614,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1043,(R Z4127 u53 53),Z1043,Z1043⟩,(R u100 Z1827 100),Z2675⟩,⟨⟨(R Z526 u91 91),Z3817,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1215 u96 96),(R u7 Z1976 7),Z2824⟩,⟨⟨(R u7 Z691 7),Z3928,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1454 u61 61),(R Z2221 u123 123),Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3433,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z4029,Z905,Z905⟩,(R u1 Z1650 1),(R u121 Z2523 121)⟩,⟨⟨(R u65 Z399 65),Z3661,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),(R Z4151 u126 126),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1847 100),Z2691⟩,⟨⟨Z575,Z3841,Z575,Z575⟩,(R Z1263 u91 91),(R u48 Z2019 48),Z2846⟩,⟨⟨(R u71 Z729 71),Z3945,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1480 u125 125),(R Z2298 u46 46),Z3211⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3500,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z4052,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1701,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z443,Z3718,Z443,Z443⟩,⟨(R u7 Z1120 7),(R Z4167 u126 126),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1889,(R Z2751 u125 125)⟩,⟨⟨Z609,Z3878,Z609,Z609⟩,Z1312,Z2117,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z795 1),(R Z3969 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,(R (R Z2376 u112 112) u126 126),Z3295⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3566,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z4086,Z995,Z995⟩,Z1760,Z2613⟩,⟨⟨(R u27 Z477 27),Z3763,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1158,(R u70 Z1941 70),Z2785⟩,⟨⟨(R u6 Z647 6),Z3904,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1415,(R Z2169 u122 122),Z2908⟩,⟨⟨(R u65 Z837 65),Z3987,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 (R u27 Z1540 27) 32),Z2395,Z3335⟩⟩⟩,⟨⟨⟨⟨Z35,Z3401,Z35,Z35⟩,⟨Z882,Z4013,Z882,Z882⟩,(R u32 Z1595 32),(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨Z368,Z3618,Z368,Z368⟩,⟨(R Z1053 u69 69),Z4131,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1832 100),(R u100 Z2679 100)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3824,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u57 Z1225 57),(R u71 Z1991 71),Z2833⟩,⟨⟨(R u7 Z700 7),Z3932,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1459,Z2253,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3441,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z916 27),Z4034,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u1 Z1659 1),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z411 65),Z3670,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z4155,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1851 100),Z2727⟩,⟨⟨Z579,Z3860,Z579,Z579⟩,Z1277,(R u100 Z2043 100),Z2855⟩,⟨⟨Z739,Z3951,Z739,Z739⟩,(R u32 Z1484 32),(R Z2302 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3512,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z4057,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u100 Z1721 100),Z2579⟩,⟨⟨Z451,Z3724,Z451,Z451⟩,(R u7 Z1129 7),(R Z1900 u69 69),Z2765⟩,⟨⟨Z616,Z3882,Z616,Z616⟩,(R Z1320 u122 122),(R (R Z2141 u44 44) u58 58),Z2889⟩,⟨⟨(R u1 Z804 1),Z3973,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,Z2382,Z3317⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3572,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z4113,Z1001,Z1001⟩,(R u100 Z1773 100),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u27 Z484 27),Z3778,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u32 Z1174 32),(R u70 Z1949 70),(R Z2800 u126 126)⟩,⟨⟨(R u70 Z664 70),Z3908,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1422 u91 91) u96 96),Z2188,(R u57 Z2926 57)⟩,⟨⟨Z849,Z3995,Z849,Z849⟩,(R u27 Z1545 27),Z2401,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z4002,Z860,Z860⟩,(R u27 Z1552 27),Z2424⟩,⟨⟨(R u71 Z313 71),Z3579,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4119,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u100 Z1780 100),Z2639⟩,⟨⟨Z501,Z3786,Z501,Z501⟩,Z1190,(R u7 Z1962 7),Z2806⟩,⟨⟨(R u70 Z674 70),Z3919,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1431,(R (R Z2195 u44 44) u59 59),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3417,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z4021,Z894,Z894⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z379 1),Z3633,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1065 6),Z4137,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1837 100),Z2684⟩,⟨⟨Z556,Z3829,Z556,Z556⟩,(R u57 Z1234 57),(R u71 Z2000 71),Z2838⟩,⟨⟨(R u71 Z714 71),Z3937,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R u100 Z2264 100),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3458,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z937,Z4042,Z937,Z937⟩,(R u65 Z1679 65),Z2548⟩,⟨⟨Z428,Z3707,Z428,Z428⟩,⟨(R u70 Z1102 70),(R (R Z4160 u53 53) u126 126),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1876 u5 5) u53 53),Z2738⟩,⟨⟨Z596,Z3866,Z596,Z596⟩,(R (R Z1295 u28 28) u58 58),(R u57 Z2072 57),Z2862⟩,⟨⟨(R u48 Z752 48),Z3960,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1490,(R (R Z2323 u105 105) u125 125),Z3247⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3522,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z985,Z4062,Z985,Z985⟩,(R u100 Z1730 100),(R Z2591 u122 122)⟩,⟨⟨Z460,Z3741,Z460,Z460⟩,(R u71 Z1146 71),(R u6 Z1915 6),Z2771⟩,⟨⟨(R Z627 u69 69),Z3896,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1339 27),Z2158,Z2896⟩,⟨⟨(R u65 Z824 65),Z3978,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1533 u96 96) u126 126),(R u48 Z2387 48),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z870,(R Z4006 u53 53),Z870,Z870⟩,(R (R Z1581 u91 91) u96 96),(R Z2430 u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3596,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1037,Z4123,Z1037,Z1037⟩,Z1789,(R Z2645 u123 123)⟩,⟨⟨(R Z521 u91 91),Z3792,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1210 u96 96),(R u7 Z1971 7),Z2814⟩,⟨⟨Z682,Z3925,Z682,Z682⟩,(R Z1451 u61 61),(R (R Z2217 u105 105) u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z88,Z3425,Z88,Z88⟩,⟨(R u27 Z900 27),Z4026,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1644 1),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z386 1),Z3644,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1073 6),(R Z4148 u53 53),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1841 100),Z2688⟩,⟨⟨Z567,Z3837,Z567,Z567⟩,(R u121 Z1252 121),Z2005,Z2843⟩,⟨⟨(R u71 Z723 71),Z3942,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),Z2276,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3491,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z950 u91 91),(R Z4046 u126 126),(R Z950 u91 91),(R Z950 u91 91)⟩,Z1693,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z437,Z3713,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4164,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1883,(R Z2747 u125 125)⟩,⟨⟨(R Z604 u5 5),Z3875,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1306,(R u57 Z2080 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3966,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1494 32),(R (R Z2328 u105 105) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3550,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z991,Z4083,Z991,Z991⟩,Z1744,Z2606⟩,⟨⟨Z469,Z3760,Z469,Z469⟩,(R u71 Z1153 71),(R u70 Z1935 70),Z2780⟩,⟨⟨(R u6 Z638 6),Z3901,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2166 u105 105) u122 122),Z2903⟩,⟨⟨(R u65 Z832 65),Z3982,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1537 32),(R u48 Z2392 48),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z4010,Z876,Z876⟩,(R Z1586 u91 91),(R u48 Z2444 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3615,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1045,Z4128,Z1045,Z1045⟩,(R u100 Z1828 100),(R u100 Z2676 100)⟩,⟨⟨Z527,Z3818,Z527,Z527⟩,Z1216,(R u7 Z1977 7),(R Z2829 u53 53)⟩,⟨⟨(R u7 Z694 7),(R Z3929 u53 53),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1455,(R (R Z2222 u105 105) u123 123),Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3434,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z907 27),(R Z4030 u126 126),(R u27 Z907 27),(R u27 Z907 27)⟩,(R u1 Z1653 1),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z402 65),Z3663,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4152,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1848 100),(R u100 Z2692 100)⟩,⟨⟨Z576,Z3854,Z576,Z576⟩,Z1269,(R u48 Z2025 48),Z2847⟩,⟨⟨(R u71 Z730 71),Z3946,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,(R (R Z2299 u46 46) u61 61),Z3231⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3508,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z974 u52 52),Z4053,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1710,Z2570⟩,⟨⟨Z446,Z3719,Z446,Z446⟩,(R u7 Z1124 7),Z1890,(R Z2752 u125 125)⟩,⟨⟨Z610,Z3879,Z610,Z610⟩,(R Z1317 u122 122),Z2126,Z2886⟩,⟨⟨(R u1 Z798 1),(R Z3970 u53 53),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,(R (R Z2378 u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3568,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z4087,Z998,Z998⟩,Z1763,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z478,Z3764,Z478,Z478⟩,Z1163,(R u70 Z1944 70),Z2786⟩,⟨⟨(R u6 Z650 6),Z3905,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,Z2170,Z2909⟩,⟨⟨Z840,Z3988,Z840,Z840⟩,(R u32 (R u27 Z1541 27) 32),Z2396,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3410,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z4014,Z884,Z884⟩,(R u32 Z1601 32),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3619,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1055 u69 69),Z4133,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1833 100),Z2680⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3825,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 Z1226 57),(R u71 Z1993 71),Z2834⟩,⟨⟨(R u7 Z701 7),Z3933,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,(R u100 Z2257 100),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3443,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z4037,Z921,Z921⟩,Z1661,(R u121 Z2532 121)⟩,⟨⟨(R Z417 u105 105),Z3689,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1095 70),(R Z4156 u126 126),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1852,Z2729⟩,⟨⟨Z580,Z3861,Z580,Z580⟩,(R (R Z1291 u28 28) u58 58),(R u100 Z2049 100),Z2856⟩,⟨⟨(R u32 Z745 32),Z3952,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1485 32),Z2304,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3515,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z979,(R Z4058 u53 53),Z979,Z979⟩,(R u100 Z1722 100),Z2580⟩,⟨⟨Z453,Z3733,Z453,Z453⟩,(R u7 Z1130 7),(R Z1901 u69 69),Z2766⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,(R Z1321 u122 122),(R (R Z2142 u46 46) u58 58),Z2890⟩,⟨⟨(R u1 Z806 1),Z3974,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1528 u96 96),(R u48 Z2383 48),Z3318⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3574,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z4114,Z1002,Z1002⟩,(R u100 Z1774 100),Z2621⟩,⟨⟨(R u27 Z486 27),Z3780,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1176,(R u70 Z1950 70),(R Z2801 u126 126)⟩,⟨⟨(R u70 Z667 70),Z3911,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2191 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨Z852,Z3996,Z852,Z852⟩,(R u27 Z1546 27),Z2419,Z3352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
