import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309923) (lf 155653) (lf 155653)) (lf 56627600613411) (lf 6912794691) (lf 1071985919098699946)) (node (node (lf 1302663) (lf 10201636888) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 16040730831) (lf 811059)) (node (node (lf 14429659287) (lf 14362001425) (lf 14429659287) (lf 14429659287)) (lf 12416606359) (lf 122610379350219) (lf 3219847)) (node (node (lf 6375596055) (lf 138552693194836) (lf 6375596055) (lf 6375596055)) (lf 103915929829532) (lf 15772475619) (lf 3309867))) (node (node (node (lf 873787397950718084) (lf 3309933) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 5436399625) (lf 15906676941)) (node (node (lf 1204243) (lf 15436128358) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 6107619411) (lf 140754200363224)) (node (node (lf 119307817394327) (lf 92369177608216) (lf 119307817394327) (lf 119307817394327)) (lf 31339638497305) (lf 139103053717661) (lf 3244301)) (node (node (lf 270367) (lf 15705342052) (lf 270367) (lf 270367)) (lf 4228358201) (lf 128108474425509) (lf 3506491))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (lf 6789194545579406164104) (lf 1679437) (lf 16040911055)) (node (node (lf 46730922074131) (lf 12080021511) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 120960776315076) (lf 141304224653501)) (node (node (lf 120407060603027) (lf 119858042454056) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280857) (lf 69825364451407) (lf 3326229)) (node (lf 11476967587) (lf 5033746499) (lf 128108608643239) (lf 3490121))) (node (node (node (lf 1417349) (lf 3359103) (lf 1417349) (lf 1417349)) (lf 3288703019) (lf 15906611405) (lf 17248919785)) (node (node (lf 99516339658901) (lf 16643981319) (lf 99516339658901) (lf 99516339658901)) (lf 33538661720085) (lf 118761685827734) (lf 141304358887615)) (node (node (lf 10805813397) (lf 139650057355316) (lf 10805813397) (lf 10805813397)) (lf 8389107771) (lf 6376005665) (lf 3522845)) (node (lf 55528894341157) (lf 55531042021443) (lf 136904835915945) (lf 3408215)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (lf 10847144907794593103878) (lf 56630687883331) (lf 1639370194458083372)) (node (node (lf 1695903) (lf 12080685108) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 14966972615) (lf 1851570)) (node (node (lf 14429708439) (lf 15301640209) (lf 14429708439) (lf 14429708439)) (lf 12819259543) (lf 122060556427466) (lf 3293443)) (node (node (lf 10805829783) (lf 126458199326806) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 15772442787) (lf 3260721))) (node (node (node (lf 303109) (lf 3244399) (lf 303109) (lf 303109)) (lf 10920724715757726105608) (lf 180325276221448) (lf 139104127590605)) (node (node (lf 1812127763) (lf 16644087928) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 6107586579) (lf 8523849851)) (node (node (lf 7969714099905612644488) (lf 117657945423896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639529) (lf 1826911) (lf 3162383)) (node (node (lf 270361) (lf 15705358438) (lf 270361) (lf 270361)) (lf 4094107681) (lf 130307497435301) (lf 3350935))) (node (node (node (lf 79790579942186610048679940) (lf 3473785) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034123400) (lf 5436448837) (lf 140203773485287)) (node (node (lf 46731190542357) (lf 14227767303) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 1761367) (lf 140754468831420)) (node (node (lf 1286173) (lf 136350717116456) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 122610245099727) (lf 3277079)) (node (lf 12013854883) (lf 13356277955) (lf 131407143526599) (lf 3244363))) (node (node (node (lf 1679533) (lf 3473791) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 5436465223) (lf 17248886961)) (node (node (lf 6641530511650192507012) (lf 17046683655) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464594523139899412) (lf 119311441764505) (lf 140754603065534)) (node (node (lf 14832345237) (lf 15301640250) (lf 14832345237) (lf 14832345237)) (lf 68723570860077) (lf 23622975520) (lf 3211559)) (node (lf 125905424130211) (lf 55531042086981) (lf 16712016041) (lf 3539287)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (lf 11745435815) (lf 127008023044291) (lf 15906726093)) (node (node (lf 139273) (lf 14228168788) (lf 139273) (lf 139273)) (lf 7449485359) (lf 1712209) (lf 25233924152)) (node (node (lf 13745439023113) (lf 1916945) (lf 13745439023113) (lf 13745439023113)) (lf 104465954128022) (lf 120960977551514) (lf 3482023)) (node (node (lf 12819095707) (lf 139652339056726) (lf 12819095707) (lf 12819095707)) (lf 8523341871) (lf 59930162274341) (lf 3424565))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (lf 101716168335525) (lf 129206375243971) (lf 69826438291503)) (node (node (lf 10134659219) (lf 17046741118) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 186922681647172) (lf 8523833403)) (node (node (lf 1269787) (lf 15704719384) (lf 1269787) (lf 1269787)) (lf 12416622761) (lf 6376087583) (lf 3293455)) (node (node (lf 1335331) (lf 16644915320) (lf 1335331) (lf 1335331)) (lf 1441185969646010400) (lf 1062975421309026468) (lf 3506497))) (node (node (node (lf 368669) (lf 3219847) (lf 368669) (lf 368669)) (lf 1342097980676988962) (lf 13758980293) (lf 140203773485231)) (node (node (lf 83418980732527781374738436) (lf 14630469639) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12148170899) (lf 1540278906820018198) (lf 69827243663455)) (node (node (lf 2214830101) (lf 116560312827956) (lf 2214830101) (lf 2214830101)) (lf 94905178124558541550665754) (lf 140202699612319) (lf 3473689)) (node (lf 8338730055520019054755) (lf 15235342531) (lf 1044962122311188646) (lf 3277139))) (node (node (node (lf 647175) (lf 1105925) (lf 647175) (lf 647175)) (lf 7315365933) (lf 6375989323) (lf 1071986469257216176)) (node (node (lf 47830433718291) (lf 11274616849) (lf 47830433718291) (lf 47830433718291)) (lf 103915996881045) (lf 119311374647448) (lf 141304359002361)) (node (node (lf 2214846491) (lf 16912449594) (lf 2214846491) (lf 2214846491)) (lf 8389107765) (lf 6778806307) (lf 3408169)) (node (lf 99517413531813) (lf 125908377247941) (lf 130307900334283) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3539303) (lf 1597575) (lf 1597575)) (lf 127005338427555) (lf 1035945575395639430) (lf 130307900350637)) (node (node (lf 1187977) (lf 14630821978) (lf 1187977) (lf 1187977)) (lf 7449468967) (lf 5839167571) (lf 141303956185305)) (node (node (lf 10330428896601853558792) (lf 16912449553) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1515577) (lf 121510733455517) (lf 3178761)) (node (node (lf 14966841503) (lf 136354072559706) (lf 14966841503) (lf 14966841503)) (lf 11732696719070832476190) (lf 13134568224772871192612) (lf 3178809))) (node (node (node (lf 188423) (lf 3473779) (lf 188423) (lf 188423)) (lf 128104447402121) (lf 129207314800843) (lf 17114718443)) (node (node (lf 12013756563) (lf 10200743943) (lf 12013756563) (lf 12013756563)) (lf 11879702701) (lf 121510599237829) (lf 1711436586065690684)) (node (node (lf 10404224882845128286226) (lf 98967321215016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622825) (lf 8523604047) (lf 3195157)) (node (node (lf 2886000675) (lf 139654620758136) (lf 2886000675) (lf 2886000675)) (lf 1597507) (lf 1612349146651181094) (lf 3375433))) (node (node (node (lf 1286289) (lf 3441021) (lf 1286289) (lf 1286289)) (lf 95669055742114) (lf 14832771277) (lf 16040960233)) (node (node (lf 117108257235091) (lf 15435874311) (lf 117108257235091) (lf 117108257235091)) (lf 31339638579237) (lf 122610110881943) (lf 1720444884832075838)) (node (node (lf 10805813403) (lf 126455917625396) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 1004422578034032798) (lf 3195163)) (node (lf 55528894275619) (lf 5704818755) (lf 136904835916005) (lf 3473749))) (node (node (node (lf 9961593105864873607174) (lf 1187845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218155) (lf 7449862223) (lf 1007715)) (node (node (lf 10268893331) (lf 475153) (lf 10268893331) (lf 10268893331)) (lf 846776247694688404) (lf 12765696389844703002698) (lf 141304291885304)) (node (node (lf 2080595991) (lf 125358553464916) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 15504023779) (lf 3162411)) (node (lf 6641602578041397330052) (lf 8412670172895966150788) (lf 1071986469458690250) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (lf 56628003282983) (lf 5839118407) (lf 1941613)) (node (node (lf 1433735) (lf 11274616837) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 13893198023) (lf 679987)) (node (node (lf 10671546515) (lf 14362484822) (lf 10671546515) (lf 10671546515)) (lf 12819308695) (lf 122610379350171) (lf 3227907)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (lf 138551150149804) (lf 15504007363) (lf 3178801))) (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 180325276237892) (lf 15906676909)) (node (node (lf 1543675923) (lf 1916933) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 5839151171) (lf 140754200363192)) (node (node (lf 119307280490633) (lf 98966247473176) (lf 119307280490633) (lf 119307280490633)) (lf 66524279119913) (lf 995415378645057692) (lf 3260685)) (node (node (lf 2214830105) (lf 136354743648356) (lf 2214830105) (lf 2214830105)) (lf 4228358177) (lf 130307497681093) (lf 3522875))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (lf 8560118009301034123428) (lf 5436448843) (lf 16040911023)) (node (node (lf 46731190509587) (lf 12080701492) (lf 46731190509587) (lf 46731190509587)) (lf 3959857203) (lf 120960776315028) (lf 141304224522429)) (node (node (lf 120407194820755) (lf 125355600674856) (lf 120407194820755) (lf 120407194820755)) (lf 136901614182553) (lf 69825364451359) (lf 3162391)) (node (lf 12013838499) (lf 6644359235) (lf 131407277777095) (lf 3539273))) (node (node (node (lf 1679493) (lf 3383707) (lf 1679493) (lf 1679493)) (lf 3020251173) (lf 8707854109071898132676) (lf 15906709713)) (node (node (lf 117108525703317) (lf 16644104312) (lf 117108525703317) (lf 117108525703317)) (lf 11363464596172608782372) (lf 999917878962077846) (lf 141304358756543)) (node (node (lf 12684894365) (lf 14227767354) (lf 12684894365) (lf 12684894365)) (lf 33539064504365) (lf 23623090256) (lf 3408159)) (node (lf 88253503491431971867082756) (lf 5704884293) (lf 16712016101) (lf 3424599)))) (node (node (node (node (lf 548899) (lf 3506533) (lf 548899) (lf 548899)) (lf 96218610196643) (lf 56630687948871) (lf 1639378441399271468)) (node (node (lf 1695919) (lf 475141) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 16040714439) (lf 2039929)) (node (node (lf 7895918115861830975622) (lf 15302008932) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12013854871) (lf 999920078253801626) (lf 3350935)) (node (node (lf 12819112095) (lf 15705227350) (lf 12819112095) (lf 12819112095)) (lf 4228341807) (lf 8634112179769926238370) (lf 3309873))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (lf 10920724719606218145800) (lf 1663051) (lf 139104127590573)) (node (node (lf 3422740499) (lf 16912449541) (lf 3422740499) (lf 3422740499)) (lf 16040452263) (lf 102157552558725185994768402) (lf 8389615707)) (node (node (lf 7969822186296669536392) (lf 119856968712216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8120639513) (lf 6376087639) (lf 3211535)) (node (node (lf 88521357631641) (lf 136354877866086) (lf 88521357631641) (lf 88521357631641)) (lf 4094042145) (lf 1062977070778040516) (lf 3375425))) (node (node (node (lf 684626317392527492) (lf 3506553) (lf 684626317392527492) (lf 684626317392527492)) (lf 8560118009301034107016) (lf 7315529805) (lf 131407411994831)) (node (node (lf 46732801155093) (lf 14228185172) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 1540282755446358086) (lf 140754468700348)) (node (node (lf 2214830107) (lf 138549740404776) (lf 2214830107) (lf 2214830107)) (lf 67624059232283) (lf 140202699612375) (lf 3375385)) (node (lf 15235080355) (lf 13624713411) (lf 131407143297191) (lf 3260747))) (node (node (node (lf 918828892453732484) (lf 3506559) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315267629) (lf 6376005711) (lf 17248690353)) (node (node (lf 7822122132367603810436) (lf 17046757502) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464596172608667668) (lf 136903762043033) (lf 140754602934462)) (node (node (lf 14832607389) (lf 15435874362) (lf 14832607389) (lf 14832607389)) (lf 68723570860061) (lf 1859683) (lf 3227943)) (node (lf 99517413499043) (lf 117111747289283) (lf 1117020816129425576) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 127008023109831) (lf 15906726061)) (node (node (lf 270353) (lf 14362001413) (lf 270353) (lf 270353)) (lf 4228243499) (lf 663631) (lf 25233924152)) (node (node (lf 31338296188951) (lf 1917073) (lf 31338296188951) (lf 31338296188951)) (lf 101167016493206) (lf 122060489179290) (lf 3514795)) (node (node (lf 14966579355) (lf 125358956118106) (lf 14966579355) (lf 14966579355)) (lf 8523341855) (lf 1603340847750594628) (lf 3473717))) (node (node (node (lf 1613957) (lf 3359091) (lf 1613957) (lf 1613957)) (lf 92919941079177) (lf 129207314784459) (lf 1648378493358686254)) (node (node (lf 10403094675) (lf 1187847) (lf 10403094675) (lf 10403094675)) (lf 3288719401) (lf 186922681647124) (lf 8255135803)) (node (node (lf 50031738724379) (lf 136349643374616) (lf 50031738724379) (lf 50031738724379)) (lf 12416622745) (lf 6376054863) (lf 3326223)) (node (node (lf 2617548835) (lf 16913350780) (lf 2617548835) (lf 2617548835)) (lf 1441185969645944864) (lf 1062977070777794724) (lf 3522881))) (node (node (node (lf 630813) (lf 3375485) (lf 630813) (lf 630813)) (lf 129204361732267) (lf 14832738507) (lf 140203773452495)) (node (node (lf 83418980840616371454885892) (lf 14630838362) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1466531) (lf 1540282755446259734) (lf 69827243663423)) (node (node (lf 4093911069) (lf 117659824472116) (lf 4093911069) (lf 4093911069)) (lf 94905178124558541550600218) (lf 140202699579599) (lf 3490073)) (node (lf 1351717) (lf 15235375299) (lf 1071984270166769830) (lf 3375445))) (node (node (node (lf 385055) (lf 1089543) (lf 385055) (lf 385055)) (lf 11879686315) (lf 7449731147) (lf 1153052362329948336)) (node (node (lf 47830836387863) (lf 11275477032) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163571364) (lf 136354006220952) (lf 17249067261)) (node (node (lf 2214846487) (lf 17046683706) (lf 2214846487) (lf 2214846487)) (lf 8389107757) (lf 6913024067) (lf 3424553)) (node (lf 125905692598437) (lf 954875284410613892) (lf 130307900334251) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (lf 15503515811) (lf 1035945575865442438) (lf 139104127639757)) (node (node (lf 1319057) (lf 15301640197) (lf 1319057) (lf 1319057)) (lf 7449600047) (lf 6107603027) (lf 141303956185273)) (node (node (lf 10330428900450345598984) (lf 16912621692) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825639465) (lf 139103053766861) (lf 3211529)) (node (node (lf 1318945) (lf 138553095848026) (lf 1318945) (lf 1318945)) (lf 17114325167) (lf 1603340847750348836) (lf 3359035))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (lf 101716705222821) (lf 129207314768067) (lf 16040943823)) (node (node (lf 801725406134829203) (lf 10201653272) (lf 801725406134829203) (lf 801725406134829203)) (lf 11879702697) (lf 121510599237781) (lf 208915598884924)) (node (node (lf 10404368998033204142098) (lf 11274764328) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622809) (lf 8523603999) (lf 3227925)) (node (node (lf 3422871587) (lf 139654889193596) (lf 3422871587) (lf 3422871587)) (lf 4765294659) (lf 1612345298024710182) (lf 3408201))) (node (node (node (lf 1417361) (lf 3473789) (lf 1417361) (lf 1417361)) (lf 128654404575394) (lf 15906513101) (lf 17248936173)) (node (node (lf 99516339626131) (lf 15436144742) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834789) (lf 122609976533143) (lf 1720444884831944766)) (node (node (lf 10537361557) (lf 15704948788) (lf 10537361557) (lf 10537361557)) (lf 4094124085) (lf 1144036915530088606) (lf 3244315)) (node (lf 29140078370853) (lf 6778560579) (lf 128108608659625) (lf 3490133))) (node (node (node (lf 1302673) (lf 1089553) (lf 1302673) (lf 1302673)) (lf 11879686309) (lf 14027448523) (lf 1007699)) (node (node (lf 118207768879251) (lf 1187898) (lf 118207768879251) (lf 118207768879251)) (lf 846777897163456660) (lf 12765696389844703002650) (lf 3162371)) (node (node (lf 4228112411) (lf 126458065109076) (lf 4228112411) (lf 4228112411)) (lf 95509714816837451367415836) (lf 15772459235) (lf 3195179)) (node (lf 8412490009117514285188) (lf 1026937276964839556) (lf 1071986469458690218) (lf 3490145))))) (node (node (node (node (node (lf 286727) (lf 3391845) (lf 286727) (lf 286727)) (lf 56628003266595) (lf 6912860231) (lf 68726792429645)) (node (node (lf 1695879) (lf 11275378728) (lf 1695879) (lf 1695879)) (lf 15906349229) (lf 14966972619) (lf 1666398938913718322)) (node (node (lf 118208171532435) (lf 14630469649) (lf 118208171532435) (lf 118208171532435)) (lf 12416508055) (lf 121510733373595) (lf 3260675)) (node (node (lf 86441664369572614550798358) (lf 119861129461846) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 138551150149788) (lf 15504007331) (lf 3211569))) (node (node (node (lf 73733) (lf 3162479) (lf 73733) (lf 73733)) (lf 26940786647049) (lf 180324605132808) (lf 16980484301)) (node (node (lf 1812111379) (lf 1917061) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 5839151123) (lf 140754200232120)) (node (node (lf 119309428007061) (lf 10201022488) (lf 119309428007061) (lf 119309428007061)) (lf 66524279119897) (lf 1135028616763637916) (lf 3293453)) (node (node (lf 2214830105) (lf 138553766936676) (lf 2214830105) (lf 2214830105)) (lf 4228325409) (lf 130307766132933) (lf 3277117))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (lf 8560081976655523119240) (lf 5167996997) (lf 17114718415)) (node (node (lf 46732801122323) (lf 475143) (lf 46732801122323) (lf 46732801122323)) (lf 3557187619) (lf 118761551593620) (lf 139104127525053)) (node (node (lf 86871888846994) (lf 126455112319016) (lf 86871888846994) (lf 86871888846994)) (lf 1116994424494424216) (lf 69825364418639) (lf 3211543)) (node (lf 15235063971) (lf 6644392003) (lf 131407277777063) (lf 3162443))) (node (node (node (lf 1417373) (lf 3408255) (lf 1417373) (lf 1417373)) (lf 7315234859) (lf 1695823) (lf 17248919729)) (node (node (lf 117110136316053) (lf 16912449543) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608782356) (lf 122060220711062) (lf 140203773386943)) (node (node (lf 14832378013) (lf 14362001466) (lf 14832378013) (lf 14832378013)) (lf 33539064504349) (lf 23623090208) (lf 3178789)) (node (lf 88255274378863047984037892) (lf 6778626117) (lf 15638241449) (lf 3473751)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11342766243) (lf 118211393151171) (lf 15906726117)) (node (node (lf 927837191354318982) (lf 1089594) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 16040845519) (lf 3080313)) (node (node (lf 1253401) (lf 15435874321) (lf 1253401) (lf 1253401)) (lf 12819161239) (lf 122060556427418) (lf 3416479)) (node (node (lf 14966595743) (lf 136353804124246) (lf 14966595743) (lf 14966595743)) (lf 4228341791) (lf 1876069) (lf 3375413))) (node (node (node (lf 1122437) (lf 3309935) (lf 1122437) (lf 1122437)) (lf 10920724719606218129416) (lf 1486230763086635074) (lf 1957999)) (node (node (lf 5570224147) (lf 16912523388) (lf 5570224147) (lf 5570224147)) (lf 16040583343) (lf 1744981) (lf 8389615675)) (node (node (lf 7969822190145161576584) (lf 125354526933016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279021593) (lf 6376087631) (lf 3244303)) (node (node (lf 88521290514576) (lf 138553901154406) (lf 88521290514576) (lf 88521290514576)) (lf 11806195463340117327904) (lf 1062977070778040484) (lf 3408193))) (node (node (node (lf 756683911430455428) (lf 3539321) (lf 756683911430455428) (lf 756683911430455428)) (lf 1400875) (lf 7315497029) (lf 131407411994799)) (node (node (lf 46732801187861) (lf 14362001415) (lf 46732801187861) (lf 46732801187861)) (lf 1482931) (lf 12617996332616565440534) (lf 139104060407996)) (node (node (lf 1946378261) (lf 139649252048936) (lf 1946378261) (lf 1946378261)) (lf 34638576115739) (lf 122610245099679) (lf 3408153)) (node (lf 12013887651) (lf 15235326147) (lf 1071984270166999238) (lf 3342667))) (node (node (node (lf 253969) (lf 3539327) (lf 253969) (lf 253969)) (lf 4094009381) (lf 7449747535) (lf 1153052362330144976)) (node (node (lf 7822230220957683957892) (lf 10200743953) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996995733) (lf 136903762026649) (lf 1153061708313116862)) (node (node (lf 8117414157133615939732) (lf 1916986) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094074925) (lf 6913040483) (lf 3326247)) (node (lf 125905692565667) (lf 125907840311491) (lf 131407546245347) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (lf 15503532199) (lf 963883583311200390) (lf 139104127639781)) (node (node (lf 401425) (lf 14362386518) (lf 401425) (lf 401425)) (lf 7449468971) (lf 663629) (lf 25233924152)) (node (node (lf 18143619751945) (lf 16643981329) (lf 18143619751945) (lf 18143619751945)) (lf 104465954029718) (lf 121510733455565) (lf 3547567)) (node (node (lf 12819095703) (lf 126458467762266) (lf 12819095703) (lf 12819095703)) (lf 69823216705583) (lf 1603340847750594596) (lf 3506485))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (lf 128104447402149) (lf 120410416439491) (lf 1648386740299874350)) (node (node (lf 10403111059) (lf 1105937) (lf 10403111059) (lf 10403111059)) (lf 3288703017) (lf 1531270608053633044) (lf 2072701)) (node (node (lf 50031738740763) (lf 138548666662936) (lf 50031738740763) (lf 50031738740763)) (lf 16711622837) (lf 8523604055) (lf 3490067)) (node (node (lf 2885984291) (lf 17047568510) (lf 2885984291) (lf 2885984291)) (lf 1441185969377509408) (lf 1892455) (lf 3547567))) (node (node (node (lf 630829) (lf 3391869) (lf 630829) (lf 630829)) (lf 129204227498147) (lf 15906480331) (lf 140203773452463)) (node (node (lf 86321931657363) (lf 15301640199) (lf 86321931657363) (lf 86321931657363)) (lf 1466515) (lf 12617996332616565440534) (lf 69826438225983)) (node (node (lf 4093878293) (lf 119858847760436) (lf 4093878293) (lf 4093878293)) (lf 94905178115550791936065562) (lf 140202699579551) (lf 3522841)) (node (lf 29139809902627) (lf 1017924579749298371) (lf 1071983720075411622) (lf 3391829))) (node (node (node (lf 647199) (lf 1106053) (lf 647199) (lf 647199)) (lf 11611234469) (lf 6375989319) (lf 1153052362061512880)) (node (node (lf 10256524826167014998022) (lf 12080021521) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 846777897163571348) (lf 136354006204568) (lf 17249067257)) (node (node (lf 4228128799) (lf 117661971955796) (lf 4228128799) (lf 4228128799)) (lf 8389107741) (lf 6913024035) (lf 3457321)) (node (lf 125906229469349) (lf 1026932878448541828) (lf 131407411962059) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3195245) (lf 1597587) (lf 1597587)) (lf 15503581351) (lf 5436399685) (lf 139104127639725)) (node (node (lf 1450129) (lf 15301910628) (lf 1450129) (lf 1450129)) (lf 11879702699) (lf 5704933443) (lf 141303956054201)) (node (node (lf 10330428900450345582600) (lf 17046683665) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3825639449) (lf 139103053766813) (lf 3178765)) (node (node (lf 2214846489) (lf 139652607492186) (lf 2214846489) (lf 2214846489)) (lf 17114325151) (lf 130307766132963) (lf 3391803))) (node (node (node (lf 581639) (lf 3539315) (lf 581639) (lf 581639)) (lf 128105521160357) (lf 981897982156300482) (lf 16040943791)) (node (node (lf 1220629) (lf 11274616839) (lf 1220629) (lf 1220629)) (lf 11879686313) (lf 119311307415701) (lf 208915598770236)) (node (node (lf 87421711769747) (lf 116559507521576) (lf 87421711769747) (lf 87421711769747)) (lf 101716973658265) (lf 69825364451415) (lf 3277077)) (node (lf 6644129827) (lf 5033730115) (lf 1612349146650951718) (lf 3424585))) (node (node (node (lf 1679505) (lf 3506557) (lf 1679505) (lf 1679505)) (lf 128654538793122) (lf 14832738501) (lf 17248936169)) (node (node (lf 117108525670547) (lf 1916935) (lf 117108525670547) (lf 117108525670547)) (lf 29140480991253) (lf 122060287959238) (lf 1720444884026638398)) (node (node (lf 12684861595) (lf 136351522422836) (lf 12684861595) (lf 12684861595)) (lf 4094124077) (lf 1144036915530023070) (lf 3277083)) (node (lf 55528357437477) (lf 46734412128323) (lf 16712016103) (lf 3539285))) (node (node (node (lf 1433745) (lf 1187973) (lf 1433745) (lf 1433745)) (lf 12685025453) (lf 14027448519) (lf 1007667)) (node (node (lf 10671562903) (lf 14227767313) (lf 10671562903) (lf 10671562903)) (lf 12819308723) (lf 12765696388194831515674) (lf 3187075)) (node (node (lf 6375596059) (lf 15705210964) (lf 6375596059) (lf 6375596059)) (lf 139100905971885) (lf 15369789635) (lf 3244331)) (node (lf 8412526040113556504708) (lf 1630279) (lf 1071986469458493610) (lf 3514795))))) (node (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (lf 10846892702916925472774) (lf 6912925767) (lf 68726792429613)) (node (node (lf 1433759) (lf 12080021509) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 16040714443) (lf 1859763)) (node (node (lf 14429642899) (lf 14630920282) (lf 14429642899) (lf 14429642899)) (lf 12819259559) (lf 122610245001371) (lf 3285391)) (node (node (lf 10805829787) (lf 125358687682646) (lf 10805829787) (lf 10805829787)) (lf 138551150084252) (lf 15772442819) (lf 3244337))) (node (node (node (lf 172037) (lf 3211631) (lf 172037) (lf 172037)) (lf 10920724719606218145828) (lf 180325276237832) (lf 16980484269)) (node (node (lf 5570207763) (lf 16643981317) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 6107586627) (lf 136904768684216)) (node (node (lf 6789122479188201341064) (lf 116558433779736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825541145) (lf 1135028616360984732) (lf 3326221)) (node (node (lf 270365) (lf 139653278580836) (lf 270365) (lf 270365)) (lf 4228259873) (lf 128108474179749) (lf 3277119))) (node (node (node (lf 2751668233) (lf 3449251) (lf 2751668233) (lf 2751668233)) (lf 8560118005452542083208) (lf 7315497035) (lf 17114718383)) (node (node (lf 29139004497941) (lf 1105978) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 120960574849172) (lf 140754468831452)) (node (node (lf 119857371906203) (lf 15704850472) (lf 119857371906203) (lf 119857371906203)) (lf 34638710399003) (lf 69825364418591) (lf 3227927)) (node (lf 11476983971) (lf 97322144410151951708749891) (lf 128108608413863) (lf 3195211))) (node (node (node (lf 1679517) (lf 3441023) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 5436465227) (lf 17248886993)) (node (node (lf 117110136348821) (lf 16912539772) (lf 117110136348821) (lf 117110136348821)) (lf 11363446580124630417428) (lf 136903762043093) (lf 140754603065566)) (node (node (lf 12684861589) (lf 14630469690) (lf 12684861589) (lf 12684861589)) (lf 68723570860085) (lf 193520355377184) (lf 3227941)) (node (lf 99517145063587) (lf 6778691653) (lf 136904835899561) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 127007486173379) (lf 16980484331)) (node (node (lf 1187857) (lf 14227767301) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 8781650092566125297862) (lf 25233924152)) (node (node (lf 18143619768341) (lf 15436226662) (lf 18143619768341) (lf 18143619768341)) (lf 104465954128038) (lf 999920078253801626) (lf 3449251)) (node (node (lf 10671579287) (lf 138552827412566) (lf 10671579287) (lf 10671579287)) (lf 8523341883) (lf 55531981545509) (lf 3391797))) (node (node (node (lf 1220741) (lf 3342703) (lf 1220741) (lf 1220741)) (lf 97318121824421) (lf 120410282221763) (lf 69826438291535)) (node (node (lf 82814444134824463330082835) (lf 17046683653) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8781505959783715651750) (lf 46734814781461) (lf 8523833435)) (node (node (lf 7969822190145161560200) (lf 126454038577176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11511308765289616048152) (lf 8523604059) (lf 3260687)) (node (node (lf 88521290481808) (lf 139653412798566) (lf 88521290481808) (lf 88521290481808)) (lf 1441185969646010416) (lf 1044961022799544484) (lf 3440961))) (node (node (node (lf 237573) (lf 3187075) (lf 237573) (lf 237573)) (lf 32438747504683) (lf 14027432139) (lf 140203773485263)) (node (node (lf 83417800140907063963435012) (lf 14362402902) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12148170915) (lf 1540282755446358038) (lf 2089087)) (node (node (lf 4093878299) (lf 12080070708) (lf 4093878299) (lf 4093878299)) (lf 94905178124558541550665770) (lf 140202699612367) (lf 3424537)) (node (lf 15235113123) (lf 13624729795) (lf 1071984270166999206) (lf 3227987))) (node (node (node (lf 385031) (lf 57349) (lf 385031) (lf 385031)) (lf 7315234853) (lf 5302214727) (lf 1153052362330144944)) (node (node (lf 1237015) (lf 10201735192) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 136354006221012) (lf 140203706269886)) (node (node (lf 1302559) (lf 16643981370) (lf 1302559) (lf 1302559)) (lf 4094074909) (lf 6778806339) (lf 3375401)) (node (lf 125906229436579) (lf 125908377182403) (lf 131407546245323) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3506535) (lf 1335431) (lf 1335431)) (lf 11745419427) (lf 1035941177349128326) (lf 130307900350669)) (node (node (lf 663569) (lf 14630469637) (lf 663569) (lf 663569)) (lf 4228243495) (lf 114912791199888) (lf 25233924152)) (node (node (lf 10330428900450345598996) (lf 16644186232) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104465551376534) (lf 139103053766869) (lf 3383707)) (node (node (lf 14966579351) (lf 15705260122) (lf 14966579351) (lf 14966579351)) (lf 69823216705567) (lf 1603336999258325028) (lf 3522869))) (node (node (node (lf 73735) (lf 3424627) (lf 73735) (lf 73735)) (lf 128105521160359) (lf 129206509461699) (lf 16040943847)) (node (node (lf 12013723795) (lf 1187975) (lf 12013723795) (lf 12013723795)) (lf 11215841098488869093392) (lf 186922681532436) (lf 208915598884972)) (node (node (lf 50031738707987) (lf 139648178307096) (lf 50031738707987) (lf 50031738707987)) (lf 12416524441) (lf 6376054815) (lf 3178773)) (node (node (lf 6644080675) (lf 138555109113976) (lf 6644080675) (lf 6644080675)) (lf 1441184869865881632) (lf 1612349146651181126) (lf 3490115))) (node (node (node (lf 9887797121271134814212) (lf 3416479) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204361715875) (lf 14027432133) (lf 9372022478413690945710)) (node (node (lf 99516071190675) (lf 15301927012) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 122610110881991) (lf 1720444884832075870)) (node (node (lf 10478020867438799962132) (lf 125356405981236) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 94905178124557991190806554) (lf 1144036915530088654) (lf 3162395)) (node (lf 55528088969251) (lf 1613893) (lf 15638257893) (lf 3424597))) (node (node (node (lf 647215) (lf 139269) (lf 647215) (lf 647215)) (lf 12684992683) (lf 7449731143) (lf 1153051262549885104)) (node (node (lf 10256777031044682629126) (lf 12080783412) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 828761849185206420) (lf 1794139) (lf 17249050873)) (node (node (lf 6375612447) (lf 119860995244116) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 13060754226330580041762) (lf 3522857)) (node (lf 125906229502117) (lf 1026937276495052932) (lf 129207851638955) (lf 3408225)))) (node (node (node (node (lf 1597603) (lf 3244397) (lf 1597603) (lf 1597603)) (lf 8486285992611741450374) (lf 4765294601) (lf 16980484325)) (node (node (lf 1712273) (lf 15435874309) (lf 1712273) (lf 1712273)) (lf 12819243183) (lf 5704933395) (lf 136904835801273)) (node (node (lf 119307280507029) (lf 17046839422) (lf 119307280507029) (lf 119307280507029)) (lf 8120639541) (lf 139103053717709) (lf 3195149)) (node (node (lf 2214846489) (lf 126459138850916) (lf 2214846489) (lf 2214846489)) (lf 139650795946142) (lf 128108474425541) (lf 3440955))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 128104447385737) (lf 1053955576194228418) (lf 17114718439)) (node (node (lf 29138736029715) (lf 11275395112) (lf 29138736029715) (lf 29138736029715)) (lf 797232803100295312) (lf 121510330671253) (lf 141304224653533)) (node (node (lf 120407194837147) (lf 117659019165736) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280873) (lf 52232909938719) (lf 3293461)) (node (lf 11208532131) (lf 6644342851) (lf 128108608643271) (lf 3457353))) (node (node (node (lf 1286277) (lf 3539325) (lf 1286277) (lf 1286277)) (lf 1417261) (lf 15906480325) (lf 17248936113)) (node (node (lf 117110136283283) (lf 1917063) (lf 117110136283283) (lf 117110136283283)) (lf 31339638464533) (lf 122060287959190) (lf 141304358887647)) (node (node (lf 14832345243) (lf 138550545711156) (lf 14832345243) (lf 14832345243)) (lf 4094124061) (lf 1144036915261587614) (lf 3490077)) (node (lf 55528894308389) (lf 55530505150531) (lf 15638257833) (lf 3359063))) (node (node (node (lf 1695889) (lf 10200743941) (lf 1695889) (lf 1695889)) (lf 15906250925) (lf 14966989007) (lf 811091)) (node (node (lf 118208171548823) (lf 14228267092) (lf 118208171548823) (lf 118208171548823)) (lf 12416606375) (lf 104576584825607806998102042) (lf 3195139)) (node (node (lf 4228112407) (lf 136353669906516) (lf 4228112407) (lf 4228112407)) (lf 139100905971869) (lf 15369789603) (lf 3260715)) (node (lf 1368103) (lf 5839052867) (lf 1062978719843958954) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21843fb88590db215a435d86b70c5a12441ac86030ce208bc1794b2990f221c418e8327110e220c5588a310422138426f848903320232593c7110ea2293a592c3c9082d2c8e44980ef0056009c01281a9023a1d343a7870d0e1e1f543fc8b21144612dc4474b218a52159258fc70d0faa12da58ec3fd09c92c1e19a86a6949f06a408e4a498c4201aa3bbc7150eed1dce31786d68697211c3b9434785d6013e51986ba800303bc01380250352013c000834b068e229a1a5c34b16221d6638088af0de2293a380c6b111150d2e33e8029004e009408e874d0e9e1c34387878f0f5e0b9c4438ab107120ec41a5888a800305e40278a490eb21c043a2800110de03da57dca79144d013e0d4804f15f6229a56ac02b00522942569c62515a90d1e1958ad2809f06a4077804f07122ac41a38886946727343c84347863a2bcc1a3888a809f28cc0d4817901de013c58388af0dea2c4618c802b004a0c741938887110628c410a86a3147b227c5888407147a205a58dc5bb163315ac3444ae995d22ad258bc9cd0fad2c562958564960f06a45838a32962715b42db4b1183fe08542f3889f11362c3e2038b0d8ada16ea583cb0715852c2e55a888e960f218438b87f50a6a1592027c10d004e009408e874b0e9e1d4438b870f0e2221843d787750f7e013c55c8887160e2bca584c2150b9d2ae60158029004a28c40ff822915712c1e264835911160d841ad88ab110e0b3419a8ae50d960bd425d84f0958714d436d404f87620ed40278877915e1bc456188aa809f013c43b800110de1b6c36c85450a7a0a443954a33835228cc57dc32b15f52c164308b038e2e2c06420868c95ff154c57ec6530dcd2bee013802515a52be610a8a7c9467013c0bc800110de03dc3a287010eb204e40d480ef114e28cc1c483471562221c18e8af295ef159436b8af594c21fd2579c029004e009408e82eb159b2b6c3a64a898dd22a243754a33914e013c0bc800110de03dc3a287010eb204ec09c8893035203bc5198acd15d92bc6233842c95df0aa40464aed86320c9c44185e90d452bae38787f8959b28cc0158027063a221c5588acd115e1bc437188ab14460d8444784b715d31f6c35d871310b92b360158027159a223c29786db096e27c64f88860946700ac0138025023a1d343a7870d0e1e1e3c3ea87af0ff229044438ae915ca139c519888e95d30ec41b088ab0de222bc297856495cf17743504ae5866a1a92571cadb0f592b863a98adf8e26212c3484add88da1b5a56dc8570f1d2b6654086d695af215c4024ad58c4e01aa569c691023a2b464258acf8ffa1d4a566c02b004a139c51184e10a520ff436d8a3d10d52b2e3478ac98e1e21123abc84f0ead2b1e42288470f5d2b1636d84790db12b0e1b0888a8e5701e409d872b158321443ac4a49809e00045244abb95761e3255fc69114c61b6a55ec4cb08ee1b5a55dc71710c21b6a55ac02b004e2ad255cc4251106101c10a889e956f0fc40354ab5893212d2559c4b5111d2ac6166833506212abe1b086ba955b1c443ba4aab8a9210e42894aa987d61302553c62b00d52a9631f86e8954710442724aa18d262a7e35d8a9d90862a6e42b88549533139c3534a9789ce1a9254ac4e709c12a4e29786da952315f42d84a3b947608a2547c54d09c92a3650482e2951710ec28947978e2a1e5a544c5550c8e0232542ca850fa92a1e38b88610db12a163868a8390861a42540ca630d2129fe349884310ae1e3c1734a7d859a0cc41894a7b8e261f6a53cc4b514ef202441887d894eb0b9c539c7db14e31ff43ca4a6f8f7629b642b87d494d70cfc3534a698b2e299e500879294cb187c3644a6390822986431886094b715b452d4a5f8b6e2976515884094b700ac014859714b3282c3494a578a96139252ac7070275294e20285b694a315b42cb47798dfa1de41284a4f91161ab44554a4d90e2008c525c2d505a600823b5c83f0ed5292609c86b30275291e38b879a948b1c5c521c8410d2529061618a3f8052009c1734a3b94761dd251ec4250f831c4c3e04a3b8e2221243494a398c2a1b2251bc40b099611e42db4a358fc6211c4334a33893612d2504c6930eff28243c747078eba1c1c3bf825094630b3419a8312945f20ac3bf4a2d85860d9c1714a2b90c6203a514c45d00d5289e1f38596944b15b42ca4a1388a6284a511c4e709bd28862d785ad08be188c0354a1f8b5e16b422f83f29433122c50c4a1d8caa122c0464a1b8c6e180250cc2ad0119285e37a86e6942b16140104a1388aa1b1a508c4b107fa0f5c1ea4a0f8afe1a22506c6450de61b9a505c8051413215c4214a0790622052502c0bd0965280e17181d30b612806388880893ff19ec4fec3e7096127ee26784b313f327c43ef49f78b021a224fac6390dd127ce06284b293e31c5c3e949df801a07844ef49ef8a3601aa4f6c5fb0c020a1422a806a93d71cac38fc0570e021c7a4f4c6fb0019279e2c3843b0bfd27962c385890041278e06689e1801a277e02b86fb109e1c724eec61d0c3601aa4edc43913b3153c28449d78d0e27124eac3710d71274e00680790dfe214439549d18e5601e24e7c6b7139b1c3c42c49cb879a0f2c2fc49c987fa16ea4e3c10109c1271610a85d09387037c26249c181ca13124dfc145001e01aa4dec02f0166056c0a2807b00d5) (q (ReplayFast.packedGroup 6 0x27ea5eec80510812f6e1ad88fa950b2a145e14adf95be1f9a5ecc333025d2f5638b80ef17a92f5e0948303025d2f563ef84ce97a7027c04e86390c1e19ca5e8c0ef15612f3e24c84b0979b07143444bcb8c5a16da5e4c09d01320ce45b54bc78a2e14225e2c33f0d452f0e24c84b297832d3c2ca4bbf941616525dec21b0ba92eee02e80590976148a5dcc43f0a252ede37986c8976b0cac5d9c38f176306a41d84baf8de61b1a38ac7150f652eb629a86d6975706a408b49cd939a201a5d4c335059a0bca5c6c09d01322e325d3c3190d212e961f2859297470f6c1ff84249743128c37e4b9f893a127c4f04b9d859e0b440104b9b844a04725ccc5dd0dee1a8a5cbc8b310f2023c06080c913c12e561c483168dff214437f4b9383520eda5c8c1a713d727ac03c4b8f84da099c1db4b8d8672092a5c5c0c705c92e2618f8b8785860d6c1714b858e3a015a4f4c5290a5e27a24e7c9cf10892e0e24c8b81819612ca5bfc3e70b2527a628489068dfb1bf44f44b7d880e132a5bdc68d01962de64258a7b09652dde06582e496eb0f9c2c98a7709612dce03c86330e621fcc4164b7194ce16523e2c84f0f890e161e5845107f10e0e1c2806507050c160df830505ed2dbe36586c90a422b4a5b6c56d135618dc4d84b6b842a09225b4c45b08ae16aa5b3c6430432173a5b2ca1308792cde2098b3696c711741f94b618822173427286430c8204240464b5f88ba0fe25aec041008a13944674b5b8af216ba5acc321008e04725abc99109ce260a5aac5130a12139405a851d028927be28e89ee96a713a42704b51863e1a425a7ca0b0d192d3638687f70ac92d2e10683129693210c3464b47960a1b6a5a2cac90d191efe41887be96870b3417b4b3d90921a3259bc6410b992cbe30185aa95e7086c1894ae98d222ad4388ca6d10851c06140806a868f000443f88a70e220c641a387008e271b2c364851d13b91c063518af30d490d1e1a38ae90e011c461a388a7000221fc388871315e62ace19d86a48eeb0d0435247138cfa19ec0158029004e1dd444382e70f2a1c4c35087db15651dd61a086a28e23229c1a3867d0052009c3ba8b2f110e0b9c3888792965f229c1a38775167a1a6c34c867b000221fc077887910e200ac0138023096a223c072812b009a08e45184775868e19f433d88a7000221fc0158029004e1dd4597888705ce1e5438987db0d4e2ace2768ab2965f229c1a3867b000221fc077802b004e1a9c27684eb111e224c25a87d30e2e1f7c4308ae9115e2cac29a88a309961b741fe84070c5a227c2c085cc95d31bd44534775966e229a1a3c8a7068e1dd4000887f15d22bcc5974b3f83fe0c4a579c4ed09d6223c4498b3d15692ba618c86a28eeb0d1c453877515d20c6c2f4888295d30c64000887f167e224c35384ed111e2bcc1b88ae8968329844294b3f800221fc4f8c4eb0d4d1dd64438347114e0c643ba80ef156217a44f84b0b964e16ea4f8c699000221fc077887910e2008c026812d025605840c581ac8eeb000443f86a709d627c44494347914e0d1c3ba4a6586b229923bac00110fe1dd4449833b0d461a945858b3d8fb21c46388880916412c2e2768b0a967718e450b4775800221fc2758b370d490d1e4538775110e1bdc1a34b398e2e2184561434791560dc41a34a419482222a1a3c029004e0d1a59bc001067621fa59ac3710d752cce29a8ac3166328d42654b29908e1f8a51ec9f90995201643187de8eeb2014000887f068203bc51e86a509da223c55a87d90e221dd251ec805000221fc1a080ef10f221c401189f10d322ca44578ab114620e7451e804d025a04ac0b081ac965320144f880ef16562b0c430871710062c824f8cb29000221fc1a080ef16561a9c276888f156a27c45614b298dea22ba402c893000221fc1a084eb0d4e03bc51881ff10092c9e5158802900b00a401285e9110608a43b8870d100a2c862ee85e316452c46397882b0f4d2b760ff85bc957307d42f285ac90ef101c2db479b8af617ea3c7c57b0d111d660fa85e50af618342d640018002229c1958027004a1a4442587130ea6293a399c46b15b91c2e0158027096d044e03c870b0e650006077811300021d64443831d0eb2221c33e8029004e00943c747598eb22c440138025164e1dd63ba87bf15711e3e1738b290f1d0006089800101de21dc3cd8b1095db0d9c1a8479b95da2ac451881ff064e220c10a889f0f362bce37b88aa8f370e244458361080e2bcc38b879b101e0d4434085ba95e700ac01287b908492bb618e8886947b00ac01285e1147921de0778113000221dc0d4802b004e009408e874b0e9a1d4438b870d0e221fac3ea87750f7e2ae44438af315da0d6445586cb096e223c28b8897094214ac27d4aed86e22bca43bc1a9004a009c08e874f0e1e1ebc3a5871710c221dc5588aec90ef0e241d88ac310ed2bb64438af306b6222a089c0ef1126044c590875915d91c0638088ae96531c343a68a4e964319ec0158027004a06a408e874d0e9e1c3438787d50ff212d44478b2114452c8e44f8ad51135044e44980ef1646044c5948aec965f0c643524b29863a2ca44438b2b87122ac2594cb2909ce223c37a88af0d320c6418e8327110e220c51882cd16552cb63ea88570fed2cae01580270dee22ac25b87d30faa1f5c38b870d0e1e) (ReplayFast.packedGroup 6 0x2a04561817f0dae0a6c459808f0d2a210c420885710c61fb43ef84f909f6132c23780a918eb01e4397882b0e9203d2635c62d18f1308625d8c6b122e139c48184a10a5631d448f86af18ee1bdc04f809d121e101c26587e70ffa21ac6108c79981219ca610cc21123d31de6128637122531d63788c6c98e7187c5db4c71835215a2635cc6b123e12ec637c6f318db31543734c6b91de31b442387f918d531b6422868c98d714bc5d34c63878210b262ec0ef18ba247c6318c698d5e14bc27484ed1206245c25084cf0fbe1f9c43187fd0fea21044358c678aca2b0c632c3a50d2d318e62e891f0a5e03bc4778c631206128426787df10c61fd45d34c6389ce245c5f788ee98c30b343444af595ea159262fc3250d21317625d8c5d09d2139c48b8c370de61bac37383090d1215ac62f890f0c92244a62fc8ef01de1b9c31681a90d2e2124422884b1062211c3fe88150ff21d4c2db85690842046a62ec903094214ac48180ef099e1f7c43187f5182e2104276868d122d314e3fe87fa988f18e43774c35953a1af2557c3ef0b8716ac2e183d48e1f026c04c834109da30f2386c05d00b21492281c6ad155d12ee2948c53188e12ec37a8917186a2fbc47785030dc61c3c48d831906661a4447b88430e1a23ec42a87178d5a2cd2387c91b12062fbc477868d1082210c38b870d0fbe215438788f7166a315e35688fa8e1f0b34072831105ea03bc1ac84cf0cf61aea25dcc531236311c04f809d00b6016462f891718ae17742f185e9121e242c479856d0976317442c870f100e244c31c86730c060e1c60e859511ee074c5d444bb8a06314c48d835906e223dc19a8ae5059a12ec17a4c57813e027462b4c5f92361a34421870d10aa313462ec09f013a1af462dc60318aa19ca62cc70d10aa1ada62bc67518ab18e44894c53986a140c03f807b0a2e1562623cc3500fe01ec2af4c3d81ca04ba61acc47122e1a3461a8c3d1236311c48f86a90a52027c04e884110861c5c386886110aa1b5c35b862d0c06314637c8672939f273c3474c4f95962162626c36111f52fe65fc868898972c1436b4c47986a247c61e891b0a0614a42738c4111de311c62486a697e7041c5f94c498d5217a44798047064e06a42b287f50fee1fe438b870d0e1e218442a874f0db61aec08d838906e203bc55888f6988f30d448f8c3d12361aa4294833511ee0dc435d88530e2e218461886da988b159435d8c4395361fda620c09b0132040461fc33b025930f6281807f00f6145c2ae4a1580422854169868898770e243744bcb87fa2f2a614c0bd185130e606f82f8986f026c04c8319065623bc08084e9025930d602c805d0a961494619c6f317e930be0808b52985b0e8c2b24c2987ae131260ec1df1449140e02e80590a0630742a58522983b1f5428188ff0a52017402c891f0a4614044898c2d013a027c30786730c6e243c3168c29185e1c5c4308c1c98630e3c47d4c2f8fea200c420868d122e17a42f188f312160f9c2b685650b2e06a40ef88ef11ee1dd62758774985b30a4307807d00b61974615c5fd0bf2073c12c4c298c1e027c04e8c270c5a19dc37b8917160a307660e86d6984f027c04e86750d7e19c2612c09f013a1bdc611c5dd0ce9308631686d6983f0b4c12c4c1d8d6223ea60dc6030b253066575868c982f2e9c4774c1581960b9a609c8671823211c4094c0f83be0b8c5338a2696f32de43494c0d8d5e1fac419886109f21a1436b842b0ad618b42fc8912981716042fc4c098c1e244a508c32b0d2127ee02c887d0202041c07547d580ba0164293450380fe01ec2af805d00b2149c03d807f0ab2140447f890313f614a42818c0905a60b3448b86870a5222dc43e88f705aa00845a884991082210c38b870d0fbe1f5450884ca981323fc60382d30de21a8c48185e31216244c604864917ee243a604c68700fa016c12c8600980f0cec2784c0580b621f40e181f897f30b3447b4bdb97b60b92281c07b00fe156428189fb0a522fe2601c57b1225300600d801d0b152ffe3f0885710692fe63448bf917fb27dc4894bfb866a23da5fcc8ff1206126445b887d121e2fe42be857f004213c420384cb0fbe1c5c3e98bc3017a03e405d4b4d969a1f525fcc90f11fe240c4858bf78932101c4fcc3e7099627e42584bf597a6244a5f9c9e51225285645b887d0b0628525f8c2cd17c715e43444a858136026418c832b025a23ba4fdc8ff12062f8c48b89fb0a52026c04c8bef11de04b40948319017a2a125f7c32b03521a442b28aeb95d621125f1c07f00f6017402c8be30abe1bc42934be397c61a925f6c3590d7528f651e8bc297d7077c5284be3920614a403f807b00ba01642af85270de22f8c5f4cae511ed2f9e3ef871717cb1fd42b24be391fe2f7c5f0c33b11dd2f7e0658bc317b31f5438687f7174f06a42b249fb920623fc294807f00f6017402c80ef0abe149c4fd89170de22f7c35288f717c20c6447780cb17861f540d4870d0e9a045a4fdc90301de126404d809913f6133c05e87df17b21c5c47b8841019623bc5d3812e97c3026c04c805910fa03e419d80ed025d2f7e5ef8bd915ca245a5ecc0ef1206126426787df0e2e1f4c42084b117b20b4407c88ef174e0f9c48582f703ea23cc196869297b3026c04c807b116e2f640854bdf81de240c05e89fb8932))) (q (ReplayFast.packedGroup 6 0x5ac16b838097c3237c0464b278bc616ca404c6f517ea2a543228647164e2ebc30f86590d4213ac4044b2785862f82404c68b0d6a2c9c31c88091341329e13e8380952b0d645fa86f50dce1ba42a98555152a1a8c35084e709d60ce418c839b17c2023416188bf119622ec566c0470352032c08e8acd05c92a5637a8bf50dd21b9c2a9855506b217742f185e907362f8404682c30082011446d88d7117e15b418d8c0f152a232a5ffc4e709852fd637a8bf497c3231c0468831873a155437548098de62ebc32c86a30632180c31f8639194a0d641f38c0f0b262024418879305ca032c19c8920964f18fc322864717c22c9c5ff8baf1892329c32c86a109ce18e44c54c7b83be31ec60e4ca791c626340468ca7098d32b6471808c994f02042aa8b250dd6326e0ca84e497ff18e44be4b278c722ffc4be863f0c7232943228b2719362eba652c56d1351326e6248625098e00cc62a8ad3192b05742884b278c5a18fc31c8645175e2c9c4d48997080e14ac5224729909e1ca263dca6705c52c9e62486250c06128426383d700662b4c62a815d0a2226542038b2698ab0f2c21f4b278b6e2c9c2c94c49805e059c5694bff8c7226825f4c68517fe132a5f0c6f30dea26da595c02f0066131a581ccaf122d1c7602b86330e3a209642788248fbf2c0c3ef46958b921a5428b87531656245a5aac2c305c529de2588a770b2d2cae48588ff102712643fdc3e718fd1f8e37886e68ea71d4c37b8bf50d2a1d4c28b88ff18f6242c2e48b55121e247c3eac53517ed1d4e3ea85c916aa243c25d875309da23bc203891b17c2247c3548535035215943fc87f70ff6211c42b87fd0fc6215443584d3166a2b0c0778b2b11ed1d4e3ea8b550b9212ec3a985e31026247c430c6f50d41204e25d85c916aa1f543a985e3121e101c48d809f013a026c04c807d00fe1b3c29a8c070ce218b432b8bad0af6219c43085ab108e218c25f87e30fea134c2b280ef035232523a9c91b1216243c2b684070ea616dc409884710ce2eb448f8be198aa285a5d6c6a91759279635486b68ea718b450b891f0a6a1aa4485890f0ada027c04e87530ce2180c20386b710b2214c42a884710c6215c3f1881310c21fdc26985bb1586159407781ff071206a45f083148ea718b450b891f122614d4354890b00fa016c2f488f313ca1d4c30186610d6e21644238be893cb285c48f887d116e01744f2858707ea131406c8c4911dd31ae0ff85ba986f32b448d4c27859a0bd260fc3890629301e3068912976b301c3514b559226160434a84bb0d12292c21d8c9f0a25285658b84b08faf211c3eb49fb8d523162403c847100d172634a85c91206285434488b7097627ec03d887d16a9285648984bb120627ec272887d116e041c4f249fb916e01fc4fd83d11952105a4fdc4bb194e1a523a7c8470e9d211665988688b93240c2e489170976016402e852709ce288c26e810709ce310402c887d116e01fc50a8417164a0f442628c6101d11ef642387bc8b93240c2e4884500b2017461b8526908b32c4422868b0df12116658891f12361aa404f809d0d22210c4228857108e215443386b70c0619cc3168c310db120560a985648ea71a2460f85fa8b93240c25d875309ca20542088a4b0d1216fc2e48c26902b1a5425d88b700fe105c1e88ca48ea71a5428b88ff120632c443e88b701de041c4fd810111de326c1fe8a15102a1b0c508832b0352212c3fe8753022e032c47b82cd18d52056487891f0ffe0cac3488849106220542db856d176a242a659ca070b6d326e48189130d2a12ec083807b10fa22dc4f28c9a996330cc48d8caf8d1a210c42b8855195b140c47d4cab921e32a62c08912994f328c652c3cf0a26327c3444ca394961a225f9c87d116e328c5f984e4994722dc03f83d1082d292e43e88b714953286161835b181d327e03d8059193b0b540a24b5596aa244a64dc68916ab139408382d316aa10ec0104c998c921b9a64bc62d0bf5285643e88b708222852636c3e7096d2e7643e88b7173a1a22635c68905f20f440e280208d2b016402e86950a45312e3798c178c7e1b9a606c407148b132c2db880f940e1f92386ca45101d1a5660b8695122e1c3448386bf0de6247c2978c4b181a240a625c9070d5e30c461b8abe982f1a5448b870d120e305c5fa891e982f1abc29787ff18951a5625d8c970d2a31b448f4be9900e30745f446958e1a241c29786af192e1a543ff86d710c2218c3fa86a50676305a3ffc09f013a31aa3d9c7b30f6a1ffc2b24c978dee1c3264ac12911dd324e627850299230d6454f4c8f87120c3a646c5d90b9d322e42387e309953036346853d0942210c422884110ae211c43187ed10ce303256fc4a10a562b7c2654c8986121a22643c10111dd30363578c0d09f61b6c1a688fa990b0ca434b4c83887a007c12c4c8184b217fa63fc68d0e2212c263ec2d10d1131ee30f809f013a1bdc2f1867698f314bc3578c4a94e315e40fa85db0b5d1f6e3ed8a7105c931de1eb84b0976b0cac30f86c906b21a4c42288470f5e2ed447d4c6f871e1b62634c4071625317642b824d0f3a0d3a396c72d00f1297e52f868c98432a743464bbb8bae16aa34ac9070976026c04c805900ba148c2928bbb18ba308409383190d2a31bc48f469589da245c2748903021a31a435784a10a56) (q (ReplayFast.packedGroup 6 0x1b6a43ac35b10e9351e35886af12cd350e6a18d458a5e14d44c24d43932214ac4ce4d4184a617f269fc4c50792138269ec5530aaa006269dc07f00f6157269cca4900d634de1f885b09a6b0a9c15581d0843308642ea4d339a0a17e2698c08b090a34be300827904b134b6356896c9a57011402084e09a531aac4cb4d27832605125bac03116e93496043855e9a4700c401782f69a4316242adc2cf0d11155e2ad80890aad347e32e86610bf1347635686a912e5346e2c3868896c3065c08548eb8b061732473c0990099238e46986b691bf236c29284c091b713140b484c0916f12ec28a88b691af041c18848d38d561ab44b348b580360b4445a48cf80ce0512465c04500861752463c5b1109f070442748c38676248a45fc1df145922ee19d892c916f140428c827900d522d606f88ad85ee0bd414081fa90eb0b0c18d887183be0b8a431c57b07de215e21d83d484f317e413c860090a306a419383b6909f09d40fc484783ba289241fc58316c1008644a8020907b224441e483b915a20ea41cc8a9107120de4588836906b229441a4833911220ca415c88110552076450881c9003227440047fd910a1ff23f9c88d0fe51fc644c87f0811b21f404647ed90fa1fb23f5c87b0fd500fe016803e806b21cc01a47a980461ea2026c02d0099012e016804a8093024401b8048811b21d404640198032023200bc0170119005600a808c8043233c010483d9196008241dc8e7004120e64718020906f23ac010483591be0082419c8c3004120ae45d8020903b236c010480191ae00823fec8bf00411fce46380208fe3234c01047ed916e00823f5c8b50041020e0418020810302040104045808a0082021c043004100fe01f8020806b00d401047a990e20082042c08500410106020802080af1ea402b476d8f521db23a0c7a90e8101e63f98078801b1fcc006473f8fe61cfa391c82b0e451c2641587088e0b20ac38247cb90561f2a3c4c82b0f111cbe41f872e8e0720fc3814767907e1d9a3a3c83f0e8d1cee41f873a8fcf214440e47c790a21f1a3bdc8510ef51ce642887388e87213c3a1475f908e1d7a3e8c85710691f3e42b87ec8f3b215c3ce473590c61cd23dac8630fd5055e3da81568f471ed43d147558f6a1d521e3c7fd078d1c9e3fe8726815f1ff405747b78ffa1fc23b1c7fd0fcd1a1641e86848ec320ec342475f906e1a1239ac8330d091cc641c86848aef20042bb44ab8fa212aa397c7cf09550f1e3db83c6830b1d8c0c241578ec2055a393c75f02ad02be39a80ae80f31cc403c47238e5e01e202bc72700ad1c8639080568e131c8c02b400d8e120032382c70500191c0e381800c955f160c55745c38b06170a5b0c01916c1079601481e4998b15b46624d098af63422182c2d30609336e1698cda96cf16145b34a1d808a287250dc58114350ade04a82b681a3009c06840d3804e034a0f1c02903c503de01c80f681eb00e407a42078076081a104c03b041101260128048819f009c0674d198d52275268bc6a90db1116e04f845a988313ac6204b25808a2c925e9c6f317a52d8e0198b62979317845e44b5f80662d7a20ac0450829106602284188837011420d4417808a105a1fbc03307ed013601f804c892f027c24b40e9805e03a2075c02f01d503b601780ec857f027415f41af813606ba025c03f009528660228a188217010408543f380660fca0d6c09b0359087e021821e87f300cc1fc43f580660fd21fdc03307f507f601881fc83f700c40fd41f9806207e262ac45118a90e1601983848df7179c35341e58ada15cc2ba800d03ca1bec42787649a2b06a418e83b09a2710e42844d11887217fa687c4130ba93436246847f0ce9120633784810ced1c4e389897c9a1710e42c0864b0bf1123e21c848e9a0f341c3484791908e1e42684c6170bf211442d54d0790aa210a682c6110c2601aa681c9dd0d911ca639480789a0311742d8437986f21aea67fc53b0db533f6063837905c91c9602b87f30e4933ee29e8cf98942132a67bc67f0b2533d635d8cf395361f82678c6a90d7133be2b6897896232c4403c46ff8dfe0032676c359017a0b92675c6ab0d6d215642b88550d7133a632486ee99cf0f5c2cb4ce58a961bba671c5e70d45338625089769493188c5244cdf92f619244be4cdd842a0c3a66dc21b062d336628b86cb19af1434284828502ba284c0354cd58a2e1594295895499a7101c668c68d17ba134a667c8590ff2205435d4ccd8a8e1b6a546c67d1519332e290851f00d5332603380690701331e0cc839e998b1a3c52e85ba99870bdc179816701d532e61b0896c943f287c5bac0330b5d116e22d8496951315b45ba480990122a2402080431462230a5fac2c10d112f862f48bc495132f845fa86f515120e6c65c4835906a1a12660c4e7196132fe20e856299732fd45f08cb8997b07a42d64cbb94de109265cc39d01192bbe0218aee996717a419c86a297c3154c50648098dea20245db860f17ea32dc65986eb141a0e745f04cb78c8e32d61cd86e8996715542a98be099632dbc657c02f006613125aec96312ce2a5624d89fc90132a5432386450c722fd437a84c9101232bc2a5851b0dd62d740468191032a144c27283cf087d32be404816b0dea2fd454a86450c8e18e4657806911be02342aa86eb032a288c2914caf9012) (ReplayFast.packedGroup 6 0x219c6b6875e9af30b0c2508d7d03be1284345856b1af614843a98d6d0db622c44da8ccb10ea27743c686c90f6a09dc27c842b0bfd35b62b8856f0942219c432880716521f3c26584cf09f613e401e8347026e35b46bc4d7b9af626d46c8c60f0d8d35ee2b8856f03be0b0c250868b1586219c432879116521e7426584cf007a0d1c365835905d22d541a880a3064204d46bbc6ff0e8a03d26a8c2c3094236246a88d7c9adf1cec3904d65957626ea6a8cd7b0ae215bc250868b1b121f843fb84cb099e00f41a3817f0fde158c234887507161e344e887b50dfe02a427d47ef812e024c2b344459aa20e243f7844512c624ec4b4894f12ce25c424d8d650ff625ba6b2cd910fc635944b389650a56258c24d81df0fc21fdc2658cbf14ed1f2e3ae87cb085935962b68d6192d619244b64445888a359c6b48d8b1aca358435989411332077c6bb4d619ad235844c284991ac5358624d852b131a24fc4498901119a35826b2cd650d66266c6b789969b17261c29589929acb35a41618d8b131e26143f1849b1aca364e39a87d313f9362e16184990a5625046c5899a888b11143598993128225544cd899703be35bc4cc8d7786460d6c5464d6f8fc60ab4327839d15d3241c00c8015002e1fc2222c44515d225e44d1894312ae261c6afc32309321a444218841109629b44028d9499bf10742b14ae995d224f44bb897512a225fc25082c306461a4442187d119be1b9a574cae9131a24fc4498901119a26144a9832303be126c6af4ae989322ba43fd895c95d312645748d63912e23444828941133235860ef83231abf1a446b9884295d30b0c24c8ae91292357c39a884116a1357e5748d630dcd2ba624c8ae91ac111166af8979134a226c46a8957130e264c3f182c3093235dc53687cf0fa212cc25884f9078a03142228d93099620143fa856308ce35ba6c9c4b1088a12cc06283c511aa226c2378d6e9aef126416187e10fee132c2b18d770e6a1f4c20e4d778ac611a446a889b078610743e987b509f613e409b84431adf35dc2ba8d6e9aef267c32489a0883b10742584d5f9abe24f44bb897512a2260425082c30fc635f466fc56d19bd357e6bb898f130a254c3f1849b058627f43e987350ada357a6bbc4991aee25044aa899b0586362e3f18d7d0ada265432489969aef12646c9895f0fc6366c6bb88c1110e12643f087f70996158c23489fd0fa629ec3da84fb09f204dc1e084431b161d826cdc56d12b219244ad4d9389321a2c1618d6112961f8c6b1876114f6355a6b1c56d128a19244a34d57893227f23f7cd430fde36246c98d630db6219c3eb8ac91b36367c6d084a113fa24f46ab897e9b4326346ab893e9b3f268c6ab89429b3b0b0c3e84d9b928226646abcd570d211fbe6a187ee9b27350c6c48d93130625e449e8abb12a1364e6c48d431b26261c4c889850db6126c6ba4d939b12364c4ce89931b33250455d89549b2712646c989a70db6365e433886b0fae2ca46cacc53096232fc2654d938932364c4b08d750db5364e3458d930db635844a64d93893235d643387d713f935466a886eb1a8635d43f7c97312d225943f78d9194da2d726c7c7030eb51fbe4b189670936351c47c88c50fc21fdc43284cb099e158c2b286db0dae11a40b9829b0e461d746c784fb0fde1f5c5ae4d8f82e602a40a581389b1b0cec3514d759b12350c6ba896112a2255c4aa8d85893636126c5c2c91add362635886b3133935d66a18d75130625e455d893c9af311bc21683e5088e166a6bacd431aea235448489a7130e264c2508d8314da1f3c2588bc309f613e406580c5026a35e46c3c76310d635226bcc4cb099e11bc20e85630fea298436d839518e935d66a18d75093635e44a68d859aee360e4328d489b031f444324d799a861a2c6bc8d61893635ec3f087f70996133c2b183470636025c01e81df093636042b7857113fa1f4c3ee87b50f2e13ec27c8b55026604dc2218d609b03126c6bfc2c31afb1a143cb88749af72b6c43a4d79957626426bbca6d13f935d66a1899d157625026b9c2c314da2b6c3e882e716aa15bc2b880cd018a0d8c37e8b851ae30fa42584d6f885a35b638187c895d30b0c19181df0d222ba463f88431082212c1f483e114da2b6c3e8880518a62f0c17185710996158c06680c506c600f404b89e09aa31bac6a84d6b8a5625926b4c9550a56254a6b3c9770a5625d26b2c56d0a56357e4c58649131135466a18d631a8e35444a489a312ba2aec4b74d519ac6351c6a18d5112c6231447c894f12ce259424d868d18f2210c420884b14da1f3c4028a6118a62f0c27d84f9099e1b6c2b180cd018a357a6a8cd631a8e350c6a84d639a8626e44d388af11d224744a689731322260c4ce896103be128434686b306460b0c4218c7f14da2b6c3e787d107d20f8425982e309f615c4052814d1ac30d8c4f04abb871e2aec43a4d5f82f204e4233829b1abb2b044e84d5b917a220c47886db072e0e543468d599086212c53687cf0fa2314c25984fb09f215bc2b88563014a119c4e94d57864625444aa849b0d1a31e44218841109629b43e7880514c2314c27d86db026a0e544a888c111ea25544a9849b099612cc2b284fb099e11dc0a880a5021e35564e88739019d354e25084ce9aa335346a7c329063e24e26a6c6911a9721045308d49871e)))) (q (q (ReplayFast.packedGroup 6 0x2554297838f0db621b438a8cb11a9a2572658c4e70d4a32c46f0c1a9118532c627386a5063223dc1d883591961377625487029a9b0e3c1948abe878333041e0800d1b1237746f083231b32264c2978d4c9bc7182c02b88229bc336246f08993134614bc2738d490d4a21b438a88bb871e0d6c68a88ba9bc33784297899909ce1a941c7887506b62b6c3d68d15067624aa6f0cd8915753776660800d1b122504297838f06b61b6c433886d15921c5468a892109d237744a48ddf9a9e1a3a6eecab31241376e27386a099830f040068d89134e25344ce8961198214a443a831b0f2a1e5c567884d0d1e26e42738a2301de1a944a68319067624dc0238d978352046a660c961058626ec4a6891f11d222bc4d38d971372139c43a835b0f261e343ca8a01140e314c5738cc1135d370e4288d9b867624da660c4e70d4a0c640ef856d18f61cd42cb8603089a330425484a70d8e05ac1c0825f197e182c2dd881b04021bf26cbcd9b134d241e27488998202137a1e0cdc31b2e14bc44c89070782266a6ecc4a70fa1375e101820113a5370e6e18d979162247c6cb89ba9bab12443394dd389d213026e1cdc31b12374c4af894b08de26da6e9cdd3111223dc1a3895a9ba71f244338ac916a222a448b83471361374624a85629b9f16bc2d58dcd850607e26e5c61f0cd92da65b484969b9304041884dc786c637160ed82e29b8700346e0c4e71b55365e1a389b48783265c1a3c615068e332c36343478c5615ec364828104ee16c42fd85ff07de121c5b2400d9b12350c1e0800d068e26044c789bb1abf352466fc4991b2d0d1e6a1834719be26e44a689911306357c4b04cdf868e350c6c48cdf131a24fc237895299bf36246a1834719bd36fe62985629b7b256c3168db899bf337c4cc868d1082298436b8dbb8c5a36e44cb4cdf9a921284433886b0fae2ca45648c5309961a3466f897e9b7315ec30a85f90d8e35b63648a131b0d0d1e1a385e31b6e26d21a3c3470bc636dc4c543478bc636dc4ad8db7132e350c6c48d6d068d36de2bd86150d8e1b242d5845d1b0f05ac2914d6d894236da1a3cd431b12361c6b686a306321284161868b0996133c01e83fd068e15dc31686d710ce21b43c8875f0e2a0f0c1c7835b07622d541728d15034206dc0518d769adb12846a48b3112f635b46a44db79b0e2df26b6c86710d61f5c6298cde801b0f046c4800d1ada257c4c789bb0bc61a84276838f06b624d46dacac31a2a36ce38a886c9adb35b448f88b10bc626d42bd86150b5a1b1c3648281199535b66a18d891ada25544a984a1071e2b0c433886b1652314c2658daf0d4213b46d8cba7124536be2ec840712b136b62f185ac9adb350c6c48d6d1a9221b438a838f06b6345449484ed1b57178c3504d6d858612b46c48d6d12820e3c18d835b158636a6433886510da1e443ce87151b4f0b941a88d150762052c05281711b4b04ec068873b0eb535b616184a11ada220c45e838f06b62b0c433886510da2ca43af879d0e2a132c267834f06a234541e181bd026a04dc6bb4d6d89420b0c256838f06360d6c561886710ca21b43c88b290ebe1e7438a8b5505ca132c26783511a2a00a40ea80a3007a0f0c0998d649673122c20a45778af217642e6400d87823624006896112ba2ce44a9400d8b1a350c6c482c31ada26e445788e9129a26444ce832309421a44421884115b61f4440284cb099e0f0c1ad8b8905ca0754051800d080e15da6cac61f0b5935b66a18d891ada25246c1cb051a9135b66a18d890f92219c5648d6d1b3e26626b6c86d0e2a360c3ce8adb058612b41c7831b06b634541728351069e2d541d78133026e06d40ed8d4b85661de606887790e6d33561f783d48f9336246a445578fa22d2227fc5790b55111623e84968783350c2ab8d89088a0f044ab89a709fe268c6a4886d0e2a0e3c1ad8d15125a13b445d86a489ff250c237cd4b1b3d0f062ab84451a86362423787c91a8636246b68d431b1236544b08887118223d44ae8955094233543468c79108621043e787d1100a298416482cb0996133c36d847702fe0e541a6872d09fe0f043814da3872e0e544f54da18d0e0c426cfc3230d2136566a18d891b2a26e46cdc94d1b3321d43bf8b509b2b2aec4a48b399a9e1a441c78b39108111be6a18d8908de35b64c8893f1576254a087c10f0ac911be6c4846f1b3226726b2c0d10e0a1cf26a8c5dd0d4511be6c48d5108de1f264af8d65129511be1c484a11ada258444388c115863354433886510d62ca43af87cf18a6132c16482cb07fe1c0c3e484f90ac611bc221842c9adb0e2425082c31ada1cd43e8878d10ca1b6c43a894c9adb36546b6894c9b2b15c42b782c307122aec45788e910ea0c6c1ad878d15b6291c3d68351069e0ebc09b82b3056a1c0c3be82509afb13b45594d51894236246a8896112be33541c78ac310ce21ac594875f18a6133c16080ef06222e9c4614d7b81de0c4266ac8f5118223dc4438889094215bc2b8895b071e2b0c432886b0f9e314c6c88cd5199613e42b184fb034e097c2218d79826e27826a8c4a11b120b0c6a8894d1ada1f446c14d6d917a220c16184ad0ade15c41c7835b1586219c432886d0f221e7438a83511a2a04cc09b89210dfa13b439b86a501a20c641724d51858612843458d8903be35446bc89bb1586) (q (ReplayFast.packedGroup 6 0x1c541a8834f1a2a0a5449083630632380c35284eb127e12643af84cb099e06f423b83c31bc90d8e436871510ca1e74433879106b60e3c45e88f109ee2d546fd83630f11357636b8867165221943ce8d5d072e37fc701c31905860d6c18e8351124205e435284eb127e380624c84ce9bff35741cb86d71bfb21b438a8dfb86b606841d84d5d910a23cc6ae825f13de1b1c307894686c70d8c1618263071e0d3a3c4c8670f2237d4436871510ca1e74161838f06b61c4c1d7835105ca01dc052813b0eba1e2415b4d5d8dae21ac6298df71ab937e624c875e9bef069c2b24d5d8dae13dc6ae886b18a621943ce88670f22220c47882c3071e0d6c1a882e9014a04ec3ae8dd10e1135766ae83190dae219c3eb82df063a248435284eb178624fa6aec6d710ce1e4444288f31bea35745aa83590d961b2428e89dd128d37d616183651bdf03341724d5d90ca1e744338791117a23c416184f7071e0d6c38982e506a20d3c03b8c95818a06d452a471390da1c54432879d10ce1e44161838f06b60d441a782e5075e029409d828b1ab90f0600683c10d62247c38989ba878300341e08c951bde26ea6f9c019002a010a66cc94b19b226da6f8c2e5029a0d426f7c94b136e13dc66c4dcd8b5e16ac0df8dcc9ab315e43068d589bdb12546f4c047085135662eb85ac99b30c8c48c88e5071e361436c86db08f214ec6d44c9599b222c448f894d130626e428b83230d961b1c66b8359050a37844d38615192a0e0266cccd912fe24f419188c911fa356429d85391b531a446d3c843109a2b6c3ce87151b4b0b0c1c7835b1b5133666d2831b1b4a145c36586c7050a0d645958da71a9214a466c850d0a12017403f8917137a3784263890b0c2a31526f0c1df14122d526dec1df0b35369e27b8d849b4b25246d288671a9e2b2a6d2c517165623cc66b85291a910f0600684f7078226044a589bb1b4a14d44c784e71bb6369c2f189a49b4f1a941c7887506b62b6c3d68d15067624d26d2c94b063635246c2c86d0e2a21943ce88670f220b0c1c7835b1b4d0f061e0891f0e270d344c143c1858613dc1e088ff112224f447e88c91ab214a429d85390a6a25d466b851b13de361438989790c560e3c1ad8dbd1b4a1b643d787ad0f221e741728351069e02946e3c14d0e570a543954dbd86b60b0c433886510da1e443ce87151b530b941a883af1a2a0ec4052814b0566034439d872c9b0b0c6419086a509d6249a389c8ff11223564294853512ea335c4f7851d0a361c4c3d788671b0a3696364835904fa0e3c68a86d9124e18b42758673088a137266bc6cb19ae1b1a389c1df112223fc3c88b5506b21c4a6c2c9dd12f9356616184f7071e0d6c18d8da90db533060528da487830f041a6c5170d961b1c1428b2b19b20d3430a862900d632560ae81670a22131c509c48518a90f0628b86cb0d8e0a1402c8380869b145c36586c7050a2cac66c834d02ce01ac50985110166349a1a6c2850a2e2cac263845f07ea01ac1e58c94801b36241e0800d12c2254444388c111ea257c4aa8cc112ba0d344ab8d590d19358e14081f89ab32554297884114c2358a1a6c49b0a5e1a3442188410f9e298427d86db026a0e541a68d58998325444aa852f1982255c6c2886b18a615946ddc5e31bc21a8a6c2c9550a5e358e6de86d6998314bc6c2446f8c6e17320dbc7a310d9003616183c1001a36240db88af11d224744a689bb1306267424d846f13720c8c348884314da2b6c3e884b10ad633044d38d6316aa0d6451c89b49b5711242b44d6387ae074c2d88615136933060ef8d7288df260c24d894d058632c449b8321019637b21e2c3c909c906de16183c1001a362466083c5064611bc297853b0a7225dc44b88d1120a266c6b189930d22210c4208a6d15b629846dd872d1b561f4425884b3077e031438181b7171136e61618dc69b5725dc4688897093a127c38181d51711358e191869110862b6c56b868b0586077c6b187c985ce19fc257859688df11bc66043c59b120f144c0899b136e14bc6a4852f0936219c3eb8b81126a13ac55d8dab13490f161618d89078a1f24297853b0a7225dc4688905133236e44c98dbb13a21cb43a38cb112560c840658de91bdb2e043ee87971bd70d6c1724de98a7614bc24e849f11a2225c37f81d50586132419080cb05ce1e54567804701ee04626ddc3951b761b626f3c1d503b62e7a6f2c9d101521bfa6dcc52f0586356c658892a9ab7077c19080cb05ce1e5453d8c6c94eb032c53a8b80878b21943e7886705860f144bf8999093614bc3af84f90ad610ac55d89a3136236e430a86c90d8e17fc0b58277054e148c12c845d038216c21e2c867078a14bc4bb8d5b1326178c48288d1112e1e443eb82c30d421a8c27583191256032c17382e503aa076c1b28b81096e1cfc6dbc3e31709356e433879110e90f161e28abb1326356c4cb4a3f8bb22d6a39fc49d093e1bf21e2cabb10da1c5443287cf0f3a219c3c882c3071e0d6c18d8d1506a22d54172834f075e28fc099813703aa076c15982510f021df439f80d1093613e43af83c50e06235446e8d5b8bc636da660c2c3129624f44a0852f1982252458286d70c5a356c4a18db9128d356e297849b1ab533064a0852f071e0d6c36d886d0e2a34544908cb189d62aca1e0c00d1b1233041e0893912be) (ReplayFast.packedGroup 6 0x14a429a89531522335c49189ef0d8a06a413e83b10f56298436c862d1c2536be19389231b1a32c44a9853509322b0c6d78b309523383c66b89ef05021b1428e84eb1bfe1a8426e848b0bb22c9454884169c1f1b2c364862b13dd030e358895f11ea23044438939071e383c3468843109221044268a6d0f7e298438a86d90db62b0c23c85290a76254c6a78e2303ae077406182b3076a15845bc8e3b8352248a5bcc10109ca0f9c1fe842281871ca44e88e3516f212c41f483e1170a030c37f4e3987ce109271bc56d144d383e47b88891a9e1a444208a610db21b6c31685291c1e1b243638cc913de09dc13e8673092e11ec2fe895a9c0f15c42b786fe878314d47004363858600341e08363129626ec703893506420e3c6f34e35893a127c37f4e338af616b2718c7290e5a1c0c1ee8b849c53071c12c4e0792960c6c358894b09ee38a44db838f1962263c561886710ca21b43ce87151bf6381a717c5291c5b13ac44c4e298d622464472869110862b6c1c78e159c2a2e221b1c3c1001a0d8c35889b5129a19e418d835b058622c448f84ad181e269c51c86150af6332436389ef04ee0a044f384af87e616c21b1c363129a0c6c2574de786b6380a566c499132112be4a684af13720b0c56689911bce24dc065835b1c51379e4a684af13720cec3518de703be38ae2f189a69c531f6c5e14e27844616ea6f3c35b16aa1e4c3ca8a0114f6178c70d89a6959b0b0c1ad8cb1159a24da257c91d11d222bc16184f706461a44421884d14da2b6c3ce87151bea36e41ad8b8905ca0754062875b095e37ec3c4c13b06a11d6e3ad875d0e060f7438444af86461a444218adb0586247447488af0f12269c1ad82e5171207546dc8df51096314c42487bf07160e346b984af0926158a389c2d305aa20da257c1d3123e247447488b10a5211ac23a8cd713de18ac25784231bce1f421b1c71306c6389c6a789489c4f0c6c1b14e258436104c6f94e2395ae29b470d4e2187ce12d270fc091012a08b270dc3e7096219fc5134e1985220a641134d738d22210c5368d729c2b1a444208a610db614e429d86d910862b6c6fa879d14da075401482c30b92385424e84b1077e1f4270ac7050e061d74396813b052a0d5a704c729170a0fa425b4d738e521cb45c283dd0b921c0a3c4cadb15ae0b0c0ef87c91ae5172624f80c516f10f7624e83dd09610d8e38983631c1214d429482c3071e0d6c70187890c0617246f0887518f624cc4c6878d1356040452384e506a2104420981310c1e18945dc45c99c1e016402d85c91c291e26161838f06b613dc38983630f121b643168e090a7214ec2948e1916aa1e343cb8adb148e21343d68351069e0ec41d7813102960a5404982b1056a1a4445388e10ce61ca45c285130882387a70cc4f70e260d8c704853b0a7214d41c787890db2076c0e985290d921b1c664851d194e0b0c1c7835b1c06386c3cb884d0d2238644994e1b85860e3c1ad8e0309ee37d417280c51c3224cc47688b90d22210c3ce83510e560d3a70cc62d06b60e3c1618e191c361e3270fc47b092d38660ea835b071e0b0c27b8df505ca031470b879f06a20d3c09d82950e0d385e0ef87d70f7a2b2434888e1122a268c4c6810109ca0ff4257875f0962379e2b583d70b6112be0148de7095e12542114e0989ee1e246a44c958e66158a3c4c8670f2236e46fa82c310da1c54432879d071e0d6c6fd83af06a20d3c5aa82e5056632521b1c2c309ee23c445e8949071e0d6c1b186910db21b6c421853b0a722b6c3ce8df505ca0d441a780c50e551c4e3c4831b0e252f564778c4112052e1e5ea81268e271e243898e090586385c70c85290a6a1b5470f8b870f3e1ebc71086cb06b20d44098850c9c43383c30182c30a3a0d6c68a8c7b15a6225444088a109d62b9a70fc62d05861b243638359199214745aa83810f1a09f470dca4706a204c470d4e1d8b0217ea70dc673092e11ec2894e198f1238245c388671a9138266fe81df1a9214a470b8e0f1c11385e02c805b0ea638561c086ca9c1f3834707862b13de335a707ce0d19ae14747074e098d921b1c664851d07021b2413e86c70a3a1d4c1ac86d50a6a14a40ef862d1c2a2b6c3d68d151c113856364827d0d8e14743a9835903be18b416182e5019638267048e138bc619ba704c061130e37fc4964dfd9c120e5c6fe4e0989ee3822389c71318de219c5c3c791170d1c4e3898c6e9c2313ac4404e0b8af62292389c7891c1614e429d838f10ce1e446fa81df09ee3844436871506b60ec404987130c3e2352708c8670f2237d4432879d03b6075416184f70d920d641728351069e031409d875d145e21b438a83af05660942705c6d710da1c5470583971bf5383e4ee89a09c1b227430a88a49c1713dc3c486d71c13219c432879d10da1c54703c7911bea0b0c1c7835b075e2d541728351069e0acc15a81d5018a29526aec5e30d451e266ae8535127e1e2418c86a509d6381618e89208f1323cc4428d5d0a5214d449f8cd713de147428d82c30f1218b436a835b1bfe2484701c0cb1a2a2b8c1724dff89d6137c26e80ff01f605142898483079e10fc69589dd1bcb162412a85fa8f13221447984f711e222f46ae853b0a52335c4f7825f071e1e2436c4d5d917a220c47882c31aba0e3c1ad86db10ce21944368b290f3a))) (q (ReplayFast.packedGroup 6 0x220a575c6150d992a461ad835091070c8c6cf884315b61ac470a40058d6200146a482c31106252449e832518be032c4218adb1bd5220e29c853b0d620c8444188fd119225fc6d38c5e86cb0b0c1b28b8a91070c841c785c98586379a131c097012602442b4811d0e9e1fe2002c6b1000a252449e8d49117a220c47886b1058614ec29c838f0db2353c1ad85c90d22210c5368adb0f3a2e246fa834f036a098c14a8e30800b1ac40028d48945f09342fd40058d6214ec29c800511fa23244bf83231b510016358800d071e1b640028097012624542b48aeb1b3d00160028791145e0c6c6fa4a2f800a2b246cf8933136e1e4429a85290d620b0c1ad831b10ea2d5417289a303a6187c70b40058c5a14d429486b105861e7c00283651d1a0d3c1a889b71266263412681310202143428984e50d7e146c1e78483082e387421f40058f5e1e7c29c853b09ee1ac4161835b06360ebc1a7835105660ad400288e113a22b0409d8a9114e627ca002c4f70b9204ec3ae8a2f0e4600141284e8d86461a443bf8df484cb0da435c8265069d3a2e1cb839513a138be303884680e70e3c73d400d80e6003468e8e2f12c13a2636d8395072e1aec35b856301860da422589ea9d0f0d3c1a982cb02753a1619682910532011c1154e8185a60c4273ec90712a538be49c8e7d064e3a04491895d071e38bc741cded10c938be56186db1c5e254a740ce7d065224e273fc44f092d39f6649895d071e140c429885f14c21c5456186db12a614a471689231cf70d845d84e6f91ee005400c8017106539b64218ded9536140a6d8ce1b07ce18140eb8b9f096101ce00680731cda25346d889831bda25346d889830e2e2174629885915921e4445f89a70d2226e47378d7d174e24da737cdc11a8539b6039800d1a3a39bc18d8e6c9cdf25041c78e049917219c2038c8a9cdb01cc0068d1d071e381472b86911332381448288d11be239bc4958e611cd939be702871710a629845618cb1130938162978e6c8e0f110c2b140738e0e38144a6898300e637b619183211cde26e2039c7071c0a253427b800d1bda01cc73cc79710be1c5a51fc179015204ea039ce59137234746f8891d115e0b0c1b38b551b720b9445f81d5134e1c5c42c88530f7a291c1a8834f1cf228fc0394e79930639be6be89369bdb1c1c7028983129a13dc161800d06ce347472c89b90e2e216442987910f7a291c5aa82e5117e269c6be8937147e398c1618791129a2d540ea8db9123a22bc737872506aa1e041494a3f817a074c4c18ded16ae011c24a8a3f07ae10a251fc427080e28fc4d74ded898a0f5c6f64e778926100c2134e7582fe05d408d4e6f82f637fa149c29304a139ae3c8879e9ccb28241724e058e0e13dc0068d1d071e399449e8e6b063239bc36d886715921a344a48e051ce713b43524e71802e1ff2737c3190a6a24fc7378a97129139be1928e4b9c962482735ce6b1cdb397436d4e6b9be222f447882c306ce14ec29c871710b2214c3c88a4714c20b941a8834f0db202943954e659a3a0c6c7324e69814a0342733c0171071391672289329ccb37c473240738e4a01ca6f8c2c306ce37c2039cdff0f0201ca732c4f705860d9c38b885910a61e445238a6116aa36e41728351069e1b6436d81d5014a0a5429d8a5480e701cc1284df186f221644298791148e37c2731c379146633f2730c5390a760b0c1b3871710b2214c3c88a4714c20b941a8834f0db2397e05f872a9cbb39544324d6f9ade034272dc3231cb31a4472bc8431cab2a6c38b4e5390ba394662985649c9f06d413182509c9b134c26580ad01e9392e2948535120e24fa724c0a3094a133a723c4930acd39162948535120e2632527c4e709da24a2012c027004a293a721c9271c5a25d2720c101025538fe5aa8db903aa278271ec4a50152133a709c3ef098137fe1618db905ca1c240528db78eba04ea383c00d0e0e25346d8c31b0e2e216456487910fae247447488af05860d9c68e869116aa37d46dc82e51372075406280cb126e32c44c88499179e1d7c1df86fd1b6d1c1e0068d1d071e1c1a6bac2c310b2214c3c8875f148e0d441a781bd04a201440ed813b018a0ba264ac2c310b2214c3c88a4715220d42383c71710a6298436d85390a761b641b382c3148e0d3c14a835110b21e443eb84f70e1627cc38388f1117a1c8c4e8875d0276033417484b3036a38d2383c31b0e0d2af606682e88e0f1b6c29d86d9052a1e4427b8b551b722a440ea870695230b0c6fa82e5018a04ea4f9c49f13e51cc650387308f6315b460747ab8a8a2af21b1c54516621dca061c53919290036006836312c223dc4af80c3069a2542061c95f0d6224e4061895d071e2a444ab87ab064e248c6588953093235d456147ab8d621eac36d886b18a61ec44a98cb11b611ec635887ab0db6219c436871510d6314c3d84dbb8b0217523d8cb290932132c3eb880711ea23044438e1b03ba1ec4364835907620ebc2b18bcf0342069c159846907d227aa3d8c60f12b51eae35888f7111214a429a895319ae14744f78cb1124606a46dd87ab0f622a1a6ddc8f711120ec41ac8ad30d911ec63168dbb0d920d6413e83b10f62314c6ea85689b7718744ad4daf81920472548c6b111ee222470783591b5e2a4436d886d0e2a36ec1d84a9191ee22247078cc906b2) (q (ReplayFast.packedGroup 6 0xd946ff89d107163362026ca2d06ce0b0c17280bd129a247447488af098a1c5c1eb885910be1ef438a804d05660894212842908ea158424a83b1071a27441b28d9b0d4d36564a68e5b13720d9c16182e51b72365427689370352367e72987169b2b02f41b3894d123a23a445787171d02217442f84950926314c38a8df70aca013438f81a1056627421dcc005001a26ec37b83b89acb12647168990809b253448f8851076e370c49b819b009a04ba680c1a901a1293e38a8850877300144a689b91b3e210c56d83b910ea269a1dcc005137625344dc83b91b3e210c56d800d0c3e2e240e98a4f136a1c4e2bd8d010e25293e0e9861f149e33244da87138af616c42d6865d13960fca1dcc005129a26e419189bb001a0d6c6f089a70d22210c425884d15b62b3c38a8d650a520ee449b89070a520d6c161832315b60b9405e8b8903a6187c48f88b11a86145c284850d098e1b34228815d00d609dc4da891f116215ec4f6865d1b290ee61ad82c3129a26e419182e51712075447488af021a06a468a8851017e0d141c4838d044a046c0778de7099203dc18887450e260ee437f4de78a52350c2798de69acb00144a689b9064626ec348884315b612b447488af17de24dc7028e431b1226746b289909c8713a44a689b906460d6c16182e5017a1a444258c5311ce15940cd8101025135961ad832305862d44250884310821cd456d87cf100a2e241728e8d0996075472483c31ac9381649b832306b60b0c70284e9157a02f4172877f1b3d38161ad832305862b2c3fc84ad11d222bc4c88b511086210456d880517120b940ea8e491bee034439b86fd1be30ffc74b4d85817a131a660c4e909852af628b84c2949f2bac4da40058d620b0c52786b506ce001447888bd157a1c5c42c88530fae291c530838f1c0a0d441a786db158a1b640be82950a5227445608941026224f4286851308a6149c0a489f302752af60028a4f0d620e3c72e86db1c960c7473d82639caa1eb2002ca4f06ce001435882c319820e3c70282631b0a1c5c4298a4714c20d4436d8ac3158a1b640be85291579361613186b11c0a0c6c6c286db1aeb2b0c2948e42957b3a4c6f882c310a6291c1a7829506a221643c88e9500f21c8c4e887810eba35d424f8e350276075455e42638d620d9c1618e5d0db6098c73c8ea484c70c8413186b10586398c70288c91cc13a961908b769d2722e471688cc9be323b4716890084c723f406582629983293c1b386b1058612b4749852f0a760e3c752831b1be21c5c42c88530f22291c1728cc106a13a9638b83211d47217c38a8e7a9d2712b4358838f1c0a3a4c36d48458c5e101442287729d2f128c2654e95804e00a41744e818e2e310c2b14821904218226fec5d90d4d172618e85c899bf2ca41618499099638f4700875f078605e40de8d76949f293c00680050dee252a527c005001a293c37b8981071e0c6c2e489351bfa0c6c1c785c9126a1ac455d86db134a178c66f898f1cbf0cec4f84deb8932132a61fc10109d630fa6a5c33b0d4d35263588d48949f1ac416184ad149e37ac4cd852f071e0d6c18d86db10ce219443687910f3a1c545aa82e51b720d3c1a88e9b075e075409981371a9538563da87f486cb0c841b28db90e3d37ae00686f70009293e25684f7071e293c74986b10db62b0c294898f1c2a1ac436d853b158a1b6448c88e509ee0b0c190835b1d3633643d787ad0f221e741b282e51cbe0d3a527c38f000a3a5427b84ad0d623a4c28b86db158614a452785090a1a130c2608b8b01c603641e5833b1bd605140108191031e3a0274ac51709ee12b43588e9319b21b6c09885290a1937f629485351bf9385648389349bfb38b44c74da59c2a1422002c00d000a1ad437c40778c1a16aa002c005160a252418d807698ef16c4441c84f0bfd01de03b8005160a25fc4db894910ca1f3c43387d70d620b0c6d288831332126c3e884f90ad610ac55d89b1134618542ff884f18ee16c26d2c00500ee2c144a4897f0d6237f23bcc2d50d1101de0028e951d2e25244cc8e9d06361ac448a88e1095a21b438a88650f3a219c3c882c31b720e3c1ad8dfb1b4a0d441a78b5505ca01dc099813703aa1de2750c3fd185d3a7e2eb85791b293a7643687151d370e3c74cc35b1a293a5e58280049d2b001458284ad09ee2524749c6b1063636126f5c51709d2130c06c80e309822cac4838549020213841e48deb00893a4616985890d113a3e1698a0e9d1b04cc27d40058d6200146a44e1d808e109270bc193017538560c985109bd7349c16985110d12162462a4da7843a17525c5c15b016603a2002c0050d6214a42978b8b136e266428b850d02620e3c7228cd985860d6c68a83510f3a1eb25c5c52f000a12b43588cd917160c9434888430f3a14bc29480050d620b0c6d389410a2e1434098838f1521369e5c583250d22210c29c853b0a5e001425686b1071e37ac46889051b4d37ae3ce85290d620b0c28b850d02622a426f3c51716561304261850d0a1202f40ad80b3028a0f2c22882e5011201ec1ac843f13ba1b325c5c0050a6a14a47258b8b11da241c4804da9920e24aa5c5c5350a522e2c45c890711992e2e1918d9f0a7214ec25686b11b4d1cae16182e506a20d3c062817d0e55001635880051a92220e29788d1120a25044bb8999071e) (ReplayFast.packedGroup 6 0x4c778883b0b8a224443e86870dee018c35145c58c9617144588895001e00440098ef1107621f459585170fe21abc2508b99103a2df43f08b290f9e219c27c842b0d0e004c008800f0dae18b441a8ef78c1e17e2325c8950b8a22c4007801100263bc441d887d16560b043438ef70a2e32bc3f8869f0d5e12845ba889d1e061f843e8856d114220d478084150c960bfc2e74f0396fa132c45083fd1e013bde37b889109320c64160868700260044007833b10563bdc34f8b75113a0b344198a750672077c3fe4efd859a222277bc89110fa1a1c350806380c62274706cbf715bb177445040638026018c018858d1c1a12ba2e2cb2b001e00440098ef110763bdc378805f00c63bf4374848d15ba19540468551032e148c65784151e021a8c2e283149e031a1c17f869f0ba12b76007801100263bc441d86f11dfa1ba4316889516563bdc43e805f00c620747808551032e1fc429184a1195e2df43f28a07080e3c0c56e83149e07101c343869f16ea22742b68a449e03004c00780111de220ec77b86f11dfa1ba4246808d0ca2229277ec00f0022004c778883b1dee066477e8eff8736023277ec6e50d0e004469888a49df70c1c2ea4ef78fc626fe31c88a490fb004c008800f0a5214d429588b10fe21f8c37886eb055a21f4030805f00c60e7404689bf090e144a778cb2b112a017c03186b50a4a3bdc294853511621bd47784ef79656017c03186b50a4e32bc009800f002213b44158ef91dee1ab43f94ef990ba314c5d34ef78026004400782cd166a20ca77ac5bb1de703cc6eb4ef18026018c50b8b3b0dd6191c322843f011a337e0c88512965722540098011001e2cac448849919be20ec44688910a0621643eb84b11dda3bbe1f3889c9ddb1a1c01980310bc616ba3d8c0130022003c2ee85e9103a1ec43fe4eeb87d20f844f04ee9802600440078ee78a061fca771c73510a5337e44a8ee3116214d45958891058221cc00980110046003c1668833111a1ac41ad838f1586172443388650f3a0d3c66f83509dcb12142884ee380c2017c37886cb059a0e02770c4e7195d3b7e0c586ea831b06340d64edd835a049a76dc60706e61af230cc6190c2e01aa76cc0e505e93b5e1ac82f89dab1344407c80f0b753b4e204840b13a53b461be837f00d528a636486c706fa0dfc51447018d921b1c2d6816b0e013b3e0fa85ac9d9b0dc418d81df1d97201c3c88ec98b2a3b1e34082e293bf07644ef4c8f83fe323a237c58108dd3b161bb86070d713b0e2b882c50fa13b0619a830e9d7700f475d4ebf9402216c35b4ebd89ce137275dc71f1d6d29ce1b382e514e612ca75cc5830b0a20d275bc4751d6b060c4e843ff89460ffc2684eb3842a0ce41234eb186f219f467e4eaf817e0b1c1724ead86e20c743c8880705d60b8c06380bf0d020b142ca85970c0a181c1ed89e0956f130c262816b156d34be3438d2e9d57005c00c80408a8315043b94ea986463782753c6370b9d3a962708b2589122c925ddc3f117753a5604b8091085136161eb8d849c9f126c27d4c5f9c9e0d3a3bfc0cb18be1dfc17248218e4a2082749c8530f6a13e2742c7171cfb1e8c42f4e63826e04cc0684e61896a397653d876096ef0c745bb4e5b87920fd2729cc1116523812725ca730969390e01b803b11aa077c1144aa78c522a9a70fce1f03be24225bcc3e30845089601e803909a1013643a8992801b01344b08939044a003471185290a6a254c281885f0e2a370c5bc4e23871e1ac474186da9c0b101c6ffc5b70cfe132a6f3c5dd0d4d370e19380729b370dac35d4d958ff2333c6e88b84801b089435a86f9001935964178632844b0134006895f0dee08925bcce2d12450e9e19381a907690896026895f12c21ac447a88c1110e24e44ae83a712a21a3442188491082212c42687bf14c2314c38a8d4f071e353456286d9158614a4297853b0c5a254c4aa8d651246040411284e512b20ff44ad860f16f2255c1f38cc51c46088c2124b798af61a242fc82d305aa10ec41942258c5a14a4444810109ca0ff42088d9512ae0f9c7118b79084a158411283b49b2b15e42eb86890b9e0b4c16a80429acb0e3c0d48bb3076a0d7c1ae82b313a21c7c24a85688eb715d410085b8874f01344ae8d4f009a257449c83a70d1a213438a884b159e21045308849155a2584358838f1a9a2b1436c8ac30a5214bc29d895312aa145c284875b124613a466cc4c1192b0f2c45fc45107e91d6e25688f51182011c0d48bb31d0a047408d835f13a2028c39c80d2874f01344ae8d4f009a257449c8691108229841d3892312c21ac41c78d4d158614a473e43a78d22213438a83a712c10efe5c584c6874f1ac46a68bb30a5e0d644aa8517074d0ee62978d4c874f187c366404d800a25341dc831b129a01344d383659cf222fa026ce79129a396c4dc804d13061c5c42c82c306ce253475289371a3a0d942948d650fae0b0c17280c51bea247447488af09621d7c1df83e31c7d0d96457894d145a075438b88590fae37d448e8db911d20d9c16182e5018a1d6c42f87151a3a3a046cf81a106ca0ebc1c584931c610d9642987b510b21f5c15983a71c623254233849b09f101366ca894d1cb626e41b382c3095a347448e88e9115e178c02684ed16ae24dc29585370a6633f40d48365092a1c5c621856886cb))))) (q (q (q (ReplayFast.packedGroup 6 0x20ec38b888c8243382c44e8011001e004c691883305be018c017802d07fe22840c484e9112a2d4442088050242049c07788710fe23c4441d83711e9e33743fe81df151a2a827a7cb51109a1c544218adb1c16227416f802d00260044007803107120c341d782b104821ff443a87f290e3128429584ce8243018c02f8121035a062c188418980be00bc016818887ff017c017802d0312382c44e868d108220144248a0710862b6c2b68011001e004c691883305be21ec439802f005a008c2748895080e33142db81ff053221c409380ef07fe334c268852b0a6e14cc25287f10e5a3c44381883b06e23cea438c05f024206b40c5831485bf004c008800f06320b7c41e88711072348c18f883290e30c640098011001e348c41988711dbb017c017802d09da062216fc319002600440078d23106621c476e88b105be1f847a788a91eaa3d4a720c4eb1c813d56008800f00260c64691883300be00bc016831b110a3d547ac4f538632018c18880ef02020f0444a4edd8022003c00983191e9e22a4691883306360c7444288811ea620747ab805f005e00b41ce8f59061a3b727acc02d006217a41234f579c1622742b6806306220c3c077810103fe225424c84071da93d561868127031606b216fc011001e004c18c8d2310660b7c18d87fc85bf3d3c16f88a89a47018c69142df9c162274009800f00223d4c40e856d14da2b5c18c806307ce289c691883305be12da7a9c02d00623ace2f08eb29e9f0c64031802f00623d3a780c02f005a0e241868f0107653d4624c84d09e9f0c7c7a6c2f711113d2e54d86ba9e9314247a3c48d0bf13d16327854f0ddd05d60ba81770db53d0e18684e49e831bbc32e86ea9e7f0aa410f4f3d95361eb2708c21f062d382e7058e1111490a3614b828c9e7706ec0d982e2851b0a341d74f398bae2d6a79bc8891daf018c01780311dad384601980311c213cd629486f50dd53cce35586ba9e63126c2594dc586da3712797c36d05c6099e13383ae9e5b13a42624f2b8bbe173a794c83b1e4f1aac59a4f2588ea16da791ca9b166937be1b78dee958f1a4456383b09e43151420184ca9e3f17843534f1d86e2032c17287950f2229ec42c84b30cf62cd278dc5331c8d1f6e06587db17053c6671a89d09e2f181435b4f15814a04e2789cbdd09a13c46019802f0a2e131a3d2c7090f493c3e770883c94e7126c5394f0d882e1392539c0cb14e53c2e2ff88349e130e24783c5290ddd37ee1c68dfa9e0b1ac41cb8cfe8eff0c943bf4eff876a054c1d74efd88922f3a776ceed076205445e14eed82aa2f0a76fc1d91c692e1e0f0836d05c5018e007801100261fcc007801100262e1c448806311620b34419835b1e092e1e03188b1170e3bf24dfc38f0fe5018e4df800f0022004c379883b00c620e41668833111a396618f8e5896571a4454e8b34937f2cac4df8edf1dfe22c276fc687006600c47768b2b1dbe210c56d80130022003c031883906320b041668833111a2e1c1ad8875112222143bf833711013b7e59583191dbd26fe59583191dbe004c008800f137e22c4316884114c21fcc637c6b118dd3bfe17e86e89dbf004c008800f00c61a4441c4b2b8022004c00782cd10663b7c41e8b2b11622e1e0098011001e2e1c3f94ef18d522cd25c3c6b100260044007806310720c7c1ad838f0d22210c4208a9b14c21aec36d8ef110752cae595839d1dfe0b34017800f0026004403188391066017c01686450dce14a42a9854f031a22543f884a116a22fbc4208b8711013bb644e85b10c1a229276fc0130022003c16688331dbe0d641b88eed10752efe0ef8bbf0d1d3b7e008800f00260b34419806310720c7c1608edf0efe20aa76fc011001e004c16688331e0a22c40318839063e017c017802d1e0e3c240108f0b024e063476f81ac9e17136407f808d0dcd3c260098011001e018c41c805f005e00b43488841109a201438a8f09024e03bc700852906121baa784c19b07620e240c686ea9e0f004c008800f00c620e4017802d025603bc72088950d220c2442086eb100a14a47004f05911a1ac41c780130022003c0318839063e0b0443d887300461a444218841109a29b456d879d14c21c5417282e31bea0d3c1a886d90db62b141d780c5036a099c14a817d1c613c0e0778f018336049a778c033005e004c008800f098e145c29787f09c2318342d84b7583520ec43d78ac914210236323864501192cae4df86e880c7018c77e47658e7e1d940f1464b8ade15c437e4063801e0044009864b10761bdc00780110026018c77088910d0e38445ba86a10d462274275831910560f9c0658b2b1de20ce44424ef18582392e0ef83e7144e0b9c33f8e4a9c23018c7708891001e0044009864b10760b0470885c506b23bb6364860f114938460318319063a38443524b2b901629ec25b47b186861a92325c37100c63b844488eed113a2cac32582c10f613ba61b886bc96572cac18c8063063a2204720c02f005a3902595c64b00c6004c008800f09d620ac190887d8bd22212325c06300260044007864b06321a9c2758871863a20aa325c64b0f222164774464b8d0e2dd444e80631dc2224416080130022003c32580cb110213ac35383430ffa0dc4438464b85820dc417245c58bc61ec444e4189825e04ac0c481ac80c7192c44a800f0022) (q (ReplayFast.packedGroup 6 0x137a017c011001e004c0168023067220e43468f1107fe20ea011c033112a004c008800f0ffa382c44e8023005e20e4346884310922b5c3df83b9011a20aa017c0230026004400787fd005a0b7c19a833b1066017c415402380662254705889d0026004400787fd005a20f40178335067620cc41581df0352101c011883b1e221fc4250852b17ce132a011c013001e0044016833b10560cd44198e0b113a21ec43980231e6a3ab4458803190b23bc2017c00f0026004441e8033112a1ff401682df1c16227443d802310721a3442188411096213456b8a9b15b62014629871507ba1fc4788883b005e0434199883303be30741b886050c0e0bac54682e306f20b1c6b7402f8026004400788390ffa00b416f806310f621cc017803110560d140d4856905f22fbc281846b06b214d429b885107620acc588839887bb12842958b7c8773382c44e80130022003c3fe856d005a0ccc41981df144d055e15a81dd044d023620383e71c39017e0d480cb00be1d345ac406182023c3202fce0b113a077c56b8adb183a294417582e704e20dbc1ee40338026004400787fd005a0b7c446806111120cd4199883910561a34426871500be00cc458405f80be2eca019c2df111a017c0098011001e00b43fe803300c2222419a8839066620ac346884d0e2a16d42a581a907620e24708808d0ddd018644682df1c16227443a8adb10861a5c45482c30ada017c7708c0f112100ce446803300bf0d6c79b40338026004400787fd0fe222341dc8e0b113a15b401682df1a0e222419a8333006620e4415826b0d1a293c42640338026004400787fd0fe2055c01682df066a0ccc41c882b0d1a213438a80331122126c63f4033911a018c030805f006600bc0188c7a82af22341dc8e0b113a15b401682df0026004400785911a0e222419a8157107208043468849155a107a683c6b31c1622740098011001e21d41618de10f1a1cd4454849b1e1d055e4468e0b113a15b401682df00c6018402f8033005e004c008800f00620cd4199883910561a34420884d0e2a055c41e8c7b898e0be41c386c317de06a45d985290762392c45843b99c1622742b6802d05be004c008800f18f6222419a88390d1a210c56b8a25108e164c0eb8ed71a0e0ee44584d079c1622740098011001e00b419a88390d1a213438a8841066620ac359856d05be018c019802f0062341c41d82f902ae20f426386c317de06a429483b11c970e2437541578d66382c44e887b10e6008c24d83e907c21cd416587030e4204cc0d180c902ad0ee6705889d00260044007802d05be31ec444833510721acc1dc4c7b86b60b0c63d4e4186ea1aea1eece0b113a21ec011844d07c20f745c24e1180c6004404381091c213836084831695bb1b3c00645458a8a1dca442c4a115b922060ef8e4b0d02289a20fccc5083e08a243ec491056219c22e2c3db0ade165a1eec87300460b1c16286fc805b018c0178031005a3d32090c2b1075d00b61ee80130022003c2e288390242224416f8e0b113a00b401883e70d2e210c4268ad714da1c5443e8885048e0854125881d056215b45138b1f01960b844408f011ead2cfe0778b3e9a4707fc1234add8a7a133a1eec063005e00c47a682df0026004400785c510721a5c42487bf108629b456b8e0b113a04844488873004621f444285df103a0f9c2b68593144e09bc0ec8b1f018a032c0668add08960f7421486fd0e32012256ec87b10e6008c38f8b850e361bf40248401084921f6705889d03be386a2e2c011001e004c69188331c162274090889105be21f44588add1102390444a83e70b8a20ec5e787d710b23d522e2c8910022003c0098d2310661bc4351888d05860d6c2e248a193ee228256ec87d1162004400780131a4620cc090889105be018c08680cb03522b7418880ef022e1d345368c4310761bc435286eb09b213c256ec3890b92223243ec011001e004c69188330242224456e86a31c1a20ac705889d0352032c73b8b5910f939de065874d14da31b2706cadd0d46382c44e81211122390444a85351c192b760098011001e2b7437b883a95bb004400780131a4620cc090889105be3bc442c885d0fae2ca46298add004239044158c439e3a1a0c5c04add805e00b429a8b830782159478188808243004c008800f1a4620cc0908ee11dba22544158f5b11622b740d485350dee20ec2b28c431de12b76009800f00223b744158d2310661a8c77088950a6a06a416f8e0b113a21ec43980130022008c00785e90bba1ff440e81df008e15943fc874f06961ef456e811b04522e8c73b80ad1de53d6e009800f0022048476e882b1dc22254691883303523cd441d86f11e221a8c3f884a10a562b747acc7f90ac92b765948b7d15b93cd60098011001e0dc479a8f558e2e1fca79ac1a910ba217c62987151a2a15941c48f349e9f0e4c4f541898d5e14f436d41218026003c0088839024220ac0c48011001e004c691883300c632bc18841898026003c00881211056348c4198189195f0e2416f80130022003c34b884d0e2a3a643f94189801e004c0088d2302420624010882b03523d3c4258c5307fe20ec7888caf0fe213642b2852f11623d4e37986ea9e9f0b7c34b43ff80260044007884315363b9a0c4c0ef0022003c009883305be1a4442188411536201443887f11e22) (ReplayFast.packedGroup 6 0x16047864a8d951a1aea57bc10709c927a626084c701b213ca3adcb030bdb383c5cb87530d0e15ac02e858d1952243c2f684e71c4a240c48984070b12161c3f680b113d21d6c34f85e91a7127a603f807d00f617b402e8753172e163471289130b12161c3f680df1cde02cc654890f09ce240c20385f11cee14444018ae9100a017a3adc09f013a19c433b862d0c721bdc2db891f123617d65038869175917b647f89130bda2e5c34c8ca9121e15ac04f809d0bea2bdc33945f58bda17a44798b970d320f9c654890f0ea615ac459808f10f218b431c86590bea247c363891b0d5238644f486070c0a1b5c5fb875b10ce240c3eb84eb096e36c406488ee9cf3126460645ed9952243c2b585ed1206244c24c84071cf218b431c8a450a6a247a73cc09f013a19c43018a888bdb32a44878b970ad6027c04e84eb11de244c2f6867115ef180c3078e19123517b63a9809f013a18b431c85ed0bea247c33b89e90dee246c35481a915ed394e72988669cef243c2c4805b05ae16340fe8603183a23cc2f48b8c9c4b38442634b9780ba1d4c5cb88ff09820f3460183f497f73cf41d84b97972e1d4c03f8c0312161bd448f8e251952243c5fb8903122616242c387ed082e2fea712c07d00f601fc02e85290a6a240c26e84df0a5e27a41e88ae9087e14342c480b50fd9302663788fa97f7041c2704b979806242c712891f0d421a943a9856b013e027402e8ae70bd2243c4798e11098223fc1f38c091236386430186070c0a19cc316875b0b2e077c5fd475b8bd223cc401880b14c228ac53d8bad0eb616dc25b8bd508022e5a604c7531811389635087530ad6017457385e3121e242c70884c111fe0f9c712891b0d8e202430186591206164c3738499100614a4725c80516f938962b58e1918b7027c04e8c5a9c330f9c54485930cf63afa708c3cd07e9383e489857b121522a61e688a8981330243634d81894236040c44e0b81360264199812c965f0f5c59786b69bff12645be4df381ca130a6f0c5970d020b9a6eec1df16e221d245fc9cb117d34e61898f3f062134ae17b82f302ce34aa699c2cf0afe0bdc17985ad0b5e059c22f8d2b850a01aa683ca2b100a341c26584d30c5e19fc25184a51de9341e51588051bfd3416230816b00d5340e2538ddc99db1afc1bf86ca99af201c3c88ec70b2d2e963028ba482a737442b185650926054c4f54ccb8db22b140ba829113a1166e01580290b35330e772850c965b03346fb8b2d178532be4778017003200544154c7b832a042a016c1e1005928a61dd8e96801f003c5144c49801e3b425bac00f1d552a9e0078aa68c33003c30c4b6f801e340a380c00f0e012ade0078ab6963f003c66b4b11801e383a569c00f1c4929e60078df2949f003c69c4347801e0d1a041c00f010529260078d32916f003c45b4081801e0202020c00f0081021600780848087003c0214a21801e34aa022c00f0089232e00788ca93df003c66549ed801e29224efc00f1a0927760078cc29163003c5b748a5801e2b4a444c00f13dd21ee0078a2080d7003c0354873801e27b235fc00f13b912ee28884bb0a25052e35f88a50d96052c37b88388297003c35f88a50d96052c43d88a9098e010c02286871112174440e88010c0600fc346884315ae28940e9887301ce20cc60e87fd0cca0912439c00f02961fb443948a5801e1afc0a5887b1152131c3f6816710e5222635f88a50d9621ec0a587ed111122a622f83f4911318946248888914b19840a5487b90f6052a444c3f5098d1afe007814b0fda1afc362852111110bb600782ec9143114421e489584ee0962176c4e71a55052e007808100820114042814b0d8e1b345d786f706b220dc41c89bf05da22542af8b53105622761958b74912b1434448c15d02890bb641b89bf0fe21abc29786db10ce2b245a882cd1065052e00787ed010201040228083010a00d43f587a91996145c12f87f1112a2dbc5db88910dee20dc2ae880110721abc29784e505da008441984a116a2210c420884b0f9e298462984fb09f21b6c06185630aca05ec2218391029627aa44ac00f010a147c28b843d0fda332c34382771e15224600782cd1066145c3f887ed05821a1c0408043008201140428b6f176e1bdc41b855d10721abc29784e5063e008434884a1108621043e88a610ada1b5c40e862d0ba90bb600786870c3e0bb466585170a3e14841be81f7087a28845b786691a3e097414342ed801e1b3476882ed07e2131a446c27504b12226681883488d711ac75a488185ea0be419f81fa90f7185441a487393ba20d2428c3e907c2277a423c5170d9a33b426342278ada07740eb8851044d075e512884703ad089e6eb89d1044e09ac38f4851840638642dc41dd83ba075e0eb89e08e230b0c3f9441f83b20b1417343ff8e2212d21dcc0cb00210dde73c8a2c80c71924374402f8de61ba2016cec506ee2a32007c8a500c6003c4504023831e042a009c5df161100461f38a791101003e0078013002200b4011833110660ce441c8337105600bc448868d1086032c58f8e0b1ddd0b7e1b681e105d5017e250852b099500be0078013002200bc3f8802d00460cdc415833910721a344218a9b066220cc02f8bef0a5214bc4588f531e51017e0098011001e00b4011833910720cc44198337195e20aa019c1090a9a))) (q (ReplayFast.packedGroup 6 0x1a8a34ac09f011e2804424868d122e20342c686950d962fe41ac879700fa01ec03f8e6f121e077c43c88f2921f17b45fa82e290f332cc04fc08f14022124046891f0d1a1bd448b408f813e243c2b6808d123e17b403e805b184a023c43c86f5122e1a345e088430c062a6c48986390bf62e7461188f6973b0cac48d8a8d86e22a3243cc08d123e316c2ca408f811a247c612891b122606a42f6807d00f601fc0478689059a39bc18e83710c723ba442e885f18a61c541d883891e0e1592047c08d123e244c31c85ed00fa016c03f805d0c0617ec2fc808f11ee320c2f68b9c811f023448f8c251236316c37a89170d1a213438a884315b62a6c19586050c0e06a4047887903be0dc47588c32986f0ec41db828f056d30ce1d883b70e3e0a3c3c282b6984b0234619891e97fb006c5fe4bf98bda0c745fc4c239a4209625fec1bf13b92f4e16689f694b31f3c27c409f813e023448f8c23122e0cac34b884315361bcc61b409f811a247c61189170c7e027c04e86750bbe23cc1968a59013a027c046891f0c7e19d42ef88f30ce6180c5e9859503be23dc1668bfc97a7027404f808d123e18fc33986031846245c33c86931226210c5e98a9b1236313435c4c238dea308a604c571036616525eac07d00f601fc1668e6f10ea23ea5e4c0bd06b20bd25c6c6311a2e0a5c6184b0b99221a3247fc1d3178122ce1668d1a8fff0b34755475b982231aa387ccf7096102363ad808d17aa1d4c4818c411d550236604875b0c5a17b404f809d0e1e23bc58588f319e623fc046890f0bba30942e6867112360ff430187fe811b14d4459808f10f20232585c75b181218b404f809d01322f2419c890f0ada101c2f48b8d0ce209240e9860303fe2c2c2ca4cf38eb61c3c47781a90a6a132460487530c5a1b3c459808f10f223cc76b8327008e33cc48784071a0e1d2c3dc811d1b0a1092679c7530bda027c04e807d00f601fc2ee86750b9a10541e4801d021613041cf869d06211c3e367875b0e1e243c5e48edc84131da41044b9b89da379a3ffc5350932132c67989e48e1f1d6c19d853518121ffc48d870f17ee23fa387c09b013201f403d807f09da1c3c353812f025a39bc2f480bd01de0dc420388f309a60c6c0ef87e115b60baa3adc75b120614d448b8ec7121e302431786310d1a212c6298841100a22cc0478565035206843968747080e39325c7c3e918fd1d6e48b8ec7121e1a344258c5310862b5c2b6875b11de06a477785931b56245c763890f0d1a213438a875b11de0cac0d4884315ae3bbc5128b8f10962b3c60486310c5e22cc04788791c1614ec36a80790e520ed41d8878b170a0adc0aa8b9a9c17245c763890f0d1a213438a875b11de0cac0d4884315ae3bbc5128b8f1082298460486310c5e22cc04788791de6382c5c24ef3922e1a344258c531bed3bbe48b8ec7121e1a344258c530eb623bc0d4832b109a1c544208a61181218c4317862d0d9e22cc04f809d011e180c6d886730df21ad4135860b1036382e777872884d709ac13883b69b63112c2b4475b9d8e243c48b81011b621d6c7054db18202245c763890f0d1a212c629884315ae3024318862f0ada023c43c84e911fe17c45bf8ef304de1b546d88df71ba21c7a705c68d10862b6c56b856d01360264047807d00f621e403f8129025a382c05e83371cde0b7c47981df177e2944175844d06de0dc46f1426984d20ada779c3e70d1a210c53684b707ce1a344208a6110862b5c459809b0132023c03e807b10f201fc05e812706660cdc73788f303be03143f685c50cf215c436d8ac50e0614ec3964e478a72391a777cf0511f53b1e604862d0d9e3b1c2ef8edc9d8f3b1c4894c41988201f403d805900fe0b5416688fb1cde03a41c785c917fe23fa618c56d0b7130266188c0898870c746214ee18a5e1b5a604cee1121e302448185351ca61b72604ceef122e3b84487856d09922f54604886710da304438a85b903fe1b3c03e807b11f60e7c74d88f71d830b347604ee19dc223cc5e489171ddf1a344208a6118113b960df81fa9dc308843678edd9d563b5e166800d11f51ffe37b87fe9da30f3c20b4ec7813e027433a86710c1e1be2651c5ed19453afe2f683ef19453ad6250853d16f93aae2f686889d2f1b6c0bf84ce87c70f8c2584e77893231fa712c42b0c0617e2603cc071215308e04f809d0c7e308a707c5d90d45023604684071a0e1ee23d5c80514c21eaa6d8c8b3011e0e441c989d0965f219c43287d715362cbc2584d3b962e3cc2655c1d304512e7621d8b9c990f1ab41b086b898070dcc1d74b03859a0be2542c43b0a1127162ed89c48eb72a141958c868bdb17b465545f187ce1fb22f6c5ed122e1a34581884b18a637dc601890b0bda245c2f888ff0d1a212c629884315ae2c0c3ad856b011e21e45138b7f1ba209bc6f14ca985ee02c44ee4bf3833e1592581c529160616d45f94b9787a2105a581cc03121617b448b85f111fe204c4814a0b84d60eba423c331048117c6601805d1c2217c211bc317046e0c423f6c68d1416165a2f8c5f10eb6246c6018695098e130448985890b0e1fb406c85ed00fe02c42798b0317a634ea2f8c75b1236300c34a84c7122616242c387ed01b223bc2f6891700fe01f403d80df1cde0c94346884315b602cc28885f1108e0b0c47d4b038b0e) (q (ReplayFast.packedGroup 6 0x2292444c0591111287602c8a1c90f7016443d404b80b2012a50cc059143101ae02c806a90e7016443946bf80b21afa7c3c1e1144a09c41714f85933606244dd4f8380b2242c00a8019002e01142e94f818c1e17f27bfc0590a321454035416581ca05942614f6d866603947b64f7d850207f27bdc3371b913de618e8eae9eef15f42bf88389eeb0a0c17c4e6780b200647334cad80b2153c2a88cac9ee301647b885550aa600527b9c6ff0e3e0b146264f7180b215542a980171a7a20e27b7c05903ea3b3c2d7845f1a553db676c82f71ed70a047b4c16b070d3d9e142828305f53d960398f3d190d3d8e02c86bf0bf539c602c80191ce1320e02c83130ba2320c2e74f618a26295c2848f5b82be371270bc4050926109a609cc13186123fe28a85108fe31fc44dd86ab13391fc635486af133508c669087f119da3cd46a38973194601643f88ced1c2e1afc79a8d4712e618544b481690c3a1b14301867904621ba437381991e6e1214697888105f223fc4b7423180b21fc46768e170d7e3cd46a3897302d21b1432786491e6e0e743758197059a0c5c17c82f50462087a70bc0590fe233b479a86c906fa31242298d4712e63d6c6908f5f0d0e161c37586e90fe6123432880151c2e065c17783109ebf17fc2fc82a704b13d6e02c87f10d9233b479a8d4712e60df462484531eaa0ab4327839d1e6f016400b801500321fca3f8c05919da3cd416b8d890d663cdc1be8c490d8a27bc22989771eb626643f88f5e9eab17e47aa85fc9ebf362437486b31b1219ec328864f15d21a344218841109629b44028c5309661bac0b7867b0a5215545f78df7130a133c7aece4901ea033c39c87449eb701646768f351b121acc79b837d0d8a312422987f10dd61ba4246865115d2065c55847f180b21fc42ff85f9054e3d34327839d002d1fc602c85890b0e1fc47a685fd055a193c1ce80149eaf016431c8a490bfa1ba47aac5891e9b0a9412c4f3780b21acc6768f3516de1b240b48a391326180c33c82cd05f20bd40e983351782266279ac0590a3614746248b6e99db016467686c69e5305a417a4e178d0e065c70b4f2389060f3c21e4f1d8bc2173a788c107062d34d60f48d349e1f1054785c01d02153c0e24d87fa9b8b063c6e24f018ada2dfa77ac1991ddd3bce2eb85ce9ddf06442864ee9873a0e6c7374edd8562092276bc6450dcd3b4e15c86729da304140404ec988f639fa763c00d129d3afe13982be9d731c3c3fb4eb7843a173a758cc8716823522755ca610f6a1b6c36b84f9053611cc5b94e8d88761052726c453087d38a64b481df12753866289850902be0512705c0650a4d375e35b86ad1dd2253a6e2c0b5028936ee02c801516e936ae15286009b3715b42c94d8592b2310c49749e3893a07644f14d3182be11742934d1783522d345c04cf784220c3a5d5c0cb063a2eaa679c6391365328e1cd8ca299ab154c32786e6994719443744c9f80b2005c00c8015107532462e489349907065450c42ab8556242e02c890a990301642aa8d3d002e00540218041062d107633f841c98d7088456e400585ae001246bc2d511ad2aee3588aba83bb00a40ee48518052214262dc03d1da5099635682648e27183438940058d9e001262bc03b1bad29ce1618a72977f0c8c5df4c4f863a3c72626c31b1b892eee3568d9a8c4318845dd4c418d663a32619c48d1a61026e356809a88d7025c23545418d5e1502612c03d1d6d08662c28218984719246dd4c078afa3352602c2a31c5122a62418ed0912b168c454488d839a22520e0c1c111192cfe2c08eb895df016400b801500322072011c0b5004529e602c80150032005c465491f81b202ea489c05915dd242e00b8a788fff26044dd83c1131d17b656d8b5480fb006c0f789dc80bb1d3c1a5811b167e08a202dcb051759016602c801f1945016648f89130ffe17b403e805b00ba01641f983cb190101663ff80591d7e242a5c8c1a117212fe60ba815297eb02fc1734bdb98aa1422546c31f151908b6023832704591ffe3ff8059121617b448f85aa9497134c47bca3515851ffe52587ff11ed2f56166810106660c4a525c91f00b2242c2f282d700b2242c2f685b1180a3aaa48fc059180d246e16689dd1952006c69c4917989e2792481cf230fc123ee2f3809891e7210c54d89d491df14e43b947a581ca1d4e19e82f689770cc4179409d81ca13ca04dc3670d710266276808f86861a9a046c5e30d4d01fe2b68e1880b30164755407b879e34ba02cc4bb0ea6023c477858d013a026403e807b00b6016403f833b059a0b4c16a8e6f11f60e040fe809b061609044798bd50f22216404686cb0e2e246a046c4bb011a1bd448f409b8976023c477809b01320164096812709da03b225dc7a5122e1a344208805011e23bc2f6809b013201f403d807f17b6049c07781011226240c4388ae90d12292c64f843b09752f6e48b807f00fa01ec3ff8e6f063e1a344218adb0bda02f434482c117b51e9648b868d10862b6c47d808f11de01f403d807f06660cdc737887511e50dee3d2837a973b03942634b2b863e2caa387ca6d15ae1c3a487c20d061d1a565ee8870813f2b5c56d8ec8811f1a5448d807d00f601fc04787ff06e239ba047c09f0d2a246c487808f1402216c62b86b8921f023462d891e8d2b1ffc34a4879866a) (ReplayFast.packedGroup 6 0x21fa81dd03b070a167c661838920d60fbc7fe813120aa418c371854f1ff21a2482982c101720514041883b007e01043f9815906c2318417e83511dd2049c3ce8caf0f5a3452835c3850b4e167c832854f18aa1a2428880b91a4e019c7ef84aea0d3167c630503b8112315481d4a9185862a4281cd03912b5419e0068972a0cb0e142cf8cc320c71a24286850901722ffe62a83cb01090e161c28ef507122ffc3668ffd0d8e0d6482a815d157a05146e286990172325428485290dc6415c1cf808b0552157c2748313063226d436d886710da2b2438a8697176224ca714ce29129d40962a48019002a2882206c107081a01125ffc3851dea40941cf82ad053e418c04589d90abe19cc37c8bff20aa3ff2823d0471a91418e0458bdaa0c30f2420a504d93b219cc34c86f8a04b330c7fe8191119e153c1cd9060a01b0cf417a49d988ae125a467cc950a110e16661904d07090fe682b900c870b0e1481d839f070a27641fc902520c10fe600c8015119e0fe282dd05320b5418600c905f802a20d282ec8910d99416e294900d8712403282cc15d1b89415e4da86b112d941560599036a09b021c1c2904d0a21414e69689b2a0a3216c643504f92e2257c43a894aa09b0fdc1fd801d119d412e2948b46a087019c0348386a07b0dc44ab4cc399863bd400b82a51226410c2bf85a72079412626b8414a08f36cc6e1504580ba219a821d0430b1240fa821c087003e006c7fe814500ce0fd2811d0152045410668e86b112e140fe15682a50bf540f616981d0a047408c4dd503b833206442874f97873a3e5a81cc00512d940de0ad814499873a3c66150358bca40aa819c5e7205540c600689709987022400f801b07ea019c0a28cc2a05f0b0c57643ff87fe1a32076c12b025a0584076502d92d6256474c892ea05700344b650298932262a813c9650932258a285c01f0036142c0a2806707e540962a7850ea01b40344da50238d5226ca810c2f305f20ccc075501f867e0bca80ec9bb0a6a263a80dc535130d406629a8988a02f32944d05013a026264280ac6a91369404e5e78982a02314d44c5500f8a6a2632806c6db10ce2b2434689b0a0171c5440650098b0a1a22803c45707e5401641e877f195d400e0358433149140060ef831b04511c363868c30833f067c2b28181023520de00b883693c7289c4f984b713c612c27ffc37d0c4e1b227feccc318aa14427fdc4c7017a39927fcc51716221b1c30a8aa702ba059c661851118aa131a7fbc63b0c7a36ea7fac6730cda0a7413985e5057d3fce5e784b1093626127f8c5e51edd3fbe16587349fdb1a1c17b4105820a13927f5c4e91fce0394261845d13de31240f882fa81ff137426f841301fe36ea7f4c4e91be53f9e0728f2c9af315e42ed85ce826704cc6bc4fc382ba051a7d9cfd30b99343e2aa8d0e9c1b1bcc7d14d0f8aa6242a60bc3e714292dd607c83448dc30b54169814a843315542a986e1043a086434382d31fa6175210cc21d062e383426d82188dc30b5400a821d1e210c36370830d182d1b8600d8af70dc20e6c1ce8fc28dc32bdc16a86ef0b963c42186c30d0dde3ecc66d8fd309c90c361cd839d0dc2343c7e18b75010a160c7ed830d0ba92dd65ba85be81370d9c04d8e7d06a13f9616980809fc71d5c09c402f8c8e00ba7f0c211062d3f7e1cd839d003103a626288db01d13f7610883149faf0cdc7eb4fdb803210347d84fd9873a040c18b4fd7873a3f5607e83149e5718fc7954fd3882201127d9c1091f65383670683171e223ecc7dd8fd1008138361ce8e0c938b15e44e24fd1882217527e7c1071f753f3614f86729b5f10ac27c4837802a006441b41a3834636ba7e5c6410c8636ea13fc6750cda09fc15f47678ece1c827e4c3591e653f1e21d8f5e9f8b0b341988cdc9f87104420980150089343e10d8585002e194c6874fc18032005400b80208b7f3e0c53c85bf09c93efe10e8ad309c93ef605180f69f3b0d8473d8f9d0f5933de166833119ed3eee2c2858300813ee64ee80eb00ca07ea568ca9b19d50cb619680470d2e2b4408c4fb788fa10527dac21d07360c3a7d9c6530caa36ea7d8cd3d09c93ebe47384ef02553c4e31e82bb0ce12de677e8b7898cf1264789868c8d8b1b146334fad81c20bd2633c2f501c22292616c21506250e8629a86a918ce1aec1d086911082212c5308c53185a2b0a1d0c53507420ea457a8ac298cf1aa429a885910a621745648a6118a6319a7d5c6690cc20a1a7d4c3390d4d3e9e19882cd1a553e9619589309f4722c47cc8fa18d921b1c28f8c489f3f0d5c1a982c905960dac1b489e09f3b2a6c7994f9b8d961b1c7ccc62518912ce62e78b390ba13e5e1cd80169f2b095c00b4f93863e3e465048b889f1f219c5648b509f1b19543744d37954e34da7c5c329127d2dce36c8ac516e5282e1388a0a84cf09b41334f898c7618f400a4d0591a61aea02cc0591a0934ae02c8d2a9a670164699400f80b2003a624c05918912dd602c8b74954f0164553461980b218625b7c05916dd1c0602c8700956f016455b4b1f80b22c7a588c05916210d3602c834c95a701645694a4f80b2293a1a3c059068d292602c8a48802f016400b401580b2005200cc059003134f602c8d3c93df01644f749ed80b227b24efc05913bd20fe02c883e9163016445848a580b2)))) (q (q (ReplayFast.packedGroup 6 0x504869806a804302e40e7859f0c72276c84685e50bae0a1c7a08ce50a521a241608c6105aa2934419883b0fe600843f5803510721ff440e8b51063e0d8456586ad19a6210c4208e650ff2333c56d8805014637446f88e3e8173073c7fe859f0d1202e41698834a1cb0f5c83450e393162f3c4be50e192f62df44ba50df80ca050404182588ecf41bc83a82a7002d078e3b381e2a1bb1a2411b858921b702c402042a78bf20a9c2ff50d9a0822b6286bc5fd0116096286ac6511a81434e32882530bf5050e0a180809fcb0b547f250d183e20bca867c2cf2011432e4678ffd215e130a5afc48718a9170613b82f8839f0a1c0e78b5f2196416c0338451214e14448638da50d9a349c05a8c9d0b82332285ec1b7069d42362c48f950bf5073e84681cea09b020408180ba839f42f40e790cb20b6019c034845107ee429c28890c71b4a349c00d8f890bfa0964261808b0576413285fc13f028642fc03550cd831e050c18b81c701012dd618b830f16ea0102865d0c5039d43068608c9ea193138434481070b120102863c509215e1442862cc950bd618dc60550c3980a0c5a85ed08d2179430600a8e711e6e399c737880106c23aa285fcde5010142f614381cf0c7232541fa85f90bfa144403380690d0e30146e28316a1772df44b550b9931e2df44d650b793621a3442090b594c242ce4c59099158542be0c99054a15714a482b90ae839f073c5af88cf050e32541fa851100ce1b346938dc5199202cc05c85c18b8217ac1989089046a0c522e0c6890b820c5a7f0c21d062d073e85381cf050e14a482b83d7192a0fd41fb89b500ce110447f8d271b8a064c05c90b30bbe42ac2a48fe10b1542ce2f583170b8231f481550b1936242be346884114c242b684c86daa15726c480b868d108621244208ac915ae1efc5308e950db626843f68593005209bc4d988dd12da262c4d48545199e368a854c38f12d1429e64a83f508ba142284fc38f12e142661c7896ca117077c4af4b5f8a2e2d7a2c5c0150289073e14390991e8215442a7908b0b16073c00b81cb0c8e1ba433482aea1171a2484582d305aa020c0409096a1370aec10882aea13318fc64a83f507ee1ba4377806700d223fc33485510a9e051464e801b002a096c15785c10d11421e4b8895f1d3224d2819cebd2066138283fc5e307e941a64be898b1cee26c282dc5e507e940ce2a48dbaa04b167c3444ff79b763fdc21c85fc9cfb005c812448f8a9e193c2474c898c7217ea1c2c54b09b90bf60ca8dba850f0e14644859f050e40fc17e801f105630cc0cc80189a2312e45b142fd85fa0a1c644859f070a2d8c25f903f21320e7a5ebcbad12c90bf61438c890b3e0e145eb85e305f9330e35683611cfa1c5a5ebc5010dca17e245fc96f0e2e257217ec385050e20ac644859f213e146425f84b91efe22fc17e4a9f953e1a3217ed03f07120e740d68d110d12422c16a82fd1dd2399c79b803f025e0d6c44e8cae917f41a4644482b803a10ec45f42879912167c5eb82870bce3184815428797ae421c0cc907f191220ac8438199070a169c2a4801913b20a9414f8cc311120a1c3618fcc9987421c82d8bd79056330c843482b870a32242d3909f097e20ac5eb9033066a2d0a5ebc82b070a427c28b905b210d20ae1c2909f097212fc28c8c89210e167c371854f13b220ac35282fd0d1120ae37181990a5217947e688e7031a005c00a8e6717ae2fbc4155091930212644c75087870a4244843503ba0da26d484d903b000a39dc4a850a590b2214c5648a610d1a1b644dc50a382d205ac17c508986622d0a843d087070a427c64485a70bca178c28b9053097e26c4815851707120b347b682f906b24222842c417011211f48425087870a32242cf9086a14326c43468843153626cc4ad871712d9427e5b18384a13b41b4006909b92c6409c63f509392c6260c0028950a10f0e6c843508f86662d0a843d08721161a22644c3851912424c0cc850120e6423c4e5848d0031344612a80170b12344284cce91210706540c8808105aa02ea73ece7d069d41e628189689913426483c819920fe0e1422e8e5b210612e42708e11191142161cf86f91f9b0ab47e65079a0f24264842839ea0f30e140458c5520f2423a84cc38508ba424c0cc854f073600641fa50978032425600b905ea1270e148479091803a0f2c45f508f870a423622e83f4a1170b4c16a8084a1131a344218a9b0d76227449a5087a10a315400a88bea10b02240c88c550a25420e1c2908188ba0fea83fc55f20fb022c1cf507b99721aea83cc01d117f22fc28950778652251a661c54f1fbd22fe0af819102890e1645f8ef5070a167c81f839f1dea0e1445f859f207e330c83b8c330dc61b942fd89d904b209cc3395077a07e1434689814500ca3d342fd8639073d344e6898014a0eb41bc83a83f2917f41e41c28ef5119e41dc00e8015091a22fa83bccc3070a3bd464a8511028a019c0328e111ebd22fe45f907707e941e61c282ad117e41ca83bc0691ea941d60348f5ea0e70ab46a08f54a0e30b4461c506b928e26a44c5906b126141be22883cb07e5103626f840d09b941b64b789b9000a2572832c15d0ef205121fcc96f12ba0b0c1a84385870a178c1fc503b92ca00144a943f9a0ca14a481d83f8a0d7101c70e5063859a32a41894025804a) (q (ReplayFast.packedGroup 6 0x40cc153830a879b1bd4812425b82b207ec2f1845d07f612fc2f4825b06172884815425b82b207ec2f1845d07f6145c25f85e920fe177429489cb0c5a2884833800d17ae2594729896a83f705641e6845d07f622444d889d90bae17942d38891050e349c82b83cd0a520c2c4ec825b0bca169c0ac88890042349c0fd852908ba419c5f7800f189224dc7d582a317a927660ac825b111200842a785510de6276400c86471da5096e0ac845d079a0fec69388910a96408c0ac845d079a149c0b581690a520f5c2d385e52206419c166825a9a4f0f3444890e4879b22440ac851700420f3434482cd21412b2e5f7893494df3b3442c489180420f3400f81590a0211744f388911ebe019413b85271a3e1b22448c02102b214041e682a7159600642a889cb0c5a14a428b8d1b059a0d561aa89b712be26ec18f90d886ab3474713885910a62b24530868d0dae26e20acc0210796056428441fb8a92153400c41cf92b636f44a3415982b229bc01083cb079a2ffc0ac85e90bc6007c00e8da507f6019c0349043039e349c0fd889106aa40aa6d2c28700420f2c0ac83cd17fe17a46d284ed09ce1a646d390258a9e154437486470031369e82990f29b4b056401083cb079a2ffc2f190ca94df1bdc363415980420f2c0ac85088a1f1c544d9893112b632e484c8d1482b300841e5801d02b214446d2905c861742b44338ac91bbe1a3c18c90e684b7143c8334159a162153c01083cb1b4a00642a5801f079a2ffc00e85111a4e019412d815907920a1c18586472136369c2f5430b8c8e0f5c1f785d70bca13bc47390250dd219a4157830b05fe04b453750b180420f2c1e68bff2161440e8299103220b25bc71189b6a20742b44338ac91606377a858d0530a5242c44da51018caa369a412c95103be24f2319c633104a365287fc7df21fb25f44d48dff131543ee23f848d0ce52ffe6d28bff054e0062871c80521c543e634383168417082c15741d1841a0c3c11e81d0a1c72df433f85baa18b177c862506b89122ef62c28bbc94df41ac53790e2a1ef08d4157508ba116252a87ac1e70ea5400e5c689ea8a1f143c4dc43f78c72400a010c4af00420fdc64a83f508ba43c434f8c9500ce11740e782870622371447f4d2581163492879c9b5193a42ca878d0c7098543be86d8d38a1db431c7fe8c552053022482a4d11a05225f264ed0ed10d92d8e4cf894510ea2562534c9cd0b25288616683351686071634481c5115912be2f1802087ef12bc1fb47678ada077c5348874895f167c5b1906f0b4e12bc03381cf0d110d5617c82f3068203aa0e7c5111b4a3272010c021039e145c5b141cf839e175c1aa80211a22073c2d3859f0bca2d8c25f8767144225ba645c9b9131a41d46458ac2944325244dc89b70a06388c42f87151b8639123b3cf7f0ece1a2416982d51441353668e86ba8ecf1a344248a0710862a6c6a687671c4d35364b889bb131e252c35885351a991d9e3b38b02a17b25bc832c503206b2d046374f479a9e1a3c4218a9b2062389e68e86bb06c225cc778894e870b39b43464355850e073c2cf83851e821a2465682d306a90e1614380211a22073c1c2859f07ae1794713868905a60b5441d4e278d1a212450387bf10862a6c6308e3f0cf21ab449d896b129e25942038a8d1c4e109271fc6bb06c22cd44a74385870a339424584168ecf0d6413b87670d7618b42fd8d2c957b0d841b8894e949f414c83d89b28ecf1aec33c86ad12d621dc4b2450b984241ea010c0210ece073c28586cd149e0fc46249034949f167c83785111b4a41923b3ca4f039e142c2cf82870ece1b863708688949f073c010850b0bca1b1c36683590b4e167c14383d70cba347c2fd8451087241bc12682771892293c602815d02ce143455e85291c7e25bc4dc895d0d620e3c16190bd1a9138fe6ef884910821efc50388051d2a003449d896b1c7e13a426c8345062938fe4b9888b0a52157c4b2816f16fa38146f884070cfe12943178a4d98ae16ea285c021039e1794526902b149a26c40108a4d039e175c2f28f47050e169c71f850b136a3fa434685e5109a43b638a902192da26cc4a38dc31261142e1f9850b0a92105c8158067059a439c19984f5208613840839020a1cf0b346e4891a8a1f26ec4c1868d108629b454d84b721ce1aea285c3f300ce41bc285850f1b8a32742728317082e022c10f50eb921636ec18a50e98912105a873c359017a0be27a3c021149a3d1a866c38f12d538fe5268e3ea0eb403c4dc4f8994c23d2685989b4959b2b344c14f47936a414c85b4e3f811231546d24a4d839e167c5ff80210bca29344ec8e3f0df2342a71fc62d0c7a3e2479b88371ce2399c6378329150129360e7859f1499342e7fa85fa97af31bc5eb897097ff10e47a44bdb9f2a07423b3cd0b20de41d43b385ff05a6336c86681970a1d2b2e21c8f46903b14d44b247fd863e258236fcf371a9220da25dc2cd097500860e7859f00421b3436f881d0ff9224628685110a9e31523fec68905a60b545ff88910a211b7e0e780210d9a1b1c2cf89db0ffa154436f8689211a17ec446835585aa020a0bdc355069e05ec09d47fd93b6073c01086cd0b3e1434284815d08a201ac8698a4d0b1500863fe802085270d541498350949b3f94344481d8aa202245ed47fd8aa20a1c7a040b9802a) (ReplayFast.packedGroup 6 0x1aa43b2849d036606d461886d508f23e7c0be814e93c70f9c2b685390a76446c03f90a30c0e216440387d713c5428e354856d1d8a0de45c287290c6236dc4088865210b30c4736c2970db136de1f38ad714da278a5cfc4b7096203345cf4da58d5214e429d8bbb22162e146d286d883a310340e889a103a226cc0e8868d10862a6c4b68db706d3181c1b48cf09b6f21045308849140e210c54d891111ba228c4d4896d21962e3429c853b177627aa423c1ff108d2d3e0f884ba93f72d3c891481f810a10fa0e8c40d03a2180c40f89a50d1a27ec421481f83a2277c3098603208214a4206881f1efe40cc284815b137b3254263481f8d1a210c56b8a9b0d6e448a0e8c1d1081a1a344218a9b20f226920e8c1d1004241042949117044226f473689ad130215b42f8868d10862b5c891826f1b6e0b5c40f4db7930226b42b685f10d1a210c56b912304de2124503879d07ce25c448c88e5115613dc29c853b18fe053e341849f0eca06cc0da8c310daa18c41ab834f0e46053c6db49bd9efe40cc2848433137a131a736c68d1cda42121b5c5891b4e0dac00b423d82d2428c11e82f49f8f007c2c38fc6a10b222c46288f9222225aa1b5c63d21190746820840d222e07444d289690d1a210c54d911d0e2e255a0e8c06500424104294911706d626b480e856d0d1a21244208a0714c20f540e8883b020e0b542729085046d07462c482551bca369c316863d0db2327c1c48fe503a12f2e06f908893cb0d645d843d58b0e10ec1ea8bcb14910dae12f9041222e44ac34688431092210454d8a0714c235344f286050a7214ec88f871706d6256447a88871182400a88fc88b129e231447c911f12d544ae3468843153644760f88bed0975207e45588e5135a26044af856d07ce17c43468c7f03b2210c424849f093a1c0c39f8a6d0e1e1efc40f8719096e182c065911ca253012421451278a0625aa884c2d1221144964d29123935a3c044c051219656255a88fc37920054476024844b085141a61c890689b6736cc6a4511b8c0a3e9c4e689e4a23338bc4e690e6a22f10342f548f391e61a3a88ace5b00d5444e12f806aa223210c42488411536432c5038a6121ce2e348724093812e024c2b450378a1a2a1476984c7217e40da887c00d12d139c600a8e7088d311a42b1510d98921b32885cbbb1b45442605982f8a20f2a6c86590689dff1b6431889d10e521c7c3c182b71dfd440e1c78962a1e7212c629884315ae06a46d885690892366a873c60706e633c242bc58710ad439635485390a762744720871ea1b3210c54d8e40a1972a6c862c60513c942f601e803b0b7542de31883910db141fe219846298070ad4601412987ae306c09450699c823d3a7d3c3e90c0a164a7c9c0ef0235283e7d3904309752246194832b1241103620689b911224174834857b0c2a16c44b981d3141e3e4c4b05069881a26d2769c0df098d283e50781f711122baa507c2810c2a15ec0f78c4908663d7a206c89120ba187c769840d0af616c40fb81ef11123d7c5758433189110364d8889120ae3b4c2f2868d10822984856852921660b3483f8c6120d2283c19988a9172e1424206851709e93b4e44885e520ba40ac30f857b0b623b4c3638b1105022222858c51302be1862850c0f900813d1e16685b105ee15f42bf90ee877f40cc7bf83be91233d1c448909d8af6318272dc0e71cb53d1e2f28f4720d9325e3cf8867069e1b641268c969e8f17947a34177830205da840c00d12d505de0bb811aa0ff0b34630857d0afe16848778fec949b0f6452650699a62318282ec5a5025140ee1908118a0673dfc28650258a9e3b5a786c407131d3b4e2bd85e50cba213c2fd4ecda07e06647294e5b9efe131a729c0151ccd382e45484e49b7b00646dd8f0c9b4f10e431d85f897f31b6c36b829b1efe1aec2b2825f17f10276260809d098d369631887289a632bdc12d4355886a0062143c0691c15096e0ac84e483f71c0c3be41598afa15fc02040218252177414381fb1e8204a40fd815904b60084862845d1cb60f2c289815f1b8a00740a28a8f20ae42dc4da425b84b604a42ed81fb02b211741eb906f07e600741e4851302be37140a28a8f17e24272094c12906aa42040ac4713935625244d18beb12b90fee1b8895c86ab0564094835508ba0fea2cfc53512e912be84c89b4878b057c2894355895e0f241e5812903f60d547b083d71a4e41a21aac12902b20d5425783c50b4e22242cf871313ce09dc364459f8bca167c1eb8c6120750f160ac84af07960d5428e81fb0a2637141e24355895e0f2c094835497af42f44dc4b41936a3bc44ad435582b207ec6988512825307ec1438f4106aa07ec0ac845d0bc6396c75e907f003a17a44738c950a2e12fc28c84b90a262d048118dc5028a061c09490f296830d542f18c9503f6056422e8e5b1d7a17a4708907f0a2e12e44e58d1f0c5a2b9481890671a3a38fc5a08bd69a4f18e44e54355850e0d540fd8f4086ab056425c81fb08ba0d5412d8e5b09b92766022804109c50d560ac851704b63dfc25f80210bd60d54448d0231366142c4d843559396279c316827521120d5483a868d1086210454d8a611c4e2f5c4dd43fb8bc60fea185c2770bfd096e1f7802083f707ec0ac850108ba0a1c2f185e920fe396c70883fb097212fc1e6825b0a9a))) (q (ReplayFast.packedGroup 6 0x2b5c56a8b7f0be209bc17044ab9112097c36b86db0ee618c4170c7ef1ba237dc7a741538956403c20684ab134626ac08285290c1e445c0a98a850a1a142421988a91b22197485f836b107202d427241538a522dcc4bf83e7122a2384453822109ee222412f85390a7625bc0a9838f0d6215b436c886710ca201c3eb8c110f3a165c25b84b11862029c341849d029e06cc38282e1019a1d743c441538a5222244b786b116e625fc29d853904be146c2b683e7122a238445386b504421b543188723022601e44e8875d0e7a208c3c0878b056e054c3cf87a1100e1f5c62985970b2612dc258860b014e38d40298db103b206a4067415392de097c5b9897f07ce238445384f702a62574161835b17f20d3c3d68251000e0d6c54883b3034e04ea5fccad70fa23b7c2cb44ab881a041488b84ab0d1a210c3ce899f18a214a44b486b10c1e1424219910d12ae42a45fc4c5192d21ac4346884d0e2a21045308c5121521b62628c88904be14ec29c88d51212088436a863100f21e2c15b8c5112ae368e1ad831f075d3146444851b02a512ae29484ab16e7183c01085170a1a142454286c7098e10cc32e90bf20a912ae307802116e640643468849140e12ac33d86d118d21fec4ba44ab89563142678c9650586254a628c68d0ada21045308849140e1efc294860f0d6a142467884330db216dc618809118d24434881829712a617c461281e1022b1ce43f381148957183c010853509552dce294860f16e6145c28685090982131c21984e9221a2e2a5b9cc5112f60f9c5b9867f18fd2dce29d83e712d61ac4346884114c2210c3ce8a6d0c1e17c45b990cd0db12dce35888d9121a14a431686d516e60a2414a8da3150a14342848433087242fc5774da383a6222463f84b71bca1a0c05e8357069e04c41ac82e11556144c4ac8aef0876020416882f898a31a344218a6d18a233f635889ff12c531462b6868d1092281c85e884315ae2b544208a610f7e13242558c5119e314a428484330c1e4434346856d1092281c85e884315ae1efc3ce86b50daa11e4318853b19e20f9c2f88b7f1d2a09bc391811313a21cf4411811499e31434098896315222542255c68d0ada212450390bd10862b5c56a884114c21efc28e83d50956314636c85b71862060c14b847522060f9c2f88e9518fe06cc78c44ab91121a344258c530c1e18b436a84790c62379429d80931112097c2b6868d1092281c85e884315ae2b543df88410d6a13dc391811313a21cf4411811512c620f40508c5112a20b0c39a84ab07b610042c98423092a182a628c88904be146c4268715108229841108c4903e20b441798319067a3bfc8798926822b15b43468849140e42f44218ad715aa212c62987bf14da0f9c2f88b7f18fe12dc305849f1c6a014c24a8db103b210a408a80ce97f31434582c1311521054e6248b4e820b054c4d88153020a10344d089a9081a408c4d99017160a1b5c36d87730c62244446e88a30d1a210c5648a9b012e181c5e0826d19e1054e0a98105220929a67698a690c7618f477a8e6694d3131c76980e7218e277c1ea8433087240dc41c85891d99243e169890e82a704142068153134a1aa4346884114c242a436d4153960a41040828153222e1a344258c531092281c4218a9b15ae1b6c1c490cd213e15b456a90bd0ee6432c0948a6917f227ec72b8ec50726447a5fcc2cd098e346c86e4a698db6427c3f78bf893f735244a740979b2a0e4c3944091812e02444808407084d211e4338bbb1d11054e082815322091c9e108890a872f0b7425a4153820a1034820815311ca24644d689a5130227ec4b8856d108a17c4346826f1082212c5308c530db63a2c3f381d19ba2182a0a9d041020a103417481d1121a236444f896b0d1a210c420884b1536298462983690dae1b6c14d839702a63532174c96904af1a344208a611a91074682081050ada21143468843109221044258ad71536432c5038a6118a62b545c690bd0db61fbc0e8896306d2442a0e8c6db15ae15b40e88b7e841705d42b241d18c0e441a082c1d1136207444db86a90a52445c534884712ba25bc16181051efe40cc5428509026210cc21c806b027e050472988390c7a0aec12b820b06d60e24301809a820b25bc4ae840d134626ac2b6911700ca184c15e8021117e21644038c11174a0f5442c879110ba14ec29c907504be0b0c1b386a91356245447088a70a52368c722890719fa031c0d2804b06320ba439381d3026209042898aab0422083448588a9020a20e2423ca690a5210344238f7f150a142485384332229211e0e8911714d225bc4db86a9081a268c4d5856d122a2384453825f0c260af40f8802120ea14e429d8fe7009624cc423885910ba201c6298ba51b46069481a85690c5a12446284da3970a368c39486312149211e8628bbb0a7614e448a88e1114e36945c288670e5230443188847186129a60e889b70d5210344d189ab0ada25fc1f390a312ba4444762860714d1444645388e1122a25bc16186a90ada444442c88070fae1d7c5d28a27093e12740ec87030e420334636511192de0d9c6a650a383a225bc4bf89b7222e10344d189ab122a2384453822109ee0b5c7cfc3e70ada446c03f86072146369442c8853100e1f5c6088a471f3d428e1f3856d10ce219440387d718221e747cfca270962) (q (ReplayFast.packedGroup 6 0x1ab43084f4d802a006477f4eef820a0e6c6234e9584a63eaa744c5510a9e3dfc28088b721aa161c8604e5ba17e395e82a84c697972ffc2a7849684eb019c0348274835f17ac0828639035e2f2c8128baf1112146c6dbc2bd1a27125c3394bcb820a18e40d785f702da1a3442188411536201476f8bff0a522f2a5ffc6390dcd06be0b681050de61a344218841153620140d78f410a52152c76f8bcb97962f6e4d68dff13012f2e89386bd9c7e141e33d8b7c89df161c21d8bfe835f04140d7839d06d506be08286e30de613bc346884315360e6c0d74505934a289c4c044ef8d1a210c54d8639050e141c4158eff1eaa3d3421985050bf601ac343816909dd198e1ce8f408c232a344a745078b1217ec0e6868889df02ec0ca839b1fed06be5428f411dfe3bbc689416d820a18e40b681af0cc2277c3098611047a225464a83f50c02007c72b41af82da00842f5868d035e08f60328e5a835f008408281af086614546db41af80d607c431c8de510862a6c74a8b4f04ee279c5e58efe82db041474a8639047a19842fb868d108220144218a9b15ae184c4ef86630c0617ac2778e89224a1af41ac816d003e0b3c0f385890832123c37486e70aa2244c5ed416d9eae17dc76f86e90dce3d3429485511f2a03bc7a781af02da141c0a086010b0e3bfa7a7c33d1e9e04aa7caccd31c0225ea7abc0db218e10ec77f4e898c26277c33086391d121ba437390250aa214043008f951e993d3e11f82fa9e6b1ba48128f969caf3d3437445f78a961b9a13ace5700d508f611e81051d2a18e413a80651f8e17dc2fd85eb0d1a210c4208a9b100a3cd478c801b059e079c19889dc9e333bfc06d8f189e6b01947e38e9501c23c6416790f49e33437c77f82d10a1a02ec294854b01de3b7c70084d3080e25ea76fc98f0a0625922fbc27500ca3f1c11e81051d2a18e42c489db0bd61a344218a9b1dfe050428685110aa217dc00a82bb09561b8c67b4275847a0084082827500d610cc83f86671ead09d60828e950d1a210c54d823d0c72379413a85870bd6276c77f8edf1e82154467b80149dbf1a3476f884284eb18e46f28e9504e93b7e76f8a9b1dfe0e6c00a4edf8aa23bba13acda70bf617e4869827704ea10ec76f8eff9dce20ea76fd109002a15442864ed390763b361c287f2847b041411e8e958de62d12745c9810d1a210c73fca9b0a06258a12cc015107908f614381050c7217ac7e38e7f02d63a242fd8259059e08f212cc16b04b2020c168823c9d1305ac343823c9cff0a1c31c83f70a4e16242198f550bfa33dc12c4e678a522fbc65740fb81f6010272bc4331ead36de86384c69b3b1a0c6f748518ada289442885929a831ac46ce4cfd8a361b1a64bc56d1781314635f86cc98630c7c4ac4bf98d620e3c1ad82c3192d2dce166889917aa37242a4854d12252d1679a8cec95ab3d9c7bf491f953a3bc20b0c16102c60bd23e4c9250a0624d23d0ca9b0e351e2605380d0895719cc73f85fc881b127c06741d1970a1cfc7f786fc82530ff45864105820a10344d389af0ada12ac3d087c912e60d644dc878912c21ff4161868f1cca210c05e8ad715b604a47c384c703a11e263d084ab020a10344d389af0ada1f243c489b48f9326e428b851b1112312412f81d08f4312ac3d086cb0cc21b323d0c105081a269c4d7856d1372145c444825f0f9207464c1868d10921efc4218adb14da25cc47488af123a25843fe835b058627cc43a8b891bea1e843bf885103b22fe40e88b9e8f932d3c2f547a18ffa1a3c4218a6d13fd12ae08289bb0956216438dc50312e505ee00382c9036a05ea255c10505d32d144dc42e1853a19ca0a9c0bd1785053e4ef863d1a81045656b8adb0f921f42082c1531362054c8558153081a26840a989a902a6415c2069117020a04540a7850d119e1424263868d1152056c82a88411b8a298454790b2829f405c110897d0be21a34421884115ae29845bf826f215a13dc0a74115a02e222428b825f0d1a415c4d0884b18a621045308849140e1ad411084f7135242f40a787ef0db61dcc4be896d022a3a2a0a7c97d1092281c3df884307ce17c474a8c7f0d0642f456b8ad50f3a25b417085390a760b5c0a742e194da0f9c25b895b1b6e032c5fc81d1892a1c6c8944153820a1ad4206860f0042054c17089ab134615b44b786b105d212ac433886510d621b4608879d18a61c543c4895d03a225fc3668cc90d8e131c1c78a910cba059c098806b07aa3a6c6f288391266436c16a891e83a3201c1f38a2703a2164a3c4c60f00424434676866720fd074613788e1114e0b0c0ec875f0e7e206c0e842e98a2e0ba44bf44ab9a9225ba174c3e7122a229c35a888904be3524433886510d61f5c3878c53096e37442b281511bc50b860a98105222e10343c482e90f4212ac30780210ada0b8436686c7098e0d64333865d02ce1a344248841140e29841ea907f221a01ac13b89fb0bf61a1c5b9867d063e3fea5b9c6db07124372255c8890a2e14043468843109221044258ad714da281c5308c5319fa1b5c36d862d04f243342b58ad5217a12aa3c4c153020a103417487890f431a344208a611a9225aa3c4cb7305c30b8433d86b10ff6258a16ec2dd07fd0b86346884114c21b6c881868d1082298436d86d70c621dcc4258c530ada212450390bd1086) (ReplayFast.packedGroup 6 0x21643eb885305862e0c39a85751aed2f2e6fc898c83db18ac0f685b09773121c21f4a69835224c252ac1f52111270e1be8b4e886b0e6c37741458112007421a81450a25231e1958922916f0a040ae806a851739bc5c48f3682e30ebc1d8828b02e229523a9c1091b751bb64ab856d12b10f1654282870789184600a8ed2878b10ec54290b11f8d02e684680b9010509e621c827884a31bac1568e5a825b062c0ca812c820b1184284400b84a2002c08286110a9e32b432383c50c3e1bcc5d78bb71112146c13e8d12878b002c12889ab020a184482e89b70a962634294896f078a25fc6ff8ded0fc10f162f283c513611846128800b20ba04143a986110c8a1bb433489b08ea70944082861104a2002c33083f7136118463088f41073a394a308c39b1e810fde2bd8da684a3002c08286110a52153c2a8854b04a2187c3798baf176e222428d827d092e1a3433988491082281c402875284a30414308800b0a9614a42f2905d04a20fdc3468841100a43f413ac57b0c72183413a8bcb1a150fde1e289b3078a414c1fb47538c5a191c7e08e0515dd0fde2a5868d10862a6c2a7841b0706027411e87530a0227b42d886bb180e1a1c2bf835918723b9a1e2c54b0af618e430685fb116e29a2128c1050c22002c2a585290bca4174330865d07ee26cc87f81050c22002c2a5868d10862a6c82e85e50cc219741fb9053070602746308251078a15f42bf84f31386020a1fbc54b0aa2153c2bd85fb0bf2423421d850114d21a3476988431082005454d880504a60fdc78c88c694d3027446346118016417408286110c3e1bcc0fd8baf176e2834444851b0a3a09f414084970b6219cc2be86471e822ee421f8cde8c2304143088f408ea707dc7bf809c8c23041400586110ea5293e0ae83868ea74174334839d0736409484b46698c7218340e8461180164174330865d03a226cc005905d0cc219740e8850a878b0b347b643838d1a2a7471f425d8a1a131c0c8905484a319847bf8e3f0d7607dc1ac85b11f5615fc12e41d18af640fc2fd81c10b6102d621c81d1078a276a005c00b020a02d41c18251005e32b21c1c00b020a02d43798383195a1b944d883d5854a3e042808d9087070414128c9b103f71bcc5ff41d193be369a05ac00b12de26dc1b086ad1356268c08280b512fe1aec42c87d703a2395c0fd41d1936e25fc4b786ad06c21aec42c87d70cba074467281fb9aae26320e8c9b712fe25bc1b0891511c2229c1c481b58ada1ab435d8859100e3e9c4298a470fae0f9c513807f096212dc3038683093a0d441a7814d036a074205ac00b020a26c431c80b517fe1ba40058105073632b205ac105001626c431c89ab134619843088811016a15442a586e3195a0dac2f5898d0cd219842038b0d03fe0abc1298f7f1f8e0e0a05ac1051e82002c4db89b10cc204144d1861107aa204401086670c7226ac05a85eb136220ac7bf8de510722634010856d080e31a4586829903f607c416880df0ea613cc26241fb92de2574161838913621ab447088a71efe20ac45f8cc304be379441c8859037202843af8251094607ea1eac8110f5a00840828639001625bc4d589a30ada33941c48a4f06d63fbc4ae823d14d23f9c1ea8f7f126620e473d8c7d05a2037c18c8fed03e222b27f7c7ad1d32241c499461192de37b44db43838cce1984010907f013a0e0c3084eef81222432467c01700322002414c8751279002e08288cf10520d343468841100a002c72b8eef0a5243f27cac99f12f237fc4c34f5792d625948138b7c9e9f18b43238aef002e005400c8fc118d22002777c105119e20a40058659204a1b9c7a086471d2b147428d8e89873a2ee62c58019177119663738659175d396e1ce8c9e8a17414c2854e578a9617dc8128f411b6f191c6de8a4f8a9606540c88e0b0a2528b60bb8047056d233e08286f31053002c3b6c68d02db05b4421472fa0a641ea331c97112be141e1ad831f05863fea0b6ca9b149d002e00589df0292041431c86610bee183c301816d0dce14a434688431082212c56b8adb100a314c3f781bb115623944d689a512e2257c85c898f0ada2f046cd831f05863e1c25184a503b20f944f041bb90862a6c6438841100a210c54d896b129e259428389d48367233c0d7ce570a19002e0d7800b069a04140b681af001606cc33184ef0aa20dac2a7852904ea18e42fb85eb092e1a3433988431082212c56482bb15362b6c4028c53193e1fbc0dd46638aa20dac2a782750c72145c7bf8db71d1106ce0828bff001706bc010816d020a18e43798667070617ac00585290a9e15442a586e306d61a34421884110962b2454d8adb100a314c3f781b309de41fc30881bb193d1846041861100d6037426346118cd23a5412990f68377005479b8e6f15de3f0401a88010f521ab418f8a2d1be22df40168d9503b2129437e41b38aa2153c7bf850121aa3d32005c667035e00840828639001602d6542850d20fe396a005c16d020a17ac11086f30cce06bc01086391efe379477786630d1a213438a8849140e210c54d8841095a18e436784f71e9a119424784391b4e0ff41e880450a2634bc2b584190142415405a8f4509923cb41c4902d217a16dc2dd82990c6a07fc416882f10520c4c3b68319040e002c0dd81b30e5e1cd4308891912e2257c6fd80788c23)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc461409b8136260a0adc0eb14660cd419c800d0fa903ae0ad80eb0f4625ac4d6897b12b20b0c6278e2d125d1e8e075815b0d321e8c4b889811376427c4af85c913e224d23d1c0eb02b61e8c4b9898312c20b0c6278e2d126d1e8e075815b0b421a6404d86a71a3a38fc42c87d709d61c2c7b688ed118223d44a7838f2125026e68e8963111e23f4464897912a20b0c1c7850d02622bb404d879d0f461814303886510be36946a440eb9466056c0758971130226944dd898f203a257c2b688b78932093e6a48d4110c903ae0ad80eb1a3a25cc4d38acd12c20b0c59a856d1dc5056e2d0815b135a26bc86691271a3a214c5308ac3049e26220adc5a1049e056a059c0b305ea0bdc82188b6849f1a6435384eb1441056e27b815b12e222ac4728919130226944dd898f203a427c2b6904109323524433886510d61f5c594875f0f3a314c6b887ff09960b241658df701de10242058ab114621c1438182a90eba1c841cf8a3f06ba05bc1a9824f0e59293e7c4885294430b34286868901663fb417a8a2103e2293a0add0351a3a03ac45788e9123a25cc4d38991159a0d842b68407036a0e2468940eb9a3a35dc72e86831b4d02ce059815b01d516867d585a10d3226b489388590fae28cc4bd8d0b21023614047c4eb011d342e68586a706320d047514d0b850e3da434e84eb1d2916862d08d0b0b420a1c7d58f690d3a13ac7cf896312e225a403f896d0c063b4c476894e9da73f1c69087f305a20bd434490db1c163b4a7cfc5a109d613dc8528f6d11da428c006896112be221c46088f504423e7c71150a58b4213ac7d5869d050e3da474a509386c206d282fc2c10d06281417a4e95859a0bd40b480eb003a2bdc08388d7082e28c41548089073d1f5681a896512e61f544b445a19f56168481a86991d2a1a9c19a8339001a419c763905f12c93a567d585a10d32352a2d0c69d0b4213c26fcc2c3189d1f8e4a9900f12bd168674a90351cba0b0434182c30b42254c4ab87d512c116861438f6905ea0bcc05e811f02d2035c2598a310a4e1f4c3eb81bf08ba201442c80430fc616843974da79b4e37e283fd07f212625cc4b890411c7e21643eb8c431c5a2492849c339001941fe4b190930686428a81ad03512c523b6476896312e625c44929041206f38fc648cb17188523b685188ed13c726ec84f8c9091db0b0c68e8e3f10b21f5c3858c4f117223b449b89e31c45397681a9037206a410483f89a52152397283fd03520fe263c80e8bf6a0ff0e3c72e4fab8d323eaa751c96b135a26bc866892f1d46449a7d5c6a320fe1a842758faaa14726044c1892712a2389c79e8e9a9f570cd419c910f1f56420283fcd8d066a0ce400690671d8e25944b1905f924a417629a8bdea06f26ec4d38acd1a3a364e2b68d929cbb37e42b683e71cba0d8424c8893120223340da50359302260c4ba900f8a6a388a519c96b135a28cc4d74e9592e635de6bb896897f3118422c86768fc7407485c46998016211c32c834d0a2e1a64261850d0982056c01086bf21d91966423800b17f21f8c37886eb055a07ec5068e950cb13fde00e8bb90a252fe600585e317f13fbe0838d389f3325844a68d5b126d3db64b48957134e25e44968c0f871e17225fcc00b0bd23db44238f9912d625ec4d7899f128a25641618b6306b60c6c3c88c0f0ad632943078bf89f333e640058e2d1eda3eac8874e5d9cba12c27d5c56d001a3b1c4b1893b1c5224941f38d5b0d0629da6bfc56d1afd3e667b6910f20ce00346bb4f6d80163d6c4234f6789322cca7adc6f71ffe22247cd4ef59f321b2a2cec5e7066a167463047318e6221da0d9cef5036505c60ec81709e8f139457b80409e3324d44af8ed5a13e1722769c58917fe13945cb848b21ad156e2bf855a9cb707dc7f68f670b61168642b8145083516762d0859d1e8d01f6167807c9bdb436c4564d57873a0aac6dd8a309a272ac40778d12919f00544674b2183a602f45a14847908e002c5908b3b1bda25ac00585e9001928ce80c8e22908f2c840058b3b0bd2178c4238cfd20cd211e423800b0bc625c45908b3b0bd2355a423cb2100162cec2f485e3108e396c2f485e31aae222c47c893b118a33f44a78e2906360dc451989251d5a00c2519c4ed1afa198401084c5017a389c51982ea9cb7355c4b44e57927e254c18d82c3181d2bee1f382f505e602f40e98afa9bf3406c7114d5799fa0032423c84700162c8459d85e91aae35dc0068ded8016178c59085e919f9369e1b0838f1666224c48088cd036a25d2599c407166535de4b287d512c5355e00585e316422cec2f48d0b09d633f4006888b11f223144a78e29124a389c75688589a17342c26f4cfd866a33f2423c00b0bc62c8459d90410bd2226c46a890912d2355c80d8f950fc22ca454d87f9108d355e4a18969001641e442f87151b8638b44964cfd9a420b3451086891a72161c86d4b21935226cc0058cfd0bd22c844da90531aae41ec85a88529aaf414c83d885f0e2a241c81045f58bea21da590c00b0bc633f44da897d202e1cbc42c880718222c8485e89a112da244465c90990369344e76a84d103fe1f8418782c10fa1342e26e88a917fd33f600586f50dce191c81286eb19bf0e747cb8fdf20bd30e628b8b1e980f18a467e4bff8a123d6c2894b83814612641b086ad0d76) (q (ReplayFast.packedGroup 6 0x25ac24c8da5135a1bc45778ca3135130ee1cd8c1a8447005400c822298371bd432386e8945f32bc65189308447005c41e40eb830203ac294822312ca25c44b185a117ee25a24f1c57b116f183481f4223830228bc075852905ae088c00685e913c622dc37b8d8c916f263c45b89ba93c70b5c4f18a21801a12ae37b8cb28447060451780eb0a9e154437a82230bc61684351833b1875088e0c080eb0dea15442a78a2f058614a416b8e0309562884111898706b6395a111c529145e0b0c1ad8bf711aa3e5444d890912862cb43f087e50fd2101c18d8a6d15b61efc503871505c631345bc85bb1bf62e1414682231c2e1ca2255c98f193e269424c8647080e0f9c6ff86e917d21f8414f82a520a62b5c60d84aa9c071bd42a8854f0a5230ec161835b1c0613c443085e91da63e5449687e115b62dda769cddd0f1a20146ff4e039f8224a401783891c0537761ad82c316ee21d44904dd58dea32ca61dc2c3126a327c1ad8e030c8e30ea699c2b11ba928be0758981145e1bdc16b8aed99660032517ca2f0b43178c2d04a2f8aa2153c37b852912f228bc510893d10ea37743c98603140e1b1c5db8f4f0a02222413b8f8112f9288637b85e9144128be37b8927035232cc49e88751ca21e523aec9f310a103ae16b80eb145e06d62a785510dea32dc79b40eb8a5203ac0da875d04b3388c4c841b58a52388c4c140eb81d6153c2a882590dea18e4374827507120d846d284991202224c46681b5130d096637a86390dd218e46518f351fbe09623aec4991b4903ae35682c30d6a03aa32cc75d147d060604d89ab1a6626c42b6896f11c2229c4c6897f0cb20b5c0c08aec9d5703342594d33813626344bf849912de369404d82d71a6626da576c9b715da268a699c4f7013625bc2ba81fb1a6536063578d809c67006c719421987360862751c33d1fd513f624d84fc9d2b0b547ec4aff85aa3c421a3cff9068d17de32485f70b02018c57f86e70aaa244c2ea8a79054a180481f84551e451cae23c872a9cbb1abc7554ccb8d5241a20ebc59b03ad025604a8cca9c070c74701459d97e21672661c2c3198534b6696907a86c7102c1b141b78d6206da719c2d51fdd1d9601487648433195410c45bf9b7616fa640c553190131ae16b8c6a816b153c05a4d57855a355a549c6af152513f635584fc9c5b152c7b04b7386662dca0a7c065029d20ae4158a849bf31ab48174d358afe34d2569c21d15a507b62bf81ec9b6f122482446218af21882450c6cf20810a161e588a080b30a1402c4da585861ab47718716958f0e340d08ac69b0b18547194d778a6e357e0d085649a830e4431886dc84af14d412b4575914e23844d5897f131a25744dc907509320b0c1ad86b1071e3524433886510d62ca43af879d18a60f042b9857507f237dc51f8e3d1b1d34ce04d89b087ef18341fb4d238586313c1ad877f136d301e82c8e0a95db15ec30a85ab15da16b258fc38f166506de1c78c6f036e2a42588cf99134d026e04d86f70d32301c58f45a18dee2c4430f85a10d8e15f4444828104fa2c9c8038676980f146c28e8889114a1b244ecc27d0e0319dc24084968b43301c30f870081671d5c09d409b81660cd404d44d18a063cf4039409b8166026c34c81e909a21bd42d044d18d32026c0f484d10d4213ac4ec83c5878a143c4b88f191301143e287897c93b31b9c37590251b6d168669189711302257c4dd9031213e16820e1c4df0af6183434485ad016e070c4ec4d23816613447168339078a3b1c002850f12c50f16699898281671a6426886a709d602cc268809b0d321a9c27583c51a4607a4699850f1e3225c2287cd331c4e143c42f4d3392c226ec4b98df9126d348e34c8bb58dea1a8a5d0d05f06b235325c1d09d13692cbe0fa84ba942b12945d0488383de34ca0f4c1e90af618342d585ad20de220a268c4d11302263c4b88a15137640748208d5e942b134459d89b289a31a6404d8a15176a134419a82cd0d4e13c481a898b1a3a1a64597857d0afe348c35d8b831dfd348e68e8a4e965f126468e8b2f1e912ed62bd860d0b5616b483781f703de3d7a5c1c35901ae0bd250ac4d1145e026c34c8a14945f25944b98e270a6a21645948f56942b40d468e8e2710a6298450a857b1e912856713885314c2347450a895313220b0c1c790652166330c316860d145d2856713885314c221643eb8d1d179e0f5c2d5860d1e9107a62bd860d0b5616b483781f303d23d7a268c6991769060620384990d5a38fc50a885907b21f5c5948bc31bfe13440c08b82976b218437a8bb49a2342744be4d0b83de287a576d06f054f0a9c0e085fe94430d0c35140b3859a02cc128c2510a190f1604d897d0af60f1434482d305aa20f250aca151c7d1f564c48959128a1f5449748c39676262a3eac49907730c841dc47a398223ab458681d31a450946289828708a63da4794852682b725ac4bd89591bf224ba04dc09b0dea409450b825101361bd434c86a3066a026c37a86eb204a285c32386990d462cec39788590fae25f419d839d1dd2310c65740eb8e5e2164688875e813703ac0ad809b063238b4751409b81d6026c4b889811376427c19a895f206216862e483431269026e0ad80eb0b42347419a809b1c7e21643eb87a312c2419c6218343126d1e8e68e8e3f10be1c5418c907f129e) (ReplayFast.packedGroup 6 0xc6c4904a2f858625b250ac54f0aa200624e0c3c9214d0f365c281d9142909d62768df301ca0d0456a84ed0682270401086a6836b32cc1e686390dd20e2459d8551204a0d3413a839b19fa35f479a81b51fbe28bc64f80151ce2233c774831d1cf61ea401a87eb03be3ab43d743cd879a153c61c86e7090e144c09886eb07121a6443c896d1366256c7428df8879b30ec66f86eb079a154484a4f1187de373c34f80e895fb153c57e4ee38bba3b8a50fc4151c050fce50f8dcf03f201a41f94eff842a0ce46418cdc9deb3ee4456464d8c9a18020a2c5130a12057c0a24ee38c7e3e0a769c21d0b06173a740c90b008a20d661188349cfb05840d64e5b8ca6103c2e64b6796ce005a726c489091a173271bce03122628642e74043808601142e84bbd890e120c5de4e1b930625844a689370772269a701c5d1055617326ffc487090617326d3c5cf091617426d2c57d0afe02126adc01f1b9d338e3ea899e82b7056c2d5845500d52dde0ba83b082b716bc14185aa81372ddc0ad854b013532961118e71195e39bc6ad88ce97a3228c46e891113d523b644d88d5121227aa397c045008213920b8ca9102e20d3a33ac10106762f446e445a1873e43aa2bac2bb04220922287d127135914165d387c889b326b471b89a482b7056c7ad8b77013615342a48529066a143c2ba905709b2405c2d0891b03a6141485689b48a0b219c432880715361cbc28245a189d62dca26cc2cd066a178c44186a709b234e22bacb77013615242a687ff0a1f17a453584d9194907a62f4808e82b72ddc0ad81e90a1e17a46d241e982b607a404d852916ee1bdc2558cb10e4e3db482b90ad001a219c4b1894f0cea24ea0adc1e916ee026c2a685490b4215d48188b7711ce338c0ad8f6d11da3b1a2bac54d0a9217a419c85750d4d168637b860f1b221b24444850104ee053c2ff839f121636ec87c41e996ee178c2d081e91b4a143e8188b7711ce143c671c4eb19c5369604783c49b1f19dc33682a1057d32466488ef09a270d044f84d119766248a671cb7302020cec71980ec994b29f44898ab08e4f25cc4c1896105862c422bac4d90e4e0c4c18a868705a60b541cf82a5055a15d40414c8b8672338a627c5131c9a14325f6cf9309c92f7e2a4854d1cf92d2e0808b4a97a3244c1894ba18082010c1894afb8ada2bea5bbc68b01d52d160fa901e949b1bd45f04a3d893228f251fc1a9126d28ce03281f710f527ce29a84991de22f7c42c885d0fae2ca462989f3044a0f046bb87ef18e928a61ec8f72944326ec49b8c4f0cfa2cd237dc3390df523de2f18076834b06942b2467583be201c3eb8e1a8aeb10ec30042518bc621e20c0c6ad0d6226ea075c18112de03ac4c689b9135625fc24c86b1071e322a075c18101d6257433a818101d6257412889b70a671bcc7ff88891dea2eba128c0eb030225fc4b7898d12ba26ac35a86ad083a140c29485330a6e21643eb8c1117962f3c5e182cb07ae02f41f389a304a22454453898d12fe0cc44a48407149901de2bd807684a30b0482f8e5b070e0574128424f83322ac20c0c0eb0302256404d8f5b1466153c2a88574830306042b580eb049e31844a7424f830203ac12746758ad6318212cc67906c21aec42c8b291bfd093e2b6856b013614a41278d25198e09647ad86750bc60cd41668ec111063dbc10f4675934a388c4d342598cea1684376424f8136153c2a885750ad61bb44ad824f1cdd060604d852901d606044bd898912d6256412c8d25135e331c6a4886716522f441e0425992f625ac04d85291312256420e89ad0de22d144d44181813603ac0c0894f066a25944b190271eb625c40da8d2512e634746638ab101de0f043f08a6d15362e843e8418181d609640c047ffa13a33f23f1ca6d15361f445f6905e883b1264356850310b221743eb8b290ebe314c55a8bcf1786089451482cb059237dc2b286fd03521cdc06742598136107412c8f5b144109666928cc70a5219d455880ef04b2263c4dd909f0ffe1ac447b4259866a1ab412c8499080e344a33ac7e312c1107604d85510a9e10742bacc3b1b76242c518441d9cde3ba460d418181d625440c08f5b206906060c08d1112f1060604d85510a9e088c2c6897d073633dc67e40eb81d626ac33a89b10ada268c2b5896f12fe26340c0852905ae13dc2ba854f0aa232b43288a3f12de10744db4a3f8c2a42348698fc70ef220e245bc3371fb919d6075897f131a25bc0c084f705ae15d424c8da5136e32b432386f313620f561ea802e878728d46ff41bd96ee24b2075c1810a5213dc07586790cfe1a0433a88d912f6227c4c4896b1b4e0d6c45b89af219a3524596886710ca2ca43ce83c109960d441a783c31c7a28fc0de8d8e916f15ac2a785510de22bbc652899f116e26a2652cca31949369e33a898912f614a44d6841d12d519d62b682d70cea25a44b681e98bc607a2527c1c10bf519d633a856d0cfe19e416b8a4f0b421bdc659910e949f0b5c00685e91b4e07a452787171365369e4d28da7134d22de30a8651207e1ba220ec67f0cf20b5c71f8e8110b21f5c594841d099519d62a8854f0ada30ec45b445b8cea116c33748b78dea005400c8017106a09d4400424f916e306a075c18101d626244bd849912d614a4701824f135d395e4328d489c0726242a8854f12f6))) (q (ReplayFast.packedGroup 6 0x18e467280b5037636f20adce5b0c7204440ad86ee827f2a14284850d086604fc4ef90be82b7396c31c80b5036a002c0bd839d02b505ee2bd860d07ee2da42d685fb0ce2070415d884e82b7056c72d8111016a05ec346884310922a6c3df81c30872051420c848f092238fc83c86ad129e25942038a8d1bae164421141c38d1a210c54d80b5036a002c72d811103f618e40d785191efe277c6f28f4d1cb618e408881bb0ddd06be54290a7035d06ee415829f214e097428c851513be2bf20bdc15b016a256472c896a82b706d472d811103f602d40058639135a263c203868d1092281c0ad808702f615ec3068a4f0b5905ee72d811103f602d44d689a5161a05ec0ff8e5b022218e428990330876184c6f28e95010105ee72d81110c720644377415b836a396c08881fb016a26b4346884b18a62124503884315b625c4005863902b626942bd860d07ee2da42d685fb193e3c4c427415b83f6101c47289190d9e31a458681ff0532056c64f84650c6a20b46bb807882b7257c5c481d321160aec1228243066e012a088c1b51cb6153c31c80b50016044465689ab12de232c4db85010a961544294815b013a0f5c0bd84ef06d620e40dd857b18f906ee64a83f50bfa115c5f6415b801626ac4c6840712de106c4ae815b07ae25bc4d5800b02f606ec42d88be837728043df8423092219c4789829d0f361c4a0bdc6030c1a41444d18a011b35056e16186ad131a101c48a88e1114e215c1aa89a30ada2fa4283860302b641445008ba482b7180c4ef9051029228042ca81e10799044605a8e5b036a152c465854f0c72002c0ad83d70222154429481c304de1a34421884902f62a6c3df8f37121636ec7e08c87080e180c2118491059a0c5c371866c82f706d42a5852910862a6c56b8e5b0a9e154405a88cb02b60f5c08881c304de05ec31c800b0a0206ec6438d9b213a25a2137c98f193e101c669868d01de212484e82cd0736281c4d2831703fe2c320e1c68d119602d44d68e5b036a152c2a78639001614044b5855115de05ec08888431536321c0ddc60306d6020c16880df098613cc1cd80f915ed05ee72d88b30223056c1eb8e5b0a9e18e405a81b500161404465854b08361544294886302f604440dd80171cde2d444218a9b1e9906ee34688490f7e3bbc42687151096314c4218adb153606ec1448dd10386224c466896512a62eec5c4831f04de37ec38f89d10926101421141c38d1a2104402884315361af2088c91911ca263c64f897112be101c669828916a20c7c1ad82c31cca212456380a30f7e108c2128493022231d20bdc4f7113e2364486898912b226b44b581c315de27a45a886ad0c06210c420884b1592333c1b58adb0f3a20146298083171237c46e880a104de2e143ab817b0df9218e27788630c0627a4346884303762b5c6cd89a493d325644d681bb16a1056e72d854f0c7202d40da800b0a02232c2a585510a5202740ad45018a323dfc28a850113be125c331c5fd04e619c2283c36b13d1056e005815b0a0e1a3442487bf1dde212c6298841100a210c56d8a9b0836215c33181bb0c060dac4f48f37002a3f0473788cf05162eec6e887a9006a2df418f802d079927a64f4808297db0a74338450792b2141c4b54af786660c424e0c3fd08422fb245bcc211a5920ce15e81f1049516fe47381268b4b2a9c03586cd050216b215cc2b915f9056e04e84c70982431c27980e301b2056c2be857f0fe6141c4194355898e130427980e301b227b47bb85aa85070af412582830ce1070e4ac8367135906ce1cd88b6816b27042a581b319d220ac05a83550bae19a425c81c2816b27040d98581016a152c674882b0c92429c2d2851913be40fc1ce85be91d725c474c895e8b4b0974674435599d216044ed850d04ba06442d28e36836727042a581b30af218fc2eb8ce5166e23ac71b41b3938218fc672839d1382152c31f8ce5036614541aa839b0b7d0d562a5808b08262bdc1aa41b3938218fc672854b036539ee4d2895f177e252a4e0ce5b0b022704674882b016a10546118c39873a244a4e0ce5b0c9216042a785511872193476989c08c9b19242c0864d0876105461189130546018c33085fa8c9b16043268d1f054a018a475c08911d516962d280209cb706d4465876d8eda26c26fcd04f1349232e379834c8cab195410985cf1196174a6a8ca9b0f3a275454889709873153c2a88a7897ff160c72d4afd892e19c20e4d0090392173a17fc875127d06d60da82ff0a96288c75e841308222bf44fb830919d12bf65ff843f189e019c6e249c18a9e154450f48ff834e0ec2475c6ef0322313c28983cf11d5232e2c18414903f1bd46a846eb8c7e285a2c5c8b5167d0bfe0da8bbd05fe160432489f70ef2232c21d8c3b1a5d0bfe0da8bbd103e0cec19c833505fe15e42ec87791e22010a17fc81f036a2bf464a82ff0a9e154483086eb00ce145447f90f10b161a745da46eb87ea38448808a1485ff32544e090a70b0605147ef86890dd60bfc34d85d095fb0cd419d81b518721a7457e8bb51bf215447714df9836a2ed457e83bf0dd601a40328e88987306d426084c501d214545c582d5016230e42a78551002a0e6c7f04c399fee285a5dac39b1f19207e40f8bb4977b0b4c804435586aa386240fc5dd03690d561aa8bbd103d06d637a81b495ab) (q (ReplayFast.packedGroup 6 0x140a0d5cacd005e05ee326854b12e905861f389a4828b05142ee8335110505162bc85dd028a18645838335059a3bfc0b0857704b210441e4840f043a13c447385ab02f606ac4f64161849e051432d81608c9b152c6704619849e05142bc85dd146618841f7806b0b56236c073869d098e0164613424f8bba21e2111c4230c82088a0a2c5dd0af205120b0c6370af217742d58b5f0c8619047678a3307da0064473806b160e0cd416681610c9a186441f8109049d193607e864c835703f40d5864d81c2049a311c4bd2105186655784f0830f17a4535416382c6061c0d64611a1a201aa074c4e71d4a288a00ec4c501d202c400e8a2321d21382174c2e904f2260c4d387d70c22077c4a684b113062b3424d899d09de13ac49b80cb18d918463eb89a7130609e43088807144d184633f84b08c0307dc03545c196b20ad4063871e880b100420289d28b67255c4c982358936345a097c0591f4104b6166833b01ca13b43d286a7046a08fc187812d025d16462c085e11dfd157e08f8ec1060a22b2096c12d1cf9156659084b48aa31a3452e8b0c8a9f1564017855e8a97126c24c89848a67079c1068246874f0acc1c583a6864b0c941638bf48a4f074c153856b0b2d0596073834109da059409745158a16022c1508b690cd9142e2408b690ced141e24d899c8a030d0c78f44ef86723c7c04d443986e20b5c7998e27086b00bc4b343f78af618642d881f703de3d7c229806a857300bc4da427993060f9c4d341fb84ba25fa0e1c1df134103ae0fb85ac80ef36ec48582b8805f00bc07580770dd6026a0bdc019143d04161e7841481d700bc07581fb07ee070c03b8f450c9e10e455589db02f605041438527020a3d520e1c3f7086a070c01782791ca5123e3ce8a9088af188c33844238af2175c2e64279873a311a075c02f00ee0fdc21a80eb0c921b9c13c83f7005e01dc21a80eb0386108a21ac3f7005e07ec21a8f450872193c03b817b13b6144c143814113be3d5213cc4390b02286c13c8d1f180a173a21ac02f03860fdc0fd8c4710563e5c1ce861083f70fdc01781fa884733a43248581073a29e21fbc3f71361107606b8a5488330e747ef801517410fde1fb850b0831106e2c288ac88330fdc4d9440b83ea16ca1fbc1c3005e3d4c5068cde879b0b341e643d5842a35e21e6c0fd15ed0dae01e80391ea223321aac03d0072319c466420f8b0a083c6d342bb87ce0ffa12ec3e7134509662bc8ef2838700bc0e141f390f607cc03541bb86ba1c7a017c0770a9e15440178a151216005400b8045037620d404d42238bb215e470141bb8aa2153c0178017142a00543f587a9006a152c7e08077044614a465681bb15de0aec64f8f3704b2097420e42bb805e153c2a881bb15de32b400b8a15002a1fac3d480350a963f0403b82230a523cdc2998e6f04bb0b0c5968b51063e0d6c421884110962134563877f14da2b6c4028c530e2a0b947008deb018a102c63a80f507161d14797825c857339bc53e8e70837700bc0dd426f9216308c84b41bb942a15442a7816d802a005c740402f805e05b40dd8c1a83af00e463a41bb80ee026c2c086510a9e152c15482a518463a34300416d80ee152c15d82b901d609bc03b854b057603ac34680770a52152c144802f057603ac15c83d507360fdc1aa884310922104425884d02da2b5c5368a9b155a20146298715007a0ff420584091c0203bc0dd87ef156a12641cd836b1bee140c07783cd19ee0b3484e894b062e269419481ff1ae2055c6f181d6879b03bc144895f079a348c6fd8c7486ab1a345f788f9118a210c420884b02da29b44028c5308162f0c7008d7706a90fde4b5850f135a21643568bef16561f5c594892f12b22f0c700833319ee02f40778fae87ab01dc2a580eb00ee3a2a15cc2b9005d0f3618c8fdd1a9d0dae24c868d108220140508e4901060ffc1eb885686ab392463a42bb8a9600bc32885510a9e160410e864d0b9d0ae632886f307a900be2a780770c8e00bc04d8c1b0dea177414f845a84df308476f402f936201dc2a5802f0a5243fa0b6c84310822a6c4028deb1dbd00be01785330ed900be2a5854f04de0e6c01789b102da377a137c5df0ca9097638f8efd0ac5090e332829d0bf5085e0c8813f827e144a0e1c647086906ee1cd821705a60c5a0dac8f51c3e23c20d7cb93124905ee04484391c31051663e8042827f120c1e78c4e822344346248f74816b11242b140779cb618e405a81110d3201dc2bd860d07ee2da42fd85ad0ce20a740e04077836a01dc72d811103f626dc31c896f016a1a644d18145011204fc0dd85191efe14544ae88bf13be125c42c86710f220af40adc875129105160da80771cb604440fd89b70c7225bc05a869902b614647bf851513be05ec21c81450bfa25741268f450712330a0bdc2b91ca5056e72d8111035d02e64c78b0f134901de0888e5b016a06d431c800b02b606ec0bd857b0c1a0fdc03b8a331a1216b42fd8d27206602e40e041bb811204fc28c8f7f0a2a277c6f284970ce209cc13e827b13ce41c4040417b82b6396c31c8111035e14647bf89df038605166f2808b0872051404285fd1a5e037c0e085c082b702d40da800b1cb618e4088817b02b633944158243082e06ec0ca8a56848718e44ed84390a323dfc71689df08fa198a0ddce5b0222) (ReplayFast.packedGroup 6 0x54773403f8032005400b814b0f1e425a01ac01700320054022890b007e233c09b8aef030a0bb403b8135106e006400b80150e2200447298691109a1c544218adb1e5e1e7416b802f15d2088401a85b502da12843f9828b0d660d6c54887d105ca02940f2416d8022394c00b8019002a05b441e80451b763f0412dcdbd16a6399a09bc5db026d01de11080110ea6394a01fc135106e00bc57482210022394c01f8c9f00ee1aac59542458c1e425a01fc017003200540b6883d026a20dc0088e530b1a0bb40178ae9007e242c3798fa3116239bc1ac8f7d063e1c4412d89ef0a3e09f412286910bbe416c420884d1cca2bbc4028715017a0f7468a8fc11e5a32ba12dc135106e1bcc3bf416d826a20dc0178ae90936004472982ed0442006400b8015006a36ec48587f300ee29f4359831f0e220d6c3488843109a2b6c3e8871505160b94797816d018a096a176c0111ca6006400b801505da3b3464f42ed80220e241108e531b76006400b890b002a1fcc18a8077062e0cdc388835b0296401212dc1e515dd088e250853d09f2318c2654185844201da09ac1850446219c564813484471b3c36f41858032005c00a85290a6a195209bc5790ba104d6008868d1ca502fe3598135033a0e3429f80f3091e0612057c2c3094204dc07880bf1d5e02bc3ca416d803205b2008c015002e006400882ed0a9e088c59d90968447168419c88371b76242c5188e6f0032005c00a80050fe5004600b8019002a20f43cd85a1067236ec4858a311cde1db465780cb063a1e847e082230136005c00c8015107a2ba424d8e711b76242c5188e6f008a004446785e307e6157412d42239ce239bc65780170032005441e80cb008a088c40080110d0632923d0c0170032005441e879b106e1db46578dbb121628c482e8e6e8f3736ec4858a311cde1db4657831d0032005c00a802f0e222ba43f98a7306b620ec40487db1f811dfe6c890968edb006400b8015067616840178ee30dea2ba457786a31afa32c42f1883d1f8214ac5fb88008ea70c7c03b472f8c3e2eba389ce2509f1197e00c8017002a1b6c56185290cab1cbc7e04651867e008a327c5e90d4d116e1668f6e8767116c1d9827e8c332c5c59a419789b6065c701460993ee265a2cfc341059a30fc6e4818b1cf915de2f082cd15f23f3c77f44fd8af6265a021c9c5082208542ed85791b4e0f5457f804305a6336c69a8752861730d4346405980b205ac2c3845d07960c2c035447187de131c02c85b080af2a6c53686ab09363ccc35b84b104e205542268057104629b424d84b1089a0f9c30440098d56002405284fd1c9e11c4216454b9b7e21aa292c4ed02ca09d47f38df308ba1492282c33500450ece24b8069057d0c164da802f132d093e5348564839314bc7114023828a177440f8b99004614141278d430abe344c025854b060a14bc49581c912cd0c164ce89730936193c281424f903e093c2cf89b5049e167c5cc8305136506ee1af81ba860b05145cc80230bba093c2cf8d2d10a6298442c87d71142207c2828d130096152c2bb892512d206a463680bd07660c122cfc5dd0c310c1636c82cd07122ac466e8ec1060a19421d9c62d0daa0ecc1ac82f50d0e0b3c1688fb28767353442f871507660ec4158832716d624ea2bbcb99114217740a2881f0046141429c853b049e344c025854b09ee140c1c7836110b2214c42e87d714c2291c6298093039222e449683e7096212dc6378683093e0d446e3834e839305145cc80230bba140c42f871510a6298442c87d706c20e3c40f8d130096152c0d48dc307660ac41668b6b128631b463780bd0c5a22b420d81c88a97260c4c08963124e140c1c7836109a206a442f83270e2a24f41d982151db9093e40f80230a0a093c2cf8982849f207c5cc8505203a34740a2802305ae15dc086824f203614ec29c85351202233476f89650a960f9c42c8853071e0d84341849f0fae29845238c6f06a20d3c25b814d052a35522bbcde7004613c22afc9bb0a5e266a282cb99004617742af8505130225d468989270352159473f87f68a0b177440f8b990abe15dc28289911a2624dc0d485650f421fda282c5dd1732157c32a8a6d0fae1fdc42c8edf1a26141232ac5dd103e2e642af85770caa388c4b246558bba051440f8b990046157c2bb86a91a26197c25b8655017a219454d86bb06b20bd416782d11a5a3f4c237465f87ce24b477c90788cab344c25b80bd0db60e241668ab119ba3b0446b83051de915de4dd898f1a2624d40d485650fea29846a489708abf05145cc80230bba157c4c08161179e1f4c40285771bd5157e26481450046207c12781451bce1954354865f10a629845618389059a2ac466e855e8d7b37ac65f8bce8cbf17740a280231a5a11bc1fe8e23099225a44b1902713f119566f38023099213c2011c6551736012c6f384e70bba1a8c5cc881f059a3f1477f8215185a0e242c08583049203bc01190230cbe174c1fe8db7027e350c4da8a4b131519de19386638352011c2b287f90e9e0174590811c8cab17740a286550b06318232ac8b5167e22d486780428ca322b40588ef48c3311bc20886188c9f260c42c87d70c9b09e425846198bba11bc2c08d2118fa01122bbc3fd08de26ca2a5c98712ea305c76f440f8a6a2b0c51a8dea849f09e44b99013162e)))) (q (q (ReplayFast.packedGroup 6 0x3a6a0dac95509362542099c23912a5040e09986f70d421a8c25581031f3606d419d84f10a16202439341b58dee040c7cd84ab0b5a183c81c41338dee1a8435184ab0b5a040c36583591f36183c301850b069a139c27681b5213204ca0e7c38f12cd06d625586f702061a8c2d686a109ce0d3418c86270c1e180c28581b51326362c4c389a7094232dc15f85b3076618b431f9017181a267a0dac34d036a073c4a0894d127e14ac2508cb7057e16cc1d9862d0c7e30344a241cf869a3e6c0e7896112aa254c6b48cb709420afc2d983b30c5a18fc6068958839f0d34365835903be073c5b88b54839f25cc4b28967196e165415f88030b6620141d983dd1ac106d62b59017136a32dc31f8c4b1c9a0eca099c6cf1a8604cc41d86da82670c64433886510da1d3c3ce8715004a06d409988bb12d106d6688894e82670d2c0da8791100e20ec7658e2903b207840ef81cf05860d4402288bd07ca0f6c09940bb81760202081c6f70d460ce4081483f8dd20664373483d8022153c3238a168b673434506448f891e16cc4bc4103907a1bdc2d6862713de222428586031b1a040c341883f1012386c887886310b60b0c4b183b9124920fe2d686270dee363435089ef09e120364b982c312c1040e2d686270dee1a8c6c6883d06321a844f7880d09e101060818040901b189c4f788890a16183c30188091eda20fc43188571019218e49c893b1242303c49e480d901a216a42bc67f10ae25f242dc95512a2248c29783e71d722e9a406c1df0b2a202c4068a7b0f2e00fc5ae485792b6251c0ef8a75126120fe5888982907b1bdc43c483b92da1acc4cb45078a0e260a380c33f05e916b637b86c70d9205ac2d689d900d516b637b816b00d211646c78be10701142e37b85e30c3e142c35186c70d9205ac13e806b08ba1164593823b1b1d142e30f85e30dee1b1c5fc870087ef142c1fb85ac90730ab418b48379af621c241ac13718e920c67608c7b146120b629e8d488a97152c6a4482b99aa328c412c8310021208e4a98d690a6a200601789608fe7007c2bf8d0a8fd706642a747db8bce2f1228ac6c71b0e1b221fbc51504f60afa168c2bf0ce10b3e16782d101010386070833305e9003e30a8ced1472003c0b583f681b7036c04040eb8c5603aa3e5c48d0a9d180630082f28f5314d40778a4a8f4315ec3068dac8f371784047405d83a6017207cc2150bbe3374616819519063f2c7dd85850ba6041c07c8fb700960a0c0fe82468eff0cdc7ea4377803e161459c428f8bd20c740868221095a247447488af09560ce44dd804b0d4e2d5c1b881a906ee269c25c89af080e1e8c3d787f910b234541db8f1b1aee3b6c14787290f0630da25cc28b13690dde65981a9095626ec1b884ad0bd20ce43538b57021a012c18e83771d66092c12389af0562199415e820d076e2c9c2d687af09720fc41f7857b165201ac04083dd133a05047fe43779376074c1bb897281a7046c08e80a301a517466d385d1167241846ad463b8c7618f4008476d895a026c4ce89af1322350c3b68bf7134d1db619d891d115e101c1ee8a3d0fc2178c35186f700ae26ea3aec983013626bc00c89911a862fdc71543df8dfe0f7c38f47538bf6121c2ff47118d3a137a36fc08920f91a7e4eb8c2c8cbf1fe43fb87d715363cc45e48f328cab119c3e545b38b6624b22f7c0cb03522d3425b45d595ae29b43ae45a78aaa00422d0c60f132d146628c809a81bb0374040459d9a36020208fc2cd066a34e40438195043e3b02058c883059a2d0c2ce8d39023e02c486d8ca902b20fbc2d7459d8af22d6c2d6845f1a5515ce275869f09ce176448d85a70b390e5631883950db114fe7498cea89bb15cc6ec445597ae26da0cbc4e1032e1372176c58108aa3c8c176448f934e14bc4c943f39fa617540428912830b13d426f40858332326a041c4a103090206040808501060042176c5ef0b990a2e10a85df048909be32186410021096e29e899a848b16047534239925224fc4ba83b9130d07961998dc8837b062451a8884830b14f4598818882db0764003841f05c605546b7414b8f6a214a021c3d5008608544e28a19032a0c4c2088fe4826f1b5c14d86da826b0ce44a3404d873a004201fc2d706b60b8c01f8ddd104901160268940807f06f44bc40199a26167c5ea823911cd005e2978d48802b0df43644011826a20dc00b8019002a0114008826f15dd004600c8017002a00fc41b89bf0032005400b803f106e004435887f2806b02d425840118022394c01a8e71065200fc41b86971082298432f403f9b7600bc57480111ca6006400b8015026e1a4c421803f09423f0424d883d008a16d412d4137806a39c400883291ca500fe09b8019002e005401f88010ada00bc574814b1cde1c443e886b30fe5052e12280351ce200447298c85109a1c542da82cd002e00d46dd8d39066632bc4858317071200447298e71065227945db40778c2a15ec63b403f8022394c01a8e71002e006400a803f107a1a3403b883b0652213438a802f15d2126c2da8dbb121631fc1eb814b059a0c5c69c8389066632bc0d483b10de629920a5c0170032005401f883d0022394c346884300ee20ec0178ae90fe61acc56d849b1cde0a2c38881d30fa215ac2d88615212d00fe01f8137993e01de0088e530d1a210c54d8019002e) (q (ReplayFast.packedGroup 6 0x9ec0fe43c588b200fc01783c4891f1a1c66e44598ca2026a20cc3391e3d0f9610a85d287b7059c14082f107010d3641d802f20ad0c8669489b28603178c43042b59a762cd2116c93714422c5c5c04209992224aa081c935020626020dac1b515aa248a0dac31d064e24e2081c95f12960ee44d240c78aa63b5a057c8d31c7d018e05e8a54808b16040318649193206642a7906b186500fe01f834d020617742f486f7008a13244048cb1015e0cd457282cd1c66139c5ab89dd12ee24f44b18927116a1abc0e9838f008e0c9c0d490450db502be37b8045196200fc063834d020617742f4850b015e139c1804179801a24ea05fc74f023502be3138962808b00fc063834d020617742f4850b0dee01144b488f9111624ec4b3896b12c625942b68d7d124a011c19380af129e38a405f85b307ca22c441e835908ca14ac0d483dd079a1f843f48ad715b61d542e28f7910b502fe02384071116231447c853d181a341c4b6862d0ede1ee4307822d1a66109a057c6f7007e3e8c4b14045807e031c1a681030bba17a428586f7008a25dc4bd89750d6612ac57284f1036a2c7c3ae4045818e0d3408185dd0bd2142c0bc80af132625044ca8955130a01143c68d7f100a362441d8b7d0a522cea057c6b302f21bdc6be80c7020617742f4850b0b5a02fc44f899f11b225144978b6312b2011c0ef83210f261e5c1ad82c3155a1a140579001045a15c470382b3041102fe28581030bd2177406386b302f216b437b8d7d080e0f6c458835907ca20f42328645141a1ba4294838916fa1f843f287e90ec62b6c3e787bf140e1d5438a8eef083211644ab8943008e0c8405f81a91882109c1d6849505660ad44764459880e15b458684591272221c023832703522e8c08e811b01461c9a22cc2c30ec11066496892110ea248a1f2c407107e0e7431686391ea6405c2948a4487b7040c2f4817900190f36203880f16f905e637b8fa282670c441878b610036087a01fc17902061bdc65b803f1e822834026403f82f21bdc1e68809095a031c08185dd0bd2142c29484f115ca00fc09943cd82f2202425680c7069a040c2ee85e90a161bdc1e6833b07ca1064307883b07b510661a686f70d92332428a43db87b616b21f2c34d0206177428586f70ad6405c6c8860f0c7235b42fc43db996e0f6c20383e50c5a1b9c2948be917ee255c161896887cb39e4398852905823d045068f9708310f6e4ac899f128a25ac18d8ca0879b05e425681b58dee3ffc7cd834110120d3408185e9059a32dc36282bf0a2a11643398645107a355c1e64179895a031c1a681030bba1bdc0bc81b507b626544ce81cf1a8e0f943ba8b3313090f961a68967133a040c2ee89950bd225041f384ad018e24ac1938335059a246c57d81d306b229448058bb287b712b40bc81030bba17a428583db0f2a0f6c0bc84ad0dee13c457243db8206177437b81790eea12b40da834d1a861db42568a950fa6298440280171ead06d6063834d0206177428586f71326267c4d390a90d5e06d46588b33130d06d62858969069a264c08185e9128617744968047128624b41938335059a246c0e983e482f312b41a6850b0dee05e4658848f0dee05e465880c7069a040c2ee85e907b606d44a08955077224aa1edc959128a0ee449741b58a16040c06385e9095a1bdc0bc8cb11c360f9c0da8939124214bc2f741b58a16040c06385e9095a1bdc0bc8cb11c3606d4491852f17b22a520dac3e703be29444058a7b152905e625680c7069a040c2ee85e90a1606d40bc8961134e25344d7827903be15b453b41b5932626144a0899512aa0f9c0ef8a511006350c72541798206177425680c7069a17a428586af1a8605e444d88d51212255c4a1899f130e3e5420387e10fca2ccc1b18b2d147a29b456d87bf07220e4c0628ff316f228a44e8417987ce12c43e987d9100a28043df836b0d423bbc0da8bf702f204343ea41b593122fac4a941798d5e0f9c25887d30f6a393c4028a611e42221471e8179106900fe67184ad16fa1f8456d8bf712ae25a449682c3063a00fa063c1030bba0d341ed850b0bd205ec37b8cb1018e06d43cac335059a246c7198bcd1de90f9600b81a92089031e1a683db0dee05ec65887950206142c43185e910ae1a0c33f832103be031c5138a671829031e08185e9069a0f6c42b86f702f632c43ca85dd1112142c43188090a0e1a0c33f897711fa223c0ef8321008e1ad429781a90aca1fe4403874f0f2230742cb811d189a0f9406348bb8c1e17ea063c0c71bc522d629789769113265424d897a90c7264c24d897890af250424d893c8f2b249c24d892a87b70f6c27386f70a16040c2ee8d7d15ca0c0600e86a501d20c044588689199238421edc6f71f461bdc6be867f069a040c2ee85e90a16215c4498987130a2404466893f1312259449489530636011c0ef887503521e4c3ca8a01155a2b3c2cb9001045a04741f28201056a031c1ed48578942128c25289931282225c4aa892b120a259c4ca831b10ea011c0d487930f2a2ab43df8acf10ad216e393811a90af046c8008e170e4f03cc62b46a1927e2df44a2462792ee1acc25545b392c2269c4b9894d135e36246bf45ad930e25944a9893f1afe2622255c97912c624f44bd8d7f12a10d3608185dd0dee0d3404d43db9a061c8211cc87515c6) (ReplayFast.packedGroup 6 0x139c2b289650a6a14ac21a475d807e19dc4a7843912e1059600c812b86762e6a07ec12b02ca30f407e81ac8e4f0cd4166830f1462065478546778a0a00621d1c195003507e6690808081db06fc0fc4075859e1a22031c4eb01d900c603184b2803300c404d896712c600fc4b8878d0032178c33b88790dea25cc29780750fa629b43eb8a610fee216436d83a30ac919de01889630136259c01f89710f1a00642f1896b129e38fc15a885901962ca449283dd067627c44b243a387463cca28cc3ef0ef100c601882cd0ced00c600c896b007e25c43c6803109da139c4928965035204cc28c8434806300fc4b8894f0f1a00642f1872712760c6c43086a712e60cec4928047035214644b2801d01d203bc08d874f006114660d485350a311cae08380e88e4f00642f386770d0e037c1f785ab0c1a25b233bc0190f1e25b22d6c45b14aa220c2a2c57d010114662b287f70fea2a6c5308ef1215a42744a740198032375400c875d0dea35f400c802f12ce00fc4b8875d127625ac49283270352011c099896509ce146429485650ff21d3c08d811d01de02f407484c48a332cec5118d2d01de02fe05f8858826714ac5f383dc825f16b40978cec815b2ca460884cb09a62c340568726803300644b2803f0f1a25c44b589730eba25a42b6888b11f2231409984ed124a012c29a84070bea211431883951652304426584d31be22c3405680ef01e607fc62b8a311276253c2f483390f450e5642c90e7029f14d44338d950e561ca2099c519003225944b9896b0a6a00fc3c6897112d24464099896709420e5419a82cd1666323c1e64133844225ac3ae89730032259401f878d12e2053c13a8335059a2c1c4238d25198e04ca0a7c9692232088444588f9118a253c7148abd0f260c6c302814f0f22335c61482ea829f14d442c886706f21514395813713d5006601f896b0eba053c4b384e70032146622c893a803325c44b9852f12d244641ca8335059a006433b8924872b08844b889690f1a23e4462894f1c522af471f87930636013c42c88530c0a1a0c16382c50f22335c3da85b305d5053e4b6875d09ce0e542c3843b21e214647bf8a49029e18ec5ef810914450e563ae8e9109ce0e540838a230a92105a3aec9630136259c3ae89730f36249429781a90aca1fe43eb80748f371e6c27581e901d91e6e3ae897312d6026c4b1896712d21e6c4b2475d92d2026c4b38963007e1e3437a83e7093625ac54484b10c061f4c4b688050f6a2cec31c85290dd213e47ab842b20e61d723eac52b17ed1e6e29e8bf6801300244b8479784ea026a3cac58112d91e4e53789d4822b076408a8ec28f1b25c40c0802f11a51dfe33d8b8e8ef3037c3444435886a25ca3b7c47905221ca2313c5810c4d1db616782f88013222c24d84b30d561aec0aa84b10d6e113447c8271170a1f143ab84f9077a002203ac49b09620f5c1f3896911ee25b2004c49b0d5613ec27c8009027201d4216475d8aa6155479b4731a196400a395c3931999082e29d820a8def14ec5f9405794da015c79841158cf619fc341811487b3381c2ca859303b20f7a1e6c56d07990d2e24d804710b221743eb874f0696314c79884b1033e02f406083d905ee315c65545b3804e16ca324cdf50e5503b61f980ec8ab7037c5ba441d8a6a292a1cac0df21910b561678dec85431ac41ca42438542090a0f2c2d31695038616680e082b30b340f2410b8c92302a06fc2d30215020606f8080827b04f40404107820e020206ac0d50101036606c808081af035c04040b7816e0202085c2d50101028605080808037006c085407d859a01f42aa85531226056203ec2cd00fa30e40acc31111ae0564630407d80fa041c6d28c6080fb1074044807d059a137c7df8d39149a13d220ec2cd03ca04045ea839d07363f6c6878fbf0ab6087c20e80808d97210440290b88d43266c295898e8d0b139c37d4675817a3cc2321c1a91269167663e859c8c4f1de474880808787235c4878080828305040404181830234744b841cb8d0e0c4c0e58d3881db040419d88e71c66167c07641898a7a0f0c0c4461981ca423a2f7c10101d1178627686a68b6713ec27c814d077a27822d6c6cb0a422dba28ac619179d142e2ec8d8c809f013c17143f3867613ac44c89c70826142c0cc83f30d0e19d2285c8d70a150fce27589c7082622640cc867514320b4c16a83f28a173f4c26d8cda812f16d4017809b08b2139c04b898a88b30ce43274097936a116401f89a1136617a480b82130c5e18c404b895b0a2a0264498409788b2101c318862f007e26844d990170426088413a850b21ce025c2dd81ff1062300463e40978a6a0d345038c1110d2333c04b4515880e14d4110834d0a160de4762809710ce201c5948ba509a603cc5e840979146244446e8535069a2b0c04b880716522e94269817f17a1142e29a834d10b2214c5948c1114c2134c2dd8ac301de04d40ff8c1e8a03139c0f4801d091f139c0c344598ca2084c10bc21706ef106402584e70bc20dda1e2c5e10672116210bc4ed0a01084e1e2834301361784017850b0426085c584839f091d084e2f0808b04263c742e985830f361052285c3c50136190c137821786861784017821501fa1dfc34f8cc7042d12ae2f08339177a012c22cceb308b22daa1bbc339042a3acc5b5837708b3))) (q (ReplayFast.packedGroup 6 0x1cc65c8aa0843b0ccc76c4073804226c4009832b063e24c44ad889900e63f9a107c0211362083c550832b063e24c45b9895a841f00bc4da827106ea0dc44ad8b731262054400980211362405c19586971092281c24290bd109a1c544258acf1082298442188a300b624444d0871f0e6210e43c28393033a1b6c51683b4812f2fec35d4073964a271a010c02100e6200a010c021132e025c4c5834d02a2228c27384eb12fa24c40d4843512b60b3419a865f0aca024c297852d136a29344a38189069634b2039c021132e025c4c582cd066a2b940c386f5128e062447389b50b3e14bc33189308043025c4c58013005e026c4da84e7004214042628947031202f41078b73126206a4023811d0e9e1ebc0398018841f004c280875c829f139c19d8335003904b627386a7160e0cec00e4021812e262c009809b09ce180c010802f08b22c1c3ae409782a2101c1a68013202e1fbc4ad8335012e265c250805f02661f840d487e3126225f4056c0fd025a239a04bc20f0fde256c0a88407069a004c80b88a3005e026c13a89b51262237448889a10c0e17d44228631012e053c4a387bd015a011c5d1420f8a6a14ac18241738a5605ca0e1c49b0fc505ce421884110962a6c4028c530d7609c40b941778aa6169a0b9c7cf0942133c40a856501261f4427d817301562e141a48fe282a3004c4d4413f952a268207cc4ed15cd004e09f898b02a226d40098189101218cc4d8405b8c0a2682009c13f00b6177c00983e50d0e160c20a87eb0a0a0ce407c4151827e262c02d8603005e265c0a8839d073600443b989b1101e177c1f2820f07fa2b7a0a8c6030ee6054429486b5005e265c190813f131626c45f78b2b1262256c16683331f8a0c440c480ef0d2a1a4a0a8c05b0ddd04fe02d81c30822037c09f8151136a1bbc10c8c8082a3070c20880df027e05440848317042a251c2e383fd00b6202406f8109062e07fc18883190c0626c43498849155a1efc0bb893102b2256c635896c82ef011c115887d084d05460bb86a9027e070c20880df08260ff45698011062e0c3c14480ef0e32040418c85dd0bbe24c44d88947008e1a4c19688491082212c3df8a61159e109c08d8e7508961ccc0a841778d5204fc0e1841101be104c1fe821d15a6004418b830f051203bc38c8101063217742ef89311362251c0238693065a2124420884b0f7e29845678427158a1b6c08d844b02ee05460a886bc843b20244d881c30822037c09f810906220c64320413f9062070c35a8413043a00441ce805b027e08541d988090df104fe0e18413043a00441ce89b5202a06440cc81090712104406f8313063204fc4cb852f0f2908760e1841101be016c30186b5043a0e6c14f84db10621c6433783130e221be2418c5df101e17744d844db83860e6c4da9015043a0e2420880df0a52136c18983190f2b2afc40489b08387016c41889b10a0a17744ad85cd03861e52418c05b07ca203e0c4864087cb177c1f2480b8bee1a4a2e5c6871df5016e31f89b5101226c4137805b1316042480a862d101e202c4ad8af903121a4c63c8841132e298454786d90b962e52407c10901be10445478c79132d202e40489b10c7e405459548098a0a200e4ad87ef8386006202dc05b0a0a18fc4da862d175a219454d8b4080b718fc4da862d00b626c23f5c9b1041e19063f58690841f19040c4832b063e083c009893112b6160c8508af88fd7210c54d8d2c8fab09bc48985d28f47128448184ca890315342a4801086cf19bc240865683871e8c0c4894706ce0b0c1a681c3009d1e8e2f487eb136a403c4c587d5132e1e8c10947eb805e265c1b382c30faa1fac4c547d583d21f5418e89308fd700bc4cb8f3310b20d34250875f0ad6405c31f80128fab17a40f4893114e625f43d1c4e71f511e6e37a800c8ee7177437a8bb50c7e1bac552866d073a11fc771475d801a006238cc411082604245b381068d3f0cdc080869f185a104406f46338a6a1aa4348884110962b245308c530fde333c6e880c30d521a444208a610dae04dc36d8ac90d7a05fc66989a10c0e228c31946bd9342181c5e845478a8e3a5a33bc9810eea263c3508bf6831326844a3867706320ca418d89b112b6008c47386bd071206244be80fd81ca13b407e4189935212b404d89970e321bd44da859f0312262a38cc7750faa262a35ec9a9202e0b34760815903fe262c20385bb10222b5c53686bd03a63b941408a271db225f235ec2cd05ee186405e809b12fa05ec7104677928e0c9c49845f794c62a4a2e0c5630aca112c5c840a7814e3402214c7730c5e3c92024c3e70cfe1fb45bf81df03c2076439f8719170a112c25b8429019601222a1c68d153a0de2255c1d90b2d12163178a5288d7150c1c986da887318c4736870c886b032c15a42b38aee12aa0d7c339008501162fb804482cb12143f54019835e24940b280190bba352a0b2c01902ca258c15984eb12ca10d44b4850b0eba1bd442c885d12e61f5c5948c530a6a1af221ac16512c60f9c5e787d710b21d72159c925035f00fc3c6897102ca258c00c8505206e253a0b2c88b11f2231433b894f02ca249418e8435127600fc4b88abd035210e442c885d10be1d3c6298715035e345415985690aca12542e0846a886b00fc00c8165124a19dc4a78971035210e442e8c530832) (q (ReplayFast.packedGroup 6 0x23403e806c811b0234174c03f11c9023604680bf8dea23a2046c00b119a16d405f88d10136139c174869b01190ba600588cd09ce2c1a05fc5e30a5e002c4668d13117201f445e9047118901f62f3807d11820cfc22d857b11b901f600588cd00fa23a434288c9007e23942f3808f192222e203ec00b119a179c04788b9007e239401b8039005e234435581a900fa230459a831d017d01f62f3808f067e07d4174807d20c5002e00588d1094200ec01c803d0a0e239429584d50fc21f943e78a07161a16ec2de88d50ad618b446e860d0d5636bc2fc45078a0e00fc47045078a0e002e01c803d005e23a400588e10a6a3342005c5b5013600bc474800b0a6a169c59487f908722e9c45c45a7805e23a429a8039007a134a005c03b007200f400588d5161a205c3b185a711a200bc474853509a5169e01e803b0016235458688170ec60f72005c00b0bc623822bbc4c906d514ce80088bc801716d4345800b0a0f234425087df044913be3498bdd044912160a080ba88a3234c359899a868700fc4cc425b84b6263a07fc17701fd08b62f48a98812708b448a80930fee00fc54d89190a0623e2196c1ed098e0fc41f78c490ed90a5e17e84c6851f2254344411b95c2046a03dc07b01bd08b660c809282af13b40ab40b1866a02c458340eb8c1a0e52051cd8501d618542d582a708a241bc4f7910c8087010c051803f0bd20a3c4c184ef0a0e0a5c1168484852f028c0218296851f028c021828f052f0d0c327428f814624dc14780a30bd22c1c021c0a3008613b449b828f0146194414b42e98bce16b214bc04309da24dc0518297051f0a3c4b04297807e010c2568b5709da24dc0d489af026626742db80a3067e012c2f482cd0b4e14cc4da8d1b0d12020438084c720863842021c2970086216401f89bb03022cd2021c0a305d2010c01f89ba852f258414b832d09e10a5e2758505052d0cb64b08983014615dc16689af01362674283803f0cc60d6419688590fae2a545028a55134d198e0518961067e2bec5a289a68087260c16b85e70672198c4f88043126e026c065850709661f5c42c82b88cc7322c14b8579138a0f543bc85c3879e196c1e485c28cbf15b44c3463391c2229c4e945f58af632222f7ca9b1de10e562c083948ba300bc46845c7859a2f5479f8dc88b6f00bc05183390bd212e404d8f7f087224dc025828f1066258217bc1f1059a0bdc68d80808b4f0ce40a285ad013515661b08aa08a8b308467544e183da2e7226dc5311abd121e2b882c90e69016626184c500b20fd2238c6870582280a196c7f10d7626ea15cc4db12e5068e00f858908e1028e196896117060cb44b0850501460cb44b081a3126e06a44c889af0266267467e82b8865b0b5c83341a38346028c01f89bb052e1774282896106e20cb442c8d4c865b258405187d705d2404c2bc83d71b9a174214bc03f1376260c4c8891d115e26bc04d899d07ba015c3f041a391ce03f43ae412d81ca0cb2051c8e7014613ac096898302af0fcc2f78c3f1132236c0c6412d814612b403140a3825a260c49b84c9129a247445788e9007e26ec0ab89a704f2121c0514157929a0c9c0d48983008e178c243874d097e047407780cb12c2141419a82cd0fe634e2051c3270352011c3a687710f5a1eec3fb81a3097e04740cf84251bd2159405180f708ea12543a287490e3e1c8c0ab82971805121e01f89bb1536140c00c412d929a24dc02384e7025a138475e80ef0a5206a425f874f1eb104b64a68937008e0ff409683d7090e03a40778501884a13fe3e18755097d136e38b8960897f06a4193811a890f04b41e48486825b04b4208848781be27dc4da412d89ce00740968cfd136904b62f1812c890b2c1c4b044718bf617fc243843c81e303cc07889d288bb020417a444b9d3a005a21cc33b0bc110d656b8a6d0ab2165a07ec34101f910562ec84fe88272f4c00643958c6e17ea159c1af05650d2e1f08596865b0c140fb8ab7098a0bd41f782ce860b0bdc18282fa8643373c2d785ab037e196c64643058d0e11c416741ed93de0df40f642fd8afe15120f6c52113de2a9c0fb81ed05f21a1c16782eb87de16c20f6c9ef03ee148455384bf0b6207b42a2415194120baa087c52b021e21c2048c2ad05f901ce41f8cb5002101b656e801880430dd4550401380da40544da802113621a344208a610026016e1c98cfe802705440369015136a210453090b70026405c4248a07090a210c54d805b1c821af2036c6b5005e265c190806d002600844d890171146016c2ab868d16560b04421884b02e6256c54d8c5313161aec049837500e624c402b897d1fd23f9c344845d1c2101ce01089b100261a344258c53159e21245038151202e016c19581a918e22fbc24985290a620c12036c013004226c40a8901700b619ec04880730d1a210c424884b1536281c5678c5300da26d40178997093625f4274893118e22fbc296832b03521aec294853106ea0c164e086bd053316ec14c85b680db004c80b8151004226c43468849140e42f44208a6110862a6c33d88a300b6121485b86bb04e20dd435e806d0726439436d420f87262dda048c67b002600844d88151202e228c4c5868d080e12844248ac9132e1efc503802f012242f443b85bb136a0a644d08485072901ce33d80211362083c4cb849b12fa) (ReplayFast.packedGroup 6 0xdea22dc00b1a051146049800b1a0d0256005809483bb002c04981dc844f024c00582268863024c61244278126316a212c0931d7510660058e34882b002c39f43f78016381a1d1c093001619221b5c00b012635ca1aac09300163822174c00b012638c2159c00b0e09096600586fe8477002c381422b80161bf2114c00b01262742112c00b01261cb20cbc09300161ca2089c00b0126044a0c5c00b01261c8a03cc00b012601e208dc0930e110466049872481ff024c39040f981261c7a03ec093170901c62038a3c80df19cc7e682be80db0c4c1d1830e807b266c4d289810936058453b401b94623b041ce801a807711443c64037859e00da01ccfad00d500de06b82f48013259c0048962804715f430b8431054d002e01b88e90016236401c802311c200f445c803b06320ca418f88bd11820854166861914fa3f5c7da81e70022428408c8bfe807700ec466803711d200bc46884a1004613bc470403d806e23a401788d100762334250802311c20cac277403b806e23a401188e100da002c46c803909d2241c10c80fe806f008c470806f117a0ca401b811b117100de01188e100de22f4194800b11b200dc01e80710af21a4c01d884903a61efc21283d70bae16ba01dc02311c200ec01b8a3a80e300e401188e1007600dc3478849155a390c11488c103a61862037c02311c200e4038806f119a30bc036406f804601bc47040718046238401c800b11b201c457c88c1063e1a3c421884114c201f445c8337185a0b0406f88c508220f241ad8e551a9223347fd88e50a7a145c468407d8046238418f811a80e3008c470806d0046238408088cd00df1a34420880500dd00e601188e1007201b645c832b023500e603e8039117a232400588d9109221043df880506d601b446a85db0d3d01b601b803d1c7100e6464802311c20d5401188e10652008c470868f00e223a400588d9007600dc421884915362ab411481d3007223047218e9f1de2239201cc07111d22314358884b159e2104530838f0db614a400588d9044200e45ea810102b20ccc10d84e51f7e062c473841101ae049a01cc037007201b2038c071117a03e4464802f11a2126c01188e10016236401d80370d2628ec42181d314da12c454a83d71e72235207cc02306522382038c119119200bc468802311c203e44608071119a126c00588d916f61a7c45c41198016177c46c40f9919200bc468849b006e00f407c8cbb096103e600588d907ae0f9c53888d480e3132403888c880fb008c03e407180460d54470406f807200f426988710a6a0892036c4bf1171008e0368023119a002c46c8037007200f403788e9005e1bd440f88d101f20c64250852b117213343f487551b2d01be0498023119a002c46c803f11ca01c4037803910de00f429a86a909a61f845948a9b0ff2219c6e88bad023223542828ccf11823b1438e4119807e239400588d9028a230472a801880db008c4668037007a232408c806d11a904660cb88c1023222e44648023119a002c46c807100de142c01f86f511ca27cc47442258ba223a20cbc00b028a236208cc023001623640868119063208940cb88d4844b13c46fe411980462334464800b11b2065c46a8119028a230208cc499006e00e406581190e9620141124197804623344648037007a01b61f384250f7220142bb4023806e00e401e802311aa065c45c822b117a01b446483e70a0101b600588d900da139c573422b832e002c15988d880db00fc036419780160fcc46c406d8016236403684e709d61a7445c881f11ca232400588d911d2141464888c080db239400588d900da106445e406d8dea23a401188d50016236428288c1007600dc80085ef0ee1008e011806d0d3a002c46c85d90af22cdc046c19708221de2036c023066a230400588d907e622e42ec80391bb623245d5874d14da310c17440238016236470785d90af200dc01e81af00da10941eb84150046196c6e6825880db002c46c81af117a17644f888b9006e00e427f400b811a01b401d803d001615ac2b688dd11aa183411585bd0c5a178c3d0866f0d4608ec1fb433f8dd21b9c81f8176801700ec01b90bd10321ddc11588d5067e14cc85e822b11aa205c3e0808d0672002c466808d00da00dc01e845a867f42f411588d5102e1f0400588cd011a01b401b803d1182109c19f845b952e38e44644427811a230485e822b11aa204456b806d001623342da833508b62a5c0e98a27119108ae40c877700162334046806d0b6a00ec01b822b11821f6c45e84270452074c22dc775066a2a5c48d442780da002c466808d0fb60c6435185730d4908ae40b8acf04562324046806d0016233401b80391962322c45c88bd019640ea115c08d00da002c6e088cc83cb32dc0bb411b806e00e40d4811a811b2384046806d007600dc01e868d10921efc5038427161a16f424888dd11aa18b430685e50cd9023604688bc817f0cdc0f2408d865201b401d8037007a1a4c4248aad0f7e281c1158b0d0b7a0ac446e88d50c5a18343398491084d01b603688d5011a2304166878f11b901b603688e1007600f42a8408d80da238401d803d063e331434788d51086212450390bd0b7a15ac31688dd0d122b6c06f88c506b618344e5847080fb1a34470406d80da235401d803d161a00fc47288111536140c462406d817e))))) (q (q (q (ReplayFast.packedGroup 6 0xc6018814500ba24d44af85790bc6023405884e7006609ba058c073137615d44c0408d80e6017449a8031028a257c277855f011a08d44c0408d8062178c2bc8b3709ce023202ec3f30063178c72f89350bc6190c018809b0d362a62018c5e300e626ec277803109ce2c1c4af844b12e100c62f180730abe13bc018894b064e011c4c0849b174e345c3fc895f059a02c419a805c8063178c03981e9126a06bc19c8a991302026c104855f09362e9c68b87f912be1f5c01845759daa006226bca551a7109fe4fb89b2843f06fc10f40739baa01cc61d8cf304fd0f2e31f86eb0d4609fa039c073131e00bc03f84a10d421bd42f485e30bba252c4d289ad21720f343f481ff0eaa006401d8d7f12be0cd451880ef077e24d47398676877f011c25f407399e61bd4063807285071bd42ee863f15ce0a0c50b80c70aaa135c3ea42838dea2a9211ec57d079616aa002c005074e1bd46a140cd818a03342d94005805e010c00c823d0bb20a0c282800510450a0e01787ff001908f611e809b0516176211ec3390d6a00bc2f4804300320e3c2948099009615d42ec8e910bce1a1c2bd8587214e0a0c4118833047a02041c38880850717a404c804b003200bc02186a905ae39541df88650c260af436c824b0c5a07041418ec90bf9179e7488019005e010c29486890ef20b34545843b104604c4697862d036d0e9e00c85d9074e14a459d887915d9145628a89888bb3262c28ac5350a56010c017807e874f0e9c6a185290bba1a621d3c529005e01fc29588c2823b011c1d3851502390c8e6c48d4712e5095629088a48347147c4f7851704aa068a13dc32304f516b619b90a10625046608c878a8a2b1d1c112427b83be29fa124c24704f609221b2c52f0a5235146d48976868701fc3468998811f0d8400c407f80fe25041a18955011e264c01f899b00320c6c1b244ef80fe00640068343811e01fc2828cfd132d082625684ef0686266c28a892b008601fc4a083270411145603f806289df26146a18343011e264c1f3899b1a3a2fdc28a89950a0a2552190cc6112a901fe659832112aa01fc4bb803f0bd21bd44cd80431de221746298099125606a419c8a991a861592268c5650fea2984266cd4900310c8603f8977091e2f8401f86f51336010c6a180c19c46006203fc07f01822f844aa40c1818224ac03f832109d61ec2190c3431336023c4c983e71fe61f5c42c8717003101fe1a1899b0dea010c03f89950ca2255477888590fae0304495808f13260f9c1f98ff280ff1bd402185e90686266c060892b011e264c44b856d00fe181c302832112aa344c4c28d4317ed0c861f38ef110b2201c3eb8a2703b21332060c0c10686266a060c6b5064225540478993112e293432880430fe226542b6807f2236181c06087f90fee1fd46088a9b14c210a42f784ef00b61b643188196818301fc303856d223606a41f386f7174e391c26884b709620304064849d00fa08ac0cb83910c62081460986d889a31f4c3eb8a6110b2134c27786310db10c86065808f13261a2c63686bd0fae21647788dd5008505963168f0682af13ac37d88e702ae018a047c165011e1bd4021408f82ca1b3c1a187f11336023c26885e30b5a05144aa832107ae10e41f989770a2a26122d6c5e309a2176472f85ac8bb3178c21c84d08b5b1b3c1a187f1039e261456188671652350c0bd85d889a3023c4a0892b064e0d0c4cd820989a20062047c08f12aa07d43d08996811f16b44bb85e70686266c36787f10412023c4c2817b1a862cd44298a610f5604dc4f942098b5a25dc1a18209133516b62f3834313361b3c3f888fb12560ce42d68a9912aa26141b881cf1b690d0e345834282cb1a2c0b286bd8686266a0b2c5e31b1a21e449589550bc605940218c9112ee376c6a186a906e21a9e0d48c4482cb265c2bd860d10562cec31c86e902ca17e2352c78f132d1a8e04580870a9d05a60b4837f05e91a7e112876b040d1a763e787e0823b06a419384bf1f7a0472128c6f504a101b6169806c8767037c0838d38823f020408f8f0a84ff1bd450b83b308fe09fa096c4ed068204b219ec33d08591a6e34d83ef029d1a6e0a78e8f0e55191628f89ef0d862762168c08b0c8a0b4234ac1e721111a16166821c8cdf0204261466d8a5214bc5e38998867b1f1c114430581ca0cf40fa830480cb019422b827b10f50c862bc83208cc717942d6c3310b5901361cd804c8cbf0f6c2d8465b929a005c49d426f966e09bc75b80108c9f27ec4b0464b8afa15fc06b46499372269c38689ae836704040d98f7083d7037c0f581f10666428469c4633931a41d4295802f1331185e0d381a1016702cc03e45efa1ce390403e45d996fa2652177c2f105de092a2eac36f11fd17464a984a112a91706677897a8b6f197c4c445b3845601f22d7c19700f9024e04986328093024c410400b8016024c02440f18016024c07845a78016024c2e043d98126002c1ec45778126002c3b745738126002c39845518016024c2d940578126015a0ddc093037514ce00580930ba90f7e049800b07bd05b6049816c880b002c04984048a17002c0498eea83c7024c0f141d78126075a283c0931bc51406049800b10a113fe005876489df002c0498cca89a7024c00590e4899b024c0058b9e8923002c32544718016024c72e437b8126) (q (ReplayFast.packedGroup 6 0x127c341879d055a255444b817f0762282c30b835112cd05fe1c4815882cb0eb419c807f133225dc346884d0e2a21044028849140e210c5368363055a25544ce87d1058201fc4cc8d71112e060c199899502ca26145ea815903fe0e24026870d07620ebc50584650342069c14885ae82cb060c4ca807f133235c444b8a3702fe0a341c48311061e03bc0ff8e0102ca1c32146c3af14163bb403e8197051a0a44386417f834205fc1d843ad867201fc4cc89770d1a2124503884314da0ab44aa899d065225040c189950ada27f40bd8bd5020207fc1088d0f139213921b1c07f13320ce44bb82ad12aa0d641b183291282060c25d899503a615b42f84363867225dc03f89990d22210c5368ad7046a266c1ac899d075a0d8c6b8867f16fe180c5db43ad908629b44bb837782aa31b21b1c33912ee01fc4cc869110860ab4086889707ce0d8a16ac56d05a90d8e5368ad7096212dc33f849f019e1cf408d826d04e2166219cc07f13320ce44cd8363153d0da6459808086c70ce44cd836112cd0d16072900c867326741568e0d12a90bae36683591ff50b6e2be82ea85b30b1c11d42d583062652169c3690ae5060e4b3814d03050ad63798aa485632554156c14d12cd09fe5f8858a83072554166860882ff05fc0c18e0084eb004c643426781b202041a2425b8226359212ac2ad033212340084249955219ba123c0bd0b620f5c1ff42399842341211ac07f13321a344218a9b039f140c4b3417d8ada10a42b9414d86b60b0c03f8999063e08d44ce8323039e3e3c6378d49158a02641d883af02ea15dc39b824710862b6c3ce82e507462a440d381a91cd102661ad82c30f5e1eb43c8879d05ca0d3c548829502fa02940a68098846b08e42948234848f01fc5a88998847301fc4cc831f0d22210c72a81d1133508d603f8999063e1a444b3884310823954530899b1a9201be4ce86f300de1ba431c899680df01fc4cc86f3196e07440bb8985009a1b9423f823512aa38347ff897700de204c4c94235809a0e2403f89990de6259c18f835b16a2213438a83af056216840fe41d19ea6283402641cd93022cac4bf40b78d121bbc2fd85f903a2073445483ef016e139210cc56d161a0a6434f42138cfe15ac54d87cf0e26238a105c3f109c1082610489f5136108264f7827d04aa01340fed0fb141901be30f86e91b96179403741db989618fc55283e5091201320eac64b1fd906d624a856103760ec20d7c84b18a62104530820a833b282c1338c96820b069c62241039bfe0412047c5850b06035c20d40738bf63afc339404f80e6023c027833b103d013e0478073009e040c0a2c21902ed040e039808f061a013a065c02f015d023e065808f009f12b4278804e811f032c0028073095a051404781031f2a1f84090ca9b02410516039802f00fe2a543eb885900320d84090c02f1e6601fa081c33b0dea3572027c0cb00e61bd45728abd00320014017807f1baa2acc0da804e819701cc37a80731876031c412404f8d56013c71d8c44809f0b0c355849b1e4e0dc468b82b510b2214c0278921018a1f5c3da81db03aa0f8c2a884b08183126c42c885310ba1f5c3da8c53096613ec5d38df7014a033a05cc62f006101ce02180b900e601fa05cc4ad0136141400c80b9001902c6052814d0271026609d8ac1045101ce29780c080e317741e5403d90ca1f3c43387d70966053427d403188d604dc114401d80e20b3406588e7007a02c400e8981006226940398505135a167c2af8bf7131d01c64d9807105160262065c9b30b2202664d6803d016200744c08031134a01cc2af8bf703d2263a01ec9b3003a260403980b109de126c0188161134a26ec4558935009600f44af81030772032c25a87d30fb21f745158a010e2a05144d6809909b215b416082c5058e074c0f082db05b204840ff8b0d0b7210043188259080a1e140ce8393056e0eb2090c339061e09041c48120828b164416983c4807b141419a82cd003a260403980b109de126c0188161134a26ec4d6856d086a1f843fb88111d6a263c01e9063195207fc58683fd09ca14a43218564807b02c400e89ad006226942b681d3007904ae54a89808163007403980b901621d7205cc09b0516084a058c2cd003a09fc04d409980e600740c08981006226944d6809b0ada13bc24d8e60803b01cc4dd88a10039017639382d4803b02c44c784e708b2252c02e8935008e02e42948ebd144603bc25f87510f7e0ff404c894b09ce017449a8e1d13660f5c3ff801c81730174039864313762bd436d8073213e26ea058c099135a00c403989bb0a6a1324786805d009624d445581a90162252c2f4812b03fe02e4728881682570ce4264806d0492091c0fe8a311d820e243d440b1835214d42288be4813302c404c894a81630174018865106ed026602e893500e626ec0188505134a257c11c897080bb0174046c5e90131017602e807180e640c202ec12b135a01cc19d8031137609d416680e50c3213bc45681bf17aa28c4760898f04b603bc1c484a11f0a219c5948f0d09a900c602e864300e600c480e84d11375017603985e31b1a10e402e8505006640c202ec073030200c48488981131e40744dd89ad01362f6c599836309de1f84594838f07260e4403887cf0ff208a427d8ac11bee3c52019c5791dfe2c244e285c301bd) (ReplayFast.packedGroup 6 0x3a8c7b5403380760e0c4af401d807600740378033007e1a445a888c6807f0014499895d136e0c747ce40339086213454d8715015e23ac3e4401d929e25c459582b080371a4414b4019828a0c32002c01b000a006440f803f003a0cec141811c8037001400c86f50bba376c6ea80708033006400d800d008600fc00e804f00321ab400d803312a239541c787ad10ca3a6c6ba8d48806700142ee801b042e00cc6594005807e011c02e8063011a010c00d801d157a0064356845909ce001404d888712b2248c4a9864f071e06a4599840710ca21ac0998683094a107454d879d18a603cc5dd826506a23744059409b8032395472b406380ba006c3ae405d808e1bd403184e700b9018e37a804710c217a4031805d803635f40744047807e0074027801b12a2026c00c850310b21e44345806f03920a5c023811d0dea32cc0314047803200fc00e8e550fc2026c027804709d605ec6b390e0808f1bd401f801d009e006418087b1105225e200dc0190a0a006c01f801d008e013c04d897b0a0601bc42c8b2907ba25d40f48062808f006c1a080ac8037011c00d8505003200fc526848f003a010c04d804f116a388a023c01b008e006402e80430bb200fc0c3801d09e2198c0098eb080bb293400d4059805e01ba00dc047007e007402c82510a0a018c08e833500ba006c0df8ba906b204843fb8005049d016601f801d0a0a018c0028047069a010c64e90ac808f006428280fd013601bc3598059007e0074027811d12f6249c023836103522934622852f0085047602780190a0621746298927035200142b240fd807e04745f080fc823b141419a811d045a018a08ec019003a1bd402180051d06133207ec5050ffd01661a0811d023e03f42f084ed01ca04b473986f111ce08fc17d904300b1047e08e803f003200bc0378505003a013c4bd850310b22ca41ee89751a2617a4023411d808614143cb806f0a5e006401f8e230039023e343808e80bb0b34456811f1a71006e518801b00b903a600c80e90a2a256449781a9007e367c00e40e981d2254c49481a9003200fc37a801d074e367a074c019005e01bc359852b080e03a4491803f0f460072074c02f00de06a40994063807e007402780e90bc6018c4bd84e70602010c866804f12f6139c00c8157160e2564131902c80c700fc00e804701d2178c00c84e706022a6419a800c808f013c2648019127a140c42c885d10be1d3c3de8c530e2a018c4938327008e385c0cf811c81d300fc00e804f11ce0064074893d12f2140c42c874f0f2221d44a8859f066a0b5449380ef077d03a601f88e701d214940a78a970dea010c09a87ad0ffe408209ac01d19fa00643568134829f0cd4074413580263162074c03f003a2af409a8ec7005e01bc37a8f33152e216419d814f0e9e03a4077832c826b006409a879b152d04d600c803f003a39543a6833b029e0f5c07480ef02f204d44a283bf125d05e64a183bf125904d600c876702f204d437a882a8107101c04143398982237c23084530bf10cb649c83bf12450c8e2c383b286431504018430f83420e4c1d842b1803225ba146c2fd05190a5e02189b881731a444208a61005207840ec81df0cb60a5c4208a6101721cd42b689af219a2a4a05cc84d0e2a2104530884315b6126c22d84a709521e1c12c82b30e7a02e44b9835b186e0b940d481a701a102e62978a930dae02e486642979082298414584b9046b42645494231863e2e1a037c2b1052e08d44cd806f0de608c41a642d5859a0c4c5fe8d38852f0c8c037428d898e0cb41f885a9221909863068ab8836b15b418f82c503b230247c38df70fda0536226850680ff15b418f8f87033a078416386d50fda09641dd8b1280df259c037807f133205344aa81b506520cac4a0892b059a0d0c3528993029a255436788491082281c5308d490a52350c0808bd509ca2be40ff83fd161a26520e7c2cd1892038430841b580fe26640a68955046a266c037838f0d9e225c0da89770d22210c420884b109a06bc536879d14c2314c38a8c6f1a9218b46a181cf051a24ac166833317aa0a5c0d382ad00ce01a42208c05012a0ebc1ac82f50c963d8c4cb4095871e02541d58ac101f2098474342ad86660b3462480e10c010a5e1d883b50ad20d641ae835f0aee0bd403e80bd089212da146c38f112e06a45d983b50ad20d741af8577092a01f20e7c07f133201bc0da8691108229846a48c6f109a1c544258c53035e210c4bb838f112e264c0e781a917660ed41ae835f0aee01f41f48db10e1d073e4c9806f0d9e01fc4cc8691108229846a48d430a5231bc0a68955046a266c49582cd02022f540e78333051a265410d88ad1546035a146c3330d9e350c5ea81010c5a16d42e381cb132e071c45d41cf97aa07fc080807f13322be44ca8b1d198906d603f899900de0e3c2568691108206bc5308d49158a0d944208a611a9231bc42687151096314c1c7889703520ed42b48291036a08a20c1c1ed07e20a5a0b2c57f0af2192c850833309ad01be037899309fa0ab4190406f80de01fc4cc8165125628444218a9b039e266a0bfc67f0b1e0ffa0b2c33912ee01fc4cc81650d1a210c56b81831e0226520b2c99d055a25540bf82d502c905fe30184410c0a266c6248bb682cb0ce44bb836300fe26643468843109a1c541d6816502f6))) (q (ReplayFast.packedGroup 6 0x1bc046803b011626944c786a1129615942b684a100be28dc4388d770ac60ca40d384f909f610240548443044d022e01d802f00de2a7c1ac80af0d1a210c54d808b01f902be167821c811b001401d89ab113e26b44cf8989094214ac5958bef12b224bc167808d128a0ca464289cf153e210c42086070c0a0dd43e7880500fa05cc27d8e3d0921023600289ab16160d1201fc03f015e00cc05b8009005e01bc04680dd019603a44b48361047103a61988b4900762a6c28785030ada070c4b140cb934a3c0c4c0408d844200ec017806f011a22ac4b889a5135a257c161835b0ada0c7c732868f1086213456b8adb0f3a1f4426e87151f0e2e2424d84a903b2116c115877d0f0e1cdc1498c370352398a046c0cb169100fe00280e9105625bc046803e81d3001401780b7136e00244d180af00de25bc28188590fae2a544bf80dd9a4200bc19882cd1a36041c0fc80bb06220bd40c88fc2815f0014074802f0c72002405b86ef0a5202bc0ac803b01fa26dc4b780dd126503f601d8bef112224d42ac8924815f001401d80af12ba257c4a78d4f0ab102be00280fd015e21643c88ac91bbe268c0ad896e81fb00144db8971134a36644a540e9873618e40bb86ef01d201340028033003a002431c848308fa17ac2fe867104e60b42074c1770c721bbc01984e506060c243448589064501164c786a10d1a128452c884280670074085842b0c7216042fd80b7001200bc0198c050546071c0348f2308de177c02280750d1a210c07482cd0b3903a656d8df901972a6c0654075800a26dc4b780e90296140a022c1771e861bba019c005003a042c2c080b70012308c79583cf006626dc4d1896f1292140c42c879110ea01d44ae4033805e01bc019868d10862a6c03a8abd1e6500ce4b889a512961a344218adb10ea01d44af401d805e184c00e80450cc20bb41228c051435007630180b7005e01bc00e803301f603f4081c6a1159503f62a280fb800a00ec4db896f126618cc06ec3610d4d00ce002802f00de002405b8603003a00ec0868033114e26dc4d1896f135626343198ceb06c215b42508ad1188a2164429875f090e1f840d082cb19f2354c06ac0f508120acc3a440338a8a263c350868d09421b2a00ec9df0c0602dc004801d0066023401d802f00de040434480df01aa1a344218a6d15361adc09589a481ab13a40718d3e8067001400e8603016e037406a89b712e224d45088c6100650356002802f00de180c415801d19d62164564868d01aa25ba06ec63907121bbc29480dd056203865f7892481bb001431c83890dde14a405b86031056007406e8acb136d0376017806f15a2210c34680d598c200fa019c843109a2a6c38a8c87210d007641580050c7202dc4ef86870b12161c00e8603007600bc07d85530dde0e24083889509be035405d813102ba057c26384f501c20234019831f1aa22a0a06ac00501ba035427a401d805e3b442aa813d0dde02ec1c480d501b6007207dc6650be6161c2c486870ad6184c4ef8603016e002431c801101fa00144db839b020e426c1578ee501f639ea07ec005002219942f985870b121a1c30989df0c0602dc004803b0c7200bc0378ceb10b22b241cd8107213636841578ee506321a3c4d189490f26257407dc0db05f2057405d40f3931e1f7c02f40b78c1e2edc3798d91016e183c31c802f02d60e0413e827703fa3d8c2c38b651f0102de30786f30c723ffc3648ced18921ba42298f548087010c7f440b38c0a05ca04dc7cf09f62a6c1098f3306921f42004c6390af618342fc80091d9202cc215809b1fea1bcc05b803b005e01bc346884315361f3c27c84a11dbd02de017806f0d421a344218a9b0117140c6b54009816615ec31c860d0bf210ac04d802f067e1bcc05b80f301160a9414286ef0a5200242748338801300ec017806f0d1a210c5368a9b0f9e002427c849b0a062602079c6390c1a15ec2fc802f02ee1bbc07982850cd103ce31c86ef0c1a15ec2fc8483185e41bc33440b78c7203cc37789e30c1a15ec2fc809b038216c46ac80b720dd03ce30686390af60cfc37980b30a521a344218a9b17de1f22059c0050af618e430685f901f624cc059833f0de606a401d89b701e603f433885e512920c9c0818c6112b9040e1b880971e12311207ec0050c1a18e42bd833f0de626dc01d809b053a09cc0bb82bf0dde09841c4895d07f60c7404b40f3805e113c23d866701f902ce2bd86390c1a17e4764857b0c7218342fc80f3016503f611e843c81f715ec31c860d0bf23b24079808d01670014215802f00de263431984a1016626ac5be869d01d103ce04d860d0c721bcc7fa40e9800a00bc037898d094218cc01d84f88167108c2eb8102815b03ec272409b8c1a17d2046c0050c7200bc037882b0de600ec4db808d0dde241c4b7897f06c21aec24d88590fae12c41eb866903f50236002882b0de626dc01d86cf114e14a40bb86e303660a240ac894912ba0fec35d8c450636023442c81a703421eb43fb87911ba2158c2498197031601f43d38db90732300a01fc00512ba1bcc31c89b7126600fc0d485291b3d023601d8f4a807f0014017806f0dde0e2401f896e80c7004c675403b80c600ea038c635022620ba031c02f0301017600289b7131e40743ef84ca809f18fc1f24047800a26c2021c3450f4a) (q (ReplayFast.packedGroup 6 0x26cc706897d0c062ebc5db81d102d606343798529196e016425082458d1a0ccc1668843108229b44028bc3099e02f4077908f0626049c119821e837f24c402c852b17dd04fe4be868d108629b409f401583b61bcc0df8015057d023e2c28583059a0ccc8508c2d011d079637981e503a108fe004895a811f15e4047423b97aa0aa40ac423986620bda001c2c5000508b61a690b2822301a408841db8de6076a0b2c57d02c908ae27b855c844f13dc291422389ee10f20a3c4f7028d01be288806e843b14340374143828601ba0a0c14100dd085e28e806e8427145c0374209885e01ba100c51b00dd07f62a6806e83f7152403741f3887601ba0f4c43300dd078e35a803b06f1073e35a803b0d75073635a803b166905b635782228007000c0b640318d5e00c20e3c59b07b1070e1a690ac83831abc190403d893600f20dfc6f303f9048601d8120836717940f940cd804e03320cfc0df0b5903c619985c680030004078418b8d5e11aa0c3c02b07bd0616015850a830300a40f1417b8666073a0b2c2cf02c9028e2bd80a282f3160c7e84157866e055a0b9c7fd052d057e7d2804682b7296c069402f863e00ba0abc10102ad053e85686d70c5a3bda09ec50900dd00be09e8953029e00ba09ec32b1246353c18c810102ae30c409e81ff042205cc316815b1ef62cf406f8a07129e16f41fe815f1f620e3c3fe41739a9e04f4108832b124605cc7bd80df02f2258469e86ee82f3353c19589230632040405f8157027a05cc7bd894f04220e3c0af895b115234ba0b9cd4f03fe0c6419589230202055c6188389060e057c1fe868d1092281c58d415f9a9e084408084e51a1e120434687fd0bee01ba09ec3191a9e0cac4918101027a0c5406f815b02be139404285290d1a2104530864f07363f6a0afc6870632353c1958923020202fc0ab88a912b636ac697415b87120c646a7832b124604040ab8c310c5a095427283fd09161a3452f804d108219e454387fc82af085461683150d0e037c2088fd104aa1392017c3190992208c0ab8959160213246a7831914c2201401784cb099e0ff40778315185a037c2e5864f0ca63f7a017c5d1005e193a0abc4c90d1a334c42080ef14c2201418a8b7d071219ec2e88ac31001053e26488231a9e07fc10a8c31080e1a344248841140e438a0a5c51300dd052624582ab1072195a0a2c4e508fa105a09ec101066e0c4a09cc57d0afe041a09ac6b10db504ce0d4832b0ace21f41db412d820e0c5a002c00504cd04ae0028208824300140e6411f800a192208ec0050c65044e002866c821700140c24093800a024a082c00504b9040e0028bca81fb00141fd409d800a027207dc0050ab503ce002906c81d3001472240dd800a2db206dc0051291034e00288a68183001437c40b7800a26da05ac00509e502ce002898c815f001427a40ab800a25fa054c00512b9026e0028932811b00144d5408b800a268a03ac0050bd5015e2c08b96808b001401d8009136e25fc0228057052e14bc037853b0a7214a4453807510b2214c42f87d7148e1c544b78455071e0d84045809b02622aac2898a8b0a1a023421982cf050e06c40358149015208a41448631052200444d583af0632042457940a99582106409d80a50965026e002896f06a20d4c34182cb05920a54258909d01260f844d1408d8a262a2c2868433059e0a1c03580db020e1212045c005136e25bc1b08009052e0e3c297806f0a5200ec4ae800d07f2310c09889330a262a2c05f828b020e382a03ac005136e140c1584057801200fc14b4045800a26dc00482970c6600fe71182b08067016c09b8196803b126435d8c4510b2214c0d481a10fae2ca453087ab0966133c724813703ad002600480b7006600fc00e80450d9e06ac017803b00de01d402b808c80eb00ac4478e771125015e02b8d6712ea1704055897880af015c3fd8d8a80af2cac02b87f7108615942b1869107521aec42c885301821f5c3da87371fe613e43e280b5077a2bc2022c005134626ac4c6863317ee25fa00ec033007e007405b80090c72022c2c385f90856011403a408d81a626b2022c03b005e01bc022803b005e01bc346884315ae2c8c630808c80eb161c2fc842b00e902364218a9b19d61aec59a903d12a61bb4059408b800a022c017806f001202dc019803f011a00ec05489b7131a0fec04d40a98d1a2104402808b005e01bc00480b7006600fc046803b01a62cac1ee8952811700bc0378009016e00cc01f808d007618e4167808b015202bc1a28359153e034e78680f2815f00bc0378639016e002401f8033011a022c05482d7095a00ec08180af1126261c2db89290d1a0cac0d48bef153e212442590f30a6214b41ba8373140e2b3c62980ff00fa15a439d819701a6108414c40af894214ac5f7887f125a15b4055c68d015e210c0b98ad081530014167803b136e263407d834506b2026e67a83dc81170014017806f011a00ec04589b7134626343198949000a12842b688a7015602a43f0809b12dd02ae25080af0156032c03e875701ba102402f87e116522a6c3e787f90a0613ec6bb813881bb03fc250823b04020f32065c375020902be3028ad10a7e1fdc38340ab9db6273471740a99aa612840558e3d0ec21edc27d408b8d1a210c56b8b231096314c42088051092281c55687cf005e) (ReplayFast.packedGroup 6 0x49406c858910e61974125800d1c520ac44a7802f02a1049e0238213028e02d4012802f0d2221045308127098e32540e24127804a00bc1098147097a038c45281c30426208c40e82c305d5044e26383ef0b461de207ac953129e14f46c1408982ce05742638c9500dd020e64a8e110bfd01b666c813c80bf059c0ae81a3098d00960368113025e31241be837f0a3e03d401280e51fd2017c02c86971086210456b8805059a186419981d3010603bc438898718c2131c2b58ce681070c44189839d1dca06b4119812680bf04bc624851f022600947f480e506fa0d6403682cd06661a44420884d14c2201438a808300be022454983b11322066c1ee8871135e03bc14585be810701b4089812f1892147c0128fe90d2221044028a6106660b3404181e701130e241208837132235244b24083804a0ccc30c812f1892147c7f480e501ea0dfc2638c95034604f40b18dc50d46331c09383150466239a02fc61b0a3e07a409e806f0d46064c31d8c2a804b3834097805f004a020c036811304e61a42041c2cd06fe3a4468d81f901121a22012c12f18920df4166805f01060d3403681130d2211041ac84af0049020e34486250a3e07a42c48d1b027a041c0fe8263033e41cc861402590862104425884d0f3a29845678715004a0ebc1d88a3f02ea06a40d380951249017e0978c490a3e11041ac811300da02d412481b101061a44420880514c2210c3e7827f03da017c3578ee1071e05b423b8cfb12c9017e4b98991071614ac02f88711be2100c000427f908221345308715176207b2041c51f028e020c26141ed92522494416893682db0e4c1c8838f045225943e3816c828f051c26141a380de284c10e414784a2093c260412f8d0a09fc09789ef0c3a068c2908213051a07b4166859d1a36022608380bb04aa051c272808900ad07b64f7861d03da147c05a84c51c2232541538b02851b09fc09789ef0c3a068c1b442538b0e18ec5248f63086e094c008427f9c1a01b409781130d2e084c139c20d13690906295852f132108364208a610469082e4b68a811a910826540822c825f0b34366828f025d079e4208a61152626d20e2c2ad038504be18184c6822701b4023812f038a0d6436180f50d8238341588297071e1ac408980b3158621b438a8bb30136186407282b10d622b0c43388070116131c1eb8c950a4d044e14b82cd1fd2346c0fc84c7013632545d981131b65071602386850136383430782970d9a06a4109852f0aca1fd45308183802e0ac207acc490c520fc40c180e78cbe131a041c1e904a101b6706806c81030b340f3824080db03d4073806d00960c6404188910a3e019c16683070d120a3410486251f36020434a84c707d6041c1e180bb2106051a0cfc63b1f01020616682f104820a7c04083d308c6199c33582ee80db0c6404180f51122039c28f80b500da092207ac0e70a3e0b3418c861901ca1a1407a81e7098e0fac85080bb02c6049c119819e837b0ca449f825712750446194894c81eb039c1058619059a039418c81c481cf020c166831918921a1417a82f301ce01ac0f88890810709cc1668319037a03bc04186190d0a0a0407a8ee5062503d604180e50d0a186414089ef198202cc1bf8c49021a09cc0de80ef059a0b5c11081e7065e131c3cc83eb0e86028405d80f502de051c088408381360c9c06d89c313de083426182b10106016417c80b4841b026c19380db063209cc0de80ef059a0c4c106830081070c9c06d8273052e0e3c04180b305ee0822041c29704e606f4077832701b62be40468083022109ce139809b064e036c52a81f5165e0bf40738d37189106f670681bc80db083403641bd859a0c640de80b305ee1a2410480db04fe072c19381010135082610982cd06323a8c0258307189208242638695192a0fac083813d062608441314209859a0f6c128824104120202183c2cd06320bd4366830381ce229217bc2f901ca026c025832701b6270c4f782f901ce0bdc17c80e501360c9c06d82cd06320f6c12083018102346c0234241841a0904487429f859a12f41f5824907860834120c3130482065414f839e85f30b3418c8b4305ea0a04624837f13de330426184c701360fac19380db0d2a0f0c0838623028e02ea0dec297022206f41c782b085ef3144023411189920444109809d05db3254128411184261324166831905ea04442638c49192a117c037813d03261f2c3518c2b008d0b5603589ef0986059c36642d18bca102a06ec56b01ba17ea167c6870b12161c22e42bf83e6161c2fc42afa18a27345d242ad8a5204f2155c5f903d201aa154c009008d0a962b6808c853b07a409e42998c5a30aa14ac02f008d0a4e18e809a850b15e43708bf11d1e358c16d426f83ea0cc4831422f8af2175c137400581be0014877412b89f238542b240ed8de61cbc0958c7280cb0194338822f01d901062bc85db050a0f5410a89c50b56194c1e48a1d009a037c02083168513179410e814b042e080411e843f177201ac23d82bd08ad0a1e454814a850b15fc65e42838afa0fbc2d54267842e099a139c20b0559099e100806a84cb016c562822884c707f40fd801084bb03bc080825c84c3160c0478107021509761e080b284ab064c0a34251827a42bc037424f94263154814821c83430ec40d381a10b5d06fe4c58013037e)))) (q (q (ReplayFast.packedGroup 6 0x2f8c11780df03fa042455140bd849e0942014c029008d01fe0548297071e01fa014c029136902e64248a07108600044c189a7063204441958937097226bc05a81ab04f210d205ac0b5014f08ec13140418f9e12cc0588e4e80531a34014884114c2070a014c9a100020104053802f12fa1a444268715108229844248a07108600a4451895b005626a2014c02f0d22213438a88431146256c01489a8814f268402080010a5240444be86b5014e405c84c82d7114626a43468a5f10922104425884d07fa281c5308acf0e2a139405a8c6f0db203bc0af893114d21dfc08b819d076203241bd40a78a7614e429489a10daa26a4318868d1092281c05a815f014d02d65ea810103fe04a427240a78d1a213438a819d108629b44988a6921e60ec41bb8bd08083404429480b5014e00bc348884114c2010205ac5b5202214ec29c85290daa029c0178691109a1c5412d895b0522368c4b640a78002433c16682610d11021e7cd8fff04cd020e100829c80ff172404d815701e501ee6ce8eaa80eb2efc103402b94da27fc2b68a5f15b629b456b81150db242dc218841900fe3aac6b88424805318c4317853b0da21b5408a85d5033a0daa013c02b004e00a46f0888680db2ad4449406599da085c1008c4916dd015e15f8626808331bc4b6403383c2141a012c2c306b6317c5c4401b800225f200cc3b504d20ec2001c6bf000601a48864011874631ba002cad714da1f441cb8a2680071afc15540018002000c0768001052e00940548003000a18541a3857b05620b0c1ad86b1071e004400b88650f3a0d3c12685ff0bf61d4c32e82830b560fc41114011800600142bd861504262bac28c80e6800b011c000c0010032000c002801b0de61cbc63980c713de147c140827d092e0b6c33984170c8e05dc00880851ea5006e30f8002800b000400c805900061bcc3978c730c3e07444f785210c8a0a0413e82db04aa43ec2a785e501be3a3c002904c80330064001800100820a1463940198006000400c85790c5627bc55381130dc2038c05a8e128003015c0018033004a0004032897320ce1794346884315b6006c5c44065804a00bc52180030a5e1abc5308805002e08d44b5857b07ba053c4b288a9185e0382000c0570006009401786911086000456d897320ce2e242f2801b83a636144da4001804a00cc02b82130006187c366835900023324363884114c2006c29481fd04c607ec0e1863b13c6125c846857b0bf60afc12182a30ce2179407d401b843a301c09e4001805e1a4442188491082213456d879d140e2984402871500360c3c6a4896b12ca3504669840716fa38146f8867f094a18bc2dd81d71e76000202fc2c505b1015e012802f12c2253c02b8003004a187c01982130d9a0d644b0894f071e00bc34b889d1082248c530864f0a52208c10e813d09d2330482a818f1152138a019c025005e000c30f86211d3e074c02f80331f22175c2bc802f12e61abc29786911082298436b862d0b9e1734222806480bf000c012802f12c2253c1c7880b0067175c30f82831d3e18842bc82130d9a1694140805f02ba0b541ca8637043a36dc60285d28007000c1548003001226840198025005e000c004823f069a405c348884315b629044b6823f06b63aa41618059095a2b6c3e8823117120b9425484a703b2116c159873d00da1a443c3835b109a1c5461b406d834e029a019c0030012000c00c89a1004a00bc348884315b6000c11f80590de607440ed8aa50c7e013424485cb163200cc17f8964806700bc3488843069a128451787d08063069c58a401b903a1ac42948823103a08741c78b0480070094041800312c20a5c0b9880d12e6269c00d884310962b6c6298b8900621acc05c4031842602f403689370a522e9a001c083004a00cc01880a901160ac4001831906360c7406d809b02ae13a44e38101113202341fe84890456005c2b6819910ce1d6c18a4003804a0ac4297838f01520b0c35784ad1576112c00b800d0136219c435886d09d2271c0ab87911822314c38a83fd011a3cbc6e88dfb0ada2114001821880af2a0400b403181060094019802f0a5e1abc348884114c2005c32786d712d218b44b68031124a13a44e388990912015c11580871d2201ec34440318d22210453080171116212c6298dd1109a1c544218adb0d5e00c416380b9064900ce0418025042601b429480bd0066026c05482b103521ecc74d4033804a00bc0418691109a1c544258c5310822984109806d006614a40fe80bd1a9201d449240bd842633041768dd280eb3a4410981a90c76183c15f86cd01be041c1ac89f7076204cc1c4823700e900ce012802f0a52082a018c1a50d5e06a47238033006201f41fb81e104d62f02036c06d043a04f42748b8b1379020e0128083017a258414b8173101a25cc4d38b5106b61acc42180b90bd902f604180250d5e02f430780d9015202cc04582b1023a0b0c1ad838f1a9236044328c5d01b9036605e860f01061abc012802f01ea1a44421884110962b6c530880518a629047708a9321520a6c36a8dd101b202e417182e706b2055436689ef018606bc12f85ae81b30b043418cf1058627dc85d40bd804a011c01782088107020c09389b48107084c0128d910c1e1b341ac8cc901120e0465382770502020c26384c1017a094405a81f30246) (q (ReplayFast.packedGroup 6 0x1e7c04981d919ad00ae06482b08023000c01482b1052e183c00082cd17a600ac18c801100ae019c10081e900ca020c037868904c637148398da080cb0e3c04686b101563d9c0594011859a04740088c49221a1a2469082170b0e01ac5a783b28057000c045802917a602342b6829705620e3c3078001005604d4436871500ae0804366835917660c3c04d80ef014e04d44338b29011a1ac405580d30166040c24c840f099e0b2c16480d480af000c14b802917a60ac41c7813510d6314c4338b29059a0004055860f1892443410b8ba700d6026c5a7825d0666072c17981eb03e60a9a015cbd3059a183c294811d0022312488686891a42085c2c3810700d6137c5a780f1015d00462948082800700a400086b5002222bc4c189a712e6032434689af1086212456b8a6d15b61efc001802f101a25841188def06b60b9406285010a0e002c6b84003802200044c18029134e1a344258c531092281c4b980c9135e0b5c02b802b07120e341c580651bee000c07980a10ac611b458940038c1e443407681e901ee183c88681e900d2000c61582a31f0101964b9838b071a0b5c4d3868d1092281c4218ad7135e15b435a852901da085c100806b04be01945898475086202843f380530c162dfa032c47900e1015e00889a7005225cc06489af0ada02e4346402b859a01944c189a70d1a213438a884b18a62124503884314da2b5c4d7897301b2067401580570d862e9c49b8333016a0bd40a9899080af269c457860f0d6a4434220850704f2366a015c9a70d1a213438a89af033a25cc06c82d71092281c4218a6d115e183c35a85290056047c58983fd08ea03b410b820100d6015c0508203040a031a02bc52902de14dc12989911a423d1a015c529059a0194346884d0e2a26bc31682bf01c6085c10086c300d600ac14883b5035224dc19981eb05e500ae23c82d70d1a212450388af01ea18d429b8827132203e405a90f3126d004601480010d6a00441c790a907220e4c4458963010e00bc4a7869100ae210c4248841109621344b58ad714da2b6c5038a6118a61c542b6807b005602f433e86d30efe08c438680f90a0e06d403a40bd8ada1a444208a611092281c4218ad70852045405e822506d6017c0f0834a80571b540154087871e258c5e9896b0d1a21244208a07100a021c1958925016a20747ab4087871e2f4c4b5868d1096314c4208a611092281c16b839307220e2430780871bee0384369870d162607fc079910d01da07a400180f78c76064c0374003a21a07a40348067059a0afc0018c2b0b1204b435140f38d1a212c6298df708d20282070c56d059a0b5c307842915b218b415f80a1221a038c033806903d2000c6158f810b121a8c151812c8143085c100911301e9021e16683890daa207438681ff1a421a2407983168023038400880a1005e1a344218841109a2b6c3ce8a610e2a021c3588f050542036456282650ef600944ab80e7833a03d2043c68d109a1c544208a6110861ad44b4894f111606742ea80e70efe021a073c115158a016c85b836a81430044070802901420ca419580e70d620c64166802900ca16d4307868d168e21042948a6118de18b415f80e3042e0804361806b05e607c40f5889081cf183c4b4893b124a1a340bd8849108201a40f480ef140e298429480b50dba1a8c14c40a1859a0b5c30786b50d22210c4248841109a29b43ce8a0714c21c5407386b11a9231bc78280d905422b1456185290c5a08a407182bf1582085c100806b04be03d444d89871a421a2408380a10ad6139409d82e907fa0b241ab81b90b7503d60cb87370d22210c536815b06aa01f45c790f30819039e42687151096314c4208a611092281c16b896911160674073877f01ea350436e8df70c5e0dec0d040f5859a14a4368881d16260ff4690868909ca03ce2c3810681cf213438a819d1116212c567884114c2212450386d90db62b1402d8ac3216e18b440e8197044a0afc05a87471a42249405081a921e603dc1d8811702aa01f2008c0e10052039c01786911086210456d879d14c2015c4ac896b06b61ac40088d4880af183c31b805681cf00a43078bd312d61ac4073832906562514497817b209603be10080ed8c1e038a073c6b10d2221044268a610e2a35246378ac51e0a14a480c825b01c60a441008d21076a06a4497817b01e1038e041910c81c300a4000897912c603244bd86b1111e1a344218849108221345a38adb0f3a281c53087150a7214d429d90b700f225d41148781004a254405a8927065603765d990f3037503261458412818f031c6b880c881b3069c1af83b0819306042838c96818f15b420a84ff1036325c3f683e90c1502f62b686911082298442188ef022a155c20c822880eb1da403a40878a0e14ca014c047136a00a4106868c808314bc3578a930382062c56080410fee210c63285648083126c5368040805300a44da834d12da4264043822d0db6032429480c70019021e4338f8f1592256c3489077010e187c5978a5505a21b0c05e40c78052187c2f280c70d0e037c2d583ed047a06cc10b813c818f00a430f82890bca031c74786890afa04e469881450282050c0a48671057a329c03582010d9903260148001059a31840b28139019214a413181c310ce2b2434883191122084418940c998c204e40b2810a818f) (ReplayFast.packedGroup 6 0x1643478843005a26ca003c015000e25645418001135a2a6c0e6400780020054002868f10862b5c54d8b23000e0ae44dd400780020034347884114c22124503884315362b5c2b6800712be009c02d8020800f0034000868f108229844248a07005215b4214880510862b6c56b801700b608a401e8007131e00ec25184a50036096201ec00d0d1e21045308849140e00a42b6842900b6065c3c182290fce213438a884315ae0144029836f034e30dc3058c1c800f0034347884114c2212450380290ada10a402d82290e72213438a884315b62b5c256800706da07847c382df013e0b1c680826a800f0034347884114c2212450380290ada10a402d82290e72210c56d84ad01f243cc01e800701a2107a01ec001001a24d4347884114c2212450380290ada10a41148739044a212c42184ad007a1a0c3c4827b1d42086201ec00d01f22b5c3e882c700be071c0c38c2f088e0ff41e34017802e1a3c4218a9b03c5005e006868f10862a6c2b68ad7004e21045308849140e016c00b403b801a15b43e88ec3058e000400689bb1156263c02e8547084d00ce541800d10a90066006868f108229844248a070052210c865856d15ae2a6c013884d0e2a00cc0ba839321b2046400c4033801a00860108016804f003430386b904da165200dc0010ada22ac16281d9083e08c41718a250b2e05540a640158036005434788431536016400480628037000400d8014804b01e43c08001001a25c484f8024802b0004013801513761a344218ad715362b6c0f184b9000200344dd89a71d8a22bc4a681df1e2e171407f805f06e20b8a00ac03b004e00cc145869110862a6c00a4033806600ea00ec001001a22ac4b8909f05860d6c7c78c6f1a922b1404c8da3003a0ec414885770f060adc02880551e5e39ac04a403b8002003401380c1006223cc01ac6030026160431b85fb0bf23b24170807280630004818402d80262b42013cec70516256a00ec00d041d005e006817c800b00040028045008d0046000800d052e02dc08e801d01650016000800502422542002c02f00020034002800ba2422692002c03100220004006869110921efc4218adb14da2b5c455816100f6045400582bb1ae20014340856f04620332008c691108629b456d8a9b005a004456b8027002d0046340801080670a2c00740318002003411f895f110e2584348891707ce1fec42188491082212c0d780130c0e1814550867f093e12745368a0714c2314c2f884b7018605542b981dd12b20a2c49c4017801a005a008c67f0ae215bc6b88010805300343189084803700244d94005801a001200bc69310860454006868d10862a6c7628ad70a863e9c03e84150aae0b1c0c282dd0fd900560098d18801f00044d9400d800200ea001c23b043e2f52000c00f000631cc397816b001a01640008cc9044d003e00782a90005003e001800f00122682007c00f0002000c004897c802303340bf82e6801b00340f28002801b0b34006878f0021003600680010156022c059811d002a2fdc0464015801a2f4c0234011808e003600682cd0f1e000c0f2868d0002000c02c86cf0356006c4218a6d0966212c62982d709b6262c4258c531082201429588710062043c7ae400d80060024006400f80063c0c02c400d80061b3c00082cd03a21bcc0f28cb70a523e6c0d5800d12f2261c5f7892d06661b140b4818d048a000c3798cb7056a0054026400d8002000c00d86cf03ca06ac3fd4003800200a4001800f002202ac14b86af0a5e003404581830af6126c307886710ca1f5c3e784b109f20f5c21585ab0bca01da006c49b052e1abc05482b1001a005c161828b10ca0a943e84011801e00bc00180290c1e0004348884314da00444c1849b09620f5c019857b0b5617948334033805e00ca007c029007a003c2bd8003000200d4055849b052e1abc29782b10146005c68f88650856296201ec0350116000c00080350156126c14b86af0a5e0b5c15880170a96219c432886b007a1f5c3e78c53096612c46b88e4f09f22e9c1f080a508ce10b406787410f9900d60018029000200444c1849b006a04443ac87fb134d00d616680290f1e000c00080110067260c24d8691108629b4326402b8a5e126c35788431082212c0d78a6d0f9e29842388c53006a12c427c81370a820ef419e40118022000c000802b0d5e14bc6c1852f09361abc019886710ca21ac3eb87cf18a600d425984b109f2393c26d8563077a195405840338a5e126c357818b152604dc36b8041074a096c239812a805700ac346401180060004348884114c2062c015849b002100ae4208a61002e258a008c52f08e2005c02040038052000c3c7857b0c1e037c15f81f30c7a17fc153888d1b0a197451c40038052000435a800301a60a5c055808b05620e3c00880a900ae00ac18d80db0516023409a856d10ce21ac4038c53020a37446fb85970066164a015c2b106b60b0c14b838f0d6200ac04681350ada219c432886d0fae1e443af879d0e2a01ec79782e3093e05c202bc003052e00a4158838f000202ac00880a90b92026c16186b1011614a408e85390a760404272810500ae0c6c06d828b011a22a42b6814b0262364c0db8a91093a127c318879f0126201c255405785620d6c1618297071e1ac4015808d1152052c0988d93036e2a4424e849f0c62))) (q (ReplayFast.packedGroup 6 0x4158800310ca2a6c01982748007001c14b82b1071e000402e800f0165000600382a9000e011c008800700120ac40068297071e0d8404680010016036c001809b03520c9c04a40038012001c158829700060474711400b800e002400582b1052e07241c78361011615b4157801d0166047402e840700e63ac4050886500ee1a0c30380490f3a014a006c007008d002e00380d28013001c026400586620012003c0070012002c0af80050016006400f8319002a003400982cd00f6006c1ac81f703de00e401b80231971007e0028019002a2fc401f4019800a0054003805900160c640fa830503aa006401d8a5500e2126c123401b800a001c02c800b063201ec346835910860bec53686748033001400a8b2f06b201ea00ac00b002a001c0048188802b001c02c8009027e00140038009059a1864342804303a60d640328083013a0fd41e4804f202e06fc1858bc10035001e00a800b0632001c00b800d1f160e840884017800a0b342ef82151f8a2be436f8c83032a1f540478f0e802b0014166800700160c6400788911b9208ec36f8cc702022a8c022400f800a3f1457c800f0dbe0242009c329127900361948014800f002c0038111001a06f4005400d800a002c44880f10476056400f86df198e0182003c007004e019c0068005000e002c195803d005a0b3418c823b17aa056405f81ff0dbe331c1cf868d0096021442483fd07a2281c586802b0035001e0038019000a009433180050d1a210c424884110962a6c5038a6118a6004c7e48684800f00140128051059a002c18c8031002e00ac5978a5502ca09bc03281670422008415e8006802f1a3442188491082212c56b8a9b140e29846298b23013e005c38d90790c0e18142a08029005d00c60028025059a002c021832b126e0724492402580aa009400cc0050d1a210c4208a9b14c2449c38d801920f21d6411640198d1a210c54d801714da00644258c53108229844248a070ada181c3028030804b002c02b832b070a2492009c00b06560094009893680af001411d81590202098c1cf84e503220a1a02ac0050016198c02a8057065624dc49282571251015e00286850c32019404181f1011201aa02ac005059a002c00e815f0087010c002404b882e02b2009cf0515362eec497887f125a021c169400f800a0cc410a8af902ae05e40258081020d002e009800f00150036037800c801f00cc007404982361962020cbf10009004e002800b17e201040094045800a05645ea821b1226035c8414041801600ce5e980048027004c65c80328017002c004800f0016002445b403f800a0ccc16686190d0a03940f780831a72131c1f790a080573fc4002400b8056002c008800e8057002c0088640803301b444740118af63184002400b802200ac00580270d1e2104530806f1a9100460088019005600b40058027003600ec3468841109a298438a82a11e0a021c03380d901cd00ae347884315ae2a6c591912720f200ac2b688431536005c30286071096314c4208a611092281c018cb8d012600be00b84d30b4d00ae64989728033006402b802d0016009c00d856d0d1e2124420884d140e298438a809300523c14114802b0006037401e402b803a003a00cc0190d1e210c4248a07108229844258c530006324c012cad716462a6c4b5897312d2249401490cb21ce06a42698564800700140018618803308843478843153600646438013003b001419882cd1a361a2474881f9059e041c11c80bb02ba008200cc96b111625cc00c896880230b5c002c0050022002414a4011800a004405482930022018c14b810d01d200fc0264011805e00160028009008e00140048031001d001e4f685e5036615ec1b34005800a0134003801d015603f4008807f0561004600880aa803b0114002c007000a016c2da802b0d2100160028007003a0094815401d80b600c40208221003900c63488843153601a2015c84b18a62104530852f00aa01e404c805f04b50096075884f1ab1001e003806300b6001c012802b009200c2012c007004a018e0008046804b009402dc02700ea2582012c00700490126348884b18a621045308843153629b4002858d122e1c2c04c81cf00be09c448f895900c601f40cb80490e6e11346d884b1096e06a4206402b812e2542012c2210d22210c54d802500b600ac034801c80b700ec72a8962800f001c022c0a9052e0ac40268e5510ca0112003c0070d1a210c54d802580d20102003c075004e00b4346884310822b6c3ce8a61010e01f402d8024800b001c15480070152028c43280048147013472a82b0800b001c14b80a9000a0ac4022c04d1caa0e3c6a487ad1d3203a2006c00d168d0006000804481430034065409f8002143a04cc00d035d025e0008120812b003404b4093801a10a2043c00d11dd020e0008f6a80b7003402d407d801a42da03dc00d153d01e6006813680ef003420e4075801a2caa039c00d166501c60008a0e80df000480e4069801a38fa033c001213d0196000904280c70034720405f801a030a02ec00d1585015e00088aa80ab003436b4053801a0d42028c0010181013600080b6808300044af403d800224d201dc001130100b600089ac804f00044dd402180020e1a00dc0011349005e00686b6802b00044a5400b800225c2003c001001a002c00080070012) (q (ReplayFast.packedGroup 1 0xa5c001809b0002001406d8051064e00d47b240058002001400780168007001c154800700120ac40288003052e043400080e9006a3ac2001c0070012) (ReplayFast.packedGroup 0 0xe018c0008041000e0aa400380090562)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h36 h44 h46 h48 h52 h53 h58 h59 h64 h91 h93 h96 h100 h105 h112 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R u1 Z5 1),(R u1 Z5 1)⟩,Z902,(R u36 Z1749 36),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3904,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),(R u71 Z1994 71),(R u57 Z2927 57)⟩,⟨⟨(R u91 Z510 91),Z3995,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u91 Z1351 91),Z2304,Z3320⟩,⟨⟨(R u7 Z704 7),Z4121,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1528 u93 93) u96 96),(R u121 Z2525 121),Z3524⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3816,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z951,(R u36 Z1806 36),(R u120 Z2791 120)⟩,⟨⟨Z368,Z3928,Z368,Z368⟩,(R u71 Z1146 71),(R u57 Z2076 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z560,Z4015,Z560,Z560⟩,Z1389,Z2374,Z3375⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z4148 u53 53),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1588 32),Z2571,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z998,Z1905,(R u120 Z2838 120)⟩,⟨⟨Z425,Z3947,Z425,Z425⟩,Z1216,(R (R Z2164 u105 105) u122 122),Z3199⟩,⟨⟨Z613,Z4039,Z613,Z613⟩,Z1417,Z2396,Z3420⟩,⟨(R u65 Z824 65),(R u1 Z1653 1),Z2624,Z3658⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3880,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1060 6),(R u70 Z1951 70),(R u120 Z2896 120)⟩,⟨⟨Z459,Z3973,Z459,Z459⟩,Z1286,(R (R Z2220 u105 105) u123 123),Z3246⟩,⟨⟨(R u70 Z670 70),Z4062,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1485 32),(R u48 Z2444 48),Z3458⟩,⟨Z863,Z1701,Z2682,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z924 u27 27),Z1760,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u71 Z312 71),Z3908,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,(R u71 Z2002 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u91 Z519 91),Z4001,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1360 91),(R (R Z2323 u105 105) u125 125),Z3325⟩,⟨⟨(R u71 Z717 71),Z4126,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,(R u121 Z2532 121),Z3548⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3821,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z975 u52 52),(R (R (R u36 Z1825 36) u44 44) u52 52),Z2796⟩,⟨⟨(R u1 Z379 1),Z3934,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1153 71),(R u57 Z2083 57),(R u57 Z3106 57)⟩,⟨⟨Z575,Z4022,Z575,Z575⟩,(R u32 Z1393 32),Z2382,Z3382⟩,⟨⟨(R u48 (R u32 Z758 32) 48),(R Z4153 u53 53),(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1599 32),Z2586,Z3613⟩⟩,⟨⟨⟨Z162,Z3862,Z162,Z162⟩,Z1002,(R u6 Z1918 6),Z2843⟩,⟨⟨Z434,Z3957,Z434,Z434⟩,(R u57 Z1234 57),Z2170,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z633,Z4045,Z633,Z633⟩,Z1434,Z2419,Z3427⟩,⟨(R u65 Z832 65),(R u65 Z1670 65),Z2632,Z3665⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3884,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),(R u7 Z1965 7),(R u120 Z2903 120)⟩,⟨⟨Z468,Z3977,Z468,Z468⟩,(R Z1294 u58 58),Z2253,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z677 70),(R Z4083 u93 93),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1490,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3500⟩,⟨Z875,Z1710,(R u120 Z2691 120),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z929 91),Z1786,(R u120 Z2782 120)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3918,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1120 7),Z2011,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z529,(R Z4005 u53 53),Z529,Z529⟩,(R (R u91 Z1371 91) u123 123),(R (R Z2327 u105 105) u125 125),Z3335⟩,⟨⟨(R u71 Z726 71),Z4131,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1543 32),Z2560,Z3566⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3830,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z979,Z1884,Z2824⟩,⟨⟨(R u65 Z396 65),Z3938,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z3118 57)⟩,⟨⟨Z580,(R Z4027 u53 53),Z580,Z580⟩,(R u91 Z1403 91),(R u48 Z2386 48),Z3388⟩,⟨⟨Z792,(R Z4159 u53 53),Z792,Z792⟩,(R (R u32 Z1610 32) u64 64),(R Z2592 u122 122),Z3618⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3868,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1027 u5 5) u53 53),(R u70 Z1938 70),Z2847⟩,⟨⟨Z443,Z3961,Z443,Z443⟩,(R u121 Z1252 121),(R (R Z2194 u44 44) u59 59),Z3225⟩,⟨⟨(R u6 Z644 6),Z4052,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1451,Z2424,Z3436⟩,⟨Z840,(R u65 Z1682 65),(R Z2644 u123 123),Z3703⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3896,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u6 Z1077 6),(R u7 Z1973 7),(R u120 Z2908 120)⟩,⟨⟨Z478,Z3981,Z478,Z478⟩,Z1312,(R (R Z2271 u100 100) u112 112),Z3291⟩,⟨⟨(R u7 Z688 7),(R Z4088 u93 93),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1494 32),(R u57 Z2497 57),Z3509⟩,⟨Z882,Z1736,Z2732,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3792,(R u65 Z27 65),(R u65 Z27 65)⟩,Z937,(R Z1796 u100 100),Z2786⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3922,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1129 7),(R u57 Z2067 57),Z3095⟩,⟨⟨(R Z551 u44 44),Z4011,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1375,Z2362,Z3351⟩,⟨⟨(R u71 Z732 71),Z4137,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1560 u27 27),(R Z2566 u58 58),Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3839,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z987,Z1892,(R u120 Z2834 120)⟩,⟨⟨(R u65 Z411 65),Z3943,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u120 Z1193 120),Z2154,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z601 u5 5),Z4032,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1410 91),(R u48 Z2390 48),Z3413⟩,⟨⟨(R u1 Z804 1),Z4166,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1640,(R (R Z2616 u52 52) u59 59),Z3652⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3876,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1051 u69 69) u93 93),(R u70 Z1946 70),(R u120 Z2886 120)⟩,⟨⟨Z451,Z3967,Z451,Z451⟩,Z1271,Z2203,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4057,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,(R Z2430 u112 112),Z3443⟩,⟨Z854,(R u36 Z1695 36),Z2675,Z3712⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3900,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1093 70),(R u7 Z1978 7),(R u57 Z2923 57)⟩,⟨⟨(R u91 Z503 91),(R Z3987 u93 93),(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1320 u122 122),(R Z2297 u46 46),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u7 Z697 7),Z4116,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1500,(R u121 Z2516 121),Z3517⟩,⟨Z892,Z1744,(R Z2747 u125 125),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,Z905,(R u36 Z1751 36),Z2753⟩,⟨⟨(R u71 Z309 71),Z3905,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),(R u71 Z1997 71),(R u57 Z2928 57)⟩,⟨⟨(R u91 Z512 91),Z3996,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1354 91),Z2306,Z3321⟩,⟨⟨(R u7 Z706 7),Z4122,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1529 u93 93) u96 96),(R u121 Z2528 121),Z3545⟩⟩,⟨⟨⟨Z35,Z3817,Z35,Z35⟩,Z954,(R (R (R u36 Z1820 36) u44 44) u52 52),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z370 1),(R Z3929 u53 53),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1148 71),(R u57 Z2078 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z568,Z4016,Z568,Z568⟩,Z1390,(R Z2377 u112 112),Z3376⟩,⟨⟨(R u32 Z751 32),Z4150,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1590 32),Z2573,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,(R u6 Z1909 6),(R u120 Z2839 120)⟩,⟨⟨Z428,Z3948,Z428,Z428⟩,(R u57 Z1223 57),(R (R Z2166 u105 105) u122 122),Z3200⟩,⟨⟨Z619,Z4041,Z619,Z619⟩,Z1421,Z2398,Z3422⟩,⟨(R u65 Z826 65),(R u1 Z1656 1),Z2626,Z3660⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3881,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1063 6),Z1952,(R u120 Z2897 120)⟩,⟨⟨Z460,Z3974,Z460,Z460⟩,(R Z1291 u58 58),(R Z2221 u123 123),Z3247⟩,⟨⟨(R u70 Z673 70),(R Z4079 u93 93),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1486,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3462⟩,⟨Z866,(R u36 Z1704 36),(R u120 Z2684 120),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R u1 Z17 1),(R u1 Z17 1)⟩,Z925,Z1763,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u71 Z313 71),(R Z3911 u93 93),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),(R u71 Z2003 71),Z3052⟩,⟨⟨Z522,Z4002,Z522,Z522⟩,(R u91 Z1362 91),(R Z2324 u105 105),Z3328⟩,⟨⟨(R u71 Z720 71),(R Z4127 u53 53),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1536 32),Z2537,Z3550⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3823,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z976 u52 52),Z1852,Z2797⟩,⟨⟨(R u1 Z382 1),Z3935,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1155 71),Z2086,(R u57 Z3111 57)⟩,⟨⟨Z577,Z4023,Z577,Z577⟩,(R u32 Z1394 32),(R u48 Z2383 48),Z3384⟩,⟨⟨Z766,Z4155,Z766,Z766⟩,(R u32 Z1601 32),(R Z2588 u122 122),Z3614⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3863,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1003,(R u6 Z1921 6),Z2844⟩,⟨⟨Z437,Z3958,Z437,Z437⟩,(R u57 Z1235 57),(R (R Z2191 u44 44) u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u6 Z635 6),Z4046,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1438,Z2420,Z3432⟩,⟨(R u65 Z834 65),(R u65 Z1673 65),Z2639,Z3666⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3885,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1073 6),(R u7 Z1967 7),(R u120 Z2905 120)⟩,⟨⟨Z469,Z3978,Z469,Z469⟩,(R Z1295 u58 58),Z2259,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z679 70),(R Z4084 u93 93),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1491,Z2488,Z3501⟩,⟨Z876,Z1724,(R Z2697 u100 100),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,Z931,Z1789,(R u120 Z2783 120)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3919,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1124 7),(R u48 (R u36 Z2016 36) 48),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z533,(R Z4006 u53 53),Z533,Z533⟩,(R (R u91 Z1372 91) u123 123),(R (R Z2328 u105 105) u125 125),Z3337⟩,⟨⟨(R u71 Z727 71),Z4133,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1544 32),(R (R Z2562 u52 52) u58 58),Z3568⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3833,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z980,Z1886,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u65 Z399 65),Z3940,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1168 32),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u57 Z3124 57)⟩,⟨⟨Z590,Z4029,Z590,Z590⟩,(R u91 Z1404 91),(R u48 Z2387 48),Z3390⟩,⟨⟨(R u1 Z795 1),(R Z4160 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1611 32) u64 64),(R Z2593 u122 122),Z3619⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3873,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1034,(R u70 Z1940 70),Z2849⟩,⟨⟨Z446,Z3962,Z446,Z446⟩,(R u121 (R u91 Z1257 91) 121),(R (R Z2195 u44 44) u59 59),Z3226⟩,⟨⟨(R u6 Z647 6),Z4053,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1452,Z2425,Z3437⟩,⟨Z845,(R u65 Z1685 65),(R Z2645 u123 123),Z3707⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3897,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1086 70),(R u7 Z1974 7),(R u120 Z2909 120)⟩,⟨⟨Z481,Z3982,Z481,Z481⟩,(R Z1317 u122 122),(R (R Z2274 u100 100) u112 112),(R u120 Z3292 120)⟩,⟨⟨(R u7 Z691 7),(R Z4089 u93 93),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1496 32),(R u57 Z2502 57),Z3510⟩,⟨Z884,(R Z1741 u100 100),Z2733,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z939 91),(R Z1797 u100 100),Z2787⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3925,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1130 7),(R u57 Z2070 57),Z3096⟩,⟨⟨(R Z552 u44 44),Z4012,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u32 Z1386 32),Z2363,Z3352⟩,⟨⟨Z739,Z4138,Z739,Z739⟩,(R u91 Z1578 91),(R (R Z2567 u52 52) u58 58),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z988,Z1895,(R u120 Z2835 120)⟩,⟨⟨(R Z417 u105 105),Z3944,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u120 Z1196 120),Z2156,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z602 u5 5),(R Z4034 u93 93),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1411 91),(R u48 Z2392 48),Z3415⟩,⟨⟨(R u1 Z806 1),Z4167,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1644 1),(R (R Z2618 u52 52) u59 59),Z3653⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3877,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1055 u69 69) u93 93),(R u70 Z1947 70),(R u120 Z2887 120)⟩,⟨⟨Z453,Z3968,Z453,Z453⟩,Z1274,Z2214,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u70 Z664 70),(R Z4058 u53 53),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1482 32),(R Z2431 u112 112),Z3445⟩,⟨Z856,(R u36 Z1696 36),Z2677,Z3713⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3901,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1095 70),(R u71 Z1988 71),(R u57 Z2924 57)⟩,⟨⟨Z504,(R Z3988 u93 93),Z504,Z504⟩,(R Z1321 u122 122),(R Z2299 u46 46),Z3317⟩,⟨⟨(R u7 Z700 7),Z4117,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1506,(R u121 Z2519 121),Z3519⟩,⟨Z894,(R Z1745 u100 100),(R Z2748 u125 125),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3776,(R u1 Z10 1),(R u1 Z10 1)⟩,Z911,(R u36 Z1752 36),Z2770⟩,⟨⟨(R u71 Z310 71),Z3906,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1103 70),(R u71 Z1999 71),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z513,Z3997,Z513,Z513⟩,(R u91 Z1356 91),Z2311,Z3323⟩,⟨⟨Z709,Z4123,Z709,Z709⟩,(R (R Z1530 u93 93) u96 96),(R u121 Z2529 121),Z3546⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3818,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z963,(R (R (R u36 Z1823 36) u44 44) u52 52),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z373 1),(R Z3930 u53 53),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1150 71),(R u57 Z2080 57),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z569,(R Z4018 u93 93),Z569,Z569⟩,Z1391,(R Z2379 u112 112),Z3378⟩,⟨⟨(R u48 Z752 48),Z4151,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1593 32),Z2579,Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,(R u6 Z1912 6),(R u120 Z2840 120)⟩,⟨⟨Z431,(R Z3951 u93 93),Z431,Z431⟩,(R u57 Z1225 57),(R (R Z2167 u105 105) u122 122),Z3204⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z4042,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R Z1427 u96 96),Z2399,Z3424⟩,⟨(R u65 Z828 65),(R u1 Z1659 1),Z2627,Z3661⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3882,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1067 6),Z1958,(R u120 Z2900 120)⟩,⟨⟨Z463,Z3975,Z463,Z463⟩,(R Z1292 u58 58),(R (R Z2222 u105 105) u123 123),Z3257⟩,⟨⟨(R u70 Z674 70),(R Z4080 u93 93),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1487,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3488⟩,⟨Z868,(R u36 Z1705 36),(R u120 Z2686 120),Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z926 91),Z1783,(R u120 Z2780 120)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3912 u93 93),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),(R u71 Z2004 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z527,Z4003,Z527,Z527⟩,(R u91 Z1365 91),(R (R Z2325 u105 105) u125 125),Z3331⟩,⟨⟨(R u71 Z721 71),Z4129,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1537 32),Z2541,Z3563⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3824,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z977 u52 52),(R (R Z1875 u5 5) u53 53),Z2806⟩,⟨⟨(R u1 Z383 1),Z3936,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1156 71),Z2117,(R u57 Z3112 57)⟩,⟨⟨Z578,Z4025,Z578,Z578⟩,Z1395,(R u48 Z2384 48),Z3385⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4156,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1608 32),(R Z2589 u122 122),Z3615⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3864,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1004,(R u6 Z1924 6),Z2845⟩,⟨⟨Z440,Z3959,Z440,Z440⟩,(R u121 (R u91 Z1246 91) 121),(R Z2192 u44 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z638 6),Z4047,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1440,Z2421,Z3433⟩,⟨(R u65 Z835 65),(R u65 Z1676 65),(R Z2641 u123 123),Z3670⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3886,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1074 6),(R u7 Z1968 7),(R u120 Z2906 120)⟩,⟨⟨Z472,Z3979,Z472,Z472⟩,Z1301,Z2265,(R Z3261 u125 125)⟩,⟨⟨Z682,(R (R Z4085 u53 53) u93 93),Z682,Z682⟩,(R u32 Z1492 32),(R u57 Z2490 57),Z3506⟩,⟨Z878,Z1725,Z2727,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z933 91),(R Z1794 u100 100),Z2784⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3920,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1126 7),(R u48 (R u36 Z2022 36) 48),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z538,Z4009,Z538,Z538⟩,(R (R u91 Z1373 91) u123 123),Z2360,Z3339⟩,⟨⟨(R u71 Z729 71),Z4134,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1549,(R (R Z2563 u52 52) u58 58),Z3569⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,Z981,Z1889,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u65 Z405 65),Z3941,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1174 32),(R (R Z2141 u44 44) u58 58),Z3158⟩,⟨⟨Z596,Z4030,Z596,Z596⟩,(R u91 Z1405 91),(R u48 Z2388 48),Z3408⟩,⟨⟨(R u1 Z798 1),(R Z4161 u53 53),(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 Z1612 32) u64 64),Z2594,Z3620⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3874,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1037,(R u70 Z1941 70),Z2850⟩,⟨⟨Z448,Z3965,Z448,Z448⟩,(R u121 (R u91 Z1258 91) 121),(R Z2196 u59 59),Z3231⟩,⟨⟨(R u6 Z650 6),Z4054,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1453,Z2427,Z3439⟩,⟨Z847,(R Z1687 u105 105),(R Z2646 u123 123),Z3708⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3898,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1089 70),(R u7 Z1976 7),(R u120 Z2910 120)⟩,⟨⟨(R Z495 u27 27),Z3983,(R Z495 u27 27),(R Z495 u27 27)⟩,(R Z1318 u122 122),(R (R Z2275 u100 100) u112 112),(R u120 Z3295 120)⟩,⟨⟨(R u7 Z694 7),Z4113,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1497 32),(R u57 Z2503 57),Z3512⟩,⟨Z886,(R Z1742 u100 100),Z2738,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3811,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z942 91),(R u36 Z1800 36),Z2788⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3926,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1139 71),(R u57 Z2072 57),Z3097⟩,⟨⟨(R Z553 u44 44),Z4013,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1387 32),Z2365,Z3372⟩,⟨⟨(R u32 Z745 32),Z4139,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u91 Z1579 91),Z2568,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3841,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z992,(R Z1900 u69 69),(R u120 Z2836 120)⟩,⟨⟨Z421,Z3945,Z421,Z421⟩,(R u120 Z1202 120),Z2158,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z607,Z4037,Z607,Z607⟩,Z1415,Z2394,Z3417⟩,⟨(R u1 Z811 1),(R u1 Z1647 1),(R (R Z2619 u52 52) u59 59),Z3654⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3878,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1056 u69 69) u93 93),(R u70 Z1949 70),(R u120 Z2890 120)⟩,⟨⟨Z454,(R Z3969 u53 53),Z454,Z454⟩,Z1277,(R (R Z2217 u105 105) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4060,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1483 32),(R Z2432 u112 112),Z3446⟩,⟨Z858,Z1698,(R u120 Z2678 120),Z3715⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3902,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1097 70),(R u71 Z1991 71),(R u57 Z2925 57)⟩,⟨⟨(R u91 Z506 91),Z3993,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1349 91),(R Z2301 u46 46),Z3318⟩,⟨⟨(R u7 Z701 7),(R Z4118 u53 53),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1525,(R u121 Z2522 121),Z3521⟩,⟨Z896,Z1746,(R Z2750 u125 125),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z919 u27 27),(R u36 Z1754 36),Z2771⟩,⟨⟨(R u71 Z311 71),Z3907,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,(R u71 Z2000 71),(R u121 Z2943 121)⟩,⟨⟨(R u91 Z516 91),Z3998,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1359 91),Z2317,Z3324⟩,⟨⟨(R u71 Z714 71),Z4125,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1531 u93 93) u96 96),(R u121 Z2531 121),Z3547⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3820,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z973 u52 52),(R (R (R u36 Z1824 36) u44 44) u52 52),(R u120 Z2794 120)⟩,⟨⟨(R u1 Z377 1),Z3933,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1152 71),(R u57 Z2081 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z574,Z4021,Z574,Z574⟩,(R u32 Z1392 32),(R Z2381 u112 112),Z3380⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4152,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1595 32),Z2583,Z3610⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3861,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1001,(R u6 Z1915 6),(R u120 Z2841 120)⟩,⟨⟨Z433,(R Z3952 u93 93),Z433,Z433⟩,(R u57 Z1226 57),(R (R Z2168 u105 105) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R (R Z630 u69 69) u93 93),(R Z4043 u53 53),(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,Z1431,Z2401,Z3425⟩,⟨(R u65 Z830 65),Z1661,Z2630,Z3663⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3883,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),(R u7 Z1962 7),(R u120 Z2902 120)⟩,⟨⟨Z466,Z3976,Z466,Z466⟩,(R Z1293 u58 58),Z2252,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),(R Z4081 u93 93),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1488,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3491⟩,⟨Z873,(R u36 Z1707 36),Z2688,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,Z928,Z1784,(R u120 Z2781 120)⟩,⟨⟨Z315,Z3917,Z315,Z315⟩,(R u7 Z1118 7),Z2005,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z528,Z4004,Z528,Z528⟩,(R (R u91 Z1370 91) u123 123),(R Z2326 u125 125),Z3333⟩,⟨⟨(R u71 Z723 71),Z4130,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1538 32),Z2551,Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3825,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z978,Z1883,Z2823⟩,⟨⟨Z391,Z3937,Z391,Z391⟩,Z1158,Z2126,(R u57 Z3117 57)⟩,⟨⟨Z579,Z4026,Z579,Z579⟩,(R Z1399 u27 27),(R u48 Z2385 48),Z3386⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4157,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R u32 Z1609 32) u64 64),(R Z2591 u122 122),Z3616⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3866,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1006,(R u70 Z1935 70),Z2846⟩,⟨⟨Z442,Z3960,Z442,Z442⟩,(R u121 Z1251 121),(R (R Z2193 u44 44) u59 59),Z3211⟩,⟨⟨(R u6 Z641 6),(R Z4049 u93 93),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1450,Z2422,Z3434⟩,⟨(R u65 Z837 65),(R u65 Z1679 65),(R Z2642 u123 123),Z3701⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3895,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u6 Z1076 6),(R u7 Z1971 7),(R u120 Z2907 120)⟩,⟨⟨Z474,Z3980,Z474,Z474⟩,Z1307,(R (R Z2270 u100 100) u112 112),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z686,(R Z4087 u93 93),Z686,Z686⟩,(R u32 Z1493 32),(R u57 Z2496 57),Z3508⟩,⟨Z880,Z1727,Z2729,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3791,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z935 91),(R Z1795 u100 100),Z2785⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3921,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1127 7),(R (R Z2059 u100 100) u112 112),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z550 u44 44),Z4010,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R u91 Z1374 91) u123 123),Z2361,Z3341⟩,⟨⟨(R u71 Z730 71),(R Z4135 u53 53),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1550,(R (R Z2565 u52 52) u58 58),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z986,Z1890,(R u120 Z2833 120)⟩,⟨⟨(R u65 Z408 65),Z3942,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1186 u56 56),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z599,Z4031,Z599,Z599⟩,(R u91 Z1409 91),(R u48 Z2389 48),Z3412⟩,⟨⟨(R u1 Z802 1),Z4165,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R u32 Z1613 32) u64 64),(R (R Z2615 u52 52) u59 59),Z3629⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3875,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1043,(R u70 Z1944 70),Z2858⟩,⟨⟨Z450,Z3966,Z450,Z450⟩,Z1269,Z2201,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z656 u46 46),Z4056,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1454,(R Z2429 u112 112),Z3441⟩,⟨Z849,Z1693,(R u120 Z2674 120),Z3710⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3899,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1091 70),(R u7 Z1977 7),(R u120 Z2911 120)⟩,⟨⟨(R Z500 u27 27),Z3984,(R Z500 u27 27),(R Z500 u27 27)⟩,(R Z1319 u122 122),Z2276,(R u120 Z3301 120)⟩,⟨⟨(R u7 Z695 7),Z4114,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1499,(R Z2511 u53 53),Z3515⟩,⟨Z889,(R Z1743 u100 100),Z2745,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3813,(R u65 Z33 65),(R u65 Z33 65)⟩,Z947,(R u36 Z1803 36),(R u120 Z2790 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3927,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1144 71),(R u57 Z2074 57),Z3098⟩,⟨⟨Z557,Z4014,Z557,Z557⟩,(R u32 Z1388 32),Z2372,Z3373⟩,⟨⟨(R u48 Z746 48),Z4147,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1584 u93 93) u96 96),Z2570,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z993,(R Z1901 u69 69),(R u120 Z2837 120)⟩,⟨⟨Z424,Z3946,Z424,Z424⟩,(R Z1210 u96 96),Z2161,Z3198⟩,⟨⟨Z610,Z4038,Z610,Z610⟩,Z1416,Z2395,Z3418⟩,⟨(R u65 Z821 65),(R u1 Z1650 1),Z2623,Z3656⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3879,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1057,(R u70 Z1950 70),(R u120 Z2894 120)⟩,⟨⟨Z457,(R Z3970 u53 53),Z457,Z457⟩,Z1283,(R (R Z2219 u105 105) u123 123),Z3245⟩,⟨⟨(R u70 Z668 70),Z4061,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1484 32),(R Z2433 u112 112),Z3456⟩,⟨Z860,Z1699,(R u120 Z2680 120),Z3716⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3903,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1099 70),(R u71 Z1993 71),(R u57 Z2926 57)⟩,⟨⟨Z507,Z3994,Z507,Z507⟩,(R u91 Z1350 91),Z2302,Z3319⟩,⟨⟨(R u7 Z703 7),Z4120,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1526,(R u121 Z2523 121),Z3522⟩,⟨Z898,(R u36 Z1748 36),(R Z2751 u125 125),Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
